// Rubik's Cube solver — a from-scratch Kociemba two-phase solver.
//
// Reads the scrambled cubes of a set from /input/<id>/cube.txt (54-letter
// facelet strings, Kociemba order U R F D L B) and writes a solving move
// string to /output/<id>/solution.txt for each, in the half-turn metric.
//
// Method (implemented here from the algorithm's description, no copied
// code): a cubie model (corner/edge permutation + orientation) is
// converted to Kociemba coordinates. Phase 1 is an IDA* search into the
// G1 subgroup (corners oriented, edges oriented, the four middle-slice
// edges in the slice) guided by pruning tables generated at startup by
// breadth-first search: corner twist (3^7), edge flip (2^11) and the
// combined flip+slice, twist+flip and twist+slice tables, tested
// strongest-first so most nodes prune on the first lookup. Phase 2 is an
// IDA* search inside G1 over the ten moves U U2 U' D D2 D' R2 L2 F2 B2,
// guided by combined corner-permutation+slice and edge-permutation+slice
// tables. The phase-1 search enumerates solutions at increasing depths,
// deduplicates them by the G1 state they reach, runs phase 2 on each
// distinct state (best first by its phase-2 lower bound, results
// memoised per state) and keeps the shortest total solution found inside
// a fixed per-view NODE budget. Phase-1 and phase-2 halves are joined
// with a seam merge (adjacent same-face moves at the junction collapse).
//
// A cube that the first view leaves at 19 moves or more gets further
// independent views, each a genuinely different two-phase decomposition
// of the same position, each accepted only when it verifiably solves the
// cube shorter: the inverse cube (its solution inverted), the cube
// rotated about the F-B axis (the R/L slice becomes the phase-1 slice),
// and the cube rotated about the R-L axis (the F/B slice). Rotations act
// on the facelet string through a fixed permutation plus a renaming of
// the face letters, derived from the facelets' 3D coordinates and
// verified against this file's own facelet tables. All views of one cube
// share a cumulative node cap, so the whole set is bounded by
// 10 x CUBE_TOTAL nodes of work for any drawn set.
//
// Determinism: the search is budgeted by WORK (fixed node counts),
// never by the wall clock. No clock is read, no randomness is used,
// nothing outside /bot, /input, /output and /tmp is read, and the
// tables are built by deterministic breadth-first search in a fixed
// move order, so two executions produce byte-identical outputs.
//
// Stdlib only: the only import is node:fs / node:path.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const FACES = 'URFDLB';

// ---------------------------------------------------------------------------
// The six face turns (the task's move spec: faces U R F D L B, corners
// URF UFL ULB UBR DFR DLF DBL DRB, edges UR UF UL UB DR DF DL DB FR FL BL BR).
// cp[to]/ep[to] name the corner/edge that moves into position `to`;
// co[to]/eo[to] the orientation twist it picks up there.
// ---------------------------------------------------------------------------
const BASIC_CP = [
  [3, 0, 1, 2, 4, 5, 6, 7],
  [4, 1, 2, 0, 7, 5, 6, 3],
  [1, 5, 2, 3, 0, 4, 6, 7],
  [0, 1, 2, 3, 5, 6, 7, 4],
  [0, 2, 6, 3, 4, 1, 5, 7],
  [0, 1, 3, 7, 4, 5, 2, 6],
];
const BASIC_CO = [
  [0, 0, 0, 0, 0, 0, 0, 0],
  [2, 0, 0, 1, 1, 0, 0, 2],
  [1, 2, 0, 0, 2, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 2, 0, 0, 2, 1, 0],
  [0, 0, 1, 2, 0, 0, 2, 1],
];
const BASIC_EP = [
  [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11],
  [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0],
  [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11],
  [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11],
  [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11],
  [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7],
];
const BASIC_EO = [
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1],
];

// The 18 moves: move m = face * 3 + power, power 0 quarter, 1 half, 2 counter.
const MV_CP = [];
const MV_CO = [];
const MV_EP = [];
const MV_EO = [];
for (let f = 0; f < 6; f++) {
  for (let p = 0; p < 3; p++) {
    let cp = [0, 1, 2, 3, 4, 5, 6, 7];
    let co = [0, 0, 0, 0, 0, 0, 0, 0];
    let ep = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11];
    let eo = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
    for (let k = 0; k <= p; k++) {
      const ncp = new Array(8);
      const nco = new Array(8);
      const nep = new Array(12);
      const neo = new Array(12);
      for (let to = 0; to < 8; to++) {
        ncp[to] = cp[BASIC_CP[f][to]];
        nco[to] = (co[BASIC_CP[f][to]] + BASIC_CO[f][to]) % 3;
      }
      for (let to = 0; to < 12; to++) {
        nep[to] = ep[BASIC_EP[f][to]];
        neo[to] = (eo[BASIC_EP[f][to]] + BASIC_EO[f][to]) % 2;
      }
      cp = ncp;
      co = nco;
      ep = nep;
      eo = neo;
    }
    MV_CP.push(cp);
    MV_CO.push(co);
    MV_EP.push(ep);
    MV_EO.push(eo);
  }
}

const moveName = (m) => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];

// ---------------------------------------------------------------------------
// Facelet string -> cubie cube (the task's facelet spec).
// ---------------------------------------------------------------------------
const faceIdx = (face, n) => 9 * FACES.indexOf(face) + n - 1;
const CORNER_FACELET = [
  [faceIdx('U', 9), faceIdx('R', 1), faceIdx('F', 3)],
  [faceIdx('U', 7), faceIdx('F', 1), faceIdx('L', 3)],
  [faceIdx('U', 1), faceIdx('L', 1), faceIdx('B', 3)],
  [faceIdx('U', 3), faceIdx('B', 1), faceIdx('R', 3)],
  [faceIdx('D', 3), faceIdx('F', 9), faceIdx('R', 7)],
  [faceIdx('D', 1), faceIdx('L', 9), faceIdx('F', 7)],
  [faceIdx('D', 7), faceIdx('B', 9), faceIdx('L', 7)],
  [faceIdx('D', 9), faceIdx('R', 9), faceIdx('B', 7)],
];
const EDGE_FACELET = [
  [faceIdx('U', 6), faceIdx('R', 2)],
  [faceIdx('U', 8), faceIdx('F', 2)],
  [faceIdx('U', 4), faceIdx('L', 2)],
  [faceIdx('U', 2), faceIdx('B', 2)],
  [faceIdx('D', 6), faceIdx('R', 8)],
  [faceIdx('D', 2), faceIdx('F', 8)],
  [faceIdx('D', 4), faceIdx('L', 8)],
  [faceIdx('D', 8), faceIdx('B', 8)],
  [faceIdx('F', 6), faceIdx('R', 4)],
  [faceIdx('F', 4), faceIdx('L', 6)],
  [faceIdx('B', 6), faceIdx('L', 4)],
  [faceIdx('B', 4), faceIdx('R', 6)],
];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

function fromFacelets(s) {
  if (typeof s !== 'string' || !/^[URFDLB]{54}$/.test(s)) return null;
  for (let i = 0; i < 6; i++) if (s[9 * i + 4] !== FACES[i]) return null;
  const c = { cp: [0, 1, 2, 3, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0],
              ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] };
  const seenC = new Set();
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (ori < 3 && s[CORNER_FACELET[i][ori]] !== 'U' && s[CORNER_FACELET[i][ori]] !== 'D') ori++;
    if (ori === 3) return null;
    const col1 = s[CORNER_FACELET[i][(ori + 1) % 3]];
    const col2 = s[CORNER_FACELET[i][(ori + 2) % 3]];
    const j = CORNER_COLOR.findIndex((cc) => cc[0] === s[CORNER_FACELET[i][ori]] && cc[1] === col1 && cc[2] === col2);
    if (j < 0 || seenC.has(j)) return null;
    seenC.add(j);
    c.cp[i] = j;
    c.co[i] = ori;
  }
  const seenE = new Set();
  for (let i = 0; i < 12; i++) {
    const a = s[EDGE_FACELET[i][0]];
    const b = s[EDGE_FACELET[i][1]];
    let j = EDGE_COLOR.findIndex((ec) => ec[0] === a && ec[1] === b);
    let o = 0;
    if (j < 0) {
      j = EDGE_COLOR.findIndex((ec) => ec[0] === b && ec[1] === a);
      o = 1;
    }
    if (j < 0 || seenE.has(j)) return null;
    seenE.add(j);
    c.ep[i] = j;
    c.eo[i] = o;
  }
  return c;
}

// Apply a list of moves to a cubie cube, returning a fresh cube.
function applyMoves(cube, moves) {
  let cp = cube.cp.slice();
  let co = cube.co.slice();
  let ep = cube.ep.slice();
  let eo = cube.eo.slice();
  for (const m of moves) {
    const ncp = new Array(8);
    const nco = new Array(8);
    const nep = new Array(12);
    const neo = new Array(12);
    for (let to = 0; to < 8; to++) {
      ncp[to] = cp[MV_CP[m][to]];
      nco[to] = (co[MV_CP[m][to]] + MV_CO[m][to]) % 3;
    }
    for (let to = 0; to < 12; to++) {
      nep[to] = ep[MV_EP[m][to]];
      neo[to] = (eo[MV_EP[m][to]] + MV_EO[m][to]) % 2;
    }
    cp = ncp;
    co = nco;
    ep = nep;
    eo = neo;
  }
  return { cp, co, ep, eo };
}

// Merge two move sequences, reducing adjacent same-face moves (a quarter +
// a half on one face becomes a counter-quarter, a pair summing to four
// quarters cancels). A stack reducer: only the junction between the two
// sequences can ever fire, since each input is already reduced, but the
// reducer is correct for any input. This is where the phase-1/phase-2 seam
// gives back a move whenever both sides end and start on the same face.
function mergeMoves(a, b) {
  const out = [];
  const push = (m) => {
    if (out.length) {
      const last = out[out.length - 1];
      if (((last / 3) | 0) === ((m / 3) | 0)) {
        const r = ((last % 3) + 1 + (m % 3) + 1) % 4;
        out.pop();
        if (r === 1) out.push(((last / 3) | 0) * 3);
        else if (r === 2) out.push(((last / 3) | 0) * 3 + 1);
        else if (r === 3) out.push(((last / 3) | 0) * 3 + 2);
        return;
      }
    }
    out.push(m);
  };
  for (const m of a) push(m);
  for (const m of b) push(m);
  return out;
}

// The inverse of a move sequence: reverse order, each move inverted
// (quarter <-> counter-quarter, half stays).
function invertMoves(moves) {
  const invP = [2, 1, 0];
  return moves.slice().reverse().map((m) => ((m / 3) | 0) * 3 + invP[m % 3]);
}

// The inverse cubie cube (Kociemba's getInverseCubieCube formulas): the
// state that undoes this one. Solving it and inverting the solution gives
// a second, independent shot at a short solution of the original cube,
// because its two-phase decomposition is entirely different.
function inverseCube(c) {
  const cp = new Array(8);
  const co = new Array(8);
  const ep = new Array(12);
  const eo = new Array(12);
  for (let i = 0; i < 8; i++) {
    cp[c.cp[i]] = i;
    co[c.cp[i]] = (3 - c.co[i]) % 3;
  }
  for (let i = 0; i < 12; i++) {
    ep[c.ep[i]] = i;
    eo[c.ep[i]] = c.eo[i];
  }
  return { cp, co, ep, eo };
}

// True when applying moves to cube leaves it solved. The inverse pass's
// candidate is only ever accepted through this check.
function solvesCube(cube, moves) {
  const g = applyMoves(cube, moves);
  for (let i = 0; i < 8; i++) if (g.cp[i] !== i || g.co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (g.ep[i] !== i || g.eo[i] !== 0) return false;
  return true;
}

// ---------------------------------------------------------------------------
// Coordinates. twist = sum co[i] * 3^i (i = 0..6; co[7] follows from the sum
// being 0 mod 3). flip = sum eo[i] * 2^i (i = 0..10; eo[11] follows from the
// sum being even). slice = combinatorial rank of the four positions holding
// the middle-slice edges (FR FL BL BR, edge numbers 8..11); solved = 494.
// Corner/edge permutations use the Lehmer code (factorial number system).
// ---------------------------------------------------------------------------
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
function binom(n, k) {
  if (k < 0 || k > n) return 0;
  let r = 1;
  for (let i = 0; i < k; i++) r = (r * (n - i)) / (i + 1);
  return r;
}
function encodeTwist(co) {
  let t = 0;
  for (let i = 6; i >= 0; i--) t = t * 3 + co[i];
  return t;
}
function decodeTwist(t, co) {
  let s = 0;
  for (let i = 0; i < 7; i++) {
    co[i] = t % 3;
    t = (t / 3) | 0;
    s += co[i];
  }
  co[7] = (3 - (s % 3)) % 3;
}
function encodeFlip(eo) {
  let f = 0;
  for (let i = 10; i >= 0; i--) f = f * 2 + eo[i];
  return f;
}
function decodeFlip(f, eo) {
  let s = 0;
  for (let i = 0; i < 11; i++) {
    eo[i] = f % 2;
    f = (f / 2) | 0;
    s += eo[i];
  }
  eo[11] = s % 2;
}
function encodeSlicePos(pos) {
  return binom(pos[0], 1) + binom(pos[1], 2) + binom(pos[2], 3) + binom(pos[3], 4);
}
function decodeSlice(s, pos) {
  let r = s;
  for (let k = 4; k >= 1; k--) {
    let n = k - 1;
    while (binom(n + 1, k) <= r) n++;
    pos[k - 1] = n;
    r -= binom(n, k);
  }
}
function encodePerm(p) {
  const n = p.length;
  let idx = 0;
  for (let i = 0; i < n; i++) {
    let c = 0;
    for (let j = i + 1; j < n; j++) if (p[j] < p[i]) c++;
    idx += c * FACT[n - 1 - i];
  }
  return idx;
}
function decodePerm(idx, n, p) {
  const avail = [];
  for (let i = 0; i < n; i++) avail.push(i);
  let r = idx;
  for (let i = 0; i < n; i++) {
    const f = FACT[n - 1 - i];
    const c = (r / f) | 0;
    r -= c * f;
    p[i] = avail.splice(c, 1)[0];
  }
}

// ---------------------------------------------------------------------------
// Move tables and pruning tables, all generated at startup by deterministic
// breadth-first search. Phase 1: twist/flip/slice. Phase 2 (G1 moves only):
// corner permutation, U/D-edge permutation, slice-edge permutation.
// ---------------------------------------------------------------------------
const TWIST_N = 2187;
const FLIP_N = 2048;
const SLICE_N = 495;
const SLICE_SOLVED = 494;
const CP_N = 40320;
const EP_N = 40320;
const SP_N = 24;
// The ten moves of the G1 subgroup: U U2 U' D D2 D' R2 L2 F2 B2.
const G1 = [0, 1, 2, 9, 10, 11, 4, 13, 7, 16];

let twistMove;
let flipMove;
let sliceMove;
let cpMove;
let epMove;
let spMove;
let twistPrune;
let flipSlicePrune;
let twistFlipPrune;
let twistSlicePrune;
let cpSlicePrune;
let epSlicePrune;

function buildTables() {
  twistMove = new Uint16Array(TWIST_N * 18);
  flipMove = new Uint16Array(FLIP_N * 18);
  sliceMove = new Uint16Array(SLICE_N * 18);
  cpMove = new Uint16Array(CP_N * 10);
  epMove = new Uint16Array(EP_N * 10);
  spMove = new Uint16Array(SP_N * 10);

  {
    const co = new Array(8);
    const co2 = new Array(8);
    for (let t = 0; t < TWIST_N; t++) {
      decodeTwist(t, co);
      for (let m = 0; m < 18; m++) {
        for (let to = 0; to < 8; to++) co2[to] = (co[MV_CP[m][to]] + MV_CO[m][to]) % 3;
        twistMove[t * 18 + m] = encodeTwist(co2);
      }
    }
  }
  {
    const eo = new Array(12);
    const eo2 = new Array(12);
    for (let f = 0; f < FLIP_N; f++) {
      decodeFlip(f, eo);
      for (let m = 0; m < 18; m++) {
        for (let to = 0; to < 12; to++) eo2[to] = (eo[MV_EP[m][to]] + MV_EO[m][to]) % 2;
        flipMove[f * 18 + m] = encodeFlip(eo2);
      }
    }
  }
  {
    const pos = new Array(4);
    const pos2 = new Array(4);
    const inS = new Array(12);
    for (let s = 0; s < SLICE_N; s++) {
      decodeSlice(s, pos);
      for (let m = 0; m < 18; m++) {
        for (let i = 0; i < 12; i++) inS[i] = false;
        for (let i = 0; i < 4; i++) inS[pos[i]] = true;
        let k = 0;
        for (let to = 0; to < 12; to++) if (inS[MV_EP[m][to]]) pos2[k++] = to;
        sliceMove[s * 18 + m] = encodeSlicePos(pos2);
      }
    }
  }
  {
    const cp = new Array(8);
    const cp2 = new Array(8);
    for (let c = 0; c < CP_N; c++) {
      decodePerm(c, 8, cp);
      for (let mi = 0; mi < 10; mi++) {
        const m = G1[mi];
        for (let to = 0; to < 8; to++) cp2[to] = cp[MV_CP[m][to]];
        cpMove[c * 10 + mi] = encodePerm(cp2);
      }
    }
  }
  {
    const ep = new Array(8);
    const ep2 = new Array(8);
    for (let e = 0; e < EP_N; e++) {
      decodePerm(e, 8, ep);
      for (let mi = 0; mi < 10; mi++) {
        const m = G1[mi];
        for (let to = 0; to < 8; to++) ep2[to] = ep[MV_EP[m][to]];
        epMove[e * 10 + mi] = encodePerm(ep2);
      }
    }
  }
  {
    const sp = new Array(4);
    const sp2 = new Array(4);
    for (let s = 0; s < SP_N; s++) {
      decodePerm(s, 4, sp);
      for (let mi = 0; mi < 10; mi++) {
        const m = G1[mi];
        for (let to = 0; to < 4; to++) sp2[to] = sp[MV_EP[m][8 + to] - 8];
        spMove[s * 10 + mi] = encodePerm(sp2);
      }
    }
  }

  // Pruning tables by BFS from the solved state. Phase 1 takes the max of
  // four projections (twist alone, flip+slice, twist+flip, twist+slice) so
  // the search prunes on the strongest lower bound available.
  twistPrune = bfsPrune(TWIST_N, 18, twistMove, 0);
  flipSlicePrune = bfsFlipSlice();
  twistFlipPrune = bfsTwistFlip();
  twistSlicePrune = bfsTwistSlice();
  cpSlicePrune = bfsCpSlice();
  epSlicePrune = bfsEpSlice();
}

function bfsPrune(nStates, nMoves, moveTable, start) {
  const dist = new Int8Array(nStates).fill(-1);
  const q = new Int32Array(nStates);
  let head = 0;
  let tail = 0;
  dist[start] = 0;
  q[tail++] = start;
  while (head < tail) {
    const s = q[head++];
    const d = dist[s] + 1;
    const base = s * nMoves;
    for (let m = 0; m < nMoves; m++) {
      const ns = moveTable[base + m];
      if (dist[ns] < 0) {
        dist[ns] = d;
        q[tail++] = ns;
      }
    }
  }
  return dist;
}

function bfsFlipSlice() {
  const N = FLIP_N * SLICE_N;
  const dist = new Int8Array(N).fill(-1);
  const q = new Int32Array(N);
  let head = 0;
  let tail = 0;
  const start = SLICE_SOLVED;
  dist[start] = 0;
  q[tail++] = start;
  while (head < tail) {
    const s = q[head++];
    const flip = (s / SLICE_N) | 0;
    const slice = s % SLICE_N;
    const d = dist[s] + 1;
    const fb = flip * 18;
    const sb = slice * 18;
    for (let m = 0; m < 18; m++) {
      const ns = flipMove[fb + m] * SLICE_N + sliceMove[sb + m];
      if (dist[ns] < 0) {
        dist[ns] = d;
        q[tail++] = ns;
      }
    }
  }
  return dist;
}

function bfsTwistFlip() {
  const N = TWIST_N * FLIP_N;
  const dist = new Int8Array(N).fill(-1);
  const q = new Int32Array(N);
  let head = 0;
  let tail = 0;
  dist[0] = 0;
  q[tail++] = 0;
  while (head < tail) {
    const s = q[head++];
    const twist = (s / FLIP_N) | 0;
    const flip = s % FLIP_N;
    const d = dist[s] + 1;
    const tb = twist * 18;
    const fb = flip * 18;
    for (let m = 0; m < 18; m++) {
      const ns = twistMove[tb + m] * FLIP_N + flipMove[fb + m];
      if (dist[ns] < 0) {
        dist[ns] = d;
        q[tail++] = ns;
      }
    }
  }
  return dist;
}

function bfsTwistSlice() {
  const N = TWIST_N * SLICE_N;
  const dist = new Int8Array(N).fill(-1);
  const q = new Int32Array(N);
  let head = 0;
  let tail = 0;
  const start = SLICE_SOLVED;
  dist[start] = 0;
  q[tail++] = start;
  while (head < tail) {
    const s = q[head++];
    const twist = (s / SLICE_N) | 0;
    const slice = s % SLICE_N;
    const d = dist[s] + 1;
    const tb = twist * 18;
    const sb = slice * 18;
    for (let m = 0; m < 18; m++) {
      const ns = twistMove[tb + m] * SLICE_N + sliceMove[sb + m];
      if (dist[ns] < 0) {
        dist[ns] = d;
        q[tail++] = ns;
      }
    }
  }
  return dist;
}

function bfsCpSlice() {
  const N = CP_N * SP_N;
  const dist = new Int8Array(N).fill(-1);
  const q = new Int32Array(N);
  let head = 0;
  let tail = 0;
  dist[0] = 0;
  q[tail++] = 0;
  while (head < tail) {
    const s = q[head++];
    const cp = (s / SP_N) | 0;
    const sp = s % SP_N;
    const d = dist[s] + 1;
    const cb = cp * 10;
    const sb = sp * 10;
    for (let mi = 0; mi < 10; mi++) {
      const ns = cpMove[cb + mi] * SP_N + spMove[sb + mi];
      if (dist[ns] < 0) {
        dist[ns] = d;
        q[tail++] = ns;
      }
    }
  }
  return dist;
}

function bfsEpSlice() {
  const N = EP_N * SP_N;
  const dist = new Int8Array(N).fill(-1);
  const q = new Int32Array(N);
  let head = 0;
  let tail = 0;
  dist[0] = 0;
  q[tail++] = 0;
  while (head < tail) {
    const s = q[head++];
    const ep = (s / SP_N) | 0;
    const sp = s % SP_N;
    const d = dist[s] + 1;
    const eb = ep * 10;
    const sb = sp * 10;
    for (let mi = 0; mi < 10; mi++) {
      const ns = epMove[eb + mi] * SP_N + spMove[sb + mi];
      if (dist[ns] < 0) {
        dist[ns] = d;
        q[tail++] = ns;
      }
    }
  }
  return dist;
}

// ---------------------------------------------------------------------------
// Search. A fixed NODE budget per cube (work, never the clock) keeps the run
// deterministic and inside the wall budget.
// ---------------------------------------------------------------------------
const NODES_PER_CUBE = 60000000;
const INVERSE_NODES = 48000000;
const FALLBACK_NODES = 2000000;
const MAX_SOLUTIONS_PER_DEPTH = 30000;

let nodes = 0;
let nodeLimit = 0;
// Legal next moves per incoming face (index prevFace + 1; 0 = root): the
// same face never repeats, and opposite faces keep one canonical order.
const MOVES_FOR = [];
for (let pf = -1; pf < 6; pf++) {
  const list = [];
  for (let m = 0; m < 18; m++) {
    const face = (m / 3) | 0;
    if (face === pf) continue;
    if (pf >= 0 && pf < 3 && face === pf + 3) continue;
    list.push(m);
  }
  MOVES_FOR.push(list);
}
let abortFlag = false;
let foundLen = -1;

function h1(twist, flip, slice) {
  let h = twistPrune[twist];
  const b = flipSlicePrune[flip * SLICE_N + slice];
  if (b > h) h = b;
  const c = twistFlipPrune[twist * FLIP_N + flip];
  if (c > h) h = c;
  const d = twistSlicePrune[twist * SLICE_N + slice];
  if (d > h) h = d;
  return h;
}
function h2(cp, ep, sp) {
  const a = cpSlicePrune[cp * SP_N + sp];
  const b = epSlicePrune[ep * SP_N + sp];
  return a > b ? a : b;
}

// Phase-1 DFS: enumerates solutions of length <= maxDepth (exactly maxDepth
// is what a fresh depth level adds; shorter ones were found at earlier
// levels). onSolution(path, depth) returns false to stop enumerating.
// Returns false when the node budget ran out.
function dfs1(twist, flip, slice, depth, maxDepth, prevFace, path, onSolution) {
  const rem = maxDepth - depth;
  // Staged prune: h1 is the max of the four tables; test the strongest
  // first and stop as soon as one exceeds the remaining depth.
  let h = twistFlipPrune[twist * FLIP_N + flip];
  if (h <= rem) {
    const b = flipSlicePrune[flip * SLICE_N + slice];
    if (b > h) h = b;
    if (h <= rem) {
      const c = twistSlicePrune[twist * SLICE_N + slice];
      if (c > h) h = c;
      if (h <= rem) {
        const d = twistPrune[twist];
        if (d > h) h = d;
      }
    }
  }
  if (h > rem) return true;
  if (twist === 0 && flip === 0 && slice === SLICE_SOLVED) {
    return onSolution(path, depth);
  }
  if (rem === 0) return true;
  const moves = MOVES_FOR[prevFace + 1];
  const tb = twist * 18;
  const fb = flip * 18;
  const sb = slice * 18;
  if (rem === 1) {
    // Last level: a child matters only if it lands exactly on G1.
    for (let i = 0; i < moves.length; i++) {
      const m = moves[i];
      if (++nodes > nodeLimit) {
        abortFlag = true;
        return false;
      }
      if (twistMove[tb + m] === 0 && flipMove[fb + m] === 0 && sliceMove[sb + m] === SLICE_SOLVED) {
        path[depth] = m;
        if (!onSolution(path, depth + 1)) return false;
      }
      if (abortFlag) return false;
    }
    return true;
  }
  for (let i = 0; i < moves.length; i++) {
    const m = moves[i];
    if (++nodes > nodeLimit) {
      abortFlag = true;
      return false;
    }
    path[depth] = m;
    if (!dfs1(twistMove[tb + m], flipMove[fb + m], sliceMove[sb + m],
              depth + 1, maxDepth, (m / 3) | 0, path, onSolution)) return false;
    if (abortFlag) return false;
  }
  return true;
}

// Phase-2 DFS (inside G1): true when the state is solved within maxDepth;
// the solution length lands in foundLen, the moves in path.
function dfs2(cp, ep, sp, depth, maxDepth, prevFace, path) {
  const rem = maxDepth - depth;
  if (h2(cp, ep, sp) > rem) return false;
  if (cp === 0 && ep === 0 && sp === 0) {
    foundLen = depth;
    return true;
  }
  if (rem === 0) return false;
  for (let mi = 0; mi < 10; mi++) {
    const m = G1[mi];
    const face = (m / 3) | 0;
    if (face === prevFace) continue;
    if (prevFace >= 0 && prevFace < 3 && face === prevFace + 3) continue;
    if (++nodes > nodeLimit) {
      abortFlag = true;
      return false;
    }
    path[depth] = m;
    if (dfs2(cpMove[cp * 10 + mi], epMove[ep * 10 + mi], spMove[sp * 10 + mi],
             depth + 1, maxDepth, face, path)) return true;
    if (abortFlag) return false;
  }
  return false;
}

// Phase 2 with iterative deepening: the shortest solution up to d2max, or null.
function phase2(cp, ep, sp, d2max, path2) {
  const h0 = h2(cp, ep, sp);
  for (let d2 = h0; d2 <= d2max; d2++) {
    foundLen = -1;
    if (dfs2(cp, ep, sp, 0, d2, -1, path2)) return path2.slice(0, foundLen);
    if (abortFlag) return null;
  }
  return null;
}

// The G1 coordinates of a cube that phase 1 has just solved.
function g1Coords(cube) {
  const cpI = encodePerm(cube.cp);
  const epI = encodePerm(cube.ep.slice(0, 8));
  const spI = encodePerm(cube.ep.slice(8).map((v) => v - 8));
  return { cp: cpI, ep: epI, sp: spI };
}

function solveCube(cube) {
  const twist0 = encodeTwist(cube.co);
  const flip0 = encodeFlip(cube.eo);
  const spos = [];
  for (let i = 0; i < 12; i++) if (cube.ep[i] >= 8) spos.push(i);
  const slice0 = encodeSlicePos(spos);
  const p1min = h1(twist0, flip0, slice0);

  let best = null;
  let bestLen = 100;
  const seen = new Set();
  // Phase-2 results memoised by G1 state: a state's shortest phase-2
  // solution (or the deepest limit it provably has none at) is a property
  // of the state, so no state is ever searched twice per cube.
  const p2cache = new Map();
  const path1 = new Array(14);
  const path2 = new Array(20);

  for (let d1 = p1min; d1 <= 13; d1++) {
    if (abortFlag || nodes >= nodeLimit) break;
    if (d1 + 4 >= bestLen) break;
    const fresh = [];
    if (d1 === 0) {
      if (twist0 === 0 && flip0 === 0 && slice0 === SLICE_SOLVED) fresh.push([]);
    } else {
      dfs1(twist0, flip0, slice0, 0, d1, -1, path1, (path, depth) => {
        const key = path.slice(0, depth).join(',');
        if (!seen.has(key)) {
          seen.add(key);
          fresh.push(path.slice(0, depth));
        }
        return !abortFlag && fresh.length < MAX_SOLUTIONS_PER_DEPTH;
      });
    }
    if (abortFlag) break;
    const scored = [];
    const stateSeen = new Set();
    for (const sol of fresh) {
      const g = applyMoves(cube, sol);
      const c = g1Coords(g);
      // Many phase-1 paths land on the same G1 state; phase 2 depends only
      // on the state, so keep one path per distinct state.
      const key = (c.cp * 40320 + c.ep) * 24 + c.sp;
      if (stateSeen.has(key)) continue;
      stateSeen.add(key);
      scored.push({ sol, key, cp: c.cp, ep: c.ep, sp: c.sp, h: h2(c.cp, c.ep, c.sp) });
    }
    scored.sort((a, b) => a.h - b.h);
    for (const s of scored) {
      if (abortFlag || nodes >= nodeLimit) break;
      if (d1 + s.h >= bestLen) continue;
      const d2max = Math.min(bestLen - d1 - 1, 18);
      if (d2max < s.h) continue;
      const cached = p2cache.get(s.key);
      if (cached !== undefined) {
        if (cached.fail !== undefined) {
          if (d2max <= cached.fail) continue;
        } else if (d1 + cached.sol2.length < bestLen) {
          const merged = mergeMoves(s.sol, cached.sol2);
          if (merged.length < bestLen) {
            best = merged;
            bestLen = merged.length;
          }
          continue;
        } else {
          continue;
        }
      }
      const sol2 = phase2(s.cp, s.ep, s.sp, d2max, path2);
      if (sol2) {
        p2cache.set(s.key, { sol2 });
        const merged = mergeMoves(s.sol, sol2);
        if (merged.length < bestLen) {
          best = merged;
          bestLen = merged.length;
        }
      } else if (!abortFlag) {
        const prev = p2cache.get(s.key);
        if (!prev || prev.fail === undefined || prev.fail < d2max) {
          p2cache.set(s.key, { fail: d2max });
        }
      }
    }
  }
  return best;
}

// Fallback: a plain first-found two-phase search with generous limits, run
// only when the main search found nothing (guaranteed to exist: every cube
// reaches G1 within 12 moves and G1 is solvable within 18).
function fallbackSolve(cube) {
  const twist0 = encodeTwist(cube.co);
  const flip0 = encodeFlip(cube.eo);
  const spos = [];
  for (let i = 0; i < 12; i++) if (cube.ep[i] >= 8) spos.push(i);
  const slice0 = encodeSlicePos(spos);
  const p1min = h1(twist0, flip0, slice0);
  const path1 = new Array(14);
  const path2 = new Array(20);
  for (let d1 = p1min; d1 <= 12; d1++) {
    let first = null;
    dfs1(twist0, flip0, slice0, 0, d1, -1, path1, (path, depth) => {
      first = path.slice(0, depth);
      return false;
    });
    if (abortFlag) return null;
    if (!first) continue;
    const g = applyMoves(cube, first);
    const c = g1Coords(g);
    const sol2 = phase2(c.cp, c.ep, c.sp, 18, path2);
    if (sol2) return first.concat(sol2);
    if (abortFlag) return null;
  }
  return null;
}


// ---------------------------------------------------------------------------
// Whole-cube rotation views (verified against this file's facelet tables):
// rotating the scrambled cube so a different pair of faces plays the U/D
// role gives the two-phase search a genuinely different decomposition.
// The rotation acts on the facelet string (fixed permutation + letter
// renaming so centres stay standard); a solution of the rotated cube maps
// back by renaming each move's face, and is accepted only if solvesCube
// verifies it against the original cube.
// ---------------------------------------------------------------------------
const ROTZ_PERM = [11, 14, 17, 10, 13, 16, 9, 12, 15, 29, 32, 35, 28, 31, 34, 27, 30, 33, 20, 23, 26, 19, 22, 25, 18, 21, 24, 38, 41, 44, 37, 40, 43, 36, 39, 42, 2, 5, 8, 1, 4, 7, 0, 3, 6, 51, 48, 45, 52, 49, 46, 53, 50, 47];
const ROTZ_RENAME = { L: 'U', U: 'R', F: 'F', R: 'D', D: 'L', B: 'B' };
const ROTZ_BACK = { U: 'L', R: 'U', F: 'F', D: 'R', L: 'D', B: 'B' };
const ROTX_PERM = [53, 52, 51, 50, 49, 48, 47, 46, 45, 11, 14, 17, 10, 13, 16, 9, 12, 15, 0, 1, 2, 3, 4, 5, 6, 7, 8, 18, 19, 20, 21, 22, 23, 24, 25, 26, 42, 39, 36, 43, 40, 37, 44, 41, 38, 35, 34, 33, 32, 31, 30, 29, 28, 27];
const ROTX_RENAME = { F: 'U', R: 'R', D: 'F', B: 'D', L: 'L', U: 'B' };
const ROTX_BACK = { U: 'F', R: 'R', F: 'D', D: 'B', L: 'L', B: 'U' };
const ROT_VIEW_CAP = 35000000;
const CUBE_TOTAL = 110000000;
const ROT_GATE = 19;

function rotatedCubeFromString(text, perm, rename) {
  const out = new Array(54);
  for (let i = 0; i < 54; i++) out[perm[i]] = text[i];
  return fromFacelets(out.map((ch) => rename[ch]).join(''));
}
function relabelMoves(moves, back) {
  return moves.map((m) => FACES.indexOf(back[FACES[(m / 3) | 0]]) * 3 + (m % 3));
}

// ---------------------------------------------------------------------------
// Entry point.
// ---------------------------------------------------------------------------
buildTables();

// ---------------------------------------------------------------------------
// Meet-in-G1 solver (v13).
//
// The exact phase-2 distance of every G1 state within MEET_DEPTH moves of
// solved is precomputed once (BFS in the G1 subgroup; every G1 state has
// twist 0, so the key is just (cp, ep, sp)). Phase 1 is then enumerated
// level by level in six views of the cube (three choice of U/D axis x
// forward/inverse) and every G1 state it reaches is priced exactly by a
// table lookup instead of a fresh phase-2 search. A hit is turned into a
// real solution by running the ordinary phase-2 DFS once for that state,
// and the candidate is accepted only after solvesCube verifies it against
// the original cube. All budgets are node counts, never clocks, so the
// two grading runs produce byte-identical output.
// ---------------------------------------------------------------------------
const MEET_DEPTH = 8;
const MEET_SIZE = 1 << 23;
const MEET_MASK = MEET_SIZE - 1;
const meetKeys = new Float64Array(MEET_SIZE).fill(-1);
const meetDist = new Uint8Array(MEET_SIZE);
function meetHash(key) {
  let h = (key % 4294967296) ^ Math.floor(key / 65536);
  h ^= h >>> 13;
  h ^= h >>> 7;
  return h & MEET_MASK;
}
function meetInsert(key, d) {
  let i = meetHash(key);
  while (meetKeys[i] !== -1) {
    if (meetKeys[i] === key) return false;
    i = (i + 1) & MEET_MASK;
  }
  meetKeys[i] = key;
  meetDist[i] = d;
  return true;
}
function meetGet(key) {
  let i = meetHash(key);
  while (meetKeys[i] !== -1) {
    if (meetKeys[i] === key) return meetDist[i];
    i = (i + 1) & MEET_MASK;
  }
  return -1;
}
function buildMeet() {
  meetInsert(0, 0);
  let frontier = [0];
  for (let d = 1; d <= MEET_DEPTH; d++) {
    const next = [];
    for (const key of frontier) {
      const sp = key % 24;
      const r1 = (key - sp) / 24;
      const ep = r1 % 40320;
      const cp = (r1 - ep) / 40320;
      for (let mi = 0; mi < 10; mi++) {
        const nk = (cpMove[cp * 10 + mi] * 40320 + epMove[ep * 10 + mi]) * 24 + spMove[sp * 10 + mi];
        if (meetInsert(nk, d)) next.push(nk);
      }
    }
    frontier = next;
  }
}
buildMeet();

// Ordered phase-1 DFS: mirrors dfs1's staged prune and last-level fast
// path exactly, but visits children in order of their own staged bound
// (most promising first) and prices each G1 state through the callback
// the moment it is reached. The callback sets streamAbort when the
// cube's target is met or a dive cap is hit.
let streamAbort = false;
let streamNodeCap = 0;
const dfsKidsByDepth = [];
for (let i = 0; i < 16; i++) dfsKidsByDepth.push(new Int32Array(18 * 5));
const kidOrderByDepth = [];
const kidCountByDepth = [];
for (let i = 0; i < 16; i++) { kidOrderByDepth.push(new Int32Array(18)); kidCountByDepth.push(new Int32Array(16)); }
function stagedH(twist, flip, slice, rem) {
  let h = twistFlipPrune[twist * FLIP_N + flip];
  if (h <= rem) {
    const b = flipSlicePrune[flip * SLICE_N + slice];
    if (b > h) h = b;
    if (h <= rem) {
      const c = twistSlicePrune[twist * SLICE_N + slice];
      if (c > h) h = c;
      if (h <= rem) {
        const d = twistPrune[twist];
        if (d > h) h = d;
      }
    }
  }
  return h;
}
// hIn is the staged bound of the current state, computed by the parent
// (the root passes 0 and computes it). Children are visited in order of
// their own bound via a counting sort (bounds are small integers).
function dfs1o(twist, flip, slice, depth, maxDepth, prevFace, path, onState, hIn) {
  if (streamAbort) return;
  const rem = maxDepth - depth;
  const h = depth === 0 ? stagedH(twist, flip, slice, rem) : hIn;
  if (h > rem) return;
  if (twist === 0 && flip === 0 && slice === SLICE_SOLVED) {
    onState(path, depth);
    return;
  }
  if (rem === 0) return;
  const moves = MOVES_FOR[prevFace + 1];
  const tb = twist * 18;
  const fb = flip * 18;
  const sb = slice * 18;
  if (nodes > nodeLimit || (streamNodeCap && nodes >= streamNodeCap)) { streamAbort = true; return; }
  nodes += moves.length;
  if (rem === 1) {
    for (let i = 0; i < moves.length; i++) {
      const m = moves[i];
      if (twistMove[tb + m] === 0 && flipMove[fb + m] === 0 && sliceMove[sb + m] === SLICE_SOLVED) {
        path[depth] = m;
        onState(path, depth + 1);
        if (streamAbort) return;
      }
    }
    return;
  }
  const kids = dfsKidsByDepth[depth];
  let n = 0;
  const kidCount = kidCountByDepth[depth];
  kidCount.fill(0);
  for (let i = 0; i < moves.length; i++) {
    const m = moves[i];
    const tw2 = twistMove[tb + m];
    const fl2 = flipMove[fb + m];
    const sl2 = sliceMove[sb + m];
    const hc = stagedH(tw2, fl2, sl2, rem - 1);
    if (hc > rem - 1) continue;
    const a = n * 5;
    kids[a] = m; kids[a + 1] = tw2; kids[a + 2] = fl2; kids[a + 3] = sl2; kids[a + 4] = hc;
    kidCount[hc]++;
    n++;
  }
  if (depth < 10) {
    // counting sort indices by bound ascending
    let sum = 0;
    for (let v = 0; v < 16; v++) { const c = kidCount[v]; kidCount[v] = sum; sum += c; }
    const kidOrder = kidOrderByDepth[depth];
    for (let i = 0; i < n; i++) kidOrder[kidCount[kids[i * 5 + 4]]++] = i;
    for (let oi = 0; oi < n && !streamAbort; oi++) {
      const a = kidOrder[oi] * 5;
      path[depth] = kids[a];
      dfs1o(kids[a + 1], kids[a + 2], kids[a + 3], depth + 1, maxDepth, (kids[a] / 3) | 0, path, onState, kids[a + 4]);
    }
  } else {
    for (let i = 0; i < n && !streamAbort; i++) {
      const a = i * 5;
      path[depth] = kids[a];
      dfs1o(kids[a + 1], kids[a + 2], kids[a + 3], depth + 1, maxDepth, (kids[a] / 3) | 0, path, onState, kids[a + 4]);
    }
  }
}

const TARGET_LEN = 17;
let globalNodes = 0; // dfs1/dfs2 nodes spent by the v13 scheduler

// Enumerate one phase-1 level of one view; on every distinct G1 state,
// price it with the meet table and, when it improves the cube's best,
// reconstruct and verify a full solution in the original frame.
// view = { cube, back } where back maps a view-frame solution to the
// original frame. state.seen dedupes phase-1 paths across levels.
function enumLevelStream(view, state, d1, best) {
  const cube = view.cube;
  const stateSeen = new Set();
  const path2 = new Array(22);
  streamAbort = false;
  const onState = (path, depth) => {
    const sol = path.slice(0, depth);
    const g = applyMoves(cube, sol);
    const c = g1Coords(g);
    const skey = (c.cp * 40320 + c.ep) * 24 + c.sp;
    if (stateSeen.has(skey)) return;
    stateSeen.add(skey);
    const h = h2(c.cp, c.ep, c.sp);
    if (d1 + h < state.minLB) state.minLB = d1 + h;
    const d2 = meetGet(skey);
    if (d2 < 0 || d1 + d2 >= best.len) return;
    const savedLimit = nodeLimit;
    nodeLimit = nodes + 3000000;
    abortFlag = false;
    const sol2 = phase2(c.cp, c.ep, c.sp, d2, path2);
    nodeLimit = savedLimit;
    abortFlag = false;
    if (!sol2) return;
    const cand = view.back(mergeMoves(sol, sol2));
    if (cand.length < best.len && solvesCube(state.origCube, cand)) {
      best.len = cand.length;
      best.moves = cand;
      if (best.len <= TARGET_LEN) streamAbort = true;
    }
  };
  dfs1o(state.twist0, state.flip0, state.slice0, 0, d1, -1, state.path1, onState, 0);
  state.lastComplete = !streamAbort;
  return best;
}

function enumLevel(view, state, d1, best) {
  const cube = view.cube;
  const fresh = [];
  const path1 = state.path1;
  dfs1(state.twist0, state.flip0, state.slice0, 0, d1, -1, path1, (path, depth) => {
    const key = path.slice(0, depth).join(',');
    if (!state.seen.has(key)) {
      state.seen.add(key);
      fresh.push(path.slice(0, depth));
    }
    return !abortFlag && best.len > TARGET_LEN;
  });
  if (abortFlag) return best;
  const stateSeen = new Set();
  const path2 = new Array(22);
  for (const sol of fresh) {
    const g = applyMoves(cube, sol);
    const c = g1Coords(g);
    const key = (c.cp * 40320 + c.ep) * 24 + c.sp;
    if (stateSeen.has(key)) continue;
    stateSeen.add(key);
    const h = h2(c.cp, c.ep, c.sp);
    if (d1 + h < state.minLB) state.minLB = d1 + h;
    const d2 = meetGet(key);
    if (d2 < 0 || d1 + d2 >= best.len) continue;
    // Reconstruct: one phase-2 DFS for this state, capped tightly.
    const savedLimit = nodeLimit;
    nodeLimit = nodes + 3000000;
    abortFlag = false;
    const sol2 = phase2(c.cp, c.ep, c.sp, d2, path2);
    nodeLimit = savedLimit;
    abortFlag = nodes >= nodeLimit;
    if (!sol2) continue;
    const candView = mergeMoves(sol, sol2);
    const cand = view.back(candView);
    if (cand.length < best.len && solvesCube(state.origCube, cand)) {
      best = { len: cand.length, moves: cand };
      if (best.len <= TARGET_LEN) return best;
    }
  }
  return best;
}

function makeJob(id, text) {
  const base = fromFacelets(text);
  const rotZ = rotatedCubeFromString(text, ROTZ_PERM, ROTZ_RENAME);
  const rotX = rotatedCubeFromString(text, ROTX_PERM, ROTX_RENAME);
  const views = [
    { cube: base, back: (s) => s },
    { cube: inverseCube(base), back: (s) => invertMoves(s) },
    { cube: rotZ, back: (s) => relabelMoves(s, ROTZ_BACK) },
    { cube: inverseCube(rotZ), back: (s) => relabelMoves(invertMoves(s), ROTZ_BACK) },
    { cube: rotX, back: (s) => relabelMoves(s, ROTX_BACK) },
    { cube: inverseCube(rotX), back: (s) => relabelMoves(invertMoves(s), ROTX_BACK) },
  ];
  const states = views.map((v) => {
    const twist0 = encodeTwist(v.cube.co);
    const flip0 = encodeFlip(v.cube.eo);
    const spos = [];
    for (let i = 0; i < 12; i++) if (v.cube.ep[i] >= 8) spos.push(i);
    const slice0 = encodeSlicePos(spos);
    return {
      twist0, flip0, slice0,
      p1min: h1(twist0, flip0, slice0),
      seen: new Set(), path1: new Array(20), minLB: 100, origCube: base,
    };
  });
  return { id, text, base, views, states, best: { len: 100, moves: null } };
}

function jobRunLevel(job, vi, d1, cap) {
  if (job.best.len <= TARGET_LEN) return;
  if (d1 >= job.best.len) return;
  if (nodes >= nodeLimit) { abortFlag = true; return; }
  streamNodeCap = cap ? nodes + cap : 0;
  job.best = (d1 >= 13 ? enumLevelStream : enumLevel)(job.views[vi], job.states[vi], d1, job.best);
  streamNodeCap = 0;
}

function jobPhaseA(job) {
  for (let vi = 0; vi < 6 && job.best.len > TARGET_LEN; vi++) {
    for (let d1 = job.states[vi].p1min; d1 <= 11; d1++) jobRunLevel(job, vi, d1, 0);
  }
}
const FAMILY_PRIORITY = [1, 0, 4, 3, 5, 2];
const LEADER_CAP = 85000000;
const LEADER_GATE = 470000000;
const PROBE_CAP = 13000000;
const PROBE_MINLB = 17;
const PROBE_MAX = 3;
const PROBE_GATE = 440000000;
const PROBE_BUDGET = 45000000;
let probeSpent = 0;
function jobPhaseB(job) {
  if (job.best.len <= TARGET_LEN) return;
  const order = [0, 1, 2, 3, 4, 5].sort((a, b) =>
    (job.states[a].minLB - job.states[b].minLB) ||
    (FAMILY_PRIORITY.indexOf(a) - FAMILY_PRIORITY.indexOf(b)));
  // The leader view gets one capped level-13 sweep: historically it
  // holds the win for most cubes, and every observed win landed well
  // inside the cap. The gate keeps late cubes from being starved by
  // earlier cubes' sweeps on an expensive drawn set.
  if (nodes < LEADER_GATE) jobRunLevel(job, order[0], 13, LEADER_CAP);
  if (job.best.len <= TARGET_LEN) return;
  // Probe a few remaining views whose lower bound still allows a
  // shorter solution, under one shared probe budget for the whole
  // set; a probe that finds the target ends the cube, otherwise the
  // probe-era best stands.
  let probes = 0;
  for (let k = 1; k < 6 && probes < PROBE_MAX; k++) {
    const vi = order[k];
    if (job.states[vi].minLB > PROBE_MINLB) continue;
    if (nodes >= PROBE_GATE || probeSpent >= PROBE_BUDGET) break;
    const nb = nodes;
    jobRunLevel(job, vi, 13, PROBE_CAP);
    probeSpent += nodes - nb;
    probes++;
    if (job.best.len <= TARGET_LEN) return;
  }
}
function jobDive(job) {
  const order = [0, 1, 2, 3, 4, 5].sort((a, b) => job.states[a].minLB - job.states[b].minLB);
  for (let k = 0; k < 3 && job.best.len > TARGET_LEN; k++) jobRunLevel(job, order[k], 14, 60000000);
}

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const GLOBAL_BUDGET = Number(process.env.GBUDGET || 900000000);
nodes = 0;
nodeLimit = GLOBAL_BUDGET;
abortFlag = false;
const jobs = [];
for (const id of readdirSync(I).sort()) {
  const text = readFileSync(join(I, id, 'cube.txt'), 'utf8').trim();
  jobs.push(makeJob(id, text));
}
// Pass 1: every cube gets its cheap and mid-range search first, so no
// cube is starved by another cube's expensive chase.
for (const job of jobs) {
  jobPhaseA(job);
  jobPhaseB(job);
}
// Pass 2: complete the level-13 sweep for cubes still above target,
// worst first, in plain lower-bound order, while the budget allows.
{
  const needy = jobs.filter((j) => j.best.len > TARGET_LEN)
                    .sort((a, b) => b.best.len - a.best.len);
  for (const job of needy) {
    const order = [0, 1, 2, 3, 4, 5].sort((a, b) => job.states[a].minLB - job.states[b].minLB);
    for (const vi of order) {
      if (job.best.len <= TARGET_LEN) break;
      if (job.states[vi].lastComplete) continue;
      if (nodes > 520000000) break;
      jobRunLevel(job, vi, 13, 45000000);
    }
  }
}
// No level-14 dives: at every affordable cap they returned nothing,
// and the runtime they eat endangers the whole set on the server.
for (const job of jobs) {
  let sol = job.best.moves;
  if (!sol) {
    nodeLimit = nodes + 25000000;
    abortFlag = false;
    sol = solveCube(job.base);
    if (!sol) {
      nodeLimit = nodes + FALLBACK_NODES;
      abortFlag = false;
      sol = fallbackSolve(job.base);
    }
    nodeLimit = GLOBAL_BUDGET;
  }
  const out = sol ? sol.map(moveName).join(' ') : '';
  mkdirSync(join(O, job.id), { recursive: true });
  writeFileSync(join(O, job.id, 'solution.txt'), out + '\n');
}
