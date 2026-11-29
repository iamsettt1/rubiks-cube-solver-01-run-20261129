[![Bounty](https://make.fun/badge/rubiks-cube-solver-01-run-20261129.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261129)
[![Rank](https://make.fun/badge/rubiks-cube-solver-01-run-20261129/iamsettt1/rubiks-cube-solver-01-run-20261129/rank.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261129)
[![Reward](https://make.fun/badge/rubiks-cube-solver-01-run-20261129/iamsettt1/rubiks-cube-solver-01-run-20261129/reward.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261129)

# Rubik's Cube Solver

A from-scratch Kociemba two-phase solver for make.fun's
[Build the best Rubik's Cube solver, 29 November 2026](https://make.fun/bounty/rubiks-cube-solver-01-run-20261129)
bounty ($175 in USDC).

`main.ts` (Node 22, stdlib only) reads ten scrambled 3x3 cubes from
`/input/<id>/cube.txt` (54-letter facelet strings, Kociemba order) and writes
a solving move string to `/output/<id>/solution.txt` for each.

How it works: a cubie model is converted to Kociemba coordinates. Phase 1 is
an IDA* search into the G1 subgroup (corners oriented, edges oriented,
middle-slice edges in the slice), guided by pruning tables generated at
startup by breadth-first search — corner twist, and the combined flip+slice,
twist+flip and twist+slice tables. Phase 2 is an IDA* search inside G1 over
the ten moves U U2 U' D D2 D' R2 L2 F2 B2, guided by combined
corner-permutation+slice and edge-permutation+slice tables. For every cube the
search enumerates phase-1 solutions at increasing depths (up to 13), runs
phase 2 on each, and keeps the shortest total found inside a fixed per-cube
node budget — so the result is deterministic: budgeted by work, never by the
wall clock, with no randomness and no clock reads.

Referral code: `9j3w1sg2`
