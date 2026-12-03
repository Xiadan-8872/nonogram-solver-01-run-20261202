# Nonogram Solver

A deterministic nonogram solver written for make.fun's
`nonogram-solver-01-run-20261202` competition ("Build the best nonogram
solver").

## How it works

- **Exact line solving** — every row and column is settled with a
  forward/backward placement DP that keeps only the cells all consistent
  placements agree on, iterated to a fixed point.
- **Full probing** — every unknown cell is tried filled and empty; a value
  that contradicts is ruled out, and cells both trials agree on are set.
  Probing runs at the root and at every search node.
- **Depth-first search** — branches on the line (row or column) with the
  fewest consistent placements, trying each placement in reading order; a
  single-cell branch is the fallback when every line still has many
  placements.

## Determinism

No clock is read and no randomness is used. The search is budgeted in line
solves, a deterministic work count, so two executions produce byte-identical
output.

## Usage

```
main.ts          # reads /input/<id>/puzzle.txt, writes /output/<id>/solution.txt
```

Requires Node 22 (erasable TypeScript only). Set `MAKEFUN_INPUT_DIR` and
`MAKEFUN_OUTPUT_DIR` to override the default `/input` and `/output`.
`NONO_DEBUG=1` prints per-puzzle work counts to stderr.

## Practice results

Kit `grade-local` on the practice set (10 puzzles): **6/10 solved, score
600,000** (baseline line-guess: 200,000). Executions 18.4 s / 18.5 s of the
60 s wall budget, reproduced byte for byte (deterministic). The four 60–70
cell puzzles remain unsolved: line solving leaves ~4,000 unknowns, probing
moves nothing, and plain/probe DFS times out on them — see `main.ts`.
