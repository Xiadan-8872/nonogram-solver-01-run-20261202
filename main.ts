// Nonogram solver for make.fun's "Build the best nonogram solver, 2 December 2026".
//
// One program, main.ts at the repository root (Node 22, erasable TypeScript
// only: no enums, no parameter properties, no namespaces). It reads every
// instance under /input/<id>/puzzle.txt and writes /output/<id>/solution.txt,
// '#' filled and '.' empty, one line a row.
//
// Method: exact line solving (forward/backward placement DP) to a fixed
// point, then full probing (every unknown cell tried both ways), then
// depth-first search that probes at every node. At every node the search
// branches on the line (row or column) with the fewest consistent
// placements, trying each placement in reading order: one placement settles
// a whole row or column at once. Probing is what collapses the wide
// ambiguous core of the big puzzles (plain line solving plus single-cell
// branching times out on them). When every candidate line still has many
// placements, it falls back to a single-cell branch. No clock is read and
// no randomness is used anywhere: the search is budgeted in line solves, a
// deterministic work count, so two executions produce byte-identical output.
//
// Budgeting: one global work budget (line solves) is shared across the set's
// 10 puzzles. Easy puzzles finish cheaply and leave their share to the hard
// ones; a puzzle that exhausts its share is answered with its best partial
// grid (valid format, zero points) and the solver moves on instead of timing
// the whole set out.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

type Clue = number[];
type Puzzle = { width: number; height: number; rows: Clue[]; cols: Clue[] };

// ---------------------------------------------------------------- parsing

function parsePuzzle(text: string): Puzzle {
  const lines = text.split('\n');
  const [width, height] = lines[0]!.trim().split(/\s+/).map(Number);
  const rows: Clue[] = [];
  const cols: Clue[] = [];
  for (let y = 0; y < height!; y++) {
    const s = (lines[1 + y] ?? '0').trim();
    rows.push(s === '0' || s === '' ? [] : s.split(/\s+/).map(Number));
  }
  for (let x = 0; x < width!; x++) {
    const s = (lines[1 + height! + x] ?? '0').trim();
    cols.push(s === '0' || s === '' ? [] : s.split(/\s+/).map(Number));
  }
  return { width: width!, height: height!, rows, cols };
}

function gridText(puzzle: Puzzle, grid: Int8Array): string {
  const out: string[] = [];
  for (let y = 0; y < puzzle.height; y++) {
    let row = '';
    for (let x = 0; x < puzzle.width; x++) row += grid[y * puzzle.width + x] === FILLED ? '#' : '.';
    out.push(row);
  }
  return out.join('\n') + '\n';
}

// ------------------------------------------------------------- line solver
//
// solveLine settles one line exactly: it weighs every placement of the clue's
// blocks that agrees with the cells already known, and writes into `out` the
// cells every such placement agrees on. It answers false when no placement
// fits (a contradiction). Work is O(length x blocks), in two DP passes:
//
//   fwd[j][i]  blocks 0..j-1 fit in line[0..i)
//   bwd[j][i]  blocks j..k-1 fit in line[i..L)
//
// A cell may be empty when some split of the blocks leaves it uncovered, and
// may be filled when some block covers it with both sides fitting.

function solveLine(line: Int8Array, clue: Clue, out: Int8Array): boolean {
  const L = line.length;
  const k = clue.length;
  const emptyBefore = new Int32Array(L + 1);
  const filledBefore = new Int32Array(L + 1);
  for (let i = 0; i < L; i++) {
    emptyBefore[i + 1] = emptyBefore[i] + (line[i] === EMPTY ? 1 : 0);
    filledBefore[i + 1] = filledBefore[i] + (line[i] === FILLED ? 1 : 0);
  }
  const noEmpty = (a: number, b: number): boolean => emptyBefore[b]! - emptyBefore[a]! === 0;
  const noFilled = (a: number, b: number): boolean => filledBefore[b]! - filledBefore[a]! === 0;

  const W1 = L + 1;
  const fwd = new Uint8Array((k + 1) * W1);
  for (let i = 0; i <= L; i++) fwd[i] = noFilled(0, i) ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1]!;
    for (let i = 1; i <= L; i++) {
      let ok = fwd[j * W1 + i - 1] === 1 && line[i - 1] !== FILLED;
      const s = i - len;
      if (!ok && s >= 0 && noEmpty(s, i)) {
        if (j === 1) ok = fwd[s] === 1;
        else ok = s >= 1 && line[s - 1] !== FILLED && fwd[(j - 1) * W1 + s - 1] === 1;
      }
      fwd[j * W1 + i] = ok ? 1 : 0;
    }
  }
  if (fwd[k * W1 + L] !== 1) return false;

  const W2 = L + 2;
  const bwd = new Uint8Array((k + 1) * W2);
  for (let i = 0; i <= L; i++) bwd[k * W2 + i] = noFilled(i, L) ? 1 : 0;
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j]!;
    for (let i = L - 1; i >= 0; i--) {
      let ok = line[i] !== FILLED && bwd[j * W2 + i + 1] === 1;
      const e = i + len;
      if (!ok && e <= L && noEmpty(i, e)) {
        if (j === k - 1) ok = bwd[k * W2 + e] === 1;
        else ok = e < L && line[e] !== FILLED && bwd[(j + 1) * W2 + e + 1] === 1;
      }
      bwd[j * W2 + i] = ok ? 1 : 0;
    }
  }

  const canEmpty = new Uint8Array(L);
  for (let c = 0; c < L; c++) {
    if (line[c] === FILLED) continue;
    for (let j = 0; j <= k; j++) {
      if (fwd[j * W1 + c] === 1 && bwd[j * W2 + c + 1] === 1) {
        canEmpty[c] = 1;
        break;
      }
    }
  }
  // fillMark[s]++ / fillMark[e]-- marks the cells some block can cover.
  const fillMark = new Int32Array(L + 1);
  for (let j = 0; j < k; j++) {
    const len = clue[j]!;
    for (let s = 0; s + len <= L; s++) {
      if (!noEmpty(s, s + len)) continue;
      const left = j === 0 ? fwd[s] === 1 : s >= 1 && line[s - 1] !== FILLED && fwd[j * W1 + s - 1] === 1;
      if (!left) continue;
      const e = s + len;
      const right =
        j === k - 1 ? bwd[k * W2 + e] === 1 : e < L && line[e] !== FILLED && bwd[(j + 1) * W2 + e + 1] === 1;
      if (!right) continue;
      fillMark[s]!++;
      fillMark[e]!--;
    }
  }
  let run = 0;
  for (let c = 0; c < L; c++) {
    run += fillMark[c]!;
    if (line[c] === FILLED || line[c] === EMPTY) {
      out[c] = line[c]!;
      continue;
    }
    const canFill = run > 0;
    const emptyOk = canEmpty[c] === 1;
    if (!canFill && !emptyOk) return false;
    out[c] = canFill && emptyOk ? UNKNOWN : canFill ? FILLED : EMPTY;
  }
  return true;
}

// ------------------------------------------------------------ propagation

type Status = 'solved' | 'stuck' | 'contradiction';

// Line solving to a fixed point on `grid` (changed in place). Only dirty
// lines are re-solved; a line that changes dirties every line crossing it.
// `budget` counts line solves; hitting it stops with 'stuck'.
function propagate(
  puzzle: Puzzle,
  grid: Int8Array,
  budget: { used: number; cap: number },
  dirtyRows?: Uint8Array,
  dirtyCols?: Uint8Array,
): Status {
  const W = puzzle.width;
  const H = puzzle.height;
  const rowDirty = dirtyRows ?? new Uint8Array(H).fill(1);
  const colDirty = dirtyCols ?? new Uint8Array(W).fill(1);
  const rowBuf = new Int8Array(W);
  const rowOut = new Int8Array(W);
  const colBuf = new Int8Array(H);
  const colOut = new Int8Array(H);
  for (let more = true; more; ) {
    more = false;
    for (let y = 0; y < H; y++) {
      if (!rowDirty[y]) continue;
      rowDirty[y] = 0;
      let unknown = 0;
      for (let x = 0; x < W; x++) {
        rowBuf[x] = grid[y * W + x]!;
        if (rowBuf[x] === UNKNOWN) unknown++;
      }
      if (unknown === 0) continue;
      if (++budget.used > budget.cap) return 'stuck';
      if (!solveLine(rowBuf, puzzle.rows[y]!, rowOut)) return 'contradiction';
      for (let x = 0; x < W; x++) {
        if (rowOut[x] !== rowBuf[x]) {
          grid[y * W + x] = rowOut[x]!;
          colDirty[x] = 1;
          more = true;
        }
      }
    }
    for (let x = 0; x < W; x++) {
      if (!colDirty[x]) continue;
      colDirty[x] = 0;
      let unknown = 0;
      for (let y = 0; y < H; y++) {
        colBuf[y] = grid[y * W + x]!;
        if (colBuf[y] === UNKNOWN) unknown++;
      }
      if (unknown === 0) continue;
      if (++budget.used > budget.cap) return 'stuck';
      if (!solveLine(colBuf, puzzle.cols[x]!, colOut)) return 'contradiction';
      for (let y = 0; y < H; y++) {
        if (colOut[y] !== colBuf[y]) {
          grid[y * W + x] = colOut[y]!;
          rowDirty[y] = 1;
          more = true;
        }
      }
    }
  }
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) return 'stuck';
  return verify(puzzle, grid) ? 'solved' : 'contradiction';
}

function verify(puzzle: Puzzle, grid: Int8Array): boolean {
  const W = puzzle.width;
  const H = puzzle.height;
  for (let y = 0; y < H; y++) {
    if (!clueEquals(lineClue(grid, y * W, W, 1), puzzle.rows[y]!)) return false;
  }
  for (let x = 0; x < W; x++) {
    if (!clueEquals(lineClue(grid, x, H, W), puzzle.cols[x]!)) return false;
  }
  return true;
}

function lineClue(grid: Int8Array, start: number, n: number, step: number): number[] {
  const out: number[] = [];
  let run = 0;
  for (let i = 0; i < n; i++) {
    const c = grid[start + i * step]!;
    if (c === FILLED) run++;
    else if (run > 0) {
      out.push(run);
      run = 0;
    }
  }
  if (run > 0) out.push(run);
  return out;
}

function clueEquals(a: number[], b: number[]): boolean {
  if (a.length !== b.length) return false;
  for (let i = 0; i < a.length; i++) if (a[i] !== b[i]) return false;
  return true;
}

// ----------------------------------------------------------------- probing
//
// Probing on `grid` (changed in place): line solving, then each unknown cell
// tried filled and empty; a value that contradicts is ruled out (the other
// set), the cells both trials agree on are set, and it goes on until a full
// pass moves nothing. Hitting the budget cap stops with 'stuck' but keeps
// every cell proven so far, so capped probing is never wasted work.

function trial(
  puzzle: Puzzle,
  grid: Int8Array,
  cell: number,
  value: number,
  budget: { used: number; cap: number },
): { grid: Int8Array; status: Status } {
  const g = grid.slice();
  g[cell] = value;
  const W = puzzle.width;
  const H = puzzle.height;
  const dr = new Uint8Array(H);
  const dc = new Uint8Array(W);
  dr[((cell / W) | 0)] = 1;
  dc[cell % W] = 1;
  const status = propagate(puzzle, g, budget, dr, dc);
  return { grid: g, status };
}

function probe(puzzle: Puzzle, grid: Int8Array, budget: { used: number; cap: number }): Status {
  let status = propagate(puzzle, grid, budget);
  if (status !== 'stuck' || budget.used > budget.cap) return status;
  for (let moved = true; moved; ) {
    moved = false;
    for (let cell = 0; cell < grid.length; cell++) {
      if (grid[cell] !== UNKNOWN) continue;
      if (budget.used > budget.cap) return 'stuck';
      const a = trial(puzzle, grid, cell, FILLED, budget);
      if (a.status === 'solved') {
        grid.set(a.grid);
        return 'solved';
      }
      const b = trial(puzzle, grid, cell, EMPTY, budget);
      if (budget.used > budget.cap) return 'stuck';
      if (a.status === 'contradiction' && b.status === 'contradiction') return 'contradiction';
      let changed = false;
      if (a.status === 'contradiction') {
        grid.set(b.grid);
        changed = true;
      } else if (b.status === 'contradiction') {
        grid.set(a.grid);
        changed = true;
      } else {
        for (let i = 0; i < grid.length; i++) {
          if (grid[i] === UNKNOWN && a.grid[i] !== UNKNOWN && a.grid[i] === b.grid[i]) {
            grid[i] = a.grid[i]!;
            changed = true;
          }
        }
        if (changed) {
          status = propagate(puzzle, grid, budget);
          if (status !== 'stuck') return status;
        }
      }
      if (changed) moved = true;
    }
  }
  return 'stuck';
}

// ------------------------------------------------------------------ search
//
// Depth-first search. At every node the grid is settled by propagation, then
// the search branches on the line (row or column) with the fewest consistent
// placements: trying one placement of a line settles a whole row or column
// at once, which is far stronger than guessing single cells in the wide
// ambiguous core of the big puzzles. When every candidate line still has
// many placements, it falls back to a single-cell branch (the first unknown
// cell of the line with the fewest unknowns). Placements are tried in
// reading order and FILLED before EMPTY, so the run is deterministic. The
// search is iterative (explicit stack) so deep trees cannot overflow the
// call stack.

function enumPlacements(line: Int8Array, clue: Clue, cap: number): Int8Array[] {
  const L = line.length;
  const k = clue.length;
  const out: Int8Array[] = [];
  const cur = new Int8Array(L);
  let steps = 0;
  const STEP_CAP = 20000;
  function rec(j: number, pos: number): void {
    if (out.length >= cap || ++steps > STEP_CAP) return;
    if (j === k) {
      for (let i = pos; i < L; i++) if (line[i] === FILLED) return;
      const p = new Int8Array(L);
      for (let i = 0; i < L; i++) p[i] = cur[i] === FILLED ? FILLED : EMPTY;
      out.push(p);
      return;
    }
    const len = clue[j]!;
    let minRest = 0;
    for (let t = j + 1; t < k; t++) minRest += clue[t]! + 1;
    for (let s = pos; s + len + minRest <= L; s++) {
      let ok = true;
      for (let i = pos; i < s; i++) {
        if (line[i] === FILLED) {
          ok = false;
          break;
        }
      }
      if (!ok) break;
      for (let i = s; i < s + len; i++) {
        if (line[i] === EMPTY) {
          ok = false;
          break;
        }
      }
      if (!ok) continue;
      if (j < k - 1 && line[s + len] === FILLED) continue;
      for (let i = s; i < s + len; i++) cur[i] = FILLED;
      rec(j + 1, s + len + 1);
      for (let i = s; i < s + len; i++) cur[i] = 0;
      if (out.length >= cap || steps > STEP_CAP) return;
    }
  }
  rec(0, 0);
  return out;
}

type Branch =
  | { kind: 'cell'; cell: number }
  | { kind: 'line'; isRow: boolean; index: number; placements: Int8Array[] };

const MAX_LINE_BRANCH = 32;

// Pick the branch line: among a shortlist of candidate lines (fewest
// unknowns, plus tightest clues) take the one with the fewest placements.
// Returns null when the grid is fully assigned.
function chooseBranch(puzzle: Puzzle, grid: Int8Array): Branch | null {
  const W = puzzle.width;
  const H = puzzle.height;
  type Cand = { isRow: boolean; index: number; unknown: number; slack: number };
  const cands: Cand[] = [];
  for (let y = 0; y < H; y++) {
    let unknown = 0;
    for (let x = 0; x < W; x++) if (grid[y * W + x] === UNKNOWN) unknown++;
    if (unknown === 0) continue;
    const clue = puzzle.rows[y]!;
    let sum = 0;
    for (let i = 0; i < clue.length; i++) sum += clue[i]!;
    cands.push({ isRow: true, index: y, unknown, slack: W - sum - clue.length + 1 });
  }
  for (let x = 0; x < W; x++) {
    let unknown = 0;
    for (let y = 0; y < H; y++) if (grid[y * W + x] === UNKNOWN) unknown++;
    if (unknown === 0) continue;
    const clue = puzzle.cols[x]!;
    let sum = 0;
    for (let i = 0; i < clue.length; i++) sum += clue[i]!;
    cands.push({ isRow: false, index: x, unknown, slack: H - sum - clue.length + 1 });
  }
  if (cands.length === 0) return null;
  const shortlist: Cand[] = [];
  const byUnknown = cands.slice().sort((a, b) => a.unknown - b.unknown || (a.isRow ? 0 : 1) - (b.isRow ? 0 : 1));
  const bySlack = cands.slice().sort((a, b) => a.slack - b.slack || (a.isRow ? 0 : 1) - (b.isRow ? 0 : 1));
  for (const c of byUnknown.slice(0, 6)) shortlist.push(c);
  for (const c of bySlack.slice(0, 4)) {
    if (!shortlist.some((d) => d.isRow === c.isRow && d.index === c.index)) shortlist.push(c);
  }
  const rowBuf = new Int8Array(W);
  const colBuf = new Int8Array(H);
  let best: Branch | null = null;
  let bestCount = MAX_LINE_BRANCH + 1;
  for (const c of shortlist) {
    let placements: Int8Array[];
    if (c.isRow) {
      for (let x = 0; x < W; x++) rowBuf[x] = grid[c.index * W + x]!;
      placements = enumPlacements(rowBuf, puzzle.rows[c.index]!, MAX_LINE_BRANCH + 1);
    } else {
      for (let y = 0; y < H; y++) colBuf[y] = grid[y * W + c.index]!;
      placements = enumPlacements(colBuf, puzzle.cols[c.index]!, MAX_LINE_BRANCH + 1);
    }
    if (placements.length === 0) continue;
    if (placements.length < bestCount) {
      bestCount = placements.length;
      best = { kind: 'line', isRow: c.isRow, index: c.index, placements };
      if (bestCount <= 2) break;
    }
  }
  if (best !== null) return best;
  let bestCell = -1;
  let fewest = Infinity;
  for (let y = 0; y < H; y++) {
    let n = 0;
    let first = -1;
    for (let x = 0; x < W; x++) {
      if (grid[y * W + x] === UNKNOWN) {
        n++;
        if (first < 0) first = y * W + x;
      }
    }
    if (n > 0 && n < fewest) {
      fewest = n;
      bestCell = first;
    }
  }
  for (let x = 0; x < W; x++) {
    let n = 0;
    let first = -1;
    for (let y = 0; y < H; y++) {
      if (grid[y * W + x] === UNKNOWN) {
        n++;
        if (first < 0) first = y * W + x;
      }
    }
    if (n > 0 && n < fewest) {
      fewest = n;
      bestCell = first;
    }
  }
  return bestCell < 0 ? null : { kind: 'cell', cell: bestCell };
}

type Frame = { grid: Int8Array; branch: Branch; next: number; count: number };

function applyBranch(puzzle: Puzzle, frame: Frame, which: number): Int8Array {
  const child = frame.grid.slice();
  const b = frame.branch;
  if (b.kind === 'cell') {
    child[b.cell] = which === 0 ? FILLED : EMPTY;
    return child;
  }
  const p = b.placements[which]!;
  if (b.isRow) {
    for (let x = 0; x < puzzle.width; x++) child[b.index * puzzle.width + x] = p[x]!;
  } else {
    for (let y = 0; y < puzzle.height; y++) child[y * puzzle.width + b.index] = p[y]!;
  }
  return child;
}

function search(
  puzzle: Puzzle,
  start: Int8Array,
  budget: { used: number; cap: number },
): { solved: Int8Array | null; complete: boolean } {
  const root = start.slice();
  if (probe(puzzle, root, budget) === 'solved') return { solved: root, complete: true };
  if (budget.used > budget.cap) return { solved: null, complete: false };
  const stack: Frame[] = [];
  let current = root;
  for (;;) {
    if (budget.used > budget.cap) return { solved: null, complete: false };
    const branch = chooseBranch(puzzle, current);
    if (branch === null) return { solved: verify(puzzle, current) ? current : null, complete: true };
    const count = branch.kind === 'cell' ? 2 : branch.placements.length;
    stack.push({ grid: current, branch, next: 0, count });
    for (;;) {
      const top = stack[stack.length - 1]!;
      if (top.next >= top.count) {
        stack.pop();
        if (stack.length === 0) return { solved: null, complete: true };
        continue;
      }
      const child = applyBranch(puzzle, top, top.next);
      top.next++;
      // Settle the child by probing: at every node, not just line solving.
      // Probing is what collapses the wide ambiguous core; a plain
      // line-solve at the node leaves the search to thrash.
      const status = probe(puzzle, child, budget);
      if (budget.used > budget.cap) return { solved: null, complete: false };
      if (status === 'contradiction') continue;
      if (status === 'solved') return { solved: child, complete: true };
      current = child;
      break;
    }
  }
}

// -------------------------------------------------------------- per puzzle

function solvePuzzle(
  puzzle: Puzzle,
  budget: { used: number; cap: number },
): { grid: Int8Array; solved: boolean } {
  const grid = new Int8Array(puzzle.width * puzzle.height);
  const status = probe(puzzle, grid, budget);
  if (status === 'solved') return { grid, solved: true };
  if (status === 'contradiction' || budget.used > budget.cap) return { grid, solved: false };
  const r = search(puzzle, grid, budget);
  if (r.solved) return { grid: r.solved, solved: true };
  return { grid, solved: false };
}

// ------------------------------------------------------------------- main

const INPUT = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

// One wall budget for the whole set, counted in line solves. The solver
// never reads the clock: the same work always takes the same path.
const TOTAL_BUDGET = 500_000;
const budget = { used: 0, cap: TOTAL_BUDGET };
const DEBUG = process.env.NONO_DEBUG === '1';

const ids = readdirSync(INPUT).sort();
for (let i = 0; i < ids.length; i++) {
  const id = ids[i]!;
  const puzzle = parsePuzzle(readFileSync(join(INPUT, id, 'puzzle.txt'), 'utf8'));
  // Each puzzle may spend up to its fair share of what is left; puzzles
  // that finish cheap leave their share for the harder ones behind them.
  const left = ids.length - i;
  const cap = budget.used + Math.max(20_000, Math.floor((TOTAL_BUDGET - budget.used) / left));
  const per = { used: budget.used, cap };
  const before = per.used;
  const { grid, solved } = solvePuzzle(puzzle, per);
  budget.used = per.used;
  if (DEBUG) {
    console.error(`${id} ${puzzle.width}x${puzzle.height} solved=${solved} work=${per.used - before} total=${budget.used}`);
  }
  mkdirSync(join(OUTPUT, id), { recursive: true });
  writeFileSync(join(OUTPUT, id, 'solution.txt'), gridText(puzzle, grid));
}
