# The online bichromatic empty polygon game

[Game.lean](Game.lean) states the rules in the real plane. [Results.lean](Results.lean) imports both strategies together and prints the principal statements. The game theorems belong to the namespace `Polygon`.

```lean
theorem speed_iff (k : ℕ) (hk : 3 ≤ k) : (∃ s, Wins s k) ↔ 6 ≤ k
theorem exact_speed_iff (k : ℕ) (hk : 3 ≤ k) :
    (∃ (s : ℕ) (σ : Strategy), 1 < s ∧ Full s σ ∧ Defends (fun _ => s) k σ) ↔ 6 ≤ k
```

The game begins empty. All played points must be distinct with no three collinear. A hole has exactly the specified Maker vertices in convex position and its real convex hull meets the whole board exactly there. Maker wins before Breaker's next batch. A strategy is a function of the history and, for Breaker, the current Maker point. The definitions quantify over every finite prefix. Both sides can use classical choice.

## Replay offline

Use [Lean 4.34.1, 24 September 2026](https://github.com/leanprover/lean4/releases/tag/v4.34.1) and a precompiled checkout of [Mathlib d13f23b7, 24 September 2026](https://github.com/leanprover-community/mathlib4/commit/d13f23b723b8a846827a245b89c10fc7d3f11612) including its dependency packages. The toolchain is pinned in `lean-toolchain`. From the folder containing `paper.tex`, pass the directory whose children include `mathlib` and its siblings. Relative paths are resolved from the calling directory.

```bash
./lean/check.sh /path/to/.lake/packages
```

The script checks the module list against every Lean source and elaborates all 65 game modules and one independent supplement in order, one process at a time. It uses one worker, nice level 15, a 7,000,000 KiB virtual-memory cap and warnings as errors. It never invokes Lake or writes into the packages. Outputs go to `lean/.check/`. The script rebuilds each local dependency before its first use. Every module prints selected axiom dependencies. The script rejects an unexpected list. The replay reports only `propext`, `Classical.choice` and `Quot.sound`. No external solver or oracle supplies proof steps.

## Proof guide

| Modules | What they prove |
|---|---|
| Game, Reduction, Axis, Far, Near, Shield | Online rules, reduction to triangle hits, signed directions, compact bounds away from the pole and uniform coverage near it. |
| Lines, Placement, Kits, Station, Collision, Layout, Frame, Upper, Fill | Legal guard placements, prepared replacements, handling an arrival on a single occupied line. `four_replies` fixes one strategy for all sizes at least six. `pad` preserves the invariant under extra replies. |
| Play, Generic, Concurrency, Counting, Square, Join, Array, Sites, Merge, Dense | Finite histories, legal generic translations and a recursive collection of Maker midpoints. `dense` gives arbitrarily large edge count per row on average. |
| Edges, Secure, Weight, Many | Pivot about the midpoints and protect lines with a weighted choice. `many` produces arbitrarily many secured lines per row on average. |
| Polygon, Extension, Thin, Fan, Lift, Lower, Threshold | A surviving quadrilateral extends to a pentagon. Perturbation and a two-hit bound force a survivor. `pentagon` and `speed_iff` finish the main proof independently of the subsequent direction argument. |
| Quota, Rows, Colored, Prescribed, Stars, StarWeight, Protect, Stock, Finish, Complete, Catalog | Request many lines by direction, protect their shared right endpoints, and count losses while completing rows. |
| Spoiled, Branches, Directions | `directions` proves the common-vertex conclusion under the hypothetical defense, for any nonempty finite family of open ray conditions admitting witnesses from zero with nonzero horizontal component. |
| Six, ExtendSix, Split, Chart, Cones, Panorama, Opening, Press, FirstSplit, Stage, SecondSplit, Hexagon | Split the common vertex twice. The open perturbations are chosen legally after replies. `two_fail` proves that two replies cannot prevent a hexagon. |
| Determination, Strategies, Results | Paste winning subtrees into a single strategy. `maker_small`, `maker_six` and `Forces.finite` give a finite win on every trace under the specified caps. `scheduled_iff`, `exact_four`, `exact_speed_iff` and `hexagon_minimum` state the combined consequences. |

`Cage` is an auxiliary intersection of closed half-planes. The only bridge needed is `hull_cage`, proved by convexity. The winning condition itself uses Mathlib's `convexHull ℝ`. No general-position assumption is imposed on future moves beyond the game rules.

[PaperChecks.lean](PaperChecks.lean) collects extra calculations from the paper in the `Speed` namespace. It imports only `Game`. The [audit](../AUDIT.md) identifies the steps that still rely on hand proofs.

The threshold resolves the constant-speed existence question in [Džuklevski et al., v2, 16 March 2026, p. 22](https://arxiv.org/pdf/2505.15366v2#page=22). The minimum integer speed at six remains either three or four. No fractional-rate conversion is asserted here.
