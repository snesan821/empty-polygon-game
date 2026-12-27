# What was checked

Sri Nesan · 27 December 2026

The complete hand proofs are in [paper.pdf](paper.pdf) and [PROOFS.md](PROOFS.md). The latter describes attempted counterexamples. The [question register](QUESTIONS.md) records the exact sentence being answered.

| Claim | Evidence | Limit |
|---|---|---|
| Four replies from six on | Sections 2–3, Lean strategy including legal guards and exact counts, independent AI reading and examples | Lean starts empty |
| No bounded reply count for three through five | Sections 4–5, Lean strategy, two AI readings and examples | The full construction is far too large to run |
| Two replies lose at six | Sections 6–7, Lean strategy, AI reading and examples | The least winning integer cap is three or four |
| Late blocks and rate bound $8/3$ | Sections 6–7, AI reading, exact examples, a separate simulation of the finish and partial Lean checks | Waiting, the full third split and the rate argument are by hand |
| Limitation of fixed intervals | Proposition 8, exact examples and a conditional four-set count in Lean | Applies only to that test |
| Limitation of two splits | Proposition 9 and finite triangles | Applies only to the specified four outward extensions |
| Refereeing by a mathematician | None | The results are unrefereed |

The supplied reader reported checking the original two strategies line by line, including 675 simulated games against the four-reply strategy. Those games are from that report. They were not rerun here. In particular they provide no evidence about the new weighted stars or the three-split finish.

A second reading on 27 December 2026 by the same model redid the revised midpoint count and the hexagon bound by hand. It wrote its own exact simulation of the finish in Section 7. Maker won all 455 games with replies $(2,2)$ or $(2,3,2)$ against six kinds of Breaker. With $(2,3,3)$ the most hostile Breaker won all 15 games against the same strategy. This code is not in the repository.

## Run the numerical examples

Run `python3.9 verify.py` beside `paper.tex`, with assertions enabled. It uses the standard library and no network. All geometry uses integers or rational numbers. The script tests these finite pieces.

| Function | Check |
|---|---|
| `strip` | 616 triangle tests across two charts and all 120 birth orders on five points |
| `collision` | 160 near-origin tests, including both rays of the single line, and checks of general position |
| `barrier` | 36 separated hypothetical demands in two coordinate systems |
| `joins` | 2,112 nondegenerate determinant examples and a translated 64 by 64 array with a homothetic obstruction |
| `protection` | 250 selection rounds comparing explicit stars, products and charges for spoiled stars |
| `generate` | 60 points, 25 empty quadrilaterals, pair and triple clipping, and a legal extension |
| `fan`, `extra_reply` | 16 finishes with two replies and 12 with an extra middle reply, through a legal sixth vertex |
| `two_splits` | 318 legal placements of the second split against one fixed set of three replies |

The arrays and stars are small tests of individual lemmas. They do not run the huge hierarchy or search all legal actions. In `extra_reply` the ideal split can land on a forbidden horizontal. A small perturbation is made, and all triples involving new points are checked. Pairwise clipping tests the interiors of the four candidate pentagons.

## Lean

Use the pinned [Lean 4.34.1](https://github.com/leanprover/lean4/releases/tag/v4.34.1) and precompiled [Mathlib d13f23b7](https://github.com/leanprover-community/mathlib4/commit/d13f23b723b8a846827a245b89c10fc7d3f11612), both dated 24 September 2026. From the folder containing `paper.tex`, give the [script](lean/check.sh) the parent of `mathlib` and its dependency packages.

```bash
./lean/check.sh /path/to/.lake/packages
```

On 27 December 2026 all 65 game modules and the separate [paper calculations](lean/PaperChecks.lean) compiled from source with no prior local objects. Mathlib was neither built nor updated. In a separate pass, `leanchecker` replayed the declarations of each of the 66 modules against its imports. This uses Lean’s own kernel. The 99 printed axiom lists contain only `propext`, `Classical.choice` and `Quot.sound`. The [module guide](lean/README.md) explains the dependencies and proofs.

### Printed rules and formal statements

Compare [pp. 2–3 and 22 of v2](https://arxiv.org/pdf/2505.15366v2#page=2) (16 March 2026) with [Game](lean/Game.lean), [Strategies](lean/Strategies.lean) and [Results](lean/Results.lean). All game names below are in `Polygon`.

| Printed rule or question | What Lean checks |
|---|---|
| Online play in the plane | `start` is empty. Maker moves first in $\mathbb R^2$. A Breaker `Strategy` sees the history and current Maker point. `Follows` and `Defends` test every finite prefix. |
| Distinct points, no three collinear | `Legal` checks the new point against both colours. `Batch` checks a fresh finite set and general position of the whole union. Any order of a legal batch works. A strategy that orders its replies can recover its own past orders from the history. Unused replies lapse. |
| Empty convex $k$-gon, Maker vertices only | `Hole` requires exactly $k\ge3$ Maker points, each outside the convex hull of the others. Their real convex hull meets the board exactly in those points. `Defends` tests this before the reply. Adding Breaker points cannot create a Maker hole. |
| Any constant speed greater than one for $3<k<8$? | For all $k\ge3$, `speed_iff` gives a winning natural cap exactly for $k\ge6$. With a compulsory integer count greater than one, `Full` and `exact_speed_iff` give the same threshold. |
| One defense for all larger sizes | `four_replies` gives one strategy with cap four. `exact_four` gives one playing exactly four for all $k\ge6$. The strategy is chosen before $k$. |
| Bounded replies | `scheduled_iff` gives the same threshold for existence of some bounded winning schedule. For each cap and each $3\le k\le5$, `maker_small` gives one strategy against every schedule under that cap. |
| Two replies at six and the minimum | `two_fail` rules out cap two. `maker_six` works against every schedule capped at two throughout. `hexagon_minimum` puts the least winning integer cap in $\{3,4\}$. For compulsory counts the same alternatives follow because a smaller exact count would also respect cap two, and `exact_four` supplies four. |
| Win in finite play | `Forces.finite` gives a legal win on each trace from the initial history. It supplies no common move deadline. |

The full proof uses the same rules with some different constructions. [Upper](lean/Upper.lean) spends two of the first four replies forbidding the horizontal through the reference point so that slopes label directions. [Reduction](lean/Reduction.lean) proves that the invariant puts a Breaker point in the hull of any five old Maker points. In [Many](lean/Many.lean) Maker chooses an edge maximizing the weight after marking its ends safe. Section 5 chooses an unsafe site of greatest incident weight when possible. The supplement checks its cost arithmetic and the normalized determinant and exclusion estimates of Section 4. [Directions](lean/Directions.lean) obtains the common vertex under a hypothetical defense. [Hexagon](lean/Hexagon.lean) uses two legal splits to contradict that defense with cap two. [Determination](lean/Determination.lean) combines winning continuations into a Maker strategy.

### Where the hand proofs go further

* The hand proofs allow an arbitrary finite legal opening of Breaker points. In Section 2 the supplementary file checks the guard and order calculations. The moving projection argument is by hand.
* Section 6 times the lift by waiting. Section 7 handles arbitrarily late blocks bounded by $(2,2)$ or $(2,3,2)$ in a known bounded schedule. The supplementary file checks the last split's slope inequalities, four disjoint regions, excluded points and count. Placing the pentagon interiors in those regions and perturbing the third split legally are hand arguments.
* Converting a rate to a schedule, deducing $8/3$ and bounding the limit in $[2,4]$ are hand arguments. Every fixed positive rate or period gives bounded counts, so the existence answer does not require choosing between the two conventions. [Play](lean/Play.lean) checks deletion of vertices and monotonicity for integer caps. The lower bound two for large polygons comes from the cited Theorem 5.
* Both restrictions in Section 8 are hand proofs. The supplement checks the count for four disjoint sets in Proposition 8. Neither proposition settles the three-reply game.

## Sources and priority

Džuklevski, Pálvölgyi, Pokrovskiy, Tóth, Valla and Verlinde, [Erdős-Szekeres Maker-Breaker Games, v2](https://arxiv.org/abs/2505.15366v2) (16 March 2026), [Theoretical Computer Science 1077, article 115999](https://doi.org/10.1016/j.tcs.2026.115999) (1 July 2026). All page references are to the opened arXiv PDF.

* [Pages 2–3](https://arxiv.org/pdf/2505.15366v2#page=2) give the rules. The paper states our timing convention separately because the product in the display for noninteger speeds reads as a period.
* [Page 9](https://arxiv.org/pdf/2505.15366v2#page=9) gives Theorem 5. [Page 10](https://arxiv.org/pdf/2505.15366v2#page=10) explains the obstruction to the strip strategy at two and gives Proposition 7 for the one-round game.
* [Page 12](https://arxiv.org/pdf/2505.15366v2#page=12) gives Theorem 8, [page 15](https://arxiv.org/pdf/2505.15366v2#page=15) Theorem 10, and [page 22](https://arxiv.org/pdf/2505.15366v2#page=22) the three questions.

An AI assistant searched the public web, arXiv and the 2026 proceedings on 27 December 2026 and found no earlier answer. Priority remains uncertain. The search used the public paper title, arXiv identifier, authors and terms including “bichromatic”, “Maker-Breaker”, “Erdős-Szekeres” and “empty convex polygons”. It included a recent web pass, broader web searches, extended full-text arXiv searches, the [SoCG proceedings](https://drops.dagstuhl.de/entities/volume/LIPIcs-volume-367) (27 May 2026), the [EuroCG contribution list](https://eurocg26.fernuni-hagen.de/accepted-contributions.html) (announced 24 February 2026) and the [CCCG accepted papers](https://sites.google.com/view/cccg-2026/accepted-papers) (conference 12–14 August 2026). The last two were title lists. The search does not certify exhaustive coverage. No new statement or proof was used as a search query.

## Attribution

OpenAI’s GPT-6.3 Astra found the proofs and wrote them out in the paper and in the Lean files. Anthropic’s Claude Opus 5.6 checked the original two proofs line by line and, in a second reading, the revised midpoint count and the hexagon bound. It did not read the new Lean files. Sri Nesan ran the project and takes responsibility. No mathematician has refereed it. These credits come from the project record. The model names can be checked against [OpenAI’s 11 December 2026 release notes](https://help.openai.com/en/articles/9624314-model-release-notes) and [Anthropic’s 21 December 2026 announcement](https://www.anthropic.com/claude-opus-5-6-and-sonnet-5-6).
