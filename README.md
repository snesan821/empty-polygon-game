# How fast must Breaker play?

Sri Nesan · 27 December 2026

Maker places points in the plane. After each move Breaker adds points of a different colour. No three points may lie on a line. Maker wants a convex polygon with all vertices her own and no other point of either colour inside. She wins as soon as she makes one.

**No fixed number of replies can stop an empty pentagon. Four replies stop every empty polygon with six or more vertices.** This settles the existence question on [page 22 of Džuklevski et al.](https://arxiv.org/pdf/2505.15366v2#page=22) (16 March 2026).

[Read the paper](paper.pdf) · [TeX source](paper.tex) · [Proofs and attacks](PROOFS.md) · [Lean proofs](lean/README.md) · [Checks and sources](AUDIT.md)

| Vertices | What Breaker needs |
|---|---|
| 3, 4, 5 | No finite speed suffices |
| 6 | Three or four at integer speeds. At a constant move rate the infimum lies in $[8/3,4]$ |
| 7 and up | Between two and four |

The lower bound for six comes from a timing result. Maker can win if the known reply schedule is bounded and arbitrarily late blocks of consecutive turns have at most $(2,2)$ or $(2,3,2)$ replies in order. Unused replies cannot be saved for later turns. The exact speed for six and the limit for large polygons are open here.

## Where to start

* **Four replies.** Two guards can hit a triangle even when one corner has yet to be played. One fixed reference point lets Breaker use the same argument in every direction. The table in Section 3 covers a move on the line through an old guard.
* **Five vertices.** Maker first plays midpoints. A second point then protects a whole line, because a third would be illegal. Moving the planned endpoints slightly turns those lines into thin quadrilaterals. One more move gives a pentagon.
* **Six vertices.** Maker keeps several quadrilaterals with a common vertex and different directions. Splitting that vertex twice or three times produces more disjoint pentagons than the remaining replies can spoil.

## Reproduce the checks

Run `python3.9 verify.py` with the standard library. The small examples take less than a minute here. Run `tectonic -X compile paper.tex` to rebuild the paper. With the [pinned dependencies](lean/README.md) compiled, run `./lean/check.sh /path/to/.lake/packages` here.

Lean proves the integer threshold and the three-or-four bound for six from an empty board. One strategy plays exactly four replies for all sizes from six up. Maker can force a pentagon against any bounded schedule and a hexagon against any schedule capped at two. The more general timing blocks, fractional rates, finite Breaker openings and bounds on the limit rely on hand proofs. The lower bound of two for larger polygons comes from [Theorem 5, p. 9](https://arxiv.org/pdf/2505.15366v2#page=9) (16 March 2026). The [audit](AUDIT.md) gives the scope of each check and the search record. [QUESTIONS.md](QUESTIONS.md) compares the conclusions with the printed questions.

## Who did what

OpenAI’s GPT-6.3 Astra found the proofs and wrote them out in the paper and in the Lean files. Anthropic’s Claude Opus 5.6 checked the original pentagon and four-reply proofs line by line. In a second reading the same model checked the new hexagon lower bound and the revised midpoint argument, and simulated the hexagon finish exactly. It did not read the new Lean files. Sri Nesan ran the project and takes responsibility. No mathematician has refereed it.

Code is under the MIT License. The paper and explanatory text are under CC BY 4.0. See [LICENSE](LICENSE).
