# Which speeds win?

Džuklevski, Pálvölgyi, Pokrovskiy, Tóth, Valla and Verlinde, [Erdős-Szekeres Maker-Breaker Games, v2, 16 March 2026, §4, p. 22](https://arxiv.org/pdf/2505.15366v2#page=22), also [Theoretical Computer Science 1077, 115999, 1 July 2026](https://doi.org/10.1016/j.tcs.2026.115999). Page numbers below refer to v2.

The sentence on p. 22 reads “However, we do not even know whether Breaker can win with any constant speed $s(k)>1$ when $3<k<8$.” The preceding question asks for the minimum. The following one asks for its limit.

| Online bichromatic question | Verdict |
|---|---|
| Is there such a constant for 3? | Settled. No. Any three vertices of an empty pentagon form an empty triangle. |
| Is there such a constant for 4 or 5? | Settled. No in both cases. The pentagon is empty of both colours. |
| Is there such a constant for 6 or 7? | Settled. Yes in both cases. One strategy plays exactly four replies for every size from six up. |
| Does speed two stop a hexagon? | Settled. No. Under rate timing $8/3\le s(6)\le4$. The least integer speed is three or four. |
| Can three replies prevent six? | Tried. The fixed interval test can require four. The game remains open here. |
| What is the minimum for larger polygons? | Tried. Four suffices for every $k\ge 6$. Theorem 5, p. 9, gives the lower bound two. |
| What is the limit? | Tried. Nonincrease follows by deleting vertices, so the limit lies in $[2,4]$ with these bounds. |

[Lean](lean/Results.lean) proves the existence threshold for integer caps and exact counts, the failure of every bounded schedule for pentagons and the three-or-four integer bound for hexagons. The [audit](AUDIT.md) compares the definitions with the printed rules. The proofs for finite Breaker openings, late blocks, fractional rates and the limit bounds are by hand.

The rules on pp. 2–3 count a win immediately, before a reply. The integer bias is the number of replies per Maker move. Both constructions allow a finite initial position of Breaker points. For a nonintegral bias the impossibility result uses only a finite bound on the number of replies between consecutive Maker moves. We use an infimum for the minimum if attainment is in question.

For the new six-point bound we count events at $i$ and $j/s$, tied events going to Maker. Multiplication by speed in the noninteger display on p. 3 would instead give a period. Independently of that reading, the exact sufficient hypothesis for the proof is a known bounded schedule with arbitrarily late blocks dominated termwise by $(2,2)$ or $(2,3,2)$.

Theorem 8 (p. 12) gives twelve for $k\ge 8$. Theorem 10 (p. 15) gives six for $k\ge 17$. Proposition 7 (p. 10) concerns a single round with the whole Maker set revealed first. We dropped that variant and the monochromatic game because they change the order of play or the permitted vertex colours.

## Other approaches

* **Dropped the fixed projection without a shear.** A future abscissa tie can destroy the order. In the two-chart argument a small open parameter change avoids every tie at a finite stage.
* **Dropped single-guard renewals of the uniform test.** Two nearby centres can need four disjoint regions, even for a finite partition with fixed axes. This is Proposition 8.
* **Dropped a preannounced additive array.** Three corners reveal a fourth. A translation during each join protects the next choices from the finite past.
* **Tried to iterate the last split.** If the last turn also has three replies, those and the leftover old reply can account for four disjoint demands. The next pair need not have the one-sided distribution of obstructions used in the third split.
* **Tried to extend the hexagon result to large polygons.** The surviving pentagon supplies one more immediate vertex. Its extension can be hit before a seventh is added. Several simultaneous empty pentagons through the same edge could all be hit near that edge.
* **Settled for the first two splits only.** Three replies to the first pair can already hit two of the four outward extensions on every second split. The finite-triple obstruction in Proposition 9 explains why simply repeating this test at higher speeds fails.
