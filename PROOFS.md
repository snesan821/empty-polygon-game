# The two strategies and attacks on them

This file gives the proofs independently of the TeX source. The figures are in [the paper](paper.pdf). Run [verify.py](verify.py) with Python 3.9 or later for the small cases. Those tests use exact rational numbers.

## Statement and conventions

In the [online bichromatic game, pp. 2–3, question on p. 22](https://arxiv.org/pdf/2505.15366v2#page=22) of Džuklevski, Pálvölgyi, Pokrovskiy, Tóth, Valla and Verlinde (16 March 2026), the whole board is in general position. No repetitions or collinear triples are allowed. A win is immediate if $k$ Maker points are the vertices of a convex polygon containing no other point of either colour. Breaker wins by preventing this forever.

* No bounded number of replies per turn stops Maker for 4 or 5.
* Four replies suffice for every $k\ge6$.
* Two replies fail for six. So does any known bounded schedule admitting arbitrarily late consecutive blocks bounded termwise by $(2,2)$ or $(2,3,2)$. Thus $8/3\le s(6)\le4$ with speed measured in moves per unit time.

At integer speeds we count replies after each Maker point. For rates $s>0$ use Maker times $i$ and Breaker times $j/s$, ties to Maker. Page 3 prints a product by the speed for noninteger timing. Taken literally this reads like a period. The schedule statements above are independent of this issue. Both constructions allow a finite opening of Breaker points. A reply that is not used lapses and cannot be saved for a later turn. Both Maker proofs need this bound turn by turn.

### Integer results and proof scope

From the empty board [Lean](lean/Results.lean) proves that a finite integer speed exists exactly for $k\ge6$, both with a cap and with an exact count greater than one. A single strategy plays exactly four for all these sizes. For each cap and each $3\le k\le5$, one Maker strategy wins against all schedules under the cap. The same holds for six with cap two. Thus the least integer speed for six is three or four. See the [rule comparison](AUDIT.md) for the differences between the proofs, including the hand arguments for timing blocks, fractional rates and nonempty openings.

Deleting vertices preserves convex position and emptiness. A deleted vertex is outside the hull of the others, and the smaller hull lies inside the original one. Thus forcing five also forces four and three. For the rate game the same argument by hand makes the infimum nonincreasing. The upper bound four and [Theorem 5, p. 9](https://arxiv.org/pdf/2505.15366v2#page=9) (16 March 2026) give a limit in $[2,4]$. No value of that limit is claimed.

**Attack.** Ruling out each defense separately might appear to give Maker a different plan against each opponent. Call a history winning if Maker has a strategy there whose tree of continuations ends in a win on every branch. If a legal move wins immediately or has winning continuations after every legal batch, it is winning. Choose one continuation for each batch and use the recorded history to select it. At a history where Maker has no winning strategy, Breaker can therefore answer every legal move and leave another such history. This would give a defense. So excluding a defense gives a single winning Maker strategy. Smaller allowances only remove branches. This proves finiteness on each play without inferring a common deadline.

## Breaker

### Local guards

At centre $c$ choose a vertical axis. Its anchors are a finite list of earlier Maker points off that axis. A hit is a Breaker point strictly in the specified triangle. Require

1. a hit in $cab$ for anchors on opposite sides,
2. a hit in $cad$ or $cbd$ for distinct anchors on the same side and $d$ on the other side, with a separation restriction below.

Suppose all anchor horizontal distances exceed $r>0$. For the second test suppose the horizontal distance of $d$ is at least $r$ and the absolute slope from $c$ to $d$ is bounded. In a strip of height one the latter bound can be $1/r$. Translate $c$ to zero. Take $M$ strictly greater than this bound and all absolute anchor slopes. By general position take $g>0$ strictly smaller than half every pairwise slope gap. With fewer than two anchors take any $g>0$.

For the first test, the opposite edge of each triangle crosses the vertical away from zero. Two ideal guards at small positive and negative heights therefore give all these hits, which persist under small perturbations. Use heights of magnitudes $h$ with $4h<rg$, chosen independently for the two signs.

In the second test reflect horizontally to put $d$ on the right. Its slope $z$ differs by at least $g$ from one of the two anchor slopes. Reflect vertically as necessary to write that anchor as $(-u,-uv)$ and $d=(x,xz)$ with $z-v\ge g$. In this frame take the positive guard $(p,q)$ satisfying $|q-h|+M|p|<h$. Its coefficients at the two points are

$$
\frac{q-pz}{u(z-v)},\qquad \frac{q-pv}{x(z-v)}.
$$

Both numerators belong to $(0,2h)$ and both denominators exceed $4h$. The remaining coefficient at $c$ is positive. Thus two open regions of guard choices suffice. The finite strict tests persist under small horizontal shears in a strip, since the unknown slope is bounded using only the height and $r$ in the new frame.

In particular one may split the plane into $y\ge0$ and $y<0$ and use respectively $\varepsilon=1,-1$ in the charts

$$
(X,Y)=((x+\theta y)/(1+\varepsilon y),y/(1+\varepsilon y)).
$$

The denominator is positive, so segments map to segments by reweighting convex coefficients by the denominators and normalizing. The inverse works on $1-\varepsilon Y>0$, where guards can stay near their centre. Maintain disjoint closed intervals with positive radii about the abscissas per class. At each centre use all earlier points of its class and require test 2 outside the interval. A small change in the chart parameter is a shear. Choose it within the allowed open range to avoid projection ties on arrival, since each pair excludes at most one value. Shrink the at most one entered interval, including a boundary entry, and insert a new disjoint interval. Two guards at each new or changed centre suffice. The other finite strict conditions still leave open room to vary the parameter. Among five old points of a class, the first two as anchors force all three others to be extreme in projection if no triangle is hit. This is impossible. Ten proposed vertices include nine old ones and hence five in one class.

### One reference point gives six

Choose $O$ off the board and all spanned lines after the first Maker move. Keep it unplayed. The axis at $c$ is $Oc$. Keep disjoint closed intervals $I_c$ of unoriented directions about $Oc$, of positive half-width below $\pi/4$. Use all Maker predecessors of $c$ as its permanent anchor list. Test 2 applies whenever $Od$ is outside the interval.

For $O=(0,0)$ and $c=(0,R)$, first fix a cutoff $0<\delta<R/4$. For $|Od|\ge\delta$ outside the interval of half-width $\eta$, horizontal distance is at least $\delta\sin\eta$ and absolute slope at most $(1+R/\delta)/\sin\eta$. This gives the previous two open regions. Use heights below $R/2$ in magnitude. The guards may share a new line through $O$ slightly tilted to either side, since the two ideal positions are on the same ray. Alternatively the inward guard may be exactly on $Oc$ when $c$ is its only occupant.

For opposite-side $a,d$, the crossing of $ad$ with the axis tends to $O$ as $d$ tends to $O$. Choose the cutoff beforehand so every crossing for $|Od|\le\delta$ is below $R/2$. Every exact inward guard above that height hits $cad$. For anchors on one side it can tilt towards them. Over the opposite closed half-disk including the axis, the inequalities at $ca,ad$ have uniform positive margins by compactness. At $cd$ the weak inequality becomes strict on moving horizontally towards the anchors since $Y_d<R$. After this move all tests are uniformly strict. For the other side one can instead choose a point $w$ near $O$ on a ray just inside every angle $cOa$ there. It lies strictly in each $Oca$, hence in each $dca$ for sufficiently small $|Od|$. Choose $w$ before finally reducing the cutoff and choosing the heights. Empty anchor lists impose no constraints. These near-$O$ guards never expire.

A line through $O$ is full with two points and single with one. After each reply all Maker lines must be full. No interval may contain a single line except that of its own outward guard $q$. In this case the exact inward guard must already work for an interval whose half-width is half the angular separation from $Oq$.

* **Empty incoming line.** If inside an old interval, shrink that interval past the arrival and past any single line in it. Install a fresh pair sharing an unused line for that old centre with its original cutoff. Give the arrival a disjoint interval. Fix its cutoff, install the outward guard $q$ tilted onto an unused line inside it, then choose the exact inward guard close enough for the prepared narrower interval. Cost two or four. This includes the first reply.
* **Single line outside.** The new Maker point fills its line. Use $w$ on an unused ray outside all intervals just to one side, exclude its direction from the new interval, and install a pair sharing an unused line tilted to the other side. Cost three.
* **Single line inside.** The arrival $d$ fills $Oq$ of some old $c$. Shrink to the prepared width. Only the outward guard needs replacement. Choose it on an unused line strictly between $Oc$ and $Od$ inside the smaller interval. Use that same line for $w$ at $d$. Rotate from the ray to $d$ along the short arc towards the nearer ray of $Oc$. The selected ray occurs before any earlier Maker ray on this side because the arc was inside the old $I_c$. This works on either ray of $Oq$. The line becomes full. Finish at $d$ with the tilted pair as above. Cost four.

New intervals exclude all earlier single lines except the incoming one which becomes full. The complement of finitely many separated intervals has an open arc for fillers. New directions can avoid finitely many occupied lines, and a prescribed line with at most one point cannot coincide with any spanned line. Thus only finitely many distances are forbidden. A full Maker line makes $O$ illegal and excludes later ties.

In any five old Maker points take the first two $a,b$. Without a hit, at each other point $c$ they must be on the same side by test 1. All remaining points must be on that side by test 2 and disjoint intervals. Two of these three $c$ have equal signs of $\det(c-O,a-O)$. For such a pair $c,d$ this gives equal signs to $\det(c-O,d-O)$ and its negative. Thus every five are hit after a reply. Any proposed six before a reply have at least five old vertices, which suffices.

**Attack.** Two exactly vertical guards with $c$ are illegal. Perturbing both without special treatment of the origin loses uniform control as $d$ approaches $O$. A collision with a previously tilted guard also makes an exact inward placement illegal. The one-use preparation removes exactly the one point that would make this turn cost five. In particular after that turn neither interval contains a single line. The tests use both orientations of the collision and radii from $10^{-12}$ to $10^{12}$.

### Why the same invariant cannot use three replies

For a fixed projection or pole, even with a finite fixed partition and one projection or pole per class, some class is dense in an open disk. Otherwise successively shrinking away from the finitely many closures misses the entire partition. Away from the pole use local coordinates $(x/y,1/y)$ after translation and rotation to $y>0$, preserving segments by positive reweighting. In an open rectangle play two anchors near each corner, then $c$ near the centre. Density allows choices in open sets avoiding finitely many lines. After the reply all segments from $c$ to an anchor miss the board of Breaker points by general position. Hence all triangles from one anchor to two points sufficiently near $c$ still miss it.

Play $d$ slightly right of $c$ with $cd$ nearly horizontal separating top from bottom anchors. After the reply place a vertical separator in the open gap between the closed intervals. On the left, between the interval of $c$ and the separator, use a hypothetical point just above $cd$ with the two upper left anchors. Test 2 requires a guard strictly above $cd$ and left of the separator. Repeat below, and on the right, between the separator and the interval of $d$, with the two right pairs. These four open demands are disjoint and had no previous guard. All four hypothetical legal moves test the same reply.

**Attack.** Maker can play only one of these hypothetical points. This bound is on the uniform test alone. It gives no game lower bound. The small examples go down to a gap of $10^{-100}$.

## Maker

### Dense rows of midpoints

Let the number of replies per move be bounded by the positive integer $s$ and put $K=s+1$. Auxiliary vectors $U_i,V_j$ have jointly algebraically independent coordinates over the rationals. An edge means that Maker owns $(U_i+V_j)/2$. Group the right indices $j$ into $h$ colours. Prescribe open disks for the rows $U_i$ and for the sites of each colour. Given $D\ge1$ and $B\ge 2h^2D$ we will get $n$ rows and $n/B$ sites per colour, with at least $n/2$ rows having $D$ edges of every colour.

**The exceptional concurrence.** Affinely normalize three distinct old points to $(0,0),(1,0),(0,1)$. Three distinct noncollinear candidates under a common generic translation become $(x,y),(x+a,y+b),(x+c,y+d)$. If each old point joined to its respective candidate gives three concurrent lines, their determinant vanishes,

$$
\det\begin{pmatrix}
 -y&x&0\\
 -y-b&x+a-1&y+b\\
 1-y-d&x+c&-x-c
\end{pmatrix}=0.
$$

The coordinates of the translation are algebraically independent over the field generated by all prior data. The affine change to $(x,y)$ is invertible over this field, so the polynomial vanishes identically. Its coefficients at $x^2$ and $y^2$ are $-b,c$. With both zero the value at $(1,1)$ is $a-d$. The triangles are therefore homothetic. The conclusion concerns corresponding sides, so it survives undoing the affine change.

**One join.** Consider $m$ rows from one block and $m$ right sites from another. Existing edges are internal to blocks. The $m^2$ formal sums $e_i+f_j$ are distinct cube vertices, no three collinear since any changed coordinate along a line between vertices equals zero or one only at the endpoints. Independent differences have a nonzero determinant polynomial under planar projection, since some linear map sends them to the two unit vectors. Independence of the site coordinates transfers this to actual candidates. An unordered pair differing in both indices is called mixed. Its difference has two positive and two negative entries identifying the pair. No other mixed pair is proportional, so every mixed pair has its own direction. If the old board size squared is at most $m^3$, at most $m^3$ mixed pairs are parallel to old pair lines.

Move the first block's $U$ vectors by $2t$ and its $V$ vectors by $-2t$. Internal midpoints are fixed and the new square translates by $t$. The field of the finitely many data is countable, as is its algebraic closure in the reals. Choose the two coordinates independently in succession, each transcendental over the enlarged field, as small as needed for the disks. Independence of the updated parameters follows by retaining $t$ in the invertible linear change. No translated candidate is an old point or lies on an old pair line, and no translated pair line contains an old point, by genericity. The concurrence calculation holds simultaneously for every triple.

Play $m/(32K)$ cells in distinct rows, taking $m$ divisible by $32K$. At any step at most $T\le m/32$ new points including replies have entered. Coincidences and lines through two new points exclude at most $T+2\binom T2=T^2$ cells. For each remaining excluded cell assign just one old-new witness pair and group by the new witness $N$. Within a group all old witnesses differ since an old point cannot lie on a translated pair line.

Let $H=\sum h_N$ and $Q=\sum h_N^2$ for the group sizes $h_N$. For every mixed pair in a group of size at least three, add a third cell of that group. Its three lines concur at $N$, hence that mixed pair is parallel to an old pair. There are at most $m^3$ such pairs total by uniqueness and single assignment. Groups of size two cost at most $T$ more pairs. A cell has only $2(m-1)$ unmixed neighbours. Counting ordered pairs and the diagonal gives

$$
Q\le H+2m^3+2T+2(m-1)H\le5m^3,
\qquad H^2\le TQ\le5m^4/32.
$$

Here $H\le m^2$ and the second inequality uses Cauchy. Hence $H<m^2/2$. Even dropping every row already used, the exclusions are at most $H+T^2+Tm<m^2$. A legal next cell exists.

**Enough joins.** Set $L=128KBhD$. Start with $2^L$ blocks of $m_0$ rows and $m_0/B$ sites per colour in their disks, with independent coordinates. Set $n=2^Lm_0$. If $P$ points are on the initial board, choose $m_0$ a multiple of $32KB$ so large that $(P+KhDn)^2\le(m_0/B)^3$. The left side grows quadratically and the right cubically. Never exceed the quota $D$ per row per colour, so this bounds the squared board size throughout.

Pair blocks at each level, each child having $b$ rows. Join without new moves if the fraction of incomplete rows in the union is at most $1/(2hD)$. Otherwise one child has at least $b/(2hD)$ incomplete rows. Choose one missing colour for each. Some colour has at least $b/(2h^2D)\ge b/B$ requests. Take $m=b/B$ such rows and the other child's $m$ sites of that colour for the square. Distinct rows keep within quotas. At level $j$ every block has average degree at least $\min(hD-1/2,j/(64KB))$. A skipped join loses at most half an edge per row from full quotas. An active join adds $m/(32K)$ edges on $2b$ rows to the previous average. At level $L$ at most half the rows can have a positive integer deficit.

**Attack.** Generic translation cannot defeat an adversary who already has a homothetic copy and now plays its centre of concurrence. The count explicitly allows this and whole rows of exclusions. The test square is $64$ by $64$ with a prepared copy giving 100 exclusions at a single new point. The huge inductive parameters have not been simulated.

### From midpoints to empty quadrilaterals

Keep complete rows with $D$ edges per colour. Choose site disks ensuring distinct horizontal coordinates along each edge. Make one final small generic shift $L_i=U_i-w$, $R_j=V_j+w$ over all current data. The sites stay independent. Each line $L_iR_j$ pivots freely about its played midpoint $A$, hence contains no other board point and has unoccupied sites. Three edge lines concur only at a common site. If two share a site this follows from no three collinear sites. For disjoint edges the concurrence equation is a nonzero polynomial since the last line can vary independently.

A line with its midpoint alone is available. Secure it by playing $B$ between $A$ and $R_j$, avoiding the finitely many intersections with other edge lines, sites and spanned lines. No spanned line coincides with it. Its ends are now safe, since no third point can ever be on the line. A Breaker point on another available line loses that line.

After securing the desired lines one can wait arbitrarily many finite turns playing legally. Lift every incident site a common small distance vertically. Each lifted $L',A,B,R'$ is strictly convex since the ends are strictly to one side of $AB$ with abscissas bracketing $A,B$. At zero lift the hull is the segment, so a sufficiently small lift excludes all other played points and nonincident sites. Three limiting segments without a common site have empty intersection. This persists under small changes by compactness, since otherwise some sequence of common points has a convergent subsequence with a common limit. Two incident hulls meet only at their common vertex for small lifts, since their sectors there shrink to distinct rays. Finitely many strict margins let the lifted sites vary in disjoint open disks while retaining these properties, including any prescribed open directions to the other three vertices from one end.

Play legally once per disk using one common choice across its incident edges. A reply cannot occupy a whole disk. Only intervening Breaker points can spoil the quadrilaterals, at most two per point, none on an edge by general position. Thus $v$ moves and replies spoil at most $2sv$ hulls.

An empty convex polygon surviving a reply gains a vertex immediately. Step just outside the relative interior of one edge while remaining strictly inside all other supporting half-planes. The added triangle misses all other points by finiteness, and the open choice avoids spanned lines.

### The pentagon

Take $h=1$, $C=(2s+1)K^2+2sK$ and $D>8sC$. An available edge has weight $K$ raised to its number of safe ends. If the maximum incident weight at an unsafe site is $W>0$, secure an available edge there. If there is no such site use $W=0$ and choose any available edge. First marking the ends safe gains at least $(K-1)W$. Removing the chosen edge costs at most $K^2$. A reply off sites costs at most $2K^2$. At a still unsafe site it costs at most $W+2K$ since at most two edges gained there, from one to $K$. Hence loss per turn is at most $K^2+s(W+2K+2K^2)-(K-1)W=C$. Starting with at least $Dn/2$ and ending at zero forces more than $4sn$ secured lines. Lifting uses at most $2n$ moves, so an empty quadrilateral survives. Its extension gives five.

**Attack.** An unprotected site may lose arbitrarily many lines in one reply. Counting just two per reply before protection fails. After protection the overlap estimate concerns the final quadrilaterals, so earlier replies in future disks are counted too. The program clips a 25-quadrilateral example and checks that no point is in three interiors.

### A common vertex with all the directions

Use $h=26$ colours for the rays $(\pm1,j/2)$, $-6\le j\le6$. Require the same horizontal sign and vertical component within $1/20$ of the indicated one after scaling the absolute horizontal displacement to one. Choose the left disk near zero and the right ones near these vectors, small enough for these restrictions. Put

$$
F=5s,\quad A=1+2shF,\quad \alpha=1/(8K^h).
$$

Choose $D\ge8shK^h$ with $\alpha D>A+F$, then $B\ge\max(2h^2D,16shK^h,hA/\alpha)$. Use the midpoint construction and final shift. There are at most $hn/B$ right sites.

**Protect right sites.** Keep secured edges and remove only lost ones. A star chooses one edge per colour at one row. Its weight is $K^j$ for $j$ safe right sites. Initial total is at least $nD^h/2$. While an unsafe right site belongs to a star, maximize its incident star weight $W$ over such sites. Secure an edge in one such star. All stars through the chosen site gain a factor $K$, a total increase $sW$. For replies on other unsafe right sites, charge deleted stars at their previous weights, at most $W$ per reply. This is paid for by the gain. Two other losses remain.

* A left site or a point off sites can spoil stars in at most two rows. At current weights this costs at most $2K^hD^h$ per reply over at most $s hn/B$ replies, hence at most $nD^h/8$.
* A star deleted through a different right site in the very turn it gained must contain both sites. Per affected row and reply at most $D^{h-2}$ such stars exist, since two colours are fixed (or zero stars for identical colours). Each row is incident with the chosen site on at most $hD$ turns. Over all turns the extra charge is at most $shnK^hD^{h-1}\le nD^h/8$.

At termination at least $nD^h/4$ weight remains. Rows with fewer than $\alpha D$ retained edges in any colour contribute together at most $nK^h\alpha D^h=nD^h/8$. Every row contributes at most $K^hD^h$. At least $\alpha n$ rows have $\alpha D$ or more edges per colour, all with safe right ends because every such edge belongs to a surviving star.

**Finish rows.** Work through those rows, securing $F$ lines per colour on a chosen row, counting lines already secured. Its first such move protects the left site if necessary. At most two losses per reply thereafter leave enough lines by $\alpha D>F+2shF$. Retire the chosen row and any other candidate row losing an edge during this operation. At most $A$ rows retire per completed row since all relevant right sites are safe. Thus $l\ge\alpha n/A$ rows finish. The right sites used number at most $hn/B\le l$. Lift the chosen edges with at most $2l$ disk moves. Losing one whole colour on each row would require $Fl>4sl$ spoils. Some vertex therefore has an empty quadrilateral in every cone after the reply. The number of lifted sites is known in advance, so waiting before lifting times the finish.

**Attack.** A linear average degree cannot assert simultaneous directions at any one row. The product over colours is essential to this argument. Charging every right-site loss at its old weight alone misses the increment on stars deleted the instant they gain. The separate two-site count covers that case. The small examples enumerate stars and compare with the product of the individual colour sums.

### A hexagon below rate 8/3

Time the preceding construction for the start of a block bounded by $(2,2)$ or $(2,3,2)$. Let $p$ be the common vertex and call the other three vertices of each quadrilateral a far triple. Rotate the axes very slightly to avoid horizontal ties through $p$ and play $q$ sufficiently close on the right, legally. Normalize to $p=(0,0),q=(1,0)$. Before normalizing, choose the distance so small that every displacement used below is within twice that distance of the original vertex and all far directions from those nearby positions have errors below $1/12$.

Whenever we replace the common vertex by a pair of such nearby points with the far triple strictly on one side of their line, both new points are extreme since their line supports their edge. The three far vertices retain strictly exposing linear functionals by continuity. Positive distances keep all other original board points out. We must still exclude the original common vertex if omitted, the other new Maker points and recent replies. This reasoning is uniform for the finitely many triples by shrinking the original distance.

**First split.** Each far triple with nominal vertical component $\pm2,\pm1/2$ gives an empty pentagon with $p,q$. Unless some pentagon survives to be extended, two replies are needed, one above and one below. Each must be inside both a left and a right hull of its sign, so each abscissa is in $(0,1)$. Choose the reply closest in abscissa to either end. By reflecting and interchanging the ends, put it at $b=(x,y)$ with $0<x\le1/2$, $y<0$. Both replies have abscissa at least $x$.

**Second split.** Put $t=x/2$ and consider $d=(t,t)$. Use $p,d$ with rays $(-1,\pm2)$ on the left, $d,q$ with rays $(1,\pm1/2)$ on the right. The four interiors separate at $X=t$ and on the respective sides of $pd,dq$, with slopes $1,-t/(1-t)\ge-1/3$ respectively. Each omitted endpoint is outside by abscissa. Both right hulls lie above $Y=t-3(X-t)/5$ for $X>t$ by the bounds at $q$. At $X=2t$ the latter is positive. Thus all four miss $b$. Take a legal perturbation, preserving all strict inequalities, $X_d<x$ and slope of $pd$ within $1/100$ of one. The separating lines vary continuously with this perturbation. In the $(2,2)$ case the other old point and two replies can spoil only three hulls. Extend the fourth.

**If three replies intervene.** Assume all four pentagons were spoiled. Besides $b$ exactly four Breaker points are available, each used once. The other first reply and one new reply occupy the two right hulls, strictly below $pd$ since the right rays have slopes at most $3/5$ at $q$. The other two new points serve the left hulls, one above and one below. The upper one $b_+$ must also serve the pentagon on $p,d$ with ray $(1,2)$, since all other points of this recent group are below $pd$ and $q$ also lies below it. Thus $0<X_{b_+}<X_d$ or Maker already wins by extension.

Subtract the slope of $pd$ times $X$ from $Y$, then scale by $1/X_d$. Write $r$ for $d$. Now $p=(0,0)$, $r=(1,0)$, $b_+=(u,w)$ with $0<u<1$, $w>0$. Apart from the lower left reply all other recent points, including $q$, are in $X>1,Y<0$.

**Third split.** Put $e=(v,-\min(v,1-v))$ where $v=u/2$ in the first case of the table and $v=(1+u)/2$ in the second. Use the following far triples in sheared coordinates. Undoing the shear adds the nominal signed horizontal component to the vertical, up to $1/100$. The total error is less than $1/10$.

| Pair | Side | Ray from | $u\le1/2$ | $u>1/2$ |
|---|---|---|---|---|
| $p,e$ | above | $p$ | $(-1,2)$ | $(-1,1/2)$ |
| $p,e$ | below | $p$ | $(-1,1/2)$ | $(-1,-1/2)$ |
| $e,r$ | above | $r$ | $(1,1/2)$ | $(1,2)$ |
| $e,r$ | below | $e$ | $(-1,-2)$ | $(-1,-2)$ |

The slopes $m,n$ of $pe,er$ are $-1,\ 0<n\le1/3$ in the first case and $-1/3\le m<0,\ 1$ in the second. With signed vertical components $f,g,h,k$ in table order, $-f<m<-g<n<h$ and $n<-k$. Thus the two left hulls straddle $pe$, both above $er$ since at negative abscissas the slopes from $p$ are smaller than $n$. They end at $X=v$, where the upper right hull starts. The fourth hull lies below $er$. All four interiors are disjoint. The omitted vertex $r$ is outside the left hulls, $p$ is outside the third by abscissa and above the fourth. Only the third reaches beyond $X=1$, where it is above the axis.

For $u\le1/2$, at $X=u=2v$ only the third hull could reach $b_+$ above the axis. It is below $Y=-v+3(X-v)/5$ there, strictly negative. For $u>1/2$ reflect $X$ to $1-X$. The first two hulls are now the only candidates and satisfy that same upper bound with $1-v$ in place of $v$. Thus $b_+$ misses all. The ideal $e$ can be illegal. Use a sufficiently small open perturbation preserving the strict tests, with the separating lines moved accordingly. The remaining old reply and the last two replies together spoil at most three pentagons. The survivor extends to six.

At rate $s$ there are $sN+O(1)$ replies in $N$ turns. For $s<2$ every turn has at most two replies. For $2\le s<8/3$ each has two or three. If both blocks eventually disappear, any three late turns have at least eight replies, a contradiction.

**Attack.** A third point close to $d$ to its right can spoil a conventional lower right extension. Taking the far triple to the left from $e$ confines that hull to $X\le1$. It must also miss the other two left hulls. The strict slope ordering above is the needed extra condition. An ideal split can fall back on the original horizontal, as occurs in the numerical example. Only strict inequalities are transferred to the perturbed move. The program forms and clips actual polygons and adds a legal sixth vertex. The proof has no step for three replies at every split. A fresh third reply can use the last unspoiled region in the count.

### Three replies against the first two splits

Here is a precise limit on trying to start the same construction with three replies. Normalize the initial pair to $p=(0,0),q=(1,0)$. Allow a fixed finite collection of far triples in general position with $p,q$. After a second split $d$ between their abscissas, the four tested pentagons consist of two with edge $pd$ and triples left of $p$ and two with edge $dq$ and triples right of $q$. Require the two at each edge to lie on opposite sides of its line. Three replies to the first split can spoil every first pentagon and at least two of the four tested pentagons for every legal second split.

Put one point very near the midpoint of $pq$, just below, inside every triangle with edge $pq$ and a lower far vertex. This is possible since there are finitely many. Put two points just above the segment at horizontal distances $\epsilon$ inwards from its endpoints and heights between $a\epsilon$ and $2a\epsilon$. For fixed sufficiently small $a>0$ and then sufficiently small $\epsilon>0$ these hit all upper first pentagons. Indeed from either endpoint the direction towards the other endpoint tilted slightly up is strictly inside every upper triangle there. The earlier point hits all first hulls with any lower vertex. Choose the distances and heights off forbidden lines, avoiding the finitely many abscissas of vertical spanned lines.

At each outer endpoint use inward horizontal coordinates. Write the split edge as $(0,0),(t,st)$ and choose the far vertex $(-u,-zu)$ maximizing $|s-z|$ in each triple. This gap is at least half the spread of the three slopes, uniformly positive by finiteness and general position. At $0<\epsilon<t$ the vertical width of that triangle measured from the edge is $|s-z|u(t-\epsilon)/(t+u)$, by interpolation along the other side.

Suppose arbitrarily small $\epsilon$ allow a failure. Take a sequence going to zero with the same chosen far vertices and converging splits. This is possible because the two pair slopes are bounded between far slopes. At an interior limiting abscissa both widths at each end stay positive. The near guards approach their respective edge lines, so each is inside one triangle, with exact alignment illegal. If the split tends to $p$, the slope at $q$ tends to zero and its near guard lies above that edge and inside the upper triangle. The fixed lower guard lies in the limiting lower triangle based on $pq$ and stays inside by continuity. The other endpoint is symmetric. Every limit gives two hits, proving the assertion.

**Attack.** Choosing a pair slope extremely close to one far ray does not suffice to escape. The other rays of its triple have distinct slopes, so a whole triangle remains available for the width estimate. The negative result is restricted to the stated four tests. In particular the third split used for $(2,3,2)$ changes the direction of one of the triples. [verify.py](verify.py) tests 318 second splits including ones at horizontal distance $10^{-26}$ from an endpoint.
