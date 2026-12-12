# The makespan of minimum squared-load schedules on identical machines

## An exact three-machine ratio and bounds through six machines

**Anders Houlberg** · Research Lead, Ainders  
Ainders Math Lab — human-led · multi-model AI · machine-verified

**PRE-RELEASE CANDIDATE — AWAITING POST-TTQ LEAN KERNEL REPLAY & 3-MODEL SIGN-OFF**

### Abstract

Assign finitely many indivisible jobs to identical machines and minimize the sum of the squares of the final loads. How large can the makespan of a minimizing assignment be relative to the optimal makespan? Allowing the least favorable minimizing tie, we prove the exact three-machine ratio $13/12$. The attaining example belongs to Mamageishvili and Penna. We obtain upper bounds $29/25$, $99/80$ and $129/100$ for four, five and six machines. On four and five machines the published lower bounds are sharp on two classes defined by the minimum load of a makespan-optimal schedule. The proofs compare two schedules through their common refinement, delete a nonpeak machine and certify the remaining quadratic inequalities on rational polytopes. A compactness and exchange argument excludes the endpoint $4/3$ for each fixed number of machines. A six-job instance also gives a direct counterexample to the exactness assertion in Theorem 1 of Phillipson and Hutten.

## 1. Problem and main results

Let $m\ge 2$. For positive integer $n$ and job weights $p_1,\ldots,p_n\ge0$, a schedule assigns each job to one of $m$ machines. Its loads are $L_i$, its makespan is $M=\max_i L_i$, and its energy is $Q=\sum_i L_i^2$. Write $C^*=\min M$. On instances with $C^*>0$, define

$$
R_m=\sup_{(p_j)}\ \max_{x\in\arg\min Q}\frac{M(x)}{C^*}.
$$

Minimizing the Euclidean norm gives the same schedules. Every upper bound below holds for real weights. A ratio assertion is equivalent to the corresponding cross-multiplied inequality on positive work. The inequality also holds for empty instances and zero work. The maximum over minimizers is essential even on six jobs.

| Machines | Lower bound | Upper bound | Sharpness |
|---:|---:|---:|---|
| 2 | $1$ | $1$ | Every instance |
| 3 | $13/12$ | $13/12$ | Attained |
| 4 | $10/9$ | $29/25$ | Open in general. Exact on the class in §6 |
| 5 | $9/8$ | $99/80$ | Open in general. Exact on the class in §6 |
| 6 | $17/15$ | $129/100$ | Open |
| Each fixed $m\ge3$ | $(7m-8)/(6m-6)$ | $R_m<4/3$ | Qualitative endpoint exclusion in Appendix A |

Mamageishvili and Penna gave the lower family and the upper bound $4/3$ [1]. Thus $7/6\le\sup_m R_m\le4/3$. Appendix A gives no uniform positive distance from $4/3$. For two machines of total load $S$, the energy as a function of the peak $X\ge S/2$ is $X^2+(S-X)^2$, strictly increasing above $S/2$. This proves the first line.

### The published lower witnesses

Here and below each parenthesized group holds the jobs assigned to one machine. Both displayed partitions use the same job multiset.

| $m$ | Makespan-optimal partition | Energy-optimal partition exhibiting the ratio |
|---:|---|---|
| 3 | $(9),(6,6),(4,4,4)$ | $(9,4),(6,4),(6,4)$ |
| 4 | $(7),(5,4),(5,4),(3,3,3)$ | $(7,3),(5,3),(5,3),(4,4)$ |
| 5 | $(19),(14,10),(14,10),(12,12),(8,8,8)$ | $(19,8),(14,8),(14,8),(12,10),(12,10)$ |
| 6 | $(12),(9,6),(9,6),(8,7),(8,7),(5,5,5)$ | $(12,5),(9,5),(9,5),(8,6),(8,6),(7,7)$ |

For completeness, write $B$ for the largest job, $s$ for the smallest and $S$ for the total. If $B$ is alone, the other loads average the displayed optimal cap. If it shares, its load is $T\ge B+s$, the displayed high peak. Each split therefore forces the claimed makespan lower bound. In either split $Q\ge T^2+(S-T)^2/(m-1)$ by Cauchy–Schwarz. This expression is increasing for $T\ge B+s>S/m$. Its values at $B$ and $B+s$ coincide in each row, and both partitions attain equality. This proves global energy optimality, including the favorable tie. These partitions specialize Figure 2 of [1].

## 2. Two schedules and legal exchanges

Fix a feasible cap $C$ and, among schedules respecting $C$, choose $y$ with least energy. Let $x$ be any unconstrained global energy minimizer with peak $X$. Arrange the jobs in a table whose entry $w_{ij}$ contains all jobs assigned to machine $i$ in $y$ and machine $j$ in $x$. We also write $w_{ij}$ for their total size. Every cell, union of cells and complement within a row or column can move as a bundle of whole jobs. Permuting either set of labels preserves feasibility. In particular $Q(x)\le Q(y)$.

Between loads $h>k$, moving net mass $d$ from $h$ to $k$ changes the old minus the new energy by $2d(h-k-d)$. If $0<d<h-k$, the improvement is strict and both new loads lie between $k$ and $h$. This applies to transfers and swaps in either schedule. On the capped side such an improvement preserves the cap and contradicts the choice of $y$.

## 3. Exactness for three machines

Scale $C^*=1$ and sort the capped rows as $1\ge b\ge c$, and the global columns as $X\ge Y\ge Z$. Suppose $X=1+\delta$ with $\delta>1/12$. Put $g=b-c$, $u=1-b$ and $D=Y-Z$. Substituting $Y+Z=b+c-\delta$ into the energy comparison gives

$$
D^2+4u\delta\le(g-3\delta)(g+\delta).
$$

Thus $g\ge3\delta>1/4$. We also have $Z>c$. Otherwise the scalar product of $(1,b,c)$ with $(X-1,Y-b,Z-c)$ would equal $u\delta+g(c-Z)\ge0$. Expanding the squared norm then gives a strict energy increase. Conservation now gives $Y<b-\delta$, and
$$
X-Y>2\delta>1/6,\qquad X-Z\ge u+(3\delta+g)/2>1/4.
$$

Consider either heavy row of load $h\in\{1,b\}$, a cell of mass $p$ in that row, the light-row cell $\lambda$ in its column, and $t=c-\lambda$. Transferring $p$ to the light row gives $p=0$ or $p\ge h-c$. Swapping $p$ with the light-row complement $t$ gives $p\le t$ or $p+\lambda\ge h$. Each column $Y,Z$ has load strictly between $c$ and $b$, so both heavy rows must occur in each. Indeed, if it had at most one heavy cell, its mass $p+\lambda>c$ would imply $p>t$, whence its load would be at least $h\ge b$.

Write $q,r,s$ for one heavy row's cells in columns $X,Y,Z$. Then $r,s\ge g$. If $q>s$, the difference $q-s=h-r-2s\le 1-3g<1/4<X-Z$ permits an improving swap. Thus $q\le s$. If $3q>h$, then $q>r$ and $0<2(q-r)\le h-3r\le1-3g<1/4$. Swapping $q,r$ now improves energy since $q-r<1/8<X-Y$. Consequently the peak receives at most $h/3$ from each heavy row.

Denote its two heavy cells by $q_1,q_b$ and its light cell by $\lambda$. If $c-\lambda\ge\min(q_1,q_b)$ then $X\le c+\max(q_1,q_b)\le1-g+1/3<13/12$. Otherwise both heavy cells exceed $c-\lambda$. The swap bound on the unit row forces $q_1+\lambda\ge1$, and the transfer bound on the other gives $q_b\ge g$. Hence $X\ge1+g>1+\delta$, again impossible. This proves the upper bound. The first witness in §1 attains it.

The best choice among energy-optimal ties has the same supremum. Replace 9 in that witness by $9-\varepsilon$, $0<\varepsilon<1$. The best singleton energy is $(9-\varepsilon)^2+288$. The best sharing energy is $(13-\varepsilon)^2+200$, smaller by $8\varepsilon$. The one-coordinate lower bound in §1 increases in the sharing range and equality requires both other loads to equal 10. Thus every minimizer has peak $13-\varepsilon$ while $C^*=12$. Letting $\varepsilon\downarrow0$ proves the assertion about the supremum.

## 4. Deletion of a nonpeak machine

**Lemma.** Let $a,U$ be the least and greatest capped loads. If $r$ bounds $R_{m-1}$, then $X\le r\max(C,2a)$ for $m\ge3$.

**Proof.** Assume $X>C$, since otherwise the bound follows from $r\ge1$. Equal capped loads minimize energy at fixed total, so $a<U$. Fix a row of load $U$. If its entire mass were on the peak, its positive companions of mass $X-U$ could move to a column of load below $U$. Such a column exists because total load is at most $mU$. The net transfer would strictly improve energy. Thus this row has a positive cell $p$ on a column distinct from the peak. Transfer optimality in the capped schedule gives $p\ge U-a$.

Delete that column and all its jobs. Its constant squared load cancels when a competitor on the surviving $m-1$ machines is extended by restoring the deleted jobs on their original machine. Hence the surviving column assignment remains a global minimizer and keeps the peak. In the capped assignment the maximum row has residual load at most $U-p\le a$. Merge it with the distinct row originally of load $a$. Their residual sum is at most $2a$, and each other row respects $C$. Apply the $(m-1)$-machine bound to these two schedules. ∎

In particular the capped profile $(1/2,2/3,1,1)$ yields $X\le13/12$. For a proposed bound $H>r$, a strict violation $X>HC$ requires $a>HC/(2r)$. Divide every load by $U>0$ and use $U\le C$. In these units the sorted rows satisfy $A\le a=y_1\le b=y_2\le\cdots\le y_m=1$ and $X>H$, where

| $m$ | $H$ | $r$ | $A=H/(2r)$ |
|---:|---:|---:|---:|
| 4 | $29/25$ | $13/12$ | $174/325$ |
| 5 | $99/80$ | $29/25$ | $495/928$ |
| 6 | $129/100$ | $99/80$ | $86/165$ |

## 5. Upper bounds on four, five and six machines

Write $S=\sum y_i$, $E=\sum y_i^2$ and let $q$ denote the least global load. Define

$$
P(H)=(m-1)H^2+(S-H)^2-(m-1)E,\qquad
T(H,z)=(m-2)(H^2+z^2)+(S-H-z)^2-(m-2)E.
$$

Cauchy–Schwarz on the nonpeak columns gives $P(X)\le0$. Since $H>1\ge S/m$ and $X>H$, this forces $P(H)<0$. For any nonpeak load $t$ the corresponding bound on the other $m-2$ columns gives $T(X,t)\le0$. In the Taylor expansion of $T(X,t)-T(H,z)$, the linear coefficients are $2((m-1)H+z-S)$ and $2((m-1)z+H-S)$. The quadratic remainder is
$(m-2)((X-H)^2+(t-z)^2)+(X-H+t-z)^2>0$. Thus $T(H,z)\ge0$ excludes $t\le z$ if the first coefficient is nonnegative and the second nonpositive. It excludes $t\ge z$ if both are nonnegative.

### 5.1. Separated rows

For $m=4,5$ take $2b>3a$, and for $m=6$ take $3(b-a)>1$. In the latter case $b-a>1/3\ge b/3$, so $2b>3a$ also holds. On the closures of these regions the certificate in §5.4 gives $T(H,a),T(H,b)>0$ with the respective lower and upper gradient signs. Consequently $a<t<b$ for every nonpeak column.

A positive cell from a heavy row $h\ge b$ has mass at least $h-a$ by §2. Since $3(h-a)>h$, a heavy row has at most two positive cells. Every nonpeak column needs at least two heavy cells. The light row alone cannot supply $t>a$. If only one heavy row contributed, repartition its jobs and the light-row jobs into the column of mass $t$ and its complement of mass $h+a-t$. Both loads would be strictly between $a$ and $h$, contradicting capped optimality. The peak also requires a heavy cell. There would therefore be at least $2(m-1)+1$ heavy cells but room for at most $2(m-1)$.

### 5.2. A second four-machine profile

The neighborhood of $(2/3,1,1,1)$ needs another exchange. Suppose $2b\le3a$ and $g=b-a\ge3/10$. Then $3/10\le g\le1/3$, $a\le7/10$, $b\ge9/10$, and $17/5\le S\le37/10$. The three tests of §5.4 using $z=73/100,9/10,g+29/50$ imply

$$
73/100<t<9/10,\qquad t<g+29/50
$$

for every nonpeak column. Thus again $a<t<b$, forcing two heavy cells on every nonpeak column. Every such cell weighs at least $g$. Furthermore $q\le(S-X)/3<127/150<b$.

A positive peak cell $s$ has $s\ge X-q$ by transfer optimality. It has $s\le q$ because sending its complement $X-s>0$ to a least global machine would otherwise improve energy. (Every cell is at most 1, whereas $X>1$.) If $s>a$ were a proper part of its capped row, sending that row's complement to the light row would improve capped energy. Thus $s>a$ would fill a heavy row and give $s\ge b>q$. All peak cells are therefore at most $a$. One cell cannot comprise the peak, and four positive cells would imply $3X\le4q$, inconsistent with $X>29/25$ and $q<127/150$.

With **two peak cells**, the larger $p$ satisfies $p\ge X/2$ and the smaller satisfies $X-p\ge X-a$. Split any nonpeak column into one heavy cell $u$ and the remaining bundle $v$. Both weigh at least $g$, since the remainder contains another heavy cell. Both weigh at most $t-g<29/50<X/2$. Swapping $p$ with $u$ forces $p-u\ge X-t$, or $v\ge X-p$, and the reverse choice of bundle forces $u\ge X-p$. Hence $t\ge2(X-a)>23/25$, contradicting $t<9/10$.

With **three peak cells**, the largest $p$ satisfies $X/3\le p\le2q-X$. If a heavy nonpeak cell $u$ were smaller than $p$, then $0<p-u\le2q-X-g<X-t$. The strict last inequality follows from $q<127/150$, $X>29/25$, $g\ge3/10$, $t<9/10$. The resulting swap would improve global energy. Every heavy nonpeak cell therefore weighs at least $p$. Three nonpeak cells on one heavy row would already weigh at least $3p\ge X>1$. A heavy row meeting the peak and two nonpeak columns would weigh at least $X-q+2p\ge5X/3-q>1$. Thus each heavy row has at most two cells, contradicting the same count as in §5.1. This covers the equality profile itself and the stated closed neighborhood.

### 5.3. Remaining regions and peak patterns

Use $2b\le3a,\ 10(b-a)\le3$ for four machines, $2b\le3a$ for five and $3(b-a)\le1$ for six. Let $s_i$ be the peak cell from row $i$. The transfer arguments above still give $X-q\le s_i\le q$ for positive $s_i$, and $s_i>a$ forces $s_i=y_i$. The peak needs at least two cells. The following list exhausts the possibilities. The inequalities displayed are necessary for a violation.

| Peak cells | Inequalities |
|---|---|
| At least three | $3S>(2m+1)H$ |
| Exactly two, both $\le a$ | $2a>H$ |
| Exactly two, one full row $i$ above $a$, other cell $\le a$ | $y_i+a>H,\ (m-1)y_i<S-H$ |
| Exactly two full rows above $a$, with indices $i<j$ | $y_i+y_j>H,\ (m-1)y_j<S-H$ |

Indeed three positive cells imply $X\ge3(X-q)$ and $q\le(S-X)/(m-1)$, yielding $3S\ge(2m+1)X$. With two cells use their sum $X>H$ and $y_i\le q$ for a full row. Weakening all strict tests includes all boundaries. The certificate gives positive $P(H)$ on every nonempty resulting region, contrary to $P(H)<0$. Starting with the three-machine bound and applying deletion successively proves the three advertised upper bounds.

### 5.4. Reproducible rational certificate

The following data specify the certificate without a polyhedral library. Begin with the $m$ vertices $v_k=(A,\ldots,A,1,\ldots,1)$, with $k$ initial copies of $A$ for $0\le k<m$. Their convex hull is the sorted simplex (use successive coordinate differences for barycentric weights). For each halfspace $f\ge0$ in §§5.1–5.3 retain all satisfying vertices. For each pair $v,w$ with $f(v)>0>f(w)$ also retain the intersection $(f(v)w-f(w)v)/(f(v)-f(w))$. These points lie in the clipped region. Their hull is the full clip because every new extreme point is on an old edge or is an old vertex. Iterating this rule with extra nonextreme points still gives the correct hull.

For $P(H)$ the quadratic part on free coordinates is $(\sum d_i)^2-(m-1)\sum d_i^2\le0$ since $y_m=1$ is fixed. For $T(H,y_1)$ or $T(H,y_2)$ the chosen coordinate cancels from the quadratic part, leaving at most $m-2$ free coordinates with the same Cauchy–Schwarz bound. Minima can therefore be tested at vertices. Both gradient tests are affine on each region and use the same vertices. For the three exchange tests define $F(y)=T(H,z(y))$. For each pair of retained vertices test
$$
B(v,w)=2F((v+w)/2)-(F(v)+F(w))/2 .
$$
For $y=\sum\lambda_i v_i$ with nonnegative weights summing to one, $F(y)=\sum_{ij}\lambda_i\lambda_j B(v_i,v_j)$. Pair minima therefore lower-bound all interior values without a concavity assumption.

| $m$ | Indexed peak cases | Min. $P(H)$ in §5.3 | Min. $T(H,a)$ in §5.1 | Min. $T(H,b)$ in §5.1 |
|---:|---:|---:|---:|---:|
| 4 | 12 | $1/1000$ | $48/625$ | $203/21125$ |
| 5 | 17 | $489/107648$ | $361/1600$ | $127413/10764800$ |
| 6 | 23 | $191/27225$ | $841/2000$ | $2537/242000$ |

The three polarized pair minima in §5.2 are $91/10000$, $83/22500$ and $211/22500$ in the order of the cutoffs. The counts in the table are $2+m+\binom m2$ and include empty cases. The indispensable inputs are $m,H,A$, the sorted simplex, the halfspaces above and the four displayed polynomials or substitutions. The file `evidence/vertices.py` implements these instructions with integers and rational numbers.

The accompanying formal sources express the quadratic tests homogeneously. On a branch, linear forms $z_i$ in the capped coordinates give an identity $D F=z^\mathsf{T}Kz$ with positive integer multiplier $D$. Algebraic equality can be checked independently on coordinate unit vectors and pairwise sums, which determine every coefficient of a homogeneous quadratic. Establishing branch hypotheses and proving nonnegativity in the formal scheduling argument require the separate logical replay. The vertex argument above proves the real-weight inequalities directly.

## 6. Exact balanced subclasses

Consider any comparison schedule of least load $a$ and greatest load $U$. On four machines we have $2X+a\le3U$, and on five $5X+3a\le8U$. Indeed if $a=U$ equal loads minimize energy. Otherwise translate all loads by $-a$ and scale by $1/(U-a)$. Equal total load preserves the energy ordering after translation. The comparison vector now has extremes 0 and 1, even if a translated global load is negative. Cauchy–Schwarz still applies. Using §5's $P(H)$ at $H=3/2$ or $8/5$, the comparison box has vertices with $k=1,\ldots,m-1$ ones. The values $(m-1)H^2+(k-H)^2-(m-1)k$ are respectively $(4,1,0)$ and $(33/5,12/5,1/5,0)$. Concavity in the remaining coordinates proves $P(H)\ge0$. Since $H$ exceeds the normalized comparison mean, a peak above $H$ is impossible. Undo the translation to obtain the asserted inequalities.

Consequently, if **one and the same makespan-optimal schedule** has cap $C^*$ and minimum load at least $7C^*/9$ on four machines, every minimizer has peak at most $10C^*/9$. The corresponding five-machine condition is $a\ge19C^*/24$, giving $X\le9C^*/8$. The four- and five-machine capped partitions in §1 have load profiles $(7,9,9,9)$ and $(19,24,24,24,24)$, so the ratios are exact on these classes.

A limitation of load-only relaxations can be seen with capped loads $(23/40,23/40,1,1)$ and column loads $(23/20,2/3,2/3,2/3)$. Totals agree and the first energy exceeds the second by $13/2400$, although $23/20>8/7$. If both light rows supplied the peak completely, the remaining columns could receive no light cells. A single cell of $2/3$ cannot be a proper cell of a unit row, and two unit-row contributions would total at least $2(1-23/40)>2/3$. These vectors illustrate why a lower-bound witness requires a common instance of indivisible jobs.
