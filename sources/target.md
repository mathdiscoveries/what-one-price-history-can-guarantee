# Sharp worst-case power from one price history at fixed down frequency and entropy rate

For stationary ergodic binary sources with fixed down frequency and entropy rate, we determine the best worst-case rejection probability as the observed history grows. One deterministic sequence of p-values attains the answer for every such pair without knowing either parameter. The worst case can change with the length of the history. This limiting guarantee gives no uniform waiting time for rejection. At a critical level for independent moves, the answer is a sequence of normal probabilities that can itself oscillate.

## Setting

Fix up and down factors \(a>1\) and \(0<b<1\), with zero interest and \(d=(a-1)/(a-b)\in(0,1)\). Write \(\Omega_n=\{0,1\}^n\) for \(n\ge1\), \(K(x)=\sum_i x_i\) for the down count, \(U_n=K/n\), and \(B_{n,u}(x)=u^{K(x)}(1-u)^{n-K(x)}\) for \(0\le u\le1\), with \(0^0=1\). The nulls are
\[
 \mathcal N_n=\{B_{n,d}(x)g(K(x))/Z_g:\ g(0)\ge\cdots\ge g(n)>0\},
 \qquad \mathcal P_n=\{B_{n,u}:0<u\le d\},
\]
where \(Z_g\) normalizes the mass and \(\mathcal P_n\) is the power-utility subclass with \(g(k)=(b/a)^{\gamma k}\), \(0\le\gamma<\infty\).

All logarithms are natural, \(-\log0=+\infty\), and \(0\log0=0\). Put
\[
 h(u)=-u\log u-(1-u)\log(1-u),\qquad
 D(u\Vert d)=u\log(u/d)+(1-u)\log((1-u)/(1-d)).
\]
Let \(\mathcal A(q,H)\) consist of all shift-stationary ergodic binary laws \(A\) on one-sided infinite sequences with \(A(X_1=1)=q\in(0,1)\) and entropy rate \(H=\lim_n\mathsf H_A(X_1^n)/n\in[0,h(q)]\), where \(\mathsf H\) denotes Shannon entropy. Write \(A_n\) for the prefix law and
\[
 \ell_d(q)=-q\log t-(1-q)\log(1-t),\quad t=\min(q,d),\qquad R(A)=\ell_d(q)-H.
\]

A test of type \(s=\mathrm{det}\) uses only \(x\), and a test of type \(s=\mathrm{rnd}\) may also use an independent uniform variable on \([0,1]\). Write probabilities including this variable when present. A p-value \(p_n\in[0,1]\) is valid for \(\mathcal L_n\) if \(P(p_n\le v)\le v\) for all \(v\in[0,1]\) and \(P\in\mathcal L_n\). Define the best guaranteed rejection probability
\[
 V_{n,s}^{\mathcal L}(\mathcal B,\alpha_n)
 =\sup_{E:\ \mathrm{type}\ s,\ \sup_{P\in\mathcal L_n}P(E)\le\alpha_n}
       \ \inf_{A\in\mathcal B} A(E)
 \qquad(\mathcal L=\mathcal N,\mathcal P).
\]
The event uses only the length-\(n\) data and allowed randomization. The infimum is taken anew at each \(n\). All validity requirements are for fixed horizons.

## Main theorem

Let \(0<\alpha_n<1\), \(\alpha_n\to\alpha\in[0,1)\) and \(-n^{-1}\log\alpha_n\to c\in[0,\infty]\). Write
\[
 z=\max\{u\in[d,1]: D(u\Vert d)\le c\},\qquad
 f_s(u)=
 \begin{cases}
 0 &u=0,\ s=\mathrm{det},\\
 \alpha &0\le u\le z\ \text{in all other cases},\\
 1 &z<u\le1 .
 \end{cases}
\]
For every \(q,H\) as above, every \(s\), and either null,
\[
 V_{n,s}^{\mathcal L}(\mathcal A(q,H),\alpha_n)=W_{n,s}(q,H)+o(1).
 \tag{1}
\]
Except in the single case below, \(W_{n,s}\) is the constant
\[
 \min_{\nu\in\mathcal F(q,H)}\int f_s\,d\nu,\qquad
 \mathcal F(q,H)=\left\{\nu\text{ a probability on }[0,1]:
 \int u\,d\nu=q,\quad\int h(u)\,d\nu\ge H\right\}.
 \tag{2}
\]
A minimizer exists on at most three points, with at most one in each of \(\{0\},(0,z],(z,1]\).

**Critical case for independent moves.** At \(H=h(q)\) the only source is iid Bernoulli with parameter \(q\). If also \(q>d\) and \(c=D(q\Vert d)\), replace (2) by
\[
 W_{n,s}=\Phi\!\left(\frac{nD(q\Vert d)+\log\alpha_n}
 {\sqrt{nq(1-q)}\,\log(q(1-d)/(d(1-q)))}\right),
 \tag{3}
\]
where \(\Phi\) is the standard normal distribution function. Equation (1) still means convergence of the difference to zero, even if (3) has no limit.

**Simultaneous attainment.** For each type \(s\) there is one sequence \(p_{n,s}\), depending only on \(d\) besides the allowed inputs, valid for \(\mathcal N_n\) at every fixed horizon. For every fixed \(q,H\) and every level sequence above, the very same sequence satisfies
\[
 \inf_{A\in\mathcal A(q,H)}A(p_{n,s}\le\alpha_n)-W_{n,s}(q,H)\longrightarrow0.
\]
No uniformity of the error in the parameters is asserted. For \(H>0\) both this assertion and (1) continue to hold with alternatives restricted at horizon \(n\) to mixing Markov laws of order at most \(n\) with positive probabilities of both next symbols in every length-\(n\) context. Mixing here means \(A(E\cap T^{-j}F)\to A(E)A(F)\) for the shift \(T\) and all events \(E,F\).

**Fixed source.** These p-values also attain
\[
 -n^{-1}\log p_{n,s}\longrightarrow R(A)\quad A\text{-almost surely}
 \tag{4}
\]
for every fixed \(A\) above, using one independent uniform variable across horizons in the randomized case. For every such \(A\) and every sequence \(v_n\) valid even just for \(\mathcal P_n\),
\[
 A\!\left(\limsup_{n\to\infty} -n^{-1}\log v_n>R(A)\right)=0.
\]
The rate is zero exactly for independent identically distributed Bernoulli moves with \(q\le d\).

## Explicit consequences

### Positive limiting level

When \(\alpha>0\), \(z=d\). The randomized answer is \(\alpha+(1-\alpha)w\), with \(w=0\) for \(q\le d\) and \(w\) the smallest weight satisfying (5) below in its specified interval for \(q>d\).

The following rule gives a minimizing mixture in (2) for deterministic tests. Write \(P(u)=(u,h(u))\), \(Q=(q,H)\). Set \(v_*=1\) for \(\alpha\le d\). For \(\alpha>d\), let \(v_*\) be the unique solution in \((d,1)\) of
\[
 \tau(v_*)=\alpha,\qquad
 \tau(v)=\frac{h(d)-d h'(v)}{-\log(1-v)}
 = d+\frac{h(d)+d\log v}{-\log(1-v)},\quad d\le v<1 .
 \tag{P}
\]
Here \(\tau\) is continuous and strictly decreasing from \(1\) at \(d\) to the limit \(d\) at \(1\). Use the first applicable case. Except for the upper-side rule in case 2, take the weights expressing \(Q\) as a convex combination of the displayed graph points, putting the resulting masses at their horizontal coordinates.

1. If \(\alpha>d\) and \(H\le q h(v_*)/v_*\), use \(P(0),P(v)\) with \(v\in[\max(q,v_*),1]\) solving \(q h(v)/v=H\).
2. If \(Q\) is in the closed triangle with vertices \(P(0),P(d),P(v_*)\), use the three vertices when \(\alpha>d\). For \(\alpha\le d\), use the point on the upper side at coordinate \(q\), interpolating between \(P(0),P(d)\) if \(q\le d\) and between \(P(d),P(1)\) otherwise. The entropy integral can then exceed \(H\).
3. In the remaining region with \(q<d\), use \(P(0),P(u)\) with \(q\le u<d\) solving \(q h(u)/u=H\).
4. In the remaining region with \(q>d\), use \(P(d),P(v)\) with \(q\le v<v_*\) solving
\[
 h(d)+(q-d)\frac{h(v)-h(d)}{v-d}=H.
\]

The cases exhaust the domain and the indicated scalar solutions are unique. **Three points are necessary** throughout the open triangle in case 2 when \(\alpha>d\). There the minimizing probability measure is unique.

### Vanishing levels and rate classes

* When \(\alpha=0\) outside (3), both types give zero in (2) for \(q\le z\). For \(q>z\) the answer is the smallest \(w\in[(q-z)/(1-z),1]\) satisfying
\[
 (1-w)h(z)+w h\big(z+(q-z)/w\big)\ge H .
 \tag{5}
\]
* For every \(r\ge0\) with \(\mathcal B_r=\{A:R(A)\ge r\}\) nonempty among the stationary ergodic sources above, let \(p=\inf\{q\in(0,1):\ell_d(q)\ge r\}\). Both \(V_{n,s}^{\mathcal L}(\mathcal B_r,\alpha_n)\) and \(\inf_{A\in\mathcal B_r} A(p_{n,s}\le\alpha_n)\) equal \(G_s(p)+o(1)\), where \(y_+=\max(y,0)\) and
\[
 G_{\mathrm{rnd}}(p)=\alpha+(1-\alpha)\frac{(p-z)_+}{1-z},\qquad
 G_{\mathrm{det}}(p)=
 \begin{cases}
 p &\alpha\ge z,\\
 \alpha p/z &\alpha<z,\ p\le z,\\
 G_{\mathrm{rnd}}(p)&\alpha<z,\ p>z .
 \end{cases}
 \tag{6}
\]
At \(z=1\) the fraction is defined as zero.

For example, with \(d=1/4,\ q=1/2\) and \(\alpha_n=1/(n+1)\), the limiting guaranteed power for either test type is \(1/3\) at \(H=0\) and \(1/2\) at \(H=h(1/4)\).

## Finite observations and possible frequency limits

For a probability \(\mu\) on \(\Omega_n\) draw an edge of weight \(\mu(x)\) from the length-\((n-1)\) prefix to the length-\((n-1)\) suffix of each positive-mass word \(x\). Keep only incident vertices, using the empty word for \(n=1\). Balance means equality of incoming and outgoing weight at every vertex. Put \(J(\mu)=\mathsf H_\mu(X_n\mid X_1^{n-1})\), with empty conditioning allowed.

* The exact set of \(A_n\) for \(A\in\mathcal A(q,H)\) consists of the balanced \(\mu\) with strongly connected graph, \(\mu(X_1=1)=q\) and \(J(\mu)\ge H\). Its closure in total variation drops just the connectivity condition. For \(H>0\) every such connected law has a finite-order Markov realization. For a strictly positive exchangeable \(\mu\) (invariant under all coordinate permutations), order at most \(n\) with positive transitions and mixing suffices when \(H>0\).
* Every weak subsequential limit of the laws of \(U_n\) under arbitrary choices \(A^{(n)}\in\mathcal A(q,H)\) belongs to \(\mathcal F(q,H)\). Every member of \(\mathcal F(q,H)\) occurs as a full-sequence weak limit for some such choices. The same holds with the mixing order restriction above if \(H>0\).
* In particular, at any \(n\) and any \(H\in[0,h(q)]\), some source in \(\mathcal A(q,H)\) has exactly the prefix \(B_{n,q}\). For \(q\le d\) and \(H<h(q)\), even a positive rate in (4) permits worst-case rejection probability at most \(\alpha_n\) at every \(n\).

## Likelihood comparison for the market model

For \(M_n(x)=\sup_{P\in\mathcal N_n}P(x)\) and \(C_n(x)=\sup_{P\in\mathcal P_n}P(x)\), the pointwise likelihood cost accompanying (4) satisfies
\[
 \max_x\frac{M_n(x)}{C_n(x)}
 =(\kappa(d)+o(1))\sqrt n,\qquad
 \kappa(d)=\max_{0<u<d}\sqrt{2\pi u(1-u)}
 \left(1-\frac{u(1-d)}{(1-u)d}\right).
\]
Thus the logarithm of the maximum ratio is \(\frac12\log n+\log\kappa(d)+o(1)\). All asymptotics fix \(d\).

## Corollary for a longer efficiency horizon

For integers \(N=n+m\ge n\), let \(\mathcal N_{n,N}\) consist of the restrictions of laws in \(\mathcal N_N\) to their first \(n\) moves. All conclusions about optimal power, validity of the constructed p-values and almost sure evidence rates apply with this null for any choice \(N=N(n)\ge n\).

For \(m\ge1\) and every exchangeable law \(P\) on \(\Omega_N\),
\[
 P(X_1^n=x)\le\sqrt{\pi/e}\sqrt{N/m}\,B_{n,K(x)/n}(x).
\]
Define the likelihood price
\[
 \Lambda(n,m)=\max_{x\in\Omega_n}\sup_{P\in\mathcal N_{n,N}}\frac{P(x)}{C_n(x)}.
\]
For \(m\ge1\), the ratio is at most \(2\) whenever \(K(x)\ge nd\), and
\[
 \Lambda(n,m)\le\max\{2,\sqrt{\pi N/(e m)}\}.
\]
For fixed \(d\) and \(m\to\infty\) with \(m/n\to0\),
\[
 \Lambda(n,m)=(\sqrt{\pi/e}+o(1))\sqrt{n/m}.
\]
Thus a proportional extension of the horizon keeps the likelihood price bounded while leaving the limiting worst-case power unchanged.
