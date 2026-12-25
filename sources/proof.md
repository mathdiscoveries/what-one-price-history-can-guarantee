# Proof of the worst-case power theorem

Write \(B_{n,u}\) for the product law with down probability \(u\), \(U_n=K/n\) for the observed down fraction and \(\mathsf H\) for entropy in nats. The two nulls are nonincreasing positive count tilts of \(B_{n,d}\) and the products \(B_{n,u}\) with \(0<u\le d\). The alternative has a specified one-bit mean \(q\in(0,1)\) and entropy rate \(H\in[0,h(q)]\), where \(h\) is binary entropy. In taking worst cases we allow the stationary ergodic source to vary with the sample size.

For clarity, the level sequence has \(0<\alpha_n<1\), limit \(\alpha<1\) and exponential rate \(c=\lim(-\log\alpha_n)/n\), possibly infinite. Let \(z\) be the largest \(u\in[d,1]\) with Bernoulli divergence \(D(u\Vert d)\le c\). We prove that the best worst-case power equals, up to \(o(1)\), the minimum expected cost over probabilities \(\nu\) on \([0,1]\) with mean \(q\) and \(\int h\,d\nu\ge H\), denoted by \(\mathcal F(q,H)\). Cost \(f_s\) is 1 above \(z\) and \(\alpha\) elsewhere, except for cost 0 at zero for deterministic tests. Randomized tests may use an independent uniform draw. The critical iid case \(H=h(q),\ q>d,\ c=D(q\Vert d)\) has a normal approximation instead, derived in Section 5.

More precisely, \(B_{n,u}(x)=u^{K(x)}(1-u)^{n-K(x)}\), with \(0^0=1\), and \(\mathcal N_n\) consists of these reference masses at \(d\in(0,1)\) multiplied by a positive nonincreasing function of \(K\) and normalized. The power subclass is \(\mathcal P_n=\{B_{n,u}:0<u\le d\}\). Write \(D(u\Vert d)=-h(u)-u\log d-(1-u)\log(1-d)\), with \(h(u)=-u\log u-(1-u)\log(1-u)\) and \(0\log0=0\). Let \(\mathcal A(q,H)\) denote the stationary ergodic laws of the specified mean and entropy rate. For \(s\) deterministic or randomized, \(V_{n,s}^{\mathcal L}\) is the supremum over tests of type \(s\) of their infimal rejection probability over the alternatives, subject to rejection probability at most \(\alpha_n\) for each law in \(\mathcal L_n\). A valid p-value gives such tests at every level by thresholding.

The key to the upper bound on power is to realize or approximate mixtures of product **windows** inside ergodic processes with the required entropy rate. For the lower bound, a short pattern in the observed path supplies a deterministic substitute for a uniform draw on windows with down fraction bounded away from the endpoints. Both arguments preserve the exact significance constraint.

## 1. Realizing a finite window at a prescribed entropy rate

For a stationary binary process the conditional entropies
\[
 h_j=\mathsf H(X_{j+1}\mid X_1^j),\qquad j\ge0,
\]
decrease by conditioning and stationarity. By the chain rule the normalized block entropies are their Cesàro means, so the entropy rate exists and equals \(\inf_j h_j\). Thus every \(n\)-window law \(\mu\) of such a process has \(J(\mu)=h_{n-1}\ge H\). It is balanced on the graph of overlapping length-\((n-1)\) words by stationarity. Here each positive word is an edge of weight \(\mu(x)\) from its prefix to its suffix, and balance equates incoming and outgoing mass at every incident vertex. Each positive edge lies on a directed cycle. Indeed, if its tail were unreachable from its head, the set reachable from its head would have strictly more incoming than outgoing mass. Consequently no edges run between distinct strongly connected components. Almost surely the entire path of windows stays in a single component, so ergodicity requires just one positive component.

Conversely, assume balance and strong connectivity on the support. Start the vertex chain in its outgoing mass distribution, taking each edge with probability its weight divided by that of its tail vertex. Emit its last bit. Balance gives stationarity, and after \(n-1\) steps the vertex is the most recent \(n-1\) bits. Hence the \(n\)-window law is \(\mu\), including \(n=1\) with one vertex and independent edge draws. The chain of edges is finite and irreducible, hence stationary ergodic even if periodic. This Markov extension \(P^+\) has entropy rate \(J(\mu)\) by the chain rule. For the classical results on local invariance and maximal entropy, see [Chazottes, Gambaudo, Hochman and Ugalde](https://doi.org/10.1017/S0143385711000526) and [Goldstein, Kuna, Lebowitz and Speer](https://arxiv.org/abs/1508.04448).

### An ergodic extension with entropy zero, including irrational weights

Restrict the balance and normalization equations to the positive edges. Their affine solution space has a rational point and a rational direction basis by Gaussian elimination. In these coordinates surround \(\mu\) by a sufficiently small box with rational endpoints so that every corner still has strictly positive weights on this same support. In dimension zero use the single point. Express \(\mu=\sum_i a_i\mu_i\) as a convex combination of these rational corner flows. Take one common denominator \(L\). For each \(i\) the multiplicities \(L\mu_i(x)\) form a balanced strongly connected multigraph. Euler's circuit theorem gives a circuit of \(L\) edges from the same chosen vertex back to it in every case.

Partition the unit circle into successive half-open intervals of lengths \(a_i\). Choose a uniform point \(y\), and use the interval containing \(y+j\beta\bmod 1\) to choose circuit number \(j\), with fixed irrational \(\beta\) and \(j\in\mathbb Z\). Concatenate their edges and begin at an independent uniform offset \(r\in\{0,\ldots,L-1\}\) in circuit zero. Each edge emits its final bit. One step sends \((y,r)\) to \((y,r+1)\) for \(r<L-1\) and to \((y+\beta\bmod 1,0)\) otherwise. This preserves product measure. An invariant event has the same sections up to null sets at all offsets and its section at zero is invariant under irrational rotation. Such a section's indicator is constant almost everywhere, since each Fourier coefficient at an integer \(j\ne0\) is fixed by multiplication by \(e^{2\pi i j\beta}\ne1\) and thus vanishes. Thus the transformation is ergodic. Taking the bit sequence from the current position onwards commutes with shifting, so its one-sided law \(P^0\) is stationary ergodic.

All seams are legal because the common vertex matches. Iterating the overlap rule backwards for \(n-1\) steps shows that the edge at the current offset is the word of the last \(n\) bits ending there, even across several seams. Consequently
\[
 P^0(X_1^n=x)=\Pr(\text{current edge}=x)=
 \sum_i a_i\,\frac{L\mu_i(x)}{L}=\mu(x),
\]
where the first equality shifts an ending block to a starting block by stationarity. The construction allows real \(a_i\) and also works for \(n=1\).

A string of \(m\) bits uses at most \(m+1\) successive circuits. The corresponding partition of starting circle points has at most a constant times \(m+1\) intervals, from the translated interval boundaries. Even counting all \(L\) offsets, the block entropy is \(O(\log(m+1))\) for this fixed construction. Its rate is zero.

### Interpolating while keeping the window fixed

For \(0<H<J(\mu)\) choose \(m\ge n\) so large that \(\mathsf H_{P^0}(X_{m+1}\mid X_1^m)<H\). Mix the two \((m+1)\)-window distributions with weights \(1-\lambda,\lambda\) on \(P^0,P^+\). Their marginals at length \(n\) agree. Their mixed conditional entropy is continuous in \(\lambda\), being a difference of finite entropies, and reaches \(H\) at some \(0<\lambda<1\). Every allowed finite path of positive \(\mu\)-edges has positive probability under \(P^+\), and \(P^0\) uses only such paths. The mixed support is therefore strongly connected on the length-\(m\) vertices. Indeed, two allowed paths can be joined by a path between their terminal and initial vertices in the original graph. The Markov extension at this longer length now realizes the required entropy and marginal. For \(H=J(\mu)>0\) use \(P^+\) itself.

There is a shorter construction for positive exchangeable \(\mu\). On a current word \(x_1\ldots x_n\) of law \(\mu\), append \(x_1\) with probability \(1-\lambda\), and otherwise draw from \(\mu(X_n\in\cdot\mid X_1^{n-1}=x_2^n)\). Copying rotates the word and preserves \(\mu\) by exchangeability. The second update also preserves \(\mu\) by balance. The conditional entropy of the next bit given the word varies continuously from zero to \(J(\mu)\). For any prescribed positive rate up to \(J(\mu)\), choose a corresponding \(\lambda>0\). All bit transitions are positive, so the \(n\)-step matrix on words is strictly positive. The stationary finite-state chain is mixing, hence so is its output. Its entropy rate is the chosen conditional entropy.

Lastly, the balanced laws of mean \(q\) with \(J(\mu)\ge H\) form a closed set. Mixing any such law with an arbitrarily small positive proportion of \(B_{n,q}\) preserves the mean and balance, gives full support, and keeps \(J\ge H\) by concavity of conditional entropy (condition additionally on the mixture label). This proves the asserted closure and exact characterization.

In particular \(B_{n,q}\) itself has full support and \(J=h(q)\), so all rates \(H\in[0,h(q)]\) are possible with exactly this prefix. For \(q\le d\) its rejection probability is at most \(\alpha_n\) by validity. This includes sources with \(H<h(q)\), for which the fixed-source rate proved in Section 7 is positive. At each prescribed time a different source can therefore conceal that rate.

## 2. Which down fractions can appear?

For any such source,
\[
 nH\le\mathsf H(X_1^n)
 \le \log(n+1)+\mathbb E\log\binom nK
 \le \log(n+1)+n\mathbb E h(U_n).
 \tag{7}
\]
The middle inequality conditions on \(K\), and the last uses the binomial probability at its fitted parameter being at most one. Also \(\mathbb E U_n=q\). Bounded continuity of \(u,h(u)\) puts every weak subsequential limit of the frequency laws in \(\mathcal F(q,H)\) of (2).

For any \(\nu\in\mathcal F(q,H)\), set
\[
 L_n(\nu)=\int B_{n,u}\,\nu(du).
\]
This law is balanced and exchangeable with mean \(q\), and \(J(L_n(\nu))\ge\int h(u)\,\nu(du)\) by conditioning additionally on \(u\). Choose the prefix
\[
 \mu_n=(1-\epsilon_n)L_n(\nu)+\epsilon_n B_{n,q},\qquad \epsilon_n=1/(n+1).
\]
It is positive, balanced, exchangeable and has mean \(q\) and \(J\ge H\). Section 1 provides an ergodic source \(A^{(n)}\) of exactly the required rate for every \(n\), including the rotation construction for \(H=0\) and the mixing Markov construction of order at most \(n\) for \(H>0\). Under the unsmoothed mixture, first drawing \(u\sim\nu\) gives \(\mathbb E[(U_n-u)^2]\le1/(4n)\). For every continuous \(\varphi\) on \([0,1]\) and \(\delta>0\) we therefore have
\[
 \left|\mathbb E_{\mu_n}\varphi(U_n)-\int\varphi\,d\nu\right|
 \le \omega_\varphi(\delta)+2\|\varphi\|_\infty\left(\frac{1}{4n\delta^2}+\epsilon_n\right),
\]
where \(\omega_\varphi\) is its modulus of continuity. Letting \(n\to\infty\) then \(\delta\downarrow0\) proves full-sequence weak convergence. Together with (7) this gives the exact limit set.

At fixed \(n\) we may instead let the smoothing weight tend to zero. Test power is a linear functional of the prefix probabilities with coefficients in \([0,1]\), averaging over any randomization. Hence for every test the infimum of its power is at most its power under \(L_n(\nu)\) **at that very horizon**, including with the indicated restriction for \(H>0\).

The set \(\mathcal F(q,H)\) is compact for weak convergence and contains \(\delta_q\). The cost \(f_s\) of (2) is bounded and lower semicontinuous, so the minimum is attained. On each of the three specified cells replace the conditional distribution, when present, by its mean. This keeps the mean in the cell, preserves cost, and increases or preserves the entropy integral by concavity. This proves the support bound.

## 3. Upper bounds on guaranteed power

Fix arbitrary tests of level \(\alpha_n\) under just the power null. Write \(e_n(u)\) for their rejection probabilities under \(B_{n,u}\). For \(0<u\le d\) we have \(e_n(u)\le\alpha_n\). Continuity in \(u\) extends the bound to zero, where a deterministic test must have \(e_n(0)=0\) because \(\alpha_n<1\).

For fixed \(d<u\le1\) with \(D(u\Vert d)<c\), we have \(e_n(u)\to0\). In fact, under \(B_{n,u}\) the log likelihood ratio against \(B_{n,d}\), divided by \(n\), converges in probability to \(D(u\Vert d)\) by the law of large numbers, with the all-one case immediate. For any finite \(b'\) strictly between this divergence and \(c\), the part of the rejection probability on which the ratio is at most \(\exp(nb')\) is at most \(\alpha_n\exp(nb')\), tending to zero. This works unchanged for randomized tests.

The divergence is continuous and strictly increasing on \([d,1]\), as its interior derivative is \(\log(u(1-d)/(d(1-u)))\). Thus \(\limsup e_n(u)\le f_s(u)\) everywhere except possibly at \(u=z>d\) with \(D(z\Vert d)=c\). If a minimizing finite mixture from Section 2 has no such atom, integration proves the desired upper bound.

Suppose \(H<h(q)\) and this atom is present. First mix in a proportion \(\eta\in(0,1)\) of \(\delta_q\), making the entropy constraint strict. Move the entire mass \(a'\) now at \(z\) to \(z-\epsilon>d\). The mean drops to \(q-a'\epsilon\). Restore \(q\) by mixing in a proportion
\[
 \frac{a'\epsilon}{1-q+a'\epsilon}
\]
of \(\delta_1\). For sufficiently small \(\epsilon>0\), continuity keeps the entropy constraint satisfied. Charge the restoring mass cost one even if \(z=1\). All other atoms now obey the upper bounds, and the shift left has preserved their assigned costs. Taking the limsup first, then \(\epsilon\downarrow0\) and \(\eta\downarrow0\), proves the bound in (2). If \(H=h(q)\), strict concavity forces \(\nu=\delta_q\), so the only untreated case is exactly (3). The argument works for arbitrary test sequences and hence for the suprema by choosing near optimizers.

## 4. Construction of one test at all levels

Use three p-values. With \(k=K(x)\), the first is
\[
 T_n(x)=\Pr\{\mathrm{Bin}(n,d)\ge k\}.
\]
Under a nonincreasing count tilt any upper tail has probability at most its binomial probability. Indeed the covariance of its increasing indicator and \(g(K)\) under the reference is nonpositive, by averaging the product of their differences on two independent copies. Thus \(T_n\) is valid by monotonicity of the tail. For \(U_n\ge d\),
\[
 T_n\le\exp[-nD(U_n\Vert d)] .
 \tag{8}
\]
This follows by minimizing \((1-d+de^v)^n e^{-vk}\) over \(v\ge0\), taking a limit for \(k=n\).

The second is \(B_n^*=\min(1,M_n/Q_n)\), with \(M_n\) the null likelihood supremum and \(Q_n\) the positive code distribution given in Section 7. Since \(\mathbb E_P(Q_n/M_n)\le\sum_x Q_n(x)=1\) for every null \(P\), Markov's inequality gives validity.

The third, \(S_{n,s}\), is an independent uniform draw for randomized tests. Here is the deterministic version. Put
\[
 m=\min(n,4+\lfloor\sqrt{\log(n+1)}\rfloor),\qquad
 L=\lfloor\sqrt m\rfloor .
\]
Look for the marker \(10^{m-1}\), a one followed by \(m-1\) zeros. If the first full occurrence starts at position \(j\), let the score be \(Y=(1+((j-1)\bmod L))/L\). If absent let \(Y=0\). Define
\[
 S_{n,\mathrm{det}}(x)=\Pr\{Y(X)\le Y(x)\mid K(X)=k\},
 \tag{9}
\]
using the uniform distribution on words of count \(k\). This is a valid conditional p-value including ties, since the probability of scores whose cumulative probability is at most \(v\) is at most \(v\). Every null has exactly this conditional distribution.

With \(w_n=1/(n+3)\), use
\[
 p_{n,s}=\min\{1,\ T_n/w_n,\ B_n^*/w_n,\ S_{n,s}/(1-2w_n)\}.
 \tag{10}
\]
The union bound proves validity. No input to (10) depends on the source or significance sequence.

### Why the deterministic score works

For every compact subinterval of \((0,1)\), uniformly over words with \(k/n\) in it,
\[
 S_{n,\mathrm{det}}(x)\le Y(x)+o(1).
 \tag{11}
\]
To see this, under the uniform count law let \(a_j\) be the probability that the first marker starts at \(j\), for \(1\le j\le n-m+1\). The numbers are nonincreasing. The event at \(j+1\) implies that the first start when scanning from position 2 is \(j+1\), with no earlier start from 2 onward. The probability of the latter condition through that occurrence is \(a_j\) by equality in law of shifted segments. Moreover \(a_1\le1/m\) for \(n\ge 2m-1\), since starts at positions 1 through \(m\) are mutually exclusive and equally likely. For integer \(0\le b'\le L\), the partial sums of \(\mathbf1\{1+((j-1)\bmod L)\le b'\}-b'/L\) have absolute value at most \(L\). Summation by parts bounds the excess mass on those residues over \((b'/L)\sum a_j\) by \(La_1\).

Write \(u=k/n\in[\delta,1-\delta]\), \(\delta>0\). Under \(B_{n,u}\), each disjoint length-\(m\) block has marker probability at least \(\delta^m\). Conditioning on \(K=k\) costs at most \(n+1\) because \(k\) is a binomial mode at \(u=k/n\), by consecutive mass ratios. The absence probability is therefore at most
\[
 (n+1)\exp[-\lfloor n/m\rfloor\delta^m]=o(1),
\]
since \(m=O(\sqrt{\log n})\). Together with \(L/m\to0\) this proves (11), also at score zero.

For an arbitrary stationary source (possibly varying with \(n\)), scan the \(L\) length-\(n\) windows starting at positions \(1,\ldots,L\). The chance of a marker start at any given position is at most \(1/m\) by stationarity and separation. Exclude starts in positions \(1,\ldots,L-1\) and \(n-m+2,\ldots,n-m+L\), at probability cost at most \(2L/m\). Then all windows either see no marker, or see the same first marker in absolute coordinates. In the latter case the scores run once through the entire grid \(1/L,\ldots,1\). Also their down fractions differ by at most \(L/n\).

Let \(I_n\) denote the rejection indicator for (10) at \(\alpha_n\). For every nonnegative continuous \(\psi\) supported on a compact subset of \((0,1)\), uniformly over stationary sources,
\[
 \mathbb E[\psi(U_n) I_n]\ \ge\ \alpha\,\mathbb E\psi(U_n)-o(1).
 \tag{12}
\]
For \(\alpha=0\) this is immediate. Otherwise fix \(0<b'<\alpha\). If the first fraction is in the support of \(\psi\), all \(L\) fractions are in a slightly larger compact subinterval eventually. By (11), scores at most \(b'\) imply rejection for large \(n\), since \((1-2w_n)\alpha_n\to\alpha\). On the unexcluded paths the fraction of these scores is at least \(\lfloor b'L\rfloor/L\). Average the weighted indicators over the shifts, replacing each weight by the first at cost at most the modulus of continuity at \(L/n\). Outside the first weight's support use nonnegativity. Stationarity identifies the expected average with the left side of (12). The excluded paths cost at most \(2\|\psi\|_\infty L/m\). Let \(b'\uparrow\alpha\). For randomized tests (12) holds for every nonnegative continuous \(\psi\) on \([0,1]\), directly by the independent uniform component.

## 5. Matching lower bounds and the critical case

For any sequence of stationary sources, take a subsequence along which the measures
\[
 \nu_n(B)=\Pr(U_n\in B),\qquad
 \rho_n(B)=\Pr(U_n\in B,\ I_n=1)
\]
converge weakly to \(\nu,\rho\). Such subsequences exist by compactness on \([0,1]\), and \(0\le\rho\le\nu\). By (12), \(\rho\ge\alpha\nu\) on \((0,1)\) in the deterministic case and everywhere in the randomized case, by testing against nonnegative continuous functions with compact support in the respective sets. On every compact subset of \((z,1]\), (8) forces rejection for all sufficiently large \(n\), since the minimum divergence there exceeds \(c\), and \(-n^{-1}\log(w_n\alpha_n)\to c\). This assertion is vacuous for \(z=1\). Testing against continuous functions supported there gives \(\rho=\nu\) on \((z,1]\). At \(z=1\) we have \(\alpha=0\). In all cases
\[
 \lim\Pr(I_n=1)=\rho([0,1])\ge\int f_s\,d\nu
 \tag{13}
\]
along the subsequence. For fixed \(q,H\), Section 2 puts \(\nu\) in \(\mathcal F(q,H)\). Applying this to sources within \(1/n\) of each infimum along a subsequence realizing the liminf proves the lower bound in (2). The same bound holds for the restricted families. The upper bounds of Section 3 applied even to the power null, so this proves all comparisons outside (3).

If \(H=h(q)\), all \(h_j=h(q)\). Equality in the conditioning inequality means independence of each next bit from its whole past block, hence the source is iid Bernoulli with parameter \(q\). In the remaining case \(q>d,\ c=D(q\Vert d)\), set
\[
 Z_n=\log(B_{n,q}/B_{n,d}),\quad
 \sigma=\sqrt{q(1-q)}\log(q(1-d)/(d(1-q)))>0,\quad b_n=-\log\alpha_n.
\]
Under \(B_{n,q}\), \(Z_n\) is a sum of iid terms of mean \(D(q\Vert d)\) and variance \(\sigma^2\). For any admissible test, its power is at most
\[
 \Pr_q\{Z_n\ge b_n-n^{1/4}\}+e^{-n^{1/4}}
\]
by integrating against \(B_{n,d}\) on the complement. Conversely \(B_{n,d}(K\ge k)\le e^{-Z_n(k)}\), since the likelihood ratio is increasing in \(k\) and has expectation one under \(B_{n,d}\). Thus (10) rejects whenever \(Z_n\ge b_n+\log(1/w_n)\). Both shifts are \(o(\sqrt n)\). The central limit theorem for the standardized sum has uniform distribution-function convergence by continuity of the normal limit, also for left limits. These two bounds yield (3) up to \(o(1)\) even for oscillating standardized thresholds.

### Simultaneity of the guarantee

Write \(a_{n,s}\) for the worst-case power of (10) on the specified alternative class at level \(\alpha_n\). For each \(n\), validity and inclusion give
\[
 a_{n,s}\le V_{n,s}^{\mathcal N}\le V_{n,s}^{\mathcal P}.
\]
Outside (3), (13) bounds the liminf of the left side below by (2), and Section 3 bounds the limsup of the right side above by (2). In (3) the two normal bounds sandwich the entire chain with errors tending to zero. These arguments apply unchanged to the restricted alternatives, since the upper bounds use only Section 2's window approximations or the iid source. The choice of the marker, weights, code and binomial tail in (10) was fixed before choosing \(q,H\) or the levels. In particular the auxiliary \(b'\) and \(\psi\) in (12) are only for analysis. Thus for each type a single sequence works for all those choices. For deterministic tests it is a function of the observed word and \(d\) alone.

## 6. Evaluating the power formulas

When \(\alpha=0\), cost is mass above \(z\). For \(q\le z\), use \(\delta_q\). If \(q>z\), write \(w=\nu((z,1])\). The mean requires \(w\ge(q-z)/(1-z)\). At \(w<1\) the two conditional means are \(u\le z\) and \(v=(q-(1-w)u)/w>z\). For fixed \(w\), Jensen's inequality bounds the entropy integral by \((1-w)h(u)+w h(v)\), which increases with \(u\) up to \(z\). In the interior its derivative is \((1-w)(h'(u)-h'(v))>0\), and continuity covers endpoints. Setting \(u=z\) gives a feasible pair of means and realizes the maximum with two atoms. At \(w=1\) the maximum is \(h(q)\). This proves (5) and existence of its smallest feasible weight. For \(d=z=1/4\) and \(q=1/2\) the lower endpoint is \(1/3\), feasible at \(H=0\). At \(w=1/2\) the two means are \(1/4,3/4\), giving entropy integral \(h(1/4)\). This is the first feasible weight at \(H=h(1/4)\), since the maximal entropy integral strictly increases with \(w\) for \(q>z\). Indeed it is the height at \(q\) of the chord from \(z\) to \(z+(q-z)/w\) on the strictly concave entropy graph, and the right endpoint moves left as \(w\) increases.

### Solving the positive-level problem

If \(\alpha>0\), then \(c=0\) and \(z=d\). For the randomized cost the only varying term is \(1-\alpha\) times mass above \(d\), giving the stated formula by the preceding optimization.

For the deterministic cost consider the graph points \(P(x)=(x,h(x))\). The following threshold determines which chords give the minimum.

**Threshold lemma.** For \(d\le v<1\) put
\[
 L(v)=-\log(1-v)=h(v)-v h'(v),\qquad N(v)=h(d)+d\log v.
\]
Then
\[
 \tau(v)=\frac{h(d)-d h'(v)}{L(v)}
 =d+\frac{h(d)+d\log v}{L(v)}
\]
is continuous and strictly decreasing on \([d,1)\), with \(\tau(d)=1\) and \(\lim_{v\uparrow1}\tau(v)=d\).

**Proof.** Since \(h'(v)=\log(1-v)-\log v\), the first numerator is \(dL(v)+N(v)\). We have \(N(d)=(1-d)L(d)>0\) and \(N'(v)=d/v>0\). This gives the value at \(d\), positivity of \(N\) and continuity since \(L>0\). The limit follows because \(N\) stays bounded while \(L\) diverges. For the monotonicity,
\[
 (1-v)L(v)^2 (N/L)'(v)=G(v):=d\,\frac{(1-v)L(v)}v-N(v).
\]
Here \(G(d)=0\), and
\[
 \left(\frac{(1-v)L(v)}{v}\right)'=\frac{v-L(v)}{v^2}<0
\]
because \(L(v)=\int_0^v(1-x)^{-1}dx>v\). Thus \(G(v)<0\) for \(v>d\), giving strict decrease even though the right derivative at \(d\) vanishes. \(\square\)

By the threshold lemma, for \(d<\alpha<1\) equation (P) has exactly one solution \(v_*\in(d,1)\), with \(\tau(v_*)=\alpha\). For \(\alpha\le d\) put \(v_*=1\), with no finite interior root even at \(\alpha=d\). The ratio \(h(x)/x\) decreases strictly for \(0<x\le1\), since its interior derivative is \(-L(x)/x^2\) (using the same definition of \(L\) for \(0<x<d\)). Also the secant slope from \(P(d)\) to \(P(v)\) strictly decreases with \(v>d\) by strict concavity.

These facts justify the following partition for \(Q=(q,H)\). Case 1 applies if \(\alpha>d\) and \(H\le qh(v_*)/v_*\). The line from \(P(0)\) to \(P(v_*)\) lies above the graph at \(q>v_*\), so this case includes all such \(q\) when \(v_*<1\). The equation \(qh(v)/v=H\) has a unique solution on \([\max(q,v_*),1]\) by the bounds on \(H\). In the remaining region \(q\le v_*\), the point \(Q\) is on or above the base segment from \(P(0)\) to \(P(v_*)\). Case 2 takes the remaining points of the closed triangle with this base and third vertex \(P(d)\). Its vertices are affinely independent by strict concavity. Above the triangle the point lies between the graph and one of the two upper sides. For \(q<d\) (case 3), \(qh(u)/u\) decreases from \(h(q)\) to the upper side's height as \(u\) runs from \(q\) to \(d\). For \(q>d\) (case 4),
\[
 h(d)+(q-d)\frac{h(v)-h(d)}{v-d}
\]
decreases from \(h(q)\) to the upper side's height as \(v\) runs from \(q\) to \(v_*\). Thus each height \(H\) above a side determines a unique such chord, including an endpoint of the chord when \(H=h(q)\). No point lies above the triangle at \(q=d\).

For optimality, if an affine function \(l\) and \(\lambda\ge0\) satisfy
\[
 l(x)\le f_{\mathrm{det}}(x)-\lambda h(x)\quad(0\le x\le1),
 \tag{14}
\]
then \(l(q)+\lambda H\) is a lower bound for every feasible cost. A mixture with mean \(q\), entropy integral \(H\) and support on contacts attains it. We give the lines explicitly.

* **Case 1.** For \(v<1\), take \(\lambda=1/L(v)\) and the tangent \(l(x)=-\lambda h'(v)x\) to \(1-\lambda h(x)\) at \(v\). It is zero at zero. On \((0,d]\) the gap \(\alpha-\lambda h(x)-l(x)\) has derivative \(\lambda(h'(v)-h'(x))<0\) since \(x\le d<v\). Its minimum there is \(\alpha-\tau(v)\ge0\) by the threshold lemma and \(v\ge v_*\), with equality exactly for \(v=v_*\). At \(v=1\) use \(\lambda=0,\ l(x)=x\), valid since \(\alpha>d\).
* **Case 2.** When \(\alpha>d\), the threshold lemma gives \(v_*>d\) and \(\tau(v_*)=\alpha\). Thus the low-interval gap for the same tangent at \(v_*\) vanishes at \(d\) and is strictly positive for \(0<x<d\), by the strict derivative inequality just proved. Strict convexity on \((d,1]\) gives the only high contact \(v_*\). Together with zero these are exactly the three contacts. Since \(\lambda>0\), equality requires entropy integral \(H\) and support on those contacts. Affine independence gives unique weights, all positive in the open triangle. On the base the weight at \(d\) vanishes, in agreement with case 1. When \(\alpha\le d\), the triangle ends at 1. The piecewise linear interpolation through \((0,0),(d,\alpha),(1,1)\) is convex and below the cost, with the two slopes equal at \(\alpha=d\). Jensen's inequality gives its value at \(q\) as a lower bound. The upper-side mixture attains that value, and its entropy integral is at least \(H\) precisely because \(Q\) lies in the triangle.
* For case 3 take \(\lambda=\alpha/L(u)\) and \(l(x)=-\lambda h'(u)x\), the tangent to \(\alpha-\lambda h(x)\) at \(u\). It vanishes at zero and the higher cost above \(d\) preserves (14).
* For case 4 take
\[
 \lambda=\frac{1-\alpha}{h(v)+(d-v)h'(v)-h(d)}
\]
with positive denominator by strict concavity. Use the tangent at \(v\) to \(1-\lambda h(x)\). Its gap from \(\alpha-\lambda h(x)\) on \((0,d]\) decreases strictly to zero at \(d\) by the same derivative computation and the choice of \(\lambda\). The denominator equals \(L(v)(1-\tau(v))\), so the intercept is
\[
 1-\lambda L(v)=\frac{\alpha-\tau(v)}{1-\tau(v)}.
\]
By the threshold lemma, \(d<v<v_*\) implies \(\tau(v)>\alpha\) if \(\alpha>d\), and \(\tau(v)>d\ge\alpha\) otherwise. Thus the intercept is strictly negative and (14) holds. At the shared side \(v=v_*<1\) it becomes zero and the tangent is exactly the case 2 certificate. At \(v_*=1\) the side itself is covered by case 2. Likewise the boundary \(u=d\) of case 3 is covered by case 2, with the same two-point mixture. At \(H=h(q)\) any chord used has all its mass at \(q\) by strict concavity.


### Classes defined by an evidence rate

Write \(\ell_d(q)=-q\log t-(1-q)\log(1-t)\) for \(t=\min(q,d)\), and \(R=\ell_d(q)-H\). Let \(\mathcal B_r\) contain all such sources with \(R\ge r\), assuming it is nonempty.

For the rate class \(\mathcal B_r\), the possible means are exactly those with \(\ell_d(q)\ge r\), by nonnegative entropy and availability of entropy zero. For \(z<1\) the randomized envelope is \(G_{\mathrm{rnd}}(q)=\alpha+(1-\alpha)(q-z)_+/(1-z)\). The deterministic envelope is \(q\) when \(\alpha\ge z\), and otherwise interpolates linearly through \((0,0),(z,\alpha),(1,1)\). Both are zero for \(z=1\). These functions are nondecreasing convex minorants of \(f_s\) on \([0,1]\). To verify sharpness for an arbitrary mean \(q\), in the randomized case take \(\delta_q\) up to \(z\), then interpolate between \(z\) and 1. In the deterministic case with \(\alpha\ge z\) interpolate between 0 and 1. With \(\alpha<z\), interpolate first between 0 and \(z\), then between \(z\) and 1. The successive slopes in this last case are ordered because \(\alpha/z\le(1-\alpha)/(1-z)\) for \(z<1\). If \(z=1\), \(\alpha=0\) and the zero cost is attained for both types. Thus (2) at \(H=0\) equals \(G_s(q)\) by Jensen's inequality and these constructions.

For the lower bound on \(\mathcal B_r\), any limit \(\nu\) in (13) has mean at least \(p\), the infimum of possible means. Hence \(\int f_s\,d\nu\ge G_s(p)\). For the upper bound take any admissible fixed \(q\) and use (1) at \(H=0\). Then take \(q\) down to the infimum, using continuity of \(G_s\). This also handles \(p=0\). In particular for \(0<\alpha<d\) and \(0<p<d\) the two guarantees are \(\alpha p/d\) and \(\alpha\), respectively. The distinction comes from the all-up word which no deterministic level below one can reject.

## 7. Likelihood cost and the almost sure rate of the same tests

Here are the market calculations, including the sharp constant. With \(z'=(b/a)^\gamma\), normalizing the power tilt gives Bernoulli parameter \(dz'/(1-d+dz')\), exactly the interval \((0,d]\). Maximizing the product mass over its closure gives \(C_n(x)=B_{n,\min(k/n,d)}(x)\) by differentiating its log on \((0,1)\) and checking the endpoints.

Let \(b_{n,j}(u)=\binom nj u^j(1-u)^{n-j}\) and \(F_n(k)=\sum_{j\le k}b_{n,j}(d)\). The truncation mixture of [Jauch, Barrientos, Peña and Matteson](https://arxiv.org/abs/2110.04852) follows here by putting \(g(n+1)=0\) and expanding \(g(k)=\sum_{j\ge k}(g(j)-g(j+1))\). Each conditional law \(B_{n,d}(\cdot\mid K\le j)\) has mixture weight \((g(j)-g(j+1))F_n(j)/Z_g\) and is itself a limit by using \(\mathbf1_{\{K\le j\}}+\epsilon\) as tilt. At a word of count \(k\), the best truncation is \(j=k\), so
\[
 M_n(x)=B_{n,d}(x)/F_n(k),\qquad
 \frac{M_n(x)}{C_n(x)}
 =\begin{cases}
 [b_{n,k}(k/n)S_{n,k}]^{-1}& k\le nd,\\
 1/F_n(k)& k>nd,
 \end{cases}\qquad S_{n,k}=F_n(k)/b_{n,k}(d).
 \tag{15}
\]
At \(k=0\) the ratio is one. Along \(k/n\to u\in(0,d)\), the term \(b_{n,k-j}(d)/b_{n,k}(d)\) in \(S_{n,k}\) tends for fixed \(j\) to \(r(u)^j\), with \(r(u)=u(1-d)/((1-u)d)\). Indeed each successive backward ratio is \(i(1-d)/((n-i+1)d)\) at count \(i\le k\), and eventually these are uniformly bounded by a constant less than one. Extending the sum by zeros, geometric domination gives \(S_{n,k}\to1/(1-r(u))\), the familiar fixed-frequency factor in [Zhu, Li and Hayashi](https://arxiv.org/abs/2211.01688). Stirling's formula gives \(1/(\sqrt n b_{n,k}(k/n))\to\sqrt{2\pi u(1-u)}\).

For all \(1\le k<n\) the last scaled reciprocal is bounded by an absolute constant times \(\sqrt{(k/n)(1-k/n)}\) by Stirling with bounded multiplicative errors. Since \(S_{n,k}\ge1\), the scaled ratio tends to zero for \(k/n\to0\). When \(k/n\to d\) from below or at equality, each fixed backward term tends to one, so \(S_{n,k}\to\infty\) by summing arbitrarily many fixed terms. On \(k>nd\) the denominator \(F_n(k)\ge F_n(\lfloor nd\rfloor)\to1/2\) in the sense that the lower bound tends to \(1/2\), by the binomial central limit theorem. These estimates cover all boundary subsequences. The interior limiting function extends by zero at \(0,d\) and has a positive maximum. Rounding an interior maximizer gives the lower bound, while extracting a convergent subsequence of maximizing fractions gives the matching upper bound \(\kappa(d)\) for the scaled maximum. Taking logs proves the sharp log cost. In particular \(1\le M_n/C_n=O_d(\sqrt n)\) uniformly.

For completeness construct \(Q_n\) by mixing over orders \(j\ge0\) with weights \(2^{-j-1}\). At order \(j\) use fair independent initial bits up to time \(\min(j,n)\), then independent uniform \([0,1]\) down parameters, one drawn once for each \(j\)-bit history. Conditional on these parameters use the one indexed by the last \(j\) bits at each step. This defines a positive normalized word law. For \(j<n\), integration gives the mass
\[
 2^{-j}\prod_{w\in\{0,1\}^j}
 \left[(N_w+1)\binom{N_w}{N_{w1}}\right]^{-1},
\]
where \(N_{wi}\) counts overlapping occurrences of context \(w\) followed by \(i\) and \(N_w=N_{w0}+N_{w1}\). This is the integral of the corresponding Bernoulli factors, with empty products of observations contributing one. For each fixed \(j\),
\[
 -\log Q_n\le (2j+1)\log 2+2^j\log(n+1)
  +\sum_{N_w>0}N_w h(N_{w1}/N_w).
\]
By the ergodic theorem applied simultaneously to finite words, the sum divided by \(n\) tends almost surely to \(h_j\), including zero-probability contexts by boundedness of \(h\). Taking the infimum over \(j\) gives \(\limsup -n^{-1}\log Q_n\le H\) almost surely. Also \(U_n\to q\) almost surely, so (15) and the bound on \(M_n/C_n\) imply \(-n^{-1}\log M_n\to\ell_d(q)\). The code term in (10) therefore guarantees liminf evidence rate at least \(R=\ell_d(q)-H\), since \(\log(1/w_n)=o(n)\).

### Almost sure converse for every power-valid sequence

Finally \(R=h(q)-H+D(q\Vert t)\ge0\) with \(t=\min(q,d)\), using the same divergence formula with \(t\) in place of \(d\). Its zero set follows from the independence argument in Section 5 and strict positivity of divergence for unequal parameters. For a fixed source \(A\), Shannon–McMillan–Breiman for stationary ergodic finite alphabets gives \(-n^{-1}\log A_n(X_1^n)\to H\) almost surely. Together with frequency convergence this yields
\[
 n^{-1}\log(A_n(X_1^n)/B_{n,t}(X_1^n))\to R
 \quad A\text{-almost surely}.
\]
Fix any power-valid sequence \(v_n\) and \(\epsilon>0\). Write \(D_n\) for the event that this likelihood ratio is at most \(e^{n(R+\epsilon/2)}\), and \(E_n=\{v_n\le e^{-n(R+\epsilon)}\}\). Since \(0<t\le d\), the denominator has full support and is a power law. The independent uniform draw, if used, has the same distribution on both sides. Thus
\[
 A(D_n\cap E_n)
 =\int_{D_n\cap E_n}\frac{A_n(x)}{B_{n,t}(x)}\,dB_{n,t}
 \le e^{n(R+\epsilon/2)}B_{n,t}(E_n)\le e^{-n\epsilon/2},
\]
with the uniform factor implicit. This is summable. By the first Borel–Cantelli lemma the intersection occurs only finitely often almost surely. Since \(D_n\) holds eventually almost surely, so does \(E_n^c\). Intersect these probability-one events over \(\epsilon=1/j\), \(j\ge1\), to obtain \(\limsup_n -n^{-1}\log v_n\le R\) almost surely. No independence across horizons is needed. Applying this to (10) and combining with its liminf proves (4) for the very tests attaining (1).

## 8. Corollary for a longer efficiency horizon

Write \(N=n+m\), and denote the prefix null by \(\mathcal N_{n,N}\). Product laws extend by the same product. A length-\(N\) tilt induces the prefix tilt \(k\mapsto\mathbb E[g(k+Y)]\), \(Y\sim\mathrm{Bin}(m,d)\), which remains positive and nonincreasing. Thus
\[
 \mathcal P_n\subseteq\mathcal N_{n,N}\subseteq\mathcal N_n.
\]
The power bounds, p-value validity and evidence rates follow by inclusion, even if \(N\) changes with \(n\).

### An exchangeable prefix bound

Take \(m\ge1\). Conditional on a total of \(i\) ones, exchangeability gives a word \(x\) of length \(n\) with \(k\) ones prefix probability \(\binom m l/\binom N i\), where \(l=i-k\). It is zero unless \(0\le l\le m\). For any \(0<w<1\), cancellation gives
\[
 \frac{\binom m l}{\binom N i\, B_{n,k/n}(x)}
 =\frac{b_{n,k}(w)}{b_{n,k}(k/n)}
   \frac{b_{m,l}(w)}{b_{N,i}(w)}.
 \tag{16}
\]
The first factor is at most one. We choose \(w\) to maximize the denominator of the second factor after multiplying both binomial masses there by \(\sqrt{w(1-w)}\).

For integers \(j\ge0,\ r\ge1\) define
\[
 c_j=\frac{\sqrt{2\pi}(j+1/2)^{j+1/2}e^{-j-1/2}}{j!},\qquad
 E_r=\frac{\sqrt{2\pi/r}(r+1)^{r+1}e^{-r-1}}{r!},\qquad
 \psi(r)=E_r/c_r .
\]
Let \(F(y)=y\log y\). The log increment of \(c_j\) is \(F(j+3/2)-F(j+1/2)-1-\log(j+1)\). Its derivative in real \(j\ge0\) is positive since
\[
 \int_{j+1/2}^{j+3/2}\frac{dy}{y}>\frac1{j+1}
\]
by strict convexity. Hence \(c_j\) is log-convex. By Stirling it tends to one, so all log increments are negative and \(c_0=\sqrt{\pi/e}\ge c_j\ge1\). Also
\[
 \log\psi(r)=F(r+1)-F(r+1/2)-\tfrac12\log r-\tfrac12 .
\]
Its derivative \(\log((r+1)/(r+1/2))-1/(2r)\) is negative by \(\log(1+t)\le t\). Thus \(\psi(N)\le\psi(m)\).

The maximum of \(\sqrt{2\pi r w(1-w)}\,b_{r,j}(w)\) occurs at \(w=(j+1/2)/(r+1)\) by differentiating its logarithm. Substitution yields
\[
 \frac1{\psi(r)}\le \frac{c_j c_{r-j}}{E_r}
      =\max_w\sqrt{2\pi r w(1-w)}\,b_{r,j}(w)
      \le \frac{c_0}{\psi(r)}.
\]
Indeed \(c_j c_{r-j}\ge c_r\) by monotonicity and \(c_j\ge1\), and the log of the product is convex in the integer index, with maximum at the endpoints. At \(w=(i+1/2)/(N+1)\), use the lower bound for the denominator in (16) and the upper bound for the numerator. This gives at most
\[
 c_0\sqrt{N/m}\,\psi(N)/\psi(m)\le\sqrt{\pi/e}\sqrt{N/m}.
\]
Averaging over \(i\) proves the exchangeable assertion, including \(k=0,n\). For \(k\le nd\) the fitted product mass equals \(C_n(x)\).

### Large counts and sharpness

For \(k\ge nd\), the prefix inclusion and (15) bound the ratio by \(1/F_n(k)\). Here \(F_n(k)\ge1/2\) by the integer-mean binomial median property (see [Kaas and Buhrman](https://ir.cwi.nl/pub/8056/8056D.pdf)). We give the details. By coupling the Bernoulli trials with uniform draws it suffices to increase \(d\) to \(k/n\). For \(0<k\le s=n-k\), put \(p_i=b_{n,i}(k/n)\), extended by zero outside the support. For \(1\le j\le k\) define \(R_j=p_{k+j}/p_{k-j}\) with \(R_0=1\). For \(0\le j<k\),
\[
 \frac{R_{j+1}}{R_j}
 =\frac{1+1/s-j(j+1)/s^2}{1+1/k-j(j+1)/k^2}.
\]
The sign of this ratio minus one is the sign of \((1/k-1/s)[j(j+1)(1/k+1/s)-1]\). Hence \(R_j\) first weakly decreases then weakly increases. The differences \(\Delta_j=p_{k+j}-p_{k-j}\), \(1\le j\le s\), pass at most once from nonpositive to nonnegative, including \(j>k\). Since \(\sum j\Delta_j=0\) by the mean, \(\sum\Delta_j\le0\) (compare weights to a positive constant at the crossing, or all terms vanish). This gives \(\Pr(X\le k)\ge1/2\). For the other side, \(p_{k-1}/p_k=s/(s+1)<1\), and for \(1\le j<k\) the successive multipliers of \(p_{k-j}/p_{k+j-1}\) satisfy
\[
 \frac{p_{k-j-1}}{p_{k-j}}\frac{p_{k+j-1}}{p_{k+j}}
 =\frac{k-j}{s+j+1}\frac{k+j}{s-j+1}\frac{s^2}{k^2}
 =\frac{1-j^2/k^2}{(1+1/s)^2-j^2/s^2}<1 .
\]
Thus \(p_{k-j}\le p_{k+j-1}\) for \(1\le j\le k\). Summing gives \(\Pr(X<k)\le\Pr(X\ge k)\). Reflection now gives the result for \(k>s\), with degenerate endpoints immediate. This proves the upper bound on \(\Lambda(n,m)\).

For the sharp regime \(m\to\infty,\ m=o(n)\), choose \(k\) nearest \(n/(2m)\), so \(k\to\infty\) and \(u=k/n\to0\). The length-\(N\) truncation at \(k\) is a limit of null laws as in Section 7. Its prefix probability at this word is \(B_{n,d}(x)(1-d)^m/F_N(k)\). Put \(w=k/N\) and \(r=w(1-d)/((1-w)d)\to0\). Every backward ratio from count \(k\) is at most \(r\), hence \(F_N(k)\le b_{N,k}(d)/(1-r)\) eventually. Dividing by \(C_n(x)=B_{n,u}(x)\) and using (16) with \(l=0\) gives
\[
 \Lambda(n,m)\ge(1-r)e^{-nD(u\Vert w)}
 \frac{(1-w)^m}{b_{N,k}(w)} .
\]
By \(\log t\le t-1\), \(nD(u\Vert w)\le n(u-w)^2/[w(1-w)]=O(k(m/n)^2)=o(1)\). Since \(mw\to1/2\) and \(w\to0\), \((1-w)^m\to e^{-1/2}\). Stirling gives \(1/b_{N,k}(w)\sim\sqrt{2\pi k(1-w)}\sim\sqrt{\pi n/m}\). The lower bound matches the upper bound because \(N/n\to1\) and \(n/m\to\infty\).

## Relation to prior work

[Ramdas, Ruf, Larsson and Koolen, *Testing exchangeability: fork-convexity, supermartingales, and e-processes*](https://arxiv.org/abs/2102.00630) develop sequential exchangeability tests with universal inference and Markov alternatives. [Vovk's batch tests](https://arxiv.org/abs/2305.05284) also use Markov alternatives. [Ryabko and Astola](https://arxiv.org/abs/cs/0506094) use universal coding to test serial independence, and [Boris Ryabko](https://arxiv.org/abs/1912.06542) studies asymptotic p-values against the fair binary null. [Ram and Ramdas](https://arxiv.org/abs/2604.25280) study optimal wealth growth for iid hypotheses. The code in Section 7 serves the fixed-source rate objective. The additional marker statistic in Section 4 supplies a guarantee even for sources varying with the horizon.

[Daniil Ryabko](https://arxiv.org/abs/1107.4165) studies uniform consistency for stationary ergodic families. [Larsson, Ruf and Ramdas](https://arxiv.org/abs/2601.05217) show (Theorem 1.5) that for arbitrary hypotheses the infimum over all tests of the sum of the two worst-case error probabilities is one minus the total variation distance between the weak-* closed convex hulls. Here the objective is the exact asymptotic worst-case rejection probability at prescribed significance levels, including intermediate values between zero and one. The two constraints on the source produce the frequency moment region of Section 2. The construction in Section 1 draws on the classical marginal extension problem surveyed by [Pivato](https://arxiv.org/abs/math/0108081). It lets the adversary realize the required prefixes while maintaining the exact entropy rate. Stationarity then lets a deterministic test attain the interior level, with a distinct cost at zero frequency. The normal approximation in the independent case uses only the usual simple-hypothesis likelihood bounds and central limit theorem.

[Vovk](https://arxiv.org/abs/1906.09256) compares unrestricted exchangeability and iid randomness, including their [finite and infinite sequence versions](https://arxiv.org/abs/2512.22162). [Dümbgen, Samworth and Wellner](https://arxiv.org/abs/1905.03009) bound density ratios for hypergeometric approximation by binomial laws. Section 7 fixes a risk-neutral ceiling and restricts the count tilt. Section 8 compares prefix probabilities with the best product fit to the observed word and separates the horizon dependence of that ratio from the invariance of optimal limiting power. All validity guarantees here are at fixed observation horizons.
