# Proof of the memory threshold

## Setup and claim

Let \(0<\alpha<1\), let \(\mathcal R\) be a known finite set of at least two positive magnitudes, and observe \(m\ge1\) initial signs followed by \(n\) signed increments \(X_t=R_tS_t\) in \(\pm\mathcal R\). The last \(m\) signs before \(t\) form the word \(W_t\). The filtration is the observed history, with both components of each increment arriving together. A null law is any law with zero conditional increment means at the scored times. A randomized test is a terminal payoff in \([0,1]\) with expectation at most \(\alpha\) under every null. Trading uses real predictable stakes with \(C_0=\alpha\), \(C_t=C_{t-1}+y_tX_t\ge0\) on every record, and payoff \(1_{\{C_n\ge1\}}\).

Set \(D=2^m,\ h=n(n-1)/(2D)\). Under \(P_u\) the initial signs and one hidden sign \(H_w\) per word are independent fair signs, \(S_t=H_{W_t}E_t\) with iid sign noises independent of the initial signs and table and of mean \(\theta\) satisfying \(\theta^2\sqrt h=u\), and magnitudes are iid with full-support law \(\nu\) independent of the sign construction. Put \(\mu=E_\nu R,\ v=E_\nu R^2,\ \rho=\mu/\sqrt v\). For a compact nonempty \(K\subset(0,\infty)\) and large enough \(h\), the regret of one payoff is the supremum over \(u\in K\) of optimal randomized power at \(u\) minus its own power there. We prove that for \(n,h\to\infty\) and at least two strengths this regret can vanish exactly when \(m\to\infty\), and derive the limiting optimum and minimal regret in each regime.

For fixed memory let \(B,A\) be independent standard \(D\)-dimensional Brownian motions on \([0,1]\), using their joint augmented natural filtration. Write \(Z=\rho B+\sqrt{1-\rho^2}A\),
\(a_u=\sqrt{u\sqrt{2/D}}\), \(L_u(z)=e^{-Da_u^2/2}\prod_i\cosh(a_u z_i)\), and \(L_\pi=\int L_u\,d\pi(u)\) for a probability \(\pi\) on \(K\). Write \(V_m(\pi)\) for the maximum of \(E[F L_\pi(Z_1)]\) over \(\mathcal C_\alpha\) defined in Section 2, and \(V_m(u)\) for a point mass. The proposed fixed-memory limits for optimal average power and minimal regret are \(V_m(\pi)\) and \(\Delta_m(K)=\max_\pi[\int V_m(u)\,d\pi(u)-V_m(\pi)]\), respectively.

Write \(r_*=\min\mathcal R,\ b_*=\max\mathcal R,\ \sigma=\sqrt{1-\rho^2}\). Use \(P_0\) for the reference law of independent fair signs (including the initial ones) and independent iid magnitudes of law \(\nu\). This is a null law. All pathwise trading constraints below use the full tree. We prove the fixed-memory result first. The obstruction to adaptation will come from a property of optimal Brownian martingales before their terminal time.

## 1. Two finite-tree facts

Each admissible capital is a martingale under every null law, so its success indicator is a feasible randomized test. Conversely, a feasible randomized test \(f\) has a superhedge starting with \(\alpha\). Indeed the one-step cost for required nonnegative capitals \(p(x)\) is
\[
 \max_{r,s\in\mathcal R}\frac{s p(r)+r p(-s)}{r+s}.
\]
At initial wealth \(c\) a stake must lie above every \((p(r)-c)/r\) and below every \((c-p(-s))/s\). These intervals intersect precisely from that cost onwards. Each displayed average uses a zero-mean two-point law. Iterating backwards and maximizing over initial signs therefore gives the worst null expectation and a covering strategy. Any spare capital may be retained. Freeze at the first capital at least one. The terminal capital still dominates \(f\), and every capital now lies in \([0,2]\), since \(|y_t|b_*\le C_{t-1}\) before freezing.

We also use a way to convert fractional capital to success. Starting at \(c\in[0,1]\), for \(k\) ticks stake \(\min(c,1-c)/b_*\) with \(c\) updated each time. Under iid fair ticks with magnitude law \(\nu\), capital remains in \([0,1]\), has constant expectation, and at each interior step hits an endpoint with probability at least \(\nu(b_*)/2\). Success probability is at least \(c-(1-\nu(b_*)/2)^k\). Given any observed past under \(P_u\), the next sign mean has absolute value at most \(\theta\), by conditioning on the table. Coupling sequentially to fair ticks costs at most \(k\theta/2\) in probability. Thus at fixed \(m\) taking \(k=\lfloor n^{1/4}\rfloor\) makes both errors vanish uniformly for bounded \(u\) and tick laws with \(\nu(b_*)\) bounded below. This conversion needs no parameter estimates.

## 2. The Brownian feasible set and its dual

Throughout Sections 2–6, \(m\) is fixed. In the joint Brownian filtration, let \(\mathcal H_B,\mathcal H_A\) be the closed spaces of terminal square-integrable stochastic integrals against \(B,A\) respectively. By Itô isometry, orthogonality and Brownian martingale representation,
\[
 L^2=\mathbb R\oplus\mathcal H_B\oplus\mathcal H_A.
\]
For instance, representation follows by applying Itô's formula to exponential martingales with deterministic step integrands in the two motions. Their terminal values span a dense subspace, by uniqueness of the Gaussian-weighted Laplace transform on each finite time grid and approximation by grids. Bounded continuous functions of finitely many past coordinates used as step coefficients are dense among integrands in the predictable \(L^2\) norm, by simple predictable approximation and ordinary finite-dimensional \(L^2\) approximation.

For \(0\le c\le1\), the set \(\mathcal C_c=[0,1]\cap(c+\mathcal H_B)\), with the interval interpreted pointwise a.s., is weakly compact and convex in \(L^2\). Membership says exactly that the conditional expectation martingale stays in \([0,1]\), starts at \(c\) and uses only \(B\) for gains. In particular all maxima defining \(V_m\) exist. For any square-integrable weight \(L\), the linear maximum over \(\mathcal C_\alpha\) equals
\[
 \inf_{q\in\mathbb R,\ G\in\mathcal H_A}
 \{q\alpha+E(L-q-G)_+\}.
\]
Indeed apply the compact-convex minimax theorem to
\(E[FL]+q(\alpha-EF)-E[FG]\) on the weakly compact box \(0\le F\le1\) and the linear multiplier space. The expression is separately continuous affine. Minimizing first imposes the constraints, whereas maximizing first takes the positive part. This proves the dual formula. The same infimum is obtained using simple continuous step coefficients by the \(L^2\) density above.

## 3. Passage from records to Brownian power

Identify the words with the \(D\) standard basis vectors \(e_w\). Define linearly interpolated paths starting at zero on the time grid \(t/n\) by increments
\[
 \Delta B^n_t=\sqrt{D/n}\, e_{W_t} X_t/\sqrt v,\qquad
 \Delta A^n_t=\sqrt{D/n}\, e_{W_t}(S_t-\rho X_t/\sqrt v)/\sigma,\qquad
 Z^n=\rho B^n+\sigma A^n.
\]
Under \(P_0\) they converge jointly to \(B,A,Z\) in continuous path space. In fact the first two increments are martingale differences, with zero cross covariance and identical conditional covariance matrices \((D/n)e_{W_t}e_{W_t}^{\mathsf T}\). The counts of each word divided by \(n\) converge uniformly over prefixes to elapsed time divided by \(D\). At each fixed time this follows by the \(O_m(n)\) variance bound from independence of disjoint windows, then by a finite grid and monotonicity. Increments are bounded by \(C/\sqrt n\), so the martingale functional central limit theorem applies. Equivalently apply the martingale CLT to linear combinations of increments over time blocks and use the fourth-moment bound \(C(j-i)^2/n^2\) for sums over \(i<t\le j\) by the martingale fourth-moment inequality. Interpolation gives the continuous-time fourth-moment tightness bound \(C|s-t|^2\). The argument works unchanged along varying laws converging to a full-support law, using the current moments at each \(n\).

Write \(\mathcal L^n_u=dP_u/dP_0\). Conditional on a table \(H\) the density is \(\prod_t(1+\theta H_{W_t}S_t)\). Its logarithm is
\[
 \theta\sqrt{n/D}\,H\cdot Z^n_1-n\theta^2/2+O(n\theta^3).
\]
The time subscript 1 on interpolated paths means the terminal time. Since \(\theta^2 n/D=a_u^2\sqrt{n/(n-1)}\) and \(n\theta^3\to0\) uniformly on \(K\), averaging over the table gives
\[
 \sup_{u\in K}|\mathcal L^n_u-L_u(Z^n_1)|\ \longrightarrow\ 0
 \quad\text{in }L^1(P_0).
 \tag{1}
\]
Indeed the error tends to zero on bounded sets of \(Z^n_1\), and both families are dominated by \(C\exp(C|Z^n_1|)\). Every fixed exponential moment of \(|Z^n_1|\) is uniformly bounded by the conditional fair-sign exponential bound applied to each signed sum of its coordinates, then summing over the finitely many sign vectors. The same proof applies to the uniform perturbations in the statement. In particular expectations against bounded variables converging jointly with the paths pass to the limit with these weights, uniformly in \(u\). This follows by truncation and continuity on compact sets, or by taking subsequences \(u\to u_0\). Weights averaged against weakly converging probabilities on \(K\) work as well.

### Upper bound by projection

For any sequence of randomized decisions, use Section 1 to obtain dominating stopped terminal capitals \(Y_n\in[0,2]\). Pass to a subsequential joint weak limit \((B,A,Y)\) under the reference laws, possible by tightness. Then \(EY=\alpha\). For every bounded continuous simple predictable integrand \(g\) as in Section 2,
\[
 E\left[Y\int_0^1g_t\cdot dA_t\right]=0.
\]
Indeed replace the finitely many grid times in \(g\) and its integral by rounded-down grid points on the discrete paths. The discrete identity holds by conditional orthogonality of the price and residual increments and martingale orthogonality across times. The integrals converge jointly by continuity and are uniformly bounded in second moment. This proves the identity, then density extends it to all integrands.

Consequently \(Y'=E[Y\mid B,A]\) belongs to \(\alpha+\mathcal H_B\) and lies in \([0,2]\). Stop its continuous conditional expectation martingale on first reaching 1. The resulting terminal \(F\) belongs to \(\mathcal C_\alpha\) and dominates \(Y'\wedge1\). For every \(u\) the limiting upper bound on power along this subsequence is
\[
 E[L_u(Z_1)(Y\wedge1)]\le E[L_u(Z_1)(Y'\wedge1)]\le E[L_u(Z_1)F].
 \tag{2}
\]
Here we used \(f_n\le Y_n\wedge1\), (1), and conditional Jensen. The same \(F\) works for the whole profile. This projection handles possible discrete overshoots and all information in the record beyond the two path limits.

### Lower bound by simple integrals

First suppose the input moments used to form the discrete paths are correct. Fix \(F\in\mathcal C_\alpha\). We can approach its entire power profile \(E[L_u(Z_1)F]\) from below with arbitrarily small uniform loss. Contract its martingale towards \(\alpha\) by replacing \(F\) by \((1-\varepsilon)F+\varepsilon\alpha\). This costs at most \(\varepsilon\) in power and keeps the martingale at distance at least \(d=\varepsilon\min(\alpha,1-\alpha)>0\) from both boundaries. Approximate the contracted integrand by a bounded continuous simple one \(b\). For \(M=\alpha+\int b\cdot dB\), the expected squared uniform error can be made arbitrarily small by Doob's inequality. In particular the probability of \(M\) leaving \((d/2,1-d/2)\) and the \(L^2\) error at time 1 can both be made arbitrarily small.

Implement the simple integral on the discrete paths by rounded-down observation times and step intervals, placing stake \(\sqrt{D/n}\,b_{W_t}/\sqrt v\) with the current vector coefficient. Omit the first and last \(k=\lfloor n^{1/4}\rfloor\) observations from the integral and both paths (set those increments to zero, still using the actual words). These omissions have vanishing effect on path convergence by the maximal inequality. Call the unrestricted capital path \(M^n\). It converges jointly to \(M\) with the driving paths by the finite continuous step construction. For a safe implementation freeze this integral permanently before any step whose worst possible move could leave \([0,1]\). Use the final \(k\) observations for the conversion in Section 1. Since worst possible moves are \(O(n^{-1/2})\), the implemented pre-conversion capital is bounded below by
\[
 \big((M^n_1\vee0)\wedge1\big) -
 1_{\{\min M^n\le d/3\ \text{or}\ \max M^n\ge1-d/3\}}
 \tag{3}
\]
for large \(n\). In (3) the minimum and maximum are over the entire simulated path. The subtracted event is closed in path space, so its limiting upper probability under the alternative is bounded by its Brownian probability weighted by \(L_u\), using (1). This is uniformly small by Cauchy–Schwarz and the uniform second moment bound on the weights. The clipped terminal value converges in weighted expectation and differs from the desired contracted payoff in weighted mean by arbitrarily little, again by Cauchy–Schwarz. Conversion costs \(o(1)\). This proves the asserted simultaneous lower approximation.

## 4. The exact regret and learning the magnitude law

The map \((\rho,u)\mapsto L_u(\rho B_1+\sqrt{1-\rho^2}A_1)\) is continuous in \(L^2\) on compact parameter sets by exponential domination. Thus \(V_m(u)\) and \(V_m(\pi)\) are continuous in \(\rho\) and their respective arguments, with weak convergence for \(\pi\), by the uniform bound on \(F\). For \(\pi\) use uniform finite-rank approximation of the continuous \(L^2\)-valued function on \(K\) by partitions of unity. The same continuity gives joint continuity of \(E[L_u F]\) in \(u\) and weak \(F\in\mathcal C_\alpha\).

For any \(\pi_n\to\pi\) weakly, (2) bounds the limsup of optimal average power by \(V_m(\pi)\), and (3) applied to a maximizer at \(\pi\) bounds the liminf from below by the same number. Compactness of \(\mathcal P(K)\) gives uniform convergence, including point masses. For regret define
\[
 R=\min_{F\in\mathcal C_\alpha}\ \max_{u\in K}
     \{V_m(u)-E[F L_u(Z_1)]\}.
\]
The minimum exists by weak compactness. Maximizing over probabilities on \(K\) gives the same inner maximum. Interchanging extrema by compact-convex minimax for this separately continuous affine functional gives \(R=\Delta_m(K)\) with the maximum attained. At finite \(n\) the worst regret is at least its average under each \(\pi\), hence the limiting lower bound \(\Delta_m(K)\) for either class. Using (3) for a minimizing \(F\) and uniform convergence of the benchmark gives the matching upper bound.

Here are details ensuring a **single rule for unknown \(\nu\)** at fixed \(m\). They apply to either a specified average or the worst regret. For integers \(j\ge1\) take the compact set of laws having all atom masses at least \(1/j\), skipping empty sets. For each center law in this set choose a Brownian optimal \(F\) for the objective there, then a simple rule as above with loss less than \(1/(4j)\), using that center's normalization. Make the errors in the bound using (3) strictly smaller than this tolerance. For this fixed rule the limiting lower bound from (3) is lower semicontinuous in the true law and \(u\). Indeed under true moments \((v,\rho,\sigma)\) and center moments \((v_c,\rho_c,\sigma_c)\), the two input paths converge to
\[
 \widetilde B=\sqrt{v/v_c}\,B,\qquad
 \widetilde A=(Z-\rho_c\widetilde B)/\sigma_c .
\]
The simple integral is continuous in these paths. Clipping is continuous and the negative of the closed-event indicator is lower semicontinuous. The weighted expectations obey the same lower bound along **any** convergent sequence of true laws and strengths by (1), truncation and weak convergence. The limiting target average or regret is continuous in the true law by the preceding continuity and compactness. For an average one can equivalently use the continuous weight \(L_\pi\). For regret use compactness in \(u\) to make the bound simultaneous.

It follows that each center has a neighborhood in the compact set where, for all sufficiently large \(n\), its rule has average power at least the true limiting optimum minus \(1/j\), or power at least \(V_m(u)-\Delta_m(K)-1/j\) throughout \(K\), respectively. Otherwise a sequence approaching the center with \(n\to\infty\) contradicts the strict margin just proved. Take a finite subcover, with a common sufficiently large horizon and a positive Lebesgue number. Project the empirical magnitude law from the first \(k\) observations onto the compact set in Euclidean distance. Select a cover member containing the relative ball about this estimate of radius one third the Lebesgue number, breaking ties in fixed order. Uniformly over the compact set the true law belongs to that member except with probability tending to zero by the empirical second-moment error bound \(E\|\widehat\nu-\nu\|^2\le1/k\) before projection. Increase the horizon so this probability is below \(1/j\). The selection depends only on omitted magnitudes, independent of all signs and remaining magnitudes under every alternative. Thus conditioning on the selection does not change the performance of any fixed selected rule. All rules remain pathwise safe. Choose increasing deterministic horizon thresholds tending to infinity and use the last eligible \(j\), sitting out if none qualifies. Every fixed full-support law eventually belongs to all the relevant compact sets. Finally (1) makes the perturbed and unperturbed laws uniformly close in total variation, so the same rules cover the perturbations as well.

## 5. Conditional optimality, uniqueness and strict concavity

Fix \(L=L_\pi\), including the case of a point mass. For \(0\le s<1,\ z\in\mathbb R^D,\ 0\le c\le1\), define
\[
 J(s,z,c)=\max_{F\in\mathcal C_c} E\left[F L(z+\sqrt{1-s}\, Z_1)\right].
 \tag{4}
\]
The Brownian paths here are fresh, with time rescaled to length one. For the remainder of this section and Section 6 the filtration is Brownian. On bounded \(z\)-sets the weight and its first two spatial derivatives have all finite moments uniformly over \(s\), by their exponential bounds. In particular \(J\) is locally Lipschitz in \(z\) and locally \(1/2\)-Hölder in \(s\) uniformly in \(c\), by coupling with the same \(Z_1\). It is concave in \(c\) by mixing payoffs. It is continuous there, including at the endpoints by Cauchy–Schwarz applied to \(F\) and \(1-F\) with means \(c,1-c\). These estimates give joint continuity.

If \(C\) is an optimal martingale for the problem starting at time zero, then at every deterministic \(s<1\)
\[
 E[C_1 L(Z_1)\mid\mathcal F_s]=J(s,Z_s,C_s)\quad\text{a.s.}
 \tag{5}
\]
The same principle holds for a start at any fixed earlier state, using the translated evidence path. To see the upper bound, condition on the two paths up to \(s\). The future integral is a \(B\)-integral on the fresh paths for almost every past, by independent increments and predictable simple approximation (take a subsequence converging in conditional mean square). Brownian rescaling therefore gives feasibility in (4). For equality, at fixed \(s\) take a countable list of optimizers for rational \(z,c\) with \(0<c<1\). Adjust a listed payoff of mean \(c_0\) to mean \(c\) by mixing with zero if \(c<c_0\), or one if \(c>c_0\), using weight \(c/c_0\) or \((1-c)/(1-c_0)\), respectively, on the listed payoff. This preserves feasibility. The supremum of the adjusted conditional values equals \(J\) by continuity and approximation at interior \(c\), and is exact at the endpoints. The first entry within any positive tolerance is measurably selectable. Such continuations paste onto \(C_s\) by rescaling the future integrals. Their conditional integral second moments are at most one, so countable pasting is admissible. Any strict shortfall in (5) on a set of positive probability could thus be improved. This also proves (5) when the starting budget is arbitrary.

We give a short-time estimate used twice below. With \(r=1-s\), a feasible continuation \(F\in\mathcal C_c\) on fresh paths satisfies
\[
 E[F L(z+\sqrt r Z_1)]
 = c L(z)+\rho\sqrt r\,\nabla L(z)\cdot E[F B_1]+O(r),
 \tag{6}
\]
uniformly over \(F,c\) and \(z\) in each compact set. The \(A_1\) term vanishes by orthogonality. The error follows by Taylor's formula with the second derivative bounded by \(C\exp(C|Z_1|)\) along the segment. For each unit vector \(e\), the maximum of \(e\cdot E[F B_1]\) is
\[
 I(c)=\varphi(\Phi^{-1}(c)),\qquad 0<c<1,
\]
where \(\varphi=\Phi'\), with value zero at both endpoints. Indeed the upper-tail indicator of \(e\cdot B_1\) of probability \(c\) is optimal by subtracting its cutoff times the mean constraint. It belongs to \(\mathcal C_c\) by representation in the filtration of \(B\) alone. Thus \(|E[F B_1]|\le I(c)\), and for an optimal continuation with \(\nabla L(z)\ne0\),
\[
 e(z)\cdot E[F B_1]\ \ge\ I(c)-\frac{C\sqrt r}{\rho|\nabla L(z)|},
 \qquad e(z)=\nabla L(z)/|\nabla L(z)|.
 \tag{7}
\]

Every optimizer in (4) is binary. Indeed run its martingale from the given state toward maturity. For any deterministic times tending up to 1, its conditional variance of terminal wealth tends to zero almost surely by martingale convergence and continuity of the filtration. Thus the vector in (7) for the actual continuation tends to zero, by conditional Cauchy–Schwarz against the normalized future \(B\) increment (subtract \(C_s\) from terminal wealth). The evidence tends to a finite point different from zero almost surely, since the remaining Brownian time at the start was positive. For this \(L\) each derivative in a nonzero coordinate has that coordinate's sign, by the product of coshes and positivity of the strengths. Hence the limiting gradient is nonzero. Applying (5) and (7) along the countable sequence forces \(I(C_1)=0\). This proves the assertion.

Averaging two distinct optimizers at the same budget would yield a nonbinary optimizer, proving uniqueness. Likewise any nontrivial convex combination of binary optimizers of different means is nonbinary on a set of positive probability. Thus \(c\mapsto J(s,z,c)\) is **strictly concave** for every \(s<1,z\).

## 6. Why two strengths cannot share an optimizer

The difficulty in applying (7) is that a martingale close to expiration could already have capital very close to zero or one. We prove that at any strictly earlier deterministic time its capital can still be near the initial budget with the evidence near any specified vector. This is a support assertion, with no lower bound uniform in the time to maturity.

### A bound on rapid capital changes

Let \(C\) be optimal starting at \((0,0,\alpha)\). Fix \(T<1\), a finite radius \(M\) and \(0<\eta<1\). For deterministic \(0\le s<t\le T\), \(\delta=t-s\), on \(\{|Z_s|\le M\}\) we have
\[
 \Pr\!\left(\sup_{s\le v\le t}|C_v-C_s|\ge\eta\ \middle|\ \mathcal F_s\right)
 \le C_{\eta,M,T}\sqrt\delta .
 \tag{8}
\]
To prove it let \(f(c)=J(s,Z_s,c)\). By (5), the martingale property of conditional values, and the regularity of (4),
\[
 0\le f(C_s)-E[f(C_t)\mid\mathcal F_s]\le C_{M,T}\sqrt\delta.
\]
For the upper estimate compare \(J(t,Z_t,c)\) with \(J(s,Z_s,c)\) uniformly in \(c\). The exponential derivative bound and (4) bound the difference by \(C_M e^{C|Z_t-Z_s|}(|Z_t-Z_s|+\sqrt\delta)\), which has the claimed conditional mean bound. Strict concavity and compactness give a positive uniform lower bound for
\[
 f((x+y)/2)-(f(x)+f(y))/2
\]
over \(|x-y|\ge\eta/2,\ x,y\in[0,1],\ s\le T,\ |Z_s|\le M\). Set \(x=C_s,y=C_t\) and take conditional expectations. Jensen bounds the resulting expectation above by half the preceding concavity loss. This bounds the conditional probability of terminal displacement at least \(\eta/2\) by \(C\sqrt\delta\). The nonnegative submartingale \((|C_v-C_s|-\eta/2)_+\) and its maximal inequality give (8).

In fact for each \(p>0\), uniformly on \(|Z_s|\le M\),
\[
 \Pr\{|C_t-C_s|\ge\eta\mid\mathcal F_s\}\le C_{p,\eta,M,T}\delta^p .
 \tag{9}
\]
Here are details of the amplification. The chance the evidence moves more than one from \(Z_s\) at any time in this interval is bounded by \(C_D e^{-c_D/\delta}\) by the Brownian maximal tail bound. On a deterministic fine grid including both endpoints, start at \(s\) and mark successively the first grid time at which the capital has moved by at least \(\eta/(2l)\) from its last marked level, with \(l\) a positive integer. Require the evidence at each starting mark to have norm at most \(M+1\). By (8) at the finitely valued grid times, the conditional probability of \(l\) such moves is at most \((C_l\sqrt\delta)^l\), by iteration. On paths with terminal displacement at least \(\eta\) and evidence motion at most one, every sufficiently fine grid gives at least \(l\) marks. Indeed continuity makes the overshoot at a mark less than \(\eta/(2l)\), and fewer moves plus the unfinished remainder cannot account for displacement \(\eta\). Conditional Fatou and \(l>2p\) prove (9). All conditional estimates used here involve only deterministic times on countably many grids.

### Steering the evidence while retaining interior capital

We now prove that for every \(0<T<1,\ z_*\in\mathbb R^D\) and every \(\varepsilon>0\),
\[
 \Pr\{|C_T-\alpha|<\varepsilon,\ |Z_T-z_*|<\varepsilon\}>0 .
 \tag{10}
\]
Shrink \(\varepsilon\) if necessary to be less than \(\min(\alpha,1-\alpha)\). Put \(\gamma(s)=s z_*/T\), subdivide into \(N\) equal intervals of length \(\delta=T/N\), and put
\(w=K_0\sqrt{\delta\log(1/\delta)}\).
Choose \(K_0\) sufficiently large that a \(D\)-dimensional \(N(0,\delta\,{\rm Id})\) vector has probability at most \(\delta^4\) of norm above \(w\) for small \(\delta\), by the coordinate Gaussian tail bound.

Suppose at a grid time \(s\) the evidence lies within \(w\) of \(\gamma(s)\). On the next interval ending at \(t=s+\delta\) tilt only the \(A\) increment, conditionally on the past, by the positive density
\[
 H=\exp\{d\cdot(A_t-A_s)/\delta-|d|^2/(2\delta)\},
 \qquad d=(\gamma(t)-Z_s)/\sigma .
\]
Outside the specified starting event take \(d=0\). This density has conditional mean one and second moment \(\exp(|d|^2/\delta)\le\delta^{-q}\) for some fixed finite \(q\), since \(|d|\le (w+\delta |z_*|/T)/\sigma\). Under the tilt, \(Z_t-\gamma(t)\) has the centered Gaussian law just used on the starting event. Also
\[
 E[H(C_t-C_s)\mid\mathcal F_s]=0.
\]
Indeed the density martingale on this interval is an \(A\)-integral plus one, orthogonal to the \(B\)-integral in the capital change. For the conditional identity one may multiply the capital increment by any indicator measurable at the start of the interval before using orthogonality.

By (9) at a radius exceeding \(|z_*|+1\), with \(\eta=\varepsilon/4\) and \(p>q+8\), conditional Cauchy–Schwarz makes the tilted probability of a capital change of magnitude at least \(\varepsilon/4\) at most \(\delta^4\) for sufficiently small \(\delta\). Hence the good event that both the next evidence lies within \(w\) of its target and the absolute capital move is below \(\varepsilon/4\) has tilted probability at least \(1-2\delta^4\). If \(C_s\ge\alpha\), there is positive tilted probability on this good event of a move at most \(\delta^2\). Otherwise the conditional mean move would be at least \(\delta^2(1-2\delta^4)-2\delta^4>0\), since moves have magnitude at most one. If \(C_s<\alpha\) the reverse argument gives a move at least \(-\delta^2\) on a positive part of the good event.

These conditional probabilities are positive under the original law too. Intersecting the specified events over the finitely many steps preserves positive probability by induction. At grid time \(i\delta\) the capital deviation is at most \(\varepsilon/4+i\delta^2\), since crossing \(\alpha\) leaves deviation at most the absolute move, and without crossing the deviation grows by at most \(\delta^2\). Taking \(N\) sufficiently large proves (10). The argument uses \(\sigma>0\), which holds for each allowed tick law, however small its variance.

### Incompatible last-period directions

Suppose one \(F\) maximizes at two distinct strengths \(u,v'\in K\). Its conditional expectation process \(C\) is the same under the reference Brownian measure in both problems. At \(z_*=(1,2,0,\ldots,0)\), available since \(D\ge2\), the gradients of \(L_u\) and \(L_{v'}\) are nonzero with different unit directions. Indeed
\[
 \nabla L_u(z)=L_u(z)a_u(\tanh(a_u z_i))_{i=1}^D,\qquad
 \frac{\tanh(2a_u)}{\tanh(a_u)}=\frac{2}{1+\tanh^2(a_u)}.
\]
The ratio of the second coordinate to the first decreases strictly with \(u\). On a closed ball of positive radius about \(z_*\) the two gradient norms are bounded below and the two unit vectors \(e_1,e_2\) satisfy \(|e_1+e_2|\le2-\kappa\) for some \(\kappa>0\). Take a compact budget interval about \(\alpha\) inside \((0,1)\), so \(I(c)\) has a positive minimum there.

At every deterministic \(0<s<1\) the event that the evidence and capital lie in these neighborhoods has positive probability by (10). On it the same vector
\[
 b=E[C_1(B_1-B_s)/\sqrt{1-s}\mid\mathcal F_s]
\]
has norm at most \(I(C_s)\), and (5)–(7) imply
\[
 2I(C_s)-C'\sqrt{1-s}\ \le\ (e_1+e_2)\cdot b\ \le\ (2-\kappa)I(C_s).
\]
For \(s\) sufficiently close to 1 this is impossible. Thus no two strengths share an optimizer. If a probability \(\pi\) gave zero difference in the regret formula, a maximizer at \(\pi\) would be optimal at \(\pi\)-almost every strength by nonnegativity of the individual shortfalls. This forces \(\pi\) to be a point mass and proves strict loss for every other \(\pi\).

## 7. Growing memory

We supply the positive direction in full. Let \(m,n,h\to\infty\), take any sequence of strengths \(u\to\tau\in(0,\infty)\), and put \(p=1/D\). Then \(h\asymp n^2p\), \(m=O(\log n)\) and \(\theta\to0\). All moment calculations in this section until the changes of measure are under \(P_0\). Write
\[
 M_w(k)=\sum_{i=1}^k 1_{\{W_i=w\}}S_i,\quad
 N_w(k)=\sum_{i=1}^k 1_{\{W_i=w\}},\quad
 U_t=M_{W_t}(t-1),\quad H_k^*=\sum_{t=1}^k U_t^2 .
\]

### Overlapping words

We need the following estimates, with absolute constants for sufficiently large indices:
\[
 E H_k^*\le C k(k+m^2)p,\quad
 E|H_n^*/h-1|\to0,\quad
 \sum_{t\le n} E U_t^4\le C h(1+np).
 \tag{11}
\]
For distinct windows the match probability is exactly \(p\), even with overlap. At a gap \(d<m\), the block of \(m+d\) signs must repeat with period \(d\), leaving exactly \(d\) free signs. Set \(k_t=(t-3m)_+\), \(V_t=M_{W_t}(k_t)\). The omitted terms are bounded in absolute sum by a count of at most \(3m\) recent matches, so
\[
 E|U_t-V_t|^l\le (3m)^l p,\qquad l=2,4 .
\]
When \(k_t>0\), the word \(W_t\) is uniform independently of the past through \(k_t\). At \(k_t=0\) all old sums vanish. Since \(M_w\) are martingales and \(\sum_w E M_w(k)^2=k\), we have \(E V_t^2=p k_t\). This proves the first bound in (11), and Cauchy–Schwarz gives
\[
 E\left|H_n^*-\sum_t V_t^2\right|\le C h(m/\sqrt n+m^2/n)=o(h).
\]
Expanding fourth powers at the one updated word and taking conditional expectations yields
\(\sum_w E M_w(k)^4=k+6 E H_k^*\).
Consequently \(\sum_t E V_t^4\le C(n^2p+n^2(n+m^2)p^2)\). The recent part costs \(O(nm^4p)\), giving the last bound in (11).

Consider \(N=\sum_t N_{W_t}(k_t)\), the number of matching pairs with gap at least \(3m\). Its mean differs from \(h\) by at most \(3mnp\), and \(\operatorname{Var}N\le C h\). To see the latter, fix a pair \((i,t)\) and compare to \((j,s)\). If one window is disjoint from all the other three, condition on the latter to get joint match probability \(p^2\). Otherwise the two pairs must meet in order, with \(|i-j|,|t-s|<m\), since each pair is separated by at least \(3m\) and a window can meet at most one from the other pair. The union of the two early windows is disjoint from that of the two late windows. Given the early signs, matching prescribes all \(m+|t-s|\) late signs, possibly inconsistently. Reversing the conditioning gives the joint bound \(p2^{-\max(|i-j|,|t-s|)}\). Summing over the two offsets costs \(O(p)\) per pair since the series over \(\mathbb Z^2\) converges. Thus \(E|N-h|=o(h)\) even for arbitrarily slow divergence of \(h\).

Finally \(K_w(k)=M_w(k)^2-N_w(k)\) is a martingale with increments \(2\,1_{\{W_i=w\}}U_i S_i\). Therefore
\[
 \sum_w E K_w(k)^2=E\left(\sum_w K_w(k)\right)^2=4 E H_k^* .
\]
Write \(K_{W_t}(k_t)=p\sum_w K_w(k_t)+Y_t\). The first terms have total expected absolute value at most \(Cnp\sqrt h=o(h)\). The centered variables \(Y_t\) have zero conditional mean given the past through \(k_t\), with \(E Y_t^2\le Cp h\). Products have expectation zero at separations at least \(3m\), hence \(E(\sum Y_t)^2\le C mnp h=o(h^2)\). This controls \(\sum V_t^2-N\) and proves (11).

### An upper bound using a null with the same residual score

Define
\[
 T_n=\frac{\sum_t U_t X_t}{\sqrt{v h}},\qquad
 G_n=\frac{\sum_t U_t(S_t-\mu X_t/v)}{\sqrt h}.
\]
They converge jointly under \(P_0\) to independent centered Gaussian variables \(T,G\) with variances \(1,\sigma^2\). Conditional cross covariances are zero, the conditional variance sums are \(H_n^*/h\) and \(\sigma^2 H_n^*/h\), and the sum of fourth moments of increments for any fixed linear combination is \(O((1+np)/h)=o(1)\) by (11). This proves the assertion by the martingale CLT.

With \(\lambda=\operatorname{atanh}\theta\), the conditional sign mean under \(P_u\) is \(x_t=\theta\tanh(\lambda U_t)\). Indeed the likelihood of the past given the table factors by word and the posterior odds for the current word are \(e^{2\lambda U_t}\). Magnitudes do not affect this calculation. Put \(\gamma=\theta^2\). Using \(|\tanh y-y|\le C y^2\) on the line and \(\lambda=\theta+O(\theta^3)\) gives
\[
 |x_t-\gamma U_t|\le C(\theta^3 U_t^2+\theta^4|U_t|),\qquad
 \sum_t E(x_t-\gamma U_t)^2\le C(\theta^6 h(1+np)+\theta^8 h)=o(1).
\]
Here \(np/\sqrt h=O(\sqrt p)\). In particular \(\sum x_t^2\to\tau^2\) in probability and \(\max|x_t|\le\theta\).

The alternative density relative to \(P_0\) is \(\prod_t(1+x_t S_t)\). A comparison null has factors
\(1+x_t(S_t-\mu X_t/v)\) and the same initial law. For all sufficiently large indices these factors are positive, have conditional mean one under \(P_0\), and annul the conditional mean of \(X_t\) since \(E_0[X_t(S_t-\mu X_t/v)\mid\mathcal F_{t-1}]=0\). Write the two densities as \(L^P,L^Q\). Then under \(P_0\),
\[
 \log L^P=u(\rho T_n+G_n)-\tau^2/2+o_P(1),\qquad
 \log L^Q=uG_n-\tau^2\sigma^2/2+o_P(1).
 \tag{12}
\]
For the linear terms the squared approximation error just proved suffices by martingale orthogonality. For the null quadratic term the centered fluctuation has variance at most \(C\sum E x_t^4\le C\theta^2\sum E x_t^2=o(1)\). The conditional second moment of the residual is \(\sigma^2\). Both cubic errors are bounded by \(C\theta\sum x_t^2\). This proves (12).

The limiting densities are \(L_* e^{aT-a^2/2},L_*\) where \(a=\rho\tau\) and \(L_*=\exp(\tau G-\tau^2\sigma^2/2)\). Each has mean one, as do the finite densities. Consequently the densities are uniformly integrable, by convergence of expectations truncated at any fixed height followed by increasing the height. In particular \(P_0\)-negligible events are \(P_u\)-negligible, and \(T_n\Rightarrow N(a,1)\) under \(P_u\) by exponential weighting. For \(z=\Phi^{-1}(1-\alpha)\), \(q=\exp(az-a^2/2)\), any feasible randomized payoff satisfies
\[
 E_{P_u} f\le q\alpha+E_0(L^P-qL^Q)_+
 \longrightarrow q\alpha+E(e^{aT-a^2/2}-q)_+=\Phi(a-z),
\]
where the arrow refers to the upper bound. Independence of \(G,T\) cancels \(L_*\), and the positive part selects \(T>z\).

### A common strategy with a short final conversion

Let \(k_0=\lfloor\sqrt n\rfloor,\ k_1=\lfloor h^{1/8}\rfloor,\ N_0=n-k_1\). Sit out if \(h\le1\) or \(k_0\ge N_0\). Otherwise use no stake through \(k_0\), estimate \(v\) by the mean \(\widehat v\) of the first \(k_0\) squared magnitudes, and set
\[
 d_t=U_t/\sqrt{\widehat v h},\quad x_t'=d_t X_t,\quad
 \delta=(h^{-1}+n^{-1})^{1/8},\quad \xi=\delta^{1/4}.
\]
Sit out also if \(\delta\ge1\). During \(k_0<t\le N_0\), add \(x_t'\) to a score \(x\) and \((x_t')^2\) to a clock \(q'\), both initially zero. Stop this stage permanently **before** a step if \(b_*|d_t|>\delta\) or \(q'+b_*^2d_t^2>1\). Write \(x_f,q_f\) for their final retained values.

Under \(P_0\), the unrestricted middle-stage clock tends to 1 in \(L^1\). Indeed (11) controls \(H_n^*/h\), and \(\sum_t U_t^2(R_t^2-v)/h\to0\) in \(L^2\) by (11) and orthogonality. The first \(k_0\) terms of \(H_n^*/h\) have vanishing mean by (11). For the last \(k_1\) terms use \(E U_t^2\le C(n+m^2)p\) from the old/recent split, and \(k_1=O(n^{1/4})\). Finally \(v/\widehat v\) is bounded and tends to one in \(L^1\). Also
\[
 P_0(\max_{k_0<t\le N_0} b_* |d_t|>\delta)
 \le C(h^{-1}+n^{-1})/\delta^4\to0
\]
by (11). Off this event a clock stop leaves \(q_f>1-\delta^2\). Hence \(q_f\to1\) in probability and in \(L^1\) by boundedness. The discarded middle clock has vanishing expectation. Since magnitudes are at least \(r_*\), the expected sum of \(U_t^2/h\) on those discarded times vanishes too. Each omission is predictable. Martingale isometry for the score normalized using true \(v\), followed by consistency of \(\widehat v\), gives \(x_f-T_n\to0\) in probability. By (12) under \(P_u\) we have \(q_f\to1\) and \(x_f\Rightarrow N(a,1)\).

Take \(\varepsilon=\min(\alpha/4,\delta^{1/2})\). For the retained steps put \(z_\varepsilon=\Phi^{-1}(1-\alpha+2\varepsilon)\) and use the smooth function
\[
 F(q',x)=\Phi\left(\frac{x-z_\varepsilon\sqrt{1+\xi}}{\sqrt{1+\xi-q'}}\right),\qquad 0\le q'\le1.
\]
It starts at \(\alpha-2\varepsilon\) and solves \(F_{q'}=-F_{xx}/2\). At the pre-step state stake \(d_t F_x(q',x)\), capped in absolute value at current capital divided by \(b_*\) to ensure nonnegativity. To see the cap is eventually inactive on every path, for a retained step \(l=x_t'\) Taylor expansion gives
\[
 |F(q'+l^2,x+l)-F(q',x)-F_x(q',x)l|
 \le C(\xi^{-3/2}|l|^3+\xi^{-2}|l|^4).
\]
Indeed expand in space through degree two, then in clock through degree one at \(x+l\). The pure quadratic terms cancel at \(x\), with \(F_{q'x}=-F_{xxx}/2,\ F_{q'q'}=F_{xxxx}/4\). The required space derivatives of orders 3 and 4 are bounded by \(C\xi^{-3/2},C\xi^{-2}\) by the Gaussian density formula. Summing along any prefix costs at most
\(e=C(\xi^{-3/2}\delta+\xi^{-2}\delta^2)=o(1)\)
because the sum of squared steps is at most one.

This error is \(o(\varepsilon)\). Uncapped capital stays within \(e\) of \(2\varepsilon+F\) at every retained prefix, so is at least \(\varepsilon\) eventually. The worst absolute proposed capital move is at most \(C\delta/\sqrt\xi=o(\varepsilon)\), proving the cap assertion.

At \(N_0\) freeze if capital is at least one. Otherwise use the conversion of Section 1 over the last \(k_1\) ticks. Its error tends to zero since \(k_1\to\infty,\ k_1\theta=O(h^{-1/8})\). Before conversion, clipped capital converges in distribution to the indicator of a \(N(a,1)\) variable exceeding \(z\). This follows since the final denominator of \(F\) tends to zero, its cutoff tends to \(z\), and the limiting score has no atom there. Clipped capital is bounded, so the limiting lower bound for success is \(\Phi(a-z)\). The randomized upper bound proves equality. This rule requires neither \(K\) nor \(u,\nu\). Uniformity on compact strength sets follows by extracting a convergent subsequence from any purported violating sequence.

## 8. Conclusion

If \(m\to\infty\), the common strategy and the uniform upper bound force both regrets to vanish. Otherwise some bounded subsequence of integer memories has a further subsequence with a fixed value \(m\ge1\). For any two strengths in \(K\) the equal mixture of their point masses gives a strictly positive lower bound on the limiting regret there by Sections 4–6. This proves both equivalences.

The argument uses no numerical step. The standalone checks include the separate two-tick benchmark and finite identities illustrating the projection, window counts and incompatible gradient directions.
