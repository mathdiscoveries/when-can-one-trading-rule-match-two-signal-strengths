# A sharp memory threshold for adaptation to unknown signal strength

## Experiment and decisions

Fix \(0<\alpha<1\) and a known finite \(\mathcal R\subset(0,\infty)\) of at least two elements. For positive integers \(m,n\) the record starts with signs \(S_{1-m},\ldots,S_0\), then reveals \(X_t=R_tS_t\) for \(1\le t\le n\), with \(S_t\in\{-1,1\}\) and \(R_t\in\mathcal R\) observed together. Let \(\mathcal F_t\) be the record through \(t\), including the initial signs at time zero. Set
\[
 W_t=(S_{t-m},\ldots,S_{t-1}),\qquad D=2^m,\qquad h=\frac{n(n-1)}{2D}.
\]
The null consists of all record laws \(Q\) with arbitrary initial distribution and \(E_Q[X_t\mid\mathcal F_{t-1}]=0\) for every scored time.

Under the alternative the initial signs and a table \((H_w)_{w\in\{-1,1\}^m}\) are independent fair signs. Independent of these, the noises \(E_t\) are iid signs of mean \(\theta\in(0,1)\), with \(S_t=H_{W_t}E_t\). Independently of all these signs, the magnitudes are iid with unknown fixed full-support law \(\nu\) on \(\mathcal R\). Write
\[
 \mu=E_\nu R,\quad v=E_\nu R^2,\quad \rho=\mu/\sqrt v\in(0,1).
\]
Index the alternative by \(u=\theta^2\sqrt h\), writing \(P_u\) for its law when \(0<u<\sqrt h\).

A trading decision has payoff \(f=1_{\{C_n\ge1\}}\) where \(C_0=\alpha\), \(C_t=C_{t-1}+y_t X_t\), \(y_t\) is real and predictable, and capital is nonnegative at every time on **every** record. A randomized decision has payoff any \(\mathcal F_n\)-measurable \(0\le f\le1\) with \(\sup_Q E_Qf\le\alpha\) over the null. Denote these two payoff classes by \(\mathcal A_j\), \(j=\mathrm{trade},\mathrm{rand}\). Their pointwise optimal powers are \(\beta_j(u)=\sup_{f\in\mathcal A_j}E_{P_u} f\).

Fix any nonempty compact \(K\subset(0,\infty)\). Use horizons with \(\sqrt h>\max K\). Define the smallest worst-case power loss from using one decision over \(K\) by
\[
 d_j(K)=\inf_{f\in\mathcal A_j}\sup_{u\in K}\{\beta_{\rm rand}(u)-E_{P_u} f\}.
\]
The benchmark is the best randomized decision chosen separately at each strength. All finite-horizon optima may use \(\nu\).

## Theorem

Along **every** sequence \(n\to\infty,\ h\to\infty\), with integers \(m\ge1\) unrestricted, if \(K\) contains at least two points, then
\[
 d_{\rm trade}(K)\longrightarrow0
 \quad\Longleftrightarrow\quad d_{\rm rand}(K)\longrightarrow0
 \quad\Longleftrightarrow\quad m\longrightarrow\infty .
\]
For growing memory a single trading family using only \(m,n,\alpha,\mathcal R\) and the past attains, uniformly on every such compact set, the common optimal power
\[
 \beta_j(u)=\Phi(\Phi^{-1}(\alpha)+\rho u)+o(1),\qquad j=\mathrm{trade},\mathrm{rand},
\]
where \(\Phi\) is the standard normal cdf. In particular it applies whenever \(\theta^2\sqrt h\to\tau\in(0,\infty)\). There is no condition on visits per word.

### Exact loss and optimal power at each fixed memory

For fixed \(m\), take two independent standard \(D\)-dimensional Brownian motions \(B,A\) on \([0,1]\) in their joint natural augmented filtration, and put
\[
 Z=\rho B+\sqrt{1-\rho^2}\,A,\qquad
 a_u=\sqrt{u\sqrt{2/D}},\qquad
 L_u(z)=e^{-Da_u^2/2}\prod_{i=1}^D\cosh(a_u z_i).
\]
For any Borel probability \(\pi\) on \(K\) write \(L_\pi=\int L_u\,d\pi(u)\). Let
\[
 \mathcal C_c=\left\{F=c+\int_0^1 b_t\cdot dB_t:\ 0\le F\le1\ \text{a.s.}\right\},
 \qquad
 V_m(\pi)=\max_{F\in\mathcal C_\alpha} E[F L_\pi(Z_1)] ,
 \qquad V_m(u)=V_m(\delta_u).
\]
Here \(0\le c\le1\), and \(\delta_u\) is unit mass at \(u\). All integrands are square-integrable predictable processes in the joint filtration. The dependence on \(\rho,\alpha\) is suppressed. Each maximum has a unique optimizer up to null sets, which is indicator-valued. The value also admits the dual formula
\[
 V_m(\pi)=\inf_{q\in\mathbb R,\ g}
 \left\{q\alpha+E\left(L_\pi(Z_1)-q-\int_0^1g_t\cdot dA_t\right)_+\right\}.
\]

For both classes, as \(n\to\infty\) at this fixed \(m\),
\[
 \begin{split}
 \sup_{f\in\mathcal A_j}\int_K E_{P_u}f\,d\pi(u)&=V_m(\pi)+o(1)
       \qquad\text{uniformly over }\pi,\\
 d_j(K)&\longrightarrow
 \Delta_m(K):=\max_{\pi\in\mathcal P(K)}
 \left[\int_K V_m(u)\,d\pi(u)-V_m(\pi)\right].
 \end{split}
\]
Here \(\mathcal P(K)\) is the set of Borel probabilities on \(K\). **Every non-point-mass** \(\pi\) gives a strictly positive difference in brackets. In particular even two specified distinct strengths incur strictly positive asymptotic loss. For a singleton the limit loss is zero.

At fixed \(m\) the limiting worst-case loss is attained by a trading family given \(K\), and the limiting average power for each fixed \(\pi\) by a trading family given \(\pi\). Both can use \(m,n,\alpha,\mathcal R\) and the past without knowing \(\nu\), with the same respective family working for every fixed full-support \(\nu\). All the fixed-memory limits and attainments also hold with \(P_u\) everywhere replaced by \(P_{u_n(u)}\) for Borel strengths satisfying \(\sup_{u\in K}|u_n(u)-u|\to0\) and lying in \((0,\sqrt h)\).
