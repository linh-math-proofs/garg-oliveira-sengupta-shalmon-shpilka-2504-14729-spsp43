# Constant Algebraic Rank Bounds for Simple Minimal Σ^kΠΣΠ^d Identities in Characteristic Zero

- **Author:** Linh V. H. Le (`Unaffiliated, USA`, ORCID `0009-0009-4743-5806`)
- **Repository:** <https://github.com/linh-math-proofs/garg-oliveira-sengupta-shalmon-shpilka-2504-14729-spsp43>
- **Source problem:** arXiv:2504.14729
- **Zenodo DOI:** <https://doi.org/10.5281/zenodo.25264245>
- **Canonical files:** [`RESEARCH_NOTE.pdf`](RESEARCH_NOTE.pdf) · [`RESEARCH_NOTE.tex`](RESEARCH_NOTE.tex) · [`CITATION.cff`](CITATION.cff)

---
## Abstract

We resolve the open problem posed in the conclusions of Garg, Oliveira, and Sengupta (FOCS 2025) and Garg, Oliveira, Sengupta, Shalmon, and Shpilka (CCC 2026), settling the qualitative characteristic-zero case of Conjecture~28 of Beecken, Mittmann, and Saxena (2013): there exists a function $R\colon \N\times\N \to \N$ such that over every field $\K$ of characteristic zero and in any number of variables, every simple and minimal depth-4 identity $\Phi = \sum_{i=1}^k \prod_{j=1}^{m_i} P_{i,j} \equiv 0$ with $\deg P_{i,j} \le d$ satisfies $\trdeg_{\K}\{P_{i,j}\} \le R(k,d)$ and $\dim_{\K}\Span_{\K}\{P_{i,j}\} \le \binom{R(k,d)+d}{d}$. In particular $R(4,3) < \infty$, and combined with the hitting-set theorem of Beecken, Mittmann, and Saxena this yields deterministic polynomial-time black-box polynomial identity testing for $\Sigma^k\Pi\Sigma\Pi^d$ circuits for every fixed $(k,d)$ in characteristic zero.

Conversely, we give elementary infinite families refuting Gupta's colored radical Sylvester--Gallai conjectures even at $c=1$, both for forms of exact degree $d$ whenever $k \ge 4$ and $d \ge 2$, and for forms of degree at most $d$ whenever $k \ge 3$ and $d \ge 3$, demonstrating why the induction must track the vanishing circuit identity across quotients rather than radical incidence alone. Our proof proceeds by self-contained lexicographic induction on $(d,k)$ from the trivial base $k=2$ inside Ananyan--Hochster strong quotient rings, combining an outer priority-core and strong-span reduction with a terminating bounded-strength frozen-block construction, separated-sum anchor extraction, prime-height peeling, pre-quotient hull transfer, and an explicit cubic bound $C_{\mathrm{IB}}(d) = \tfrac{1}{2}d(d+1)(d-2)$ on disjoint-block non-primality.

## Introduction, main results, and reduction to homogeneous identities over $\C$

A central structural program in algebraic complexity theory seeks constant rank bounds for simple minimal identities computed by depth-4 algebraic circuits with bounded top and bottom fan-in, denoted $\Sigma^k\Pi\Sigma\Pi^d$. Beecken, Mittmann, and Saxena~\cite[Theorem~2]{BMS13} proved that any rank bound depending solely on $k$ and $d$ yields deterministic polynomial-time black-box polynomial identity testing (PIT) for $\Sigma^k\Pi\Sigma\Pi^d$ circuits in characteristic zero, and conjectured that such $(k,d)$-only bounds exist~\cite[Conjecture~28]{BMS13}. For depth-3 circuits ($d=1$, arbitrary $k$), rank bounds were established via linear Sylvester--Gallai theorems by Dvir and Shpilka~\cite{DS07}, Kayal and Saraf~\cite{KS09}, and Saxena and Seshadhri~\cite{SS13}. Following Gupta's proposal~\cite{Gup14} of non-linear Sylvester--Gallai conjectures for varieties, progress on depth-4 circuits advanced through the quadratic $k=3$ case $(k,d)=(3,2)$ of Peleg and Shpilka~\cite{PS21}, the Ananyan--Hochster strong-algebra framework~\cite{AH20} developed for radical Sylvester--Gallai configurations by Oliveira and Sengupta~\cite{OS24} and Garg, Oliveira, and Sengupta~\cite{GOS24}, the arbitrary-degree $k=3$ bound of Garg, Oliveira, and Sengupta~\cite{GOS25}, and the arbitrary-fan-in quadratic bound ($d=2$, arbitrary $k$) of Garg, Oliveira, Sengupta, Shalmon, and Shpilka~\cite{GOSSS26}. Both~\cite{GOS25} and~\cite{GOSSS26} conclude by highlighting the full rank bound for $\Sigma^k\Pi\Sigma\Pi^d$ circuits---with $(k,d)=(4,3)$ as the first open frontier---as the principal open problem left by their work.

Two intertwined obstructions appear simultaneously once $k \ge 4$ and $d \ge 3$. First, unlike at $k=3$, identical irreducible factors can occur across multiple multiplication gates even in a simple minimal identity, complicating gate-deletion and incidence arguments. Second, unlike at $d=2$, low-strength forms of degree $d \ge 3$ decompose through non-linear lower-degree factors whose quotients can collapse or collide with the remaining gates. More strikingly, as we show in Proposition~(prop:rsg-counterexample), purely radical-incidence colored Sylvester--Gallai conjectures in the style of~\cite[Conjectures~1, 30, 31, 32]{Gup14} are actually false in this regime (and already at $k=4, d=2$ in exact degree $d$, or $k=3, d=3$ in degree at most $d$). Thus a general proof must preserve the algebraic identity $\sum_{i=1}^k T_i = 0$ itself across quotients, rather than passing to an abstract radical-incidence configuration.

### Main theorem, PIT corollary, and counterexamples to colored radical Sylvester--Gallai

Let $\K$ be a field of characteristic zero and let $k, d \in \N = \{0,1,2,\dots\}$. For $n \ge 1$, a *$\Sigma^k\Pi\Sigma\Pi^d$ algebraic circuit* over $\K[x_1,\dots,x_n]$ is an expression
\[
  \Phi(x_1,\dots,x_n) = \sum_{i=1}^k T_i(x) = \sum_{i=1}^k \prod_{j=1}^{m_i} P_{i,j}(x) \in \K[x_1,\dots,x_n],
\]
where each multiplication gate $T_i = \prod_{j=1}^{m_i} P_{i,j}$ ($m_i \ge 0$, with the empty product equal to $1$) is a product of nonzero polynomials $P_{i,j} \in \K[x_1,\dots,x_n]\setminus\{0\}$ of total degree $\deg P_{i,j} \le d$. Such a circuit $\Phi$ computing the zero polynomial ($\Phi \equiv 0$) is a *$\Sigma^k\Pi\Sigma\Pi^d$ identity*. It is *simple* if $\gcd_{\K[x_1,\dots,x_n]}(T_1,\dots,T_k) = 1$ (no nonconstant polynomial divides all $k$ gates simultaneously; vacuous for $k=0$), and *minimal* if no proper nonempty subset $S \subsetneq \{1,\dots,k\}$ satisfies $\sum_{i\in S} T_i \equiv 0$. The *algebraic rank* of $\Phi$ is
\[
  \rank(\Phi) = \trdeg_{\K}\bigl(\{P_{i,j} : 1 \le i \le k,\; 1 \le j \le m_i\}\bigr).
\]

**Theorem (Rank bound depending only on $k$ and $d$).** 
There exists a function $R\colon \N\times\N \to \N$, independent of the field $\K$ of characteristic zero and of the number of variables $n$, such that for every field $\K$ with $\chark(\K)=0$, every integer $n \ge 1$, and every simple and minimal $\Sigma^k\Pi\Sigma\Pi^d$ identity $\Phi(x_1,\dots,x_n) = \sum_{i=1}^k \prod_{j=1}^{m_i} P_{i,j} \equiv 0$ over $\K[x_1,\dots,x_n]$ with $\deg P_{i,j} \le d$,
\[
  \trdeg_{\K}\{P_{i,j}\} \le R(k,d) \qquad\text{and}\qquad \dim_{\K}\Span_{\K}\{P_{i,j}\} \le \binom{R(k,d)+d}{d}.
\]
In particular, $R(4,3) < \infty$.

\begin{remark*}[Relation to the conjectures]
Theorem~(thm:main) resolves the qualitative characteristic-zero case of~\cite[Conjecture~28]{BMS13} (Conjecture~20 in `arXiv:1102.2789`) in the form posed in the conclusions of~\cite{GOS25} and~\cite{GOSSS26}, by a self-contained lexicographic induction from $k=2$ that does not import the $k=3$ or $d=2$ theorems. In characteristic zero,~\cite{BMS13} asks further for a bound polynomial in $kd$, whereas our $R(k,d)$ is primitive-recursive of Stillman tower type; in positive characteristic, dependence on the product fan-in $s$ is necessary (\cite[\S 5.1]{BMS13}). Conversely, Proposition~(prop:rsg-counterexample) refutes the purely radical-incidence formulations of~\cite[Conjectures~1, 30, 31, 32]{Gup14} and~\cite[Definition~1.2, Conjecture~1.3]{GOS25} for $k=3, d\ge 3$: in a $\Sigma^3\Pi\Sigma\Pi^d$ identity with $T_1 = c_1 a_1^D$ and $T_2 = c_2 a_2^D$, the identity forces $T_3 = -c_1 a_1^D - c_2 a_2^D \in \K[a_1,a_2]$, ruling out the extraneous variables $x_i$ that survive under radical incidence alone.
\end{remark*}

**Corollary (Deterministic polynomial-time black-box PIT for $\Sigma^k\Pi\Sigma\Pi^d$ circuits).** 
Let $k,d \ge 1$ be fixed and let $\K$ be a field of characteristic zero. For $s \ge 1$, let $R_d(k,s)$ be, as in~\cite{BMS13}, the least integer $r$ such that every simple minimal $\Sigma^k\Pi\Sigma\Pi^d$ identity whose gates have product fan-in $s$ has rank strictly less than $r$. By~\cite[Theorem~2]{BMS13} (Theorem~3 of `arXiv:1102.2789`, \S 5.3 and Appendix~D.2), for $r = R_d(k,s)$ in characteristic zero there is a deterministic black-box identity test for $\Sigma^k\Pi\Sigma\Pi^d$ circuits of product fan-in $s$ in $n$ variables running in time $\poly(d\, r\, s\, n)^{d^2 k r}$. Its proof uses $r$ only as a construction parameter and through hypothesis~(2) of Lemma~21 there, $\rank(\varphi(\simc(C_I))) \ge \min\{\rank(\simc(C_I)), R_d(k,s)\}$, which holds via faithfulness to a subset of transcendence degree $\min\{\rank(\simc(C_I)), r\}$ whenever $r \ge R_d(k,s)$. Setting $r = R(k,d) + 1 \ge R_d(k,s)$ via Theorem~(thm:main) (padding gates with factors $1$ preserves simplicity, minimality, and rank) yields a deterministic black-box identity test for $\Sigma^k\Pi\Sigma\Pi^d$ circuits of product fan-in at most $s$ in time $\poly(d\, r\, s\, n)^{d^2 k r} = \poly(n,s)$.

**Proposition (Counterexamples to colored radical Sylvester--Gallai {\cite[Conjectures~1, 30, 31, 32).** {Gup14}}]
Let $\K$ be any field of characteristic zero and let $N \ge 1$ be an integer.

- [(a)] *(Equi-degree $d$ for all $k \ge 4$ and $d \ge 2$.)* In $\K[a,b,w,x_1,\dots,x_N]$, define $k$ finite sets of homogeneous forms of exact degree $d$ by
\[
  \cF_j = \bigl\{Q_j = a^d + b^{d-1}w + j b^d\bigr\} \quad (1 \le j \le k-1), \qquad \cF_k = \bigl\{C_i = a^d + b^{d-1} x_i : 1 \le i \le N\bigr\}.
\]
Then all $N+k-1$ forms in $\bigsqcup_{j=1}^k \cF_j$ are irreducible over $\overline{\K}$ and pairwise non-associate; for every choice of $k-1$ forms $P^{(1)},\dots,P^{(k-1)}$ from $k-1$ distinct sets among $\cF_1,\dots,\cF_k$, every form $P$ in the remaining set satisfies $P \in \sqrt{(P^{(1)},\dots,P^{(k-1)})}$ (meeting~\cite[Conjectures~1, 31, 32]{Gup14} even at $c=1$); yet
\[
  \trdeg_{\K}\Bigl(\bigcup_{j=1}^k \cF_j\Bigr) = \dim_{\K}\Span_{\K}\Bigl(\bigcup_{j=1}^k \cF_j\Bigr) = N + 2 \longrightarrow \infty \quad\text{as } N \to \infty.
\]

- [(b)] *(Degree at most $d$ for all $k \ge 3$ and $d \ge 3$.)* In $\K[a_1,\dots,a_{k-1},x_1,\dots,x_N]$, define $k$ finite sets of homogeneous forms of degree at most $d$ by
\[
  \cF_j = \{a_j\} \quad (1 \le j \le k-1), \qquad \cF_k = \Bigl\{C_i = \sum_{r=1}^{k-1} a_r^d + a_1^{d-2} a_2 x_i : 1 \le i \le N\Bigr\}.
\]
Then all $N+k-1$ forms in $\bigsqcup_{j=1}^k \cF_j$ are irreducible over $\overline{\K}$ and pairwise non-associate; for every choice of $k-1$ forms $P^{(1)},\dots,P^{(k-1)}$ from $k-1$ distinct sets among $\cF_1,\dots,\cF_k$, every form $P$ in the remaining set satisfies $P \in \sqrt{(P^{(1)},\dots,P^{(k-1)})}$ (meeting~\cite[Conjectures~1, 30, 31, 32]{Gup14} at $c=1$, and~\cite[Definition~1.2, Conjecture~1.3]{GOS25} at $k=3$); yet $\trdeg_{\K}(\bigcup_{j=1}^k \cF_j) = N + k - 1 \to \infty$ as $N \to \infty$.

**Proof.** 
For (a), since $d-1 \ge 1$, each $Q_j = b^{d-1}w + (a^d + j b^d)$ is homogeneous of degree $d$ and linear in $w$ with $\gcd_{\overline{\K}[a,b]}(b^{d-1}, a^d + j b^d) = 1$, and each $C_i = b^{d-1}x_i + a^d$ is linear in $x_i$ with $\gcd_{\overline{\K}[a,b]}(b^{d-1}, a^d) = 1$, so every form is irreducible over $\overline{\K}$. Every form has coefficient $1$ on $a^d$, the coefficients $1,\dots,k-1$ of $b^d$ are distinct in $\K$, and each $C_i$ is the unique form involving $x_i$ (none involving $w$), so all $N+k-1$ forms are pairwise non-associate. Given $I = (P^{(1)},\dots,P^{(k-1)})$ from $k-1 \ge 3$ distinct sets, at most one of $\cF_1,\dots,\cF_{k-1}$ is omitted, so $I$ contains two distinct forms $Q_r, Q_s$ ($1 \le r < s \le k-1$). Then $(s-r)b^d = Q_s - Q_r \in I$ gives $b \in \sqrt{I}$, whence $a^d = Q_r - b^{d-1}w - r b^d \in (Q_r,b) \subseteq \sqrt{I}$ gives $(a,b) \subseteq \sqrt{I}$, and every $Q_j$ and $C_i$ belongs to $(a,b) \subseteq \sqrt{I}$. Setting $y_0 = Q_2 - Q_1 = b^d$, $y_1 = Q_1 - y_0 = a^d + b^{d-1}w$, and $y_{1+i} = C_i$ ($1 \le i \le N$), we have $Q_j = y_1 + j y_0$, so $\Span_{\K}(\bigcup_j \cF_j) = \Span_{\K}\{y_0,\dots,y_{N+1}\}$ has dimension $N+2$ and $L = \K(\bigcup_j \cF_j) = \K(y_0,\dots,y_{N+1})$. Since $b^d = y_0 \in L$, $w = (y_1 - a^d)/b^{d-1} \in L(a,b)$, and $x_i = (y_{1+i} - a^d)/b^{d-1} \in L(a,b)$, the field $\K(a,b,w,x_1,\dots,x_N) = L(a,b)$ is algebraic over $L(a)$, forcing $\trdeg_{\K} L = (N+3) - 1 = N+2$.

For (b), each $a_j$ is linear, and since $d-2 \ge 1$ and $k-1 \ge 2$, each $C_i = (a_1^{d-2}a_2)x_i + \sum_{r=1}^{k-1} a_r^d$ is homogeneous of degree $d$ and linear in $x_i$ with $\gcd_{\overline{\K}[a]}(a_1^{d-2}a_2, \sum_{r=1}^{k-1} a_r^d) = 1$ (setting $a_1 = 0$ leaves $a_2^d + \dots + a_{k-1}^d \neq 0$, and setting $a_2 = 0$ leaves $a_1^d + a_3^d + \dots + a_{k-1}^d \neq 0$), hence irreducible over $\overline{\K}$; distinct variable supports make all $N+k-1$ forms pairwise non-associate. Omitting $\cF_k$ gives $(P^{(1)},\dots,P^{(k-1)}) = (a_1,\dots,a_{k-1})$, which contains every $C_i \in \cF_k$. Omitting $\cF_j$ ($1 \le j \le k-1$) gives $I = (\{a_r : r \in [k-1]\setminus\{j\}\}, C_i)$ for some $i \in [N]$; because $k-1 \ge 2$, $[k-1]\setminus\{j\}$ contains $1$ or $2$, so $a_1^{d-2}a_2 x_i \in I$ and therefore $a_j^d \equiv C_i \equiv 0 \pmod{I}$, giving $a_j \in \sqrt{I}$. Finally, $x_i = (C_i - \sum_{r=1}^{k-1} a_r^d)/(a_1^{d-2}a_2) \in \K(a_1,\dots,a_{k-1},C_1,\dots,C_N)$, so $\K(a,C) = \K(a,x)$ has transcendence degree $N+k-1$ over $\K$.

### Proof overview

After reducing Theorem~(thm:main) to homogeneous identities over $\C$ in the remainder of Section~1, Section~2 develops Ananyan--Hochster strength, a self-contained regularization lemma producing lifted-strong hulls, the graded-quotient and prime-extension toolkit of~\cite{OS24,GOS24}, and a self-contained Noether-form bound $\cC_1(d) = d(d^2-1)$ on non-prime partners. Section~3 formulates the quotient-ring theorem $\cT(k,d)$---proved by lexicographic induction on $(d,k)$ from the single base case $k=2$---alongside projective strong-span configurations, a pointwise strength criterion, and two circuit-reduction lemmas. Section~4 proves the outer reduction from $\cT(k,d)$ to the bounded-strength statement $\BS(k,d)$ for all $d \ge 1$ and $k \ge 3$ (closing $d=1$ directly). Sections~5--7 prove $\BS(k,d)$ for $d \ge 2$: Section~5 proves prime-height peeling, a disjoint-block Jacobian bound, and a terminating construction of a frozen output; Section~6 extracts $\beta$ disjoint-block anchors without $2$-span collisions and controls targeted quotients for active pairs; Section~7 transfers pre-built hulls across general quotients by $Y^*$, establishes the disjoint-block non-primality bound $C_{\mathrm{IB}}(d) = \tfrac{1}{2}d(d+1)(d-2)$, proves the inactive-pair dichotomy, and closes the induction at a single joint specialization point.

### Boundary cases and reduction to $\K = \C$

The cases $k \le 2$ or $d = 0$ of Theorem~(thm:main) are immediate with $R = 0$: for $k=0$, $\{P_{i,j}\} = \emptyset$; for $k=1$, no product of nonzero polynomials in the domain $\K[x_1,\dots,x_n]$ vanishes; for $d=0$, every $P_{i,j} \in \K^*$; and for $k=2$, $d \ge 1$, a simple identity $T_1 + T_2 \equiv 0$ has $T_2 = -T_1$, forcing $1 = \gcd(T_1,T_2) \sim T_1$ and hence $P_{i,j} \in \K^*$. In all four cases $\trdeg_{\K}\{P_{i,j}\} = 0$ and $\dim_{\K}\Span_{\K}\{P_{i,j}\} \le 1 = \binom{0+d}{d}$.

Now let $k \ge 3$, $d \ge 1$, and let $\Phi = \sum_{i=1}^k \prod_{j=1}^{m_i} P_{i,j} \equiv 0$ be a simple minimal $\Sigma^k\Pi\Sigma\Pi^d$ identity over an arbitrary field $\K$ of characteristic zero. The coefficients of all $P_{i,j}$ generate a subfield $K_0 \subseteq \K$ finitely generated over $\Q$. Mapping a finite transcendence basis $t$ of $K_0/\Q$ to algebraically independent complex numbers ($\trdeg_{\Q}\C = \infty$) and extending from $\Q(t)$ to its finite extension $K_0$ yields an embedding $\sigma\colon K_0 \hookrightarrow \C$. For any field extension $L \supseteq K_0$, the following are invariant when passing from $K_0$ to $L$: vanishing of any sub-sum $\sum_{i\in S} T_i$; $\dim_L\Span_L\{P_{i,j}\} = \dim_{K_0}\Span_{K_0}\{P_{i,j}\}$ (as $L[x] = L \otimes_{K_0} K_0[x]$); $\trdeg_L\{P_{i,j}\} = \trdeg_{K_0}\{P_{i,j}\}$ (in characteristic zero, both equal the rank of the Jacobian matrix $(\partial P_{i,j}/\partial x_l)$); and $\gcd(T_1,\dots,T_k) = 1$ (if $\gcd_{K_0[x]}(T_1,\dots,T_k) = 1$, then for each $l \in [n]$ Gauss's lemma makes the $T_i$ coprime in the principal ideal domain $K_0(x_{\ne l})[x_l]$, so clearing denominators in a B\'ezout identity gives $\sum_{i=1}^k a_{i,l} T_i = c_l \in K_0[x_{\ne l}]\setminus\{0\}$, forcing every common divisor in $L[x]$ to have $x_l$-degree $0$ for all $l$). Applying this invariance to $K_0 \subseteq \K$ and $\sigma(K_0) \subseteq \C$, the image $\sigma(\Phi)$ is a simple minimal $\Sigma^k\Pi\Sigma\Pi^d$ identity over $\C$ with the same transcendence degree and linear span dimension. Thus it suffices to prove Theorem~(thm:main) over $\C$ for $k \ge 3$ and $d \ge 1$.

We record one standard algebraic-closure fact used repeatedly below.

\begin{fact}[Persistence of reducibility over algebraically closed extensions]
If $k \subseteq \Omega$ are fields with $k$ algebraically closed, then a polynomial $g \in k[t_1,\dots,t_m]$ of total degree $D \ge 1$ is reducible in $k[t_1,\dots,t_m]$ if and only if it is reducible in $\Omega[t_1,\dots,t_m]$.
\end{fact}

**Proof.** 
For each $1 \le a \le D-1$, the existence of polynomials $g_1, g_2$ of total degrees at most $a$ and $D-a$ satisfying $g = g_1 g_2$ is a finite system of polynomial equations over $k$ in the unknown coefficients of $g_1, g_2$, and any solution over an extension field satisfies $\deg g_1 = a$ and $\deg g_2 = D-a$ by degree additivity. By Hilbert's weak Nullstellensatz, a solution in $\Omega$ prevents the system from generating the unit ideal over $k = \overline{k}$, so a solution exists in $k$.

### Homogenization and symmetric differences in graded UFDs

**Proposition (Homogenization and irreducible refinement over $\C$).** 
Let $k \ge 2$, $d \ge 1$, and let $\Phi(x) = \sum_{i=1}^k T_i(x) \equiv 0$ ($T_i = \prod_{j=1}^{m_i} P_{i,j}$, $P_{i,j} \in \C[x_1,\dots,x_n]\setminus\{0\}$, $\deg P_{i,j} \le d$) be a simple minimal $\Sigma^k\Pi\Sigma\Pi^d$ identity over $\C$. Introduce a fresh variable $z$, set $D_i = \deg T_i = \sum_{j=1}^{m_i} \deg P_{i,j}$ and $D = \max_{1 \le i \le k} D_i$, and define
\[
  P_{i,j}^{\hom}(x,z) = z^{\deg P_{i,j}} P_{i,j}(x_1/z,\dots,x_n/z), \qquad T_i^{\hom}(x,z) = z^{D - D_i} \prod_{j=1}^{m_i} P_{i,j}^{\hom}(x,z) \in \C[x_1,\dots,x_n,z]_D.
\]
Factoring each $P_{i,j}^{\hom}$ into irreducible homogeneous forms in $\C[x_1,\dots,x_n,z]$ writes each $T_i^{\hom}$ as a nonzero scalar times a product of irreducible homogeneous forms of degree at most $d$ (including $z$ with multiplicity $D-D_i$ when $D_i < D$). Then:

- $\Phi^{\hom}(x,z) = \sum_{i=1}^k T_i^{\hom}(x,z) \equiv 0$ is a simple and minimal homogeneous $\Sigma^k\Pi\Sigma\Pi^d$ identity over $\C[x_1,\dots,x_n,z]$.

- Let $\cI(\Phi^{\hom}) \subseteq \C[x_1,\dots,x_n,z]_{\le d}$ be a set of pairwise non-associate representatives of all irreducible homogeneous factors of $T_1^{\hom}\cdots T_k^{\hom}$. If $\dim_{\C}\Span_{\C}\cI(\Phi^{\hom}) \le L$, then
\[
  \trdeg_{\C}\{P_{i,j}\} \le L \qquad\text{and}\qquad \dim_{\C}\Span_{\C}\{P_{i,j}\} \le \binom{L+d}{d}.
\]

**Proof.** 
For (1), $\Phi^{\hom}(x,z) = z^D \Phi(x_1/z,\dots,x_n/z) \equiv 0$. Setting $z=1$ preserves every sub-sum $\sum_{i\in S} T_i$, giving minimality. Choosing $i_0$ with $D_{i_0} = D$ ensures $z \nmid T_{i_0}^{\hom}$, so any irreducible homogeneous common divisor $G(x,z)$ of all $T_i^{\hom}$ satisfies $G \not\sim z$, hence $G(x,0) \neq 0$, and $g(x) = G(x,1)$ has degree $\deg G \ge 1$ and divides every $T_i(x)$ in $\C[x]$, contradicting simplicity.

For (2), let $B_1,\dots,B_m$ ($m \le L$) be a basis of $\Span_{\C}\cI(\Phi^{\hom})$ and put $b_u(x) = B_u(x,1)$. Every $P_{i,j}^{\hom}(x,z)$ is a scalar times a product of at most $d$ forms in $\Span_{\C}\{B_1,\dots,B_m\}$. Setting $z=1$ places every $P_{i,j}(x)$ in the span of monomials of degree at most $d$ in $b_1,\dots,b_m$, a space of dimension at most $\binom{m+d}{d} \le \binom{L+d}{d}$, and $\trdeg_{\C}\{P_{i,j}\} \le \trdeg_{\C}\{b_1,\dots,b_m\} \le m \le L$.

Throughout the rest of the paper, let $R = \bigoplus_{m \ge 0} R_m$ be a positively graded unique factorization domain (UFD) with $R_0 = \C$ (so $R^\times = \C^*$, and every divisor of a nonzero homogeneous form is homogeneous of no larger degree). A *homogeneous $\Sigma^k\Pi\Sigma\Pi^d$ identity in $R$* is $C = \sum_{i=1}^k T_i = 0$ where each $T_i \in R\setminus\{0\}$ is a homogeneous product of forms of degree at most $d$; it is *simple* if $\gcd_R(T_1,\dots,T_k) = 1$ and *minimal* if no proper nonempty sub-sum vanishes (in a minimal identity all $T_i$ share a common degree $D$, since each homogeneous component of $\sum_i T_i$ vanishes). For nonzero homogeneous products $T_1,\dots,T_k \in R$ of forms of degree at most $d$, write $C$ for $(T_1,\dots,T_k)$, let $\cI(C) \subseteq R_{\le d}$ be a fixed set of pairwise non-associate representatives of all irreducible homogeneous factors of $T_1\cdots T_k$ ($\cI(C) = \emptyset$ when all $\deg T_i = 0$), and for irreducible homogeneous $Q \in R$ let $\mult_R(Q,T_i) = \max\{e \ge 0 : Q^e \mid T_i\}$. The *pairwise symmetric difference* of $T_i$ and $T_j$ is
\[
  T_i \triangle T_j = \bigl\{Q \in \cI(C) : \mult_R(Q,T_i) \neq \mult_R(Q,T_j)\bigr\} \subseteq R_{\le d},
\]
defined up to association for any pair of nonzero homogeneous elements in a graded UFD. Given any homogeneous identity $C' = \sum_{i=1}^r T'_i = 0$ ($T'_i \neq 0$) in a positively graded UFD $R'$ with $R'_0 = \C$, set $\simc(C') = \sum_{i=1}^r (T'_i / G) = 0$ where $G = \gcd_{R'}(T'_1,\dots,T'_r)$.

**Lemma (GCD simplification and multiplicity transfer).** 
Let $R$ and $\overline{R}$ be positively graded UFDs with $R_0 = \overline{R}_0 = \C$.

- [(a)] Let $T_1,\dots,T_r \in R\setminus\{0\}$ ($r \ge 2$) be homogeneous products of forms of degree at most $d$, $G = \gcd_R(T_1,\dots,T_r)$, and $\widetilde{T}_i = T_i/G$. Then each $\widetilde{T}_i$ is a nonzero homogeneous product of forms of degree at most $d$, $\gcd_R(\widetilde{T}_1,\dots,\widetilde{T}_r) = 1$, and $\sum_{i\in I} \widetilde{T}_i = 0 \iff \sum_{i\in I} T_i = 0$ for every $I \subseteq [r]$. In particular, if $\sum_{i=1}^r T_i = 0$ is minimal, then $\simc(\sum_i T_i)$ is a simple minimal homogeneous $\Sigma^r\Pi\Sigma\Pi^d$ identity in $R$.

- [(b)] In (a), $\widetilde{T}_i \triangle \widetilde{T}_j = T_i \triangle T_j$ for all $1 \le i < j \le r$ (with the representatives of $\cI(T_1,\dots,T_r)$).

- [(c)] *(Multiplicity transfer.)* Let $\Phi\colon R \to \overline{R}$ be a graded homomorphism and let $T_i, T_j \in R\setminus\{0\}$ be homogeneous with $\Phi(T_i), \Phi(T_j) \neq 0$. Let $P \in T_i \triangle T_j$, and let $Q \in \overline{R}$ be a homogeneous irreducible factor of $\Phi(P)$ such that $Q \nmid \Phi(F)$ for every $F \in (T_i \triangle T_j)\setminus\{P\}$. Then $Q$ is associate to an element of $\Phi(T_i) \triangle \Phi(T_j)$.

**Proof.** 
Part (a) holds because every irreducible factor of $\widetilde{T}_i$ divides $T_i$, hence divides a degree-$\le d$ factor of $T_i$, and $\sum_{i\in I} T_i = G\sum_{i\in I}\widetilde{T}_i$ in the domain $R$. Part (b) holds because subtracting $\mult_R(P,G) = \min_l \mult_R(P,T_l)$ preserves inequality between $\mult_R(P,T_i)$ and $\mult_R(P,T_j)$. For (c), write $T_i = c_i \prod_F F^{a_F}$ and $T_j = c_j \prod_F F^{b_F}$ ($c_i,c_j \in \C^*$) over pairwise non-associate homogeneous irreducibles $F \mid T_i T_j$ including $P$. Since $\overline{R}$ is a domain and $\Phi(T_i)\Phi(T_j) \neq 0$, every $\Phi(F)$ is nonzero, and additivity of multiplicities gives
\[
  \mult_{\overline{R}}(Q,\Phi(T_i)) - \mult_{\overline{R}}(Q,\Phi(T_j)) = \sum_F (a_F - b_F)\mult_{\overline{R}}(Q,\Phi(F)) = (a_P - b_P)\mult_{\overline{R}}(Q,\Phi(P)) \neq 0,
\]
since terms with $a_F = b_F$ vanish and terms with $F \in (T_i \triangle T_j)\setminus\{P\}$ have $\mult_{\overline{R}}(Q,\Phi(F)) = 0$.

## Strong quotient rings, regularization, and graded quotients

Throughout Sections~2--7 we work over $\K = \C$ (writing $\K$ to match~\cite{OS24,GOS24,GOS25}), all polynomial rings $S = \K[x_1,\dots,x_N]$, $S[y]$, $S'$, and so on are standard-graded, and $e \ge d \ge 1$ are integers (Section~2 holds for any $e \ge 1$). Every quotient ring $R = S/(U)$ considered below has $U \subseteq S_{\le e}$ graded in positive degrees with $1 \notin (U)$, so $R$ is a finitely generated $\N$-graded $\K$-algebra with $R_0 = \K$ generated by $R_1$, meeting the standing hypothesis of~\cite[\S\S 4--6]{OS24}.

### Strength, lifted strength, and regularization

In a finitely generated $\N$-graded $\K$-algebra $R = \bigoplus_{m \ge 0} R_m$ generated by $R_1$ ($R_0 = \K$), a nonzero form $F \in R_m$ ($m \ge 2$) has a *$t$-collapse* if $F = \sum_{u=1}^t G_u H_u$ for homogeneous $G_u, H_u \in R$ with $1 \le \deg G_u \le m-1$ and $H_u$ zero or of degree $m - \deg G_u$ (equivalently, $F \in (G_1,\dots,G_t)$ for forms of degrees in $[1,m-1]$). Following~\cite{AH20} and~\cite[Definitions~5.1--5.2]{OS24}, the *strength* $s_R(F)$ is the least $s \ge 0$ such that $F$ has an $(s+1)$-collapse, with the conventions $s_R(\ell) = \infty$ for $\ell \in R_1\setminus\{0\}$ and $s_R(0) = -1$. For $V \subseteq R_m$, set $\smin_R(V) = \min_{F \in V\setminus\{0\}} s_R(F)$ ($\smin_R(0) = \infty$).

For a graded subspace $U = \bigoplus_{i=1}^e U_i \subseteq S_{\le e}$, put $\delta_U = (\dim U_1,\dots,\dim U_e) \in \N^e$ and $\|\delta_U\|_1 = \sum_{i=1}^e \delta_{U,i}$. Given $G = (G_1,\dots,G_e)\colon \N^e \to \N^e$, we call $U$ *$G$-strong* if $\smin_S(U_i) \ge G_i(\delta_U)$ for all $i \in [e]$. Let $A(\eta,i) \ge 1$ be the Ananyan--Hochster function of~\cite[Theorem~A]{AH20} (replaced by $\max_{1 \le \eta' \le \eta}\max(A(\eta',i),1)$ so that $A(\eta,i) \ge 1$ is non-decreasing in $\eta$), and define $B\colon \N^e \to \N^e$ by
\[
  B_i(\delta) = A(3,i) + 3(\|\delta\|_1 - 1) \qquad (1 \le i \le e,\;\text{with } B_i(\mathbf{0}) = A(3,i)).
\]
A function $G\colon \N^e \to \N^e$ is *ascending* if it is coordinatewise non-decreasing and satisfies $G \ge B$ pointwise. Write $e_1,\dots,e_e$ for the standard basis of $\N^e$, $\mathbf{1}_{<r} = \sum_{i=1}^{r-1} e_i$, $\mathbf{1}_{\le r} = \sum_{i=1}^r e_i$, $\mathbf{1} = \mathbf{1}_{\le e}$, $t_\mu(\delta) = \delta + \mu$ ($\mu \in \N^e$), and $t_m(\delta) = \delta + m\mathbf{1}$ ($m \in \N$); vector inequalities and maxima are coordinatewise.

Let $\pi\colon S \to R = S/(U)$ be the quotient map. A *lift* of a graded subspace $V = \bigoplus_{i=1}^e V_i \subseteq R_{\le e}$ is a graded subspace $\widetilde{V} \subseteq S_{\le e}$ mapped isomorphically onto $V$ by $\pi$ (equivalently, the span of homogeneous lifts of any homogeneous basis of $V$). Following~\cite[Definition~5.12]{OS24} and~\cite[Definition~4.8]{GOS25}, $V$ is *$G$-lifted strong over $U$* if $U + \widetilde{V}$ is $G$-strong in $S$ for every lift $\widetilde{V}$ of $V$.

\begin{remark*}[Lifts and direct summands]
Every lift satisfies $\widetilde{V} \cap (U) = 0$, so $U + \widetilde{V} = U \oplus \widetilde{V}$ has dimension vector $\delta_U + \delta_V$. Setting $\lsmin_U(V_i) = \min_{\widetilde{V}} \smin_S(U_i + \widetilde{V}_i)$, $V$ is $G$-lifted strong over $U$ iff $\lsmin_U(V_i) \ge G_i(\delta_U + \delta_V)$ for all $i \in [e]$ (for $V=0$ this says $U$ is $G$-strong). If $G \le G'$ and $V$ is $G'$-lifted strong, then $V$ is $G$-lifted strong; if $G$ is ascending, then $U$ is $B$-strong ($\smin_S(U_i) \ge \lsmin_U(V_i) \ge B_i(\delta_U)$), making $R$ a positively graded Cohen--Macaulay (CM) UFD by~(I1) below. Moreover, if $V = V' \oplus V''$ (graded) is $G$-lifted strong and $G$ is coordinatewise non-decreasing, then $V'$ is $G$-lifted strong, since any lift $\widetilde{V}'$ of $V'$ extends by a lift $\widetilde{V}''$ of $V''$ to a lift $\widetilde{V}' \oplus \widetilde{V}''$ of $V$, giving $\smin_S(U_i + \widetilde{V}'_i) \ge \smin_S(U_i + \widetilde{V}'_i + \widetilde{V}''_i) \ge G_i(\delta_U + \delta_V) \ge G_i(\delta_U + \delta_{V'})$. Thus every truncation $V_{\le r}$ and every graded direct summand inherits lifted strength.
\end{remark*}

To embed arbitrary collections of forms into lifted-strong subalgebras without disturbing an already-built lifted-strong base $V$, we use a self-contained descent on the top-degree-first dimension profile. For $\nu \in \N^e$ put $\tau(\nu) = (\nu_e,\dots,\nu_1)$, ordered lexicographically by $<_{\mathrm{lex}}$, and put $\tau(X) = \tau(\delta_X)$ for graded $X \subseteq R_{\le e}$.

**Lemma (Regularization).** 
Let $G\colon \N^e \to \N^e$ be ascending and $\mu \in \N^e$. There exist functions $C_{G,\mu}, h_{G,\mu}\colon \N^e \to \N^e$, depending only on $(e,G,\mu)$, such that:

- [(a)] $C_{G,\mu}(\delta)$ and $h_{G,\mu}(\delta)$ are coordinatewise non-decreasing in $\delta$, in $\mu$, and in $G$, with $C_{G,\mu}(\delta) \ge \mu$ and $h_{G,\mu} \ge G$ (so $h_{G,\mu}$ is ascending).

- [(b)] If $U \subseteq S_{\le e}$ is graded, $R = S/(U)$, $V \subseteq R_{\le e}$ is graded and $h_{G,\mu}$-lifted strong over $U$, and $X \subseteq R_{\le e}$ is graded with $\delta_X \le \mu$, then there exists a graded subspace $X' \subseteq R_{\le e}$ such that:

- [(1)] $V \cap X' = 0$ and $V \oplus X'$ is $G$-lifted strong over $U$;

- [(2)] $\K[V + X] \subseteq \K[V \oplus X']$;

- [(3)] $\delta_{X'} \le C_{G,\mu}(\delta_U + \delta_V)$;

- [(4)] $\tau(X') \le_{\mathrm{lex}} \tau(X)$, with equality only if $V + X$ is direct and $G$-lifted strong over $U$, in which case $X' = X$;

- [(5)] if $X \subseteq R_{\le r}$ for some $r \in [e]$, then $X' \subseteq R_{\le r}$.

**Proof.** 
Fix $\delta \in \N^e$ and define a directed graph $\Gamma_{G,\delta}$ on $\N^e$ having an edge $\nu \to \nu'$ of index $r \in [e]$ whenever $\nu_r \ge 1$, $\nu'_r = \nu_r - 1$, $\nu'_j = \nu_j$ for $j > r$, and $\nu'_j \le \nu_j + 2G_r(\delta + \nu)$ for $j < r$. Every vertex has finite out-degree, and $\tau(\nu') <_{\mathrm{lex}} \tau(\nu)$ along every edge, so $\Gamma_{G,\delta}$ admits no infinite directed path. The rooted tree of directed paths starting in the finite set $\{\nu \le \mu\}$ is therefore finitely branching without infinite branch, hence finite by K\"onig's lemma, making the reachable set $\Reach_{G,\mu}(\delta)$ finite. Define $C_{G,\mu}(\delta) = \max_{\nu \in \Reach_{G,\mu}(\delta)} \nu$ and $h_{G,\mu}(\delta) = \max_{\nu \in \Reach_{G,\mu}(\delta)} G(\delta + \nu)$. Enlarging $(G,\delta,\mu)$ enlarges both the edge set and the root set, yielding monotonicity; since $\mathbf{0}$ and $\mu$ are roots, $h_{G,\mu} \ge G \ge B$ and $C_{G,\mu} \ge \mu$, proving (a).

For (b), set $\delta = \delta_U + \delta_V$ and $\rho = \max(\{0\} \cup \{i : X_i \neq 0\})$, and run a descent on $X^{\mathrm{c}} \subseteq R_{\le \rho}$ starting at $X^{\mathrm{c}} = X$, preserving $\nu = \delta_{X^{\mathrm{c}}} \in \Reach_{G,\mu}(\delta)$ and $\K[V+X] \subseteq \K[V+X^{\mathrm{c}}]$. While $V_r \cap X^{\mathrm{c}}_r \neq 0$ for some $r$, pick $0 \neq x \in V_r \cap X^{\mathrm{c}}_r$ and replace $X^{\mathrm{c}}_r$ by a complement of $\K x$ in $X^{\mathrm{c}}_r$; this follows an edge of index $r \le \rho$ and leaves $V + X^{\mathrm{c}}$ unchanged. If instead $V \cap X^{\mathrm{c}} = 0$ but $V \oplus X^{\mathrm{c}}$ is not $G$-lifted strong over $U$, there exist $r \in [e]$, lifts $\widetilde{V}$ of $V$ and $\widetilde{X}$ of $X^{\mathrm{c}}$, and a nonzero form $P = u + \tilde{v} + \tilde{x} \in U_r + \widetilde{V}_r + \widetilde{X}_r$ with $s_S(P) < G_r(\delta + \nu)$. Necessarily $r \ge 2$ (as nonzero linear forms have strength $\infty$). If $\tilde{x} = 0$, then $s_S(P) \ge \lsmin_U(V_r) \ge h_{G,\mu}(\delta)_r \ge G_r(\delta + \nu)$, a contradiction; hence $x = \pi(\tilde{x}) \in X^{\mathrm{c}}_r \setminus\{0\}$ and $r \le \rho$. Projecting a $t$-collapse $P = \sum_{a=1}^t \widetilde{A}_a \widetilde{B}_a$ ($t \le G_r(\delta + \nu)$, degrees in $[1,r-1]$) to $R$ gives $v + x = \sum_{a=1}^t A_a B_a$. Replacing $X^{\mathrm{c}}_r$ by a complement of $\K x$ and adjoining the at most $2t$ nonzero forms among $\{A_a, B_a\}$ to $X^{\mathrm{c}}_{<r}$ follows an edge of index $r$, keeps $x = -v + \sum_a A_a B_a \in \K[V + \text{new } X^{\mathrm{c}}]$, and introduces nothing in degrees $\ge r$. When neither condition holds, we stop and set $X' = X^{\mathrm{c}}$. Because the descent follows a directed path in $\Gamma_{G,\delta}$ from $\delta_X \le \mu$, it terminates in finitely many steps with (1)--(3) and (5), and every nontrivial step strictly decreases $\tau$, giving (4).

**Corollary (Hulls and chains).** 

- [(a)] *(Hull.)* If $V \subseteq R_{\le e}$ is $h_{G,\mu}$-lifted strong over $U$ ($G$ ascending, $\mu \in \N^e$) and $P_1,\dots,P_m \in R$ are forms of degrees in $[1,r]$ ($r \in [e]$), at most $\mu_i$ of degree $i$ for each $i$, then applying Lemma~(lem:regularization)(b) to $X = \Span\{P_1,\dots,P_m\}$ produces a graded $X' \subseteq R_{\le r}$ with $V \cap X' = 0$, $V \oplus X'$ $G$-lifted strong over $U$, $P_1,\dots,P_m \in \K[V \oplus X']$, and $\delta_{X'} \le C_{G,\mu}(\delta_U + \delta_V)$. We call $V \oplus X'$ a *$G$-hull of $P_1,\dots,P_m$ over $V$* (a $G$-hull of a graded subspace means a $G$-hull of a homogeneous basis of it; $V$ is a direct summand of every hull over $V$).

- [(b)] *(Chains.)* For ascending $G$, $\kappa \in \N^e$, and $\lambda \in \N$, define $G^{[\lambda]} = G$, $G^{[u-1]} = h_{G^{[u]},\kappa}$ ($1 \le u \le \lambda$), and $H_\lambda(G,\kappa) = G^{[0]}$ (all ascending, $G^{[0]} \ge \dots \ge G^{[\lambda]} = G$). If $Y_0 \subseteq R_{\le e}$ is $H_\lambda(G,\kappa)$-lifted strong with $\delta_{Y_0} \le D_0$ and each $Y_u$ ($1 \le u \le u_0 \le \lambda$) is a $G^{[u]}$-hull over $Y_{u-1}$ of forms of degree profile at most $\kappa$, then by induction on $u$ using (a) and Lemma~(lem:regularization)(a), each $Y_u$ exists, is $G^{[u]}$- (hence $G$-) lifted strong, contains $Y_{u-1}$ as a direct summand, and satisfies $\delta_{Y_u} \le D_u = D_{u-1} + C_{G^{[u]},\kappa}(\delta_U + D_{u-1})$. \qed

### Graded quotients, factorial closure, and prime extension

Given $V \subseteq R_{\le e}$ with a fixed homogeneous basis $F_1,\dots,F_m$ (lifts $\widetilde{F}_j \in S_{\deg F_j}$, $\widetilde{V} = \Span\{\widetilde{F}_j\}$), a fresh degree-$1$ variable $y$, and $\alpha \in \K^m$, define the ideal $I_{V,\alpha} = (F_1 - \alpha_1 y^{\deg F_1},\dots,F_m - \alpha_m y^{\deg F_m}) \subseteq R[y]$ and the *graded quotient*~\cite[Definition~6.1]{OS24}
\[
  \varphi_{V,\alpha}\colon R[y] \longrightarrow R[y]/I_{V,\alpha} \cong S[y]/(U + I_{\widetilde{V},\alpha}),
\]
where $U + I_{\widetilde{V},\alpha}$ also denotes the graded subspace $U \oplus \Span\{\widetilde{F}_j - \alpha_j y^{\deg F_j}\} \subseteq S[y]_{\le e}$. We say a property holds for *general* $\alpha$ in an irreducible Zariski-closed set $Z \subseteq \K^m$ (such as $\K^m$ or an irreducible hypersurface $Z(H)$) if it holds on a nonempty Zariski-open subset of $Z$. Set
\[
  B^\sharp = h_{B,\, 2\cdot\mathbf{1}},
\]
which is ascending ($\ge B$); over any $B^\sharp$-lifted-strong $V \subseteq R_{\le e}$, any one or two forms of $R$ of degrees in $[1,e]$ admit a $B$-hull.

We record five standing properties for graded $U \subseteq S_{\le e}$, $R = S/(U)$, and $\varphi = \varphi_{V,\alpha}$:

- [(I1)] (\cite[Corollary~5.9]{OS24}, from~\cite[Theorem~A]{AH20}.) For any $\eta \ge 1$, if $\smin_S(U_i) \ge A(\eta,i) + 3(\|\delta_U\|_1 - 1)$ for all $i \in [e]$, then every sequence of linearly independent forms of $U$ is an $\cR_\eta$-sequence in $S$ (regular, with every prefix quotient regular in codimension $\eta$). For $\eta \ge 3$---in particular when $U$ is $B$-strong---$S/(U)$ is a positively graded CM UFD.

- [(I2)] (\cite[Proposition~6.3, Proposition~5.6(2)--(3)]{OS24}.) If $V \subseteq R_{\le e}$ is $B$-lifted strong over $U$, then for every $\alpha \in \K^m$, $R[y]/I_{V,\alpha} \cong S[y]/(U + I_{\widetilde{V},\alpha})$ is a quotient of $S[y]$ by an $\cR_3$-sequence of forms, hence a positively graded CM UFD with units $\K^*$. Moreover, if $V$ is $G$-lifted strong over $U$ for any $G\colon \N^e \to \N^e$, then $U + I_{\widetilde{V},\alpha}$ has dimension vector $\delta_U + \delta_V$ and is $G$-strong in $S[y]$: setting $y=0$ maps its spanning forms to a basis of $U \oplus \widetilde{V}$ and never increases collapse length, so $s_{S[y]}(Q) \ge s_S(Q|_{y=0}) \ge G_i(\delta_U + \delta_V)$ for every nonzero degree-$i$ form $Q$ in $U + I_{\widetilde{V},\alpha}$.

- [(I3)] Let $V \subseteq R_{\le e}$ be $B$-lifted strong over $U$.

- [(a)] (\cite[Proposition~6.5(2)]{OS24}.) If $F \in R\setminus\{0\}$, then $\varphi(F) \neq 0$ for general $\alpha$.

- [(b)] (\cite[Proposition~6.5(3)]{OS24}.) If $F \in R\setminus \K[V]$, then $\varphi(F) \notin \K[y]$ for general $\alpha$.

- [(c)] For every $\alpha$, $y$ is prime in $R[y]/I_{V,\alpha}$ (since $I_{V,\alpha} + (y) = (V) + (y)$, $R[y]/(I_{V,\alpha} + (y)) \cong S/(U + \widetilde{V})$ is a domain by~(I1), and $y \neq 0$ by~\cite[Proposition~6.5(1)]{OS24}), and any form $F \in R\setminus(V)R$ satisfies $\varphi(F) \bmod (y) = F \bmod (V) \neq 0$, hence $\varphi(F) \neq 0$ and $y \nmid \varphi(F)$ for every $\alpha$.

- [(d)] If $V$ is $B^\sharp$-lifted strong and $F \in R\setminus(V)R$ is a form of degree in $[1,e]$, then for general $\alpha$, $\varphi(F)$ is irreducible if $F$ is absolutely irreducible over $V$, and reducible otherwise (Lemma~(lem:abs-irred)(1) below).

- [(I4)] If $V \subseteq R_{\le e}$ is $B^\sharp$-lifted strong over $U$ and $F, F' \in R$ are forms of degrees in $[1,e]$ without common factor, then for general $\alpha$, $\varphi(F), \varphi(F') \neq 0$ and $\gcd(\varphi(F),\varphi(F')) = y^t$ for some $t \in \N$ (proved below).

- [(I5)] Put $\cC_1(d) = d(d^2-1)$. For every $B^\sharp$-lifted-strong $V \subseteq R_{\le d}$ over $U$ and every $P \in R_d\setminus(V)R$ absolutely irreducible over $V$, at most $\cC_1(d)$ pairwise non-associate irreducible forms $Q \in \K[V]$ have $(P,Q)R$ non-prime (proved below).

To state (I3)(d) and (I5) cleanly, let $V \subseteq R_{\le e}$ be $B^\sharp$-lifted strong over $U$ and let $F \in R\setminus(V)R$ be a form of degree in $[1,e]$. Taking a $B$-hull $W = V \oplus X$ of $F$ over $V$ with homogeneous bases $v$ of $V$ and $x$ of $X$, we have $F \in \K[W] = \K[v,x]$ (a polynomial ring by Lemma~(lem:freeness)(1)). We call $F$ *absolutely irreducible over $V$* if $F$ is irreducible in $\overline{\Frac(\K[v])}[x]$, and *absolutely reducible over $V$* otherwise (independent of $W$ by Lemma~(lem:abs-irred)(1)). For $B^\sharp$-lifted-strong $Y \subseteq R_{\le d}$ and a homogeneous identity $C = \sum_{i=1}^k T_i = 0$ in $R$, define
\begin{align*}
  B(Y,C) &= \bigl\{F \in \cI(C) \cap R_d : F \notin (Y)R \text{ and } F \text{ is absolutely irreducible over } Y\bigr\},\\
  B_{ij}(Y,C) &= B(Y,C) \cap (T_i \triangle T_j).
\end{align*}

**Lemma (Graded freeness and factorial closure).** 
Let $S'$ be a standard-graded polynomial ring, $U' \subseteq S'_{\le e}$ $B$-strong, $R' = S'/(U')$, and $W' \subseteq V \subseteq R'_{\le e}$ graded with $V$ $B$-lifted strong over $U'$; let a homogeneous basis $w = (w_1,\dots,w_a)$ of $W'$ extend by $v = (v_1,\dots,v_b)$ to a homogeneous basis of $V$.

- $(w,v)$ is a prime sequence in $R'$, algebraically independent over $\K$ (so $\K[V] = \K[w,v]$ is a graded polynomial ring), $R'$ is a free $\K[V]$-module with a homogeneous basis containing $1$, and $\K[V]$ is *factorially closed* in $R'$: if $0 \neq F \in \K[V]$ factors as $F = PQ$ with forms $P,Q \in R'$, then $P,Q \in \K[V]$.

- For every $\gamma \in \K^a$, the same conclusions hold for $(z_2,\bar{v}_1,\dots,\bar{v}_b)$ ($\bar{v}_\ell = \varphi_{W',\gamma}(v_\ell)$) and $\K[z_2,\bar{v}]$ inside $R''_\gamma = R'[z_2]/I_{W',\gamma}$.

**Proof.** 
Part~(1) is trivial if $V=0$. Otherwise a basis of $U'$ is an $\cR_3$-sequence in $S'$ by~(I1), and $(w,v)$ is a prime sequence in the CM UFD $R'$ by~\cite[Proposition~5.14(4)]{OS24}. Since $R'$ is generated by $R'_1$, \cite[Proposition~4.13(1)]{OS24} extends $(w,v)$ by degree-$1$ forms $\ell = (\ell_1,\dots,\ell_c)$ to a homogeneous system of parameters $(w,v,\ell)$ of $R'$. By~\cite[Theorem~4.8, Theorem~4.10, Proposition~4.11]{OS24}, $(w,v,\ell)$ is algebraically independent over $\K$ and $R' = \bigoplus_{i=1}^r \K[w,v,\ell]\, u_i$ for homogeneous $u_i$ with $u_1 = 1$, so $R' = \bigoplus_{i,\beta} \K[V](\ell^\beta u_i)$ is free over $\K[V]$ with a homogeneous basis containing $1$. By~\cite[Lemma~4.19(2)]{OS24}, every irreducible factor in $R'$ of a nonzero element of $\K[V]$ lies in $\K[V]$, and $R'^\times = \K^*$ yields factorial closure.

For~(2), $W'$ is $B$-lifted strong as a summand of $V$, so $R''_\gamma = S'[z_2]/J$ ($J = (U' + I_{\widetilde{W}',\gamma})$) is a quotient of the standard-graded ring $S'[z_2]$ by an $\cR_3$-sequence of forms, hence a domain generated by degree~$1$ by~(I2), with $z_2 \neq 0$ by~\cite[Proposition~6.5(1)]{OS24}. For $0 \le r \le b$, we have $J + (z_2,\tilde{v}_1,\dots,\tilde{v}_r) = (U' + \widetilde{W}' + \Span\{\tilde{v}_1,\dots,\tilde{v}_r\}, z_2)$, so $R''_\gamma/(z_2,\bar{v}_1,\dots,\bar{v}_r) \cong S'/(U' + \widetilde{W}' + \Span\{\tilde{v}_1,\dots,\tilde{v}_r\})$, a nonzero domain by~(I1); for $1 \le r \le b$, a basis of $U' + \widetilde{W}' + \Span\{\tilde{v}_1,\dots,\tilde{v}_{r-1}\}$ followed by $\tilde{v}_r$ is a regular sequence in $S'$ by~(I1), so $\bar{v}_r$ is nonzero in the $(r-1)$-st domain. Hence $(z_2,\bar{v}_1,\dots,\bar{v}_b)$ is a prime sequence in $R''_\gamma$, and repeating the argument of~(1) inside $R''_\gamma$ proves~(2).

Freeness of $R'$ over $\K[V]$ allows us to lift span upper bounds back from general fibers of $\varphi_{V,\alpha}$---both over all of $\K^n$ and over a degree-$d$ hypersurface $Z(\widetilde{H})$ for forms of degree $< d$.

**Lemma (Evaluation lifting).** 
Let $R' = S'/(U')$ ($U' \subseteq S'_{\le e}$ $B$-strong) and let $V \subseteq R'_{\le e}$ be $B$-lifted strong over $U'$ of dimension $n = \dim V$, with basis $v = (v_1,\dots,v_n)$ identifying $\K[V] = \K[T_1,\dots,T_n]$ ($\deg T_j = \deg v_j$).

- [(i)] If $\cF \subseteq R'_{\le d}$ is a set of forms and $\dim\Span\varphi_{V,\alpha}(\cF) \le D$ for $\alpha$ in a Zariski-dense subset of $\K^n$, then $\dim\Span\cF \le \binom{n+d}{d} D$.

- [(ii)] Assume $d \ge 2$ and $\widetilde{H} \in \K[V]_d$ is irreducible. If $\cF \subseteq R'_{\le d-1}$ is a set of forms and $\dim\Span\varphi_{V,\gamma}(\cF) \le D$ for $\gamma$ in a Zariski-dense subset of $Z(\widetilde{H})$, then $\dim\Span\cF \le \binom{n+d-1}{d-1} D$. Consequently, for every finite-dimensional $\cP \subseteq R'_{\le d-1}$ spanned by forms, $\dim\varphi_{V,\gamma}(\cP) \ge (\dim\cP)/\binom{n+d-1}{d-1}$ for general $\gamma \in Z(\widetilde{H})$.

**Proof.** 
By Lemma~(lem:freeness)(1), $R' = \bigoplus_\iota \K[V] e_\iota$ with homogeneous $e_\iota$ ($e_0 = 1$), so $R'[y]/I_{V,\alpha} = \bigoplus_\iota \K[y]\bar{e}_\iota$. Any form $F = \sum_\iota Q_\iota(v) e_\iota \in R'_j$ ($j \le m$, with $m = d$ in~(i) and $m = d-1$ in~(ii)) has weighted-homogeneous $Q_\iota \in \K[V]_{j-\deg e_\iota}$ and $\varphi_{V,\alpha}(F) = \sum_\iota Q_\iota(\alpha) y^{j-\deg e_\iota} \bar{e}_\iota$. The coordinates of $\varphi_{V,\alpha}(\cF)$ are therefore evaluations of polynomials in $\K[V]_{\le m}$ (inhomogeneous allowed, dimension $N_m \le \binom{n+m}{m}$). Because vanishing of $(D+1)\times(D+1)$ minors is Zariski-closed, $\dim\Span\varphi_{V,\alpha}(\cF) \le D$ extends from the dense subset to all of $Z = \K^n$ in~(i) and $Z = Z(\widetilde{H})$ in~(ii). No nonzero $Q \in \K[V]_{\le m}$ vanishes identically on $Z$ (for $Z(\widetilde{H})$, the Nullstellensatz would write $Q = \widetilde{H}Q'$, whose top weighted component has degree $\ge d > d-1$). Choosing $\alpha^{(1)},\dots,\alpha^{(N_m)} \in Z$ whose evaluations separate $\K[V]_{\le m}$ makes $F \mapsto (\varphi_{V,\alpha^{(s)}}(F))_{s=1}^{N_m}$ injective on $\Span\cF$ (checked degreewise), giving $\dim\Span\cF \le N_m D$. For the final assertion of~(ii) ($\cP \neq 0$), let $q_0 \ge 0$ be maximal with $\binom{n+d-1}{d-1} q_0 < \dim\cP$; the Zariski-closed locus $\{\gamma \in Z(\widetilde{H}) : \dim\varphi_{V,\gamma}(\cP) \le q_0\}$ cannot equal the irreducible $Z(\widetilde{H})$, so on its nonempty open complement $\dim\varphi_{V,\gamma}(\cP) \ge q_0 + 1 \ge (\dim\cP)/\binom{n+d-1}{d-1}$.

**Lemma (Independence of absolute irreducibility and subalgebra monotonicity).** \leavevmode

- *(Independence.)* Let $V \subseteq R_{\le e}$ be graded, let $F \in R\setminus(V)R$ be a form of degree $j \in [1,e]$, and let $W = V \oplus X \subseteq R_{\le e}$ be any $B$-lifted-strong space over $U$ containing $F$ in $\K[W]$ (with homogeneous bases $v$ of $V$ and $x$ of $X$). If $F$ is irreducible in $\overline{\Frac(\K[v])}[x]$, then $\varphi_{V,\alpha}(F)$ is irreducible in $R[y]/I_{V,\alpha}$ for general $\alpha \in \K^{\dim V}$; otherwise $\varphi_{V,\alpha}(F)$ is reducible for general $\alpha$. Hence absolute irreducibility over a $B^\sharp$-lifted-strong $V$ is independent of the choice of $W$.

- *(Subalgebra monotonicity.)* If $V_1, V_2 \subseteq R_{\le d-1}$ are $B^\sharp$-lifted strong over $U$ with $\K[V_1] \subseteq \K[V_2]$, then $B(V_2,C) \subseteq B(V_1,C)$.

**Proof.** 
For~(1), Lemma~(lem:freeness) gives that $\K[W] = \K[v,x]$ is a graded polynomial ring with $(V)R \cap \K[W] = (v)\K[v,x]$ (so $F \in \K[v,x]_j \setminus (v)$), and that for every $\alpha$, $\K[y,\bar{x}] \subseteq R[y]/I_{V,\alpha}$ ($\bar{x} = \varphi_{V,\alpha}(x)$) is a factorially closed graded polynomial ring; hence $g_\alpha = \varphi_{V,\alpha}(F) \in \K[y,\bar{x}]_j$ satisfies $y \nmid g_\alpha$ by~(I3)(c), and $g_\alpha$ is irreducible in $R[y]/I_{V,\alpha}$ iff it is irreducible in $\K[y,\bar{x}]$. If $V=0$, $g_\alpha = F(\bar{x})$ is $y$-free and $\overline{\Frac(\K[0])} = \K$, so irreducibility in $\K[x]$ and in $\K[y,\bar{x}]$ coincide. Assume $\dim V \ge 1$. On $\K[v,x]$, $\varphi_{V,\alpha}$ is the specialization $v_i \mapsto \alpha_i y^{\deg v_i}$, $x_l \mapsto \bar{x}_l$ of~\cite[Proposition~4.7]{GOS24}. If $F$ is irreducible over $\overline{\Frac(\K[v])}$, then~\cite[Proposition~4.7(1)]{GOS24} makes $g_\alpha$ irreducible over $\K(y)$ for general $\alpha$, and since $\gcd(g_\alpha,y) = 1$, \cite[Proposition~4.5(1)]{GOS24} makes $g_\alpha$ irreducible in $\K[y,\bar{x}]$. Conversely, if $F$ is reducible over $\overline{\Frac(\K[v])}$, then by~\cite[Proposition~4.7(2)]{GOS24} the locus where $g_\alpha$ is absolutely irreducible over $\K(y)$ is not Zariski-dense, so on a nonempty open set $g_\alpha$ is reducible over $\overline{\K(y)}$ (as $\deg g_\alpha = j \ge 1$ and $y \nmid g_\alpha$ force $\deg_{\bar{x}} g_\alpha(1,\bar{x}) \ge 1$). For any field $L \supseteq \K(y)$, the $L$-automorphism $\bar{x}_l \mapsto y^{\deg x_l}\bar{x}_l$ sends $g_\alpha$ to $y^j g_\alpha(1,\bar{x})$ with $g_\alpha(1,\bar{x}) \in \K[\bar{x}]$ of degree $\ge 1$ and $\K = \overline{\K}$, so reducibility over $\overline{\K(y)}$ implies reducibility over $\K(y)$ by Fact~(fact:persistence), hence in $\K[y,\bar{x}]$ by~\cite[Proposition~4.5(2)]{GOS24}. Since two nonempty open subsets of $\K^{\dim V}$ intersect, independence from $W$ follows.

For~(2), let $F \in B(V_2,C)$. Since $V_1 \subseteq \K[V_2]_+ \subseteq (V_2)R$ and $F \notin (V_2)R$, we have $F \notin (V_1)R$. Expressing a homogeneous basis $v_1$ of $V_1$ as weighted-homogeneous polynomials $v_{1,j} = P_j(v_2)$ in a homogeneous basis $v_2$ of $V_2$, the inclusion $\K[V_1] \hookrightarrow \K[V_2]$ induces a dominant morphism $\pi\colon \A^{\dim V_2} \to \A^{\dim V_1}$, $\gamma \mapsto P(\gamma)$, with $I_{V_1,\pi(\gamma)} \subseteq I_{V_2,\gamma}$ inducing $\Psi_\gamma\colon R[y]/I_{V_1,\pi(\gamma)} \to R[y]/I_{V_2,\gamma}$ ($y \mapsto y$). If $F$ were absolutely reducible over $V_1$, part~(1) would give a nonempty open $\cU_1 \subseteq \A^{\dim V_1}$ where $\varphi_{V_1,\alpha}(F) = AQ$ ($\deg A, \deg Q \ge 1$); on the nonempty open $\pi^{-1}(\cU_1)$, $\varphi_{V_2,\gamma}(F) = \Psi_\gamma(A)\Psi_\gamma(Q) \neq 0$ (by~(I3)(c), as $F \notin (V_2)R$) would be reducible, contradicting~(1) for $V_2$.

**Lemma (Prime extension).** 
Let $S'$ be a standard-graded polynomial ring, $U' \subseteq S'_{\le e}$ $B$-strong, $R' = S'/(U')$, and $Z \subseteq R'_{\le e}$ $B$-lifted strong over $U'$. Then $\mathfrak{p}R'$ is prime in $R'$ and $\mathfrak{p}R' \cap \K[Z] = \mathfrak{p}$ for every prime ideal $\mathfrak{p} \subset \K[Z]$ (homogeneous or inhomogeneous), and $J R' \cap \K[Z] = J$ for every ideal $J \subseteq \K[Z]$.

**Proof.** 
Trivial if $Z=0$. Otherwise a basis of $U'$ is an $\cR_3$- (hence prime) sequence of forms in $S'$ by~(I1), and a basis of $Z$ is a prime sequence in $R'$ by Lemma~(lem:freeness)(1); apply~\cite[Propositions~4.18 and~4.20(1)]{OS24}.

**Remark (Noether irreducibility forms).** 
By Noether~\cite{Noe22} and Ruppert~\cite{Rup86}, in the form~\cite[Theorem~1]{BCN11}, for every $m_0 \ge 2$ and $n' \ge 2$ there exist finitely many integer polynomials $\Phi_\nu$ of degree at most $m_0^2 - 1$ in the coefficients of a generic polynomial of total degree $m_0$ in $n'$ variables such that over every field $L$ of characteristic zero, $f \in L[t_1,\dots,t_{n'}]_{\le m_0}$ satisfies $\Phi_\nu(f) = 0$ for all $\nu$ iff $\deg f < m_0$ or $f$ is reducible in $\overline{L}[t_1,\dots,t_{n'}]$. Indeed, embedding $\overline{L_0}$ for $L_0 = \Q(\text{coefficients of } f)$ into $\C$ via $\sigma$ gives $\Phi_\nu(\sigma f) = \sigma(\Phi_\nu(f))$, and by Fact~(fact:persistence) reducibility of $f$ coincides over $\overline{L}$, over $\overline{L_0}$, and under $\sigma$ over $\C$.

**Proof (Proof of {\rm(I4)} and {\rm(I5)}).** 
For~(I4), take a $B$-hull $W = V \oplus X$ of $F, F'$ over $V$ (bases $v$ of $V$, $x = (x_1,\dots,x_b)$ of $X$). By Lemma~(lem:freeness), $A = \K[v,x]$ is a polynomial ring in which $F, F'$ are coprime, and $\K[y,\bar{x}] \subseteq R[y]/I_{V,\alpha}$ ($\bar{x} = \varphi(x)$) is factorially closed. For each $j \in [b]$, Gauss's lemma makes $F, F'$ coprime in $\Frac(\K[v,x_{\ne j}])[x_j]$; clearing denominators and extracting a nonzero homogeneous component yields $A_j F + B_j F' = D_j \in \K[v,x_{\ne j}]\setminus\{0\}$ homogeneous. On the nonempty open locus of $\alpha$ where $\varphi(F), \varphi(F') \neq 0$ by~(I3)(a) and every $\varphi(D_j) \in \K[y,\bar{x}_{\ne j}]$ is nonzero, any homogeneous common divisor $P$ of $\varphi(F), \varphi(F')$ lies in $\K[y,\bar{x}]$ and divides $\varphi(D_j)$ in $\K[y,\bar{x}]$ for all $j \in [b]$ by factorial closure, forcing $\deg_{\bar{x}_j} P = 0$ for all $j$ and hence $P \in \K[y]$.

For~(I5), the claim is vacuous if $V = 0$, so assume $\dim V \ge 1$ and take a $B$-hull $W = V \oplus X \subseteq R_{\le d}$ of $P$ over $V$ (homogeneous bases $v = (v_1,\dots,v_a)$ of $V$ and $x = (x_1,\dots,x_b)$ of $X$). By Lemmas~(lem:freeness)(1) and~(lem:prime-ext), $\K[W] = \K[v,x]$ is a weighted-graded polynomial ring ($\deg v_i, \deg x_j \in [1,d]$), $P \in \K[v,x]_d \setminus (v)$ is irreducible in $\overline{\Frac(\K[v])}[x]$, pairwise non-associate irreducible forms $Q \in \K[V]$ remain pairwise non-associate weighted-homogeneous irreducibles in $\K[v]$, and $(P,Q)\K[v,x]$ prime implies $(P,Q)R$ prime. Since $P(0,x) \in \K[x]_d\setminus\{0\}$, we have $b \ge 1$, and under weighted-graded lex $\prec$ on $x$, the $\prec$-leading monomial $x^{\beta_*}$ of $P$ has weighted degree $d$ (so $|\beta_*| \ge 1$) and scalar coefficient $c_{\beta_*} \in \K^*$. For any irreducible form $Q \in \K[v]$, put $R_Q = \K[v]/(Q)$, $K_Q = \Frac(R_Q)$, and $\overline{P} = P \bmod (Q) \in R_Q[x]$. Then $\LM_\prec(\overline{P}) = x^{\beta_*}$ with $\LC_\prec(\overline{P}) = c_{\beta_*} \in \K^* \subseteq R_Q^\times$. If some $G \in K_Q[x]\setminus R_Q[x]$ satisfied $\overline{P}G \in R_Q[x]$, taking the $\prec$-largest exponent $\gamma_*$ of $G$ with $g_{\gamma_*} \notin R_Q$ and subtracting $\overline{P}\sum_{\gamma \succ \gamma_*} g_\gamma x^\gamma \in R_Q[x]$ would give $\LC_\prec(\overline{P}\sum_{\gamma \preceq \gamma_*} g_\gamma x^\gamma) = c_{\beta_*} g_{\gamma_*} \in R_Q$, forcing $g_{\gamma_*} \in R_Q$. Hence $(\overline{P})K_Q[x] \cap R_Q[x] = (\overline{P})R_Q[x]$.

Therefore, if $(P,Q)\K[v,x]$ is not prime, $\overline{P}$ must be reducible in $K_Q[x]$. This is impossible when the ordinary $x$-degree $m_0 = \deg_{\mathrm{ord},x} P \in [1,d]$ equals $1$ (since $|\beta_*| \ge 1$ keeps $\deg_{\mathrm{ord},x}\overline{P} = 1$), and also impossible when $b = 1$ (since irreducibility of $P$ in $\overline{\Frac(\K[v])}[x_1]$ forces $m_0 = 1$). When $b \ge 2$ and $2 \le m_0 \le d$, write $P = \sum_{|\alpha| \le m_0} c_\alpha(v) x^\alpha$ ($\wt_v(c_\alpha) = d - \wt_x(x^\alpha) \le d$). Remark~(rem:noether) over $L = \Frac(\K[v])$ yields a Noether form $\Phi_\nu$ of degree at most $m_0^2 - 1 \le d^2 - 1$ such that $H_P(v) = \Phi_\nu((c_\alpha(v))) \in \K[v]\setminus\{0\}$ has weighted degree at most $d(d^2-1)$, whereas over $K_Q$ either $\deg_{\mathrm{ord},x}\overline{P} < m_0$ or $\overline{P}$ is reducible in $\overline{K_Q}[x]$, so $\Phi_\nu((\overline{c}_\alpha)) = 0$ in $R_Q$ and $Q \mid H_P$ in $\K[v]$. Choosing a nonzero weighted-homogeneous component $H_P^{[r_*]} \in \K[v]_{r_*}\setminus\{0\}$ ($0 \le r_* \le d(d^2-1)$), the weighted-homogeneous ideal $(Q)$ contains $H_P^{[r_*]}$ for every non-prime $Q$. Since pairwise non-associate irreducible forms $Q_1,\dots,Q_t \in \K[v]$ are pairwise coprime of weighted degree at least $1$, $\prod_{s=1}^t Q_s \mid H_P^{[r_*]}$ gives $t \le \sum_{s=1}^t \deg_w Q_s \le r_* \le d(d^2-1) = \cC_1(d)$.

## The inductive theorem $\cT(k,d)$, strong-span configurations, and circuit reductions

Passing to general quotients turns polynomial rings into strong quotient rings $S/(U)$, so the natural inductive statement bounds factor spans uniformly over all sufficiently strong quotients.

**Theorem (Main quotient-ring rank theorem $\cT(k,d)$).** 
For all integers $d \ge 1$, $k \ge 2$, and $e \ge d$, there exist an ascending function $\mu_{k,d,e}\colon \N^e \to \N^e$ ($\ge B$) and a coordinatewise non-decreasing function $\xi_{k,d,e}\colon \N^e \to \N$, independent of $N$, such that for every $\mu_{k,d,e}$-strong graded subspace $U = \bigoplus_{i=1}^e U_i \subseteq S_{\le e}$ ($S = \C[x_1,\dots,x_N]$) and every simple and minimal homogeneous $\Sigma^k\Pi\Sigma\Pi^d$ identity $C = \sum_{i=1}^k T_i = 0$ in $R = S/(U)$,
\[
  \dim_{\C}\Span_{\C}\cI(C) \le \xi_{k,d,e}(\delta_U).
\]

We prove Theorem~(thm:quotient-main) by lexicographic induction on $(d,k) \in \N_{\ge 1} \times \N_{\ge 2}$. The sole base case is $k=2$ for all $d \ge 1$ (Proposition~(prop:base-k2)). For $k \ge 3$ and $d \ge 1$, Theorem~(thm:outer) derives $\cT(k,d)$ from $\cT(r,d)$ ($2 \le r \le k-1$) and, when $d \ge 2$, from the bounded-strength statement $\BS(k,d)$ below; Sections~5--7 prove $\BS(k,d)$ from $\cT(r,d)$ ($2 \le r \le k-1$) and $\cT(k,d-1)$.

\medskip
\noindent**Statement $\BS(k,d)$ (Bounded Strength; $d \ge 2$, $k \ge 3$).**
*For every $e \ge d$ and $s_0 \ge 1$ there exist an ascending $\mu^{\mathrm{bs*}_{k,d,e,s_0}\colon \N^e \to \N^e$ and a coordinatewise non-decreasing $\xi^{\mathrm{bs}}_{k,d,e,s_0}\colon \N^e \to \N$ (independent of $N$) such that $\dim_{\C}\Span_{\C}\cI(C) \le \xi^{\mathrm{bs}}_{k,d,e,s_0}(\delta_U)$ for every $\mu^{\mathrm{bs}}_{k,d,e,s_0}$-strong graded $U \subseteq S_{\le e}$ and every simple minimal homogeneous $\Sigma^k\Pi\Sigma\Pi^d$ identity $C = \sum_{i=1}^k T_i = 0$ in $R = S/(U)$ whose degree-$d$ factors $F \in \cI(C) \cap R_d$ all satisfy $s_R(F) < s_0$.}

### The base case $k = 2$

**Proposition ($\cT(2,d)$ for all $1 \le d \le e$).** 
Theorem~(thm:quotient-main) holds at $k=2$ with $\mu_{2,d,e} = B$ and $\xi_{2,d,e}(\delta) = 0$.

**Proof.** 
For $B$-strong $U$, $R = S/(U)$ is a positively graded UFD with $R^\times = \K^*$ by~(I1). A simple identity $T_1 + T_2 = 0$ satisfies $T_2 = -T_1$, so $1 = \gcd_R(T_1,T_2) \sim T_1$, forcing $T_1,T_2 \in \K^*$ and $\cI(C) = \emptyset$.

### Pseudo-distance and projective strong-span configurations

To measure how close a degree-$d$ form is to collapsing modulo a graded subspace $V \subseteq R_{\le d}$, define for $F \in R_d$ its *degree-$d$ pseudo-distance*
\[
  \psdist_d(F,V) =
  \begin{cases}
    0 & \text{if } F \in \K[V]_d,\\
    1 + \min_{Q \in \K[V]_d} s_R(F - Q) & \text{if } F \notin \K[V]_d.
  \end{cases}
\]
At $d=1$, $\K[V]_1 = V_1$ and nonzero linear forms have strength $\infty$, so $\psdist_1(F,V)$ is $0$ on $V_1$ and $\infty$ outside $V_1$. Directly from the definition, $\psdist_d$ enjoys four elementary properties:

- [(P1)] $\psdist_d(F,V) = 0 \iff F \in \K[V]_d$; $\psdist_d(F+Q_0,V) = \psdist_d(F,V)$ for $Q_0 \in \K[V]_d$; and $\psdist_d(\lambda F,V) = \psdist_d(F,V)$ for $\lambda \in \K^*$.

- [(P2)] $\psdist_d(F_1+F_2,V) \le \psdist_d(F_1,V) + \psdist_d(F_2,V)$ (combining collapses of $F_1-Q_1$ and $F_2-Q_2$).

- [(P3)] $V \subseteq \K[V'] \implies \psdist_d(F,V') \le \psdist_d(F,V)$, and $\psdist_d(F,V) \le s_R(F) + 1$ for $F \neq 0$.

- [(P4)] For $G_1,\dots,G_r \in R_d$, $\K[V + \Span\{G_1,\dots,G_r\}]_d = \K[V]_d + \Span\{G_1,\dots,G_r\}$, hence $\psdist_d(F, V + \Span\{G_1,\dots,G_r\}) = \min_{c \in \K^r} \psdist_d(F - \sum_u c_u G_u, V)$.

Let $V^{\mathrm{core}} \subseteq V^{\mathrm{base}} \subseteq R_{\le d}$ be graded and set $\cQ = R_d/\K[V^{\mathrm{core}}]_d$. For $w \in \cQ$ with preimage $F \in R_d$, $D(w) = \psdist_d(F, V^{\mathrm{base}})$ is well defined by~(P1), and for finite-dimensional $Y \subseteq \cQ$ put $D_Y(w) = \min_{y\in Y} D(w-y)$. By~(P4), $D_Y$ is the pseudo-distance attached to $V^{\mathrm{core}} \subseteq V^{\mathrm{base}} + \widetilde{Y}$ ($\widetilde{Y} \subseteq R_d$ lifting a basis of $Y$), and satisfies $D_Y(0) = 0$, $D_Y(\lambda w) = D_Y(w)$ ($\lambda \in \K^*$), $D_Y(u+w) \le D_Y(u) + D_Y(w)$, and $D_{Y'} \le D_Y$ for $Y \subseteq Y'$. We identify points of $\PP(\cQ)$ with chosen nonzero representative vectors in $\cQ$. For $s \ge 1$, a tuple $(h_1,\dots,h_t)$ is *$s$-far* if $h_1,\dots,h_t$ are linearly independent and $D(x) \ge s$ for all $0 \neq x \in \Span\{h_1,\dots,h_t\}$ (note that if $(h_1,\dots,h_t)$ is $s$-far with span $Y$ and $D_Y(h) \ge s$, then $(h_1,\dots,h_t,h)$ is $s$-far). A tuple in $\cG \subset \PP(\cQ)$ is *isolated in $\cG$* if its projective span contains no other point of $\cG$. For $0 < \nu \le 1$, $M' \ge 1$, $b' \ge 2$, a finite set $\cG \subset \PP(\cQ)$ is a *$(\nu, M', b')$-strong span configuration over $V^{\mathrm{base*}$} if for every $M'$-far $(b'-1)$-tuple $(h_1,\dots,h_{b'-1})$ in $\cG$ (span $Y$), at least $\nu(|\cG| - (b'-1))$ points $h \in \cG\setminus\{h_1,\dots,h_{b'-1}\}$ satisfy $|\PP(Y + \K h) \cap \cG| > b'$ or $D_Y(h) < M'$.

We will use the fractional Sylvester--Gallai theorem of Dvir, Garg, Oliveira, and Solymosi~\cite[Theorem~1.6]{DGOS18} over $\C$: if a finite set $\cF$ of projective points is a *$\delta$-linear SG configuration* ($0 < \delta \le 1$, meaning every $f \in \cF$ has at least $\delta(|\cF|-1)$ partners $f' \in \cF\setminus\{f\}$ whose line with $f$ contains a third point of $\cF$), then $\dim\Span\cF \le \lceil 4/\delta\rceil - 1 \le 4/\delta$. In our outer reduction, the absence of a far isolated $b'$-tuple forces all of $\cG$ to lie within bounded pseudo-distance of a bounded-dimensional span.

**Proposition (Projective strong-span configurations; compare {\cite[\S 4.2).** {GOSSS26}}]
Let $d \ge 1$, $M' \ge 1$, $b' \ge 2$, $V^{\mathrm{core}} \subseteq V^{\mathrm{base}} \subseteq R_{\le d}$ graded, and $\cG \subset \PP(R_d/\K[V^{\mathrm{core}}]_d)$ finite.

- [(a)] $\cG$ is a $(1,M',b')$-strong span configuration over $V^{\mathrm{base}}$ if and only if no $b'$-tuple of points of $\cG$ is both $M'$-far and isolated in $\cG$.

- [(b)] If $\cG$ is a $(1,M',b')$-strong span configuration over $V^{\mathrm{base}}$, there exists $H' \subseteq \cG$ with $|H'| \le 4^{b'+1} + b'^3 + 24$ such that $D_{\Span H'}(g) < 3^{b'} M'$ for all $g \in \cG$ (lifting $H'$ to $\widetilde{H}' \subseteq R_d$, every form $F \in R_d$ representing a point of $\cG$ satisfies $\psdist_d(F, V^{\mathrm{base}} + \widetilde{H}') < 3^{b'} M'$).

**Proof.** 
For (a), failure of the $(1,M',b')$ condition at an $M'$-far $(h_1,\dots,h_{b'-1})$ (span $Y$) and $h \in \cG\setminus\{h_1,\dots,h_{b'-1}\}$ means $D_Y(h) \ge M'$ and $|\PP(Y+\K h)\cap \cG| \le b'$, which is equivalent to $(h_1,\dots,h_{b'-1},h)$ being $M'$-far and isolated in $\cG$.

For (b), we establish closeness $c(b') M'$ with $c(b') = 2\cdot 3^{b'-2} \le 3^{b'}$ and $|H'| \le N(b')$, where $N(2) = 24$ and $N(b') = N(b'-1) + b' + 2\cdot 4^{b'} + 2(b'-1)^2$. By induction, $N(b'-1) \le 3\cdot 4^{b'-1} + (b'-1)^3 + 24$ gives $N(b') \le \frac{11}{4}\cdot 4^{b'} + b'^3 - b'^2 + 25 \le 3\cdot 4^{b'} + b'^3 + 24 \le 4^{b'+1} + b'^3 + 24$ for $b' \ge 3$. Partition $\cG = \cG_w \sqcup \cG_s$ where $\cG_w = \{g \in \cG : D(g) < M'\}$ and $\cG_s = \cG \setminus \cG_w$.

First consider the capture problem when $\cG_w = \emptyset$ and $\cG$ is $(\nu, M', b')$-strong span for arbitrary $0 < \nu \le 1$. When $b' = 2$, every point of $\cG$ is $M'$-far. If some $g \in \cG$ has at least $(\nu/2)(|\cG|-1)$ points $g' \in \cG\setminus\{g\}$ with $D_{\K g}(g') < M'$, take $H = \{g\}$ and let $\cG_c$ be $\{g\}$ together with those points ($|\cG_c| \ge (\nu/2)|\cG|$). Otherwise $\cG$ is a $(\nu/2)$-linear SG configuration, so $\dim\Span\cG \le 8/\nu$ by~\cite[Theorem~1.6]{DGOS18}; taking $H \subseteq \cG$ to be a basis of $\Span\cG$ captures $\cG_c = \cG$.

Next suppose $b' \ge 3$ and $\cG_w = \emptyset$; we claim there exist $H \subseteq \cG$ with $|H| \le b' + 2\cdot 4^{b'}/\nu$ and $\cG_c \subseteq \cG$ with $|\cG_c| \ge \nu|\cG|/4^{b'-1}$ on which $D_{\Span H} < M'$. If $|\cG| \le 4^{b'}/\nu$, take $H = \cG_c = \cG$. Otherwise set $\nu_i = \nu/4^{b'-i}$ ($2 \le i \le b'$), so $\nu_r|\cG| > 4^r$ and $|\cG| > 4^{b'} \ge 16(b'-1)$. If $\cG$ is $(\nu_2, M', 2)$-strong span, the $b'=2$ capture above suffices (as $\nu_2/2 = 2\nu/4^{b'-1}$ and $8/\nu_2 = 4^{b'}/(2\nu)$). Otherwise let $r \in \{2,\dots,b'-1\}$ be maximal such that $\cG$ is not $(\nu_r, M', r)$-strong span, so $\cG$ is $(\nu_{r+1}, M', r+1)$-strong span ($\nu_{r+1} = 4\nu_r$). Let an $M'$-far $(h_1,\dots,h_{r-1})$ (span $Y$) witness failure at $r$, let $\cE \subseteq \cG\setminus\{h_1,\dots,h_{r-1}\}$ be the $< \nu_r|\cG|$ points satisfying $|\PP(Y+\K h)\cap \cG| > r$ or $D_Y(h) < M'$, and put $\cG_1 = \cG\setminus(\cE \cup \{h_1,\dots,h_{r-1}\})$ ($|\cG_1| \ge \frac{11}{16}|\cG|$) and $\pi\colon \cQ \to \cQ/Y$. For every $g \in \cG_1$, $(h_1,\dots,h_{r-1},g)$ is $M'$-far and $\PP(Y+\K g)\cap\cG = \{h_1,\dots,h_{r-1},g\}$, so $\pi$ is injective on $\cG_1$. If some $g \in \cG_1$ has at least $\nu_r|\cG|$ points of $\cG$ with $D_{Y+\K g} < M'$, take $H = \{h_1,\dots,h_{r-1},g\}$. Otherwise, for every $g \in \cG_1$, the $(4\nu_r, M', r+1)$ property minus the $< \nu_r|\cG|$ close points and $< \nu_r|\cG|$ points of $\cE$ leaves at least $4\nu_r(|\cG|-r) - 2\nu_r|\cG| \ge \frac{3}{2}\nu_r|\cG|$ points $g' \in \cG_1\setminus\{g\}$ for which $Y + \K g + \K g'$ contains some $p \in \cG\setminus\{h_1,\dots,h_{r-1},g,g'\}$ (whose image $\pi(p)$ is a third point on the line $\pi(g)\pi(g')$). Call $g'$ *good* if $p$ can be chosen in $\cG_1$, and *bad* otherwise (picking $p(g') \in \cE$). On bad points the map $g' \mapsto p(g')$ is injective (if $p(g') = p(g'') = p$ with $g' \neq g''$, the line $\pi(g)\pi(p)$ contains both $\pi(g')$ and $\pi(g'')$, placing $g'' \in \cG_1\setminus\{g,g'\}$ inside $Y + \K g + \K g'$ so $g'$ is good), leaving at least $\frac{1}{2}\nu_r|\cG| \ge \frac{\nu_r}{2}(|\cG_1|-1)$ good partners. Thus $\pi(\cG_1)$ is a $(\nu_r/2)$-linear SG configuration of span dimension at most $8/\nu_r \le 4^{b'}/(2\nu)$; lifting a basis of $\Span\pi(\cG_1)$ from $\cG_1$ together with $h_1,\dots,h_{r-1}$ gives $H$ with $\cG_c = \cG_1$.

We now prove (b) by induction on $b' \ge 2$. For $b' = 2$, put $m = |\cG_s|$. If $\cG_s$ is a $\frac{1}{2}$-linear SG configuration, a basis $H' \subseteq \cG_s$ of $\Span\cG_s$ has $|H'| \le 7 \le 24$ and $D_{\Span H'} < M'$ on $\cG$. Otherwise some $h_1 \in \cG_s$ has more than $(m-1)/2$ points $g \in \cG_s\setminus\{h_1\}$ whose line with $h_1$ contains no third point of $\cG_s$. Set $H' = \{h_1\}$ and $\cG_1 = \{g \in \cG : D_{\K h_1}(g) < M'\} \supseteq \cG_w \cup \{h_1\}$. Each such $g$ lies in $\cG_1$ (else $(h_1,g)$ is $M'$-far, so by~(a) its line meets $\cG_w$ in some $w = a h_1 + c g$ with $c \neq 0$, giving $D_{\K h_1}(g) \le D(w) < M'$), so $|\cG_1 \cap \cG_s| > m/2$. For any $g \in \cG_s\setminus\cG_1$: either $D_{\K g'}(g) < M'$ for some $g' \in \cG_1$ (giving $D_{\K h_1}(g) < 2M'$), or for every $g' \in \cG_1 \cap \cG_s$ the $M'$-far pair $(g',g)$ has a third point $p(g') \in \cG$ on its line, necessarily in $\cG_s$ (else $D_{\K g'}(g) < M'$); since $|\cG_1 \cap \cG_s| > m/2 > |\cG_s\setminus(\cG_1\cup\{g\})|$, either some $p(g') \in \cG_1$ or $p(g') = p(g'')$ for distinct $g', g''$, and in either case $g$ lies in the span of two points of $\cG_1$, yielding $D_{\K h_1}(g) < 2M' = c(2)M'$.

For the inductive step $b' \ge 3$ (assuming $\cG_s \neq \emptyset$), $\cG_s$ is $(1,M',b')$-strong span by~(a) with no $D < M'$ points. The capture claim above at $\nu = 1$ gives $H_1 \subseteq \cG_s$ ($|H_1| \le b' + 2\cdot 4^{b'}$), $V_1 = \Span H_1$, and $|\cG^{(1)}| \ge |\cG_s|/4^{b'-1}$, where $\cG^{(j)} = \{g \in \cG_s : D_{V_j}(g) < M'\}$ and $J_j = \cG_s\setminus \cG^{(j)}$. Whenever $J_j$ contains a $(b'-1)$-tuple $T$ (span $Y$) isolated in $J_j$ and $3M'$-far with respect to $D_{V_j}$, set $H_{j+1} = T$ and $V_{j+1} = V_j + Y$. For each $g \in \cG^{(j)}$, we have $D_Y(g) \ge M'$ (else $D_{V_j}(y) < 2M'$ for some $0 \neq y \in Y$), so $(T,g)$ is $M'$-far and by~(a) its span contains a point $p_g = y + \lambda g \in \cG\setminus(T \cup \{g\})$. Here $\lambda \neq 0$ (by isolation of $T$ in $J_j$), $y \neq 0$ (as $p_g \neq g$), $p_g \in J_j$ (since $D_{V_j}(p_g) < M'$ would yield $D_{V_j}(y) < 2M'$), and $D_{V_{j+1}}(p_g) \le D_{V_j}(\lambda g) < M'$, so $p_g \in \cG^{(j+1)}\setminus\cG^{(j)}$. Moreover, $g \mapsto p_g$ is injective on $\cG^{(j)}$ (if $p_g = p_{g'}$, then $0 \neq y - y' \in Y$ satisfies $D_{V_j}(y-y') < 2M'$). Thus $|\cG^{(j+1)}| \ge 2|\cG^{(j)}|$, forcing termination at some $t \le 2(b'-1)$ where $J_{t+1}$ has no isolated $3M'$-far $(b'-1)$-tuple with respect to $D_{V_{t+1}}$, hence is $(1,3M',b'-1)$-strong span over $V^{\mathrm{base}} + \widetilde{V}_{t+1}$ by~(a). The induction hypothesis yields $H'' \subseteq J_{t+1}$ ($|H''| \le N(b'-1)$) with $D_{V_{t+1} + \Span H''} < c(b'-1)\cdot 3M' = c(b')M'$ on $J_{t+1}$, and $H' = H_1 \cup \dots \cup H_{t+1} \cup H''$ completes the proof.

### Pointwise criterion and unified circuit-reduction lemmas

Working at a fixed dimension vector $\delta = \delta_U$ eliminates monotonicity bookkeeping for newly constructed threshold functions; the next elementary lemma turns any pointwise bound into an ascending pair $(\mu,\xi)$.

**Lemma (Pointwise criterion).** 
Fix $e \ge 1$ and a class $\cK$ of pairs $(U,C)$ ($N$ varying; $U \subseteq S_{\le e}$ $B$-strong; $C$ a homogeneous identity in $S/(U)$). If for each $\delta \in \N^e$ there exist $m(\delta) \in \N^e$ and $x(\delta) \in \N$ such that $\dim\Span\cI(C) \le x(\delta)$ whenever $(U,C) \in \cK$, $\delta_U = \delta$, and $\smin_S(U_i) \ge m(\delta)_i$ for all $i \in [e]$, then $\mu(\delta) = \max(B(\delta), \max_{\delta' \le \delta} m(\delta'))$ is ascending, $\xi(\delta) = \max_{\delta' \le \delta} x(\delta')$ is coordinatewise non-decreasing, and $\dim\Span\cI(C) \le \xi(\delta_U)$ for every $(U,C) \in \cK$ with $U$ $\mu$-strong.

**Proof.** 
Monotonicity of $\mu$ ($\ge B$) and $\xi$ follows from $\{\delta' \le \delta\} \subseteq \{\delta' \le \delta''\}$ for $\delta \le \delta''$, and $\mu$-strength at $\delta = \delta_U$ gives $\smin_S(U_i) \ge m(\delta)_i$.

The next two lemmas encapsulate every circuit reduction across our proof: general quotients either merge two gates, drop the degree, or bound the strength of degree-$d$ factors, while targeted quotients that annihilate a gate force a strictly smaller surviving minimal sub-circuit.

**Lemma (General-quotient circuit reduction).** 
Let $U \subseteq S_{\le e}$ be $B$-strong, $R = S/(U)$, $C = \sum_{l=1}^k T_l = 0$ a simple minimal homogeneous $\Sigma^k\Pi\Sigma\Pi^d$ identity in $R$ ($k \ge 2$), and $W \subseteq R_{\le d}$ graded and $G$-lifted strong over $U$ for an ascending $G \ge B^\sharp$ ($W=0$ allowed, meaning $U$ is $G$-strong). Write $\varphi = \varphi_{W,\alpha}$ and $R'_\alpha = R[y]/I_{W,\alpha} \cong S[y]/(U')$ ($U' = U + I_{\widetilde{W},\alpha}$). For every $\alpha \in \K^{\dim W}$, $U'$ is $G$-strong in $S[y]$ with $\delta_{U'} = \delta_U + \delta_W$. For general $\alpha \in \K^{\dim W}$:

- [(i)] *(Gate merging.)* If $k \ge 3$ and $T_i \triangle T_j \subseteq \K[W]$ for some $i < j$, then there exists $c(\alpha) \in \K^*$ such that $\varphi(T_i + T_j) = c(\alpha) y^{D_0} \varphi(\gcd_R(T_i,T_j))$, and the simplified circuit $\widetilde{C}_\alpha = \simc(\varphi(T_i+T_j) + \sum_{l \neq i,j} \varphi(T_l)) = 0$ is a simple minimal homogeneous $\Sigma^{k-1}\Pi\Sigma\Pi^d$ identity in $R'_\alpha$.

- [(ii)] *(Degree or strength drop without merging.)* $\widetilde{C}_\alpha = \simc(\varphi(C)) = 0$ is a simple minimal homogeneous $\Sigma^k\Pi\Sigma\Pi^d$ identity in $R'_\alpha$. Moreover:

- [(ii-a)] if $d \ge 2$ and $B(W,C) = \emptyset$, then $\widetilde{C}_\alpha$ is a $\Sigma^k\Pi\Sigma\Pi^{d-1}$ identity;

- [(ii-b)] if $d \ge 2$ and $\psdist_d(F,W) < s_0$ ($s_0 \ge 1$) for all $F \in \cI(C) \cap R_d$, then every degree-$d$ irreducible factor $F'$ of $\widetilde{C}_\alpha$ satisfies $s_{R'_\alpha}(F') < s_0$.

- [(iii)] *(Span lifting.)* In either (i) or (ii), if $\dim\Span\cI(\widetilde{C}_\alpha) \le D'$ for general $\alpha \in \K^{\dim W}$, then $\dim\Span\cI(C) \le \binom{\dim W + d}{d}\binom{D'+d+1}{d}$.

**Proof.** 
The strength of $U'$ is~(I2). Restrict $\alpha$ to the nonempty Zariski-open subset of $\K^{\dim W}$ where (I3)(a) holds for every $F \in \cI(C)$, for every proper nonempty sub-sum $\sum_{l\in J} T_l$, and (in~(i)) for $A_i + A_j$ where $T_i = G_{ij} A_i$, $T_j = G_{ij} A_j$, $G_{ij} = \gcd_R(T_i,T_j)$ (here $A_i, A_j \in \K[W]_{D_0}$ and $A_i + A_j \neq 0$ by minimality as $k \ge 3$); (I3)(d) holds for every $F \in (\cI(C) \cap R_d)\setminus(W)R$; and (I4) holds for every non-associate pair in $\cI(C)$. Every gate of $\varphi(C)$ (or of the merged circuit in~(i), since $\varphi(A_i+A_j) = c(\alpha)y^{D_0} \neq 0$) is a nonzero product of forms of degree at most $d$, and no proper nonempty sub-sum vanishes (each being $\varphi(\sum_{l\in J} T_l)$ with $\emptyset \subsetneq J \subsetneq [k]$). If an irreducible $Q \not\sim y$ divided every gate of $\varphi(C)$ (or of the merged circuit), it would divide $\varphi(F_l)$ for some irreducible $F_l \mid T_l$ (with $F_l \mid G_{ij}$ for the merged gate), and (I4) with primality of $y$ in~(I3)(c) would make all $F_l$ associate, contradicting simplicity of $C$. Hence $\simc$ divides only by a scalar times a power of $y$, giving a simple minimal identity by Lemma~(lem:gcd-transfer)(a).

In~(ii-a), each $F \in \cI(C) \cap R_d$ either lies in $(W)R$ (so $y \mid \varphi(F)$ and its cofactor has degree $d-1$) or is absolutely reducible over $W$ (so $\varphi(F)$ factors into forms of degree $\le d-1$ by~(I3)(d)). In~(ii-b), any $F' \in \cI(\widetilde{C}_\alpha) \cap (R'_\alpha)_d$ divides $\varphi(F)$ for some $F \in \cI(C) \cap R_d$ ($F' \not\sim y$ since $d \ge 2$), so $F' \sim \varphi(F)$ and $F \notin \K[W]_d$ (else $\varphi(F) = c_F(\alpha)y^d$ splits); writing $F - Q = \sum_{u=1}^{s_0-1} A_u B_u$ ($Q \in \K[W]_d$, $1 \le \deg A_u, \deg B_u < d$) yields $\varphi(F) = y\cdot (c_Q(\alpha)y^{d-1}) + \sum_{u=1}^{s_0-1} \varphi(A_u)\varphi(B_u)$, a collapse of length at most $s_0$ in $R'_\alpha$, so $s_{R'_\alpha}(F') < s_0$. For~(iii), every $Q \in \cI(C)$ either maps into $\K y^{\deg Q}$ (in~(i) when $Q \in T_i \triangle T_j$) or divides a gate whose image in $\widetilde{C}_\alpha$ absorbs every irreducible factor of $\varphi(Q)$ not associate to $y$; hence every $\varphi(Q)$ is a polynomial of degree at most $d$ in a basis of $\Span\cI(\widetilde{C}_\alpha) + \K y$ (dimension at most $D'+1$), giving $\dim\Span\varphi(\cI(C)) \le \binom{D'+d+1}{d}$, and Lemma~(lem:eval-lifting)(i) concludes.

**Lemma (Surviving minimal sub-circuit).** 
Let $C = \sum_{l=1}^k T_l = 0$ be a simple minimal homogeneous $\Sigma^k\Pi\Sigma\Pi^d$ identity in $R$ and let $\Phi\colon R \to \overline{R}$ be a graded homomorphism into a positively graded UFD $\overline{R}$ with $\overline{R}_0 = \K$. Suppose some gate has $\Phi(T_l) = 0$, some gate has $\Phi(T_l) \neq 0$, and every surviving pair $i < j$ ($\Phi(T_i),\Phi(T_j) \neq 0$) satisfies $\dim\Span(\Phi(T_i) \triangle \Phi(T_j)) > D$ ($D \ge 0$). Then $k \ge 4$, and some subset $J$ of surviving gates with $3 \le |J| \le k-1$ defines a simple minimal homogeneous $\Sigma^{|J|}\Pi\Sigma\Pi^d$ identity $\simc(\sum_{l\in J} \Phi(T_l)) = 0$ in $\overline{R}$ whose factor span has dimension strictly greater than $D$.

**Proof.** 
The surviving images $\Phi(T_l)$ are nonzero homogeneous products of forms of degree at most $d$ summing to $0$; choose a minimal nonempty vanishing subset $J$ of survivors. Then $|J| \neq 1$ (since $\Phi(T_l) \neq 0$), $|J| \neq 2$ (else $\Phi(T_a) = -\Phi(T_b)$ gives $\Phi(T_a)\triangle\Phi(T_b) = \emptyset$, contradicting $> D \ge 0$), and $|J| \le k-1$ (as some gate is killed), forcing $3 \le |J| \le k-1$ and $k \ge 4$. Lemma~(lem:gcd-transfer)(a)--(b) concludes.

## The outer reduction for all $d \ge 1$ and $k \ge 3$

Fix $d \ge 1$, $k \ge 3$, and $e \ge d$, assume $\cT(r,d)$ for $2 \le r \le k-1$, and put
\[
  \mu^* = \max\Bigl(\max_{2 \le r \le k-1} \mu_{r,d,e},\; B^\sharp\Bigr), \qquad \xi^* = \max_{2 \le r \le k-1} \xi_{r,d,e}
\]
(at $k=3$, $\mu^* = B^\sharp$ and $\xi^* = 0$). For $\delta \in \N^e$ define
\begin{align*}
  a(\delta) &= \xi^*(\delta + e_d) + 1, & b(\delta) &= k^2(a(\delta) + 1), & M(\delta) &= \mu^*_d(\delta + e_d) + 2,\\
  s^*(\delta) &= 3^{b(\delta)} M(\delta), & g(\delta) &= \tbinom{k}{2}a(\delta) + 4^{b(\delta)+1} + b(\delta)^3 + 24.
\end{align*}

The idea of the outer reduction is to extract a small ``priority core'' $V^{\mathrm{core}}$ greedily in decreasing degree from each pairwise symmetric difference $T_i \triangle T_j$: either some pair already has small rank (allowing a gate merge), or the strong degree-$d$ factors outside $V^{\mathrm{core}}$ contain a far isolated $b$-tuple (supplying a single factor $H$ whose quotient $R/(H)$ keeps all surviving pairwise ranks above $\xi^*$, contradicting $\cT(|J|,d)$), or else Proposition~(prop:strong-span) covers every degree-$d$ factor within pseudo-distance $s^*$ of a bounded-dimensional space $V$, reducing to $\BS(k,d)$ (and immediately closing $d=1$).

**Theorem (Priority-core and strong-span dichotomy).** 
Let $U \subseteq S_{\le e}$ be $(\mu^* \circ t_1)$-strong and let $C = \sum_{i=1}^k T_i = 0$ be a simple minimal homogeneous $\Sigma^k\Pi\Sigma\Pi^d$ identity in $R = S/(U)$; write $a, b, M, s^*, g$ for their values at $\delta_U$. Then at least one of the following holds:

- $\dim\Span(T_i \triangle T_j) \le k^2 a$ for some $1 \le i < j \le k$;

- there exists $H \in \cI(C) \cap R_d$ with $\K H$ $\mu^*$-lifted strong over $U$ such that, in the CM UFD $\overline{R} = R/(H)$, $\dim\Span(\overline{T}_i \triangle \overline{T}_j) \ge a$ for every pair $i < j$ with $H \nmid T_i$ and $H \nmid T_j$;

- there exists a graded $V \subseteq R_{\le d}$ spanned by forms of $\cI(C)$ with $\dim V \le g$ such that $\psdist_d(F,V) < s^*$ for all $F \in \cI(C) \cap R_d$ (when $d=1$, $\cI(C) \subseteq V_1$).

**Proof.** 
Here $a \ge 1$, $b \ge 18$, $M \ge 3$, and $\smin_S(U_i) \ge \mu^*_i(\delta_U + e_d)$ for all $i \in [e]$.

We first construct a decreasing-degree priority core. For each pair $i < j$ in turn, greedily choose $a$ forms $G^{ij}_1,\dots,G^{ij}_a \in T_i \triangle T_j$ linearly independent of all previously chosen forms, always selecting the largest available degree. If some pair cannot complete its $a$ choices, then $\dim\Span(T_i \triangle T_j) < \binom{k}{2}a \le k^2 a$, giving outcome~(1). Otherwise their span $V^{\mathrm{core}} \subseteq R_{\le d}$ ($\dim V^{\mathrm{core}} = \binom{k}{2}a$) satisfies the *priority property*: if $\deg G^{ij}_r < d$ for some $r$, then $(T_i \triangle T_j) \cap R_d \subseteq V^{\mathrm{core}}_d$.

Next isolate the strong degree-$d$ factors outside $\K[V^{\mathrm{core}}]_d$ by setting
\[
  \cB_d = \bigl\{Q \in (\cI(C) \cap R_d)\setminus \K[V^{\mathrm{core}}]_d : \K Q \text{ is }\mu^*\text{-lifted strong over } U\bigr\}.
\]
Any $P \in (\cI(C) \cap R_d)\setminus(\cB_d \cup \K[V^{\mathrm{core}}]_d)$ fails $\mu^*$-lifted strength in degree $d$ (all other degrees are guarded by $U$), so some lift $\widetilde{P}$ and $u \in U_d$ satisfy $s_R(P) \le s_S(u + \widetilde{P}) < \mu^*_d(\delta_U + e_d)$ (forcing $d \ge 2$), whence $\psdist_d(P, V^{\mathrm{core}}) \le s_R(P) + 1 < M$ by~(P3).

Let $\cB'_d \subset \PP(R_d/\K[V^{\mathrm{core}}]_d)$ be the projective image of $\cB_d$. Suppose first that $\cB'_d$ is not a $(1,M,b)$-strong span configuration over $V^{\mathrm{core}}$. By Proposition~(prop:strong-span)(a), there exist preimages $\cH = \{H_1,\dots,H_b\} \subseteq \cB_d$ of an $M$-far isolated $b$-tuple, which therefore satisfy:

- [(W1)] for each $H \in \cH$, $\overline{R} = R/(H) \cong S/(U + \K\widetilde{H})$ is a positively graded CM UFD with $(H)_{<d} = 0$ and $(H)_d = \K H$, so $\overline{Q} \neq 0$ for every $Q \in \cI(C)$ non-associate to $H$;

- [(W2)] $\psdist_d(H^*, V^{\mathrm{core}}) \ge M$ for every $0 \neq H^* \in \Span(\cH)$ (in particular $H_1,\dots,H_b$ are linearly independent modulo $\K[V^{\mathrm{core}}]_d$);

- [(W3)] every $F \in \cB_d \cap (\Span(\cH) + \K[V^{\mathrm{core}}]_d)$ lies in $\K H_r + \K[V^{\mathrm{core}}]_d$ for some $r \in [b]$.

For $H \in \cH$ and a pair $i < j$ with $H \nmid T_i T_j$ (writing $G_r = G^{ij}_r$), call $H$ *core-preserving* if $\Span\{G_r, H\} \cap (T_i \triangle T_j) \subseteq \K G_r$ for all $r \in [a]$, and *core-collapsing* otherwise (yielding some $G_r$ of degree $d$ and $F = \alpha' G_r + \alpha'' H \in (T_i \triangle T_j) \cap R_d$ with $\alpha',\alpha'' \in \K^*$, since $H \notin T_i \triangle T_j$).

If $H$ is core-preserving for $(i,j)$, then $\overline{G}_1,\dots,\overline{G}_a$ are linearly independent in $\overline{R} = R/(H)$ (by $(H)_{<d} = 0$ and~(W2)) and irreducible (a nontrivial factorization lifts to $G_r = AB + \alpha H$ with $\alpha \neq 0$ and $\deg G_r = d$, giving $\psdist_d(H, V^{\mathrm{core}}) \le s_R(AB) + 1 \le 1 < M$, contradicting~(W2)). Moreover, if $\overline{G}_r \mid \overline{F}$ for some $F \in (T_i \triangle T_j)\setminus\{G_r\}$, then $1 \le \deg G_r \le \deg F \le d$ and $F \in (G_r, H)$: for $\deg F < d$ this gives $G_r \mid F$, impossible; for $\deg G_r < d = \deg F$, we get $F = G_r P + \alpha H$ ($\alpha \neq 0$) with $F \in V^{\mathrm{core}}_d$ by the priority property, giving $\psdist_d(H, V^{\mathrm{core}}) \le 1 < M$; and for $\deg G_r = \deg F = d$, $F \in \Span\{G_r, H\}$ violates core-preservation. Lemma~(lem:gcd-transfer)(c) places $\overline{G}_1,\dots,\overline{G}_a$ inside $\overline{T}_i \triangle \overline{T}_j$, giving rank at least $a$.

If instead $c$ distinct elements $H_{s_1},\dots,H_{s_c} \in \cH\setminus\{H\}$ with $H_{s_u} \nmid T_i T_j$ are core-collapsing for $(i,j)$, pick $F_u = \alpha'_u G_{r_u} + \alpha''_u H_{s_u} \in (T_i \triangle T_j) \cap R_d$ ($\alpha'_u, \alpha''_u \in \K^*$). By~(P1) and~(W2), $\psdist_d(F_u, V^{\mathrm{core}}) \ge M$, so $F_u \in \cB_d$. In $\overline{R} = R/(H)$, the images $\overline{F}_1,\dots,\overline{F}_c$ are linearly independent (by~(W2), as $H_{s_1},\dots,H_{s_c},H$ are distinct in $\cH$) and irreducible (writing $F_u = AB + \beta H$ with $\beta \neq 0$ gives $\psdist_d(H - \beta^{-1}\alpha''_u H_{s_u}, V^{\mathrm{core}}) \le 1 < M$). If $\overline{F}_u \mid \overline{Q}$ for some $Q \in (T_i \triangle T_j)\setminus\{F_u\}$, then $\deg Q = d$ and $Q = c' F_u + \gamma H$ ($c',\gamma \in \K^*$), so $Q \equiv c'\alpha''_u H_{s_u} + \gamma H \pmod{\K[V^{\mathrm{core}}]_d}$ lies in $\cB_d$ by~(W2) and the pseudo-distance bound on $\cI(C)\cap R_d \setminus \cB_d$, violating~(W3) and~(W2). Lemma~(lem:gcd-transfer)(c) places $\overline{F}_1,\dots,\overline{F}_c$ in $\overline{T}_i \triangle \overline{T}_j$, giving rank at least $c$.

Now put $\cH^{i,j} = \{H \in \cH : H \nmid T_i T_j,\; H \text{ core-collapsing for } (i,j)\}$ and $\cH^{\mathrm{bad}} = \bigcup_{|\cH^{i,j}| \le a} \cH^{i,j}$. Since $|\cH^{\mathrm{bad}}| \le \binom{k}{2}a < b$, there exists $H \in \cH\setminus\cH^{\mathrm{bad}}$, and for every pair $i < j$ with $H \nmid T_i T_j$, either $H$ is core-preserving or $c = |\cH^{i,j}| - 1 \ge a$, giving outcome~(2).

Finally, if $\cB'_d$ is a $(1,M,b)$-strong span configuration over $V^{\mathrm{core}}$, Proposition~(prop:strong-span)(b) yields $H' \subseteq \cB_d$ ($|H'| \le 4^{b+1} + b^3 + 24$) such that $V = V^{\mathrm{core}} + \Span(H')$ ($\dim V \le g$) satisfies $\psdist_d(F,V) < 3^b M = s^*$ on $\cB_d$, while~(P3) gives $\psdist_d(P,V) < M \le s^*$ on $(\cI(C)\cap R_d)\setminus\cB_d$. At $d=1$, $\psdist_1 < \infty$ forces $\cI(C) \subseteq V_1$, yielding outcome~(3).

**Theorem (Outer reduction).** 
Let $d \ge 1$, $k \ge 3$, and $e \ge d$. Assume $\cT(r,d)$ for $2 \le r \le k-1$ and, if $d \ge 2$, $\BS(k,d)$. Then $\cT(k,d)$ holds at $(k,d,e)$.

**Proof.** 
Apply Lemma~(lem:pointwise) at a fixed $\delta = \delta_U$, writing $a, b, M, s^*, g$ for their values at $\delta$. Set $\kappa_1 = k^2 a\, \mathbf{1}_{\le d}$, $C_1 = C_{\mu^*,\kappa_1}(\delta)$, $n_1 = \|C_1\|_1$, and $x_1 = \binom{n_1+d}{d}\binom{\xi^*(\delta+C_1)+d+1}{d}$. If $d=1$, put $x_3 = g$; if $d \ge 2$, put $s_0 = s^*(\delta)$, $\Lambda = \max(\mu^{\mathrm{bs}}_{k,d,e,s_0}, B^\sharp)$ (ascending), $\kappa_3 = g\,\mathbf{1}_{\le d}$, $C_3 = C_{\Lambda,\kappa_3}(\delta)$, $n_3 = \|C_3\|_1$, and $x_3 = \binom{n_3+d}{d}\binom{\xi^{\mathrm{bs}}_{k,d,e,s_0}(\delta+C_3)+d+1}{d}$. Require $\smin_S(U_i) \ge m(\delta)_i = \max((\mu^*\circ t_1)(\delta), h_{\mu^*,\kappa_1}(\delta), h_{\Lambda,\kappa_3}(\delta))_i$ (omitting the third term when $d=1$) and set $x(\delta) = \max(x_1, x_3)$.

Theorem~(thm:dichotomy) yields three cases. Under outcome~(1), let $W \subseteq R_{\le d}$ be a $\mu^*$-hull of $\Span(T_i \triangle T_j)$ over $0$ ($\delta_W \le C_1$, $\dim W \le n_1$); Lemma~(lem:gen-quot-red)(i), $\cT(k-1,d)$ with $D' = \xi^*(\delta+C_1)$, and Lemma~(lem:gen-quot-red)(iii) give $\dim\Span\cI(C) \le x_1$. Under outcome~(2), apply Lemma~(lem:surviving-sub) to $R \to R/(H) \cong S/(U + \K\widetilde{H})$ with $D = a - 1 \ge \xi^*(\delta + e_d)$ (since $H \in \cI(C)$ kills at least one gate and simplicity keeps at least one gate nonzero); this yields $3 \le |J| \le k-1$ ($k \ge 4$) and a simple minimal $\Sigma^{|J|}\Pi\Sigma\Pi^d$ identity in the $\mu_{|J|,d,e}$-strong ring $R/(H)$ whose factor span exceeds $\xi_{|J|,d,e}(\delta + e_d)$, contradicting $\cT(|J|,d)$. Under outcome~(3), if $d=1$ then $\dim\Span\cI(C) \le \dim V \le g = x_3$; if $d \ge 2$, take a $\Lambda$-hull $W \subseteq R_{\le d}$ of $V$ over $0$ ($\delta_W \le C_3$, $\dim W \le n_3$), so $\psdist_d(F,W) < s_0$ on $\cI(C) \cap R_d$ by~(P3), and Lemma~(lem:gen-quot-red)(ii-b), $\BS(k,d)$ at the fixed number $s_0 = s^*(\delta)$ ($D' = \xi^{\mathrm{bs}}_{k,d,e,s_0}(\delta+C_3)$), and Lemma~(lem:gen-quot-red)(iii) give $\dim\Span\cI(C) \le x_3$.

## Peeling, the Jacobian bound, and construction of the frozen output

Throughout Sections~5--7, fix integers $d \ge 2$, $k \ge 3$, $e \ge d$, and $s_0 \ge 1$, assume $\cT(r,d)$ for $2 \le r \le k-1$ and $\cT(k,d-1)$, let $\mu^*$ and $\xi^*$ be as in Section~4, fix a $B$-strong graded $U \subseteq S_{\le e}$ of dimension vector $\delta_U$, set $R = S/(U)$, and fix a simple minimal homogeneous $\Sigma^k\Pi\Sigma\Pi^d$ identity $C = \sum_{i=1}^k T_i = 0$ in $R$ such that $s_R(F) < s_0$ for all $F \in \cI(C) \cap R_d$. For graded $X \subseteq R_{\le d-1}$ we write $\tau(X) = (\dim X_{d-1},\dots,\dim X_1) \in \N^{d-1}$.

### Prime-height peeling, the disjoint-block Jacobian bound, and the spaces $W(F)$

When we take a targeted quotient modulo a bounded-dimensional space $W$, we must ensure that a long chain of progressively independent forms cannot collapse into the ideal $(W)R$. Krull's height theorem combined with flatness of $R$ over $\K[Y_M]$ gives an exact linear-dimension lower bound with zero dependence on degrees.

**Proposition (Prime-height peeling).** 
Let $Y_0 \subseteq Y_1 \subseteq \dots \subseteq Y_M \subseteq R_{\le d-1}$ be graded subspaces with $Y_M$ $B$-lifted strong over $U$, let $G_u \in \K[Y_u]_d \setminus (Y_{u-1})R$ ($u \in [M]$), and let $W \subseteq R_{\le e}$ be graded. Then for every $J \subseteq [M]$ and every $\alpha \in \K^{\dim W}$,
\[
  \dim\Span\{\varphi_{W,\alpha}(G_u) : u \in J\} \ge \dim\Span\{G_u \bmod (W) : u \in J\} \ge |J| - \dim W.
\]
In particular, at most $\dim W$ indices $u \in [M]$ satisfy $G_u \in (W)R$.

**Proof.** 
Choose graded complements $Y_u = Y_{u-1} \oplus E_u$ and a homogeneous basis of $Y_M$ adapted to $Y_0, E_1,\dots,E_M$. By Lemma~(lem:freeness)(1), $A_u = \K[Y_u]$ is a polynomial ring over $A_{u-1}$ in the basis of $E_u$, and $R$ is free (hence flat) over $A = A_M$, so Going-Down holds for $A \subseteq R$~\cite[Theorem~9.5]{Mat89} and $\htid(\mathfrak{P} \cap A) \le \htid(\mathfrak{P})$ for every prime $\mathfrak{P} \subset R$.

Let $\mathfrak{P}$ be a minimal prime of $R$ over the proper homogeneous ideal $(W)R$. By Krull's height theorem~\cite[Theorem~13.5]{Mat89}, $\htid(\mathfrak{P}) \le \dim W$. Moreover, $\mathfrak{P}$ is homogeneous: the ideal $\mathfrak{P}^* \subseteq \mathfrak{P}$ generated by all homogeneous elements of $\mathfrak{P}$ contains $(W)R$ and is prime (if $f, g \in R\setminus\mathfrak{P}^*$ have highest-degree homogeneous components $f_a, g_b \notin \mathfrak{P}$, then $(fg)_{a+b} \equiv f_a g_b \not\equiv 0 \pmod{\mathfrak{P}}$), forcing $\mathfrak{P} = \mathfrak{P}^*$. Put $\mathfrak{p}_u = \mathfrak{P} \cap A_u \subseteq (Y_u)A_u$. Then $\htid(\mathfrak{p}_M) \le \dim W$, and because $A_u$ is a polynomial ring over $A_{u-1}$, $\htid(\mathfrak{p}_u) \ge \htid(\mathfrak{p}_{u-1}A_u) = \htid(\mathfrak{p}_{u-1})$~\cite[Theorem~15.1]{Mat89}, with strict inequality whenever $\mathfrak{p}_{u-1}A_u \subsetneq \mathfrak{p}_u$.

For $u' < u$, $G_{u'} \in (A_{u'})_d \subseteq (Y_{u-1})A_u$ while $G_u \notin (Y_{u-1})R$, so $G_1,\dots,G_M$ are linearly independent. Let $K = \Span\{G_u : u \in J\} \cap (W)R$ and choose a basis $F_t = G_{v_t} + \sum_{u\in J,\, u < v_t} c_{t,u} G_u$ ($t \in [r]$, $r = \dim K$) with $v_1 < \dots < v_r$. Each $F_t$ lies in $A_{v_t} \cap (W)R \subseteq \mathfrak{p}_{v_t}$, while $F_t \equiv G_{v_t} \not\equiv 0 \pmod{(Y_{v_t-1})R}$ shows $F_t \notin \mathfrak{p}_{v_t-1}A_{v_t} \subseteq (Y_{v_t-1})A_{v_t}$. Thus $\mathfrak{p}_{v_t-1}A_{v_t} \subsetneq \mathfrak{p}_{v_t}$ for all $t \in [r]$, giving $r \le \htid(\mathfrak{p}_M) \le \dim W$ and $\dim\Span\{G_u \bmod (W) : u \in J\} = |J| - r \ge |J| - \dim W$. Setting $y \mapsto 0$ induces $R[y]/I_{W,\alpha} \twoheadrightarrow R/(W)$ sending $\varphi_{W,\alpha}(G_u) \mapsto G_u \bmod (W)$, proving the first inequality; taking $J = \{u : G_u \in (W)R\}$ gives the last assertion.

Our second tool bounds how many independent variable blocks can be combined linearly inside an $s_0$-collapse: in a sufficiently strong quotient ring, a sum of more than $2s_0$ nonzero degree-$d$ forms on pairwise disjoint lifted-strong blocks cannot have an $s_0$-collapse.

**Lemma (Disjoint-block Jacobian bound).** 
Set $\eta_{\mathrm{jac}} = \max(3, 2s_0)$ and $B_{\mathrm{base},i}(\delta) = A(\eta_{\mathrm{jac}}, i) + 3(\|\delta\|_1 - 1)$ ($1 \le i \le e$; $B_{\mathrm{base},i}(\mathbf{0}) = A(\eta_{\mathrm{jac}}, i)$). Suppose $Y^* \oplus X_1 \oplus \dots \oplus X_m \subseteq R_{\le d-1}$ is $B_{\mathrm{base}}$-lifted strong over $U$, let $\overline{R} = R/(Y^*)$, and let $\overline{X}_r$ be the image of $X_r$ in $\overline{R}$. For any nonzero forms $f_r \in \K[\overline{X}_r]_d \setminus\{0\}$ ($1 \le r \le m$), if $m > 2s_0$, then $\overline{Q} = \sum_{r=1}^m f_r$ has no $s_0$-collapse in $\overline{R}$.

**Proof.** 
Let $y^*$ and $x^{(r)}$ be homogeneous bases of $Y^*$ and $X_r$, and write $x = (x^{(1)},\dots,x^{(m)})$. By Lemma~(lem:freeness)(1) ($B_{\mathrm{base}} \ge B$), $R = \bigoplus_\iota \K[y^*,x]\, e_\iota$ ($e_0 = 1$), so reducing modulo $(y^*)$ yields $\overline{R} = \bigoplus_\iota \K[\bar{x}]\, \bar{e}_\iota$: the images $\bar{x}$ are algebraically independent, $A^* = \K[\bar{x}] = \bigotimes_{r=1}^m \K[\bar{x}^{(r)}]$ is a polynomial ring, and $\overline{R}$ is free (hence flat) over $A^*$. Let $\tilde{y}^*, \tilde{x} \subset S$ be homogeneous lifts spanning $\widetilde{Y}^* \oplus \widetilde{X}$, and let $g = (g_1,\dots,g_t)$ be a homogeneous basis of $U' = U \oplus \widetilde{Y}^*$, so $\overline{R} = S/(g)$. By hypothesis, $P = U' \oplus \widetilde{X}$ satisfies $\smin_S(P_i) \ge A(\eta_{\mathrm{jac}}, i) + 3(\|\delta_P\|_1 - 1)$ for all $i \in [e]$. By~(I1) with $\eta = \eta_{\mathrm{jac}} \ge 3$, $(g,\tilde{x})$ is an $\cR_{\eta_{\mathrm{jac}}}$-sequence in $S$, $X = \Spec\overline{R} = V(g) \subseteq \A^N$ is an irreducible CM variety, and $X_0 = V(g,\tilde{x})$ is a complete intersection of dimension $\dim X - |x|$ regular in codimension $\eta_{\mathrm{jac}}$.

Let $\Sigma = \{p \in X : \rank J(\tilde{x},g)(p) < |x| + t\}$. By the Jacobian criterion~\cite[Corollary~16.20]{Eis95}, $\Sigma \cap V(\tilde{x})$ is the singular locus of $X_0$, hence has codimension at least $\eta_{\mathrm{jac}} + 1$ in $X_0$ (and is empty if $\dim X_0 \le \eta_{\mathrm{jac}}$). Because $\Sigma$ is a closed cone in $X$, every irreducible component $\Sigma_0$ of $\Sigma$ contains $0 \in V(\tilde{x})$, so $\Sigma_0 \cap V(\tilde{x})$ is nonempty and Krull's height theorem gives
\[
  \dim\Sigma_0 - |x| \le \dim(\Sigma_0 \cap V(\tilde{x})) \le \dim X_0 - \eta_{\mathrm{jac}} - 1 = \dim X - |x| - \eta_{\mathrm{jac}} - 1,
\]
whence $\codim_X \Sigma_0 \ge \eta_{\mathrm{jac}} + 1 \ge 2s_0 + 1$ for every component $\Sigma_0$ of $\Sigma$ (vacuously if $\Sigma = \emptyset$).

Suppose for contradiction that $\overline{Q} = \sum_{u=1}^{s'} A_u B_u$ in $\overline{R}$ ($s' \le s_0$, forms $A_u, B_u$ of degrees in $[1,d-1]$). Any irreducible component $Z_0 \subseteq X$ (prime $\mathfrak{q}_0 \subset \overline{R}$) of the cone $V(A_1,B_1,\dots,A_{s'},B_{s'})$ has $\codim_X Z_0 = \htid(\mathfrak{q}_0) \le 2s' \le 2s_0$, so $Z_0 \setminus \Sigma$ is dense in $Z_0$. Differentiating a lift $\sum_{r=1}^m f_r(\tilde{x}^{(r)}) = \sum_{u=1}^{s'} \widetilde{A}_u \widetilde{B}_u + \sum_{j=1}^t g_j h_j$ at $p \in Z_0\setminus\Sigma$ (where $\widetilde{A}_u, \widetilde{B}_u, g_j$ vanish and the gradients of $\tilde{x}, g$ are linearly independent) forces all partial derivatives $\partial_{x^{(r)}_a} f_r$ to vanish on $Z_0\setminus\Sigma$, hence on $Z_0$, placing $J_f = (\partial_{x^{(r)}_a} f_r)_{r,a} \subseteq \mathfrak{q}_0 \cap A^*$. By the weighted Euler identity $d\cdot f_r = \sum_a (\deg x^{(r)}_a) x^{(r)}_a \partial_{x^{(r)}_a} f_r$ in characteristic zero, each block ideal $J_r = (\partial_{x^{(r)}_a} f_r)_a \subseteq \K[\bar{x}^{(r)}]$ is nonzero and proper (its generators have degree $d - \deg x^{(r)}_a \ge 1$). Disjointness of the blocks therefore gives $\htid_{A^*}(J_f) \ge m$, and Going-Down~\cite[Theorem~9.5]{Mat89} yields $m \le \htid(\mathfrak{q}_0 \cap A^*) \le \htid(\mathfrak{q}_0) \le 2s_0$, contradicting $m > 2s_0$.

Because every degree-$d$ factor $F$ has strength $< s_0$, its collapse factors fit inside a uniformly bounded $\mu^*$-lifted-strong space $W(F) \subseteq R_{\le d-1}$, over which targeted quotients stay $\mu^*$-strong.

**Lemma (Targeted quotient spaces $W(F)$).** 
Set $\kappa_0 = 2s_0\mathbf{1}_{<d}$, $\delta^{\max}_W = C_{\mu^*,\kappa_0}(\delta_U)$, and $D_W = \|\delta^{\max}_W\|_1$, and assume $\smin_S(U_i) \ge h_{\mu^*,\kappa_0}(\delta_U)_i$ for all $i \in [e]$. For each $F \in \cI(C) \cap R_d$, choose an $s_0$-collapse $F = \sum_{u=1}^{s_0} A_u B_u$, set $\collapse(F) = \{A_1,B_1,\dots,A_{s_0},B_{s_0}\}\setminus\{0\} \subseteq R_{\le d-1}$, and let $W(F)$ be a $\mu^*$-hull of $\collapse(F)$ over $0$ (Corollary~(cor:hulls-chains)(a)). Then $W(F) \subseteq R_{\le d-1}$ is $\mu^*$-lifted strong over $U$, $F \in \K[W(F)]_d$, $\delta_{W(F)} \le \delta^{\max}_W$, $\dim W(F) \le D_W$, and for every $\alpha \in \K^{\dim W(F)}$, $U + I_{\widetilde{W}(F),\alpha}$ is $\mu^*$-strong in $S[y]$ of dimension vector $\delta_U + \delta_{W(F)} \le \delta_U + \delta^{\max}_W$ (making $R[y]/I_{W(F),\alpha}$ a positively graded CM UFD).

**Proof.** 
Since $s_R(F) < s_0$, $\collapse(F)$ has degree profile at most $\kappa_0$; Corollary~(cor:hulls-chains)(a) ($V=0$, $G=\mu^*$, $r=d-1$) produces $W(F)$ with $F = \sum_u A_u B_u \in \K[W(F)]_d$, and~(I2) gives the remaining claim.

### Construction of the frozen output

We want a lifted-strong base $Y^* \subseteq R_{\le d-1}$ that either eliminates all absolutely irreducible degree-$d$ factors (allowing a direct degree drop to $d-1$) or simultaneously supports (i) long peeling chains for every active pair $(i,j)$ and (ii) $L$ mutually lifted-strong disjoint blocks $X_1,\dots,X_L$ carrying forms $H_r \in B(Y^*,C)$. Whenever extending the blocks fails, Lemma~(lem:regularization)(b)(4) strictly lowers the worst-case lexicographic block profile $\tau_{\max}(t)$ across all surviving factors, forcing termination in a bounded number of rounds.

#### Layer-1 parameters

Using only $(k,d,e,\delta_U,s_0)$, the fixed functions $B, B^\sharp, \mu^*, \xi^*, \mu_{k,d-1,e}, A(\cdot,\cdot), C_{G,\mu}, h_{G,\mu}$, and the explicit polynomials $\cC_1(d) = d(d^2-1)$ from~(I5) and $C_{\mathrm{IB}}(d) = \frac{1}{2}d(d+1)(d-2)$ from Theorem~(thm:db-nonprime), define in acyclic order:

- $\kappa_0 = 2s_0\mathbf{1}_{<d}$, $\delta^{\max}_W = C_{\mu^*,\kappa_0}(\delta_U)$, $D_W = \|\delta^{\max}_W\|_1$, and the spaces $W(F)$ of Lemma~(lem:WF);

- $D' = \max(1, \xi^*(\delta_U + \delta^{\max}_W))$ and $\mu^\dagger = \max(B^\sharp, h_{B,\, D'\mathbf{1}_{\le d}})$ (ascending);

- $N_{\mathrm{ideal}} = D_W$ (bounding $\dim W(F)$ in Proposition~(prop:peeling));

- $C_{\mathrm{surv}} = \binom{D'+d}{d} + 1$, $C_0 = C_{\mathrm{surv}} + 2N_{\mathrm{ideal}}$, $\lambda = C_0 + \cC_1(d)$, $\beta = \binom{k}{2}\max(C_0, C_{\mathrm{IB}}(d)) + 1$, and $L = \beta^{\lfloor \log_2(2s_0)\rfloor + 1}$;

- $\eta_{\mathrm{jac}} = \max(3,2s_0)$ and $B_{\mathrm{base}}$ as in Lemma~(lem:jacobian);

- $\mu^\dagger_2 = 2\mu^\dagger \circ t_{e_1}$ and $B^\sharp_2 = 2B^\sharp \circ t_{e_1}$ (both ascending, since $(2G\circ t_{e_1})(\delta) = 2G(\delta+e_1) \ge G(\delta) \ge B(\delta)$), and for $\delta \in \N^e$,
\begin{align*}
  d_E(\delta) &= \bigl\|C_{\mu^\dagger_2,\, D_W\mathbf{1}_{<d}}(\delta)\bigr\|_1, \qquad d_{W'}(\delta) = 1 + \|\delta\|_1 + d_E(\delta),\\
  \Gamma_{\mathrm{IB}}(\delta) &= \max\Bigl(h_{\mu^\dagger_2,\, D_W\mathbf{1}_{<d}}(\delta),\;\; h_{B^\sharp_2,\, \beta d_E(\delta)\mathbf{1}_{<d}}(\delta)\Bigr)
\end{align*}
(non-decreasing by Lemma~(lem:regularization)(a) and $\ge \mu^\dagger_2 \ge B$, hence ascending);

- $B_{\mathrm{out}} = \max(\mu_{k,d-1,e}, B^\sharp)$ and $B_0 = \max(B_{\mathrm{base}}, \Gamma_{\mathrm{IB}}, B_{\mathrm{out}})$ (ascending, $B_0 \ge B_{\mathrm{out}} \ge B^\sharp$);

- $B_{\mathrm{start}} = H_\lambda(B_0, \kappa_0)$ with intermediate levels $B_0^{[\lambda]} = B_0$, $B_0^{[u-1]} = h_{B_0^{[u]},\kappa_0}$ (Corollary~(cor:hulls-chains)(b)).

#### Recursive round bounds

Define $\bar{Y}_t, \bar{M}_t \in \N^e$ ($t \ge 0$) recursively from $\bar{Y}_0 = \mathbf{0}$ and $\bar{M}_0 = C_{B_0,\kappa_0}(\delta_U)$:

- $D_{t,0} = C_{B_{\mathrm{start}},\bar{Y}_t}(\delta_U)$ and $D_{t,u} = D_{t,u-1} + C_{B_0^{[u]},\kappa_0}(\delta_U + D_{t,u-1})$ ($1 \le u \le \lambda$);

- (strength ladder) $B^{(L)} = B_0$, and for $s = L-1,\dots,0$ set $m^{(s+1)}(\delta') = C_{B^{(s+1)},\bar{M}_t}(\delta')$ and $B^{(s)}(\delta') = h_{B^{(s+1)}, m^{(s+1)}(\delta')}(\delta')$; put $B^{(t)}_{Y^*} = B^{(0)}$;

- $n_t = D_{t,0} + \binom{k}{2} D_{t,\lambda}$ and $\bar{Y}^*_t = C_{B^{(t)}_{Y^*}, n_t}(\delta_U)$;

- $\bar{Z}_{t,0} = \bar{Y}^*_t$ and $\bar{Z}_{t,s+1} = \bar{Z}_{t,s} + m^{(s+1)}(\delta_U + \bar{Y}^*_t)$ ($0 \le s < L$);

- $\bar{Y}_{t+1} = \bar{Z}_{t,L-1}$ and $\bar{M}_{t+1} = \max_{0 \le s < L} C_{B^{(s+1)}, m^{(s+1)}(\delta_U + \bar{Z}_{t,s})}(\delta_U + \bar{Z}_{t,s})$.

By downward induction via Lemma~(lem:regularization)(a), every $m^{(s+1)}$ is non-decreasing and every $B^{(s)}$ is ascending, with $B^{(t)}_{Y^*} = B^{(0)} \ge \dots \ge B^{(L)} = B_0$, and $m^{(1)}(\delta') \ge \bar{M}_t$ gives $B^{(t)}_{Y^*} \ge h_{B^{(1)},\bar{M}_t}$. All of these bounds depend only on $(k,d,e,\delta_U,s_0)$ and not on the run.

#### Round invariant and procedure

At the start of round $t \ge 0$, we hold a $B_0$-lifted-strong graded subspace $Y^{(t)} \subseteq R_{\le d-1}$ with $\delta_{Y^{(t)}} \le \bar{Y}_t$, and for every $F \in B(Y^{(t)},C)$ a graded $X^{(t)}_F \subseteq R_{\le d-1}$ with $\delta_{X^{(t)}_F} \le \bar{M}_t$, $Y^{(t)} \oplus X^{(t)}_F$ $B_0$-lifted strong over $U$, and $F \in \K[Y^{(t)} \oplus X^{(t)}_F]_d$. Put $\tau_{\max}(t) = \max^{\mathrm{lex}}_{F \in B(Y^{(t)},C)} \tau(X^{(t)}_F) \in \N^{d-1}$ ($\mathbf{0}$ if $B(Y^{(t)},C) = \emptyset$). Since $F \in B(Y^{(t)},C)$ implies $F \notin (Y^{(t)})R$ and hence $X^{(t)}_F \neq 0$, we have $\tau_{\max}(t) = \mathbf{0} \iff B(Y^{(t)},C) = \emptyset$, and $\tau_{\max}(t) \le (\bar{M}_{t,d-1},\dots,\bar{M}_{t,1})$.

At $t = 0$, set $Y^{(0)} = 0$ ($B_0$-lifted strong whenever $\smin_S(U_i) \ge h_{B_0,\kappa_0}(\delta_U)_i$). Here $B(0,C) = \cI(C) \cap R_d$, because in a $B$-hull $X$ of $F \in \cI(C) \cap R_d$ over $0$ (basis $x$), $F$ is irreducible in $R$ and hence in $\K[x] = \overline{\Frac(\K[0])}[x]$. For each $F \in B(0,C)$, let $X^{(0)}_F$ be a $B_0$-hull of $\collapse(F)$ over $0$ ($\mu = \kappa_0$, $r = d-1$), giving $\delta_{X^{(0)}_F} \le \bar{M}_0$.

In round $t$, we execute three stages:

- [(R1)] *(Peeling chains.)* Let $\widehat{Y} \subseteq R_{\le d-1}$ be a $B_{\mathrm{start}}$-hull of $Y^{(t)}$ over $0$ ($\mu = \bar{Y}_t$, $r = d-1$; $\delta_{\widehat{Y}} \le D_{t,0}$). For each pair $i < j$ with $B_{ij}(\widehat{Y},C) \neq \emptyset$, set $Y_{ij,0} = \widehat{Y}$ and, for $u = 1,\dots,\lambda$, while some $G_{ij,u} \in B_{ij}(\widehat{Y},C)\setminus(Y_{ij,u-1})R$ exists, let $Y_{ij,u}$ be a $B_0^{[u]}$-hull of $\collapse(G_{ij,u})$ over $Y_{ij,u-1}$; denote by $Y^{\mathrm{fin}}_{ij}$ the final space built. By Corollary~(cor:hulls-chains)(b), each $Y_{ij,u} \subseteq R_{\le d-1}$ is $B_0$-lifted strong with $\delta_{Y_{ij,u}} \le D_{t,\lambda}$, and the $G_{ij,u} \in \K[Y_{ij,u}]_d \setminus (Y_{ij,u-1})R$ are pairwise non-associate. If the chain halts early at $u-1 < \lambda$, then $B_{ij}(\widehat{Y},C) \subseteq (Y_{ij,u-1})R$, so Lemma~(lem:abs-irred)(2) gives $B_{ij}(Y^{\mathrm{fin}}_{ij}, C) = \emptyset$.

- [(R2)] *(The space $Y^*$.)* Let $Y^* \subseteq R_{\le d-1}$ be a $B^{(t)}_{Y^*}$-hull of $\widehat{Y} + \sum_{(i,j)} Y^{\mathrm{fin}}_{ij}$ over $0$ ($\mu = n_t$, $r = d-1$; $\delta_{Y^*} \le \bar{Y}^*_t$). By Lemma~(lem:abs-irred)(2), $B(Y^*,C) \subseteq B(\widehat{Y},C) \subseteq B(Y^{(t)},C)$, every pair that had no chain or halted early satisfies $B_{ij}(Y^*,C) = \emptyset$, and every pair with $B_{ij}(Y^*,C) \neq \emptyset$ owns a full chain $\widehat{Y} = Y_{ij,0} \subseteq \dots \subseteq Y_{ij,\lambda}$ with $G_{ij,u} \in (T_i \triangle T_j) \cap \K[Y_{ij,u}]_d \cap \K[Y^*]_d \setminus (Y_{ij,u-1})R$. If $B(Y^*,C) = \emptyset$, terminate in *Branch~A* at $Y^*$.

- [(R3)] *(Disjoint blocks or restart.)* Now $B(Y^*,C) \neq \emptyset$. Put $Z_0 = Y^*$. For $s = 0,\dots,L-1$, inductively holding $Z_s$ $B^{(s)}$-lifted strong: for every $F \in B(Y^*,C)$, let $X^{\mathrm{c}(s+1)}_F$ be produced by Lemma~(lem:regularization)(b) for $(V,X,G,\mu) = (Y^*, X^{(t)}_F, B^{(s+1)}, \bar{M}_t)$ (valid as $B^{(t)}_{Y^*} \ge h_{B^{(1)},\bar{M}_t} \ge h_{B^{(s+1)},\bar{M}_t}$), so $Y^* \oplus X^{\mathrm{c}(s+1)}_F$ is $B^{(s+1)}$-lifted strong, $F \in \K[Y^* \oplus X^{\mathrm{c}(s+1)}_F]_d$, $\delta_{X^{\mathrm{c}(s+1)}_F} \le m^{(s+1)}(\delta_U + \delta_{Y^*})$, and $\tau(X^{\mathrm{c}(s+1)}_F) \le_{\mathrm{lex}} \tau(X^{(t)}_F)$. If some $H_{s+1} \in B(Y^*,C)$ has $Z_s + X^{\mathrm{c}(s+1)}_{H_{s+1}}$ direct and $B^{(s+1)}$-lifted strong (automatic at $s=0$), put $X_{s+1} = X^{\mathrm{c}(s+1)}_{H_{s+1}}$ and $Z_{s+1} = Z_s \oplus X_{s+1}$ ($\delta_{Z_{s+1}} \le \delta_{Z_s} + m^{(s+1)}(\delta_U + \bar{Y}^*_t)$). Otherwise ($1 \le s \le L-1$), *restart*: set $Y^{(t+1)} = Z_s$ ($\delta_{Z_s} \le \bar{Z}_{t,s} \le \bar{Y}_{t+1}$), and for each $F \in B(Z_s,C) \subseteq B(Y^*,C)$ let $X^{(t+1)}_F$ be produced by Lemma~(lem:regularization)(b) for $(Z_s, X^{\mathrm{c}(s+1)}_F, B^{(s+1)}, m^{(s+1)}(\delta_U + \delta_{Z_s}))$ (valid since $Z_s$ is $B^{(s)}$-lifted strong and $\delta_{X^{\mathrm{c}(s+1)}_F} \le m^{(s+1)}(\delta_U + \delta_{Y^*}) \le m^{(s+1)}(\delta_U + \delta_{Z_s})$). Then $\delta_{X^{(t+1)}_F} \le \bar{M}_{t+1}$, and because the equality condition of Lemma~(lem:regularization)(b)(4) failed for every $F \in B(Y^*,C)$, we obtain $\tau(X^{(t+1)}_F) <_{\mathrm{lex}} \tau(X^{\mathrm{c}(s+1)}_F) \le_{\mathrm{lex}} \tau_{\max}(t)$ for all $F \in B(Y^{(t+1)},C)$, hence $\tau_{\max}(t+1) <_{\mathrm{lex}} \tau_{\max}(t)$ (since $\tau_{\max}(t) \neq \mathbf{0}$), restoring the invariant at $t+1$.

Reaching $s = L$ terminates with the *frozen output* $(Y^*, \{G_{ij,u}\}, Z_L)$.

**Proposition (Termination and frozen output).** 
The set $\cW$ of finite sequences $(\omega_0,\dots,\omega_T)$ in $\N^{d-1}$ satisfying $\omega_t \le (\bar{M}_{t,d-1},\dots,\bar{M}_{t,1})$ and $\omega_{t+1} <_{\mathrm{lex}} \omega_t$ is finite. Let $T_{\max}$ be the maximum length of a sequence in $\cW$, and let $m^{\mathrm{alg}}(\delta_U, s_0) \in \N^e$ be the coordinatewise maximum of $B_{\mathrm{out}}(\delta_U)$, $h_{\mu^*,\kappa_0}(\delta_U)$, $h_{B_0,\kappa_0}(\delta_U)$, and, for $0 \le t \le T_{\max}$, $h_{B_{\mathrm{start}},\bar{Y}_t}(\delta_U)$ and $h_{B^{(t)}_{Y^*},n_t}(\delta_U)$. If $\smin_S(U_i) \ge m^{\mathrm{alg}}(\delta_U, s_0)_i$ for all $i \in [e]$, then every step is well defined and the procedure terminates in a round $t < T_{\max}$ either in Branch~A at a $B^{(t)}_{Y^*}$- (hence $B_0$-, $B_{\mathrm{out}}$-, $B^\sharp$-) lifted-strong $Y^* \subseteq R_{\le d-1}$ with $\delta_{Y^*} \le \bar{Y}^{*\max} = \max_{t \le T_{\max}} \bar{Y}^*_t$ and $B(Y^*,C) = \emptyset$, or with a frozen output satisfying:

- [(F1)] $Y^* \subseteq R_{\le d-1}$ is $B^{(t)}_{Y^*}$- (hence $B_0$-, $B_{\mathrm{out}}$-, $B^\sharp$-) lifted strong, $\delta_{Y^*} \le \bar{Y}^{*\max}$, and $B(Y^*,C) \neq \emptyset$;

- [(F2)] $Z_L = Y^* \oplus X_1 \oplus \dots \oplus X_L \subseteq R_{\le d-1}$ is $B_0$-lifted strong, $H_r \in \K[Y^* \oplus X_r]_d \cap B(Y^*,C)$ ($r \in [L]$), and $\delta_{Z_L} \le \bar{Z}^{\max} = \max_{t \le T_{\max}} \bar{Z}_{t,L}$;

- [(F3)] every pair $i < j$ with $B_{ij}(Y^*,C) \neq \emptyset$ owns a chain $\widehat{Y} = Y_{ij,0} \subseteq \dots \subseteq Y_{ij,\lambda} \subseteq R_{\le d-1}$ with $Y_{ij,\lambda}$ $B_0$-lifted strong and pairwise non-associate $G_{ij,u} \in (T_i \triangle T_j) \cap \K[Y_{ij,u}]_d \cap \K[Y^*]_d \setminus (Y_{ij,u-1})R$ ($u \in [\lambda]$);

- [(F4)] every $F \in \cI(C) \cap R_d$ has $W(F)$ as in Lemma~(lem:WF).

**Proof.** 
Ordered by extension, $\cW$ is a finitely branching tree without infinite branch ($<_{\mathrm{lex}}$ is a well-order), hence finite by K\"onig's lemma. Under $\smin_S(U_i) \ge m^{\mathrm{alg}}_i$, $U$ is $B$-strong, Lemma~(lem:WF) and the $t=0$ initialization are valid, and if rounds $0,\dots,t-1$ ended in restarts then $(\tau_{\max}(0),\dots,\tau_{\max}(t)) \in \cW$ forces $t + 1 \le T_{\max}$, so round $t$'s hulls $\widehat{Y}, Y^*$ are covered by $m^{\mathrm{alg}}$ and the procedure terminates in some round $t < T_{\max}$ in Branch~A or with (F1)--(F4).

In Sections~6--7 we abbreviate $\delta^{\max}_{\mathrm{blocks}} = \delta_U + \bar{Z}^{\max}$.

## Separated sums, anchors, targeted-quotient survival, and active pairs

Starting from the $L$ disjoint-block forms $H_1,\dots,H_L$ of a frozen output, we need $\beta$ anchors $(P_1,\dots,P_\beta)$ in $B(Y^*,C)$ on disjoint blocks such that no factor of $C$ lies in the linear span of two distinct anchors modulo $\K[Y^*]_d$. Two clean algebraic facts on disjoint blocks drive this extraction and the ensuing primality checks.

**Theorem (Separated-sum irreducibility).** 
Let $R_0 = S/(U_0)$ ($U_0 \subseteq S_{\le e}$ $B$-strong), $V \subseteq (R_0)_{\le d}$ $B^\sharp$-lifted strong over $U_0$, $G \in (R_0)_d \setminus (V)$ absolutely irreducible over $V$, and $F \in (R_0)_d \setminus \K[V]$ any degree-$d$ form. If $X_G, X_F \subseteq (R_0)_{\le e}$ are graded with $G \in \K[V \oplus X_G]$, $F \in \K[V \oplus X_F]$, and $W = V \oplus X_G \oplus X_F$ $B$-lifted strong over $U_0$, then for all $c, c' \in \K^*$, $D = cF + c'G$ satisfies $D \notin (V)$ and is absolutely irreducible over $V$.

**Proof.** 
Write $\K[W] = \K[v,w,u]$ (Lemma~(lem:freeness)(1)) and $\F = \overline{\Frac(\K[v])}$. Since $(V)R_0 \cap \K[W] = (v)\K[W]$, $G(0,w) \in \K[w]_d\setminus\{0\}$ involves $w$ whereas $F(0,u) \in \K[u]$ is $w$-free, so $D(0,w,u) \neq 0$ and $D \notin (V)$. By Lemma~(lem:abs-irred)(1) on $V \oplus X_G$, $f(w) = c'G(v,w) \in \F[w]$ is irreducible ($\deg_w f \ge 1$), while $g(u) = cF(v,u) \in \F[u]\setminus\F$. If $f(w) + g(u) = P(w,u)Q(w,u)$ factored nontrivially in $\F[w,u]$, comparing top ordinary $w$-degree parts over $\F[u]$ gives $\topdeg_w(P)\topdeg_w(Q) = \topdeg_w(f) \in \F[w]\setminus\{0\}$, so $\topdeg_w(P), \topdeg_w(Q) \in \F[w]$ and $\deg_w P, \deg_w Q \ge 1$ (if $\deg_w P = 0$, then $P = \topdeg_w(P) \in \F^*$). Choosing $u_* \in \F^{|u|}$ with $g(u_*) = 0$ ($\F = \overline{\F}$) specializes the factorization to $f(w) = P(w,u_*)Q(w,u_*)$ with both factors of positive $w$-degree, contradicting irreducibility of $f$. Lemma~(lem:abs-irred)(1) on $W$ concludes.

**Lemma (One-sided disjoint-extension primality).** 
Let $R_0 = S/(U_0)$ ($U_0 \subseteq S_{\le e}$ $B$-strong), $V \subseteq (R_0)_{\le d}$ $B^\sharp$-lifted strong over $U_0$, $F \in (R_0)_d\setminus \K[V]$ irreducible in $R_0$, and $G \in (R_0)_d\setminus(V)$ absolutely irreducible over $V$. If $F \in \K[V \oplus X_F]$, $G \in \K[V \oplus X_G]$, and $W = V \oplus X_F \oplus X_G$ is $B$-lifted strong over $U_0$, then $(F,G)R_0$ is prime in $R_0$.

**Proof.** 
Write $\K[W] = \K[v, x_F, x_G]$. Here $F$ is irreducible in $\K[v,x_F]$ of positive $x_F$-degree, so $D = \K[v,x_F]/(F)$ is a domain containing $\K[v]$ with $K_0 = \Frac(\K[v]) \hookrightarrow L = \Frac(D)$ and $\overline{K_0} \hookrightarrow \overline{L}$. By Lemma~(lem:abs-irred)(1), $G \in \overline{K_0}[x_G]$ is irreducible, hence irreducible in $\overline{L}[x_G]$ by Fact~(fact:persistence) and thus in $L[x_G]$. For $\overline{G} = G \bmod (F) \in D[x_G]$, weighted-graded lex $\prec$ on $x_G$ gives $\LC_\prec(\overline{G}) = \LC_\prec(G(0,x_G)) \in \K^* \subseteq D^\times$ (since $G \notin (V)$). Division with remainder in $D[x_G]$ therefore yields $(\overline{G})L[x_G] \cap D[x_G] = (\overline{G})D[x_G]$, which is prime in $D[x_G]$. Hence $(F,G)\K[W]$ is prime, and Lemma~(lem:prime-ext) extends it to $(F,G)R_0$.

We now extract $\beta$ collision-free anchors by iteratively pairing colliding blocks: each pairing doubles the block count of every merged form while preserving absolute irreducibility (Theorem~(thm:ssi)), and Lemma~(lem:jacobian) halts the doubling once the block count exceeds $2s_0$.

**Theorem (Extraction of $\beta$ anchors without $2$-span collisions).** 
In a frozen output {\rm(F1)--(F4)} of Proposition~(prop:frozen), there exist pairwise disjoint $S_1,\dots,S_\beta \subseteq [L]$, merged blocks $X'_t = \bigoplus_{r\in S_t} X_r$, and $\cH = (P_1,\dots,P_\beta)$ such that:

- $Y^* \oplus X'_1 \oplus \dots \oplus X'_\beta$ is $B_0$-lifted strong over $U$;

- $P_t \in \K[Y^* \oplus X'_t]_d \cap B(Y^*,C)$ for all $t \in [\beta]$;

- for all $1 \le u < v \le \beta$, no $Q \in \cI(C) \cap R_d$ has the form $Q = c P_u + c' P_v + G$ with $c, c' \in \K^*$ and $G \in \K[Y^*]_d$.

**Proof.** 
Observe that any graph on $[\beta M']$ either has one of the $M'$ intervals $[(t-1)\beta+1, t\beta]$ edge-free (an independent set of size $\beta$) or has an edge in every interval (a matching of size $M'$). Set $\overline{R} = R/(Y^*)$ and $f_r = H_r \bmod (Y^*) \in \K[\overline{X}_r]_d\setminus\{0\}$. Induct on $L_0 = 0,\dots,\lfloor \log_2(2s_0)\rfloor$ maintaining $M_{L_0} = \beta^{\lfloor \log_2(2s_0)\rfloor + 1 - L_0}$ pairwise disjoint subsets $S^{(L_0)}_a \subseteq [L]$ ($|S^{(L_0)}_a| = 2^{L_0}$), merged blocks $X^{(L_0)}_a = \bigoplus_{r \in S^{(L_0)}_a} X_r$, and forms $P^{(L_0)}_a \in \K[Y^* \oplus X^{(L_0)}_a]_d \cap B(Y^*,C)$ with $P^{(L_0)}_a \bmod (Y^*) = \sum_{r \in S^{(L_0)}_a} c^{(L_0)}_{a,r} f_r$ ($c^{(L_0)}_{a,r} \in \K^*$), starting at $S^{(0)}_r = \{r\}$ and $P^{(0)}_r = H_r$.

Place an edge $\{a,b\}$ on $[M_{L_0}]$ whenever some $Q_{a,b} = c P^{(L_0)}_a + c' P^{(L_0)}_b + G_{a,b} \in \cI(C) \cap R_d$ ($c, c' \in \K^*$, $G_{a,b} \in \K[Y^*]_d$) exists. If an independent set of size $\beta$ exists, it immediately gives~(1)--(3) (as $Y^* \oplus \bigoplus_t X'_t$ is a direct summand of $Z_L$). Otherwise choose a matching $\{a_t, b_t\}_{t=1}^{M_{L_0+1}}$ and set $S^{(L_0+1)}_t = S^{(L_0)}_{a_t} \sqcup S^{(L_0)}_{b_t}$ and $P^{(L_0+1)}_t = Q_{a_t, b_t}$. Theorem~(thm:ssi) applied with $V = Y^*$, $F = P^{(L_0)}_{a_t} + c^{-1} G_{a_t,b_t} \notin \K[Y^*]$, and $G = P^{(L_0)}_{b_t}$ keeps $P^{(L_0+1)}_t \in B(Y^*,C)$. Because $s_R(P^{(L_0+1)}_t) < s_0$, reducing an $s_0$-collapse modulo $(Y^*)$ shows that $P^{(L_0+1)}_t \bmod (Y^*)$ has an $s_0$-collapse in $\overline{R}$, which by Lemma~(lem:jacobian) ($B_0 \ge B_{\mathrm{base}}$) forces $2^{L_0+1} \le 2s_0$. At $L_0 = \lfloor \log_2(2s_0)\rfloor$, $2^{L_0+1} > 2s_0$ forbids every edge, leaving an independent set of size $M_{L_0} = \beta$.

Next we analyze targeted quotients $\varphi_{W,\gamma}$ at general points $\gamma$ of the zero locus $Z(H)$ of an irreducible $H \in \K[W]_d$. Whenever $(H,G)R'$ is prime and no other factor of $T'_i \triangle T'_j$ falls into $(G,H)R'$, the non-$y$ irreducible factors of $\varphi_{W,\gamma}(G)$ survive without cancellation inside $\varphi_{W,\gamma}(T'_i) \triangle \varphi_{W,\gamma}(T'_j)$.

**Theorem (Targeted-quotient factor survival).** 
Let $R' = S'/(U')$ ($U' \subseteq S'_{\le e}$ $B$-strong), $W \subseteq R'_{\le d}$ $B^\sharp$-lifted strong over $U'$ (homogeneous basis $w$), $H \in \K[W]_d$ irreducible, and $\varphi_\gamma = \varphi_{W,\gamma}\colon R'[y] \to R''_\gamma = R'[y]/I_{W,\gamma}$ for $\gamma \in Z(H) \subseteq \K^{\dim W}$. Let $T'_i, T'_j \in R'\setminus\{0\}$ be homogeneous products of forms of degree at most $d$ with $H \nmid T'_i T'_j$, let $G \in (T'_i \triangle T'_j)\setminus \K[W]$ satisfy $(H,G)R'$ prime, and assume:

- [(N)] every $F \in (T'_i \triangle T'_j)\setminus(\K[W] \cup \{G\})$ satisfies $F \notin (G,H)R'$.

Then for general $\gamma \in Z(H)$:

- $\varphi_\gamma(F) \neq 0$ for every irreducible $F \mid T'_i T'_j$, so $\varphi_\gamma(T'_i), \varphi_\gamma(T'_j) \neq 0$;

- $\varphi_\gamma(G) \notin \K[y]$, and every irreducible factor $Q \not\sim y$ of $\varphi_\gamma(G)$ in $R''_\gamma$ (at least one exists) is associate to an element of $\varphi_\gamma(T'_i) \triangle \varphi_\gamma(T'_j)$;

- if moreover $G \notin (W)R'$, then $y \nmid \varphi_\gamma(G)$, so $\varphi_\gamma(G)$ lies in the span $\cM_\gamma$ of products of at most $d$ elements of $\varphi_\gamma(T'_i) \triangle \varphi_\gamma(T'_j)$, where $\dim \cM_\gamma \le \binom{\dim\Span(\varphi_\gamma(T'_i) \triangle \varphi_\gamma(T'_j)) + d}{d}$.

**Proof.** 
By~(I2) and Lemma~(lem:freeness)(1), $R''_\gamma$ is a positively graded CM UFD with units $\K^*$, $Z(H) \subseteq \K^{\dim W}$ is an irreducible hypersurface with radical ideal $(H) \subset \K[w]$, and $R' = \bigoplus_\iota \K[W] e_\iota$ ($e_0 = 1$).

For~(1), expanding each irreducible $F \mid T'_i T'_j$ as $F = \sum_\iota Q_\iota(w) e_\iota$ gives some $Q_\iota \notin (H)\K[w]$ (as $H \nmid F$), so $\varphi_\gamma(F) \neq 0$ on the nonempty open set $\{Q_\iota(\gamma) \neq 0\} \cap Z(H)$.

For~(2), take a $B$-hull $V = W \oplus X \subseteq R'_{\le d}$ over $W$ of $\{G\}$ (and of $\{G,F\}$ for each fixed $F \in (T'_i \triangle T'_j)\setminus(\K[W]\cup\{G\})$), extending $w$ by a basis $v = (v_1,\dots,v_b)$ of $X$ ($b \ge 1$ since $G \notin \K[W]$); set $A = \K[w,v]$. By Lemma~(lem:freeness), $(H,G)A = (H,G)R' \cap A$ is prime, $F \notin (G,H)A$, and $\K[y,\bar{v}] \subseteq R''_\gamma$ ($\bar{v} = \varphi_\gamma(v)$) is factorially closed. Writing $G = \sum_{\mathbf{e}} c_{\mathbf{e}}(w) v^{\mathbf{e}}$, some $\mathbf{e}_* \neq \mathbf{0}$ has $c_{\mathbf{e}_*} \neq 0$ of weighted degree at most $\deg G - 1 \le d-1 < d = \deg H$, so $c_{\mathbf{e}_*} \notin (H)$; on $\{c_{\mathbf{e}_*}(\gamma) \neq 0\} \cap Z(H)$ we obtain $\varphi_\gamma(G) \notin \K[y]$. Likewise, in $R_H[v] = A/(H)A$ ($R_H = \K[w]/(H)$, $K_H = \Frac(R_H)$), $\overline{G}$ has positive $v$-degree, so $(\overline{G})R_H[v] \cap R_H = 0$, making $\overline{G}$ irreducible in $K_H[v]$ with $(\overline{G})K_H[v] \cap R_H[v] = (\overline{G})R_H[v]$; thus $\overline{G} \nmid \overline{F}$ in $K_H[v]$ (else $F \in (G,H)A$). For each $j \in [b]$, Gauss's lemma makes $\overline{G}, \overline{F}$ coprime in $K_H(v_{\ne j})[v_j]$; clearing denominators and extracting a homogeneous component outside $(H)A$ yields $A_j G + B_j F \equiv D_j \pmod{(H)A}$ with $D_j \in \K[w,v_{\ne j}]\setminus(H)A$. On the nonempty open subset of $Z(H)$ where~(1), $c_{\mathbf{e}_*}(\gamma) \neq 0$, and $\varphi_\gamma(D_j) \neq 0$ (over all such $F$ and $j \in [b]$) all hold, factorial closure of $\K[y,\bar{v}]$ forces $\gcd_{R''_\gamma}(\varphi_\gamma(G),\varphi_\gamma(F)) \in \K[y]$ (any common divisor divides $\varphi_\gamma(D_j) \in \K[y,\bar{v}_{\ne j}]\setminus\{0\}$ for every $j$). Meanwhile, any $F \in (T'_i \triangle T'_j) \cap \K[W]$ satisfies $\varphi_\gamma(F) \in \K^* y^{\deg F}$ by~(1). Since $y$ is prime in $R''_\gamma$ by~(I3)(c), no irreducible factor $Q \not\sim y$ of $\varphi_\gamma(G)$ divides $\varphi_\gamma(F)$ for any $F \in (T'_i \triangle T'_j)\setminus\{G\}$, and Lemma~(lem:gcd-transfer)(c) places $Q$ in $\varphi_\gamma(T'_i)\triangle\varphi_\gamma(T'_j)$ (while $\varphi_\gamma(G) \notin \K[y]$ guarantees such a $Q$ exists).

For~(3), if $G \notin (W)R'$, then $y \nmid \varphi_\gamma(G)$ by~(I3)(c), so every irreducible factor of the degree-$\le d$ form $\varphi_\gamma(G)$ satisfies $Q \not\sim y$ and hence lies in $\varphi_\gamma(T'_i)\triangle\varphi_\gamma(T'_j)$ up to $\K^*$.

Combining Theorem~(thm:target-surv), Proposition~(prop:peeling), Lemma~(lem:onesided-prime), and Theorem~(thm:anchors) controls every *active* pair $(i,j)$ (those with $B_{ij}(Y^*,C) \neq \emptyset$) outside a small set of at most $C_0$ bad anchors.

**Theorem (Pairwise rank of active pairs after a targeted quotient).** 
Let $\cH = (P_1,\dots,P_\beta)$ and $X'_1,\dots,X'_\beta$ be as in Theorem~(thm:anchors), and fix a pair $i < j$ with $B_{ij}(Y^*,C) \neq \emptyset$ and its chain {\rm(F3)} ($G_u = G_{ij,u}$). There exists $\cH^{i,j}_{\mathrm{bad}} \subseteq \cH$ with $|\cH^{i,j}_{\mathrm{bad}}| \le C_0$ such that for every $P \in \cH\setminus\cH^{i,j}_{\mathrm{bad}}$ with $P \nmid T_i T_j$ and general $\alpha \in Z(P) \subseteq \K^{\dim W(P)}$, we have $\varphi_{W(P),\alpha}(T_i), \varphi_{W(P),\alpha}(T_j) \neq 0$ and
\[
  \dim\Span\bigl(\varphi_{W(P),\alpha}(T_i) \triangle \varphi_{W(P),\alpha}(T_j)\bigr) > D' \ge \xi^*\bigl(\delta_U + \delta_{W(P)}\bigr).
\]

**Proof.** 
Call $P \in \cH$ with $P \nmid T_i T_j$ *core-collapsing* if $c P + c' G_u \in T_i \triangle T_j$ for some $u \in [\lambda]$ and $c,c' \in \K^*$, and *core-preserving* otherwise. Let $\cC_{ij} = \{s \in [\beta] : P_s \nmid T_i T_j,\; P_s \text{ is core-collapsing}\}$, and define $\cH^{i,j}_{\mathrm{bad}}$ to be $\{P_s : s \in \cC_{ij}\}$ if $|\cC_{ij}| \le C_0$, or its first $C_0$ elements $P_{s_1},\dots,P_{s_{C_0}}$ ($s_1 < \dots < s_{C_0}$) if $|\cC_{ij}| > C_0$. Fix $P = P_{s_*} \in \cH\setminus\cH^{i,j}_{\mathrm{bad}}$ with $P \nmid T_i T_j$ and write $W = W(P)$ ($\dim W \le D_W = N_{\mathrm{ideal}}$, Lemma~(lem:WF)); note that for $\deg G = d = \deg P$, $((G,P)R)_{<d} = 0$ and $((G,P)R)_d = \Span\{G,P\}$.

If $P$ is core-preserving, then for every $u \in [\lambda]$ and $F \in (T_i \triangle T_j)\setminus\{G_u\}$, we have $F \notin (G_u, P)R$ (for $\deg F = d$, $F = c P + c' G_u$ fails for $c=0$ by non-association, for $c'=0$ since $P \nmid T_i T_j$, and for $c,c' \neq 0$ by core-preservation). Discarding the at most $N_{\mathrm{ideal}}$ indices with $G_u \in (W)R$ (Proposition~(prop:peeling)) and the at most $\cC_1(d)$ indices with $(P, G_u)R$ non-prime (by~(I5) on $Y^*$, since $P \in B(Y^*,C)$ and $G_u \in \K[Y^*]_d$) leaves $J \subseteq [\lambda]$ of size $|J| \ge \lambda - N_{\mathrm{ideal}} - \cC_1(d) = C_{\mathrm{surv}} + N_{\mathrm{ideal}}$. Because $\K[W]_d \subseteq (W)R$, every $u \in J$ has $G_u \notin \K[W]$, so Theorem~(thm:target-surv)(1),(3) and Proposition~(prop:peeling) give, for general $\alpha \in Z(P)$,
\begin{align*}
  \binom{\dim\Span(\varphi_{W,\alpha}(T_i) \triangle \varphi_{W,\alpha}(T_j)) + d}{d}
  &\ge \dim\cM_\alpha \ge \dim\Span\{\varphi_{W,\alpha}(G_u) : u \in J\}\\
  &\ge |J| - N_{\mathrm{ideal}} \ge C_{\mathrm{surv}} > \binom{D'+d}{d}.
\end{align*}

If instead $P = P_{s_*}$ is core-collapsing, then $|\cC_{ij}| > C_0$ and $s_1 < \dots < s_{C_0}$ are all distinct from $s_*$. Each $P_{s_t}$ supplies $u_t \in [\lambda]$ and $F_t = c_t P_{s_t} + c'_t G_{u_t} \in (T_i \triangle T_j) \cap R_d$ ($c_t, c'_t \in \K^*$), so $F_t \in \K[Y^* \oplus X'_{s_t}]_d \setminus \K[Y^*]$ (as $P_{s_t} \notin (Y^*)R$). By Lemma~(lem:onesided-prime) on $Y^* \oplus X'_{s_t} \oplus X'_{s_*}$, $(P, F_t)R$ is prime. Along the filtration $Y_t = Y^* \oplus X'_{s_1} \oplus \dots \oplus X'_{s_t}$ ($0 \le t \le C_0$), we have $F_t \in \K[Y_t]_d \setminus (Y_{t-1})R$ (since $G_{u_t} \in (Y^*)R \subseteq (Y_{t-1})R$ while $P_{s_t} \notin (Y_{t-1})R$ by freeness of $R$ over $\K[Y_t]$), so Proposition~(prop:peeling) leaves $S_{\mathrm{good}} = \{t \in [C_0] : F_t \notin (W)R\}$ of size at least $C_0 - N_{\mathrm{ideal}} = C_{\mathrm{surv}} + N_{\mathrm{ideal}}$. For $t \in S_{\mathrm{good}}$, no $F' \in (T_i \triangle T_j)\setminus\{F_t\}$ lies in $(F_t, P)R$ (otherwise $F' = a P_{s_*} + b F_t = a P_{s_*} + b c_t P_{s_t} + b c'_t G_{u_t}$ with $a, b c_t \in \K^*$ violates Theorem~(thm:anchors)(3) on $\{s_*, s_t\}$). Applying Theorem~(thm:target-surv)(1),(3) and Proposition~(prop:peeling) to $S_{\mathrm{good}}$ yields $\dim\cM_\alpha \ge |S_{\mathrm{good}}| - N_{\mathrm{ideal}} \ge C_{\mathrm{surv}} > \binom{D'+d}{d}$ for general $\alpha \in Z(P)$, completing the proof.

## Pre-quotient hull transfer, the disjoint-block bound $C_{\mathrm{IB
}(d)$, and closing the induction}

To handle an *inactive* pair $(i,j)$ (where $B_{ij}(Y^*,C) = \emptyset$), we pass first to a general quotient $\psi_{Y^*,\theta}\colon R[z_1] \to R'_{Y^*,\theta} = R[z_1]/I_{Y^*,\theta}$, where every factor in $T_i \triangle T_j$ drops to degree at most $d-1$, and then factor the targeted quotient $\varphi_{W(P_s),\alpha}$ through a second targeted quotient $\varphi_{W'_s(\theta),\gamma}$ inside $R'_{Y^*,\theta}$.

### Rank lifting, pre-$\psi$ hulls in $R$, and open pullback

**Lemma (Factorial-closure lifting of pairwise-rank lower bounds).** 
Let $R' = S'/(U')$ ($U' \subseteq S'_{\le e}$ $B$-strong), $D' \ge 1$, and $\Psi\colon R' \to R'' = S''/(U'')$ a graded homomorphism where $U'' \subseteq S''_{\le e}$ is $h_{B,\, D'\mathbf{1}_{\le d}}$-strong. Let $T'_i, T'_j \in R'\setminus\{0\}$ be homogeneous products of forms of degree at most $d$ with $\Psi(T'_i), \Psi(T'_j) \neq 0$. For $\Delta^* \ge \|C_{B,\, D'\mathbf{1}_{\le d}}(\delta_{U''})\|_1$ and $M^* = \binom{\Delta^*+d}{d}$, if $\dim\Span(\Psi(T'_i) \triangle \Psi(T'_j)) > M^*$, then $\dim\Span(T'_i \triangle T'_j) > D'$.

**Proof.** 
Suppose to the contrary that $\dim\Span(T'_i \triangle T'_j) \le D'$. Pick $G_1,\dots,G_q \in T'_i \triangle T'_j$ ($q \le D'$) spanning it, and let $Z'' \subseteq R''_{\le d}$ be a $B$-hull of their nonzero $\Psi$-images over $0$ ($\dim Z'' \le \|C_{B,\, D'\mathbf{1}_{\le d}}(\delta_{U''})\|_1 \le \Delta^*$). Writing $T'_i = G_{ij} A_i$ and $T'_j = G_{ij} A_j$ ($G_{ij} = \gcd_{R'}(T'_i, T'_j)$), every $Q \in \Psi(T'_i) \triangle \Psi(T'_j)$ divides $\Psi(F) \neq 0$ for some irreducible $F \mid A_i A_j$. Because $F \in T'_i \triangle T'_j$, we have $\Psi(F) \in \K[Z'']$, so factorial closure of $\K[Z'']$ in $R''$ (Lemma~(lem:freeness)(1)) places $Q \in \K[Z'']_{\le d}$ (dimension at most $M^*$), a contradiction.

Building the hulls $\widehat{W}_s$ and $\widehat{Z}_{\mathrm{all}}$ inside $R$ *before* applying $\psi_{Y^*,\theta}$ keeps their polynomial relations independent of $\theta$ and transfers lifted strength uniformly for every $\theta \in \K^{\dim Y^*}$.

**Theorem (Pre-$\psi$ hulls and transfer across $\psi_{Y^*,\theta}$).** 
In the frozen output $(Y^*, X'_1,\dots,X'_\beta, \cH)$ of Theorem~(thm:anchors), set $V_{\mathrm{blocks}} = Y^* \oplus X'_1 \oplus \dots \oplus X'_\beta \subseteq R_{\le d-1}$ ($B_0$-lifted strong over $U$) and $\delta_{\mathrm{blocks}} = \delta_U + \delta_{V_{\mathrm{blocks}}}$. For $\theta \in \K^{\dim Y^*}$, let
\[
  \psi_{Y^*,\theta} = \varphi_{Y^*,\theta}\colon R[z_1] \longrightarrow R'_{Y^*,\theta} = R[z_1]/I_{Y^*,\theta} \cong S[z_1]/(U'),
\]
where $U' = U + I_{\widetilde{Y}^*,\theta}$ is $B^\sharp$-strong of dimension vector $\delta_U + \delta_{Y^*}$ by~{\rm(I2)}, and set $\widetilde{H}_s = \psi_{Y^*,\theta}(P_s) \in \K[z_1,\psi_{Y^*,\theta}(X'_s)]_d \setminus (z_1)$ ($P_s \notin (Y^*)R$). Let $\cU_0 \subseteq \K^{\dim Y^*}$ be a nonempty Zariski-open set on which every $\widetilde{H}_s$ ($s \in [\beta]$) is irreducible in $R'_{Y^*,\theta}$ ({\rm(I3)(d)} on $Y^*$, $P_s \in B(Y^*,C)$).

- [(a)] *(Hulls in $R$.)* For each $s \in [\beta]$ there is a $\mu^\dagger_2$-hull $\widehat{W}_s = Y^* \oplus X'_s \oplus E_s \subseteq R_{\le d-1}$ of $W(P_s)$ over $Y^* \oplus X'_s$ with $\dim E_s \le d_E(\delta_{\mathrm{blocks}})$, and there is a $B^\sharp_2$-hull $\widehat{Z}_{\mathrm{all}} = V_{\mathrm{blocks}} \oplus E_{\mathrm{all}} \subseteq R_{\le d-1}$ of $\sum_{s=1}^\beta E_s$ over $V_{\mathrm{blocks}}$ with $\delta_{E_{\mathrm{all}}} \le C_{B^\sharp_2,\, \beta d_E(\delta_{\mathrm{blocks}})\mathbf{1}_{<d}}(\delta_{\mathrm{blocks}})$. Hence $W(P_s) \subseteq \K[\widehat{W}_s] \subseteq \K[\widehat{Z}_{\mathrm{all}}]$.

- [(b)] *(Transfer for every $\theta$.)* For every $\theta \in \K^{\dim Y^*}$ ($\psi = \psi_{Y^*,\theta}$), $W'_s(\theta) = \K z_1 \oplus \psi(X'_s \oplus E_s)$ and $Z_{\mathrm{all}}(\theta) = \K z_1 \oplus \psi(\bigoplus_{s=1}^\beta X'_s \oplus E_{\mathrm{all}})$ are direct sums in $(R'_{Y^*,\theta})_{\le d-1}$ such that $W'_s(\theta)$ is $\mu^\dagger$-lifted strong over $U'$, $Z_{\mathrm{all}}(\theta)$ is $B^\sharp$-lifted strong over $U'$, $V_{\mathrm{all}}(\theta) = \K z_1 \oplus \bigoplus_{s=1}^\beta \psi(X'_s)$ is a literal sub-basis of $Z_{\mathrm{all}}(\theta)$, $\psi(W(P_s)) \subseteq \K[W'_s(\theta)] \subseteq \K[Z_{\mathrm{all}}(\theta)]$, $\dim W'_s(\theta) \le d_{W'}(\delta_{\mathrm{blocks}})$, and $\dim Z_{\mathrm{all}}(\theta) \le 1 + \|\delta_{V_{\mathrm{blocks}}}\|_1 + \|C_{B^\sharp_2,\, \beta d_E(\delta_{\mathrm{blocks}})\mathbf{1}_{<d}}(\delta_{\mathrm{blocks}})\|_1$.

- [(c)] *(Factorization of $\varphi_{W(P_s),\alpha*$.)} Fix homogeneous bases $w = (w_1,\dots,w_n)$ of $W(P_s)$, $y^* = (y^*_1,\dots,y^*_m)$ of $Y^*$, and $\xi = (\xi_1,\dots,\xi_b)$ of $X'_s \oplus E_s$, and write $w_a = F_a(y^*,\xi)$ and $P_s = \widehat{P}_s(w) = \widetilde{P}_s(y^*,\xi)$ in $\K[\widehat{W}_s] = \K[y^*,\xi]$ ($\theta$-independently). In the basis $v = (z_1,\psi(\xi))$ of $W'_s(\theta)$, set
\[
  F_{a,\theta}(v) = F_a\bigl(\theta_1 z_1^{\deg y^*_1},\dots,\theta_m z_1^{\deg y^*_m},\psi(\xi)\bigr) = \psi(w_a),
\]
and for $\gamma \in Z(\widetilde{H}_s)$ set $\alpha(\theta,\gamma) = (F_{1,\theta}(\gamma),\dots,F_{n,\theta}(\gamma))$. Then $\alpha(\theta,\gamma) \in Z(\widehat{P}_s)$, and there is a graded homomorphism $\Psi_{\theta,\gamma}\colon R[y]/I_{W(P_s),\alpha(\theta,\gamma)} \to R'_{Y^*,\theta}[z_2]/I_{W'_s(\theta),\gamma}$ ($y \mapsto z_2$) satisfying $\Psi_{\theta,\gamma} \circ \varphi_{W(P_s),\alpha(\theta,\gamma)} = \varphi_{W'_s(\theta),\gamma} \circ \psi_{Y^*,\theta}$ on $R$.

**Proof.** 
For~(a), as a direct summand of $V_{\mathrm{blocks}}$, $Y^* \oplus X'_s$ satisfies $\lsmin_U((Y^* \oplus X'_s)_i) \ge B_{0,i}(\delta_{\mathrm{blocks}}) \ge \Gamma_{\mathrm{IB},i}(\delta_{\mathrm{blocks}}) \ge h_{\mu^\dagger_2,\, D_W\mathbf{1}_{<d}}(\delta_U + \delta_{Y^* \oplus X'_s})_i$, and $\dim W(P_s) \le D_W$ in degrees $< d$ (Lemma~(lem:WF)), so Corollary~(cor:hulls-chains)(a) gives $\widehat{W}_s$ with $\dim E_s \le d_E(\delta_{\mathrm{blocks}})$. Then $\sum_{s=1}^\beta E_s$ is spanned by at most $\beta d_E(\delta_{\mathrm{blocks}})$ forms of degree $< d$, and $B_0 \ge \Gamma_{\mathrm{IB}} \ge h_{B^\sharp_2,\, \beta d_E(\delta_{\mathrm{blocks}})\mathbf{1}_{<d}}$ on $V_{\mathrm{blocks}}$ produces $\widehat{Z}_{\mathrm{all}}$.

For~(b), let $(M, G)$ be either $(X'_s \oplus E_s, \mu^\dagger)$ or $(\bigoplus_s X'_s \oplus E_{\mathrm{all}}, B^\sharp)$, so $Y^* \oplus M$ is $G_2$-lifted strong over $U$ by~(a) ($G_2 = 2G \circ t_{e_1}$). Directness of $\K z_1 \oplus \psi(M)$ in $R'_{Y^*,\theta}$ follows on reducing modulo $z_1$ ($R'_{Y^*,\theta}/(z_1) \cong R/(Y^*)$): if $c z_1 + \psi(m_0) = 0$ ($m_0 \in M$), then $m_0 \in (Y^*)R \cap \K[Y^* \oplus M] = (y^*)\K[y^*,\xi_M]$ (Lemma~(lem:freeness)(1)), forcing $m_0 = 0$ and then $c = 0$ ($z_1 \neq 0$). Choose homogeneous lifts $\tilde{m} \subset S$ of a homogeneous basis of $M$ (lifting $\psi(m)$ modulo $U'$), set $\delta'' = \delta_U + \delta_{Y^*} + \delta_M$, and form $L = U' + \Span(z_1,\tilde{m}) \subseteq S[z_1]_{\le e}$. In degree~$1$, subtracting $\theta_j z_1$ identifies $L_1 = U_1 \oplus \widetilde{Y}^*_1 \oplus \K z_1 \oplus \widetilde{M}_1$ (dimension $\delta''_1 + 1$, minimal strength $\infty$). In degree $i \ge 2$, any nonzero $F = u + \sum_j c_j(\tilde{y}^*_j - \theta_j z_1^i) + \tilde{m}_0 \in L_i$ has $F|_{z_1=0} = u + \sum_j c_j \tilde{y}^*_j + \tilde{m}_0 \in (U \oplus \widetilde{Y}^* \oplus \widetilde{M})_i \setminus\{0\}$, so $\dim L_i = \delta''_i$ and $s_{S[z_1]}(F) \ge s_S(F|_{z_1=0}) \ge G_{2,i}(\delta'') = 2G_i(\delta'' + e_1)$. Hence $L$ has dimension vector $\delta'' + e_1 = \delta_{U'} + \delta_{\K z_1 \oplus \psi(M)}$ and is $2G$-strong in $S[z_1]$. Since $G \ge B$ is ascending, \cite[Proposition~5.14(3)]{OS24} in $S[z_1]$ implies that $\K z_1 \oplus \psi(M)$ is $G$-lifted strong over $U'$. Since $\psi(y^*_j) \in \K[z_1]$, we have $\psi(W(P_s)) \subseteq \psi(\K[\widehat{W}_s]) \subseteq \K[W'_s(\theta)]$ and $\psi(E_s) \subseteq \psi(\K[\widehat{Z}_{\mathrm{all}}]) \subseteq \K[Z_{\mathrm{all}}(\theta)]$, whence $\K[W'_s(\theta)] \subseteq \K[Z_{\mathrm{all}}(\theta)]$; the dimension bounds follow from~(a).

For~(c), inside the polynomial ring $\K[v]$ (Lemma~(lem:freeness)(1)), $\widetilde{H}_s = \widehat{P}_s(F_{1,\theta}(v),\dots,F_{n,\theta}(v))$, so $\gamma \in Z(\widetilde{H}_s)$ implies $\alpha(\theta,\gamma) \in Z(\widehat{P}_s)$; and the map $R[y] \to R'_{Y^*,\theta}[z_2]/I_{W'_s(\theta),\gamma}$ sending $r \mapsto \varphi_{W'_s(\theta),\gamma}(\psi(r))$ and $y \mapsto z_2$ annihilates $w_a - F_{a,\theta}(\gamma)y^{\deg w_a}$ by weighted homogeneity of $F_{a,\theta}$.

Because the polynomial relations $w_a = F_a(y^*,\xi)$ are $\theta$-independent, pulling back any nonempty Zariski-open subset $\cO_s \subseteq Z(\widehat{P}_s)$ along $\alpha(\theta,\cdot)$ needs only a single B\'ezout identity in $\K[y^*,\xi]$.

**Lemma (Open pullback).** 
In the notation of Theorem~(thm:pre-psi)(c), for every $s \in [\beta]$ and every nonempty Zariski-open $\cO_s \subseteq Z(\widehat{P}_s)$, there exists a nonempty Zariski-open $\cW_s \subseteq \cU_0$ such that for every $\theta \in \cW_s$, the set $\{\gamma \in Z(\widetilde{H}_s) : \alpha(\theta,\gamma) \in \cO_s\}$ is nonempty and Zariski-open in $Z(\widetilde{H}_s)$.

**Proof.** 
Since $Z(\widehat{P}_s)$ is an irreducible hypersurface, pick a (possibly inhomogeneous) polynomial $Q \in \K[w]$ vanishing on $Z(\widehat{P}_s)\setminus\cO_s$ and not identically on $Z(\widehat{P}_s)$, so $Q \notin (\widehat{P}_s)\K[w]$ by the Nullstellensatz. Put $\widetilde{Q}(y^*,\xi) = Q(F(y^*,\xi)) \in \K[y^*,\xi]$. If $\widetilde{P}_s \mid \widetilde{Q}$ in $\K[y^*,\xi]$, evaluating in $R$ would give $Q(w) \in (P_s)R \cap \K[W(P_s)] = (P_s)\K[W(P_s)]$ (Lemma~(lem:prime-ext), applied to arbitrary ideals), a contradiction. Since $P_s \notin (Y^*)R$, $\widetilde{P}_s(0,\xi) \in \K[\xi]_d\setminus\{0\}$ involves some variable $\xi_{j_0}$ ($j_0 \in [b]$) to positive degree. As $\widetilde{P}_s$ is irreducible in $\K[y^*,\xi]$ of positive $\xi_{j_0}$-degree and $\widetilde{P}_s \nmid \widetilde{Q}$, Gauss's lemma makes $\widetilde{P}_s$ and $\widetilde{Q}$ coprime in $\Frac(\K[y^*,\xi_{\ne j_0}])[\xi_{j_0}]$; clearing denominators yields
\[
  A_0(y^*,\xi)\,\widetilde{P}_s(y^*,\xi) + B_0(y^*,\xi)\,\widetilde{Q}(y^*,\xi) = D_0(y^*,\xi_{\ne j_0}) \in \K[y^*,\xi_{\ne j_0}]\setminus\{0\}.
\]
Let $c(y^*) \in \K[y^*]\setminus\{0\}$ be a nonzero $\xi_{\ne j_0}$-monomial coefficient of $D_0$, and set $\cW_s = \{\theta \in \cU_0 : c(\theta) \neq 0\}$ (nonempty Zariski-open in $\K^m$). For $\theta \in \cW_s$, substituting $y^*_j \mapsto \theta_j z_1^{\deg y^*_j}$ sends $c(y^*)$ to a polynomial in $\K[z_1]$ taking value $c(\theta) \neq 0$ at $z_1 = 1$, so $D_{0,\theta}(z_1,\psi(\xi_{\ne j_0})) = D_0(\theta z_1^{\deg y^*}, \psi(\xi_{\ne j_0})) \neq 0$ has $\psi(\xi_{j_0})$-degree $0$. Since $\widetilde{H}_s(0,\psi(\xi)) = \widetilde{P}_s(0,\psi(\xi))$ has positive $\psi(\xi_{j_0})$-degree and $\widetilde{H}_s$ is prime in $\K[v]$ ($\theta \in \cU_0$), we get $\widetilde{H}_s \nmid D_{0,\theta}$ and hence $\widetilde{H}_s \nmid \widetilde{Q}_\theta = \widetilde{Q}(\theta z_1^{\deg y^*}, \psi(\xi))$. Thus $\{\gamma \in Z(\widetilde{H}_s) : Q(\alpha(\theta,\gamma)) = \widetilde{Q}_\theta(\gamma) \neq 0\}$ is nonempty and contained in $\{\gamma \in Z(\widetilde{H}_s) : \alpha(\theta,\gamma) \in \cO_s\}$, which is open in $Z(\widetilde{H}_s)$ by continuity of $\alpha(\theta,\cdot)$.

### Field intersection and the disjoint-block non-prime bound $C_{\mathrm{IB
}(d)$}

Inside $R'_{Y^*,\theta}$, a degree-$\le d-1$ factor $Q$ outside $A = \K[Z_{\mathrm{all}}(\theta)]$ must stay prime modulo $\widetilde{H}_s$ for almost all $s \in [\beta]$. The crux is a pure-algebraic field-intersection lemma (Lemma~(lem:field-int)) showing that after adjoining at most $d-2$ variable blocks, $Q$ becomes geometrically irreducible over the remaining blocks, at which point a single Noether irreducibility form bounds the exceptional blocks by an explicit cubic in $d$.

\begin{fact}[Tensor product of domains over an algebraically closed field]
If $k_0 = \overline{k_0}$ is an algebraically closed field and $E_1, E_2$ are $k_0$-algebras that are integral domains, then $E_1 \otimes_{k_0} E_2$ is an integral domain.
\end{fact}

**Proof.** 
Passing to finitely generated $k_0$-subalgebras $A_i \subseteq E_i$ ($A_1 \otimes_{k_0} A_2 \hookrightarrow E_1 \otimes_{k_0} E_2$), let $fg = 0$ in $A_1 \otimes_{k_0} A_2$ with $f = \sum_\lambda e_\lambda \otimes f_\lambda$ and $g = \sum_\lambda e_\lambda \otimes g_\lambda$ in a $k_0$-basis $(e_\lambda)$ of $A_1$. For every maximal ideal $\mathfrak{m} \subset A_2$, $A_2/\mathfrak{m} = k_0$ by the Nullstellensatz, so $fg = 0$ in the domain $A_1 = A_1 \otimes_{k_0} A_2/\mathfrak{m}$ forces all $f_\lambda \in \mathfrak{m}$ or all $g_\lambda \in \mathfrak{m}$. Irreducibility of $\MaxSpec A_2$ places all $f_\lambda$ or all $g_\lambda$ in every maximal ideal of the reduced ring $A_2$, hence equal to $0$.

Let $A = \K[z_1, \widetilde{X}_1,\dots,\widetilde{X}_\beta, U_{\mathrm{comp}}]$, where $\deg z_1 = 1$ and $\widetilde{X}_1,\dots,\widetilde{X}_\beta, U_{\mathrm{comp}}$ are pairwise disjoint variable blocks of weights in $\{1,\dots,d-1\}$, and let $\widetilde{H}_s \in \K[z_1,\widetilde{X}_s]_d \setminus (z_1)$ be weighted-homogeneous irreducible ($s \in [\beta]$).

**Lemma (Weighted dehomogenization and pairwise anchor primality).** 
Set $\hat{v} = v / z_1^{\deg v}$ for $v \in (\bigsqcup_s \widetilde{X}_s) \sqcup U_{\mathrm{comp}}$, $B_{\mathrm{deh}} = \K[\widehat{X}_1,\dots,\widehat{X}_\beta,\widehat{U}_{\mathrm{comp}}, z_1]$, and $h_s(\widehat{X}_s) = \widetilde{H}_s(1,\widehat{X}_s) \in \K[\widehat{X}_s]$. Then:

- $A[z_1^{-1}] = B_{\mathrm{deh}}[z_1^{-1}]$ and $\widetilde{H}_s = z_1^d h_s(\widehat{X}_s)$;

- $h_s$ is irreducible in $\K[\widehat{X}_s]$ of ordinary degree at least $\lceil d/(d-1)\rceil = 2$ (so $|\widehat{X}_s| \ge 1$);

- for $1 \le s < s' \le \beta$, $(\widetilde{H}_s, \widetilde{H}_{s'})A$ is a height-$2$ prime ideal of $A$ with $(\widetilde{H}_s, \widetilde{H}_{s'})_{<d} = 0$.

**Proof.** 
Part~(1) is immediate, and (2) follows by weighted re-homogenization since $\widetilde{H}_s(0,\widehat{X}_s) \neq 0$ has weight $d$ in variables of weight at most $d-1$. For~(3), $(h_s, h_{s'})B_{\mathrm{deh}}[z_1^{-1}] = (\widetilde{H}_s, \widetilde{H}_{s'})A[z_1^{-1}]$ is prime of height~$2$ by Fact~(fact:tensor-domain) applied to $\K[\widehat{X}_s]/(h_s) \otimes_{\K} \K[\widehat{X}_{s'}]/(h_{s'})$. Because $\widetilde{H}_s(0,\widetilde{X}_s)$ and $\widetilde{H}_{s'}(0,\widetilde{X}_{s'})$ are coprime in $A/(z_1)$, $(z_1, \widetilde{H}_s, \widetilde{H}_{s'})$ has height~$3$, whereas $(\widetilde{H}_s, \widetilde{H}_{s'})$ is unmixed of height~$2$ in the CM ring $A$~\cite[Theorem~17.6]{Mat89}; hence $z_1$ lies in no associated prime of $(\widetilde{H}_s, \widetilde{H}_{s'})A$, so $(\widetilde{H}_s, \widetilde{H}_{s'})A = (\widetilde{H}_s, \widetilde{H}_{s'})A[z_1^{-1}] \cap A$ is a height-$2$ prime.

**Lemma (Disjoint-block algebraic field intersection).** 
Let $k_0 = \overline{k_0}$ be an algebraically closed field of characteristic zero, $X_1,\dots,X_m$ ($m \ge 1$) pairwise disjoint finite nonempty sets of indeterminates, $K = k_0(X_1,\dots,X_m)$, and $F_r = k_0((X_j)_{j\neq r})$. Inside a fixed algebraic closure $\overline{K}$,
\[
  \bigcap_{r=1}^m \overline{F_r}(X_r) = K.
\]

**Proof.** 
The case $m=1$ is $\overline{F_1}(X_1) = k_0(X_1) = K$. For $m=2$, write $X = X_1$, $Y = X_2$, $E_1 = \overline{k_0(Y)}$, $E_2 = \overline{k_0(X)}$, $L_1 = E_1(X)$, and $L_2 = E_2(Y)$. With $T = k_0(Y)[X]\setminus\{0\}$, $E_1 \otimes_{k_0(Y)} K = T^{-1} E_1[X]$ is a domain whose elements each lie in a finite-dimensional $K$-subalgebra (as $E_1/k_0(Y)$ is algebraic), hence a field, so multiplication identifies $E_1 \otimes_{k_0(Y)} K \cong L_1$; symmetrically $K \otimes_{k_0(X)} E_2 \cong L_2$. Setting $D_0 = k_0(Y) \otimes_{k_0} k_0(X) \hookrightarrow E_1 \otimes_{k_0} E_2$ and $S_0 = D_0\setminus\{0\}$ ($S_0^{-1}D_0 = K$), we obtain $L_1 \otimes_K L_2 \cong S_0^{-1}(E_1 \otimes_{k_0} E_2)$, which is a nonzero domain by Fact~(fact:tensor-domain) and integral over $K$ (generated by $L_1 \otimes 1$ and $1 \otimes L_2$), hence a field. Consequently multiplication $\mu\colon L_1 \otimes_K L_2 \to \overline{K}$ is injective: for $\alpha \in L_1 \cap L_2$, $\mu(\alpha\otimes 1 - 1\otimes\alpha) = 0$ forces $\alpha\otimes 1 = 1\otimes\alpha$, whence $\alpha \in K$ (otherwise $\{1,\alpha\}$ extends to $K$-bases of $L_1$ and $L_2$ in which $\alpha\otimes 1$ and $1\otimes\alpha$ are distinct basis tensors). For $m \ge 3$, applying $m=2$ over $k_1 = \overline{k_0(X_3,\dots,X_m)}$ ($\overline{F_1} = \overline{k_1(X_2)}$, $\overline{F_2} = \overline{k_1(X_1)}$) places $\alpha$ in $k_1(X_1,X_2)$, and merging $X_1 \cup X_2$ reduces to $m-1$ blocks.

**Theorem (Disjoint-block non-prime bound).** 
Set $N(m) = m^2 - 1$ and
\[
  C_{\mathrm{IB}}(d) = (d-1)(d-2) + (d-2) + \Bigl\lfloor \frac{1}{2}(d-1)N(d-1) \Bigr\rfloor = \frac{1}{2}d(d+1)(d-2).
\]
For every $d \ge 2$ and every weighted-homogeneous irreducible $P \in A[y_1,\dots,y_r]_m \setminus A_m$ ($1 \le m \le d-1$, $\deg y_j \in \{1,\dots,d-1\}$),
\[
  |\cN(P)| = \bigl|\{s \in [\beta] : (\widetilde{H}_s, P)A[y] \text{ is not prime}\}\bigr| \le C_{\mathrm{IB}}(d).
\]

**Proof.** 
Put $R_s = A/(\widetilde{H}_s)$, $K_s = \Frac(R_s)$, and $\overline{P}_s = P \bmod (\widetilde{H}_s) \in R_s[y]$; note $\deg_y \overline{P}_s = \deg_y P \ge 1$ because nonzero $y^{\mathbf{e}}$-coefficients for $\mathbf{e} \neq \mathbf{0}$ have weight at most $m-1 < d$ and lie outside $(\widetilde{H}_s)$. Partition $\cN(P) = \cN_{\mathrm{I}}(P) \sqcup \cN_{\mathrm{II}}(P)$, where $\cN_{\mathrm{I}}(P) = \{s : \overline{P}_s \text{ is reducible in } K_s[y]\}$ and $\cN_{\mathrm{II}}(P) = \{s : \overline{P}_s \text{ is irreducible in } K_s[y] \text{ yet } (\overline{P}_s)R_s[y] \text{ is not prime}\}$.

To bound $|\cN_{\mathrm{II}}(P)| \le (d-1)(d-2)$, let $I_P \subseteq A$ be the ideal generated by the $y$-coefficients of $P$ ($\gcd_A(I_P) = 1$, so $I_P = A$ or $\htid_A(I_P) \ge 2$). For $s \in \cN_{\mathrm{II}}(P)$, $(\overline{P}_s)R_s[y]$ is unmixed of height~$1$ in the CM ring $R_s[y]$~\cite[Theorem~17.6]{Mat89}, and its unique associated prime disjoint from $R_s\setminus\{0\}$ is $(\overline{P}_s)K_s[y] \cap R_s[y]$; hence it possesses a height-$1$ associated prime $\overline{\mathfrak{p}}R_s[y]$ ($\htid \overline{\mathfrak{p}} = 1$ in $R_s$), whose preimage $\mathfrak{P} \subset A$ is a height-$2$ minimal prime of $I_P$ containing $\widetilde{H}_s$. By Lemma~(lem:dehomog)(3), $\mathfrak{P}$ contains at most one $\widetilde{H}_s$ (since $(I_P)_{<d} \neq 0$ while $(\widetilde{H}_s, \widetilde{H}_{s'})_{<d} = 0$). Factoring a nonzero $y$-coefficient $f_1 = u \prod_i q_i^{a_i}$ of weight at most $m-1$ ($\deg_{\mathrm{ord}} f_1 \le m-1$) and pairing each prime factor $q_i$ with $f_{2,i} \in I_P \setminus (q_i)$ ($\deg_{\mathrm{ord}} f_{2,i} \le m$), every height-$2$ minimal prime of $I_P$ is a minimal prime of some $(q_i, f_{2,i})$. The refined B\'ezout inequality~\cite[Example~8.4.6]{Ful98} on ordinary projective closures bounds the number of such minimal primes by $\sum_i \deg_{\mathrm{ord}} q_i \cdot \deg_{\mathrm{ord}} f_{2,i} \le m(m-1) \le (d-1)(d-2)$.

Now turn to $\cN_{\mathrm{I}}(P)$. If $\deg_y P = 1$ (which covers $d=2$), then $\cN_{\mathrm{I}}(P) = \emptyset$. Assume $\deg_y P \ge 2$ and set $\hat{y}_j = y_j / z_1^{\deg y_j}$, so $P = z_1^m P_1(\widehat{X}_1,\dots,\widehat{X}_\beta,\widehat{U}_{\mathrm{comp}},\hat{y})$ where $P_1$ is $z_1$-free and irreducible with $\deg_{\mathrm{ord}} P_1 \le m \le d-1$ and $\deg_{\hat{y}} P_1 \ge 2$. Write $E_{s,0} = \Frac(\K[\widehat{X}_s]/(h_s))$ and $F_s = E_{s,0}(\widehat{X}_{\ne s}, \widehat{U}_{\mathrm{comp}})$, so $K_s = F_s(z_1)$. Applying Gauss's lemma in $F_s[z_1][\hat{y}]$ and then in $E_{s,0}[\widehat{X}_{\ne s}, \widehat{U}_{\mathrm{comp}}][\hat{y}]$, and clearing denominators in $E_{s,0}$, yields for each $s \in \cN_{\mathrm{I}}(P)$ some $D_s \in \K[\widehat{X}_s]\setminus(h_s)$ and $\widetilde{A}_s, \widetilde{B}_s \in \K[\widehat{X}_1,\dots,\widehat{X}_\beta,\widehat{U}_{\mathrm{comp}},\hat{y}]$ (both of positive $\hat{y}$-degree modulo $h_s$) satisfying $D_s P_1 \equiv \widetilde{A}_s \widetilde{B}_s \pmod{h_s}$.

For any subset $T \subseteq [\beta]$, set $K(T) = \K((\widehat{X}_j)_{j \notin T})$, $W(T) = (\widehat{X}_j)_{j \in T} \cup \widehat{U}_{\mathrm{comp}} \cup \hat{y}$, and let $t(T)$ be the number of irreducible factors of $P_1$ in $\overline{K(T)}[W(T)]$. By Gauss's lemma $P_1$ is irreducible (hence squarefree over $\overline{K(T)}$) in $K(T)[W(T)]$, $t(\emptyset) \le d-1$, and taking Galois norms over $K(T \cup \{r\})$ rules out $W(T)$-free factors, so $t(T \cup \{r\}) \le t(T)$. Greedily adjoining $r$ whenever $t$ drops reaches a set $T_0 \subseteq [\beta]$ with $|T_0| \le d-2$ and $t(T_0 \cup \{r\}) = t(T_0)$ for every $r \notin T_0$. If $t(T_0) \ge 2$, then $T_0 \subsetneq [\beta]$ (since $t([\beta]) = 1$), and unique monic factorization in $\overline{K(T_0)}[W(T_0)]$ places every factor's coefficients inside $\bigcap_{r \notin T_0} \overline{K(T_0 \cup \{r\})}(\widehat{X}_r) = K(T_0)$ by Lemma~(lem:field-int), contradicting irreducibility of $P_1$ in $K(T_0)[W(T_0)]$. Thus $t(T_0) = 1$, forcing $n' = |W(T_0)| \ge 2$.

Finally, put $m_0 = \deg_{W(T_0)} P_1 \in [2, d-1]$. Every coefficient in $\K[\widehat{X}_{\notin T_0}]$ of a degree-$m_0$ $W(T_0)$-monomial of $P_1$ has monomial weights at most $m - m_0 \le d-3 < d$, hence lies outside $(h_s)$ for every $s \notin T_0$. Thus $P_1 \bmod h_s$ retains exact $W(T_0)$-degree $m_0$, and for every $s \in \cN_{\mathrm{I}}(P)\setminus T_0$ it is reducible over $\Frac(\K[\widehat{X}_{\notin T_0}]/(h_s))$ by the cleared factorization above. By Remark~(rem:noether), some Noether form $\Phi$ of degree at most $N(d-1)$ evaluates on the $W(T_0)$-coefficients of $P_1$ to a nonzero polynomial $H_{P_1} \in \K[\widehat{X}_{\notin T_0}]\setminus\{0\}$ of ordinary degree at most $(d-1)N(d-1)$ with $h_s \mid H_{P_1}$ for all $s \in \cN_{\mathrm{I}}(P)\setminus T_0$. Because the $h_s$ lie on disjoint variable blocks and each has ordinary degree at least $2$ (Lemma~(lem:dehomog)(2)), we obtain $|\cN_{\mathrm{I}}(P)\setminus T_0| \le \lfloor \frac{1}{2}(d-1)N(d-1)\rfloor = \frac{1}{2}d(d-1)(d-2)$. Summing $|\cN_{\mathrm{II}}(P)| + |T_0| + |\cN_{\mathrm{I}}(P)\setminus T_0|$ yields $C_{\mathrm{IB}}(d) = \frac{1}{2}d(d+1)(d-2)$.

### Pointwise dichotomy for inactive pairs and closing the induction

**Theorem (Pointwise dichotomy for pairs with $B_{ij}(Y^*,C) = \emptyset$).** 
In the setting of Theorem~(thm:pre-psi) ($\delta_{Y^*} \le \bar{Y}^{*\max}$, $\delta_{\mathrm{blocks}} \le \delta^{\max}_{\mathrm{blocks}} = \delta_U + \bar{Z}^{\max}$), fix a pair $i < j$ with $B_{ij}(Y^*,C) = \emptyset$. Define
\begin{align*}
  D^{\mathrm{fr}}_{W'} &= d_{W'}(\delta^{\max}_{\mathrm{blocks}}), &
  \Delta^* &= \bigl\|C_{B,\, D'\mathbf{1}_{\le d}}(\delta_U + \bar{Y}^{*\max} + D^{\mathrm{fr}}_{W'}\mathbf{1}_{<d})\bigr\|_1,\\
  M^* &= \binom{\Delta^*+d}{d}, &
  N_{d-1} &= \binom{D^{\mathrm{fr}}_{W'} + d - 1}{d-1},\\
  T^* &= N_{d-1}\binom{M^*+d}{d-1}, &
  N_{\mathrm{all}} &= 1 + \|\bar{Z}^{\max}\|_1 + \bigl\|C_{B^\sharp_2,\, \beta d_E(\delta^{\max}_{\mathrm{blocks}})\mathbf{1}_{<d}}(\delta^{\max}_{\mathrm{blocks}})\bigr\|_1,\\
  K_{\mathrm{red}} &= \binom{N_{\mathrm{all}} + d - 1}{d-1}, &
  M_0 &= (C_{\mathrm{IB}}(d) + 1)T^* + 1,\\
  D_0 &= K_{\mathrm{red}} + M_0, &
  \tilde{\rho} &= \binom{\|\bar{Y}^{*\max}\|_1 + d}{d}\binom{D_0 + d + 1}{d}.
\end{align*}
Then either:

- $\dim\Span(T_i \triangle T_j) \le \tilde{\rho}$; or

- there is a nonempty Zariski-open $\cU^{(i,j)} \subseteq \cU_0$ such that for every $\theta \in \cU^{(i,j)}$ there exists $E_{ij}(\theta) \subseteq [\beta]$ with $|E_{ij}(\theta)| \le C_{\mathrm{IB}}(d)$ having the property that, for every $s \in [\beta]\setminus E_{ij}(\theta)$ with $P_s \nmid T_i T_j$, there is a nonempty Zariski-open $\cV^{(i,j)}_{\theta,s} \subseteq Z(\widetilde{H}_s)$ on which $\alpha = \alpha(\theta,\gamma)$ satisfies $\varphi_{W(P_s),\alpha}(T_i), \varphi_{W(P_s),\alpha}(T_j) \neq 0$ and $\dim\Span(\varphi_{W(P_s),\alpha}(T_i) \triangle \varphi_{W(P_s),\alpha}(T_j)) > D'$.

**Proof.** 
Let $\cU_1 \subseteq \cU_0$ ($\psi = \psi_{Y^*,\theta}\colon R[z_1] \to R' = R'_{Y^*,\theta}$) be a nonempty Zariski-open subset on which $\psi(F) \neq 0$ for all $F \in \cI(C)$ by~(I3)(a), $\gcd(\psi(F),\psi(F')) \in \K[z_1]$ for all non-associate $F, F' \in \cI(C)$ by~(I4), and $\psi(F)$ is reducible for all $F \in (T_i \triangle T_j) \cap R_d \setminus (Y^*)R$ by~(I3)(d) (since $B_{ij}(Y^*,C) = \emptyset$). Set $\cD_{ij}(\theta) = (\psi(T_i) \triangle \psi(T_j))\setminus \K^* z_1$. For $\theta \in \cU_1$, primality of $z_1$ in~(I3)(c) and Lemma~(lem:gcd-transfer)(c) imply that an irreducible $Q \not\sim z_1$ belongs to $\cD_{ij}(\theta)$ iff it divides $\psi(F)$ for some $F \in T_i \triangle T_j$, so $\cD_{ij}(\theta) \subseteq R'_{\le d-1}$ (degree-$d$ elements of $T_i \triangle T_j$ either lie in $(Y^*)R$, picking up a factor $z_1$, or split) and every $F \in T_i \triangle T_j$ maps into the span of degree-$\le d$ monomials in $\{z_1\} \cup \cD_{ij}(\theta)$; moreover $\widetilde{H}_s \nmid \psi(T_i)\psi(T_j)$ whenever $P_s \nmid T_i T_j$.

If $\cU_{\le} = \{\theta \in \cU_1 : \dim\Span\cD_{ij}(\theta) \le D_0\}$ is Zariski-dense in $\K^{\dim Y^*}$, then $\dim\Span\psi(T_i \triangle T_j) \le \binom{D_0+d+1}{d}$ on $\cU_{\le}$, and Lemma~(lem:eval-lifting)(i) ($V = Y^*$) gives outcome~(1).

Otherwise $\cU^{(i,j)} = \cU_1 \setminus \overline{\cU_{\le}}$ is nonempty and Zariski-open, with $\dim\Span\cD_{ij}(\theta) > K_{\mathrm{red}} + M_0$ for every $\theta \in \cU^{(i,j)}$. Fix $\theta \in \cU^{(i,j)}$. By Theorem~(thm:pre-psi)(b) and Lemma~(lem:regularization)(a) ($\delta_{V_{\mathrm{blocks}}} \le \delta_{Z_L} \le \bar{Z}^{\max}$), $\dim W'_s(\theta) \le D^{\mathrm{fr}}_{W'}$ and $\dim Z_{\mathrm{all}}(\theta) \le N_{\mathrm{all}}$, so $\dim \K[Z_{\mathrm{all}}(\theta)]_{\le d-1} \le K_{\mathrm{red}}$, and $A = \K[Z_{\mathrm{all}}(\theta)] = \K[z_1, \widetilde{X}_1,\dots,\widetilde{X}_\beta, U_{\mathrm{comp}}]$ ($\widetilde{X}_s$ a basis of $\psi(X'_s)$) satisfies the hypotheses of Theorem~(thm:db-nonprime). Pick $Q_1,\dots,Q_{M_0} \in \cD_{ij}(\theta)$ linearly independent modulo $A_{\le d-1}$. For each $u \in [M_0]$, a $B$-hull $Z_{Q_u} \subseteq R'_{\le d-1}$ of $Q_u$ over $Z_{\mathrm{all}}(\theta)$ ($B^\sharp$-lifted strong over $U'$) gives $\K[Z_{Q_u}] = A[y^{(u)}]$, so Theorem~(thm:db-nonprime) and Lemma~(lem:prime-ext) yield $|\cN(Q_u)| \le C_{\mathrm{IB}}(d)$ such that $(\widetilde{H}_s, Q_u)R'$ is prime for all $s \notin \cN(Q_u)$.

Define $E_{ij}(\theta) = \{s \in [\beta] : |\{u \in [M_0] : s \notin \cN(Q_u)\}| \le T^*\}$. Each $s \in E_{ij}(\theta)$ belongs to $\cN(Q_u)$ for at least $M_0 - T^* = C_{\mathrm{IB}}(d)T^* + 1$ indices $u$, so double counting gives
\[
  |E_{ij}(\theta)|\bigl(C_{\mathrm{IB}}(d)T^* + 1\bigr) \le \sum_{u=1}^{M_0} |\cN(Q_u)| \le C_{\mathrm{IB}}(d)M_0 < \bigl(C_{\mathrm{IB}}(d) + 1\bigr)\bigl(C_{\mathrm{IB}}(d)T^* + 1\bigr),
\]
forcing $|E_{ij}(\theta)| \le C_{\mathrm{IB}}(d)$.

Now let $s \in [\beta]\setminus E_{ij}(\theta)$ satisfy $P_s \nmid T_i T_j$, pick $Q_{u_1},\dots,Q_{u_{T^*+1}}$ with $s \notin \cN(Q_{u_r})$, and set $\cP = \Span\{Q_{u_1},\dots,Q_{u_{T^*+1}}\}$. Apply Theorem~(thm:target-surv) in $R'$ with $W = W'_s(\theta)$ ($\mu^\dagger$-, hence $B^\sharp$-lifted strong over $U'$), $H = \widetilde{H}_s$, fresh variable $z_2$, $T'_l = \psi(T_l)$ ($l \in \{i,j\}$), and $G = Q_{u_r} \notin \K[W'_s(\theta)] \subseteq A$: hypothesis~(N) holds because every $F \in (T'_i \triangle T'_j)\setminus(\K[W'_s(\theta)] \cup \{Q_{u_r}\})$ lies in $\cD_{ij}(\theta) \subseteq R'_{\le d-1}$, while $(\widetilde{H}_s)_{<d} = 0$ forces $((Q_{u_r}, \widetilde{H}_s)R')_{\deg F} = ((Q_{u_r})R')_{\deg F}$. Intersecting the $T^*+1$ nonempty open subsets of $Z(\widetilde{H}_s)$ from Theorem~(thm:target-surv)(1)--(2) with the nonempty open subset from Lemma~(lem:eval-lifting)(ii) (on which $\dim\varphi_{W'_s(\theta),\gamma}(\cP) \ge (T^*+1)/N_{d-1}$) yields a nonempty Zariski-open $\cV^{(i,j)}_{\theta,s} \subseteq Z(\widetilde{H}_s)$. For $\gamma \in \cV^{(i,j)}_{\theta,s}$, every $\varphi_{W'_s(\theta),\gamma}(Q_{u_r})$ is a degree-$\le d-1$ polynomial in $\cS_\gamma \cup \{z_2\}$ ($\cS_\gamma = \varphi_{W'_s(\theta),\gamma}(T'_i) \triangle \varphi_{W'_s(\theta),\gamma}(T'_j)$), so
\[
  \binom{M^*+d}{d-1} < \frac{T^*+1}{N_{d-1}} \le \dim\varphi_{W'_s(\theta),\gamma}(\cP) \le \binom{\dim\Span(\cS_\gamma) + d}{d-1},
\]
forcing $\dim\Span(\cS_\gamma) > M^*$. Applying Lemma~(lem:rank-lift) across $\Psi_{\theta,\gamma}$ (Theorem~(thm:pre-psi)(c); $U'' = U' + I_{\widetilde{W}'_s(\theta),\gamma}$ is $\mu^\dagger$-, hence $h_{B,\, D'\mathbf{1}_{\le d}}$-strong by~(I2) with $\delta_{U''} \le \delta_U + \bar{Y}^{*\max} + D^{\mathrm{fr}}_{W'}\mathbf{1}_{<d}$, so $\|C_{B,\, D'\mathbf{1}_{\le d}}(\delta_{U''})\|_1 \le \Delta^*$) yields $\dim\Span(\varphi_{W(P_s),\alpha(\theta,\gamma)}(T_i) \triangle \varphi_{W(P_s),\alpha(\theta,\gamma)}(T_j)) > D'$, giving outcome~(2).

**Proof (Proof of $\BS(k,d)$, Theorem~(thm:quotient-main), and Theorem~(thm:main)).** 
To prove $\BS(k,d)$ ($d \ge 2$, $k \ge 3$, $e \ge d$, $s_0 \ge 1$), apply Lemma~(lem:pointwise) at a fixed $\delta_U$. Put $C_1 = C_{\mu^*,\tilde{\rho}\mathbf{1}_{\le d}}(\delta_U)$, $n_1 = \|C_1\|_1$, $m(\delta_U) = \max(m^{\mathrm{alg}}(\delta_U, s_0), h_{\mu^*,\tilde{\rho}\mathbf{1}_{\le d}}(\delta_U))$, and
\[
  x(\delta_U) = \max\Biggl(\binom{\|\bar{Y}^{*\max}\|_1 + d}{d}\binom{\xi_{k,d-1,e}(\delta_U + \bar{Y}^{*\max}) + d + 1}{d},\;\; \binom{n_1 + d}{d}\binom{\xi^*(\delta_U + C_1) + d + 1}{d}\Biggr).
\]
Assume $\smin_S(U_i) \ge m(\delta_U)_i$ for all $i \in [e]$. Proposition~(prop:frozen) leads to three exhaustive possibilities.

First, if the procedure terminates in Branch~A ($B(Y^*,C) = \emptyset$), then $Y^* \subseteq R_{\le d-1}$ is $B_{\mathrm{out}}$-lifted strong with $\delta_{Y^*} \le \bar{Y}^{*\max}$ ($Y^* = 0$ allowed). Lemma~(lem:gen-quot-red)(ii-a) ($W = Y^*$, $G = B_{\mathrm{out}} \ge \mu_{k,d-1,e}$), $\cT(k,d-1)$, and Lemma~(lem:gen-quot-red)(iii) immediately give $\dim\Span\cI(C) \le x(\delta_U)$.

Second, if we obtain a frozen output and some inactive pair ($B_{ij}(Y^*,C) = \emptyset$) satisfies Theorem~(thm:inactive)(1), taking a $\mu^*$-hull $W \subseteq R_{\le d}$ of $\Span(T_i \triangle T_j)$ over $0$ ($\delta_W \le C_1$, $\dim W \le n_1$) and applying Lemma~(lem:gen-quot-red)(i), $\cT(k-1,d)$, and Lemma~(lem:gen-quot-red)(iii) again give $\dim\Span\cI(C) \le x(\delta_U)$.

Third, suppose we obtain a frozen output and every inactive pair satisfies Theorem~(thm:inactive)(2); we derive a contradiction. Call a pair $i < j$ *active* if $B_{ij}(Y^*,C) \neq \emptyset$ (with bad anchor set $\cH^{i,j}_{\mathrm{bad}}$ of size at most $C_0$ from Theorem~(thm:active-pairs)) and *inactive* otherwise (with open set $\cU^{(i,j)} \subseteq \cU_0$ from Theorem~(thm:inactive)(2)). For each $s \in [\beta]$, let $\cO_s \subseteq Z(\widehat{P}_s)$ be the nonempty Zariski-open intersection of $\{\alpha \in Z(\widehat{P}_s) : \varphi_{W(P_s),\alpha}(T_r) \neq 0\}$ over all $r \in [k]$ with $P_s \nmid T_r$ (as in Theorem~(thm:target-surv)(1)) and of Theorem~(thm:active-pairs)'s open subset of $Z(\widehat{P}_s)$ over all active pairs $i < j$ with $P_s \nmid T_i T_j$ and $P_s \notin \cH^{i,j}_{\mathrm{bad}}$. Lemma~(lem:open-pullback) produces a nonempty Zariski-open $\cW_s \subseteq \cU_0$. Choose a single point
\[
  \theta_* \in \bigcap_{\text{inactive } i < j} \cU^{(i,j)} \;\cap\; \bigcap_{s=1}^\beta \cW_s \subseteq \cU_0.
\]
At $\theta_*$, the combined bad set $\cH_{\mathrm{bad}} = \bigcup_{\text{active } i<j} \cH^{i,j}_{\mathrm{bad}} \cup \bigcup_{\text{inactive } i<j} \{P_s : s \in E_{ij}(\theta_*)\}$ has cardinality at most $\binom{k}{2}\max(C_0, C_{\mathrm{IB}}(d)) = \beta - 1 < \beta$, while $P_1,\dots,P_\beta$ are pairwise non-associate (if $P_v = \lambda P_u$ for $u < v$, then $\frac{1}{2}P_u + \frac{1}{2\lambda}P_v = P_u$ violates Theorem~(thm:anchors)(3)). Choose $s_* \in [\beta]$ with $P_{s_*} \notin \cH_{\mathrm{bad}}$, set $S_{\mathrm{surv}} = \{r \in [k] : P_{s_*} \nmid T_r\}$ ($\emptyset \subsetneq S_{\mathrm{surv}} \subsetneq [k]$ since $P_{s_*} \in \cI(C)$ and $C$ is simple), and pick
\[
  \gamma_* \in \bigl\{\gamma \in Z(\widetilde{H}_{s_*}) : \alpha(\theta_*,\gamma) \in \cO_{s_*}\bigr\} \;\cap\; \bigcap_{\substack{i < j \text{ in } S_{\mathrm{surv}}\\ (i,j) \text{ inactive}}} \cV^{(i,j)}_{\theta_*, s_*},
\]
a finite intersection of nonempty Zariski-open subsets of the irreducible hypersurface $Z(\widetilde{H}_{s_*})$. At $\alpha_* = \alpha(\theta_*,\gamma_*) \in Z(\widehat{P}_{s_*})$, the graded homomorphism $\Phi = \varphi_{W(P_{s_*}),\alpha_*}|_R\colon R \to \overline{R} = R[y]/I_{W(P_{s_*}),\alpha_*}$ annihilates every gate outside $S_{\mathrm{surv}}$, keeps every gate in $S_{\mathrm{surv}}$ nonzero ($\alpha_* \in \cO_{s_*}$), and satisfies $\dim\Span(\Phi(T_i) \triangle \Phi(T_j)) > D'$ for every pair $i < j$ in $S_{\mathrm{surv}}$ (via $\cO_{s_*}$ for active pairs and $\cV^{(i,j)}_{\theta_*,s_*}$ for inactive pairs). Lemma~(lem:surviving-sub) produces $3 \le |J| \le k-1$ ($k \ge 4$) and a simple minimal homogeneous $\Sigma^{|J|}\Pi\Sigma\Pi^d$ identity in the $\mu^*$- (hence $\mu_{|J|,d,e}$-) strong ring $\overline{R}$ (Lemma~(lem:WF)) whose factor span exceeds $D' \ge \xi^*(\delta_U + \delta^{\max}_W) \ge \xi_{|J|,d,e}(\delta_U + \delta_{W(P_{s_*})})$, contradicting $\cT(|J|,d)$.

This rules out the third possibility and proves $\BS(k,d)$. By lexicographic induction on $(d,k) \in \N_{\ge 1} \times \N_{\ge 2}$ from Proposition~(prop:base-k2) ($k=2$) via Theorem~(thm:outer) (invoking $\BS(k,d)$ when $d \ge 2$), Theorem~(thm:quotient-main) holds for all $d \ge 1$, $k \ge 2$, and $e \ge d$. Finally, for $k \ge 3$ and $d \ge 1$, put $R(k,d) = \xi_{k,d,d}(\mathbf{0})$. By Section~1.1 we may assume $\K = \C$, Proposition~(prop:homog)(1) produces $\Phi^{\hom}$ in $S = \C[x_1,\dots,x_n,z]$, Theorem~(thm:quotient-main) at $e=d$ and $U=0$ ($\smin_S(0) = \infty$) bounds $\dim_{\C}\Span_{\C}\cI(\Phi^{\hom}) \le R(k,d)$, and Proposition~(prop:homog)(2) establishes Theorem~(thm:main).

## Verification and Acknowledgments

The language models Gemini 4 Carbon, Gemini 4 Neon, Claude Fable 5.2, and Claude Opus 5.5 did the heavy lifting on both the proof and the prose; the author claims no mastery of the subject.

## References

- **[AH20]** Tigran Ananyan and Melvin Hochster,
*Small subalgebras of polynomial rings and Stillman's conjecture*,
J. Amer. Math. Soc. **33** (2020), no.~1, 291--309,
`doi:10.1090/jams/932`, `arXiv:1610.09268`.

- **[BCN11]** Laurent Bus\'e, Guillaume Ch\`eze, and Salah Najib,
*Noether forms for the study of non-composite rational functions and their spectrum*,
Acta Arith. **147** (2011), no.~3, 217--231,
`doi:10.4064/aa147-3-2`, `arXiv:0906.2925`.

- **[BMS13]** Malte Beecken, Johannes Mittmann, and Nitin Saxena,
*Algebraic independence and blackbox identity testing*,
Inform. and Comput. **222** (2013), 2--19,
`arXiv:1102.2789`.
(Conjecture~28 and Theorem~2 follow the journal numbering; they correspond to Conjecture~20 and Theorem~3 in `arXiv:1102.2789`.)

- **[DGOS18]** Zeev Dvir, Ankit Garg, Rafael Oliveira, and J\'ozsef Solymosi,
*Rank bounds for design matrices with block entries and geometric applications*,
Discrete Anal. **2018**, Paper No.~5, 24~pp.,
`doi:10.19086/da.3118`, `arXiv:1610.08923`.

- **[DS07]** Zeev Dvir and Amir Shpilka,
*Locally decodable codes with two queries and polynomial identity testing for depth 3 circuits*,
SIAM J. Comput. **36** (2007), no.~5, 1404--1434.

- **[Eis95]** David Eisenbud,
*Commutative Algebra with a View Toward Algebraic Geometry*,
Graduate Texts in Mathematics, vol.~150, Springer-Verlag, New York, 1995.

- **[Ful98]** William Fulton,
*Intersection Theory*,
2nd ed., Springer-Verlag, Berlin, 1998.

- **[GOS24]** Abhibhav Garg, Rafael Oliveira, and Akash Kumar Sengupta,
*Uniform bounds on product Sylvester--Gallai configurations*,
41st International Symposium on Computational Geometry (SoCG 2025),
LIPIcs, vol.~332, Paper~52, `doi:10.4230/LIPIcs.SoCG.2025.52`;
item numbers refer to the full version, ECCC TR25-037.

- **[GOS25]** Abhibhav Garg, Rafael Oliveira, and Akash Kumar Sengupta,
*Rank bounds and PIT for $\Sigma^3\Pi\Sigma\Pi^d$ circuits via a non-linear Edelstein--Kelly theorem*,
66th Annual IEEE Symposium on Foundations of Computer Science (FOCS 2025),
`doi:10.1109/FOCS63196.2025.00114`, `arXiv:2504.14729`;
item numbers refer to `arXiv:2504.14729`.

- **[GOSSS26]** Abhibhav Garg, Rafael Oliveira, Akash Kumar Sengupta, Nir Shalmon, and Amir Shpilka,
*Rank bounds and polynomial-time PIT for $\Sigma^k\Pi\Sigma\Pi^2$ circuits*,
41st Computational Complexity Conference (CCC 2026),
LIPIcs, vol.~383, Paper~17, `doi:10.4230/LIPIcs.CCC.2026.17`;
section numbers refer to the full version, ECCC TR26-084.

- **[Gup14]** Ankit Gupta,
*Algebraic geometric techniques for depth-4 PIT \& Sylvester--Gallai conjectures for varieties*,
Electronic Colloquium on Computational Complexity (ECCC), TR14-130 (2014).

- **[KS09]** Neeraj Kayal and Shubhangi Saraf,
*Blackbox polynomial identity testing for depth 3 circuits*,
50th Annual IEEE Symposium on Foundations of Computer Science (FOCS 2009), pp.~198--207.

- **[Mat89]** Hideyuki Matsumura,
*Commutative Ring Theory*,
Cambridge Studies in Advanced Mathematics, vol.~8, Cambridge University Press, Cambridge, 1989.

- **[Noe22]** Emmy Noether,
*Ein algebraisches Kriterium f\"ur absolute Irreduzibilit\"at*,
Math. Ann. **85** (1922), 26--33.

- **[OS24]** Rafael Oliveira and Akash Kumar Sengupta,
*Strong algebras and radical Sylvester--Gallai configurations*,
Proceedings of the 56th Annual ACM Symposium on Theory of Computing (STOC 2024), pp.~95--105,
`doi:10.1145/3618260.3649617`, `arXiv:2310.03993`;
item numbers refer to `arXiv:2310.03993`.

- **[PS21]** Shir Peleg and Amir Shpilka,
*Polynomial time deterministic identity testing algorithm for $\Sigma^{[3]*\Pi\Sigma\Pi^{[2]}$ circuits via Edelstein--Kelly type theorem for quadratic polynomials},
Proceedings of the 53rd Annual ACM SIGACT Symposium on Theory of Computing (STOC 2021), pp.~259--271,
`doi:10.1145/3406325.3451013`.

- **[Rup86]** Wolfgang Ruppert,
*Reduzibilit\"at ebener Kurven*,
J. Reine Angew. Math. **369** (1986), 167--191,
\nolinkurl{doi:10.1515/crll.1986.369.167}.

- **[SS13]** Nitin Saxena and C. Seshadhri,
*From Sylvester--Gallai configurations to rank bounds: Improved blackbox identity test for depth-3 circuits*,
J. ACM **60** (2013), no.~5, Art.~33, 33~pp.
