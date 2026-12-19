# Constant Algebraic Rank Bounds for Simple Minimal Σ^kΠΣΠ^d Identities in Characteristic Zero

- **Author:** Linh V. H. Le (`Unaffiliated, USA`, ORCID `0009-0009-4743-5806`)
- **Repository:** <https://github.com/linh-math-proofs/garg-oliveira-sengupta-shalmon-shpilka-2504-14729-spsp43>
- **Source problem:** arXiv:2504.14729
- **Zenodo DOI:** <https://doi.org/10.5281/zenodo.25264245>
- **Canonical files:** [`RESEARCH_NOTE.pdf`](RESEARCH_NOTE.pdf) · [`RESEARCH_NOTE.tex`](RESEARCH_NOTE.tex) · [`CITATION.cff`](CITATION.cff)

---
## Abstract

We prove that there exists $R\colon \N \times \N \to \N$ such that over every field $\K$ of characteristic zero and in any number of variables, every simple minimal $\Sigma^k\Pi\Sigma\Pi^d$ identity $\sum_{i=1}^k \prod_{j=1}^{m_i} P_{i,j} \equiv 0$ ($\deg P_{i,j} \le d$) satisfies $\trdeg_{\K}\{P_{i,j}\} \le R(k,d)$ and $\dim_{\K}\Span_{\K}\{P_{i,j}\} \le \binom{R(k,d)+d}{d}$. This resolves the open problem of Garg, Oliveira, and Sengupta (FOCS 2025) and Garg, Oliveira, Sengupta, Shalmon, and Shpilka (CCC 2026), settles the qualitative characteristic-zero case of Conjecture~28 of Beecken, Mittmann, and Saxena (2013) (including $R(4,3) < \infty$), and gives deterministic polynomial-time black-box polynomial identity testing for fixed $(k,d)$. Conversely, constant-sparsity families refute Gupta's colored radical Sylvester--Gallai conjectures at $c=1$ outside $d=1$ and $(3,2)$, including mixed degrees $\le d$ at $k=3$ and $d\ge 3$. Our proof uses lexicographic induction on $(d,k)$ inside Ananyan--Hochster strong quotient rings, combining a priority-core reduction, a terminating disjoint-block construction, bounded-dimension factorial closure, and a unified cubic non-primality bound.

\setcounter{tocdepth}{1}

## Main theorem, counterexamples, and reduction to \texorpdfstring{$\C$
{C}}

A central structural program in algebraic complexity theory seeks constant rank bounds for simple minimal identities computed by bounded top- and bottom-fan-in depth-4 algebraic circuits, known as $\Sigma^k\Pi\Sigma\Pi^d$ circuits. Beecken, Mittmann, and Saxena~\cite[Theorem~2 and Conjecture~28]{BMS13} showed that a transcendence-degree bound depending only on $(k,d)$ yields deterministic polynomial-time black-box polynomial identity testing (PIT) for $\Sigma^k\Pi\Sigma\Pi^d$ circuits. Over fields of characteristic zero, prior work settled the linear case $d=1$ for all $k$ via linear Sylvester--Gallai theorems of Dvir and Shpilka~\cite{DS07}, Kayal and Saraf~\cite{KS09}, and Saxena and Seshadhri~\cite{SS13}; the case $(k,d)=(3,2)$ by Peleg and Shpilka~\cite{PS21}; the three-gate case $k=3$ for arbitrary $d$ by Garg, Oliveira, and Sengupta~\cite{GOS25b} (via an abstract non-linear Edelstein--Kelly theorem whose mixed-degree formulation fails for $d\ge 3$; see Proposition~(prop:rsg-counterexample)(b)); and the quadratic case $d=2$ for arbitrary $k$ by Garg, Oliveira, Sengupta, Shalmon, and Shpilka~\cite{GOSSS26}. Both Garg, Oliveira, and Sengupta~\cite[Section~8]{GOS25b} and Garg, Oliveira, Sengupta, Shalmon, and Shpilka~\cite[Section~1.3]{GOSSS26} (Section~1.3.4 in the CCC~2026 version) highlighted as their main open problem a full resolution of~\cite[Conjecture~28]{BMS13}: proving algebraic rank bounds for simple minimal $\Sigma^k\Pi\Sigma\Pi^d$ identities depending only on $k$ and $d$, with $(k,d)=(4,3)$ as the first open frontier.

We resolve this problem unconditionally for all $k$ and $d$ over every field of characteristic zero, and simultaneously establish sharp counterexamples to the purely radical-incidence Sylvester--Gallai approach of Gupta~\cite{Gup14}.

### Main theorem, PIT corollary, and counterexamples

Let $\K$ be a field of characteristic zero and let $k,d \in \N = \{0,1,2,\dots\}$. For an integer $n \ge 1$, a *$\Sigma^k\Pi\Sigma\Pi^d$ algebraic circuit* over $\K[x_1,\dots,x_n]$ is an expression
\[
  \Phi(x_1,\dots,x_n) = \sum_{i=1}^{k} T_i(x) = \sum_{i=1}^{k} \prod_{j=1}^{m_i} P_{i,j}(x) \in \K[x_1,\dots,x_n],
\]
where each multiplication gate $T_i = \prod_{j=1}^{m_i} P_{i,j}$ ($m_i \ge 0$, with the empty product equal to $1$) is a product of nonzero polynomials $P_{i,j} \in \K[x_1,\dots,x_n]\setminus\{0\}$ of total degree $\deg(P_{i,j}) \le d$. Such a circuit computing the zero polynomial ($\Phi \equiv 0$) is a *$\Sigma^k\Pi\Sigma\Pi^d$ identity*. It is *simple* if $\gcd_{\K[x_1,\dots,x_n]}(T_1,\dots,T_k) = 1$ (vacuous for $k=0$), and *minimal* if no proper nonempty subset $S \subsetneq \{1,\dots,k\}$ satisfies $\sum_{i \in S} T_i \equiv 0$. The *algebraic rank* of $\Phi$ is
\[
  \rank(\Phi) = \trdeg_{\K}\{P_{i,j} : 1 \le i \le k,\; 1 \le j \le m_i\}.
\]

**Theorem (Rank bound depending only on $k$ and $d$).** 
There exists a function $R\colon \N \times \N \to \N$, independent of the characteristic-zero field $\K$ and the number of variables $n$, such that for every field $\K$ with $\chark(\K)=0$, every integer $n \ge 1$, and every simple and minimal $\Sigma^k\Pi\Sigma\Pi^d$ identity $\Phi(x_1,\dots,x_n) = \sum_{i=1}^k \prod_{j=1}^{m_i} P_{i,j} \equiv 0$ over $\K[x_1,\dots,x_n]$ with $\deg(P_{i,j}) \le d$,
\begin{equation}
  \trdeg_{\K}\{P_{i,j}\} \le R(k,d) \qquad\text{and}\qquad \dim_{\K}\Span_{\K}\{P_{i,j}\} \le \binom{R(k,d)+d}{d}.
\end{equation}
In particular, $R(4,3) < \infty$.

\begin{remark*}
Theorem~(thm:main) settles the qualitative characteristic-zero case of~\cite[Conjecture~28]{BMS13} (Conjecture~20 in `arXiv:1102.2789`), in the form posed in~\cite{GOS25b} and~\cite{GOSSS26}, by self-contained induction from $k=2$ without importing the $k=3$ or $d=2$ cases. In characteristic zero, Beecken, Mittmann, and Saxena~\cite{BMS13} ask further for a bound polynomial in $kd$, whereas $R(k,d)$ here is primitive-recursive of Stillman tower type; in positive characteristic, dependence on the product fan-in $s$ is unavoidable (Section~5.1 of `arXiv:1102.2789`). Conversely, Proposition~(prop:rsg-counterexample) disproves Gupta's colored radical Sylvester--Gallai conjectures~\cite[Conjectures~1, 30, 31, 32, and Section~6]{Gup14} across every $(k,d)$ outside $d=1$ and $(k,d)=(3,2)$. In particular, Proposition~(prop:rsg-counterexample)(b) at $k=3, d\ge 3$ is a $3$-sparse $d$-Edelstein--Kelly configuration under~\cite[Definition~1.2]{GOS25b} (and, after adjoining a fresh variable $z$, under~\cite[Definition~3.5]{GOS25b} over $U=0$) of unbounded span, showing that~\cite[Conjecture~1.3, Theorem~1.4, and Theorem~1.7]{GOS25b} fail as stated for mixed degrees $\le d$, while the circuit-level $k=3$ rank bound~\cite[Corollary~1.5]{GOS25b} holds unconditionally by Theorem~(thm:main).

A companion computer-checked Lean formalization (archived at the DOI in the closing note) verifies Theorem~(thm:main-quot) for all $1 \le d \le 3$ and $k \ge 2$, and hence Theorem~(thm:main) at the first open frontier $(k,d)=(4,3)$, taking the published prerequisite packages of~\cite{AH20}, \cite{OS24}, and~\cite{GOS25a,GOS25b} as explicit hypotheses and replacing general Noether forms at $d \le 3$ by elementary quadratic and cubic specialization bounds. The extension to arbitrary $d \ge 4$, Corollary~(cor:pit), and Proposition~(prop:rsg-counterexample) are proved analytically below.
\end{remark*}

**Corollary (Deterministic polynomial-time black-box PIT).** 
Fix integers $k,d \ge 1$ and a field $\K$ of characteristic zero. For $s \ge 1$, let $R_d(k,s)$ be the least integer $r$ such that every simple minimal $\Sigma^k\Pi\Sigma\Pi^d$ identity with product fan-in $s$ has algebraic rank strictly less than $r$. Setting $r = R(k,d)+1$, there is a deterministic black-box polynomial identity test for $\Sigma^k\Pi\Sigma\Pi^d$ circuits in $n$ variables of product fan-in at most $s$ running in time $\poly(d\, r\, s\, n)^{d^2 k r} = \poly(n,s)$.

**Proof.** 
By~\cite[Theorem~2]{BMS13} (Theorem~3, Section~5.3, and Appendix~D.2 of `arXiv:1102.2789`), for $r = R_d(k,s)$ over characteristic zero there is a deterministic black-box identity test of time complexity $\poly(d\, r\, s\, n)^{d^2 k r}$. Its proof uses $r$ only as a construction parameter and through hypothesis~(2) of Lemma~21 of `arXiv:1102.2789`,
\[
  \rank\bigl(\varphi(\simc(C_I))\bigr) \ge \min\bigl\{\rank(\simc(C_I)),\, R_d(k,s)\bigr\},
\]
which holds whenever $r \ge R_d(k,s)$, by faithfulness on a subset of transcendence degree $\min\{\rank(\simc(C_I)), r\}$. Padding gates with factors $1$ preserves simplicity, minimality, and rank, so Theorem~(thm:main) gives $r = R(k,d)+1 \ge R_d(k,s)$ for every $s \ge 1$.

Before outlining the proof of Theorem~(thm:main), we exhibit the structural obstruction that rules out purely radical-incidence approaches. In a simple minimal circuit identity $\sum_{i=1}^k T_i = 0$, every choice of $k-1$ factors from $k-1$ distinct gates forces the product of the remaining gate into their ideal, and hence into their radical. Gupta~\cite{Gup14} conjectured that radical incidence alone bounds the rank of $k$ families of forms of degree at most $d$. The next proposition shows that this fails whenever $d \ge 2$ and $(k,d) \neq (3,2)$: radical membership allows extraneous variables $x_i$ to appear with a factor already inside the radical of the other families, whereas the algebraic identity $\sum_{i=1}^k T_i = 0$ forbids them.

**Proposition (Counterexamples to colored radical Sylvester--Gallai).** 
Let $\K$ be a field of characteristic zero and let $N \ge 1$ be an integer.

- \textup{(Equi-degree $d$ for all $k \ge 4$ and $d \ge 2$.)} In $\K[a,b,w,x_1,\dots,x_N]$, define $k$ finite sets of $3$-sparse homogeneous forms of exact degree $d$ by
\begin{align*}
  \cF_j &= \bigl\{Q_j = a^d + b^{d-1} w + j b^d\bigr\} \quad (1 \le j \le k-1), \\
  \cF_k &= \bigl\{C_i = a^d + b^{d-1} x_i : 1 \le i \le N\bigr\}.
\end{align*}
All $N+k-1$ forms in $\bigsqcup_{j=1}^k \cF_j$ are irreducible over $\overline{\K}$ and pairwise non-associate. For every choice of $P^{(1)},\dots,P^{(k-1)}$ from $k-1$ distinct sets among $\cF_1,\dots,\cF_k$, every $P$ in the remaining set satisfies $P \in \sqrt{(P^{(1)},\dots,P^{(k-1)})}$ (satisfying~\cite[Conjectures~1, 31, 32, and Section~6]{Gup14} at $c=1$, as well as $V_{\R}(P^{(1)},\dots,P^{(k-1)}) \subseteq V_{\R}(P)$ when $\K=\R$). Yet
\[
  \trdeg_{\K}\Bigl(\bigcup_{j=1}^k \cF_j\Bigr) = \dim_{\K}\Span_{\K}\Bigl(\bigcup_{j=1}^k \cF_j\Bigr) = N+2.
\]

- \textup{(Mixed degrees $\le d$ for all $k \ge 3$ and $d \ge 3$.)} In $\K[a_1,\dots,a_{k-1},x_1,\dots,x_N]$, define $k$ finite sets of $k$-sparse homogeneous forms of degree at most $d$ by
\[
  \cF_j = \{a_j\} \;\; (1 \le j \le k-1),
  \qquad
  \cF_k = \Bigl\{C_i = \sum_{r=1}^{k-1} a_r^d + a_1^{d-2} a_2 x_i : 1 \le i \le N\Bigr\}.
\]
All $N+k-1$ forms are irreducible over $\overline{\K}$ and pairwise non-associate. For every choice of $P^{(1)},\dots,P^{(k-1)}$ from $k-1$ distinct sets, every $P$ in the remaining set satisfies $P \in \sqrt{(P^{(1)},\dots,P^{(k-1)})}$ (satisfying~\cite[Conjectures~1, 30, 31, 32, and Section~6]{Gup14} at $c=1$,~\cite[Definition~1.2]{GOS25b} at $k=3$, and real zero-set containment when $\K=\R$). Yet
\[
  \trdeg_{\K}\Bigl(\bigcup_{j=1}^k \cF_j\Bigr) = \dim_{\K}\Span_{\K}\Bigl(\bigcup_{j=1}^k \cF_j\Bigr) = N+k-1.
\]

- \textup{(Exact degrees $(d_1,d_2,d_3)$ at $k=3$ for all $1 \le d_1 \le d_2$ and $d_3 \ge d_1+d_2+1$.)} In $\K[a,b,w,x_1,\dots,x_N]$, set $e_0 = d_3 - d_1 - d_2 - 1 \ge 0$ and define three finite sets of $8$-sparse homogeneous forms of exact degrees $d_1, d_2, d_3$ by
\begin{align*}
  \cF_1 &= \bigl\{P = a^{d_1} + b w^{d_1-1}\bigr\},
  \qquad
  \cF_2 = \bigl\{Q = b^{d_2} - a w^{d_2-1}\bigr\}, \\
  \cF_3 &= \bigl\{C_i = b^{d_3-d_2} Q + a^{d_3-d_1} P + a^{e_0} P Q x_i : 1 \le i \le N\bigr\}.
\end{align*}
All $N+2$ forms are irreducible over $\overline{\K}$ and pairwise non-associate. For every pair from two distinct sets, every form in the remaining set lies in its radical (with real zero-set containment when $\K=\R$). Yet
\[
  \trdeg_{\K}(\cF_1 \cup \cF_2 \cup \cF_3) = \dim_{\K}\Span_{\K}(\cF_1 \cup \cF_2 \cup \cF_3) = N+2.
\]

**Proof.** 
In all three parts, membership $P \in \sqrt{I}$ yields $P^m \in I$ for some $m \ge 1$ and immediately implies $V_{\R}(I) \subseteq V_{\R}(P)$ when $\K=\R$.

For~(a), since $d-1 \ge 1$, the forms $Q_j = b^{d-1} w + (a^d + j b^d)$ and $C_i = b^{d-1} x_i + a^d$ are homogeneous of degree $d$ and linear in $w$ and $x_i$, respectively, with coefficients coprime in $\overline{\K}[a,b]$ (as $b \nmid a^d$). Hence all $N+k-1$ forms are irreducible over $\overline{\K}$; distinct $b^d$-coefficients $1,\dots,k-1$ and distinct variables $w,x_1,\dots,x_N$ make them pairwise non-associate.

Any ideal $I = (P^{(1)},\dots,P^{(k-1)})$ chosen from $k-1 \ge 3$ distinct sets contains at least two forms $Q_r, Q_s$ with $1 \le r < s \le k-1$. Then $(s-r)b^d = Q_s - Q_r \in I$ places $b \in \sqrt{I}$, whence $a^d = Q_r - b^{d-1} w - r b^d \in (Q_r, b) \subseteq \sqrt{I}$, placing every $Q_j$ and $C_i$ in $(a,b) \subseteq \sqrt{I}$. Setting $y_0 = Q_2 - Q_1 = b^d$, $y_1 = Q_1 - y_0 = a^d + b^{d-1} w$, and $y_{1+i} = C_i$ ($1 \le i \le N$), we have $Q_j = y_1 + j y_0$ and
\[
  \det \frac{\partial(y_0,y_1,y_2,\dots,y_{N+1})}{\partial(b,w,x_1,\dots,x_N)} = d\, b^{(N+2)(d-1)} \neq 0.
\]
Therefore $y_0,\dots,y_{N+1}$ are algebraically (hence linearly) independent over $\K$, giving $\trdeg_{\K} = \dim_{\K}\Span_{\K} = N+2$.

For~(b), each $a_j$ is linear. Since $d-2 \ge 1$ and $k-1 \ge 2$, each $C_i = (a_1^{d-2} a_2) x_i + \sum_{r=1}^{k-1} a_r^d$ is homogeneous of degree $d$ and linear in $x_i$ with coprime coefficients in $\overline{\K}[a_1,\dots,a_{k-1}]$ (as $\gcd(a_1^{d-2} a_2,\allowbreak \sum_{r=1}^{k-1} a_r^d) = 1$). Hence all $N+k-1$ forms are irreducible over $\overline{\K}$ and pairwise non-associate.

For radical membership in~(b), omitting $\cF_k$ yields $(a_1,\dots,a_{k-1}) \ni C_i$, while omitting $\cF_j$ ($1 \le j \le k-1$) yields $I = (\{a_r : r \in [k-1]\setminus\{j\}\},\, C_i)$, which contains $a_1$ or $a_2$ because $k-1 \ge 2$; hence $a_j^d \equiv C_i \equiv 0 \pmod{I}$ and $a_j \in \sqrt{I}$. (At $k=3$, adjoining a fresh variable $z$ satisfies $z \prod_{i=1}^N C_i \in (a_1,a_2)$ and $z a_{3-j} \in \sqrt{(a_j, C_i)}$ for~\cite[Definition~3.5]{GOS25b} over $U=0$.) The Jacobian determinant
\[
  \det \frac{\partial(a_1,\dots,a_{k-1},C_1,\dots,C_N)}{\partial(a_1,\dots,a_{k-1},x_1,\dots,x_N)} = (a_1^{d-2} a_2)^N \neq 0
\]
yields $\trdeg_{\K} = \dim_{\K}\Span_{\K} = N+k-1$.

For~(c), $P$ and $Q$ are homogeneous of degrees $d_1, d_2 \ge 1$ and linear in $b$ and $a$, respectively, with coefficients $w^{d_1-1}$ and $-w^{d_2-1}$ coprime to $a^{d_1}$ and $b^{d_2}$, hence irreducible over $\overline{\K}$. They are non-associate (if $d_1 = d_2 = 1$ then $a+b \not\sim b-a$; if $d_1 = d_2 \ge 2$ then $\deg_a P = d_1 > 1 = \deg_a Q$), and $P(a,0,w) = a^{d_1}$ and $Q(0,b,w) = b^{d_2}$ show that $P \not\sim b$ and $Q \not\sim a$.

Put $F = b^{d_3-d_2} Q + a^{d_3-d_1} P$. We have $F(0,b,w) = b^{d_3} \neq 0$ (so $a \nmid F$), $F \equiv b^{d_3-d_2} Q \not\equiv 0 \pmod{P}$, and $F \equiv a^{d_3-d_1} P \not\equiv 0 \pmod{Q}$, so $\gcd_{\overline{\K}[a,b,w]}(a^{e_0} P Q, F) = 1$. Thus each $C_i = (a^{e_0} P Q) x_i + F$ is homogeneous of degree $d_3 > d_2$ and irreducible over $\overline{\K}$, and all $N+2$ forms are pairwise non-associate.

To check radical membership in~(c), note first that $C_i \in (P,Q)$. Next,
\[
  (Q - b^{d_2})^{d_1} = (-1)^{d_1} a^{d_1} w^{d_1(d_2-1)} = (-1)^{d_1}(P - b w^{d_1-1}) w^{d_1(d_2-1)} \in (P, b)
\]
gives $Q^{d_1} \in (P, b)$, whence $Q^{d_1(d_3-d_2)+1} \in (P, b^{d_3-d_2} Q) = (P, C_i)$. Symmetrically, $(P - a^{d_1})^{d_2} = b^{d_2} w^{d_2(d_1-1)} \in (Q, a)$ gives $P^{d_2} \in (Q, a)$ and $P^{d_2(d_3-d_1)+1} \in (Q, a^{d_3-d_1} P) = (Q, C_i)$. Finally, the Jacobian determinant
\[
  \det \frac{\partial(P,Q,C_1,\dots,C_N)}{\partial(a,b,x_1,\dots,x_N)}
  = \bigl(d_1 d_2 a^{d_1-1} b^{d_2-1} + w^{d_1+d_2-2}\bigr)\bigl(a^{e_0} P Q\bigr)^N \neq 0
\]
establishes $\trdeg_{\K} = \dim_{\K}\Span_{\K} = N+2$.

\medskip
\noindent**Proof architecture.**
To prove Theorem~(thm:main), we first reduce from an arbitrary field of characteristic zero to homogeneous identities over $\C$ (Section~(sec:homog)) and work inside Ananyan--Hochster strong quotient rings $R = S/(U)$, where we formulate the inductive quotient-ring theorem $\cT(k,d)$ (Theorem~(thm:main-quot)). We induct lexicographically on $(d,k)$ from the trivial base case $k=2$, preserving the vanishing circuit identity $\sum_{i=1}^k T_i = 0$ across every graded quotient. At step $(d,k)$, an outer priority-core and projective pseudo-distance dichotomy (Theorem~(thm:outer-dichotomy)) either merges two gates to invoke $\cT(k-1,d)$, quotients by a strong isolated degree-$d$ factor to contradict $\cT(|J|,d)$ for $3 \le |J| \le k-1$, or covers all degree-$d$ factors within bounded pseudo-distance of a bounded-dimension space $V$---closing $d=1$ directly and reducing $d \ge 2$ to the bounded-strength statement $\BS(k,d)$ (Theorem~(thm:outer-reduction)).

Inside $\BS(k,d)$, a terminating lexicographic descent in $R_{\le d-1}$ (Proposition~(prop:frozen)) either halts in Branch~A with a space $Y^* \subseteq R_{\le d-1}$ destroying all absolutely irreducible degree-$d$ factors (dropping to $\cT(k,d-1)$) or produces a frozen output: a base $Y^*$ together with $\beta$ pairwise disjoint, lifted-strong blocks $X_1,\dots,X_\beta$ over $Y^*$ hosting absolutely irreducible degree-$d$ anchors $H_1,\dots,H_\beta$.

Passing to a general graded quotient $\psi = \varphi_{Y^*,\theta}\colon R[z_1] \to R'_\theta = R[z_1]/I_{Y^*,\theta}$ turns these anchors into disjoint-block forms $\widetilde{H}_s \in \K[z_1,\psi(X_s)]_d \setminus (z_1)$. In $R'_\theta$, a unified pairwise dichotomy (Theorem~(thm:unified-dichotomy)) combines a disjoint-block Jacobian bound (Lemma~(lem:jacobian)), unconditional bounded-dimension factorial closure (Lemma~(lem:factorial-closure)), and an explicit cubic disjoint-block non-primality bound $C^*_{\mathrm{IB}}(d) = \tfrac{1}{2}(d-1)(d+1)(d+2)$ across all degrees $1 \le m \le d$ (Theorem~(thm:cib)): unless some pair of gates has bounded symmetric difference (merging to $\cT(k-1,d)$ in Branch~B), a single surviving anchor $\widetilde{H}_{s_*}$ and a targeted quotient $\varphi_{V_{s_*}(\theta_*),\gamma_*}$ on the hypersurface $Z(\widetilde{H}_{s_*})$ annihilate at least one gate while keeping every surviving pairwise symmetric difference above the inductive bound, contradicting $\cT(|J|,d)$. Figure~(fig:arch) summarizes this induction.

\begin{figure}[t]
\centering
\begin{tikzpicture}[
  xscale=0.84, yscale=0.95,
  box/.style={draw, rounded corners=2pt, align=center, font=\scriptsize, inner sep=2.5pt, fill=blue!4},
  win/.style={draw, rounded corners=2pt, align=center, font=\scriptsize, inner sep=2.5pt, fill=green!7},
  contra/.style={draw, rounded corners=2pt, align=center, font=\scriptsize, inner sep=2.5pt, fill=red!6},
  arr/.style={-{Stealth[length=4pt]}, semithick}
]
  \node[box, anchor=west] (T) at (0,0) {$\cT(k,d)$ in $R=S/(U)$\\lex on $(d,k)$, base $k=2$};
  \node[box, anchor=west] (O) at (4.1,0) {Outer Dichotomy (Thm.~(thm:outer-dichotomy))\\core $V^{\mathrm{core}}$ + $\psdist_d$ cover};
  \draw[arr] (T.east) -- (O.west);

  \node[win, anchor=west] (O1) at (9.3, 0.98) {(1) Low pair $\to \cT(k{-}1,d)$};
  \node[contra, anchor=west] (O2) at (9.3, 0.0) {(2) Isolated $H$: $R/(H)\Rightarrow\!\Leftarrow \cT(|J|,d)$};
  \node[box, anchor=west] (O3) at (9.3, -0.98) {(3) $\psdist_d < s^*$: $d{=}1$ done; else $\BS$};
  \draw[arr] (O.east) -- ++(0.32,0) |- (O1.west);
  \draw[arr] (O.east) -- (O2.west);
  \draw[arr] (O.east) -- ++(0.32,0) |- (O3.west);

  \node[box, anchor=west] (D) at (0,-3.15) {Lex Descent (Prop.~(prop:frozen))\\rounds $t < T_{\max}$ in $R_{\le d-1}$};
  \draw[arr] (O3.south) -- ++(0,-0.32) -| (D.north);

  \node[win, anchor=west] (BA) at (4.75,-2.35) {Branch A: $B(Y^*,C)=\emptyset \to \cT(k,d{-}1)$};
  \node[box, anchor=west] (F) at (4.75,-3.75) {Frozen Output (Prop.~(prop:frozen))\\$Y^* \oplus \bigoplus_{s=1}^\beta X_s$, anchors $H_s$};
  \draw[arr] (D.east) -- ++(0.32,0) |- (BA.west);
  \draw[arr] (D.east) -- ++(0.32,0) |- (F.west);

  \node[win, anchor=west] (BB) at (9.9,-3.10) {Branch B: low pair $\to \cT(k{-}1,d)$};
  \node[contra, anchor=west] (BC) at (9.9,-4.35) {Branch C in $R'_\theta$ (Thm.~(thm:unified-dichotomy))\\Lem.~(lem:jacobian), (lem:factorial-closure), Thm.~(thm:cib)\\$(\theta_*,s_*,\gamma_*)\Rightarrow\!\Leftarrow \cT(|J|,d)$};
  \draw[arr] (F.east) -- ++(0.30,0) |- (BB.west);
  \draw[arr] (F.east) -- ++(0.30,0) |- (BC.west);
\end{tikzpicture}
\caption{Inductive architecture for Theorem~(thm:main-quot) ($\cT(k,d)$) and Theorem~(thm:main).}
\end{figure}

\medskip
\noindent**Boundary cases ($d=0$ or $k \le 2$).**
We dispose of the trivial parameter values immediately by setting $R(k,d) = 0$ whenever $d=0$ or $k \le 2$. For $k=0$, $\{P_{i,j}\}$ is empty. For $k=1$, a product $T_1 = \prod_{j=1}^{m_1} P_{1,j}$ of nonzero polynomials in the domain $\K[x_1,\dots,x_n]$ cannot vanish. For $d=0$, every $P_{i,j}$ lies in $\K^*$, so $\trdeg_{\K}\{P_{i,j}\} = 0$ and $\dim_{\K}\Span_{\K}\{P_{i,j}\} \le 1$. For $k=2$ and $d \ge 1$, a simple identity $T_1 + T_2 \equiv 0$ satisfies $T_2 = -T_1$, so $1 = \gcd(T_1,T_2) = T_1$ up to $\K^*$, forcing every $P_{i,j} \in \K^*$. In all four cases $\dim_{\K}\Span_{\K}\{P_{i,j}\} \le 1 = \binom{0+d}{d}$, establishing Theorem~(thm:main).

\medskip
\noindent**Reduction of Theorem~(thm:main** ($k \ge 3$, $d \ge 1$) to $\K = \C$.)
Let $\Phi = \sum_{i=1}^k \prod_{j=1}^{m_i} P_{i,j} \equiv 0$ be a simple minimal $\Sigma^k\Pi\Sigma\Pi^d$ identity over an arbitrary field $\K$ of characteristic zero. The coefficients of all $P_{i,j}$ generate a subfield $K_0 \subseteq \K$ finitely generated over $\Q$. Mapping a finite transcendence basis $t$ of $K_0/\Q$ to algebraically independent complex numbers (using $\trdeg_{\Q}\C = \infty$) and extending from $\Q(t)$ to its finite extension $K_0$ (as $\C$ is algebraically closed) yields a field embedding $\sigma\colon K_0 \hookrightarrow \C$.

For polynomials over $K_0$ and any field extension $L \supseteq K_0$, four properties are preserved between $K_0$ and $L$:

- vanishing of every sub-sum $\sum_{i \in S} T_i$;

- linear span dimension, $\dim_L\Span_L\{P_{i,j}\} = \dim_{K_0}\Span_{K_0}\{P_{i,j}\}$, because $L[x] = L \otimes_{K_0} K_0[x]$;

- transcendence degree, $\trdeg_L\{P_{i,j}\} = \trdeg_{K_0}\{P_{i,j}\}$, because in characteristic zero both equal the rank of the Jacobian matrix $(\partial P_{i,j}/\partial x_l)$ over $K_0(x)$ and $L(x)$;

- simplicity: $\gcd_{K_0[x]}(T_1,\dots,T_k) = 1$ if and only if $\gcd_{L[x]}(T_1,\dots,T_k) = 1$.

Indeed, for~(iv), a nonconstant common divisor over $K_0$ remains one over $L$. Conversely, if $\gcd_{K_0[x]}(T_1,\dots,T_k) = 1$, then for each variable $x_l$ Gauss's lemma implies that $T_1,\dots,T_k$ have no common factor of positive $x_l$-degree in the principal ideal domain $K_0(x_{\neq l})[x_l]$. Clearing denominators in a B\'ezout identity yields $\sum_{i=1}^k a_{i,l} T_i = c_l \in K_0[x_{\neq l}]\setminus\{0\}$, which forces any common divisor in $L[x]$ to have $x_l$-degree $0$ for every $l$ and hence to be constant.

Applying~(i)--(iv) to $K_0 \subseteq \K$ and to $\sigma(K_0) \subseteq \C$ shows that the polynomials $\sigma(P_{i,j}) \in \C[x_1,\dots,x_n]$ form a simple minimal $\Sigma^k\Pi\Sigma\Pi^d$ identity over $\C$ with the same transcendence degree and linear span dimension as $\{P_{i,j}\}$ over $\K$. It therefore suffices to prove Theorem~(thm:main) for $\K = \C$ when $k \ge 3$ and $d \ge 1$.

### Homogenization and symmetric differences in graded UFDs

To work inside graded quotient rings, we homogenize an inhomogeneous identity over $\C$ and factor each gate into irreducible homogeneous forms of degree at most $d$.

**Proposition (Homogenization and irreducible refinement over $\C$).** 
Let $k \ge 2$, $d \ge 1$, and let $\Phi(x) = \sum_{i=1}^k T_i(x) \equiv 0$ with $T_i = \prod_{j=1}^{m_i} P_{i,j}$, $P_{i,j} \in \C[x_1,\dots,x_n]\setminus\{0\}$, and $\deg P_{i,j} \le d$ be a simple minimal $\Sigma^k\Pi\Sigma\Pi^d$ identity over $\C$. Introduce a fresh variable $z$, set $D_i = \deg T_i = \sum_{j=1}^{m_i} \deg P_{i,j}$ and $D = \max_{1 \le i \le k} D_i$, and define
\[
  P_{i,j}^{\hom}(x,z) = z^{\deg P_{i,j}} P_{i,j}(x_1/z,\dots,x_n/z),
  \qquad
  T_i^{\hom}(x,z) = z^{D - D_i} \prod_{j=1}^{m_i} P_{i,j}^{\hom}(x,z).
\]
Factoring each $P_{i,j}^{\hom}$ into irreducible homogeneous forms in $\C[x_1,\dots,x_n,z]$ writes every $T_i^{\hom}$ as a nonzero scalar times a product of irreducible homogeneous forms of degree at most $d$ (including $z$ with multiplicity $D - D_i$ when $D_i < D$). Then:

- $\Phi^{\hom}(x,z) = \sum_{i=1}^k T_i^{\hom}(x,z) \equiv 0$ is a simple and minimal homogeneous $\Sigma^k\Pi\Sigma\Pi^d$ identity over $\C[x_1,\dots,x_n,z]$.

- Let $\cI(\Phi^{\hom}) \subseteq \C[x_1,\dots,x_n,z]_{\le d}$ be a set of pairwise non-associate representatives of all irreducible homogeneous factors of $T_1^{\hom}\cdots T_k^{\hom}$. If $\dim_{\C}\Span_{\C}\cI(\Phi^{\hom}) \le L$, then
\[
  \trdeg_{\C}\{P_{i,j}\} \le L \qquad\text{and}\qquad \dim_{\C}\Span_{\C}\{P_{i,j}\} \le \binom{L+d}{d}.
\]

**Proof.** 
For~(1), $\Phi^{\hom}(x,z) = z^D \Phi(x_1/z,\dots,x_n/z)$ vanishes identically. If $\sum_{i \in S} T_i^{\hom}(x,z) \equiv 0$ for some nonempty proper $S \subsetneq [k]$, setting $z=1$ yields $\sum_{i \in S} T_i(x) \equiv 0$, contradicting minimality. For simplicity, choose $i_0$ with $D_{i_0} = D$; then $z \nmid P_{i_0,j}^{\hom}$ for all $j$, so $z \nmid T_{i_0}^{\hom}$. Any irreducible form $G(x,z)$ dividing every $T_i^{\hom}$ is non-associate to $z$, hence satisfies $G(x,0) \neq 0$; thus $g(x) = G(x,1)$ has degree $\deg G \ge 1$ and divides every $T_i(x) = T_i^{\hom}(x,1)$ in $\C[x]$, contradicting simplicity of $\Phi$.

For~(2), let $B_1,\dots,B_m$ ($m \le L$) be a basis of $\Span_{\C}\cI(\Phi^{\hom})$ and put $b_u(x) = B_u(x,1)$. Every $P_{i,j}^{\hom}(x,z)$ is a scalar times a product of at most $d$ forms in $\Span_{\C}\{B_1,\dots,B_m\}$. Setting $z=1$ places every $P_{i,j}(x)$ in the span of degree-$\le d$ monomials in $b_1,\dots,b_m$, a space of dimension at most $\binom{m+d}{d} \le \binom{L+d}{d}$, so that $\trdeg_{\C}\{P_{i,j}\} \le \trdeg_{\C}\{b_1,\dots,b_m\} \le m \le L$.

Throughout the paper, let $R = \bigoplus_{m \ge 0} R_m$ be a positively graded unique factorization domain (UFD) with $R_0 = \C$ (so $R^\times = \C^*$, and every divisor of a nonzero homogeneous form is homogeneous of no larger degree). A *homogeneous $\Sigma^k\Pi\Sigma\Pi^d$ identity in $R$* is $C = \sum_{i=1}^k T_i = 0$ where each $T_i \in R\setminus\{0\}$ is a homogeneous product of forms of degree at most $d$; it is *simple* if $\gcd_R(T_1,\dots,T_k) = 1$ and *minimal* if no proper nonempty sub-sum vanishes (in a minimal identity all $T_i$ share one degree $D$, since each homogeneous component of $\sum_i T_i$ vanishes). Given nonzero homogeneous products $T_1,\dots,T_k \in R$ of forms of degree at most $d$, writing $C = (T_1,\dots,T_k)$, we fix a set $\cI(C) \subseteq R_{\le d}$ of pairwise non-associate representatives of all irreducible homogeneous factors of $T_1\cdots T_k$ (with $\cI(C) = \emptyset$ when all $\deg T_i = 0$). For an irreducible form $Q \in R$, we denote its multiplicity in $T_i$ by $\mult_R(Q, T_i) = \max\{e \ge 0 : Q^e \mid T_i\}$, and we define the *pairwise symmetric difference*
\begin{equation}
  T_i \triangle T_j = \bigl\{Q \in \cI(C) : \mult_R(Q, T_i) \neq \mult_R(Q, T_j)\bigr\} \subseteq R_{\le d},
\end{equation}
defined up to association for any pair of nonzero homogeneous elements in a graded UFD. For any homogeneous identity $C' = \sum_{i=1}^r T'_i = 0$ ($T'_i \neq 0$) in a positively graded UFD $R'$ with $R'_0 = \C$, we put $\simc(C') = \sum_{i=1}^r (T'_i / G) = 0$ where $G = \gcd_{R'}(T'_1,\dots,T'_r)$.

**Lemma (GCD simplification and multiplicity transfer).** 
Let $R$ and $\overline{R}$ be positively graded UFDs with $R_0 = \overline{R}_0 = \C$.

- Let $T_1,\dots,T_r \in R\setminus\{0\}$ ($r \ge 2$) be homogeneous products of forms of degree at most $d$, set $G = \gcd_R(T_1,\dots,T_r)$, and put $\widetilde{T}_i = T_i/G$. Then each $\widetilde{T}_i$ is a nonzero homogeneous product of forms of degree at most $d$, $\gcd_R(\widetilde{T}_1,\dots,\widetilde{T}_r) = 1$, and $\sum_{i \in I} \widetilde{T}_i = 0$ if and only if $\sum_{i \in I} T_i = 0$ for every $I \subseteq [r]$. In particular, if $\sum_{i=1}^r T_i = 0$ is minimal, then $\simc(\sum_i T_i)$ is a simple minimal homogeneous $\Sigma^r\Pi\Sigma\Pi^d$ identity in $R$.

- In~\textup{(a)}, the pairwise symmetric difference~(eq:sym-diff) satisfies $\widetilde{T}_i \triangle \widetilde{T}_j = T_i \triangle T_j$ for all $1 \le i < j \le r$ (using the representatives of $\cI(T_1,\dots,T_r)$).

- \textup{(Multiplicity transfer.)} Let $\Phi\colon R \to \overline{R}$ be a graded homomorphism and let $T_i, T_j \in R\setminus\{0\}$ be homogeneous with $\Phi(T_i), \Phi(T_j) \neq 0$. If $P \in T_i \triangle T_j$ and $Q \in \overline{R}$ is a homogeneous irreducible factor of $\Phi(P)$ such that $Q \nmid \Phi(F)$ for every $F \in (T_i \triangle T_j)\setminus\{P\}$, then $Q$ is associate to an element of $\Phi(T_i) \triangle \Phi(T_j)$.

**Proof.** 
In~(a), every irreducible factor of $\widetilde{T}_i$ divides $T_i$ and hence divides one of its degree-$\le d$ factors, so it has degree at most $d$; simplicity holds by definition of $G$; and $\sum_{i \in I} T_i = G \sum_{i \in I} \widetilde{T}_i$ in the domain $R$. Part~(b) holds because subtracting $\mult_R(P,G) = \min_l \mult_R(P,T_l)$ preserves inequality between $\mult_R(P,T_i)$ and $\mult_R(P,T_j)$.

For~(c), write $T_i = c_i \prod_F F^{a_F}$ and $T_j = c_j \prod_F F^{b_F}$ ($c_i, c_j \in \C^*$) over pairwise non-associate homogeneous irreducibles $F \mid T_i T_j$, with $P$ among them. Since $\overline{R}$ is a domain and $\Phi(T_i)\Phi(T_j) \neq 0$, each $\Phi(F)$ is nonzero. Additivity of multiplicities in $\overline{R}$ gives
\begin{align*}
  \mult_{\overline{R}}(Q,\Phi(T_i)) - \mult_{\overline{R}}(Q,\Phi(T_j))
  &= \sum_F (a_F - b_F) \mult_{\overline{R}}(Q,\Phi(F)) \\
  &= (a_P - b_P) \mult_{\overline{R}}(Q,\Phi(P)) \neq 0,
\end{align*}
because all terms with $a_F = b_F$ vanish, while every $F \in (T_i \triangle T_j)\setminus\{P\}$ satisfies $\mult_{\overline{R}}(Q,\Phi(F)) = 0$.

## Strong quotient rings, regularization, and graded quotients

Throughout Sections~2--6, we fix the ground field $\K = \C$ to match the conventions of~\cite{OS24,GOS25a,GOS25b}. All ambient polynomial rings $S = \K[x_1,\dots,x_N]$, $S[y]$, $S'$ are standard-graded, and $e \ge d \ge 1$ are integers (Section~2 holds for any $e \ge 1$). Every quotient ring $R = S/(U)$ considered below has $U \subseteq S_{\le e}$ graded in positive degrees with $1 \notin (U)$, so $R$ is a finitely generated $\N$-graded $\K$-algebra with $R_0 = \K$ generated by $R_1$, satisfying the standing hypothesis of~\cite[Sections~4--6]{OS24}.

### Strength, all-lift lifted strength, and regularization

We recall the notions of collapse, Ananyan--Hochster strength, and lifted strength from~\cite{AH20,OS24,GOS25b}. In a finitely generated $\N$-graded $\K$-algebra $R = \bigoplus_{m \ge 0} R_m$ generated by $R_1$ with $R_0 = \K$:

- A nonzero form $F \in R_m$ ($m \ge 2$) has a *$t$-collapse* if $F = \sum_{u=1}^t G_u H_u$ for homogeneous elements $G_u, H_u \in R$ with $1 \le \deg G_u \le m-1$ and $H_u$ zero or of degree $m - \deg G_u$ (equivalently, $F \in (G_1,\dots,G_t)$ for forms of degrees in $[1,m-1]$). Its *strength* $s_R(F)$ is the least $s \ge 0$ such that $F$ has an $(s+1)$-collapse; by convention, $s_R(\ell) = \infty$ for $\ell \in R_1\setminus\{0\}$ and $s_R(0) = -1$. For $V \subseteq R_m$, set $\smin_R(V) = \min_{F \in V\setminus\{0\}} s_R(F)$ (with $\smin_R(0) = \infty$).

- Let $U = \bigoplus_{i=1}^e U_i \subseteq S_{\le e}$ be a graded subspace with dimension vector $\delta_U = (\dim U_1,\dots,\dim U_e) \in \N^e$ and total dimension $\|\delta_U\|_1 = \sum_{i=1}^e \delta_{U,i}$. Given $G = (G_1,\dots,G_e)\colon \N^e \to \N^e$, we call $U$ *$G$-strong* if $\smin_S(U_i) \ge G_i(\delta_U)$ for every $i \in [e]$. Let $A(\eta,i) \ge 1$ be the Ananyan--Hochster function of~\cite[Theorem~A]{AH20} (replaced by $\max_{1 \le \eta' \le \eta}\max(A(\eta',i),1)$ so $A(\eta,i) \ge 1$ is non-decreasing in $\eta$), and define $B\colon \N^e \to \N^e$ by
\begin{equation}
  B_i(\delta) = A(3,i) + 3(\|\delta\|_1 - 1) \qquad (1 \le i \le e,\;\; B_i(\mathbf{0}) = A(3,i)).
\end{equation}
A function $G\colon \N^e \to \N^e$ is *ascending* if it is coordinatewise non-decreasing and satisfies $G \ge B$ pointwise. Write $e_1,\dots,e_e$ for the standard basis of $\N^e$, $\mathbf{1}_{<r} = \sum_{i=1}^{r-1} e_i$, $\mathbf{1}_{\le r} = \sum_{i=1}^r e_i$, $\mathbf{1} = \mathbf{1}_{\le e}$, $t_\mu(\delta) = \delta + \mu$ ($\mu \in \N^e$), and $t_m(\delta) = \delta + m\mathbf{1}$ ($m \in \N$). Vector inequalities and maxima are taken coordinatewise.

- Let $\pi\colon S \to R = S/(U)$ be the quotient map. A *lift* of a graded subspace $V = \bigoplus_{i=1}^e V_i \subseteq R_{\le e}$ is a graded subspace $\widetilde{V} \subseteq S_{\le e}$ mapped isomorphically onto $V$ by $\pi$ (equivalently, the span of homogeneous lifts of any homogeneous basis of $V$). We call $V$ *$G$-lifted strong over $U$* if $U + \widetilde{V}$ is $G$-strong in $S$ for every lift $\widetilde{V}$ of $V$~\cite[Definition~5.12]{OS24}, \cite[Definition~4.8]{GOS25b}.

Every lift satisfies $\widetilde{V} \cap (U) = 0$, so $U + \widetilde{V} = U \oplus \widetilde{V}$ has dimension vector $\delta_U + \delta_V$. Writing $\lsmin_U(V_i) = \min_{\widetilde{V}} \smin_S(U_i + \widetilde{V}_i)$, $V$ is $G$-lifted strong over $U$ if and only if $\lsmin_U(V_i) \ge G_i(\delta_U + \delta_V)$ for all $i \in [e]$ (for $V=0$ this means $U$ is $G$-strong). Notice two immediate inheritance properties: if $G \le G'$ then $G'$-lifted strength implies $G$-lifted strength (and when $G$ is ascending, $U$ itself is $B$-strong); and if $V = V' \oplus V''$ is graded and $G$-lifted strong with $G$ coordinatewise non-decreasing, then $V'$ is $G$-lifted strong, because any lift $\widetilde{V}'$ of $V'$ combines with a lift $\widetilde{V}''$ of $V''$ into a lift of $V$, giving $\smin_S(U_i + \widetilde{V}'_i) \ge \smin_S(U_i + \widetilde{V}'_i + \widetilde{V}''_i) \ge G_i(\delta_U + \delta_V) \ge G_i(\delta_U + \delta_{V'})$. In particular, every truncation $V_{\le r}$ and every graded direct summand inherits lifted strength.

For $\nu \in \N^e$, we put $\tau(\nu) = (\nu_e,\dots,\nu_1)$, compared in the lexicographic well-order $<_{\mathrm{lex}}$ (highest degree first), and we write $\tau(X) = \tau(\delta_X)$ for graded $X \subseteq R_{\le e}$. Standard regularization results such as~\cite[Lemma~5.15]{OS24} require a separate strength-transfer step to ensure all-lift strength over an existing strong base $V$ and do not record lexicographic decrease of the complement's degree profile. The following self-contained lemma provides both simultaneously by direct descent on $X$ in $R$, with uniform bounds extracted via K\"onig's lemma.

**Lemma (Regularization).** 
Let $G\colon \N^e \to \N^e$ be ascending and let $\mu \in \N^e$. There exist functions $C_{G,\mu}, h_{G,\mu}\colon \N^e \to \N^e$, depending only on $(e,G,\mu)$, such that:

- $C_{G,\mu}(\delta)$ and $h_{G,\mu}(\delta)$ are coordinatewise non-decreasing in $\delta$, $\mu$, and $G$, with $C_{G,\mu}(\delta) \ge \mu$ and $h_{G,\mu} \ge G$ (so $h_{G,\mu}$ is ascending).

- Whenever $U \subseteq S_{\le e}$ is graded, $R = S/(U)$, $V \subseteq R_{\le e}$ is graded and $h_{G,\mu}$-lifted strong over $U$, and $X \subseteq R_{\le e}$ is graded with $\delta_X \le \mu$, there exists a graded subspace $X' \subseteq R_{\le e}$ such that:

- $V \cap X' = 0$ and $V \oplus X'$ is $G$-lifted strong over $U$;

- $\K[V+X] \subseteq \K[V \oplus X']$;

- $\delta_{X'} \le C_{G,\mu}(\delta_U + \delta_V)$;

- $\tau(X') \le_{\mathrm{lex}} \tau(X)$, with equality only if $V+X$ is direct and $G$-lifted strong over $U$, in which case $X' = X$;

- if $X \subseteq R_{\le r}$ for some $r \in [e]$, then $X' \subseteq R_{\le r}$.

**Proof.** 
Fix $\delta \in \N^e$ and define a directed graph $\Gamma_{G,\delta}$ on $\N^e$ with an edge $\nu \to \nu'$ of index $r \in [e]$ whenever $\nu_r \ge 1$, $\nu'_r = \nu_r - 1$, $\nu'_j = \nu_j$ for all $j > r$, and $\nu'_j \le \nu_j + 2 G_r(\delta + \nu)$ for all $j < r$. Every vertex has finitely many out-neighbors, and $\tau(\nu') <_{\mathrm{lex}} \tau(\nu)$ along every edge, so $\Gamma_{G,\delta}$ has no infinite directed path. Thus the rooted tree of directed paths starting in the finite root set $\{\nu \le \mu\}$ is finitely branching with no infinite branch, hence finite by K\"onig's lemma. In particular, the reachable vertex set $\Reach_{G,\mu}(\delta)$ is finite. Define
\[
  C_{G,\mu}(\delta) = \max_{\nu \in \Reach_{G,\mu}(\delta)} \nu,
  \qquad
  h_{G,\mu}(\delta) = \max_{\nu \in \Reach_{G,\mu}(\delta)} G(\delta + \nu).
\]
Increasing $(G,\delta,\mu)$ enlarges both the edge set and the root set, giving monotonicity. Since $\mathbf{0}$ and $\mu$ lie in the root set, $h_{G,\mu} \ge G \ge B$ and $C_{G,\mu} \ge \mu$, proving~(a).

For~(b), set $\delta = \delta_U + \delta_V$ and $\rho = \max(\{0\} \cup \{i : X_i \neq 0\})$, and run a descent on a graded subspace $X^{\mathrm{c}} \subseteq R_{\le \rho}$ starting at $X^{\mathrm{c}} = X$, maintaining $\nu = \delta_{X^{\mathrm{c}}} \in \Reach_{G,\mu}(\delta)$ and $\K[V+X] \subseteq \K[V+X^{\mathrm{c}}]$.

If $V_r \cap X^{\mathrm{c}}_r \neq 0$ for some $r$, pick a nonzero $x \in V_r \cap X^{\mathrm{c}}_r$ and replace $X^{\mathrm{c}}_r$ by a complement of $\K x$ in $X^{\mathrm{c}}_r$. This follows an edge of index $r \le \rho$ and leaves $V + X^{\mathrm{c}}$ unchanged.

Otherwise $V \cap X^{\mathrm{c}} = 0$. If $V \oplus X^{\mathrm{c}}$ is not $G$-lifted strong over $U$, there exist $r \in [e]$, lifts $\widetilde{V}$ of $V$ and $\widetilde{X}$ of $X^{\mathrm{c}}$, and a nonzero form $P = u + \tilde{v} + \tilde{x} \in U_r + \widetilde{V}_r + \widetilde{X}_r$ with $s_S(P) < G_r(\delta + \nu)$. Because nonzero linear forms have infinite strength, we must have $r \ge 2$. If $\tilde{x} = 0$, then $s_S(P) \ge \lsmin_U(V_r) \ge h_{G,\mu}(\delta)_r \ge G_r(\delta + \nu)$, a contradiction; hence $x = \pi(\tilde{x})$ lies in $X^{\mathrm{c}}_r \setminus \{0\}$ and $r \le \rho$.

Projecting a $t$-collapse $P = \sum_{a=1}^t \widetilde{A}_a \widetilde{B}_a$ ($t \le G_r(\delta + \nu)$, degrees in $[1,r-1]$) to $R$ gives $v + x = \sum_{a=1}^t A_a B_a$. Replace $X^{\mathrm{c}}_r$ by a complement of $\K x$ and adjoin the at most $2t$ nonzero forms among $\{A_a, B_a\}$ to $X^{\mathrm{c}}_{<r}$. This follows an edge of index $r$, retains $x = -v + \sum_a A_a B_a$ inside $\K[V + \text{new } X^{\mathrm{c}}]$, and adds nothing in degrees $\ge r$.

When neither case applies, stop and set $X' = X^{\mathrm{c}}$. Because the descent follows a directed path in $\Gamma_{G,\delta}$ from $\delta_X \le \mu$, it terminates after finitely many steps with~(1)--(3) and~(5), and every step strictly lowers $\tau$, establishing~(4).

In particular, whenever $V \subseteq R_{\le e}$ is $h_{G,\mu}$-lifted strong over $U$ ($G$ ascending, $\mu \in \N^e$) and $P_1,\dots,P_m \in R$ are homogeneous forms of degrees in $[1,r]$ ($r \in [e]$) with at most $\mu_i$ of degree $i$, applying Lemma~(lem:regularization)(b) to $X = \Span\{P_1,\dots,P_m\}$ produces a graded subspace $X' \subseteq R_{\le r}$ with $V \cap X' = 0$, such that $V \oplus X'$ is $G$-lifted strong over $U$, $P_1,\dots,P_m \in \K[V \oplus X']$, and $\delta_{X'} \le C_{G,\mu}(\delta_U + \delta_V)$. We call $V \oplus X'$ a *$G$-hull of $P_1,\dots,P_m$ over $V$* (a $G$-hull of a graded subspace means a $G$-hull of a homogeneous basis of it; $V$ is always a graded direct summand of every hull over $V$).

### Graded quotients, factorial closure, and prime extension

Given $V \subseteq R_{\le e}$ with a fixed homogeneous basis $F_1,\dots,F_m$ (lifts $\widetilde{F}_j \in S_{\deg F_j}$, $\widetilde{V} = \Span\{\widetilde{F}_j\}$), a fresh degree-$1$ variable $y$, and $\alpha \in \K^m$, we define the ideal
\begin{equation}
  I_{V,\alpha} = \bigl(F_1 - \alpha_1 y^{\deg F_1},\dots,F_m - \alpha_m y^{\deg F_m}\bigr) \subseteq R[y]
\end{equation}
and the *graded quotient* $\varphi_{V,\alpha}\colon R[y] \to R[y]/I_{V,\alpha} \cong S[y]/(U + I_{\widetilde{V},\alpha})$~\cite[Definition~6.1]{OS24}, where $U + I_{\widetilde{V},\alpha}$ also denotes $U \oplus \Span\{\widetilde{F}_j - \alpha_j y^{\deg F_j}\} \subseteq S[y]_{\le e}$. A property holds for *general* $\alpha$ in an irreducible Zariski-closed set $Z \subseteq \K^m$ (such as $\K^m$ or an irreducible hypersurface $Z(H)$) if it holds on a nonempty Zariski-open subset of $Z$. We fix the ascending strength threshold
\[
  B^\sharp = h_{B,\, 2\cdot\mathbf{1}} \ge B;
\]
over any $B^\sharp$-lifted-strong subspace $V \subseteq R_{\le e}$, any one or two forms of $R$ of degrees in $[1,e]$ admit a $B$-hull.

We record four standing properties of strong quotient rings and graded quotients~(eq:I-Valpha) ($U \subseteq S_{\le e}$ graded, $R = S/(U)$, $\varphi = \varphi_{V,\alpha}$):

- [**(I1)**] \cite[Corollary~5.9]{OS24} (from~\cite[Theorem~A]{AH20}): For $\eta \ge 1$, if $\smin_S(U_i) \ge A(\eta,i) + 3(\|\delta_U\|_1 - 1)$ for every $i \in [e]$, then every sequence of linearly independent forms of $U$ is an $\cR_\eta$-sequence in $S$ (regular, with every prefix quotient regular in codimension $\eta$). For $\eta \ge 3$---in particular whenever $U$ is $B$-strong in the sense of~(eq:B-def)---$S/(U)$ is a positively graded Cohen--Macaulay (CM) UFD.

- [**(I2)**] \cite[Proposition~6.3 and Proposition~5.6(2)--(3)]{OS24}: If $V \subseteq R_{\le e}$ is $B$-lifted strong over $U$, then for every $\alpha \in \K^m$, $R[y]/I_{V,\alpha} \cong S[y]/(U + I_{\widetilde{V},\alpha})$ is a quotient of $S[y]$ by an $\cR_3$-sequence of forms, hence a positively graded CM UFD with units $\K^*$. Moreover, if $V$ is $G$-lifted strong over $U$ for any $G\colon \N^e \to \N^e$, then $U + I_{\widetilde{V},\alpha}$ has dimension vector $\delta_U + \delta_V$ and is $G$-strong in $S[y]$: setting $y=0$ maps its spanning forms to a basis of $U \oplus \widetilde{V}$ and never increases collapse length, so $s_{S[y]}(Q) \ge s_S(Q|_{y=0}) \ge G_i(\delta_U + \delta_V)$ for every nonzero degree-$i$ form $Q$ in it.

- [**(I3)**] Let $V \subseteq R_{\le e}$ be $B$-lifted strong over $U$.

- \cite[Proposition~6.5(2)]{OS24}: If $F \in R\setminus\{0\}$, then $\varphi(F) \neq 0$ for general $\alpha$.

- \cite[Proposition~6.5(3)]{OS24}: If $F \in R \setminus \K[V]$, then $\varphi(F) \notin \K[y]$ for general $\alpha$.

- For every $\alpha$, the variable $y$ is prime in $R[y]/I_{V,\alpha}$, since $I_{V,\alpha} + (y) = (V) + (y)$ makes $R[y]/(I_{V,\alpha} + (y)) \cong S/(U+\widetilde{V})$ a domain by~(I1) and $y \neq 0$ by~\cite[Proposition~6.5(1)]{OS24}. Consequently, any form $F \in R \setminus (V)R$ satisfies $\varphi(F) \bmod (y) = F \bmod (V) \neq 0$, so $\varphi(F) \neq 0$ and $y \nmid \varphi(F)$ for every $\alpha$.

- If $V$ is $B^\sharp$-lifted strong and $F \in R \setminus (V)R$ is a form of degree in $[1,e]$, then for general $\alpha$, $\varphi(F)$ is irreducible if $F$ is absolutely irreducible over $V$, and reducible otherwise (Lemma~(lem:abs-irred)(1)).

- [**(I4)**] If $V \subseteq R_{\le e}$ is $B^\sharp$-lifted strong over $U$ and $F, F' \in R$ are forms of degrees in $[1,e]$ without common factor, then for general $\alpha$, $\varphi(F), \varphi(F') \neq 0$ and $\gcd(\varphi(F), \varphi(F')) = y^t$ for some $t \in \N$ (proved below after Lemma~(lem:prime-ext)).

Let $V \subseteq R_{\le e}$ be $B^\sharp$-lifted strong over $U$ and let $F \in R \setminus (V)R$ be a form of degree in $[1,e]$. Taking a $B$-hull $W = V \oplus X$ of $F$ over $V$ with homogeneous bases $v$ of $V$ and $x$ of $X$, we have $F \in \K[W] = \K[v,x]$ (a polynomial ring by Lemma~(lem:freeness)(1)). We call $F$ *absolutely irreducible over $V$* if $F$ is irreducible in $\overline{\Frac(\K[v])}[x]$, and *absolutely reducible over $V$* otherwise; this is independent of $W$ by Lemma~(lem:abs-irred)(1). For $B^\sharp$-lifted-strong $Y \subseteq R_{\le d}$ and a homogeneous identity $C = \sum_{i=1}^k T_i = 0$ in $R$, we define the set of surviving degree-$d$ factors
\begin{equation}
  B(Y,C) = \bigl\{F \in \cI(C) \cap R_d : F \notin (Y)R \text{ and } F \text{ is absolutely irreducible over } Y\bigr\}.
\end{equation}

**Lemma (Graded freeness and factorial closure).** 
Let $S'$ be a standard-graded polynomial ring, let $U' \subseteq S'_{\le e}$ be $B$-strong, put $R' = S'/(U')$, and let $W' \subseteq V \subseteq R'_{\le e}$ be graded subspaces with $V$ being $B$-lifted strong over $U'$. Extend a homogeneous basis $w = (w_1,\dots,w_a)$ of $W'$ by $v = (v_1,\dots,v_b)$ to a homogeneous basis of $V$.

- The tuple $(w,v)$ is a prime sequence in $R'$, algebraically independent over $\K$ (so $\K[V] = \K[w,v]$ is a graded polynomial ring). Moreover, $R'$ is a free $\K[V]$-module with a homogeneous basis $(e_\iota)$ satisfying $e_0 = 1$ and $\deg e_\iota \ge 1$ for all $\iota \neq 0$, and $\K[V]$ is *factorially closed* in $R'$: if a nonzero $F \in \K[V]$ factors as $F = PQ$ with forms $P,Q \in R'$, then $P,Q \in \K[V]$.

- For every $\gamma \in \K^a$, the same conclusions hold for $(z_2,\bar{v}_1,\dots,\bar{v}_b)$ (where $\bar{v}_\ell = \varphi_{W',\gamma}(v_\ell)$) and $\K[z_2,\bar{v}]$ inside $R''_\gamma = R'[z_2]/I_{W',\gamma}$.

**Proof.** 
For~(1), if $V = 0$ then $\K[V] = \K$ and $R' = \K \cdot 1 \oplus R'_+$. In general, a basis of $U'$ is an $\cR_3$-sequence in $S'$ by~(I1), and $(w,v)$ is a prime sequence in the CM UFD $R'$ by~\cite[Proposition~5.14(4)]{OS24}. Since $R'$ is generated by $R'_1$,~\cite[Proposition~4.13(1)]{OS24} extends $(w,v)$ by linear forms $\ell = (\ell_1,\dots,\ell_c)$ to a homogeneous system of parameters $(w,v,\ell)$ of $R'$.

By~\cite[Theorem~4.8]{OS24}, $(w,v,\ell)$ is algebraically independent over $\K$, and by~\cite[Theorem~4.10 and Proposition~4.11]{OS24}, $R' = \bigoplus_{i=1}^r \K[w,v,\ell]\, u_i$ for homogeneous $u_i$ with $u_1 = 1$. Hence $R' = \bigoplus_{i,\beta} \K[V](\ell^\beta u_i)$ is free over $\K[V]$ with homogeneous basis elements $e_\iota = \ell^\beta u_i$, where $e_0 = u_1 = 1$ and $\deg e_\iota \ge 1$ for $\iota \neq 0$ because $R'_0 = \K$. By~\cite[Lemma~4.19(2)]{OS24}, every irreducible factor in $R'$ of any nonzero element of $\K[V]$ lies in $\K[V]$; since $(R')^\times = \K^*$, factorial closure follows.

For~(2), because $W'$ is a direct summand of $V$, $W'$ is $B$-lifted strong over $U'$. Thus $R''_\gamma = S'[z_2]/J$ with $J = (U' + I_{\widetilde{W}',\gamma})$ is a quotient of the standard-graded ring $S'[z_2]$ by an $\cR_3$-sequence of forms, hence a domain generated by degree~$1$ by~(I2), with $z_2 \neq 0$ by~\cite[Proposition~6.5(1)]{OS24}. For each $0 \le r \le b$, we have $J + (z_2,\tilde{v}_1,\dots,\tilde{v}_r) = (U' + \widetilde{W}' + \Span\{\tilde{v}_1,\dots,\tilde{v}_r\}, z_2)$, so
\[
  R''_\gamma/(z_2,\bar{v}_1,\dots,\bar{v}_r) \cong S'/\bigl(U' + \widetilde{W}' + \Span\{\tilde{v}_1,\dots,\tilde{v}_r\}\bigr)
\]
is a nonzero domain by~(I1). For $1 \le r \le b$, a basis of $U' + \widetilde{W}' + \Span\{\tilde{v}_1,\dots,\tilde{v}_{r-1}\}$ followed by $\tilde{v}_r$ is a regular sequence in $S'$ by~(I1), so $\bar{v}_r$ is nonzero in the $(r-1)$-st domain. Therefore $(z_2,\bar{v}_1,\dots,\bar{v}_b)$ is a prime sequence in $R''_\gamma$, and repeating the citations of~(1) inside $R''_\gamma$ proves~(2).

Graded freeness lets us lift dimension bounds from general quotients, both over affine space and over an irreducible hypersurface $Z(\widetilde{H})$.

**Lemma (Evaluation lifting).** 
Let $R' = S'/(U')$ where $U' \subseteq S'_{\le e}$ is $B$-strong, and let $V \subseteq R'_{\le e}$ be $B$-lifted strong over $U'$ of dimension $n = \dim V$, with homogeneous basis $v = (v_1,\dots,v_n)$ identifying $\K[V] = \K[T_1,\dots,T_n]$ ($\deg T_j = \deg v_j$).

- If $\cF \subseteq R'_{\le d}$ is a set of forms and $\dim\Span\varphi_{V,\alpha}(\cF) \le D$ for all $\alpha$ in a Zariski-dense subset of $\K^n$, then $\dim\Span\cF \le \binom{n+d}{d} D$.

- Assume $d \ge 2$ and $\widetilde{H} \in \K[V]_d$ is irreducible. For every finite-dimensional subspace $\cP \subseteq R'_{\le m}$ ($m \in \{d-1, d\}$) spanned by forms with $\cP \cap \K\widetilde{H} = 0$ (automatic if $m = d-1$ or $\cP \cap \K[V]_d = 0$), we have $\dim\varphi_{V,\gamma}(\cP) \ge (\dim\cP)/\binom{n+m}{m}$ for general $\gamma \in Z(\widetilde{H})$.

**Proof.** 
By Lemma~(lem:freeness)(1), $R' = \bigoplus_\iota \K[V] e_\iota$ with $e_0 = 1$ and $\deg e_\iota \ge 1$ for $\iota \neq 0$, whence $R'[y]/I_{V,\alpha} = \bigoplus_\iota \K[y]\,\bar{e}_\iota$. Any form $F = \sum_\iota Q_\iota(v) e_\iota \in R'_j$ ($j \le m$) has weighted-homogeneous coefficients $Q_\iota \in \K[V]_{j - \deg e_\iota}$ and maps to $\varphi_{V,\alpha}(F) = \sum_\iota Q_\iota(\alpha) y^{j - \deg e_\iota} \bar{e}_\iota$.

Set $(Z,\cW,m) = (\K^n, \Span\cF, d)$ in~(i) and $(Z(\widetilde{H}), \cP, m)$ in~(ii). If $\dim\varphi_{V,\alpha}(\cW) \le D$ on a Zariski-dense subset of $Z$, vanishing of all $(D+1)\times(D+1)$ coordinate minors extends this inequality to all of $Z$. Let $\cJ = \{Q \in \K[V]_{\le m} : Q|_Z = 0\}$ (allowing inhomogeneous polynomials), so $N'_m = \dim(\K[V]_{\le m}/\cJ) \le \binom{n+m}{m}$, and choose points $\alpha^{(1)},\dots,\alpha^{(N'_m)} \in Z$ separating $\K[V]_{\le m}/\cJ$.

Consider any $F = \sum_{j=0}^m F_j \in \cW$ ($F_j \in \cW \cap R'_j$) annihilated by all $\varphi_{V,\alpha^{(s)}}$. By grading, each homogeneous piece $F_j = \sum_\iota Q_{j,\iota}(v) e_\iota$ is annihilated by every $\varphi_{V,\alpha^{(s)}}$, forcing every $Q_{j,\iota}$ into $\cJ$. In~(i), $\cJ = 0$. In~(ii), $\cJ = (\widetilde{H}) \cap \K[V]_{\le m}$ by the Nullstellensatz, and every nonzero element of $(\widetilde{H})$ has top weighted component of degree at least $d$, with $(\widetilde{H}) \cap \K[V]_d = \K\widetilde{H}$. For $(j,\iota) \neq (d,0)$ we have $\wt(Q_{j,\iota}) = j - \deg e_\iota \le d-1 < d$, forcing $Q_{j,\iota} = 0$; for $(j,\iota) = (d,0)$ (when $m=d$) we get $Q_{d,0} \in \K\widetilde{H}$, so $F_d = Q_{d,0}(v)\cdot 1 \in \cP \cap \K\widetilde{H} = 0$.

Thus $F \mapsto (\varphi_{V,\alpha^{(s)}}(F))_{s=1}^{N'_m}$ is injective on $\cW$, giving $\dim\cW \le N'_m D \le \binom{n+m}{m} D$ and proving~(i). In~(ii) (assuming $\cP \neq 0$), let $q_0 \ge 0$ be largest with $\binom{n+m}{m} q_0 < \dim\cP$. By the bound just proved, the closed locus $\{\gamma \in Z(\widetilde{H}) : \dim\varphi_{V,\gamma}(\cP) \le q_0\}$ cannot equal the irreducible hypersurface $Z(\widetilde{H})$, so $\dim\varphi_{V,\gamma}(\cP) \ge q_0 + 1 \ge (\dim\cP)/\binom{n+m}{m}$ on its nonempty open complement.

**Lemma (Independence of absolute irreducibility and subalgebra monotonicity).** 
\mbox{}

- Let $V \subseteq R_{\le e}$ be graded, let $F \in R \setminus (V)R$ be a form of degree $j \in [1,e]$, and let $W = V \oplus X \subseteq R_{\le e}$ be any $B$-lifted-strong space over $U$ with $F \in \K[W]$ (homogeneous bases $v$ of $V$ and $x$ of $X$). If $F$ is irreducible in $\overline{\Frac(\K[v])}[x]$, then $\varphi_{V,\alpha}(F)$ is irreducible in $R[y]/I_{V,\alpha}$ for general $\alpha \in \K^{\dim V}$; otherwise $\varphi_{V,\alpha}(F)$ is reducible for general $\alpha$. Hence absolute irreducibility over a $B^\sharp$-lifted-strong $V$ is independent of the choice of $W$.

- If $V_1, V_2 \subseteq R_{\le d-1}$ are $B^\sharp$-lifted strong over $U$ with $\K[V_1] \subseteq \K[V_2]$, then $B(V_2,C) \subseteq B(V_1,C)$.

**Proof.** 
For~(1), Lemma~(lem:freeness) shows that $\K[W] = \K[v,x]$ is a graded polynomial ring with $(V)R \cap \K[W] = (v)\K[v,x]$ (so $F \in \K[v,x]_j \setminus (v)$), and that for every $\alpha$, $\K[y,\bar{x}] \subseteq R[y]/I_{V,\alpha}$ ($\bar{x} = \varphi_{V,\alpha}(x)$, $\deg y = 1$, $w_l = \deg x_l \ge 1$) is a factorially closed graded polynomial ring. Hence $g_\alpha = \varphi_{V,\alpha}(F) \in \K[y,\bar{x}]_j$ satisfies $y \nmid g_\alpha$ by~(I3)(c), and $g_\alpha$ is irreducible in $R[y]/I_{V,\alpha}$ if and only if it is irreducible in $\K[y,\bar{x}]$.

Put $h(\bar{x}) = g_\alpha(1,\bar{x}) \in \K[\bar{x}]$. Since $g_\alpha$ is $w$-weighted-homogeneous of weight $j \ge 1$ and $y \nmid g_\alpha$, the polynomial $h$ has top $w$-weight $j$ (so ordinary degree $D = \deg_{\mathrm{ord}} h \ge 1$) and satisfies $g_\alpha(y, y^{w_1}\bar{x}_1,\dots,y^{w_b}\bar{x}_b) = y^j h(\bar{x})$. Setting $y=1$ sends any nontrivial weighted-homogeneous factorization of $g_\alpha$ to one of $h$ (as $y \nmid g_\alpha$), and conversely a factorization $h = h_1 h_2$ with top $w$-weights $d_1, d_2 \ge 1$ ($d_1+d_2 = j$) re-homogenizes to $g_\alpha = \bigl(y^{d_1} h_1(\bar{x}_l/y^{w_l})\bigr)\bigl(y^{d_2} h_2(\bar{x}_l/y^{w_l})\bigr)$. Thus $g_\alpha$ is reducible in $\K[y,\bar{x}]$ if and only if $h$ is reducible in $\K[\bar{x}]$.

If $V = 0$, then $g_\alpha = F(\bar{x}) = h(\bar{x})$ and $\overline{\Frac(\K[0])} = \K$, so~(1) is immediate. Assume $\dim V \ge 1$; on $\K[v,x]$, $\varphi_{V,\alpha}$ is the specialization of~\cite[Proposition~4.7]{GOS25a}. If $F$ is irreducible over $\overline{\Frac(\K[v])}$, then~\cite[Proposition~4.7(1)]{GOS25a} makes $g_\alpha$ irreducible in $\K(y)[\bar{x}]$ (so $h$ is irreducible in $\K[\bar{x}]$ and $g_\alpha$ in $\K[y,\bar{x}]$) for general $\alpha$.

Conversely, if $F$ is reducible over $\overline{\Frac(\K[v])}$, then~\cite[Proposition~4.7(2)]{GOS25a} makes $g_\alpha$ reducible in $\overline{\K(y)}[\bar{x}]$ on a nonempty open set of $\alpha$. Then $h \in \K[\bar{x}]$ factors over $\overline{\K(y)}$ into polynomials of some ordinary degrees $a$ and $D-a$ ($1 \le a < D$), and by Hilbert's weak Nullstellensatz over $\K = \overline{\K}$ applied to the coefficient equations of $h = h_1 h_2$ ($\deg_{\mathrm{ord}} h_1 \le a$, $\deg_{\mathrm{ord}} h_2 \le D-a$), $h$ already factors in $\K[\bar{x}]$, making $g_\alpha$ reducible in $\K[y,\bar{x}]$. Because two nonempty Zariski-open subsets of $\K^{\dim V}$ intersect, independence from $W$ follows.

For~(2), let $F \in B(V_2,C)$. Since $V_1 \subseteq \K[V_2]_+ \subseteq (V_2)R$ and $F \notin (V_2)R$, we have $F \notin (V_1)R$. Writing a homogeneous basis $v_1$ of $V_1$ as weighted-homogeneous polynomials $v_{1,j} = P_j(v_2)$ in a homogeneous basis $v_2$ of $V_2$, the injection $\K[V_1] \hookrightarrow \K[V_2]$ induces a dominant morphism $\pi\colon \A^{\dim V_2} \to \A^{\dim V_1}$, $\gamma \mapsto P(\gamma)$, with $I_{V_1,\pi(\gamma)} \subseteq I_{V_2,\gamma}$ inducing $\Psi_\gamma\colon R[y]/I_{V_1,\pi(\gamma)} \to R[y]/I_{V_2,\gamma}$ ($y \mapsto y$).

If $F$ were absolutely reducible over $V_1$, part~(1) would give a nonempty open $\cU_1 \subseteq \A^{\dim V_1}$ where $\varphi_{V_1,\alpha}(F) = AQ$ ($\deg A, \deg Q \ge 1$). On the nonempty open $\pi^{-1}(\cU_1)$, $\varphi_{V_2,\gamma}(F) = \Psi_\gamma(A)\Psi_\gamma(Q) \neq 0$ (by~(I3)(c), as $F \notin (V_2)R$) would be reducible, contradicting~(1) for $V_2$.

**Lemma (Prime extension).** 
Let $S'$ be a standard-graded polynomial ring, let $U' \subseteq S'_{\le e}$ be $B$-strong, put $R' = S'/(U')$, and let $Z \subseteq R'_{\le e}$ be $B$-lifted strong over $U'$. Then $\mathfrak{p} R'$ is prime in $R'$ and $\mathfrak{p} R' \cap \K[Z] = \mathfrak{p}$ for every prime ideal $\mathfrak{p} \subset \K[Z]$ (homogeneous or inhomogeneous), and $J R' \cap \K[Z] = J$ for every ideal $J \subseteq \K[Z]$.

**Proof.** 
The case $Z = 0$ is trivial. Otherwise, a basis of $U'$ is an $\cR_3$- (hence prime) sequence of forms in $S'$ by~(I1), and a basis of $Z$ is a prime sequence in $R'$ by Lemma~(lem:freeness)(1); the conclusions follow from~\cite[Proposition~4.18 and Proposition~4.20(1)]{OS24}.

**Proof (Proof of~\textup{(I4)}).** 
Take a $B$-hull $W = V \oplus X$ of $F, F'$ over $V$ with homogeneous bases $v$ of $V$ and $x = (x_1,\dots,x_b)$ of $X$. By Lemma~(lem:freeness), $A = \K[v,x]$ is a polynomial ring in which $F$ and $F'$ are coprime, and $\K[y,\bar{x}] \subseteq R[y]/I_{V,\alpha}$ ($\bar{x} = \varphi(x)$) is factorially closed. For each $j \in [b]$, Gauss's lemma makes $F$ and $F'$ coprime in $\Frac(\K[v,x_{\neq j}])[x_j]$; clearing denominators and extracting a nonzero homogeneous component yields $A_j F + B_j F' = D_j \in \K[v,x_{\neq j}]\setminus\{0\}$ homogeneous.

Restrict $\alpha$ to the nonempty open set where $\varphi(F), \varphi(F') \neq 0$ by~(I3)(a) and every $\varphi(D_j) \in \K[y,\bar{x}_{\neq j}]$ is nonzero. Any homogeneous common divisor $P$ of $\varphi(F)$ and $\varphi(F')$ lies in $\K[y,\bar{x}]$ and divides $\varphi(D_j)$ in $\K[y,\bar{x}]$ for all $j \in [b]$ by factorial closure, forcing $\deg_{\bar{x}_j} P = 0$ for every $j$ and hence $P \in \K[y]$.

Later we will need to trap a set $\cF \subseteq R'_{\le d}$ of span dimension at most $m$ inside a bounded-dimension factorially closed subalgebra of a $B$-strong quotient ring $R' = S'/(U')$ without raising the strength required of $U'$. Forming a $B$-hull inside $R'$ via Lemma~(lem:regularization) would require $U'$ to satisfy a stronger threshold $h_{B, m\mathbf{1}_{\le d}}$ depending on $m$, which becomes circular when $m$ itself depends on the ambient strength level (as in Section~(sec:closure), where the ambient threshold $B_0$ fixes the block dimension bound $\bar{Z}^{\max}$, which in turn sets the degree-$d$ threshold $K_d$, creating a cycle $B_0 \to \bar{Z}^{\max} \to K_d \to B_0$). Regularizing the lift of $\cF$ together with $U'$ directly over ambient relation space $0$ inside $S'$---where strength is infinite---breaks this circularity completely:

**Lemma (Bounded-dimension factorial closure in $B$-strong quotient rings).** 
Let $S'$ be a standard-graded polynomial ring, let $U' \subseteq S'_{\le e}$ be $B$-strong, put $R' = S'/(U')$ with quotient map $\pi\colon S' \twoheadrightarrow R'$, and let $\cF \subseteq R'_{\le d}$ ($1 \le d \le e$) be a set of forms with $\dim\Span\cF \le m$. Put
\[
  D = \bigl\|C_{B,\, \delta_{U'} + m\mathbf{1}_{\le d}}(\mathbf{0})\bigr\|_1.
\]
Then there exists a finitely generated positively graded subalgebra $A_{\cF} \subseteq R'$ containing $\cF$ with $\dim (A_{\cF})_{\le r} \le \binom{D+r}{r}$ for all $r \ge 0$ such that $A_{\cF}$ is *factorially closed* in $R'$: whenever a nonzero homogeneous $f \in A_{\cF}$ factors as $f = pq$ in $R'$, both $p$ and $q$ lie in $A_{\cF}$.

**Proof.** 
Choose a graded lift $\widetilde{W} = \bigoplus_{i=1}^d \widetilde{W}_i \subseteq S'_{\le d}$ of $\bigoplus_{i=1}^d (\Span\cF)_i$, so $\delta_{\widetilde{W}} \le m\mathbf{1}_{\le d}$ (any degree-$0$ elements of $\cF$ lie in $\K \subseteq A_{\cF}$). Apply Lemma~(lem:regularization)(b) inside $S'$ over ambient relation space $0$ and $V = 0$ ($\smin_{S'}(0) = \infty$) with $G = B$, $\mu = \delta_{U'} + m\mathbf{1}_{\le d}$, and $X = U' + \widetilde{W} \subseteq S'_{\le e}$. This produces a $B$-strong graded subspace $\widehat{Z} \subseteq S'_{\le e}$ with $\dim\widehat{Z} \le D$ and $U' + \widetilde{W} \subseteq \K[\widehat{Z}]$. Set $A_{\cF} = \pi(\K[\widehat{Z}]) \subseteq R'$. Clearly $\cF \subseteq A_{\cF}$, and since $A_{\cF}$ is generated by at most $D$ forms of positive degrees, $\dim (A_{\cF})_{\le r} \le \binom{D+r}{r}$.

If $\widehat{Z} = 0$, then $A_{\cF} = \K = (R')^\times \cup \{0\}$ and the claim is trivial. Assume $\dim\widehat{Z} \ge 1$. By Lemma~(lem:freeness)(1) in $S'$ over $0$, $\K[\widehat{Z}]$ is a graded polynomial ring and $S' = \bigoplus_\iota \K[\widehat{Z}] e_\iota$ is free over $\K[\widehat{Z}]$ with $e_0 = 1$ and $\deg e_\iota \ge 1$ for all $\iota \neq 0$. Setting $I_0 = (U')\K[\widehat{Z}] \subset \K[\widehat{Z}]$ (using $U' \subseteq \K[\widehat{Z}]$), freeness gives $(U')S' = \bigoplus_\iota I_0 e_\iota$ and $(U')S' \cap \K[\widehat{Z}] = I_0$, identifying $A_{\cF} \cong \K[\widehat{Z}]/I_0$ and exhibiting $R' = \bigoplus_\iota A_{\cF}\, \bar{e}_\iota$ as a free $A_{\cF}$-module with $\bar{e}_0 = 1$ and $\deg\bar{e}_\iota \ge 1$ for $\iota \neq 0$.

Now let $f \in A_{\cF}\setminus\{0\}$ be homogeneous and let $p \in R'$ be an irreducible homogeneous divisor of $f$ in the UFD $R'$ ($\deg p \ge 1$). Then $\mathfrak{q} = (p)R' \cap A_{\cF}$ is a nonzero ($f \in \mathfrak{q}$) homogeneous prime ideal of $A_{\cF}$, whose preimage $\mathfrak{p} \subset \K[\widehat{Z}]$ is a prime ideal containing $I_0 \supseteq U'$. By Lemma~(lem:prime-ext) in $S'$ (over $0$, applied to $\widehat{Z}$), $\mathfrak{p}S'$ is prime in $S'$, so $\mathfrak{q}R' = \mathfrak{p}S'/(U')S'$ is a prime ideal of $R'$ satisfying $0 \neq f \in \mathfrak{q}R' \subseteq (p)R'$. Writing $f = p^r h$ in $R'$ with $r \ge 1$ and $p \nmid h$ (so $h \notin (p)R' \supseteq \mathfrak{q}R'$), primality of $\mathfrak{q}R'$ forces $p \in \mathfrak{q}R' = \bigoplus_\iota \mathfrak{q}\,\bar{e}_\iota$.

Set $d_{\min} = \min\{\deg a : 0 \neq a \in \mathfrak{q} \text{ homogeneous}\} \ge 1$. Picking a nonzero $a \in \mathfrak{q}_{d_{\min}} \subseteq (p)R'$ yields $\deg p \le d_{\min}$. Writing $p = p_0 \cdot 1 + \sum_{\iota \neq 0} p_\iota \bar{e}_\iota$ with homogeneous $p_0, p_\iota \in \mathfrak{q}$, any nonzero $p_\iota$ ($\iota \neq 0$) would satisfy $\deg(p_\iota \bar{e}_\iota) \ge d_{\min} + 1 > \deg p$. Hence $p_\iota = 0$ for all $\iota \neq 0$, giving $p = p_0 \in A_{\cF}$. Since $R'$ is a positively graded UFD with $(R')^\times = \K^* \subset A_{\cF}$, every factor of $f$ in $R'$ is a scalar times a product of irreducible divisors of $f$ and therefore lies in $A_{\cF}$.

## The inductive theorem \texorpdfstring{$\cT(k,d)$
{T(k,d)}, pseudo-distance covering, and circuit reductions}

We now state the quotient-ring theorem from which Theorem~(thm:main) follows by specializing to $U = 0$ and $e = d$. Carrying an ambient relation degree bound $e \ge d$ separate from the circuit degree $d$ is essential for the induction: when Branch~A drops the circuit degree from $d$ to $d-1$ inside a graded quotient $R[y]/I_{Y^*,\alpha}$, the ambient relation ideal still contains forms of degree up to $e$, so $e$ must remain fixed across the degree descent.

**Theorem (Main quotient-ring rank theorem $\cT(k,d)$).** 
For all integers $d \ge 1$, $k \ge 2$, and $e \ge d$, there exist an ascending function $\mu_{k,d,e}\colon \N^e \to \N^e$ ($\ge B$) and a coordinatewise non-decreasing function $\xi_{k,d,e}\colon \N^e \to \N$, independent of $N$, such that for every $\mu_{k,d,e}$-strong graded subspace $U = \bigoplus_{i=1}^e U_i \subseteq S_{\le e}$ ($S = \C[x_1,\dots,x_N]$) and every simple and minimal homogeneous $\Sigma^k\Pi\Sigma\Pi^d$ identity $C = \sum_{i=1}^k T_i = 0$ in $R = S/(U)$,
\begin{equation}
  \dim_{\C}\Span_{\C}\cI(C) \le \xi_{k,d,e}(\delta_U).
\end{equation}

We prove Theorem~(thm:main-quot) by lexicographic induction on $(d,k) \in \N_{\ge 1} \times \N_{\ge 2}$. The sole base case $k = 2$ holds immediately with $\mu_{2,d,e} = B$ and $\xi_{2,d,e}(\delta) = 0$: for any $B$-strong $U$, the ring $R = S/(U)$ is a positively graded UFD with $R^\times = \K^*$ by~(I1), so a simple identity $T_1 + T_2 = 0$ forces $T_1 = -T_2 \in \K^*$ and $\cI(C) = \emptyset$. For $k \ge 3$ and $d \ge 1$, Theorem~(thm:outer-reduction) deduces $\cT(k,d)$ from $\cT(r,d)$ ($2 \le r \le k-1$) and, when $d \ge 2$, from the following bounded-strength statement, which Sections~5--6 prove from $\cT(r,d)$ ($2 \le r \le k-1$) and $\cT(k,d-1)$:

\medskip
\noindent**Statement $\BS(k,d)$ (Bounded strength; $d \ge 2$, $k \ge 3$).**
*For every $e \ge d$ and $s_0 \ge 1$, there exist an ascending function $\mu^{\mathrm{bs*}_{k,d,e,s_0}\colon \N^e \to \N^e$ and a coordinatewise non-decreasing function $\xi^{\mathrm{bs}}_{k,d,e,s_0}\colon \N^e \to \N$ (independent of $N$) such that $\dim_{\C}\Span_{\C}\cI(C) \le \xi^{\mathrm{bs}}_{k,d,e,s_0}(\delta_U)$ for every $\mu^{\mathrm{bs}}_{k,d,e,s_0}$-strong graded $U \subseteq S_{\le e}$ and every simple minimal homogeneous $\Sigma^k\Pi\Sigma\Pi^d$ identity $C = \sum_{i=1}^k T_i = 0$ in $R = S/(U)$ whose degree-$d$ factors $F \in \cI(C) \cap R_d$ all satisfy $s_R(F) < s_0$.}

### Pseudo-distance and far-isolated tuples

For $R = S/(U)$, $d \ge 1$, a graded subspace $V \subseteq R_{\le d}$, and a form $F \in R_d$, define the *degree-$d$ pseudo-distance*
\begin{equation}
  \psdist_d(F, V) =
  \begin{cases}
    0 & \text{if } F \in \K[V]_d, \\
    1 + \min_{Q \in \K[V]_d} s_R(F - Q) & \text{if } F \notin \K[V]_d.
  \end{cases}
\end{equation}
At $d=1$, $\K[V]_1 = V_1$ and nonzero linear forms have infinite strength, so $\psdist_1(F,V)$ is $0$ on $V_1$ and $\infty$ outside $V_1$. Four elementary properties follow directly from~(eq:psdist):

- [**(P1)**] $\psdist_d(F,V) = 0$ if and only if $F \in \K[V]_d$; $\psdist_d(F + Q_0, V) = \psdist_d(F,V)$ for all $Q_0 \in \K[V]_d$; and $\psdist_d(\lambda F, V) = \psdist_d(F,V)$ for all $\lambda \in \K^*$.

- [**(P2)**] $\psdist_d(F_1 + F_2, V) \le \psdist_d(F_1, V) + \psdist_d(F_2, V)$, since combining an $s_1$-collapse of $F_1 - Q_1$ and an $s_2$-collapse of $F_2 - Q_2$ yields an $(s_1+s_2)$-collapse of $(F_1+F_2) - (Q_1+Q_2)$.

- [**(P3)**] If $V \subseteq \K[V']$ then $\psdist_d(F,V') \le \psdist_d(F,V)$, and $\psdist_d(F,V) \le s_R(F) + 1$ for $F \neq 0$.

- [**(P4)**] For $G_1,\dots,G_r \in R_d$, we have $\K[V + \Span\{G_1,\dots,G_r\}]_d = \K[V]_d + \Span\{G_1,\dots,G_r\}$, so
\[
  \psdist_d\bigl(F, V + \Span\{G_1,\dots,G_r\}\bigr) = \min_{c \in \K^r} \psdist_d\Bigl(F - \sum_{u=1}^r c_u G_u, V\Bigr).
\]

Let $V^{\mathrm{core}} \subseteq V^{\mathrm{base}} \subseteq R_{\le d}$ be graded subspaces and set $\cQ = R_d / \K[V^{\mathrm{core}}]_d$. For $w \in \cQ$ with preimage $F \in R_d$, the quantity $D(w) = \psdist_d(F, V^{\mathrm{base}})$ is well defined by~(P1). For any finite-dimensional $Y \subseteq \cQ$, put $D_Y(w) = \min_{y \in Y} D(w - y)$; by~(P4), $D_Y$ is the function $D$ attached to $V^{\mathrm{core}} \subseteq V^{\mathrm{base}} + \widetilde{Y}$ (where $\widetilde{Y} \subseteq R_d$ lifts a basis of $Y$), and satisfies $D_Y(0) = 0$, $D_Y(\lambda w) = D_Y(w)$ ($\lambda \in \K^*$), $D_Y(u+w) \le D_Y(u) + D_Y(w)$, and $D_{Y'} \le D_Y$ whenever $Y \subseteq Y'$. We identify points of $\PP(\cQ)$ with chosen nonzero representative vectors in $\cQ$.

For $s \ge 1$, a tuple $(h_1,\dots,h_t)$ of points ($t \ge 0$; the empty tuple $\emptyset$ has span $0$ and is vacuously $s$-far) is *$s$-far* if $h_1,\dots,h_t$ are linearly independent and $D(x) \ge s$ for every nonzero $x \in \Span\{h_1,\dots,h_t\}$. Note that if $(h_1,\dots,h_t)$ is $s$-far with span $Y$ and $D_Y(h) \ge s$, then $(h_1,\dots,h_t, h)$ is $s$-far. A tuple of points in $\cG \subset \PP(\cQ)$ is *isolated in $\cG$* if its projective span contains no other point of $\cG$.

We use the fractional Sylvester--Gallai theorem~\cite[Theorem~1.6]{DGOS18} over $\C$: if a finite set $\cF$ of projective points is a *$\delta$-linear SG configuration* ($0 < \delta \le 1$), meaning every $f \in \cF$ has at least $\delta(|\cF|-1)$ partners $f' \in \cF\setminus\{f\}$ whose line with $f$ contains a third point of $\cF$, then $\dim\Span\cF \le \lceil 4/\delta \rceil - 1 \le 4/\delta$.

In Section~(sec:outer), the absence of an $M'$-far isolated $b'$-tuple means that the projective $(b'-1)$-span of every $M'$-far $b'$-tuple in $\cG$ contains an additional point of $\cG$. Projecting out a maximally sparse $M'$-far $(r-1)$-tuple $T$ reduces these higher-dimensional incidences to collinear triples in $\cQ/\Span(T)$ so that~\cite[Theorem~1.6]{DGOS18} covers a constant fraction of $\cG$; a doubling loop then absorbs every remaining $3M'$-far isolated $(b'-1)$-tuple in at most $2(b'-1)$ steps, dropping $b'$ to $b'-1$ while tripling the pseudo-distance threshold (compare~\cite[Section~4.2]{GOSSS26}).

**Proposition (Projective pseudo-distance covering).** 
Let $d \ge 1$, $M' \ge 1$, $b' \ge 1$, let $V^{\mathrm{core}} \subseteq V^{\mathrm{base}} \subseteq R_{\le d}$ be graded, and let $\cG \subset \PP(R_d/\K[V^{\mathrm{core}}]_d)$ be finite such that no $b'$-tuple of points of $\cG$ is both $M'$-far and isolated in $\cG$. Then there exists $H' \subseteq \cG$ with $|H'| \le 4^{b'+1} + (b')^3$ such that $D_{\Span H'}(g) < 3^{b'} M'$ for every $g \in \cG$. Equivalently, lifting $H'$ to $\widetilde{H}' \subseteq R_d$, every form $F \in R_d$ representing a point of $\cG$ satisfies $\psdist_d(F, V^{\mathrm{base}} + \widetilde{H}') < 3^{b'} M'$.

**Proof.** 
Partition $\cG$ into $\cG_w = \{g \in \cG : D(g) < M'\}$ and $\cG_s = \cG \setminus \cG_w$. Because the span of an $M'$-far tuple contains no point of $\cG_w$, a tuple in $\cG_s$ is $M'$-far and isolated in $\cG_s$ if and only if it is $M'$-far and isolated in $\cG$; thus $\cG_s$ inherits the hypothesis.

We first establish a dense-cover claim: whenever $b' \ge 2$ and $\cG_w = \emptyset$, there exist $H \subseteq \cG$ with $|H| \le b' + 2\cdot 4^{b'}$ and $\cG_c \subseteq \cG$ with $|\cG_c| \ge |\cG|/4^{b'-1}$ on which $D_{\Span H} < M'$. If $|\cG| \le 4^{b'}$, take $H = \cG_c = \cG$. Otherwise $|\cG| > 4^{b'} \ge 16(b'-1)$; set $\nu_r = 4^{r-b'}$ for $1 \le r \le b'$. For an $M'$-far $(r-1)$-tuple $T$ with span $Y$ ($T=\emptyset$, $Y=0$ allowed), call $h \in \cG\setminus T$ *$T$-dependent* if $|\PP(Y + \K h) \cap \cG| > r$ or $D_Y(h) < M'$. The empty tuple has $0 < \nu_1|\cG|$ dependent points (since $\cG_w = \emptyset$), whereas at $r = b'$ every $h \in \cG\setminus T$ is $T$-dependent (if $D_Y(h) \ge M'$, the $M'$-far $b'$-tuple $(T,h)$ cannot be isolated).

Let $r \in \{1,\dots,b'-1\}$ be maximal such that some $M'$-far $(r-1)$-tuple $T = (h_1,\dots,h_{r-1})$ (span $Y$) has a set $\cE$ of fewer than $\nu_r |\cG|$ dependent points; then every $M'$-far $r$-tuple has at least $4\nu_r(|\cG|-r)$ dependent points. Put $\cG_1 = \cG \setminus (\cE \cup T)$ and let $\pi\colon \cQ \to \cQ/Y$ be the projection. Since $\nu_r \le 1/4$ and $r-1 < |\cG|/16$, we have $|\cG_1| \ge \tfrac{11}{16}|\cG| \ge |\cG|/4^{b'-1}$. For each $g \in \cG_1$, the tuple $(T,g)$ is $M'$-far and $\PP(Y + \K g) \cap \cG = T \cup \{g\}$, so $\pi$ maps $\cG_1$ injectively into $\PP(\cQ/Y)$.

If some $g \in \cG_1$ has at least $\nu_r |\cG|$ points of $\cG$ with $D_{Y+\K g} < M'$, take $H = T \cup \{g\}$ and let $\cG_c$ be those points. Otherwise, for every $g \in \cG_1$, removing the fewer than $\nu_r|\cG|$ close points and the fewer than $\nu_r|\cG|$ points of $\cE$ from the at least $4\nu_r(|\cG|-r)$ dependent points of $(T,g)$ leaves at least $\tfrac{3}{2}\nu_r|\cG|$ points $g' \in \cG_1\setminus\{g\}$ for which $\PP(Y + \K g + \K g')$ contains some $p \in \cG \setminus (T \cup \{g,g'\})$. Because $\PP(Y + \K u) \cap \cG = T \cup \{u\}$ for $u \in \{g,g'\}$, the projection $\pi(p)$ is a third point on the line $\pi(g)\pi(g')$.

Call such a partner $g'$ *good* if $p$ can be chosen in $\cG_1$, and *bad* otherwise (fixing $p(g') \in \cE$). On bad points, $g' \mapsto p(g')$ is injective: if $p(g') = p(g'') = p$ with $g' \neq g''$, then the line $\pi(g)\pi(p)$ contains both $\pi(g')$ and $\pi(g'')$, placing $g'' \in \cG_1\setminus\{g,g'\}$ in $Y + \K g + \K g'$ so $g'$ would be good. Subtracting at most $|\cE| < \nu_r|\cG|$ bad points leaves at least $\tfrac{1}{2}\nu_r|\cG| \ge \tfrac{\nu_r}{2}(|\cG_1|-1)$ good partners for every $g \in \cG_1$. Thus $\pi(\cG_1)$ is a $(\nu_r/2)$-linear SG configuration of span dimension at most $8/\nu_r \le 2\cdot 4^{b'}$ by~\cite[Theorem~1.6]{DGOS18}. Lifting a basis of $\Span\pi(\cG_1)$ from $\cG_1$ together with $T$ gives $H$ and $\cG_c = \cG_1$, completing the dense-cover claim.

We now prove by induction on $b' \ge 1$ that there exists $H' \subseteq \cG$ with $|H'| \le N(b')$ and $D_{\Span H'}(g) < c(b') M'$ on $\cG$, where $c(b') = 3^{b'-1} \le 3^{b'}$, $N(1) = 0$, and
\[
  N(b') = N(b'-1) + b' + 2\cdot 4^{b'} + 2(b'-1)^2 \le 3\cdot 4^{b'} + (b')^3 \le 4^{b'+1} + (b')^3
\]
(by induction: $3\cdot 4^{b'-1} + 2\cdot 4^{b'} < 3\cdot 4^{b'}$ and $(b'-1)^3 + b' + 2(b'-1)^2 = (b')^3 - (b')^2 + 1 \le (b')^3$). For $b' = 1$, every $g \in \cG$ is an isolated $1$-tuple, which is $M'$-far if and only if $D(g) \ge M'$; thus $\cG = \cG_w$ and $H' = \emptyset$ works.

Assume $b' \ge 2$ and $\cG_s \neq \emptyset$ (else $H' = \emptyset$ works). The dense-cover claim on $\cG_s$ yields $H_1 \subseteq \cG_s$ ($|H_1| \le b' + 2\cdot 4^{b'}$), $V_1 = \Span H_1$, and $|\cG^{(1)}| \ge |\cG_s|/4^{b'-1}$, where $\cG^{(j)} = \{g \in \cG_s : D_{V_j}(g) < M'\}$ and $J_j = \cG_s \setminus \cG^{(j)}$. Iteratively, as long as $J_j$ contains a $(b'-1)$-tuple $T$ (with span $Y$) that is isolated in $J_j$ and $3M'$-far with respect to $D_{V_j}$, set $H_{j+1} = T$ and $V_{j+1} = V_j + Y$.

We claim that each such step doubles the covered set: $|\cG^{(j+1)}| \ge 2|\cG^{(j)}|$. For every $g \in \cG^{(j)}$, we have $D_Y(g) \ge M'$; otherwise some nonzero $y \in Y$ would satisfy $D_{V_j}(y) \le D_{V_j}(y-g) + D_{V_j}(g) < 2M'$, contradicting that $T$ is $3M'$-far for $D_{V_j}$. Hence $(T,g)$ is $M'$-far (since $D \ge D_{V_j}$) and therefore non-isolated in $\cG_s$, giving a point $p_g = y + \lambda g \in \cG_s \setminus (T \cup \{g\})$.

Here $\lambda \neq 0$ (any point of $\cG_s$ in $Y$ has $D_{V_j} \ge 3M'$, hence lies in $J_j$, contradicting isolation of $T$ in $J_j$), $y \neq 0$, and $p_g \in J_j$ (since $D_{V_j}(p_g) < M'$ would yield $D_{V_j}(y) < 2M'$). Moreover, $D_{V_{j+1}}(p_g) \le D_{V_j}(\lambda g) < M'$, so $p_g \in \cG^{(j+1)} \setminus \cG^{(j)}$. The map $g \mapsto p_g$ is injective on $\cG^{(j)}$, because $p_g = p_{g'}$ for distinct $g, g' \in \cG^{(j)}$ would give a nonzero $y - y' \in Y$ with $D_{V_j}(y-y') = D_{V_j}(\lambda' g' - \lambda g) < 2M'$. This proves $|\cG^{(j+1)}| \ge 2|\cG^{(j)}|$.

Since $|\cG^{(1)}| \ge |\cG_s|/4^{b'-1}$, the doubling stops after $t \le 2(b'-1)$ steps at a set $J_{t+1}$ containing no $(b'-1)$-tuple that is both isolated in $J_{t+1}$ and $3M'$-far for $D_{V_{t+1}}$ (which is the function $D$ attached to $V^{\mathrm{core}} \subseteq V^{\mathrm{base}} + \widetilde{V}_{t+1}$). Applying the induction hypothesis at $b'-1$ and $3M'$ gives $H'' \subseteq J_{t+1}$ with $|H''| \le N(b'-1)$ and $D_{V_{t+1}+\Span H''} < c(b'-1)\cdot 3M' = c(b') M'$ on $J_{t+1}$. Since $D_{V_{t+1}} < M'$ on $\cG^{(t+1)}$ and $D < M'$ on $\cG_w$, taking $H' = H_1 \cup \dots \cup H_{t+1} \cup H''$ concludes.

### Unified circuit-reduction lemmas

Whenever a class $\cK$ of pairs $(U,C)$ admits pointwise bounds $\dim\Span\cI(C) \le x(\delta)$ at each fixed $\delta = \delta_U$ under $\smin_S(U_i) \ge m(\delta)_i$ ($i \in [e]$), passing to $\mu(\delta) = \max(B(\delta), \max_{\delta' \le \delta} m(\delta'))$ and $\xi(\delta) = \max_{\delta' \le \delta} x(\delta')$ immediately upgrades them to an ascending threshold $\mu$ and a coordinatewise non-decreasing bound $\xi$, allowing each inductive step to be proved at a fixed $\delta_U$.

Every reduction in the proof passes through one of two mechanisms: taking a general graded quotient by a bounded-dimension lifted-strong space $W$ (which either merges two gates, drops the degree, or drops the strength, while lifting span bounds back up via Lemma~(lem:eval-lifting)(i)), or taking a quotient that kills at least one gate while preserving large pairwise symmetric differences among survivors (which extracts a smaller minimal identity).

**Lemma (General-quotient circuit reduction).** 
Let $U \subseteq S_{\le e}$ be $B$-strong, $R = S/(U)$, $C = \sum_{l=1}^k T_l = 0$ a simple minimal homogeneous $\Sigma^k\Pi\Sigma\Pi^d$ identity in $R$ ($k \ge 2$), and $W \subseteq R_{\le d}$ graded and $G$-lifted strong over $U$ for an ascending $G \ge B^\sharp$ ($W=0$ allowed, meaning $U$ is $G$-strong). Write $\varphi = \varphi_{W,\alpha}$ and $R'_\alpha = R[y]/I_{W,\alpha} \cong S[y]/(U')$ ($U' = U + I_{\widetilde{W},\alpha}$). For every $\alpha \in \K^{\dim W}$, $U'$ is $G$-strong in $S[y]$ with $\delta_{U'} = \delta_U + \delta_W$. For general $\alpha \in \K^{\dim W}$:

- \textup{(Gate merging.)} If $k \ge 3$ and $T_i \triangle T_j \subseteq \K[W]$ for some $i < j$, then $\varphi(T_i + T_j) = c(\alpha) y^{D_0}\varphi(\gcd_R(T_i,T_j))$ with $c(\alpha) \in \K^*$, and
\[
  \widetilde{C}_\alpha = \simc\Bigl(\varphi(T_i + T_j) + \sum_{l \neq i,j} \varphi(T_l)\Bigr) = 0
\]
is a simple minimal homogeneous $\Sigma^{k-1}\Pi\Sigma\Pi^d$ identity in $R'_\alpha$.

- \textup{(Degree or strength drop without merging.)} The circuit $\widetilde{C}_\alpha = \simc(\varphi(C)) = 0$ is a simple minimal homogeneous $\Sigma^k\Pi\Sigma\Pi^d$ identity in $R'_\alpha$. Moreover:

- [\textup{(ii-a)}] if $d \ge 2$ and $B(W,C) = \emptyset$, then $\widetilde{C}_\alpha$ is a $\Sigma^k\Pi\Sigma\Pi^{d-1}$ identity;

- [\textup{(ii-b)}] if $d \ge 2$ and $\psdist_d(F,W) < s_0$ ($s_0 \ge 1$) for all $F \in \cI(C) \cap R_d$, then every degree-$d$ irreducible factor $F'$ of $\widetilde{C}_\alpha$ satisfies $s_{R'_\alpha}(F') < s_0$.

- \textup{(Span lifting.)} In either~\textup{(i)} or~\textup{(ii)}, if $\dim\Span\cI(\widetilde{C}_\alpha) \le D'$ for general $\alpha \in \K^{\dim W}$, then $\dim\Span\cI(C) \le \binom{\dim W + d}{d}\binom{D'+d+1}{d}$.

**Proof.** 
The strength and dimension vector of $U'$ are given by~(I2). Restrict $\alpha$ to the nonempty Zariski-open subset of $\K^{\dim W}$ where: (I3)(a) holds for every $F \in \cI(C)$, for every proper nonempty sub-sum $\sum_{l \in J} T_l$, and (in~(i)) for $A_i + A_j$, where $T_i = G_{ij} A_i$, $T_j = G_{ij} A_j$, and $G_{ij} = \gcd_R(T_i,T_j)$ (here $A_i, A_j \in \K[W]_{D_0}$ and $A_i + A_j \neq 0$ by minimality since $k \ge 3$); (I3)(d) holds for every $F \in (\cI(C) \cap R_d)\setminus (W)R$; and~(I4) holds for every non-associate pair in $\cI(C)$.

Each gate of $\varphi(C)$---or of the merged circuit in~(i), since $\varphi(A_i+A_j) = c(\alpha) y^{D_0} \neq 0$---is a nonzero product of forms of degree at most $d$, and no proper nonempty sub-sum vanishes because every such sub-sum equals $\varphi(\sum_{l \in J} T_l)$ for some $\emptyset \subsetneq J \subsetneq [k]$. If an irreducible $Q \not\sim y$ divided all gates of $\varphi(C)$ (or of the merged circuit), it would divide $\varphi(F_l)$ for some irreducible $F_l \mid T_l$ (with $F_l \mid G_{ij}$ for the merged gate); then~(I4) and primality of $y$~(I3)(c) would force all $F_l$ to be associate, contradicting simplicity of $C$. Thus $\simc$ divides only by a scalar times a power of $y$, yielding a simple minimal identity by Lemma~(lem:gcd-mult)(a).

In~(ii-a), every $F \in \cI(C) \cap R_d$ either lies in $(W)R$ (so $y \mid \varphi(F)$ and its cofactor has degree $d-1$) or is absolutely reducible over $W$ (so $\varphi(F)$ splits into forms of degree at most $d-1$ by~(I3)(d)). In~(ii-b), any $F' \in \cI(\widetilde{C}_\alpha) \cap (R'_\alpha)_d$ divides $\varphi(F)$ for some $F \in \cI(C) \cap R_d$ ($F' \not\sim y$ as $d \ge 2$), so $F' \sim \varphi(F)$ and $F \notin \K[W]_d$ (otherwise $\varphi(F) = c_F(\alpha) y^d$ splits). Writing $F - Q = \sum_{u=1}^{s_0-1} A_u B_u$ with $Q \in \K[W]_d$ and $1 \le \deg A_u, \deg B_u < d$ gives
\[
  \varphi(F) = y \cdot \bigl(c_Q(\alpha) y^{d-1}\bigr) + \sum_{u=1}^{s_0-1} \varphi(A_u)\varphi(B_u),
\]
an $s_0$-collapse in $R'_\alpha$, whence $s_{R'_\alpha}(F') < s_0$.

For~(iii), every $Q \in \cI(C)$ either maps into $\K y^{\deg Q}$ (in~(i) when $Q \in T_i \triangle T_j$) or divides a gate whose image in $\widetilde{C}_\alpha$ retains every irreducible factor of $\varphi(Q)$ not associate to $y$. Hence every $\varphi(Q)$ is a polynomial of degree at most $d$ in a basis of $\Span\cI(\widetilde{C}_\alpha) + \K y$ (dimension at most $D'+1$), giving $\dim\Span\varphi(\cI(C)) \le \binom{D'+d+1}{d}$; Lemma~(lem:eval-lifting)(i) concludes.

**Lemma (Surviving minimal sub-circuit).** 
Let $C = \sum_{l=1}^k T_l = 0$ be a simple minimal homogeneous $\Sigma^k\Pi\Sigma\Pi^d$ identity in $R$ and let $\Phi\colon R \to \overline{R}$ be a graded homomorphism into a positively graded UFD $\overline{R}$ with $\overline{R}_0 = \K$. Suppose some gate satisfies $\Phi(T_l) = 0$, some gate satisfies $\Phi(T_l) \neq 0$, and every surviving pair $i < j$ ($\Phi(T_i), \Phi(T_j) \neq 0$) satisfies $\dim\Span(\Phi(T_i) \triangle \Phi(T_j)) > D$ ($D \ge 0$). Then $k \ge 4$, and some subset $J$ of surviving gates with $3 \le |J| \le k-1$ defines a simple minimal homogeneous $\Sigma^{|J|}\Pi\Sigma\Pi^d$ identity $\simc(\sum_{l \in J} \Phi(T_l)) = 0$ in $\overline{R}$ whose factor span has dimension strictly greater than $D$.

**Proof.** 
The surviving images $\Phi(T_l)$ are nonzero homogeneous products of forms of degree at most $d$ summing to $0$. Pick a minimal nonempty subset $J$ of surviving gates with $\sum_{l \in J} \Phi(T_l) = 0$. Clearly $|J| \neq 1$ (since $\Phi(T_l) \neq 0$), $|J| \neq 2$ (otherwise $\Phi(T_a) = -\Phi(T_b)$ gives $\Phi(T_a) \triangle \Phi(T_b) = \emptyset$, contradicting $> D \ge 0$), and $|J| \le k-1$ (as some gate is annihilated). Hence $3 \le |J| \le k-1$ and $k \ge 4$, and Lemma~(lem:gcd-mult)(a)--(b) concludes.

## The outer reduction for all \texorpdfstring{$d \ge 1$
{d >= 1} and \texorpdfstring{$k \ge 3$}{k >= 3}}

Fix $d \ge 1$, $k \ge 3$, and $e \ge d$, and assume $\cT(r,d)$ for all $2 \le r \le k-1$. Define
\begin{equation}
  \mu^* = \max\Bigl(\max_{2 \le r \le k-1} \mu_{r,d,e},\; B^\sharp\Bigr),
  \qquad
  \xi^* = \max_{2 \le r \le k-1} \xi_{r,d,e},
\end{equation}
which are ascending and coordinatewise non-decreasing, respectively (at $k=3$, $\mu^* = B^\sharp$ and $\xi^* = 0$). For $\delta \in \N^e$, set
\begin{align*}
  a(\delta) &= \xi^*(\delta + e_d) + 1,
  & b(\delta) &= k^2\bigl(a(\delta) + 1\bigr), \\
  M(\delta) &= \mu^*_d(\delta + e_d) + 2,
  & s^*(\delta) &= 3^{b(\delta)} M(\delta), \\
  g(\delta) &= \binom{k}{2} a(\delta) + 4^{b(\delta)+1} + b(\delta)^3.
\end{align*}

We want to force every degree-$d$ factor of $C$ within bounded pseudo-distance of a bounded-dimension subspace, or else isolate a strong degree-$d$ factor $H$ whose quotient $R/(H)$ kills a gate while keeping every surviving pairwise rank above the inductive threshold $a$. Building the core $V^{\mathrm{core}}$ in decreasing-degree order is essential here: without it, a degree-$<d$ core form $G_r$ could be canceled modulo $H$ by a degree-$d$ factor $F = G_r P + \alpha H$ lying outside $V^{\mathrm{core}}_d$, whereas choosing degree-$d$ forms first forces every such $F$ into $V^{\mathrm{core}}_d$ and collapses $\psdist_d(H, V^{\mathrm{core}}) \le 1 < M$. A second obstruction arises in degree $d$: a single factor $F = \alpha' G_r + \alpha'' H$ in $T_i \triangle T_j$ projects to $\alpha'\overline{G}_r$ in $R/(H)$ and can cancel $G_r$'s multiplicity difference. Discarding all anchors that belong to a pair with at most $a$ such core-collapsing anchors leaves an $H \in \cH \setminus \cH^{\mathrm{bad}}$ that, for each surviving pair, is either core-preserving or joined by at least $a$ other core-collapsing anchors $H_{s_u} \in \cH \setminus \{H\}$ whose witnessing factors $F_u = \alpha'_u G_{r_u} + \alpha''_u H_{s_u}$ remain linearly independent and uncancelled in $R/(H)$.

**Theorem (Priority-core and far-isolated dichotomy).** 
Let $U \subseteq S_{\le e}$ be $(\mu^* \circ t_1)$-strong and let $C = \sum_{i=1}^k T_i = 0$ be a simple minimal homogeneous $\Sigma^k\Pi\Sigma\Pi^d$ identity in $R = S/(U)$. Writing $a, b, M, s^*, g$ for their values at $\delta_U$, at least one of the following holds:

- $\dim\Span(T_i \triangle T_j) \le k^2 a$ for some $1 \le i < j \le k$;

- there exists $H \in \cI(C) \cap R_d$ with $\K H$ being $\mu^*$-lifted strong over $U$ such that, in the CM UFD $\overline{R} = R/(H)$, $\dim\Span(\overline{T}_i \triangle \overline{T}_j) \ge a$ for every pair $i < j$ with $H \nmid T_i$ and $H \nmid T_j$;

- there exists a graded subspace $V \subseteq R_{\le d}$ spanned by forms of $\cI(C)$ with $\dim V \le g$ such that $\psdist_d(F, V) < s^*$ for all $F \in \cI(C) \cap R_d$ (when $d=1$, $\cI(C) \subseteq V_1$).

**Proof.** 
Note that $a \ge 1$, $b \ge 18$, $M \ge 3$, and $\smin_S(U_i) \ge \mu^*_i(\delta_U + e_d)$ for all $i \in [e]$.

We first construct a decreasing-degree priority core $V^{\mathrm{core}}$. Iterating over all pairs $1 \le i < j \le k$, greedily select $a$ forms $G^{ij}_1,\dots,G^{ij}_a \in T_i \triangle T_j$ linearly independent of all previously selected forms, always choosing a form of largest available degree. If some pair fails, then $\dim\Span(T_i \triangle T_j) < \binom{k}{2} a \le k^2 a$, giving outcome~(1). Otherwise, the span $V^{\mathrm{core}} \subseteq R_{\le d}$ of all selected forms has dimension $\binom{k}{2} a$ and satisfies the *priority property*: whenever $\deg G^{ij}_r < d$ for some $r$, we have $(T_i \triangle T_j) \cap R_d \subseteq V^{\mathrm{core}}_d$.

Next, isolate the strong degree-$d$ factors outside $\K[V^{\mathrm{core}}]_d$:
\begin{equation}
  \cB_d = \bigl\{Q \in (\cI(C) \cap R_d) \setminus \K[V^{\mathrm{core}}]_d : \K Q \text{ is } \mu^*\text{-lifted strong over } U\bigr\}.
\end{equation}
Every $P \in (\cI(C) \cap R_d) \setminus (\cB_d \cup \K[V^{\mathrm{core}}]_d)$ fails $\mu^*$-lifted strength in degree $d$ (other degrees are guarded by $U$), so some lift $\widetilde{P}$ and $u \in U_d$ satisfy $s_R(P) \le s_S(u + \widetilde{P}) < \mu^*_d(\delta_U + e_d)$ (forcing $d \ge 2$). By~(P3), every such $P$ satisfies $\psdist_d(P, V^{\mathrm{core}}) \le s_R(P) + 1 < M$.

Let $\cB'_d \subset \PP(R_d / \K[V^{\mathrm{core}}]_d)$ be the projective image of the set $\cB_d$ in~(eq:Bd-def), equipped with the pseudo-distance $D$ attached to $V^{\mathrm{base}} = V^{\mathrm{core}}$. Suppose first that $\cB'_d$ contains an $M$-far $b$-tuple isolated in $\cB'_d$, and pick preimages $\cH = \{H_1,\dots,H_b\} \subseteq \cB_d$.

By construction, the set $\cH$ enjoys three properties. First,~\textup{(W1)}: for each $H \in \cH$, the quotient $\overline{R} = R/(H) \cong S/(U + \K\widetilde{H})$ is a positively graded CM UFD with $(H)_{<d} = 0$ and $(H)_d = \K H$, so $\overline{Q} \neq 0$ for every $Q \in \cI(C)$ non-associate to $H$. Second,~\textup{(W2)}: $\psdist_d(H^*, V^{\mathrm{core}}) \ge M$ for every nonzero $H^* \in \Span(\cH)$ (in particular, $H_1,\dots,H_b$ are linearly independent modulo $\K[V^{\mathrm{core}}]_d$). Third,~\textup{(W3)}: every $F \in \cB_d \cap (\Span(\cH) + \K[V^{\mathrm{core}}]_d)$ lies in $\K H_r + \K[V^{\mathrm{core}}]_d$ for some $r \in [b]$.

Fix $H \in \cH$ and a pair $i < j$ with $H \nmid T_i T_j$, and write $G_r = G^{ij}_r$ for its core forms. Call $H$ *core-preserving* for $(i,j)$ if $\Span\{G_r, H\} \cap (T_i \triangle T_j) \subseteq \K G_r$ for every $r \in [a]$, and *core-collapsing* otherwise (in which case some $G_r$ has degree $d$ and some $F = \alpha' G_r + \alpha'' H$ lies in $(T_i \triangle T_j) \cap R_d$ with $\alpha', \alpha'' \in \K^*$, since $H \notin T_i \triangle T_j$).

If $H$ is core-preserving for $(i,j)$, then $\overline{G}_1,\dots,\overline{G}_a$ are linearly independent in $\overline{R} = R/(H)$ by $(H)_{<d} = 0$ and~(W2). Each $\overline{G}_r$ is irreducible in $\overline{R}$: a nontrivial factorization would lift to $G_r = AB + \alpha H$ with $\alpha \neq 0$ and $\deg G_r = d$, implying $\psdist_d(H, V^{\mathrm{core}}) \le s_R(AB) + 1 \le 1 < M$, contrary to~(W2).

Moreover, $\overline{G}_r \nmid \overline{F}$ for every $F \in (T_i \triangle T_j) \setminus \{G_r\}$. Indeed, $\overline{G}_r \mid \overline{F}$ forces $1 \le \deg G_r \le \deg F \le d$ and $F \in (G_r, H)$: if $\deg F < d$ this gives $G_r \mid F$; if $\deg G_r < d = \deg F$, then $F = G_r P + \alpha H$ ($\alpha \neq 0$) with $F \in V^{\mathrm{core}}_d$ by the priority property, giving $\psdist_d(H, V^{\mathrm{core}}) \le 1 < M$; and if $\deg G_r = \deg F = d$, then $F \in \Span\{G_r, H\}$ violates core-preservation. By Lemma~(lem:gcd-mult)(c), $\overline{G}_1,\dots,\overline{G}_a$ lie in $\overline{T}_i \triangle \overline{T}_j$, giving rank at least $a$.

Suppose instead that $c$ distinct elements $H_{s_1},\dots,H_{s_c} \in \cH \setminus \{H\}$ with $H_{s_u} \nmid T_i T_j$ are core-collapsing for $(i,j)$. For each $u \in [c]$, choose $F_u = \alpha'_u G_{r_u} + \alpha''_u H_{s_u} \in (T_i \triangle T_j) \cap R_d$ with $\alpha'_u, \alpha''_u \in \K^*$. By~(P1) and~(W2), $\psdist_d(F_u, V^{\mathrm{core}}) \ge M$, so $F_u \in \cB_d$.

In $\overline{R} = R/(H)$, the images $\overline{F}_1,\dots,\overline{F}_c$ are linearly independent by~(W2) (since $H_{s_1},\dots,H_{s_c}, H$ are distinct in $\cH$) and irreducible (a lift $F_u = AB + \beta H$ with $\beta \neq 0$ would yield $\psdist_d(H - \beta^{-1}\alpha''_u H_{s_u}, V^{\mathrm{core}}) \le 1 < M$, contradicting~(W2)). If $\overline{F}_u \mid \overline{Q}$ for some $Q \in (T_i \triangle T_j)\setminus\{F_u\}$, then $\deg Q = d$ and $Q = c' F_u + \gamma H$ with $c', \gamma \in \K^*$; then $Q \equiv c'\alpha''_u H_{s_u} + \gamma H \pmod{\K[V^{\mathrm{core}}]_d}$ lies in $\cB_d$ by~(W2) and our earlier remark on $\cB_d$, contradicting~(W3) and~(W2). By Lemma~(lem:gcd-mult)(c), $\overline{F}_1,\dots,\overline{F}_c$ lie in $\overline{T}_i \triangle \overline{T}_j$, giving rank at least $c$.

Now set $\cH^{i,j} = \{H \in \cH : H \nmid T_i T_j \text{ and } H \text{ is core-collapsing for } (i,j)\}$ and let $\cH^{\mathrm{bad}} = \bigcup_{|\cH^{i,j}| \le a} \cH^{i,j}$. Since $|\cH^{\mathrm{bad}}| \le \binom{k}{2} a < b = |\cH|$, we may pick $H \in \cH \setminus \cH^{\mathrm{bad}}$. For every pair $i < j$ with $H \nmid T_i T_j$, either $H$ is core-preserving or $|\cH^{i,j}| \ge a+1$ (so $c = |\cH^{i,j}| - 1 \ge a$); in both cases $\dim\Span(\overline{T}_i \triangle \overline{T}_j) \ge a$, establishing outcome~(2).

Finally, if $\cB'_d$ contains no $M$-far isolated $b$-tuple, Proposition~(prop:covering) (with $V^{\mathrm{base}} = V^{\mathrm{core}}$) supplies $H' \subseteq \cB_d$ with $|H'| \le 4^{b+1} + b^3$ such that $V = V^{\mathrm{core}} + \Span(H')$ ($\dim V \le g$) satisfies $\psdist_d(F, V) < 3^b M = s^*$ on $\cB_d$. On $(\cI(C) \cap R_d)\setminus\cB_d$, our earlier bound together with~(P3) gives $\psdist_d(F, V) < M \le s^*$. At $d=1$, $\psdist_1 < \infty$ forces $\cI(C) \subseteq V_1$, yielding outcome~(3).

**Theorem (Outer reduction).** 
Let $d \ge 1$, $k \ge 3$, and $e \ge d$. Assume $\cT(r,d)$ for all $2 \le r \le k-1$ and, if $d \ge 2$, assume $\BS(k,d)$. Then $\cT(k,d)$ holds at $(k,d,e)$.

**Proof.** 
It suffices to exhibit pointwise bounds $m(\delta) \in \N^e$ and $x(\delta) \in \N$ at each fixed $\delta = \delta_U$, then pass to maxima over $\delta' \le \delta$ as noted in Section~3.2. Writing $a, b, M, s^*, g$ for their values at $\delta$, set $\kappa_1 = k^2 a\, \mathbf{1}_{\le d}$, $C_1 = C_{\mu^*,\kappa_1}(\delta)$, $n_1 = \|C_1\|_1$, and
\[
  x_1 = \binom{n_1+d}{d}\binom{\xi^*(\delta + C_1) + d + 1}{d}.
\]
If $d=1$, put $x_3 = g$. If $d \ge 2$, fix $s_0 = s^*(\delta)$, set $\Lambda = \max(\mu^{\mathrm{bs}}_{k,d,e,s_0}, B^\sharp)$ (ascending), $\kappa_3 = g\,\mathbf{1}_{\le d}$, $C_3 = C_{\Lambda,\kappa_3}(\delta)$, $n_3 = \|C_3\|_1$, and
\[
  x_3 = \binom{n_3+d}{d}\binom{\xi^{\mathrm{bs}}_{k,d,e,s_0}(\delta + C_3) + d + 1}{d}.
\]
Require $\smin_S(U_i) \ge m(\delta)_i = \max\bigl((\mu^* \circ t_1)(\delta),\, h_{\mu^*,\kappa_1}(\delta),\, h_{\Lambda,\kappa_3}(\delta)\bigr)_i$ (omitting the last term when $d=1$) and put $x(\delta) = \max(x_1, x_3)$.

Theorem~(thm:outer-dichotomy) gives three possibilities. Under outcome~(1), let $W \subseteq R_{\le d}$ be a $\mu^*$-hull of $\Span(T_i \triangle T_j)$ over $0$ ($\delta_W \le C_1$, $\dim W \le n_1$); Lemma~(lem:gen-quot-red)(i), $\cT(k-1,d)$ with $D' = \xi^*(\delta+C_1)$, and Lemma~(lem:gen-quot-red)(iii) yield $\dim\Span\cI(C) \le x_1$.

Under outcome~(2), apply Lemma~(lem:surviving-sub) to the quotient $R \to R/(H) \cong S/(U + \K\widetilde{H})$ with $D = a - 1 = \xi^*(\delta + e_d)$ (since $H \in \cI(C)$ annihilates at least one gate and simplicity leaves at least one gate nonzero). This produces $3 \le |J| \le k-1$ ($k \ge 4$) and a simple minimal $\Sigma^{|J|}\Pi\Sigma\Pi^d$ identity in the $\mu_{|J|,d,e}$-strong ring $R/(H)$ of factor span strictly exceeding $\xi_{|J|,d,e}(\delta + e_d)$, contradicting $\cT(|J|,d)$.

Under outcome~(3), if $d=1$ we directly have $\dim\Span\cI(C) \le \dim V \le g = x_3$. If $d \ge 2$, taking a $\Lambda$-hull $W \subseteq R_{\le d}$ of $V$ over $0$ ($\delta_W \le C_3$, $\dim W \le n_3$) gives $\psdist_d(F,W) < s_0$ on $\cI(C) \cap R_d$ by~(P3); Lemma~(lem:gen-quot-red)(ii-b), $\BS(k,d)$ at the fixed number $s_0 = s^*(\delta)$ with $D' = \xi^{\mathrm{bs}}_{k,d,e,s_0}(\delta + C_3)$, and Lemma~(lem:gen-quot-red)(iii) yield $\dim\Span\cI(C) \le x_3$.

## The disjoint-block Jacobian bound and the frozen output

Throughout Sections~5--6, fix $d \ge 2$, $k \ge 3$, $e \ge d$, and $s_0 \ge 1$, assume $\cT(r,d)$ ($2 \le r \le k-1$) and $\cT(k,d-1)$, let $\mu^*, \xi^*$ be as in~(eq:mu-xi-star), fix a $B$-strong graded $U \subseteq S_{\le e}$ of dimension vector $\delta_U$, put $R = S/(U)$, and fix a simple minimal homogeneous $\Sigma^k\Pi\Sigma\Pi^d$ identity $C = \sum_{i=1}^k T_i = 0$ in $R$ with $s_R(F) < s_0$ for every $F \in \cI(C) \cap R_d$. For graded $X \subseteq R_{\le d-1}$, we write $\tau(X) = (\dim X_{d-1},\dots,\dim X_1) \in \N^{d-1}$.

### The disjoint-block Jacobian bound

In Section~(sec:closure), we will ensure that a degree-$d$ factor $G$ cannot collide linearly with too many disjoint-block anchors $\widetilde{H}_1,\dots,\widetilde{H}_\beta$ inside $R'_\theta/(z_1)$. Each collision expresses a linear combination of $\widetilde{H}_s$ as a difference of two forms of strength less than $s_0$, hence as a $(2s_0)$-collapse. The following lemma rules out $s_1$-collapses for any sum of more than $2s_1$ nonzero forms on lifted-strong disjoint blocks (note that the threshold $m > 2s_1$ is sharp, since $\sum_{r=1}^{2s_1} x_r^2$ has an $s_1$-collapse over $\C$).

**Lemma (Disjoint-block Jacobian bound).** 
For $s_1 \ge 1$, set $\eta = \max(3, 2s_1)$ and define $B_{\eta,i}(\delta) = A(\eta,i) + 3(\|\delta\|_1 - 1)$ for $1 \le i \le e$ (with $B_{\eta,i}(\mathbf{0}) = A(\eta,i)$). Let $S'$ be a standard-graded polynomial ring, let $U' \subseteq S'_{\le e}$ be $B$-strong, put $R' = S'/(U')$, and let $Y_0 \oplus X_1 \oplus \dots \oplus X_m \subseteq R'_{\le d-1}$ be graded and $B_\eta$-lifted strong over $U'$. Put $\overline{R}' = R'/(Y_0)$ and let $\overline{X}_r$ be the image of $X_r$ in $\overline{R}'$. For any nonzero forms $f_r \in \K[\overline{X}_r]_d \setminus \{0\}$ ($1 \le r \le m$), if $m > 2s_1$, then $\overline{Q} = \sum_{r=1}^m f_r$ has no $s_1$-collapse in $\overline{R}'$.

**Proof.** 
Let $y_0$ and $x^{(r)}$ be homogeneous bases of $Y_0$ and $X_r$, and set $x = (x^{(1)},\dots,x^{(m)})$. Because $B_\eta \ge B$, Lemma~(lem:freeness)(1) gives $R' = \bigoplus_\iota \K[y_0,x]\, e_\iota$ ($e_0 = 1$). Reducing modulo $(y_0)$ gives $\overline{R}' = \bigoplus_\iota \K[\bar{x}]\,\bar{e}_\iota$, so $\bar{x}$ is algebraically independent, $A^* = \K[\bar{x}] = \bigotimes_{r=1}^m \K[\bar{x}^{(r)}]$ is a polynomial ring, and $\overline{R}'$ is free (hence flat) over $A^*$.

Let $\tilde{y}_0, \tilde{x} \subset S'$ be homogeneous lifts spanning $\widetilde{Y}_0 \oplus \widetilde{X}$, and let $g = (g_1,\dots,g_t)$ be a homogeneous basis of $U'' = U' \oplus \widetilde{Y}_0$, so $\overline{R}' = S'/(g)$. By hypothesis, $P = U'' \oplus \widetilde{X}$ satisfies $\smin_{S'}(P_i) \ge A(\eta,i) + 3(\|\delta_P\|_1 - 1)$ for all $i \in [e]$. By~(I1) with $\eta \ge 3$, $(g,\tilde{x})$ is an $\cR_\eta$-sequence in $S'$, $X = \Spec\overline{R}' = V(g) \subseteq \A^{\dim S'_1}$ is an irreducible CM variety, and $X_0 = V(g,\tilde{x})$ is a complete intersection of dimension $\dim X - |x|$ regular in codimension $\eta$.

Let $\Sigma = \{p \in X : \rank J(\tilde{x}, g)(p) < |x| + t\}$. By the Jacobian criterion~\cite[Corollary~16.20]{Eis95}, $\Sigma \cap V(\tilde{x})$ is the singular locus of $X_0$, hence has codimension at least $\eta + 1$ in $X_0$ (and is empty if $\dim X_0 \le \eta$). Since $\Sigma$ is a closed cone in $X$, every irreducible component $\Sigma_0$ of $\Sigma$ contains $0 \in V(\tilde{x})$, so $\Sigma_0 \cap V(\tilde{x}) \neq \emptyset$. Krull's height theorem yields
\[
  \dim \Sigma_0 - |x| \le \dim\bigl(\Sigma_0 \cap V(\tilde{x})\bigr) \le \dim X_0 - \eta - 1 = \dim X - |x| - \eta - 1,
\]
whence $\codim_X \Sigma_0 \ge \eta + 1 \ge 2s_1 + 1$ for every component $\Sigma_0$ of $\Sigma$ (vacuously if $\Sigma = \emptyset$).

Suppose for contradiction that $\overline{Q} = \sum_{u=1}^{s'} A_u B_u$ in $\overline{R}'$ with $s' \le s_1$ and forms $A_u, B_u$ of degrees in $[1,d-1]$. Any irreducible component $Z_0 \subseteq X$ (with prime ideal $\mathfrak{q}_0 \subset \overline{R}'$) of the cone $V(A_1,B_1,\dots,A_{s'},B_{s'})$ has $\codim_X Z_0 = \htid(\mathfrak{q}_0) \le 2s' \le 2s_1$, so $Z_0 \setminus \Sigma$ is dense in $Z_0$. Differentiating a lift
\[
  \sum_{r=1}^m f_r(\tilde{x}^{(r)}) = \sum_{u=1}^{s'} \widetilde{A}_u \widetilde{B}_u + \sum_{j=1}^t g_j h_j
\]
at any point $p \in Z_0 \setminus \Sigma$ (where $\widetilde{A}_u, \widetilde{B}_u, g_j$ vanish and the gradients of $\tilde{x}$ and $g$ are linearly independent) forces all partial derivatives $\partial_{x^{(r)}_a} f_r$ to vanish on $Z_0 \setminus \Sigma$ and hence on $Z_0$. Thus the ideal $J_f = (\partial_{x^{(r)}_a} f_r)_{r,a}$ lies inside $\mathfrak{q}_0 \cap A^*$.

By the weighted Euler identity $d\cdot f_r = \sum_a (\deg x^{(r)}_a) x^{(r)}_a \partial_{x^{(r)}_a} f_r$ in characteristic zero, each block ideal $J_r = (\partial_{x^{(r)}_a} f_r)_a \subseteq \K[\bar{x}^{(r)}]$ is nonzero and proper (its generators have degree $d - \deg x^{(r)}_a \ge 1$). Disjointness of blocks gives $\htid_{A^*}(J_f) \ge m$, and Going-Down for the flat extension $A^* \hookrightarrow \overline{R}'$~\cite[Theorem~9.5]{Mat89} yields $m \le \htid(\mathfrak{q}_0 \cap A^*) \le \htid(\mathfrak{q}_0) \le 2s_1$, a contradiction.

### Construction of the frozen output

We now construct, inside $R_{\le d-1}$, either a lifted-strong subspace $Y^*$ that kills all absolutely irreducible degree-$d$ factors ($B(Y^*,C) = \emptyset$, allowing an immediate degree drop to $\cT(k,d-1)$) or a *frozen output*: a base $Y^*$ together with $\beta$ pairwise disjoint, lifted-strong blocks $X_1,\dots,X_\beta$ over $Y^*$ hosting absolutely irreducible degree-$d$ factors $H_1,\dots,H_\beta \in B(Y^*,C)$ with $H_s \in \K[Y^* \oplus X_s]_d$. The key mechanism is a restart loop governed by the lexicographic potential $\tau_{\max}(t)$: whenever a greedy extension fails to find a block $X_{s+1}$ disjoint and lifted strong over the current blocks $Z_s$, regularizing every surviving factor's collapse over $Z_s$ strictly lowers $\tau_{\max}$ by Lemma~(lem:regularization)(b)(4), so K\"onig's lemma bounds the number of restarts uniformly in $(k,d,e,\delta_U,s_0)$.

Three parameter choices govern the construction. First, in Section~(sec:closure) each of the $\binom{k}{2}$ gate pairs can disqualify at most $4s_0$ anchors through linear collisions (Lemma~(lem:jacobian) with $s_1 = 2s_0$) and at most $C^*_{\mathrm{IB}}(d)$ anchors through non-primality (Theorem~(thm:cib)), so taking $C_{\mathrm{bad}} = 4s_0 + C^*_{\mathrm{IB}}(d)$ and $\beta = \binom{k}{2} C_{\mathrm{bad}} + 1$ guarantees at least one anchor simultaneously good for every pair. Second, the target floor $B_0 = \max(B_{\mathrm{out}},\, 2\mu^* \circ t_{e_1},\, 2B_{\mathrm{base}} \circ t_{e_1})$ builds in a degree-$1$ shift $t_{e_1}$ for the fresh variable $z_1$ and a factor-$2$ strength buffer so that~\cite[Proposition~5.14(3)]{OS24} converts single-lift $2G$-strength across $\psi_{Y^*,\theta}$ into full all-lift $G$-strength (Lemma~(lem:strength-transfer)). Third, the backward strength ladder $B^{(\beta)}_t = B_0 \le \dots \le B^{(0)}_t = B^{(t)}_{Y^*}$ is built in reverse so that each of the $\beta$ block-extension or restart steps carries one regularization headroom $h_{B^{(s+1)}_t, m^{(s+1)}_t}$ while keeping the final union $Z_\beta$ at strength $B_0$.

\medskip
\noindent**Parameters.**
Using only $(k,d,e,\delta_U,s_0)$ and the fixed functions $B$, $B^\sharp$, $\mu^*$, $\mu_{k,d-1,e}$, $A(\cdot,\cdot)$, $C_{G,\mu}$, and $h_{G,\mu}$:

- Put $\kappa_0 = 2s_0\,\mathbf{1}_{<d}$. For each $F \in \cI(C) \cap R_d$, fix an $s_0$-collapse $F = \sum_{u=1}^{s_0} A_u B_u$ and define $\collapse(F) = \{A_1, B_1, \dots, A_{s_0}, B_{s_0}\}\setminus\{0\} \subseteq R_{\le d-1}$.

- Put $C^*_{\mathrm{IB}}(d) = \tfrac{1}{2}(d-1)(d+1)(d+2)$ as in~(eq:cib-def), $C_{\mathrm{bad}} = 4s_0 + C^*_{\mathrm{IB}}(d)$, and $\beta = \binom{k}{2} C_{\mathrm{bad}} + 1$.

- Put $\eta_{\mathrm{jac}} = \max(3, 4s_0)$ and $B_{\mathrm{base}} = B_{\eta_{\mathrm{jac}}}$ as in Lemma~(lem:jacobian) (with $s_1 = 2s_0$).

- Put $B_{\mathrm{out}} = \max(\mu_{k,d-1,e}, B^\sharp)$ and $B_0 = \max(B_{\mathrm{out}},\, 2\mu^* \circ t_{e_1},\, 2B_{\mathrm{base}} \circ t_{e_1})$. Both are ascending (since $(2G \circ t_{e_1})(\delta) = 2G(\delta + e_1) \ge G(\delta) \ge B(\delta)$ for ascending $G$), and $B_0 \ge B_{\mathrm{out}} \ge B^\sharp$.

\medskip
\noindent**Recursive bounds.**
Define vectors $\bar{Y}_t, \bar{M}_t \in \N^e$ ($t \ge 0$) recursively from $\bar{Y}_0 = \mathbf{0}$ and $\bar{M}_0 = \kappa_0$:

- *Ladder:* put $B^{(\beta)}_t = B_0$, and for $s = \beta - 1, \dots, 0$ put
\[
  m^{(s+1)}_t(\delta') = C_{B^{(s+1)}_t,\bar{M}_t}(\delta'),
  \qquad
  B^{(s)}_t(\delta') = h_{B^{(s+1)}_t, m^{(s+1)}_t(\delta')}(\delta'),
\]
setting $B^{(t)}_{Y^*} = B^{(0)}_t$.

- Put $\bar{Y}^*_t = C_{B^{(t)}_{Y^*},\bar{Y}_t}(\delta_U)$, $\bar{Z}_{t,0} = \bar{Y}^*_t$, and $\bar{Z}_{t,s+1} = \bar{Z}_{t,s} + m^{(s+1)}_t(\delta_U + \bar{Y}^*_t)$ for $0 \le s < \beta$.

- Put $\bar{Y}_{t+1} = \bar{Z}_{t,\beta-1}$ and
\[
  \bar{M}_{t+1} = \max_{0 \le s < \beta} C_{B^{(s+1)}_t,\, m^{(s+1)}_t(\delta_U + \bar{Z}_{t,s})}(\delta_U + \bar{Z}_{t,s}).
\]

By downward induction via Lemma~(lem:regularization)(a), each $m^{(s+1)}_t$ is non-decreasing and each $B^{(s)}_t$ is ascending, with $B^{(t)}_{Y^*} = B^{(0)}_t \ge \dots \ge B^{(\beta)}_t = B_0$; moreover, $m^{(1)}_t(\delta') \ge \bar{M}_t$ implies $B^{(t)}_{Y^*} \ge h_{B^{(1)}_t,\bar{M}_t}$. All of these functions and vectors depend solely on $(k,d,e,\delta_U,s_0)$ and not on the run.

\medskip
\noindent**Invariant at round $t$.**
We maintain a $B_0$-lifted-strong graded subspace $Y^{(t)} \subseteq R_{\le d-1}$ with $\delta_{Y^{(t)}} \le \bar{Y}_t$, and for every $F \in B(Y^{(t)}, C)$ (defined in~(eq:B-YC)) a graded subspace $X^{(t)}_F \subseteq R_{\le d-1}$ with $\delta_{X^{(t)}_F} \le \bar{M}_t$ and $F \in \K[Y^{(t)} + X^{(t)}_F]_d$. Define the lexicographic potential
\begin{equation}
  \tau_{\max}(t) = \max^{\mathrm{lex}}_{F \in B(Y^{(t)}, C)} \tau(X^{(t)}_F) \in \N^{d-1},
\end{equation}
with $\tau_{\max}(t) = \mathbf{0}$ when $B(Y^{(t)}, C) = \emptyset$. Since $F \in B(Y^{(t)}, C)$ implies $F \notin (Y^{(t)})R$ and hence $X^{(t)}_F \neq 0$, we have $\tau_{\max}(t) = \mathbf{0}$ if and only if $B(Y^{(t)}, C) = \emptyset$, and $\tau_{\max}(t) \le (\bar{M}_{t,d-1},\dots,\bar{M}_{t,1})$.

\medskip
\noindent**Initialization ($t = 0$).**
Put $Y^{(0)} = 0$ (which is $B_0$-lifted strong when $U$ is $B_0$-strong). Note that $B(0,C) = \cI(C) \cap R_d$: in a $B$-hull $X$ of $F \in \cI(C) \cap R_d$ over $0$ with basis $x$, $F$ is irreducible in $R$ and hence in $\K[x] = \overline{\Frac(\K[0])}[x]$. For each $F \in B(0,C)$, let $X^{(0)}_F = \bigoplus_{i=1}^{d-1} \Span(\collapse(F) \cap R_i)$, giving $\delta_{X^{(0)}_F} \le \kappa_0 = \bar{M}_0$ and $F \in \K[X^{(0)}_F]_d$.

\medskip
\noindent**Round $t$.**
First, let $Y^* \subseteq R_{\le d-1}$ be a $B^{(t)}_{Y^*}$-hull of $Y^{(t)}$ over $0$ ($\mu = \bar{Y}_t$, $r = d-1$, so $\delta_{Y^*} \le \bar{Y}^*_t$). Lemma~(lem:abs-irred)(2) gives $B(Y^*, C) \subseteq B(Y^{(t)}, C)$. If $B(Y^*, C) = \emptyset$, stop in *Branch~A* at $Y^*$.

Otherwise $B(Y^*, C) \neq \emptyset$. Set $Z_0 = Y^*$, and for $s = 0,\dots,\beta-1$ (maintaining that $Z_s$ is $B^{(s)}_t$-lifted strong) do the following:

- For each $F \in B(Y^*, C)$, apply Lemma~(lem:regularization)(b) to the quadruple $(V, X, G, \mu) = (Y^*,\allowbreak X^{(t)}_F,\allowbreak B^{(s+1)}_t,\allowbreak \bar{M}_t)$ (valid since $B^{(t)}_{Y^*} \ge h_{B^{(1)}_t,\bar{M}_t} \ge h_{B^{(s+1)}_t,\bar{M}_t}$) to obtain a graded subspace $X^{\mathrm{c}(s+1)}_F \subseteq R_{\le d-1}$ such that $Y^* \oplus X^{\mathrm{c}(s+1)}_F$ is $B^{(s+1)}_t$-lifted strong and
\begin{gather*}
  F \in \K[Y^* + X^{(t)}_F]_d \subseteq \K[Y^* \oplus X^{\mathrm{c}(s+1)}_F]_d, \\
  \delta_{X^{\mathrm{c}(s+1)}_F} \le m^{(s+1)}_t(\delta_U + \delta_{Y^*}),
  \qquad
  \tau(X^{\mathrm{c}(s+1)}_F) \le_{\mathrm{lex}} \tau(X^{(t)}_F).
\end{gather*}

- If some $H_{s+1} \in B(Y^*, C)$ has $Z_s + X^{\mathrm{c}(s+1)}_{H_{s+1}}$ direct and $B^{(s+1)}_t$-lifted strong (automatic at $s=0$), put $X_{s+1} = X^{\mathrm{c}(s+1)}_{H_{s+1}}$ and $Z_{s+1} = Z_s \oplus X_{s+1}$, giving $\delta_{Z_{s+1}} \le \delta_{Z_s} + m^{(s+1)}_t(\delta_U + \bar{Y}^*_t)$.

- Otherwise ($1 \le s \le \beta-1$), *restart*: set $Y^{(t+1)} = Z_s$ ($\delta_{Z_s} \le \bar{Z}_{t,s} \le \bar{Y}_{t+1}$). For every $F \in B(Z_s, C) \subseteq B(Y^*, C)$, apply Lemma~(lem:regularization)(b) to $(Z_s,\, X^{\mathrm{c}(s+1)}_F,\, B^{(s+1)}_t,\, m^{(s+1)}_t(\delta_U + \delta_{Z_s}))$ to obtain $X^{(t+1)}_F$; this is valid because $Z_s$ is $B^{(s)}_t$-lifted strong and $\delta_{X^{\mathrm{c}(s+1)}_F} \le m^{(s+1)}_t(\delta_U + \delta_{Y^*}) \le m^{(s+1)}_t(\delta_U + \delta_{Z_s})$. Then $\delta_{X^{(t+1)}_F} \le \bar{M}_{t+1}$ and, since the equality condition of Lemma~(lem:regularization)(b)(4) failed for every $F \in B(Y^*, C)$, we have $\tau(X^{(t+1)}_F) <_{\mathrm{lex}} \tau(X^{\mathrm{c}(s+1)}_F) \le_{\mathrm{lex}} \tau_{\max}(t)$ for all $F \in B(Y^{(t+1)}, C)$. Since $\tau_{\max}(t) \neq \mathbf{0}$, the potential~(eq:tau-max) strictly decreases ($\tau_{\max}(t+1) <_{\mathrm{lex}} \tau_{\max}(t)$) and restores the invariant at round $t+1$.

Reaching $s = \beta$ terminates with the *frozen output* $(Y^*, Z_\beta, H_1,\dots,H_\beta)$.

**Proposition (Termination and frozen output).** 
The set $\cW$ of finite sequences $(\omega_0,\dots,\omega_T)$ in $\N^{d-1}$ with $\omega_t \le (\bar{M}_{t,d-1},\dots,\bar{M}_{t,1})$ and $\omega_{t+1} <_{\mathrm{lex}} \omega_t$ is finite. Let $T_{\max} \ge 1$ be the maximum length of a sequence in $\cW$, and define
\begin{equation}
  m^{\mathrm{alg}}(\delta_U, s_0) = \max_{0 \le t \le T_{\max}} h_{B^{(t)}_{Y^*},\bar{Y}_t}(\delta_U) \in \N^e
\end{equation}
(so $m^{\mathrm{alg}}(\delta_U, s_0) \ge B^{(0)}_{Y^*}(\delta_U) \ge B_0(\delta_U) \ge B_{\mathrm{out}}(\delta_U) \ge B^\sharp(\delta_U)$). If $\smin_S(U_i) \ge m^{\mathrm{alg}}(\delta_U, s_0)_i$ for all $i \in [e]$, then every step is defined and the construction terminates in some round $t < T_{\max}$ either:

- in Branch~A at a $B^{(t)}_{Y^*}$- (hence $B_0$-, $B_{\mathrm{out}}$-, $B^\sharp$-) lifted-strong $Y^* \subseteq R_{\le d-1}$ with $\delta_{Y^*} \le \bar{Y}^{*\max} = \max_{t \le T_{\max}} \bar{Y}^*_t$ and $B(Y^*, C) = \emptyset$; or

- with a frozen output satisfying:

- [\textup{**(F1)**}] $Y^* \subseteq R_{\le d-1}$ is $B^{(t)}_{Y^*}$- (hence $B_0$-, $B_{\mathrm{out}}$-, $B^\sharp$-) lifted strong, $\delta_{Y^*} \le \bar{Y}^{*\max}$, and $B(Y^*, C) \neq \emptyset$;

- [\textup{**(F2)**}] $Z_\beta = Y^* \oplus X_1 \oplus \dots \oplus X_\beta \subseteq R_{\le d-1}$ is $B_0$-lifted strong, $\delta_{Z_\beta} \le \bar{Z}^{\max} = \max_{t \le T_{\max}} \bar{Z}_{t,\beta}$, and $H_1,\dots,H_\beta \in B(Y^*, C)$ are pairwise non-associate with $H_s \in \K[Y^* \oplus X_s]_d$ for all $s \in [\beta]$.

**Proof.** 
Ordered by extension, $\cW$ is a finitely branching tree with no infinite branch (since $<_{\mathrm{lex}}$ is a well-order), hence finite by K\"onig's lemma. Under $\smin_S(U_i) \ge m^{\mathrm{alg}}_i$, $U$ is $B$-strong and initialization succeeds. Whenever rounds $0,\dots,t-1$ end in restarts, $(\tau_{\max}(0),\dots,\tau_{\max}(t)) \in \cW$ forces $t + 1 \le T_{\max}$, so round $t$'s hull $Y^*$ is supported by $m^{\mathrm{alg}}$ and the run terminates in a round $t < T_{\max}$ in Branch~A or at $s = \beta$.

At $s = \beta$, reducing modulo $(Y^*)$ maps $H_1,\dots,H_\beta$ to nonzero degree-$d$ forms on the algebraically independent variable blocks $\overline{X}_1,\dots,\overline{X}_\beta$ in $R/(Y^*)$ (Lemma~(lem:freeness)(1)). Hence $H_1 \bmod (Y^*),\dots,H_\beta \bmod (Y^*)$ are linearly independent, so $H_1,\dots,H_\beta$ are pairwise non-associate.

## Targeted quotients, the disjoint-block bound, and closing the induction

### Targeted-quotient survival and lifted-strength transfer

Given a frozen output (F1)--(F2), we pass to a general quotient $\psi = \varphi_{Y^*,\theta}\colon R[z_1] \to R'_\theta = R[z_1]/I_{Y^*,\theta}$, turning the anchors $H_s$ into irreducible forms $\widetilde{H}_s \in \K[z_1,\psi(X_s)]_d \setminus (z_1)$ on disjoint blocks. To annihilate the gates divisible by $\widetilde{H}_s$ while preserving the rank of surviving pairs, we next take a *targeted quotient* $\varphi_{V_s(\theta),\gamma}$ along the irreducible hypersurface $Z(\widetilde{H}_s)$. Two obstructions must be excluded for a factor $G \in T'_i \triangle T'_j$ to survive inside $\varphi_\gamma(T'_i) \triangle \varphi_\gamma(T'_j)$: if $(\widetilde{H}_s, G)R'_\theta$ is not prime, $G$ can share a factor with another element on all of $Z(\widetilde{H}_s)$; and if another factor $F \in T'_i \triangle T'_j$ lies in $(G, \widetilde{H}_s)R'_\theta$ (for instance $F = \widetilde{H}_s + P' G$), then $\varphi_\gamma(F)$ can cancel $\varphi_\gamma(G)$ on $Z(\widetilde{H}_s)$. The following theorem shows that excluding these two obstructions suffices.

**Theorem (Targeted-quotient factor survival).** 
Let $R' = S'/(U')$ where $U' \subseteq S'_{\le e}$ is $B$-strong, let $W \subseteq R'_{\le d}$ be $B^\sharp$-lifted strong over $U'$ (with homogeneous basis $w$), let $H \in \K[W]_d$ be irreducible, and write $\varphi_\gamma = \varphi_{W,\gamma}\colon R'[y] \to R''_\gamma = R'[y]/I_{W,\gamma}$ for $\gamma \in Z(H) \subseteq \K^{\dim W}$. Let $T'_i, T'_j \in R'\setminus\{0\}$ be homogeneous products of forms of degree at most $d$ with $H \nmid T'_i T'_j$, let $G \in (T'_i \triangle T'_j) \setminus \K[W]$ satisfy that $(H, G)R'$ is prime, and assume:

- [\textup{**(N)**}] every $F \in (T'_i \triangle T'_j) \setminus (\K[W] \cup \{G\})$ satisfies $F \notin (G, H)R'$.

Then for general $\gamma \in Z(H)$:

- $\varphi_\gamma(F) \neq 0$ for every irreducible $F \mid T'_i T'_j$, so $\varphi_\gamma(T'_i), \varphi_\gamma(T'_j) \neq 0$;

- $\varphi_\gamma(G) \notin \K[y]$, and every irreducible factor $Q \not\sim y$ of $\varphi_\gamma(G)$ in $R''_\gamma$ (at least one exists) is associate to an element of $\varphi_\gamma(T'_i) \triangle \varphi_\gamma(T'_j)$; in particular, $\varphi_\gamma(G)$ is a product of at most $\deg G$ elements of $\Span(\varphi_\gamma(T'_i) \triangle \varphi_\gamma(T'_j)) + \K y$.

**Proof.** 
By~(I2) and Lemma~(lem:freeness)(1), $R''_\gamma$ is a positively graded CM UFD with units $\K^*$, $Z(H) \subseteq \K^{\dim W}$ is an irreducible hypersurface with radical ideal $(H) \subset \K[w]$, and $R' = \bigoplus_\iota \K[W] e_\iota$ ($e_0 = 1$).

For~(1), writing each irreducible $F \mid T'_i T'_j$ as $F = \sum_\iota Q_\iota(w) e_\iota$, the condition $H \nmid F$ ensures some $Q_\iota \notin (H)\K[w]$, so $\varphi_\gamma(F) \neq 0$ on the nonempty open set $\{Q_\iota(\gamma) \neq 0\} \cap Z(H)$.

For~(2), set $\cE = (T'_i \triangle T'_j) \setminus (\K[W] \cup \{G\})$. Taking a $B$-hull $V = W \oplus X \subseteq R'_{\le d}$ over $W$ of $\{G\}$ (if $\cE = \emptyset$) or of $\{G, F\}$ (for each $F \in \cE$), extend $w$ by a homogeneous basis $v = (v_1,\dots,v_b)$ of $X$ ($b \ge 1$ since $G \notin \K[W]$) and put $A = \K[w,v]$. By Lemmas~(lem:freeness) and~(lem:prime-ext), $(H, G)A = (H, G)R' \cap A$ is prime and $\K[y, \bar{v}] \subseteq R''_\gamma$ ($\bar{v} = \varphi_\gamma(v)$) is factorially closed.

Write $G = \sum_{\mathbf{e}} c_{\mathbf{e}}(w) v^{\mathbf{e}}$. Since $G \notin \K[W]$, some $\mathbf{e}_* \neq \mathbf{0}$ has $c_{\mathbf{e}_*} \neq 0$ of weighted degree at most $\deg G - 1 \le d - 1 < d = \deg H$, so $c_{\mathbf{e}_*} \notin (H)$. On the nonempty open set $\{c_{\mathbf{e}_*}(\gamma) \neq 0\} \cap Z(H)$, we have $\varphi_\gamma(G) \notin \K[y]$.

When $F \in \cE$ is present, Lemma~(lem:prime-ext) gives $F \notin (G, H)A$. Put $R_H = \K[w]/(H)$ and $K_H = \Frac(R_H)$, so $A/(H)A = R_H[v]$. Because $\overline{G} = G \bmod (H)A$ has positive $v$-degree, $(\overline{G})R_H[v] \cap R_H = 0$; primality of $(\overline{G})R_H[v]$ makes $\overline{G}$ irreducible in $K_H[v]$ with $(\overline{G})K_H[v] \cap R_H[v] = (\overline{G})R_H[v]$. Hence $\overline{G} \nmid \overline{F}$ in $K_H[v]$ (else $F \in (G, H)A$). For each $j \in [b]$, Gauss's lemma makes $\overline{G}$ and $\overline{F}$ coprime in $K_H(v_{\neq j})[v_j]$; clearing denominators and extracting a homogeneous component outside $(H)A$ gives
\[
  A_j G + B_j F \equiv D_j \pmod{(H)A}, \qquad D_j \in \K[w, v_{\neq j}] \setminus (H)A.
\]
Restrict $\gamma \in Z(H)$ to the nonempty Zariski-open subset where~(1), $c_{\mathbf{e}_*}(\gamma) \neq 0$, and $\varphi_\gamma(D_j) \neq 0$ (for all $F \in \cE$ and $j \in [b]$) hold simultaneously. Factorial closure of $\K[y,\bar{v}]$ forces any common divisor of $\varphi_\gamma(G)$ and $\varphi_\gamma(F)$ to divide $\varphi_\gamma(D_j) \in \K[y, \bar{v}_{\neq j}]\setminus\{0\}$ for every $j$, hence to lie in $\K[y]$.

Meanwhile, every $F \in (T'_i \triangle T'_j) \cap \K[W]$ satisfies $\varphi_\gamma(F) \in \K^* y^{\deg F}$ by~(1). Since $y$ is prime in $R''_\gamma$~(I3)(c), no irreducible factor $Q \not\sim y$ of $\varphi_\gamma(G)$ divides $\varphi_\gamma(F)$ for any $F \in (T'_i \triangle T'_j)\setminus\{G\}$. Lemma~(lem:gcd-mult)(c) places every such $Q$ in $\varphi_\gamma(T'_i) \triangle \varphi_\gamma(T'_j)$; since $\varphi_\gamma(G) \notin \K[y]$, at least one such $Q$ exists, and factoring $\varphi_\gamma(G)$ in the UFD $R''_\gamma$ gives at most $\deg G$ irreducible factors, each in $\K^*(\varphi_\gamma(T'_i) \triangle \varphi_\gamma(T'_j)) \cup \K^* y$.

When we push the disjoint blocks $X_1,\dots,X_\beta$ forward across $\psi = \varphi_{Y^*,\theta}$ into $R'_\theta$, a single homogeneous lift in $S[z_1]$ can lose strength when adjusted by elements of $U'_\theta$; the factor-$2$ buffer built into $B_0 \ge \max(2\mu^* \circ t_{e_1}, 2B_{\mathrm{base}} \circ t_{e_1})$ transfers single-lift $2G$-strength to full all-lift $G$-strength via~\cite[Proposition~5.14(3)]{OS24}.

**Lemma (Lifted-strength transfer across $\psi_{Y^*,\theta}$).** 
In a frozen output~\textup{(F1)--(F2)} of Proposition~(prop:frozen), for $\theta \in \K^{\dim Y^*}$ write $\psi = \varphi_{Y^*,\theta}\colon R[z_1] \to R'_\theta = R[z_1]/I_{Y^*,\theta} \cong S[z_1]/(U'_\theta)$ ($U'_\theta = U + I_{\widetilde{Y}^*,\theta}$, which is $B_0$-strong of dimension vector $\delta_U + \delta_{Y^*} \le \delta_U + \bar{Y}^{*\max}$ by~\textup{(I2)}), and put
\[
  V_{\mathrm{all}}(\theta) = \K z_1 + \sum_{s=1}^\beta \psi(X_s),
  \qquad
  V_s(\theta) = \K z_1 + \psi(X_s),
  \qquad
  \widetilde{H}_s = \psi(H_s) \quad (s \in [\beta]).
\]
Then for every $\theta \in \K^{\dim Y^*}$:

- $V_{\mathrm{all}}(\theta) = \K z_1 \oplus \psi(X_1) \oplus \dots \oplus \psi(X_\beta) \subseteq (R'_\theta)_{\le d-1}$ is a direct sum of dimension at most $N_{\mathrm{all}} = 1 + \|\bar{Z}^{\max}\|_1$ that is $\max(\mu^*, B_{\mathrm{base}})$-lifted strong over $U'_\theta$;

- each $V_s(\theta) = \K z_1 \oplus \psi(X_s)$ is $\mu^*$-lifted strong over $U'_\theta$ with $\dim V_s(\theta) \le N_{\mathrm{all}}$ and $\delta_{V_s(\theta)} \le e_1 + \bar{Z}^{\max}$;

- $\widetilde{H}_1,\dots,\widetilde{H}_\beta$ are pairwise non-associate forms with $\widetilde{H}_s \in \K[V_s(\theta)]_d \setminus (z_1)$.

Moreover, there exists a nonempty Zariski-open $\cU_0 \subseteq \K^{\dim Y^*}$ on which every $\widetilde{H}_s$ ($s \in [\beta]$) is irreducible in $R'_\theta$.

**Proof.** 
Set $M = X_1 \oplus \dots \oplus X_\beta$ and $G = \max(\mu^*, B_{\mathrm{base}})$, which is ascending since $\mu^* \ge B^\sharp \ge B$. Choose homogeneous bases $y^* = (y^*_1,\dots,y^*_p)$ of $Y^*$ and $m$ of $M$ with homogeneous lifts $\tilde{y}^* = (\tilde{y}^*_1,\dots,\tilde{y}^*_p)$ and $\tilde{m}$ in $S$. By~(F2), $Z_\beta = Y^* \oplus M$ is $B_0$- (hence $(2G \circ t_{e_1})$-) lifted strong over $U$. Reducing modulo $(z_1)$ identifies $R'_\theta/(z_1) \cong R/(Y^*)$ and sends $\psi(X_s) \mapsto \overline{X}_s$ and $\widetilde{H}_s \mapsto H_s \bmod (Y^*)$.

If $c z_1 + \psi(m_0) = 0$ with $m_0 \in M$, then $m_0 \in (Y^*)R \cap \K[Y^* \oplus M] = (y^*)\K[y^*, m]$ (Lemma~(lem:prime-ext)), forcing $m_0 = 0$ and $c = 0$ (since $z_1 \neq 0$). Hence $V_{\mathrm{all}}(\theta) = \K z_1 \oplus \bigoplus_s \psi(X_s)$ is direct of dimension $1 + \dim M \le 1 + \|\delta_{Z_\beta}\|_1 \le N_{\mathrm{all}}$, and $\widetilde{H}_1,\dots,\widetilde{H}_\beta$ are linearly independent modulo $(z_1)$, hence pairwise non-associate and outside $(z_1)$, with $\widetilde{H}_s \in \psi(\K[Y^* \oplus X_s]_d) \subseteq \K[V_s(\theta)]_d$.

The forms $\tilde{m} \subset S$ lift $\psi(m)$ modulo $U'_\theta$. Set $\delta'' = \delta_U + \delta_{Y^*} + \delta_M$ and define $L = U'_\theta + \Span(z_1,\tilde{m}) \subseteq S[z_1]_{\le e}$. Subtracting $\theta_j z_1$ in degree $1$ yields $L_1 = U_1 \oplus \widetilde{Y}^*_1 \oplus \K z_1 \oplus \widetilde{M}_1$, so $\dim L_1 = \delta''_1 + 1$ and $\smin(L_1) = \infty$. For $i \ge 2$, every nonzero $F = u + \sum_j c_j(\tilde{y}^*_j - \theta_j z_1^i) + \tilde{m}_0 \in L_i$ satisfies $F|_{z_1=0} = u + \sum_j c_j \tilde{y}^*_j + \tilde{m}_0 \in (U \oplus \widetilde{Y}^* \oplus \widetilde{M})_i \setminus \{0\}$, whence $\dim L_i = \delta''_i$ and
\[
  s_{S[z_1]}(F) \ge s_S(F|_{z_1=0}) \ge 2 G_i(\delta'' + e_1).
\]
Thus $L$ has dimension vector $\delta'' + e_1 = \delta_{U'_\theta} + \delta_{V_{\mathrm{all}}(\theta)}$ and is $2G$-strong in $S[z_1]$. By~\cite[Proposition~5.14(3)]{OS24} in $S[z_1]$, $V_{\mathrm{all}}(\theta)$ is $G$-lifted strong over $U'_\theta$, and each direct summand $V_s(\theta)$ inherits $\mu^*$-lifted strength with $\delta_{V_s(\theta)} = e_1 + \delta_{X_s} \le e_1 + \bar{Z}^{\max}$. Finally, applying~(I3)(d) on $Y^*$ to $H_1,\dots,H_\beta \in B(Y^*, C)$ yields $\cU_0$.

### Field intersection and the disjoint-block non-prime bound \texorpdfstring{$C^*_{\mathrm{IB
}(d)$}{C*-IB(d)}}

We now bound the number of disjoint-block anchors $\widetilde{H}_s \in \K[z_1,\widetilde{X}_s]_d \setminus (z_1)$ for which an irreducible form $P \in A[y]_m \setminus A_m$ ($1 \le m \le d$) fails to generate a prime ideal $(\widetilde{H}_s, P)A[y]$. The obstruction splits cleanly into two parts: height-$2$ associated primes coming from the $y$-coefficients of $P$ (bounded by $d(d-1)$ via B\'ezout), and anchors modulo which $P$ splits over the fraction field of $A/(\widetilde{H}_s)$. To control the second part by a single Noether irreducibility form, we first make $P$ geometrically irreducible by moving at most $d-1$ blocks from the coefficient field into the polynomial variables; the pure-algebra field-intersection identity of Lemma~(lem:field-int) guarantees that this greedy process always reaches geometric irreducibility.

Fix $A = \K[z_1,\widetilde{X}_1,\dots,\widetilde{X}_\beta]$, where $\deg z_1 = 1$ and $\widetilde{X}_1,\dots,\widetilde{X}_\beta$ are pairwise disjoint finite sets of indeterminates of weights in $\{1,\dots,d-1\}$, and let $\widetilde{H}_s \in \K[z_1,\widetilde{X}_s]_d \setminus (z_1)$ be weighted-homogeneous and irreducible ($s \in [\beta]$).

**Lemma (Weighted dehomogenization and pairwise anchor primality).** 
Set $\hat{v} = v / z_1^{\deg v}$ for every $v \in \bigsqcup_s \widetilde{X}_s$, put $B_{\mathrm{deh}} = \K[\widehat{X}_1,\dots,\widehat{X}_\beta, z_1]$, and define $h_s(\widehat{X}_s) = \widetilde{H}_s(1,\widehat{X}_s) \in \K[\widehat{X}_s]$. Then:

- $A[z_1^{-1}] = B_{\mathrm{deh}}[z_1^{-1}]$ and $\widetilde{H}_s = z_1^d h_s(\widehat{X}_s)$;

- $h_s$ is irreducible in $\K[\widehat{X}_s]$ of ordinary degree at least $\lceil d/(d-1) \rceil = 2$ (so $|\widehat{X}_s| \ge 1$);

- for $1 \le s < s' \le \beta$, $(\widetilde{H}_s, \widetilde{H}_{s'})A$ is a height-$2$ prime ideal of $A$ with $(\widetilde{H}_s, \widetilde{H}_{s'})_{<d} = 0$.

**Proof.** 
Part~(1) is immediate, and part~(2) follows by weighted re-homogenization since $\widetilde{H}_s(0,\widehat{X}_s) \neq 0$ has weight $d$ in variables of weight at most $d-1$.

For~(3), the ideal $(h_s, h_{s'})B_{\mathrm{deh}}[z_1^{-1}] = (\widetilde{H}_s, \widetilde{H}_{s'})A[z_1^{-1}]$ is prime of height $2$ because the tensor product $\K[\widehat{X}_s]/(h_s) \otimes_{\K} \K[\widehat{X}_{s'}]/(h_{s'})$ of integral domains over the algebraically closed field $\K$ is an integral domain. Because $\widetilde{H}_s(0,\widetilde{X}_s)$ and $\widetilde{H}_{s'}(0,\widetilde{X}_{s'})$ are coprime in $A/(z_1)$, the ideal $(z_1, \widetilde{H}_s, \widetilde{H}_{s'})$ has height $3$, while $(\widetilde{H}_s, \widetilde{H}_{s'})$ is unmixed of height $2$ in the CM ring $A$~\cite[Theorem~17.6]{Mat89}. Therefore $z_1$ lies in no associated prime of $(\widetilde{H}_s, \widetilde{H}_{s'})A$, whence $(\widetilde{H}_s, \widetilde{H}_{s'})A = (\widetilde{H}_s, \widetilde{H}_{s'})A[z_1^{-1}] \cap A$ is a height-$2$ prime ideal.

**Lemma (Disjoint-block algebraic field intersection).** 
Let $k_0 = \overline{k_0}$ be an algebraically closed field of characteristic zero, $X_1,\dots,X_m$ ($m \ge 1$) pairwise disjoint finite nonempty sets of indeterminates, $K = k_0(X_1,\dots,X_m)$, and $F_r = k_0((X_j)_{j \neq r})$. Inside a fixed algebraic closure $\overline{K}$,
\begin{equation}
  \bigcap_{r=1}^m \overline{F_r}(X_r) = K.
\end{equation}

**Proof.** 
For $m = 1$, $\overline{F_1}(X_1) = k_0(X_1) = K$. For $m = 2$, write $X = X_1$, $Y = X_2$, $E_1 = \overline{k_0(Y)}$, $E_2 = \overline{k_0(X)}$, $L_1 = E_1(X)$, and $L_2 = E_2(Y)$. Setting $T = k_0(Y)[X]\setminus\{0\}$, the localization $E_1 \otimes_{k_0(Y)} K = T^{-1} E_1[X]$ is a domain whose elements each lie in a finite-dimensional $K$-subalgebra (as $E_1/k_0(Y)$ is algebraic), hence a field; thus multiplication identifies $E_1 \otimes_{k_0(Y)} K \cong L_1$, and symmetrically $K \otimes_{k_0(X)} E_2 \cong L_2$. With $D_0 = k_0(Y) \otimes_{k_0} k_0(X) \hookrightarrow E_1 \otimes_{k_0} E_2$ and $S_0 = D_0\setminus\{0\}$ ($S_0^{-1} D_0 = K$), we obtain
\[
  L_1 \otimes_K L_2 \cong S_0^{-1}(E_1 \otimes_{k_0} E_2),
\]
which is a nonzero integral domain (as a localization of the tensor product $E_1 \otimes_{k_0} E_2$ of domains over the algebraically closed field $k_0$) and integral over $K$ (generated by $L_1 \otimes 1$ and $1 \otimes L_2$), hence a field. Consequently, the multiplication map $\mu\colon L_1 \otimes_K L_2 \to \overline{K}$ is injective. For any $\alpha \in L_1 \cap L_2$, $\mu(\alpha \otimes 1 - 1 \otimes \alpha) = 0$ forces $\alpha \otimes 1 = 1 \otimes \alpha$, which implies $\alpha \in K$ (otherwise $\{1,\alpha\}$ extends to $K$-bases of $L_1$ and $L_2$ in which $\alpha \otimes 1$ and $1 \otimes \alpha$ are distinct basis tensors).

For $m \ge 3$, applying the $m = 2$ case over $k_1 = \overline{k_0(X_3,\dots,X_m)}$ (since $\overline{F_1} = \overline{k_1(X_2)}$ and $\overline{F_2} = \overline{k_1(X_1)}$) places any element of $\bigcap_{r=1}^m \overline{F_r}(X_r)$ inside $k_1(X_1,X_2)$, and merging $X_1 \cup X_2$ reduces to $m-1$ blocks.

\begin{remark*}[Noether irreducibility forms]
By Noether~\cite{Noe22} and Ruppert~\cite{Rup86}, in the form~\cite[Theorem~1]{BCN11}, for every $m_0 \ge 2$ and $n' \ge 2$ there exist finitely many integer polynomials $\Phi_\nu$ in the coefficients of a degree-$\le m_0$ polynomial in $n'$ variables, each of degree at most $m_0^2 - 1$, such that over every field $L$ of characteristic zero, $f \in L[t_1,\dots,t_{n'}]_{\le m_0}$ satisfies $\Phi_\nu(f) = 0$ for all $\nu$ if and only if $\deg f < m_0$ or $f$ is reducible in $\overline{L}[t_1,\dots,t_{n'}]$.
\end{remark*}

**Theorem (Disjoint-block non-prime bound).** 
Set $N(m) = m^2 - 1$ and
\begin{equation}
  C^*_{\mathrm{IB}}(d) = d(d-1) + (d-1) + \frac{1}{2} d N(d) = \frac{1}{2}(d-1)(d+1)(d+2).
\end{equation}
For every $d \ge 2$ and every weighted-homogeneous irreducible polynomial $P \in A[y_1,\dots,y_r]_m \setminus A_m$ ($1 \le m \le d$, with $\deg y_j \in \{1,\dots,d-1\}$),
\begin{equation}
  \bigl|\cN(P)\bigr| = \bigl|\{s \in [\beta] : (\widetilde{H}_s, P)A[y] \text{ is not prime}\}\bigr| \le C^*_{\mathrm{IB}}(d).
\end{equation}

**Proof.** 
Put $R_s = A/(\widetilde{H}_s)$, $K_s = \Frac(R_s)$, and $\overline{P}_s = P \bmod (\widetilde{H}_s) \in R_s[y]$. Because every nonzero $y^{\mathbf{e}}$-coefficient ($\mathbf{e} \neq \mathbf{0}$) of $P$ has weight at most $m - 1 \le d - 1 < d$, it lies outside $(\widetilde{H}_s)$, so $\deg_y \overline{P}_s = \deg_y P \ge 1$. Partition $\cN(P) = \cN_{\mathrm{I}}(P) \sqcup \cN_{\mathrm{II}}(P)$, where $\cN_{\mathrm{I}}(P)$ consists of those $s$ for which $\overline{P}_s$ is reducible in $K_s[y]$, and $\cN_{\mathrm{II}}(P)$ consists of those $s$ for which $\overline{P}_s$ is irreducible in $K_s[y]$ yet $(\overline{P}_s)R_s[y]$ is not prime.

We first bound $|\cN_{\mathrm{II}}(P)| \le d(d-1)$. Let $I_P \subseteq A$ be the ideal generated by the $y$-coefficients of $P$; irreducibility of $P \notin A_m$ gives $\gcd_A(I_P) = 1$, so either $I_P = A$ or $\htid_A(I_P) \ge 2$. For $s \in \cN_{\mathrm{II}}(P)$, the principal ideal $(\overline{P}_s)R_s[y]$ is unmixed of height $1$ in the CM ring $R_s[y]$~\cite[Theorem~17.6]{Mat89}, and its unique associated prime disjoint from $R_s\setminus\{0\}$ is $(\overline{P}_s)K_s[y] \cap R_s[y]$. Because $(\overline{P}_s)R_s[y]$ is not prime, it possesses an associated prime $\overline{\mathfrak{p}} R_s[y]$ with $\htid(\overline{\mathfrak{p}}) = 1$ in $R_s$, whose preimage $\mathfrak{P} \subset A$ is a height-$2$ minimal prime of $I_P$ containing $\widetilde{H}_s$.

By Lemma~(lem:dehomog)(3), each such $\mathfrak{P}$ contains at most one $\widetilde{H}_s$, because $(I_P)_{<d} \neq 0$ while $(\widetilde{H}_s, \widetilde{H}_{s'})_{<d} = 0$. Pick a nonzero $y^{\mathbf{e}}$-coefficient ($\mathbf{e} \neq \mathbf{0}$) $f_1 \in I_P$ of weight at most $m - 1$, so $\deg_{\mathrm{ord}} f_1 \le m - 1 \le d - 1$ (if $f_1 \in \K^*$ then $I_P = A$ and $\cN_{\mathrm{II}}(P) = \emptyset$).

Factor $f_1 = u \prod_i q_i^{a_i}$ into irreducibles in $A$, and for each $q_i$ pick $f_{2,i} \in I_P \setminus (q_i)$ ($\deg_{\mathrm{ord}} f_{2,i} \le m \le d$). Every height-$2$ minimal prime of $I_P$ is a minimal prime of some $(q_i, f_{2,i})$, and the refined B\'ezout inequality~\cite[Example~8.4.6]{Ful98} on ordinary projective closures bounds their number by $\sum_i \deg_{\mathrm{ord}} q_i \cdot \deg_{\mathrm{ord}} f_{2,i} \le d(d-1)$.

To bound $\cN_{\mathrm{I}}(P)$, note that if $\deg_y P = 1$ then $\cN_{\mathrm{I}}(P) = \emptyset$ and we are done. Assume $\deg_y P \ge 2$ (so $m \ge 2$), and put $\hat{y}_j = y_j / z_1^{\deg y_j}$. Since $P \notin A_m$ is irreducible, $z_1 \nmid P$, so $P = z_1^m P_1(\widehat{X}_1,\dots,\widehat{X}_\beta,\hat{y})$ where $P_1$ is $z_1$-free and irreducible, $\deg_{\mathrm{ord}} P_1 \le m \le d$, and $\deg_{\hat{y}} P_1 = \deg_y P \ge 2$. For $s \in \cN_{\mathrm{I}}(P)$, we have $K_s = F_s(z_1)$ where $F_s = \Frac(\K[\widehat{X}_s]/(h_s))(\widehat{X}_{\neq s})$. Because $\overline{P}_{1,s} = P_1 \bmod h_s$ is $z_1$-free with $\deg_{\hat{y}} \overline{P}_{1,s} = \deg_y \overline{P}_s \ge 2$, Gauss's lemma in $F_s[z_1][\hat{y}]$ implies that $\overline{P}_{1,s}$ is reducible in $F_s[\hat{y}]$.

We next show that $P_1$ becomes geometrically irreducible after moving at most $d - 1$ blocks out of the coefficient field. For $T \subseteq [\beta]$, set $K(T) = \K((\widehat{X}_j)_{j \notin T})$, $W(T) = (\widehat{X}_j)_{j \in T} \cup \hat{y}$, and let $t(T)$ be the number of irreducible factors of $P_1$ in $\overline{K(T)}[W(T)]$. By Gauss's lemma, $P_1$ is irreducible (hence squarefree over $\overline{K(T)}$) in $K(T)[W(T)]$, with $t(\emptyset) \le d$. Taking Galois norms over $K(T \cup \{r\})$ rules out $W(T)$-free factors (as $\deg_{\hat{y}} P_1 \ge 2$ and $\hat{y} \subseteq W(T)$), so $t(T \cup \{r\}) \le t(T)$.

Greedily adding an index $r$ whenever $t$ strictly drops reaches a subset $T_0 \subseteq [\beta]$ with $|T_0| \le d - 1$ such that $t(T_0 \cup \{r\}) = t(T_0)$ for every $r \notin T_0$. If $t(T_0) \ge 2$, then $T_0 \subsetneq [\beta]$ (since $t([\beta]) = 1$). Fixing a monomial order $\prec$ on $W(T_0)$, uniqueness of $\prec$-monic factorization in $\overline{K(T_0)}[W(T_0)]$ places every factor's coefficients inside $\bigcap_{r \notin T_0} \overline{K(T_0 \cup \{r\})}(\widehat{X}_r)$, which equals $K(T_0)$ by~(eq:field-int) in Lemma~(lem:field-int), contradicting irreducibility of $P_1$ in $K(T_0)[W(T_0)]$. Thus $t(T_0) = 1$; since $\overline{K(T_0)}$ is algebraically closed and $\deg_{W(T_0)} P_1 \ge \deg_{\hat{y}} P_1 \ge 2$, this forces $n' = |W(T_0)| \ge 2$.

Finally, put $m_0 = \deg_{W(T_0)} P_1 \in [2,d]$. For every $s \in \cN_{\mathrm{I}}(P) \setminus T_0$, let $L_s = \Frac(\K[\widehat{X}_{\notin T_0}]/(h_s))$, so $F_s = L_s(\widehat{X}_{T_0})$. By the dehomogenization step and Gauss's lemma over the UFD $L_s[\widehat{X}_{T_0}]$, $\overline{P}_{1,s}$ is reducible in $L_s[W(T_0)]$.

Applying~\cite[Theorem~1]{BCN11} at degree $m_0$ to the $W(T_0)$-coefficients of $P_1$, some Noether form $\Phi$ of degree at most $m_0^2 - 1 \le N(d)$ evaluates on $P_1$ to a nonzero polynomial $H_{P_1} \in \K[\widehat{X}_{\notin T_0}]$ of ordinary degree at most $d N(d)$ that vanishes modulo $h_s$ (whether $\deg_{W(T_0)} \overline{P}_{1,s} = m_0$ or $< m_0$). Thus $h_s \mid H_{P_1}$ for all $s \in \cN_{\mathrm{I}}(P) \setminus T_0$. Because the irreducible polynomials $h_s$ lie on pairwise disjoint variable blocks and each has ordinary degree at least $2$ (Lemma~(lem:dehomog)(2)), we obtain $|\cN_{\mathrm{I}}(P) \setminus T_0| \le \tfrac{1}{2} d N(d)$ (note $d N(d) = (d-1)d(d+1)$ is even). Summing $|\cN_{\mathrm{II}}(P)| + |T_0| + |\cN_{\mathrm{I}}(P) \setminus T_0|$ gives $C^*_{\mathrm{IB}}(d) = \tfrac{1}{2}(d-1)(d+1)(d+2)$.

### Unified pairwise dichotomy in \texorpdfstring{$R'_\theta$
{R'-theta} and closing the induction}

We now assemble the tools of Sections~2, 5, and~6 inside the single quotient ring $R'_\theta = R[z_1]/I_{Y^*,\theta}$. Given a pair of gates $(i,j)$ whose symmetric difference in $R'_\theta$ has large span, either the degree-$d$ factors dominate (Case~A: we shift them modulo the anchors $\widetilde{H}_s$ until no further linear collisions remain, bounded by $4s_0$ via Lemma~(lem:jacobian), and exclude at most $C^*_{\mathrm{IB}}(d)$ non-prime anchors via Theorem~(thm:cib)) or the degree-$<d$ factors dominate (Case~B: we trap all degree-$d$ factors and all anchors inside a bounded-dimension factorially closed subalgebra $A_{\cF}$ via Lemma~(lem:factorial-closure), which rules out degree-$d$ collisions $F - c\widetilde{H}_s = P' Q_u$, and exclude at most $C^*_{\mathrm{IB}}(d)$ non-prime anchors via Theorem~(thm:cib)).

**Theorem (Unified pairwise dichotomy in $R'_\theta$).** 
In the setting of Lemma~(lem:strength-transfer) ($\delta_{Y^*} \le \bar{Y}^{*\max}$, $N_{\mathrm{all}} = 1 + \|\bar{Z}^{\max}\|_1$), define in order:
\begin{align*}
  D'_{\mathrm{target}} &= \xi^*\bigl(\delta_U + \bar{Y}^{*\max} + e_1 + \bar{Z}^{\max}\bigr),
  & N_d &= \binom{N_{\mathrm{all}}+d}{d}, \\
  N_{d-1} &= \binom{N_{\mathrm{all}}+d-1}{d-1},
  & T^*_1 &= N_d \binom{D'_{\mathrm{target}} + d + 1}{d}, \\
  M_1 &= (C_{\mathrm{bad}} + 1) T^*_1 + 1,
  & K_d &= N_d + M_1, \\
  D_{\widehat{Z}} &= \bigl\|C_{B,\, \delta_U + \bar{Y}^{*\max} + (N_{\mathrm{all}} + K_d)\mathbf{1}_{\le d}}(\mathbf{0})\bigr\|_1, \\
  K_{\mathrm{red}} &= \binom{D_{\widehat{Z}} + d - 1}{d - 1},
  & T^*_0 &= N_{d-1} \binom{D'_{\mathrm{target}} + d}{d - 1}, \\
  M_0 &= \bigl(C^*_{\mathrm{IB}}(d) + 1\bigr) T^*_0 + 1,
  & D_0 &= K_d + K_{\mathrm{red}} + M_0, \\
  \tilde{\rho} &= \binom{\|\bar{Y}^{*\max}\|_1 + d}{d}\binom{D_0 + d + 1}{d}.
\end{align*}
Let $\cU_1 \subseteq \cU_0$ be a nonempty Zariski-open subset on which $\psi(F) \neq 0$ for all $F \in \cI(C)$ and $\psi(\sum_{l \in J} T_l) \neq 0$ for all $\emptyset \subsetneq J \subsetneq [k]$~\textup{(I3)(a)}, $\gcd_{R'_\theta}(\psi(F), \psi(F')) \in \K[z_1]$ for all non-associate $F, F' \in \cI(C)$~\textup{(I4)}, and~\textup{(I3)(d)} holds for all $F \in (\cI(C) \cap R_d)\setminus (Y^*)R$. Then $\widetilde{C}_\theta = \simc(\psi(C)) = \sum_{l=1}^k T'_l = 0$ is a simple minimal homogeneous $\Sigma^k\Pi\Sigma\Pi^d$ identity in $R'_\theta$ with $\widetilde{H}_s \in \cI(\widetilde{C}_\theta) \cap (R'_\theta)_d$ ($s \in [\beta]$), and for every pair $1 \le i < j \le k$, at least one of the following holds:

- $\dim\Span(T_i \triangle T_j) \le \tilde{\rho}$; or

- there is a nonempty Zariski-open subset $\cU^{(i,j)} \subseteq \cU_1$ such that for every $\theta \in \cU^{(i,j)}$ there exists $E_{ij}(\theta) \subseteq [\beta]$ with $|E_{ij}(\theta)| \le C_{\mathrm{bad}}$ having the property that, for every $s \in [\beta] \setminus E_{ij}(\theta)$ with $\widetilde{H}_s \nmid T'_i T'_j$, there is a nonempty Zariski-open $\cV^{(i,j)}_{\theta,s} \subseteq Z(\widetilde{H}_s)$ on which $\varphi_{V_s(\theta),\gamma}(T'_i), \varphi_{V_s(\theta),\gamma}(T'_j) \neq 0$ and
\begin{equation}
  \dim\Span\bigl(\varphi_{V_s(\theta),\gamma}(T'_i) \triangle \varphi_{V_s(\theta),\gamma}(T'_j)\bigr) > D'_{\mathrm{target}}.
\end{equation}

**Proof.** 
For $\theta \in \cU_1$, Lemma~(lem:gen-quot-red)(ii) ensures that $\widetilde{C}_\theta = \sum_{l=1}^k T'_l = 0$ is simple and minimal ($\simc$ divides only by $c_0 z_1^{t_0}$), with $T'_i \triangle T'_j = \psi(T_i) \triangle \psi(T_j)$ up to association (Lemma~(lem:gcd-mult)(b)). Since $z_1 \nmid \widetilde{H}_s$, property~(I4) shows that $\widetilde{H}_s \mid T'_l$ if and only if $H_s \mid T_l$, so $\widetilde{H}_s \in \cI(\widetilde{C}_\theta) \cap (R'_\theta)_d$. Fixing pairwise non-associate representatives of $\cI(\widetilde{C}_\theta)$, set
\[
  \cD_{ij}(\theta) = (T'_i \triangle T'_j) \setminus \K^* z_1 = \cD_{ij,d}(\theta) \sqcup \cD_{ij,<d}(\theta),
\]
split into degree $d$ and degrees at most $d-1$. By primality of $z_1$~(I3)(c),~(I4), and Lemma~(lem:gcd-mult)(c), an irreducible $Q \not\sim z_1$ lies in $\cD_{ij}(\theta)$ up to $\K^*$ if and only if $Q \mid \psi(F)$ for some $F \in T_i \triangle T_j$. Consequently, every $F \in T_i \triangle T_j$ maps into the span of products of at most $d$ elements of $\{z_1\} \cup \cD_{ij}(\theta)$, and every $F' \in \cD_{ij,d}(\theta)$ satisfies $F' \sim \psi(F)$ for some $F \in \cI(C) \cap R_d$ (so projecting $\collapse(F)$ under $\psi$ gives an $s_0$-collapse of $F'$ in $R'_\theta$).

Set $\cU_{\le} = \{\theta \in \cU_1 : \dim\Span\cD_{ij}(\theta) \le D_0\}$. If $\cU_{\le}$ is Zariski-dense in $\K^{\dim Y^*}$, then $\dim\Span\psi(T_i \triangle T_j) \le \binom{D_0+d+1}{d}$ on $\cU_{\le}$, and Lemma~(lem:eval-lifting)(i) (with $V = Y^*$) yields~(1).

Assume otherwise, so $\cU^{(i,j)} = \cU_1 \setminus \overline{\cU_{\le}}$ is nonempty and Zariski-open, and every $\theta \in \cU^{(i,j)}$ satisfies
\[
  \dim\Span\cD_{ij,d}(\theta) + \dim\Span\cD_{ij,<d}(\theta) > K_d + K_{\mathrm{red}} + M_0.
\]
Fix $\theta \in \cU^{(i,j)}$, choose a homogeneous basis $\widetilde{X}_s$ of $\psi(X_s)$ for each $s \in [\beta]$, and put $A = \K[V_{\mathrm{all}}(\theta)] = \K[z_1,\widetilde{X}_1,\dots,\widetilde{X}_\beta]$ (so $\dim A_d \le N_d$). We split into two cases.

\medskip
\noindent*Case A: $\dim\Span\cD_{ij,d*(\theta) > K_d = N_d + M_1$.}
Pick $G_1,\dots,G_{M_1} \in \cD_{ij,d}(\theta)$ linearly independent modulo $A_d$. For each $v \in [M_1]$, initialize $F = G_v$ and $S_v = \emptyset$; while there exist $s \in [\beta]\setminus S_v$ and $a,b \in \K^*$ with $aF + b\widetilde{H}_s \in \cD_{ij,d}(\theta)$, replace $F$ by $aF + b\widetilde{H}_s$ and add $s$ to $S_v$. Let $F^*_v \in \cD_{ij,d}(\theta)$ be the terminal form.

Then $F^*_v - c_0 G_v = \sum_{s \in S_v} c_s \widetilde{H}_s$ ($c_0, c_s \in \K^*$) is a linear combination of two forms with $s_0$-collapses in $R'_\theta$, hence has a $(2s_0)$-collapse in $R'_\theta/(z_1)$. Lemma~(lem:jacobian) (with $s_1 = 2s_0$, using $B_{\mathrm{base}}$-lifted strength of $V_{\mathrm{all}}(\theta)$ from Lemma~(lem:strength-transfer)) forces $|S_v| \le 4s_0$. Since $\widetilde{H}_s \in A_d$ and $c_0 \neq 0$, the terminal forms $F^*_1,\dots,F^*_{M_1}$ remain linearly independent modulo $A_d$, so $F^*_v \notin A_d$.

Let $V_{\mathrm{all}}(\theta) \oplus Y_v \subseteq (R'_\theta)_{\le d}$ be a $B$-hull of $F^*_v$ over the $B^\sharp$-lifted-strong space $V_{\mathrm{all}}(\theta)$, with homogeneous bases $y$ of $(Y_v)_{<d}$ and $w = (w_1,\dots,w_q)$ of $(Y_v)_d$. By weighted homogeneity, $F^*_v = \sum_{l=1}^q c'_l w_l + P_0(z_1,\widetilde{X},y)$ ($c'_l \in \K$, $P_0 \in A[y]_d$).

If some $c'_{l_0} \neq 0$, then $A[y,w]/(\widetilde{H}_s, F^*_v) \cong (A/(\widetilde{H}_s))[y, w_{\neq l_0}]$ is a domain for every $s \in [\beta]$. If all $c'_l = 0$, then $F^*_v = P_0 \in A[y]_d \setminus A_d$ is irreducible in $A[y]$ and~(eq:cib-bound) in Theorem~(thm:cib) ($m = d$) bounds its non-prime indices in $A[y]$ by $C^*_{\mathrm{IB}}(d)$. By Lemma~(lem:prime-ext), in both cases $\cN(F^*_v) = \{s \in [\beta] : (\widetilde{H}_s, F^*_v)R'_\theta \text{ is not prime}\}$ has size at most $C^*_{\mathrm{IB}}(d)$.

Put $B_v = S_v \cup \cN(F^*_v)$, so $|B_v| \le 4s_0 + C^*_{\mathrm{IB}}(d) = C_{\mathrm{bad}}$, and define
\[
  E_{ij}(\theta) = \bigl\{s \in [\beta] : |\{v \in [M_1] : s \notin B_v\}| \le T^*_1\bigr\}.
\]
Counting pairs $(v,s)$ with $s \in B_v \cap E_{ij}(\theta)$ gives $|E_{ij}(\theta)|(M_1 - T^*_1) \le C_{\mathrm{bad}} M_1$; since $M_1 = (C_{\mathrm{bad}} + 1)T^*_1 + 1$, this forces $|E_{ij}(\theta)| \le C_{\mathrm{bad}}$.

Now let $s \in [\beta] \setminus E_{ij}(\theta)$ satisfy $\widetilde{H}_s \nmid T'_i T'_j$, and pick $F^*_{v_1},\dots,F^*_{v_{T^*_1+1}}$ with $s \notin B_{v_r}$, spanning a subspace $\cP_1 \subseteq (R'_\theta)_d$ with $\cP_1 \cap A_d = 0$ (hence $\cP_1 \cap \K\widetilde{H}_s = 0$). Each $F^*_{v_r} \notin \K[V_s(\theta)] \subseteq A$ has $(\widetilde{H}_s, F^*_{v_r})R'_\theta$ prime and satisfies hypothesis~(N) of Theorem~(thm:target-survival) for $W = V_s(\theta)$, $H = \widetilde{H}_s$, and fresh variable $z_2$: indeed, $((F^*_{v_r}, \widetilde{H}_s)R'_\theta)_{<d} = 0$, $((F^*_{v_r}, \widetilde{H}_s)R'_\theta)_d = \Span\{F^*_{v_r}, \widetilde{H}_s\}$, $\widetilde{H}_s \nmid T'_i T'_j$, and $s \notin S_{v_r}$.

Intersecting the $T^*_1 + 1$ nonempty open subsets of $Z(\widetilde{H}_s)$ from Theorem~(thm:target-survival)(1)--(2) with that of Lemma~(lem:eval-lifting)(ii) ($m = d$, $\dim V_s(\theta) \le N_{\mathrm{all}}$) yields a nonempty open $\cV^{(i,j)}_{\theta,s} \subseteq Z(\widetilde{H}_s)$ on which, writing $\cS_\gamma = \varphi_{V_s(\theta),\gamma}(T'_i) \triangle \varphi_{V_s(\theta),\gamma}(T'_j)$,
\[
  \binom{D'_{\mathrm{target}} + d + 1}{d} < \frac{T^*_1 + 1}{N_d} \le \dim\varphi_{V_s(\theta),\gamma}(\cP_1) \le \binom{\dim\Span(\cS_\gamma) + d + 1}{d},
\]
forcing $\dim\Span(\cS_\gamma) > D'_{\mathrm{target}}$.

\medskip
\noindent*Case B: $\dim\Span\cD_{ij,d*(\theta) \le K_d$, hence $\dim\Span\cD_{ij,<d}(\theta) > K_{\mathrm{red}} + M_0$.}
Apply Lemma~(lem:factorial-closure) in $R'_\theta = S[z_1]/(U'_\theta)$ ($\delta_{U'_\theta} \le \delta_U + \bar{Y}^{*\max}$) to a homogeneous basis of $V_{\mathrm{all}}(\theta)$ together with a basis of $\Span\cD_{ij,d}(\theta)$ (combined dimension at most $N_{\mathrm{all}} + K_d$). This yields a factorially closed graded subalgebra $A_{\cF} \subseteq R'_\theta$ containing $A = \K[V_{\mathrm{all}}(\theta)]$ (hence every $\widetilde{H}_s$ and $\K[V_s(\theta)]$) and $\cD_{ij,d}(\theta)$, with $\dim(A_{\cF})_{\le d-1} \le K_{\mathrm{red}}$ by Lemma~(lem:regularization)(a).

Pick $Q_1,\dots,Q_{M_0} \in \cD_{ij,<d}(\theta)$ linearly independent modulo $(A_{\cF})_{\le d-1}$ (so $Q_u \notin A_{\cF}$). For each $u \in [M_0]$, taking a $B$-hull $V_{\mathrm{all}}(\theta) \oplus Y_u \subseteq (R'_\theta)_{\le d-1}$ of $Q_u$ over $V_{\mathrm{all}}(\theta)$ yields $|\cN(Q_u)| \le C^*_{\mathrm{IB}}(d)$ by Theorem~(thm:cib) ($1 \le m < d$) and Lemma~(lem:prime-ext). Double counting with $M_0 = (C^*_{\mathrm{IB}}(d) + 1)T^*_0 + 1$ shows that $E_{ij}(\theta) = \{s \in [\beta] : |\{u \in [M_0] : s \notin \cN(Q_u)\}| \le T^*_0\}$ satisfies $|E_{ij}(\theta)| \le C^*_{\mathrm{IB}}(d) \le C_{\mathrm{bad}}$.

For any $s \in [\beta]\setminus E_{ij}(\theta)$ with $\widetilde{H}_s \nmid T'_i T'_j$, select $Q_{u_1},\dots,Q_{u_{T^*_0+1}}$ with $s \notin \cN(Q_{u_r})$, spanning a subspace $\cP_0 \subseteq (R'_\theta)_{\le d-1}$.

We verify hypothesis~(N) of Theorem~(thm:target-survival) ($W = V_s(\theta)$, $H = \widetilde{H}_s$, $G = Q_{u_r}$) for every $F \in (T'_i \triangle T'_j) \setminus (\K[V_s(\theta)] \cup \{Q_{u_r}\})$. If $\deg F < d$, then $((Q_{u_r}, \widetilde{H}_s)R'_\theta)_{\deg F} = ((Q_{u_r})R'_\theta)_{\deg F}$ and $Q_{u_r} \nmid F$. If $\deg F = d$, then $F \in \cD_{ij,d}(\theta) \subseteq A_{\cF}$ and $\widetilde{H}_s \in A_{\cF}$ (with $\widetilde{H}_s \nmid T'_i T'_j$), so $F \in (Q_{u_r}, \widetilde{H}_s)R'_\theta$ would yield $0 \neq F - c\widetilde{H}_s = P' Q_{u_r} \in A_{\cF}$, forcing $Q_{u_r} \in A_{\cF}$ by factorial closure of $A_{\cF}$ (Lemma~(lem:factorial-closure)), a contradiction.

Theorem~(thm:target-survival)(1)--(2) and Lemma~(lem:eval-lifting)(ii) ($m = d-1$) therefore produce a nonempty open $\cV^{(i,j)}_{\theta,s} \subseteq Z(\widetilde{H}_s)$ on which
\[
  \binom{D'_{\mathrm{target}} + d}{d - 1} < \frac{T^*_0 + 1}{N_{d-1}} \le \dim\varphi_{V_s(\theta),\gamma}(\cP_0) \le \binom{\dim\Span(\cS_\gamma) + d}{d - 1},
\]
forcing $\dim\Span(\cS_\gamma) > D'_{\mathrm{target}}$ and completing the proof.

**Proof (Proof of $\BS(k,d)$, Theorem~(thm:main-quot), and Theorem~(thm:main)).** 
To prove $\BS(k,d)$ ($d \ge 2$, $k \ge 3$, $e \ge d$, $s_0 \ge 1$), it suffices to establish pointwise bounds $m(\delta_U)$ and $x(\delta_U)$ at a fixed $\delta_U$ and pass to maxima over $\delta' \le \delta_U$ as noted in Section~3.2. Put $C_1 = C_{\mu^*,\tilde{\rho}\mathbf{1}_{\le d}}(\delta_U)$, $n_1 = \|C_1\|_1$, $m(\delta_U) = \max\bigl(m^{\mathrm{alg}}(\delta_U, s_0),\, h_{\mu^*,\tilde{\rho}\mathbf{1}_{\le d}}(\delta_U)\bigr)$, and
\begin{align*}
  x(\delta_U) = \max\biggl(&\binom{\|\bar{Y}^{*\max}\|_1 + d}{d}\binom{\xi_{k,d-1,e}(\delta_U + \bar{Y}^{*\max}) + d + 1}{d}, \\
  &\binom{n_1 + d}{d}\binom{\xi^*(\delta_U + C_1) + d + 1}{d}\biggr).
\end{align*}
Assume $\smin_S(U_i) \ge m(\delta_U)_i$ for all $i \in [e]$ (where $m^{\mathrm{alg}}(\delta_U,s_0)$ is defined in~(eq:malg)). Proposition~(prop:frozen) leads to three branches:

In *Branch~A* ($B(Y^*, C) = \emptyset$), $Y^* \subseteq R_{\le d-1}$ is $B_{\mathrm{out}}$-lifted strong with $\delta_{Y^*} \le \bar{Y}^{*\max}$ ($Y^* = 0$ allowed). Lemma~(lem:gen-quot-red)(ii-a) (with $W = Y^*$ and $G = B_{\mathrm{out}} \ge \mu_{k,d-1,e}$), the inductive hypothesis $\cT(k,d-1)$, and Lemma~(lem:gen-quot-red)(iii) give $\dim\Span\cI(C) \le x(\delta_U)$.

In *Branch~B* (frozen output, and some pair $1 \le i < j \le k$ satisfies Theorem~(thm:unified-dichotomy)(1)), let $W \subseteq R_{\le d}$ be a $\mu^*$-hull of $\Span(T_i \triangle T_j)$ over $0$ ($\delta_W \le C_1$, $\dim W \le n_1$). Lemma~(lem:gen-quot-red)(i), $\cT(k-1,d)$, and Lemma~(lem:gen-quot-red)(iii) again give $\dim\Span\cI(C) \le x(\delta_U)$.

In *Branch~C* (frozen output, and every pair $1 \le i < j \le k$ satisfies Theorem~(thm:unified-dichotomy)(2)), pick $\theta_* \in \bigcap_{1 \le i < j \le k} \cU^{(i,j)} \subseteq \cU_1$. At $\theta_*$, $\widetilde{C}_{\theta_*} = \sum_{l=1}^k T'_l = 0$ is a simple minimal homogeneous $\Sigma^k\Pi\Sigma\Pi^d$ identity in $R'_{\theta_*}$, and $\bigcup_{1 \le i < j \le k} E_{ij}(\theta_*) \subseteq [\beta]$ has cardinality at most $\binom{k}{2} C_{\mathrm{bad}} = \beta - 1 < \beta$.

Pick an index $s_* \in [\beta] \setminus \bigcup_{i<j} E_{ij}(\theta_*)$ and set $S_{\mathrm{surv}} = \{l \in [k] : \widetilde{H}_{s_*} \nmid T'_l\}$. Since $\widetilde{H}_{s_*} \in \cI(\widetilde{C}_{\theta_*})$ and $\widetilde{C}_{\theta_*}$ is simple, we have $\emptyset \subsetneq S_{\mathrm{surv}} \subsetneq [k]$. On the irreducible hypersurface $Z(\widetilde{H}_{s_*}) \subseteq \K^{\dim V_{s_*}(\theta_*)}$, pick a point
\[
  \gamma_* \in \bigcap_{l \in S_{\mathrm{surv}}} \bigl\{\gamma \in Z(\widetilde{H}_{s_*}) : \varphi_{V_{s_*}(\theta_*),\gamma}(T'_l) \neq 0\bigr\}
  \;\cap\; \bigcap_{\substack{i < j \\ i,j \in S_{\mathrm{surv}}}} \cV^{(i,j)}_{\theta_*, s_*},
\]
where each open set in the first intersection is nonempty as in Theorem~(thm:target-survival)(1). The graded homomorphism $\Phi = \varphi_{V_{s_*}(\theta_*),\gamma_*}|_{R'_{\theta_*}}\colon R'_{\theta_*} \to \overline{R}'' = R'_{\theta_*}[z_2]/I_{V_{s_*}(\theta_*),\gamma_*}$ annihilates every gate outside $S_{\mathrm{surv}}$, keeps every gate in $S_{\mathrm{surv}}$ nonzero, and satisfies~(eq:dichot-lb), giving $\dim\Span(\Phi(T'_i) \triangle \Phi(T'_j)) > D'_{\mathrm{target}}$ for every pair $i < j$ in $S_{\mathrm{surv}}$.

Lemma~(lem:surviving-sub) produces $3 \le |J| \le k-1$ ($k \ge 4$) and a simple minimal homogeneous $\Sigma^{|J|}\Pi\Sigma\Pi^d$ identity in $\overline{R}''$ whose factor span strictly exceeds $D'_{\mathrm{target}}$. By Lemma~(lem:strength-transfer) and~(I2), $\overline{R}''$ is $\mu^*$- (hence $\mu_{|J|,d,e}$-) strong of dimension vector $\delta_U + \delta_{Y^*} + \delta_{V_{s_*}(\theta_*)} \le \delta_U + \bar{Y}^{*\max} + e_1 + \bar{Z}^{\max}$, so $D'_{\mathrm{target}} \ge \xi_{|J|,d,e}(\delta_U + \delta_{Y^*} + \delta_{V_{s_*}(\theta_*)})$, contradicting~(eq:T-kd) for $\cT(|J|,d)$.

Thus Branch~C is impossible, establishing $\BS(k,d)$. By lexicographic induction on $(d,k) \in \N_{\ge 1} \times \N_{\ge 2}$ starting from the base case $k=2$ and advancing via Theorem~(thm:outer-reduction) (using $\BS(k,d)$ when $d \ge 2$), Theorem~(thm:main-quot) holds for all $d \ge 1$, $k \ge 2$, and $e \ge d$.

Finally, to deduce Theorem~(thm:main) for $k \ge 3$ and $d \ge 1$, set $R(k,d) = \xi_{k,d,d}(\mathbf{0})$. By Section~1.1 we may assume $\K = \C$. Proposition~(prop:homog)(1) produces a simple minimal homogeneous identity $\Phi^{\hom}$ in $S = \C[x_1,\dots,x_n,z]$; Theorem~(thm:main-quot) at $e = d$ and $U = 0$ ($\smin_S(0) = \infty$) bounds $\dim_{\C}\Span_{\C}\cI(\Phi^{\hom}) \le R(k,d)$; and Proposition~(prop:homog)(2) yields both bounds in~(eq:main-bound), completing the proof of Theorem~(thm:main).

## Verification and Acknowledgments

The language models Gemini 4 Carbon, Gemini 4 Neon, Claude Fable 5.2, and Claude Opus 5.5 did the heavy lifting on both the proof and the prose; the author claims no mastery of the subject. A computer-checked Lean proof of the main result is archived at <https://doi.org/10.5281/zenodo.25264245>. Specifically, the Lean formalization verifies Theorem~(thm:main-quot) for all $1 \le d \le 3$ and $k \ge 2$ together with Theorem~(thm:main) at the frontier $(k,d)=(4,3)$, conditioned on explicit theorem hypotheses for Ananyan--Hochster~\cite{AH20}, Oliveira--Sengupta~\cite{OS24}, and Garg--Oliveira--Sengupta~\cite{GOS25a,GOS25b}, while arbitrary degree $d \ge 4$, Corollary~(cor:pit), and Proposition~(prop:rsg-counterexample) are established analytically in this paper.

## References

- **[AH20]** T.~Ananyan and M.~Hochster,
*Small subalgebras of polynomial rings and Stillman's conjecture*,
J. Amer. Math. Soc. **33** (2020), no.~1, 291--309,
[doi:10.1090/jams/932](https://doi.org/10.1090/jams/932),
[arXiv:1610.09268](https://arxiv.org/abs/1610.09268).

- **[BMS13]** M.~Beecken, J.~Mittmann, and N.~Saxena,
*Algebraic independence and blackbox identity testing*,
Inform. and Comput. **222** (2013), 2--19,
[arXiv:1102.2789](https://arxiv.org/abs/1102.2789).
(Conjecture~28 and Theorem~2 follow the journal numbering, corresponding to Conjecture~20 and Theorem~3 in the arXiv version; Lemma~21 and Section~5.1 cited in Section~1.1 refer to the arXiv version.)

- **[BCN11]** L.~Bus\'e, G.~Ch\`eze, and S.~Najib,
*Noether forms for the study of non-composite rational functions and their spectrum*,
Acta Arith. **147** (2011), no.~3, 217--231,
[doi:10.4064/aa147-3-2](https://doi.org/10.4064/aa147-3-2),
[arXiv:0906.2925](https://arxiv.org/abs/0906.2925).

- **[DGOS18]** Z.~Dvir, A.~Garg, R.~Oliveira, and J.~Solymosi,
*Rank bounds for design matrices with block entries and geometric applications*,
Discrete Anal. **2018**, Paper No.~5, 24~pp.,
[doi:10.19086/da.3118](https://doi.org/10.19086/da.3118),
[arXiv:1610.08923](https://arxiv.org/abs/1610.08923).

- **[DS07]** Z.~Dvir and A.~Shpilka,
*Locally decodable codes with two queries and polynomial identity testing for depth 3 circuits*,
SIAM J. Comput. **36** (2007), no.~5, 1404--1434.

- **[Eis95]** D.~Eisenbud,
*Commutative Algebra with a View Toward Algebraic Geometry*,
Graduate Texts in Mathematics, vol.~150, Springer-Verlag, New York, 1995.

- **[Ful98]** W.~Fulton,
*Intersection Theory*,
2nd ed., Springer-Verlag, Berlin, 1998.

- **[GOS25a]** A.~Garg, R.~Oliveira, and A.~K.~Sengupta,
*Uniform bounds on product Sylvester--Gallai configurations*,
41st International Symposium on Computational Geometry (SoCG 2025),
LIPIcs, vol.~332, Paper~52,
[doi:10.4230/LIPIcs.SoCG.2025.52](https://doi.org/10.4230/LIPIcs.SoCG.2025.52);
item numbers refer to the full version, ECCC TR25-037 (2025).

- **[GOS25b]** A.~Garg, R.~Oliveira, and A.~K.~Sengupta,
*Rank bounds and PIT for $\Sigma^3\Pi\Sigma\Pi^d$ circuits via a non-linear Edelstein--Kelly theorem*,
66th Annual IEEE Symposium on Foundations of Computer Science (FOCS 2025),
[doi:10.1109/FOCS63196.2025.00114](https://doi.org/10.1109/FOCS63196.2025.00114),
[arXiv:2504.14729](https://arxiv.org/abs/2504.14729);
item numbers refer to the arXiv version.

- **[GOSSS26]** A.~Garg, R.~Oliveira, A.~K.~Sengupta, N.~Shalmon, and A.~Shpilka,
*Rank bounds and polynomial-time PIT for $\Sigma^k\Pi\Sigma\Pi^2$ circuits*,
41st Computational Complexity Conference (CCC 2026),
LIPIcs, vol.~383, Paper~17,
[doi:10.4230/LIPIcs.CCC.2026.17](https://doi.org/10.4230/LIPIcs.CCC.2026.17);
section numbers refer to the full version, ECCC TR26-084 (2026).

- **[Gup14]** A.~Gupta,
*Algebraic geometric techniques for depth-4 PIT \& Sylvester--Gallai conjectures for varieties*,
Electronic Colloquium on Computational Complexity (ECCC), TR14-130 (2014).

- **[KS09]** N.~Kayal and S.~Saraf,
*Blackbox polynomial identity testing for depth 3 circuits*,
50th Annual IEEE Symposium on Foundations of Computer Science (FOCS 2009), pp.~198--207,
[doi:10.1109/FOCS.2009.67](https://doi.org/10.1109/FOCS.2009.67).

- **[Mat89]** H.~Matsumura,
*Commutative Ring Theory*,
Cambridge Studies in Advanced Mathematics, vol.~8, Cambridge University Press, Cambridge, 1989.

- **[Noe22]** E.~Noether,
*Ein algebraisches Kriterium f\"ur absolute Irreduzibilit\"at*,
Math. Ann. **85** (1922), 26--33.

- **[OS24]** R.~Oliveira and A.~K.~Sengupta,
*Strong algebras and radical Sylvester--Gallai configurations*,
Proceedings of the 56th Annual ACM Symposium on Theory of Computing (STOC 2024), pp.~95--105,
[doi:10.1145/3618260.3649617](https://doi.org/10.1145/3618260.3649617),
[arXiv:2310.03993](https://arxiv.org/abs/2310.03993);
item numbers refer to the arXiv version.

- **[PS21]** S.~Peleg and A.~Shpilka,
*Polynomial time deterministic identity testing algorithm for $\Sigma^{[3]*\Pi\Sigma\Pi^{[2]}$ circuits via Edelstein--Kelly type theorem for quadratic polynomials},
Proceedings of the 53rd Annual ACM SIGACT Symposium on Theory of Computing (STOC 2021), pp.~259--271,
[doi:10.1145/3406325.3451013](https://doi.org/10.1145/3406325.3451013).

- **[Rup86]** W.~Ruppert,
*Reduzibilit\"at ebener Kurven*,
J. Reine Angew. Math. **369** (1986), 167--191,
[doi:10.1515/crll.1986.369.167](https://doi.org/10.1515/crll.1986.369.167).

- **[SS13]** N.~Saxena and C.~Seshadhri,
*From Sylvester--Gallai configurations to rank bounds: Improved blackbox identity test for depth-3 circuits*,
J. ACM **60** (2013), no.~5, Art.~33, 33~pp.
