# Nilpotent matrices over $\mathbb{F}_q$ with a prescribed diagonal: a zero-sum set-partition formula

## 1. Notation and Definitions

Let $q = p^r$ ($p$ prime, $r \ge 1$) be a prime power and $\mathbb{F}_q$ the finite field of order $q$. For an integer $n \ge 1$, set $[n] := \{1, \dots, n\}$, let $M_n(\mathbb{F}_q)$ denote the algebra of $n \times n$ matrices over $\mathbb{F}_q$, and let
$$\mathcal{N}_n(\mathbb{F}_q) := \{A \in M_n(\mathbb{F}_q) : A^n = 0\}$$
be the set of nilpotent $n \times n$ matrices over $\mathbb{F}_q$ (for any $A \in M_n(\mathbb{F}_q)$, the descending chain $\mathbb{F}_q^n \supseteq A(\mathbb{F}_q^n) \supseteq A^2(\mathbb{F}_q^n) \supseteq \cdots$ stabilizes by step $n$, so $A$ is nilpotent if and only if $A^n = 0$). By convention, at $m = 0$, $M_0(\mathbb{F}_q)$ has the single endomorphism of $\{0\}$, so $|\mathcal{N}_0(\mathbb{F}_q)| = 1 = q^{0^2 - 0}$ and $|GL_0(\mathbb{F}_q)| = 1$.

For $d = (d_1, \dots, d_n) \in \mathbb{F}_q^n$, define the prescribed-diagonal nilpotent count
$$N(d) := \#\{A \in \mathcal{N}_n(\mathbb{F}_q) : A_{ii} = d_i \text{ for all } 1 \le i \le n\}, \qquad Z_n(q) := N(0, \dots, 0).$$

Let $\Pi_n$ denote the set of set partitions of $[n]$. A partition $\sigma \in \Pi_n$ is called **$d$-zero-sum** if $\sum_{i \in C} d_i = 0$ in $\mathbb{F}_q$ for every block $C \in \sigma$. Write
$$\Pi_n(d) := \left\{\sigma \in \Pi_n : \sum_{i \in C} d_i = 0 \text{ for all } C \in \sigma\right\}.$$

For each integer $m \ge 1$:
- Let $\mathcal{C}_m$ denote the set of connected labelled simple graphs on vertex set $[m]$, and define the connected-graph generating polynomial
  $$c_m(X) := \sum_{G \in \mathcal{C}_m} (X - 1)^{|E(G)|} \in \mathbb{Z}[X],$$
  so $c_1(X) = 1$.
- Let $\mathcal{T}_m$ denote the set of all labelled trees on $[m]$, viewed as rooted at vertex $1$. An **inversion** of $T \in \mathcal{T}_m$ is an ordered pair $(v, u)$ with $1 < u < v \le m$ such that $v$ is a strict ancestor of $u$ in $T$ (i.e., $v$ lies on the unique path in $T$ from $1$ to $u$, with $v \neq 1$ and $v \neq u$). Let $\operatorname{inv}(T)$ be the number of inversions of $T$, and define the **tree inversion enumerator**
  $$J_m(X) := \sum_{T \in \mathcal{T}_m} X^{\operatorname{inv}(T)} \in \mathbb{Z}[X].$$

---

## 2. Main Statements

**Lemma L1 (Fine–Herstein count).** *For every prime power $q$ and every integer $m \ge 0$,*
$$|\mathcal{N}_m(\mathbb{F}_q)| = q^{m^2 - m}.$$

**Lemma L2 (Parabolic Fourier transform of the nilpotent cone).** *Let $\psi : (\mathbb{F}_q, +) \to \mathbb{C}^\times$ be any nontrivial additive character of $\mathbb{F}_q$. For every $n \ge 1$ and every diagonal matrix $D = \operatorname{diag}(t_1, \dots, t_n) \in M_n(\mathbb{F}_q)$, let $e(D) := \#\{1 \le i < j \le n : t_i \neq t_j\}$. Then*
$$H(D) := \sum_{A \in \mathcal{N}_n(\mathbb{F}_q)} \psi(\operatorname{tr}(DA)) = q^{n^2 - n - e(D)}.$$

**Theorem M1 (Zero-sum set-partition formula).** *For every prime power $q$, every integer $n \ge 1$, and every $d = (d_1, \dots, d_n) \in \mathbb{F}_q^n$:*
1. *If $\sum_{i=1}^n d_i \neq 0$, then $N(d) = 0$ (and $\Pi_n(d) = \emptyset$).*
2. *In all cases (in particular when $\sum_{i=1}^n d_i = 0$),*
   $$N(d) = q^{(n^2 - 3n)/2} \sum_{\sigma \in \Pi_n(d)} \prod_{C \in \sigma} \bigl(q \, c_{|C|}(q)\bigr) = q^{\binom{n-1}{2}} \sum_{\sigma \in \Pi_n(d)} q^{|\sigma| - 1} \prod_{C \in \sigma} c_{|C|}(q).$$
   *Equivalently, in spanning-subgraph form,*
   $$N(d) = q^{\binom{n}{2} - n} \sum_{E \subseteq \binom{[n]}{2}} (q - 1)^{|E|} \prod_{C \in \pi_0([n], E)} \left(q \cdot \mathbf{1}\!\left[\sum_{i \in C} d_i = 0\right]\right),$$
   *where $\pi_0([n], E) \in \Pi_n$ is the set of connected components of the graph $([n], E)$.*

**Lemma L3 (Recurrence and tree-inversion identity).** *For every integer $m \ge 1$, the polynomials $c_m(X)$ and $J_m(X)$ in $\mathbb{Z}[X]$ satisfy:*
1. *The connected-component recurrence*
   $$X^{\binom{m}{2}} = \sum_{k=1}^m \binom{m-1}{k-1} c_k(X) \, X^{\binom{m-k}{2}}.$$
2. *The tree-inversion factorization*
   $$c_m(X) = (X - 1)^{m-1} J_m(X).$$
3. *Explicit values:* $c_1(X) = 1$, $c_2(X) = X - 1$, $c_3(X) = (X - 1)^2(X + 2)$ (corresponding to $J_1(X) = 1$, $J_2(X) = 1$, $J_3(X) = X + 2$).

**Corollary A1 (Zero-diagonal formula and counting-polynomial structure).** *Let $n \ge 1$, let $\mathbb{F}_q$ be a finite field, and let $d \in \mathbb{F}_q^n$ satisfy $\sum_{i=1}^n d_i = 0$.*
1. *For $d = 0$, the zero-diagonal count satisfies the function-sum (Potts) identity*
   $$Z_n(q) = q^{(n^2 - 3n)/2} \sum_{f : [n] \to \mathbb{F}_q} q^{\sum_{c \in \mathbb{F}_q} \binom{|f^{-1}(c)|}{2}}.$$
2. *There is a fixed polynomial $P_d(X) \in \mathbb{Z}[X]$, namely*
   $$P_d(X) := X^{\binom{n-1}{2}} \sum_{\sigma \in \Pi_n(d)} X^{|\sigma| - 1} \prod_{C \in \sigma} c_{|C|}(X),$$
   *such that for every finite extension $\mathbb{F}_Q / \mathbb{F}_q$, the number of nilpotent matrices in $M_n(\mathbb{F}_Q)$ with diagonal $d$ equals $P_d(Q)$. For $d = 0$, $P_0(X) = Z_n(X)$ is independent of the base field, with explicit values*
   $$Z_1(X) = 1, \quad Z_2(X) = 2X - 1, \quad Z_3(X) = X^4 + 4X^3 - 6X^2 + 2X, \quad Z_4(X) = X^9 + 4X^7 + 6X^6 - 27X^5 + 23X^4 - 6X^3.$$
3. *For every $n \ge 1$, $\deg P_d(X) = (n-1)^2$. For every $n \ge 3$ (and at $n = 1$, or at $n = 2$ with $d \neq 0$), $P_d(X)$ is **monic** of degree $(n-1)^2$; at $n = 2$ with $d = 0$, $Z_2(X) = 2X - 1$ has leading coefficient $2$.*
4. *Further exact polynomial invariants of $P_d(X)$:*
   - *(Low-degree $X$-adic valuation)* $X^{\binom{n-1}{2}} \mid P_d(X)$ and $[X^{\binom{n-1}{2}}] P_d(X) = (-1)^{n-1}(n-1)!$ for all $n \ge 1$ and all trace-zero $d$.
   - *(Top-degree spectral gap)* Set $z(d) := \#\{i \in [n] : d_i = 0\}$. For all $n \ge 4$,
     $$P_d(X) = X^{(n-1)^2} + z(d)\, X^{(n-1)^2 - (n-2)} + O\!\left(X^{(n-1)^2 - (n-1)}\right),$$
     so the $n - 3$ coefficients $[X^{(n-1)^2 - j}] P_d(X)$ ($1 \le j \le n - 3$) vanish identically; for $n \ge 5$, $[X^{(n-1)^2 - (n-1)}] P_d(X) = -n$.
   - *(Order of vanishing at $X = 1$)* With $r_{\max}(d) := \max_{\sigma \in \Pi_n(d)} |\sigma|$, the exact order of vanishing of $P_d(X)$ at $X = 1$ is $n - r_{\max}(d)$, with leading coefficient $\sum_{\sigma \in \Pi_n(d),\, |\sigma| = r_{\max}(d)} \prod_{C \in \sigma} |C|^{|C|-2} > 0$. In particular, $P_d(1) = \mathbf{1}[d = 0]$ (so $Z_n(1) = 1$).

**Corollary A2 (Geometric irreducibility and integrality of $\mathcal{N}_d$).** *For every finite field $\mathbb{F}_q$, every $n \ge 3$, and every $d \in \mathbb{F}_q^n$ with $\sum_{i=1}^n d_i = 0$ (in particular $d = 0$), the prescribed-diagonal nilpotent locus*
$$\mathcal{N}_d := \{A \in M_n : A^n = 0 \text{ and } A_{ii} = d_i \text{ for all } 1 \le i \le n\} \subset \mathbb{A}^{n^2}_{\mathbb{F}_q}$$
*is **geometrically irreducible** of dimension $(n-1)^2$. Moreover, its natural scheme structure $\operatorname{Spec} \mathbb{F}_q[x_{ij}]_{i \neq j}/(e_2, \dots, e_n)$ is a **geometrically integral complete intersection** of dimension $(n-1)^2$ whose smooth locus is precisely the regular nilpotent locus $\{A \in \mathcal{N}_d : A^{n-1} \neq 0\}$ (nonempty in every characteristic).*
*At $n = 2$, $\mathcal{N}_{(0,0)} = \{bc = 0\} \subset \mathbb{A}^2$ is the union of two coordinate lines (reducible, two components of dimension $1$), whereas for $a \neq 0$, $\mathcal{N}_{(a,-a)} = \{bc = -a^2\} \cong \mathbb{G}_m$ is smooth and geometrically irreducible of dimension $1$.*

**Corollary B1 (Generic-diagonal formula).** *If $d \in \mathbb{F}_q^n$ satisfies $\sum_{i=1}^n d_i = 0$ and no proper nonempty subset $S \subsetneq [n]$ satisfies $\sum_{i \in S} d_i = 0$, then*
$$N(d) = q^{\binom{n-1}{2}} c_n(q) = q^{\binom{n-1}{2}} (q - 1)^{n-1} J_n(q).$$
*Moreover, for such generic $d$, the projective diagonal torus $PT(\mathbb{F}_q) = (\mathbb{F}_q^\times)^n / \mathbb{F}_q^\times$ acts freely by conjugation on $\mathcal{N}_d(\mathbb{F}_q)$, with orbit count $\#(\mathcal{N}_d(\mathbb{F}_q) / PT(\mathbb{F}_q)) = q^{\binom{n-1}{2}} J_n(q)$.*

**Corollary C1 (Zero-sum subset invariance, strict monotonicity, and total sum).** *For every prime power $q$ and $n \ge 1$:*
1. *$N(d)$ depends on $d \in \mathbb{F}_q^n$ solely through its family of zero-sum index sets $\mathcal{Z}(d) := \{S \subseteq [n] : \sum_{i \in S} d_i = 0\}$ (indeed solely through $\Pi_n(d)$). In particular, $N(d)$ is invariant under coordinate permutations and nonzero scalar multiplication $d \mapsto \lambda d$ ($\lambda \in \mathbb{F}_q^\times$).*
2. *(Strict monotonicity and extremizers) If $\Pi_n(d) \subsetneq \Pi_n(d')$, then $N(d) < N(d')$. Among all trace-zero $d \in \mathbb{F}_q^n$, $N(d) \ge q^{\binom{n-1}{2}} (q-1)^{n-1} J_n(q)$ with equality if and only if $d$ is generic, and for $n \ge 2$, $N(d) \le Z_n(q)$ with equality if and only if $d = 0$.*
3. *(Total sum) $\sum_{d \in \mathbb{F}_q^n} N(d) = q^{n^2 - n}$.*
