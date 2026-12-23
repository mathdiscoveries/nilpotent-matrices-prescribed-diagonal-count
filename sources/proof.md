# Proof: Nilpotent matrices over $\mathbb{F}_q$ with a prescribed diagonal: a zero-sum set-partition formula

The notation and the statements are in `target.md`.

## 3. Proofs

### 3.1 Proof of Lemma L1 (Fine–Herstein via Fitting Decomposition)

Write $L_m := |\mathcal{N}_m(\mathbb{F}_q)|$. For $m = 0$, $L_0 = 1 = q^{0^2 - 0}$. Fix $m \ge 1$ and $V = \mathbb{F}_q^m$. Identify $M_m(\mathbb{F}_q)$ with $\operatorname{End}_{\mathbb{F}_q}(V)$.

For any $A \in \operatorname{End}(V)$, the chains $\{0\} \subseteq \ker(A) \subseteq \ker(A^2) \subseteq \cdots$ and $V \supseteq \operatorname{im}(A) \supseteq \operatorname{im}(A^2) \supseteq \cdots$ must each stabilize once two consecutive terms coincide; since $\dim V = m$, stabilization occurs by step $m$, so $\ker(A^{2m}) = \ker(A^m)$ and $\operatorname{im}(A^{m+1}) = \operatorname{im}(A^m)$. Set $U := \ker(A^m)$ and $W := \operatorname{im}(A^m)$.
- Both $U$ and $W$ are $A$-invariant.
- If $x \in U \cap W$, write $x = A^m y$; then $A^{2m} y = A^m x = 0$, so $y \in \ker(A^{2m}) = \ker(A^m)$, giving $x = A^m y = 0$. Thus $U \cap W = \{0\}$.
- By rank-nullity, $\dim U + \dim W = \dim \ker(A^m) + \dim \operatorname{im}(A^m) = m$, so $V = U \oplus W$.
- The restriction $A|_U$ satisfies $(A|_U)^m = 0$, hence is nilpotent (and therefore satisfies $(A|_U)^{\dim U} = 0$). The restriction $A|_W$ satisfies $A(W) = \operatorname{im}(A^{m+1}) = W$, so $A|_W$ is surjective on the finite-dimensional space $W$, hence invertible ($A|_W \in GL(W)$).

Conversely, given an ordered direct-sum decomposition $V = U \oplus W$ with $\dim U = j$ ($0 \le j \le m$), a nilpotent operator $A_1 \in \mathcal{N}(U)$, and an invertible operator $A_2 \in GL(W)$, define $A := A_1 \oplus A_2 \in \operatorname{End}(V)$. Since $j \le m$, $A_1^m = 0$, while $A_2^m \in GL(W)$ is bijective. Hence $\ker(A^m) = U$ and $\operatorname{im}(A^m) = W$, recovering $(U, W, A_1, A_2)$ uniquely.

We count ordered direct-sum decompositions $V = U \oplus W$ with $\dim U = j$ and $\dim W = m - j$: $GL(V)$ acts transitively on such pairs (by mapping a basis of $U$ followed by a basis of $W$ to the standard basis), and the stabilizer of $(\mathbb{F}_q^j \times \{0\}, \{0\} \times \mathbb{F}_q^{m-j})$ is $GL_j(\mathbb{F}_q) \times GL_{m-j}(\mathbb{F}_q)$. Hence there are $|GL_m(\mathbb{F}_q)| / (|GL_j(\mathbb{F}_q)| \, |GL_{m-j}(\mathbb{F}_q)|)$ such decompositions. Summing over $j = 0, \dots, m$ yields
$$q^{m^2} = |M_m(\mathbb{F}_q)| = \sum_{j=0}^m \frac{|GL_m(\mathbb{F}_q)|}{|GL_j(\mathbb{F}_q)| \, |GL_{m-j}(\mathbb{F}_q)|} \cdot L_j \cdot |GL_{m-j}(\mathbb{F}_q)| = |GL_m(\mathbb{F}_q)| \sum_{j=0}^m \frac{L_j}{|GL_j(\mathbb{F}_q)|}.$$
Dividing by $|GL_m(\mathbb{F}_q)| > 0$ gives, for every $m \ge 0$,
$$\sum_{j=0}^m \frac{L_j}{|GL_j(\mathbb{F}_q)|} = \frac{q^{m^2}}{|GL_m(\mathbb{F}_q)|}.$$
Subtracting the $m - 1$ identity from the $m$ identity ($m \ge 1$) and multiplying by $|GL_m(\mathbb{F}_q)|$, using
$$\frac{|GL_m(\mathbb{F}_q)|}{|GL_{m-1}(\mathbb{F}_q)|} = \frac{\prod_{i=0}^{m-1}(q^m - q^i)}{\prod_{i=0}^{m-2}(q^{m-1} - q^i)} = (q^m - 1) \prod_{i=1}^{m-1} \frac{q(q^{m-1} - q^{i-1})}{q^{m-1} - q^{i-1}} = q^{m-1}(q^m - 1),$$
we obtain
$$L_m = q^{m^2} - q^{(m-1)^2} \cdot q^{m-1}(q^m - 1) = q^{m^2} - q^{m^2 - m}(q^m - 1) = q^{m^2 - m}. \qquad \square$$

---

### 3.2 Proof of Lemma L2 (Parabolic Averaging for $H(D)$)

Fix a nontrivial additive character $\psi : (\mathbb{F}_q, +) \to \mathbb{C}^\times$ (for instance, choose any nonzero $\mathbb{F}_p$-linear functional $\ell : \mathbb{F}_q \to \mathbb{F}_p$ and set $\psi(x) := e^{2\pi i \, \ell(x)/p}$, where $\ell(x)$ is lifted to $\{0, \dots, p-1\}$). For every $a \in \mathbb{F}_q$,
$$\sum_{x \in \mathbb{F}_q} \psi(ax) = q \cdot \mathbf{1}[a = 0],$$
because if $a = 0$ every summand is $1$, while if $a \neq 0$ there exists $x_0 \in \mathbb{F}_q$ with $\psi(a x_0) \neq 1$, and reindexing $x \mapsto x + x_0$ multiplies the sum by $\psi(a x_0) \neq 1$, forcing it to vanish.

For any $M \in M_n(\mathbb{F}_q)$, put $H(M) := \sum_{A \in \mathcal{N}_n(\mathbb{F}_q)} \psi(\operatorname{tr}(MA))$. For any $g \in GL_n(\mathbb{F}_q)$, the conjugation map $A \mapsto g^{-1} A g$ is a bijection on $\mathcal{N}_n(\mathbb{F}_q)$ satisfying $\operatorname{tr}((g M g^{-1}) A) = \operatorname{tr}(M (g^{-1} A g))$, so
$$H(g M g^{-1}) = H(M).$$

Let $D = \operatorname{diag}(t_1, \dots, t_n) \in M_n(\mathbb{F}_q)$. Choose a permutation matrix $P \in GL_n(\mathbb{F}_q)$ grouping equal diagonal entries together, so that
$$D' := P D P^{-1} = \operatorname{diag}(\lambda_1 I_{m_1}, \dots, \lambda_r I_{m_r}),$$
where $\lambda_1, \dots, \lambda_r \in \mathbb{F}_q$ are pairwise distinct and $m_1, \dots, m_r \ge 1$ satisfy $\sum_{j=1}^r m_j = n$. Then $H(D) = H(D')$,
$$e(D) = \#\{i < j : t_i \neq t_j\} = \sum_{1 \le j < k \le r} m_j m_k, \qquad \text{and} \qquad n^2 = \left(\sum_{j=1}^r m_j\right)^2 = \sum_{j=1}^r m_j^2 + 2 e(D).$$

Partition $M_n(\mathbb{F}_q)$ into $r \times r$ blocks of sizes $(m_1, \dots, m_r)$. Define the strictly block-upper triangular subspace $\mathfrak{u}$ and block-upper parabolic subalgebra $\mathfrak{p}$ by
$$\mathfrak{u} := \{X \in M_n(\mathbb{F}_q) : X_{jk} = 0 \text{ for all } j \ge k\}, \qquad \mathfrak{p} := \{A \in M_n(\mathbb{F}_q) : A_{jk} = 0 \text{ for all } j > k\}.$$
Then $\dim_{\mathbb{F}_q} \mathfrak{u} = \sum_{j < k} m_j m_k = e(D)$, so $|\mathfrak{u}| = q^{e(D)}$. Put $U := I_n + \mathfrak{u}$. Every $X \in \mathfrak{u}$ satisfies $X^r = 0$, so $I_n + X$ is invertible with $(I_n + X)^{-1} = \sum_{s=0}^{r-1} (-X)^s \in I_n + \mathfrak{u} = U$; thus $U$ is a subgroup of $GL_n(\mathbb{F}_q)$ of order $|U| = q^{e(D)}$.

**Claim.** *The conjugation map $\Phi : U \to D' + \mathfrak{u}$, $\Phi(u) := u D' u^{-1}$, is a well-defined bijection.*

*Proof of Claim.* For $u = I_n + X \in U$ ($X \in \mathfrak{u}$), we have $u D' u^{-1} - D' = (u D' - D' u) u^{-1} = (X D' - D' X) u^{-1}$. Since $D'$ is block-diagonal, $X D' - D' X \in \mathfrak{u}$, and since $\mathfrak{u}$ is closed under multiplication, $(X D' - D' X)(I_n + \mathfrak{u}) \subseteq \mathfrak{u}$. Hence $\Phi(U) \subseteq D' + \mathfrak{u}$. For injectivity, suppose $u_1 D' u_1^{-1} = u_2 D' u_2^{-1}$ with $u_1, u_2 \in U$. Write $u := u_2^{-1} u_1 = I_n + X \in U$ ($X \in \mathfrak{u}$); then $u D' = D' u$, so $X D' = D' X$. Comparing $(j, k)$-blocks for every $1 \le j < k \le r$ yields
$$X_{jk} (\lambda_k I_{m_k}) = (\lambda_j I_{m_j}) X_{jk} \implies (\lambda_k - \lambda_j) X_{jk} = 0.$$
Since $\lambda_1, \dots, \lambda_r$ are pairwise distinct, $\lambda_k - \lambda_j \neq 0$, whence $X_{jk} = 0$ for all $j < k$, i.e. $X = 0$ and $u_1 = u_2$. Because $|U| = q^{e(D)} = |D' + \mathfrak{u}|$, $\Phi$ is bijective. $\diamond$

By conjugation invariance of $H$ and the Claim,
$$H(D) = H(D') = \frac{1}{|U|} \sum_{u \in U} H(u D' u^{-1}) = q^{-e(D)} \sum_{X \in \mathfrak{u}} H(D' + X) = q^{-e(D)} \sum_{A \in \mathcal{N}_n(\mathbb{F}_q)} \psi(\operatorname{tr}(D' A)) \sum_{X \in \mathfrak{u}} \psi(\operatorname{tr}(X A)).$$
For any $A \in M_n(\mathbb{F}_q)$, $\operatorname{tr}(XA) = \sum_{1 \le j < k \le r} \sum_{a=1}^{m_j} \sum_{b=1}^{m_k} (X_{jk})_{ab} (A_{kj})_{ba}$, where the $e(D)$ entries $(X_{jk})_{ab}$ range independently over $\mathbb{F}_q$. By additive character orthogonality,
$$\sum_{X \in \mathfrak{u}} \psi(\operatorname{tr}(X A)) = \prod_{1 \le j < k \le r} \prod_{a, b} \sum_{x \in \mathbb{F}_q} \psi(x (A_{kj})_{ba}) = q^{e(D)} \cdot \mathbf{1}[A_{kj} = 0 \text{ for all } k > j] = q^{e(D)} \cdot \mathbf{1}[A \in \mathfrak{p}].$$
Therefore,
$$H(D) = \sum_{A \in \mathcal{N}_n(\mathbb{F}_q) \cap \mathfrak{p}} \psi(\operatorname{tr}(D' A)).$$

Now characterize $\mathcal{N}_n(\mathbb{F}_q) \cap \mathfrak{p}$:
- For any $A \in \mathfrak{p}$ and any $s \ge 1$, the $j$-th diagonal block of $A^s$ is $(A_{jj})^s$. Hence if $A^n = 0$, then $(A_{jj})^n = 0$, so each $A_{jj}$ is nilpotent, i.e., $A_{jj} \in \mathcal{N}_{m_j}(\mathbb{F}_q)$.
- Conversely, if $A \in \mathfrak{p}$ and $A_{jj} \in \mathcal{N}_{m_j}(\mathbb{F}_q)$ for all $1 \le j \le r$, let $0 = V_0 \subset V_1 \subset \cdots \subset V_r = \mathbb{F}_q^n$ be the block flag ($\dim(V_j / V_{j-1}) = m_j$). Because $A_{jj}^{m_j} = 0$, the induced endomorphism of $A^{m_j}$ on $V_j / V_{j-1}$ vanishes, so $A^{m_j}(V_j) \subseteq V_{j-1}$ for each $j$. Composing from $j = r$ down to $j = 1$ gives $A^{m_1 + \cdots + m_r}(V_r) = A^n(\mathbb{F}_q^n) = \{0\}$, so $A \in \mathcal{N}_n(\mathbb{F}_q)$.
- Every nilpotent matrix $B \in \mathcal{N}_m(\mathbb{F}_q)$ has $\operatorname{tr}(B) = 0$: refining the ascending flag $\{0\} \subseteq \ker(B) \subseteq \ker(B^2) \subseteq \cdots \subseteq \ker(B^m) = \mathbb{F}_q^m$ to a basis of $\mathbb{F}_q^m$ puts $B$ into strictly upper triangular form, which has diagonal $0$ and hence trace $0$.

Thus for every $A \in \mathcal{N}_n(\mathbb{F}_q) \cap \mathfrak{p}$, we have $\operatorname{tr}(D' A) = \sum_{j=1}^r \lambda_j \operatorname{tr}(A_{jj}) = 0$, so $\psi(\operatorname{tr}(D' A)) = 1$. In $\mathcal{N}_n(\mathbb{F}_q) \cap \mathfrak{p}$, the strictly block-upper entries in $\mathfrak{u}$ are unconstrained ($q^{e(D)}$ choices) and the diagonal blocks $A_{jj}$ range independently over $\mathcal{N}_{m_j}(\mathbb{F}_q)$. Applying Lemma L1 to each diagonal block gives
$$H(D) = |\mathcal{N}_n(\mathbb{F}_q) \cap \mathfrak{p}| = q^{e(D)} \prod_{j=1}^r q^{m_j^2 - m_j} = q^{e(D) + \sum_{j=1}^r m_j^2 - n} = q^{e(D) + (n^2 - 2 e(D)) - n} = q^{n^2 - n - e(D)}. \qquad \square$$

---

### 3.3 Proof of Theorem M1 (Fourier Inversion and Fortuin–Kasteleyn Expansion)

First observe that if $\sum_{i=1}^n d_i \neq 0$, then no $A \in \mathcal{N}_n(\mathbb{F}_q)$ can have diagonal $d$ (since every nilpotent matrix has trace $0$), so $N(d) = 0$; simultaneously, for every $\sigma \in \Pi_n$, $\sum_{C \in \sigma} \sum_{i \in C} d_i = \sum_{i=1}^n d_i \neq 0$, so $\Pi_n(d) = \emptyset$ and the partition sum is empty ($0$).

Now let $d = (d_1, \dots, d_n) \in \mathbb{F}_q^n$ be arbitrary (zero-sum or not). Using additive character orthogonality on each coordinate $i \in [n]$ and Lemma L2:
$$N(d) = \sum_{A \in \mathcal{N}_n(\mathbb{F}_q)} \prod_{i=1}^n \left(q^{-1} \sum_{t_i \in \mathbb{F}_q} \psi(t_i (A_{ii} - d_i))\right) = q^{-n} \sum_{t \in \mathbb{F}_q^n} \psi(-t \cdot d) \, H(\operatorname{diag}(t)) = q^{n^2 - 2n} \sum_{t \in \mathbb{F}_q^n} \psi(-t \cdot d) \, q^{-e(t)},$$
where $t \cdot d = \sum_{i=1}^n t_i d_i$ and $e(t) = \#\{1 \le i < j \le n : t_i \neq t_j\}$. Put $s(t) := \#\{1 \le i < j \le n : t_i = t_j\} = \binom{n}{2} - e(t)$. Then
$$q^{-e(t)} = q^{-\binom{n}{2}} q^{s(t)} = q^{-\binom{n}{2}} \prod_{1 \le i < j \le n} \bigl(1 + (q - 1) \mathbf{1}[t_i = t_j]\bigr) = q^{-\binom{n}{2}} \sum_{E \subseteq \binom{[n]}{2}} (q - 1)^{|E|} \prod_{\{i,j\} \in E} \mathbf{1}[t_i = t_j].$$
The outer power of $q$ is $q^{n^2 - 2n - \binom{n}{2}} = q^{(n^2 - 3n)/2} = q^{\binom{n}{2} - n}$. Exchanging the sums over $t \in \mathbb{F}_q^n$ and $E \subseteq \binom{[n]}{2}$, note that $\prod_{\{i,j\} \in E} \mathbf{1}[t_i = t_j] = 1$ if and only if $t$ takes a single value $x_C \in \mathbb{F}_q$ on each connected component $C \in \pi_0([n], E)$. Summing over the independent choices $(x_C)_{C \in \pi_0([n], E)} \in \mathbb{F}_q^{\pi_0([n], E)}$ gives
$$\sum_{t \in \mathbb{F}_q^n} \psi(-t \cdot d) \prod_{\{i,j\} \in E} \mathbf{1}[t_i = t_j] = \prod_{C \in \pi_0([n], E)} \sum_{x_C \in \mathbb{F}_q} \psi\!\left(-x_C \sum_{i \in C} d_i\right) = \prod_{C \in \pi_0([n], E)} \left(q \cdot \mathbf{1}\!\left[\sum_{i \in C} d_i = 0\right]\right).$$
Substituting this back yields the spanning-subgraph formula:
$$N(d) = q^{\binom{n}{2} - n} \sum_{E \subseteq \binom{[n]}{2}} (q - 1)^{|E|} \prod_{C \in \pi_0([n], E)} \left(q \cdot \mathbf{1}\!\left[\sum_{i \in C} d_i = 0\right]\right).$$

Finally, group spanning subgraphs $G = ([n], E)$ by their component partition $\sigma = \pi_0(G) \in \Pi_n$. The product $\prod_{C \in \sigma} \mathbf{1}[\sum_{i \in C} d_i = 0]$ equals $1$ if $\sigma \in \Pi_n(d)$ and $0$ otherwise. A graph $G$ on $[n]$ has $\pi_0(G) = \sigma$ if and only if its edge set is the disjoint union $E = \bigsqcup_{C \in \sigma} E_C$ where $(C, E_C)$ is a connected labelled graph on $C$ for each $C \in \sigma$ (with no edges between distinct blocks). Since $(q - 1)^{|E|} = \prod_{C \in \sigma} (q - 1)^{|E_C|}$ and relabeling each block $C$ by $[|C|]$ is a bijection on connected graphs, summing over all $G$ with $\pi_0(G) = \sigma$ produces $\prod_{C \in \sigma} c_{|C|}(q)$. Therefore
$$N(d) = q^{(n^2 - 3n)/2} \sum_{\sigma \in \Pi_n(d)} \prod_{C \in \sigma} \bigl(q \, c_{|C|}(q)\bigr).$$
Because every $\sigma \in \Pi_n$ has $|\sigma| \ge 1$ and $\frac{n^2 - 3n}{2} + |\sigma| = \binom{n-1}{2} + (|\sigma| - 1) \ge 0$, factoring out $q$ once per partition gives the manifestly non-negative-exponent form
$$N(d) = q^{\binom{n-1}{2}} \sum_{\sigma \in \Pi_n(d)} q^{|\sigma| - 1} \prod_{C \in \sigma} c_{|C|}(q). \qquad \square$$

---

### 3.4 Proof of Lemma L3 (Recurrence and Largest-Neighbor DFS Bijection)

1. **Recurrence.** Consider the polynomial identity
   $$X^{\binom{m}{2}} = (1 + (X - 1))^{\binom{m}{2}} = \sum_{E \subseteq \binom{[m]}{2}} (X - 1)^{|E|}.$$
   Classify every simple graph $G = ([m], E)$ by the connected component $C \subseteq [m]$ containing vertex $1$. If $|C| = k$ ($1 \le k \le m$), there are $\binom{m-1}{k-1}$ choices for $C \ni 1$. The edges inside $C$ form an arbitrary connected labelled graph on $C$ (total weight $c_k(X)$), there are no edges between $C$ and $[m] \setminus C$, and the edges inside $[m] \setminus C$ form an arbitrary labelled graph on $m - k$ vertices (total weight $X^{\binom{m-k}{2}}$). Summing over $k = 1, \dots, m$ yields
   $$X^{\binom{m}{2}} = \sum_{k=1}^m \binom{m-1}{k-1} c_k(X) \, X^{\binom{m-k}{2}}.$$

2. **Tree-inversion identity $c_m(X) = (X - 1)^{m-1} J_m(X)$ via largest-neighbor DFS.**
   Define the **largest-neighbor depth-first search (DFS)** map $\tau : \mathcal{C}_m \to \mathcal{T}_m$ as follows. Given $G \in \mathcal{C}_m$, initialize the visited set $V_{\mathrm{vis}} = \{1\}$, the active stack $S = [1]$, and the edge set $E_T = \emptyset$. Repeatedly inspect the top vertex $x$ of $S$:
   - If $x$ has at least one neighbor in $G$ outside $V_{\mathrm{vis}}$, let $y$ be the **largest** such neighbor; add the edge $\{x, y\}$ to $E_T$, add $y$ to $V_{\mathrm{vis}}$, and push $y$ onto $S$.
   - Otherwise, pop $x$ from $S$.

   Terminate when $S$ is empty, and output $\tau(G) := ([m], E_T)$. Since $G$ is connected, every vertex is visited once and receives a unique parent edge except $1$, so $\tau(G) \in \mathcal{T}_m$ is a spanning tree of $G$ rooted at $1$.

   For any $T \in \mathcal{T}_m$ and any non-root vertex $v \in \{2, \dots, m\}$, let $p_T(v)$ denote the parent of $v$ in $T$. Define the set of **inversion back-edges** of $T$:
   $$\mathcal{B}(T) := \bigl\{\{p_T(v), u\} : (v, u) \text{ is an inversion of } T\bigr\}.$$

   - *Cardinality $|\mathcal{B}(T)| = \operatorname{inv}(T)$:* For any inversion $(v, u)$ of $T$, $p_T(v)$ is a strict ancestor of $v$, which is a strict ancestor of $u$, so $\operatorname{depth}_T(p_T(v)) < \operatorname{depth}_T(u)$ and $\{p_T(v), u\} \notin E(T)$. From the unordered pair $\{p_T(v), u\}$, the shallower vertex uniquely identifies $w = p_T(v)$, the deeper vertex uniquely identifies $u$, and $v$ is uniquely identified as the child of $w$ on the unique path from $w$ to $u$ in $T$. Thus $(v, u) \mapsto \{p_T(v), u\}$ is a bijection from the inversions of $T$ onto $\mathcal{B}(T)$, and $\mathcal{B}(T) \cap E(T) = \emptyset$.

   - *Characterization of the fiber $\tau^{-1}(T)$:* We prove that for every $G \in \mathcal{C}_m$ and $T \in \mathcal{T}_m$,
     $$\tau(G) = T \iff E(T) \subseteq E(G) \subseteq E(T) \sqcup \mathcal{B}(T).$$
     - ($\Rightarrow$) Suppose $\tau(G) = T$, and let $e = \{w, u\} \in E(G) \setminus E(T)$. Since DFS never pops a vertex while it has an unvisited neighbor, one endpoint must be an ancestor of the other in $T$; without loss of generality $w$ is a strict ancestor of $u$ (and $w \neq p_T(u)$ since $e \notin E(T)$). Let $v$ be the unique child of $w$ on the path in $T$ from $w$ to $u$; then $w = p_T(v)$, $v \neq 1$, and $v$ is a strict ancestor of $u$ (since $w \neq p_T(u)$). At the moment DFS added the tree edge $\{w, v\}$, vertex $w$ was at the top of the stack and $u$ (a descendant of $v$) was not yet visited. Thus $u$ was an unvisited neighbor of $w$ in $G$; since DFS chose the largest unvisited neighbor $v$, we must have $v > u$ (and $u > 1$ because $u$ is a descendant of $v \neq 1$). Hence $(v, u)$ is an inversion of $T$ and $e = \{p_T(v), u\} \in \mathcal{B}(T)$.
     - ($\Leftarrow$) Conversely, let $G = ([m], E(T) \sqcup F)$ with $F \subseteq \mathcal{B}(T)$. We verify by induction on the step index that largest-neighbor DFS on $G$ performs the exact same push/pop sequence as largest-neighbor DFS on $T$ (and hence outputs $T$). Suppose that prior to step $t$, the stack, visited set, and chosen edges agree for $G$ and $T$, and let $x$ be the top of the stack. Any neighbor $y$ of $x$ via an edge $\{x, y\} \in F$ falls into one of two cases:
       1. $y$ is a strict ancestor of $x$ in $T$: then $y$ is currently on the stack, hence already visited.
       2. $x = p_T(v)$ and $y = u$ for some inversion $(v, u)$ of $T$ ($v > u$): if $y$ is unvisited, then $v$ must also be unvisited (because once DFS enters $v$, it visits every vertex in $v$'s $T$-subtree before popping $v$ and returning to $x$). Therefore $v$ is an unvisited $T$-child of $x$ with $v > y$.

       Consequently, at every step, $x$ has an unvisited neighbor in $G$ if and only if $x$ has an unvisited $T$-child, and when it does, the largest unvisited neighbor of $x$ in $G$ coincides with the largest unvisited $T$-child of $x$. By induction, $\tau(G) = T$.

   Partitioning $\mathcal{C}_m = \bigsqcup_{T \in \mathcal{T}_m} \tau^{-1}(T)$, each graph in $\tau^{-1}(T)$ has $m - 1$ mandatory edges in $E(T)$ and an arbitrary subset $F \subseteq \mathcal{B}(T)$ of the $\operatorname{inv}(T)$ optional back-edges. Therefore
   $$c_m(X) = \sum_{T \in \mathcal{T}_m} (X - 1)^{m-1} \sum_{F \subseteq \mathcal{B}(T)} (X - 1)^{|F|} = (X - 1)^{m-1} \sum_{T \in \mathcal{T}_m} \bigl(1 + (X - 1)\bigr)^{\operatorname{inv}(T)} = (X - 1)^{m-1} J_m(X).$$

3. **Explicit values.**
   - $m = 1$: $c_1(X) = 1$, $J_1(X) = 1$.
   - $m = 2$: $c_2(X) = X^1 - \binom{1}{0} c_1(X) X^0 = X - 1$; $\mathcal{T}_2$ has one tree ($1 - 2$, $0$ inversions), $J_2(X) = 1$.
   - $m = 3$: $c_3(X) = X^3 - \binom{2}{0} \cdot 1 \cdot X^1 - \binom{2}{1} (X - 1) \cdot 1 = X^3 - 3X + 2 = (X - 1)^2(X + 2)$. Directly, $\mathcal{T}_3$ has three trees rooted at $1$: star ($1-2, 1-3$, $\operatorname{inv} = 0$), path $1-2-3$ ($\operatorname{inv} = 0$), and path $1-3-2$ (inversion $(3, 2)$, $\operatorname{inv} = 1$), so $J_3(X) = X + 2$. $\square$

---

### 3.5 Proof of Corollary A1 (Zero-Diagonal Formula and Polynomial Invariants)

1. **Function-sum form of $Z_n(q)$.** In the proof of Theorem M1, setting $d = 0$ gives $\psi(-t \cdot 0) = 1$ for all $t \in \mathbb{F}_q^n$. Identifying $t = (f(1), \dots, f(n))$ with a function $f : [n] \to \mathbb{F}_q$, we have $s(f) = \#\{i < j : f(i) = f(j)\} = \sum_{c \in \mathbb{F}_q} \binom{|f^{-1}(c)|}{2}$. Hence
   $$Z_n(q) = q^{(n^2 - 3n)/2} \sum_{f : [n] \to \mathbb{F}_q} q^{\sum_{c \in \mathbb{F}_q} \binom{|f^{-1}(c)|}{2}}.$$

2. **Extension-field polynomiality and explicit $Z_1, Z_2, Z_3, Z_4$.** For any finite field extension $\mathbb{F}_Q / \mathbb{F}_q$, the inclusion $\mathbb{F}_q \hookrightarrow \mathbb{F}_Q$ is an injective additive homomorphism, so $\sum_{i \in C} d_i = 0$ in $\mathbb{F}_Q$ if and only if $\sum_{i \in C} d_i = 0$ in $\mathbb{F}_q$. Thus $\Pi_n(d)$ is unchanged over $\mathbb{F}_Q$, and Theorem M1 gives $\#\mathcal{N}_d(\mathbb{F}_Q) = P_d(Q)$ for the fixed polynomial $P_d(X) \in \mathbb{Z}[X]$. For $d = 0$, $\Pi_n(0) = \Pi_n$, and grouping by partition block-size types:
   - $n = 1$: $Z_1(X) = X^0 \cdot c_1 = 1$.
   - $n = 2$: $Z_2(X) = c_2 + X c_1^2 = (X - 1) + X = 2X - 1$.
   - $n = 3$: $Z_3(X) = X\bigl(c_3 + 3 X c_2 c_1 + X^2 c_1^3\bigr) = X\bigl((X^3 - 3X + 2) + 3X(X - 1) + X^2\bigr) = X^4 + 4X^3 - 6X^2 + 2X$.
   - $n = 4$: By Lemma L3(1), the terms subtracted from $X^6$ are $\binom{3}{0} c_1 X^3 = X^3$, $\binom{3}{1} c_2 X = 3X^2 - 3X$, and $\binom{3}{2} c_3 = 3X^3 - 9X + 6$, giving
     $$c_4(X) = X^6 - (4X^3 + 3X^2 - 12X + 6) = X^6 - 4X^3 - 3X^2 + 12X - 6 = (X - 1)^3(X^3 + 3X^2 + 6X + 6).$$
     Now sum over the five block-size types in $\Pi_4$ (counts $1, 4, 3, 6, 1$) multiplied by $X^{\binom{3}{2}} = X^3$:
     - $(4)$: $1 \cdot (X^6 - 4X^3 - 3X^2 + 12X - 6)$,
     - $(3, 1)$: $4 X (X^3 - 3X + 2) = 4X^4 - 12X^2 + 8X$,
     - $(2, 2)$: $3 X (X - 1)^2 = 3X^3 - 6X^2 + 3X$,
     - $(2, 1, 1)$: $6 X^2 (X - 1) = 6X^3 - 6X^2$,
     - $(1, 1, 1, 1)$: $1 \cdot X^3$.
     Summing inside: $X^6 + 4X^4 + (-4 + 3 + 6 + 1)X^3 + (-3 - 12 - 6 - 6)X^2 + (12 + 8 + 3)X - 6 = X^6 + 4X^4 + 6X^3 - 27X^2 + 23X - 6$. Multiplying by $X^3$ gives
     $$Z_4(X) = X^9 + 4X^7 + 6X^6 - 27X^5 + 23X^4 - 6X^3.$$

3. **Degree and monicity of $P_d(X)$.** In $c_m(X) = \sum_{G \in \mathcal{C}_m} (X - 1)^{|E(G)|}$, the complete graph $K_m \in \mathcal{C}_m$ is the unique connected graph on $[m]$ with $\binom{m}{2}$ edges; all other graphs in $\mathcal{C}_m$ have fewer edges. Hence $c_m(X)$ is monic of degree $\binom{m}{2}$ for every $m \ge 1$.

   For any partition $\sigma = \{C_1, \dots, C_r\} \in \Pi_n$ ($r = |\sigma| \ge 1$), the summand $T_\sigma(X) := X^{\binom{n-1}{2} + r - 1} \prod_{j=1}^r c_{|C_j|}(X)$ is monic of degree
   $$\deg T_\sigma = \binom{n-1}{2} + (r - 1) + \sum_{j=1}^r \binom{|C_j|}{2} = (n - 1)^2 - \Delta(\sigma),$$
   using $\binom{n-1}{2} + \binom{n}{2} = (n-1)^2$, where the **degree drop** is
   $$\Delta(\sigma) := \binom{n}{2} - \sum_{j=1}^r \binom{|C_j|}{2} - (r - 1) = \sum_{1 \le a < b \le r} |C_a||C_b| - (r - 1).$$
   For the single-block partition $\sigma_0 = \{[n]\} \in \Pi_n(d)$ (present because $\sum_{i=1}^n d_i = 0$), $\Delta(\sigma_0) = 0$ and $\deg T_{\sigma_0} = (n-1)^2$.

   Now suppose $\sigma \neq \sigma_0$ (so $r \ge 2$), and order blocks so that $M := |C_1| = \max_j |C_j| \ge 1$. Then $n - M = \sum_{j=2}^r |C_j| \ge r - 1 \ge 1$, and
   $$\Delta(\sigma) = \bigl(M(n - M) - (r - 1)\bigr) + \sum_{2 \le a < b \le r} |C_a||C_b| \ge 0.$$
   - If $n \ge 3$ and $r = 2$, then $M \ge \lceil n/2 \rceil \ge 2$ and $n - M \ge 1$, so $M(n - M) \ge 2 > 1 = r - 1$, giving $\Delta(\sigma) \ge 1$.
   - If $n \ge 3$ and $r \ge 3$, then $\sum_{2 \le a < b \le r} |C_a||C_b| \ge \binom{r-1}{2} \ge 1$, giving $\Delta(\sigma) \ge 1$.

   Therefore, for every $n \ge 3$ and every trace-zero $d \in \mathbb{F}_q^n$, $\sigma_0 = \{[n]\}$ is the unique partition in $\Pi_n(d)$ achieving degree $(n-1)^2$, so $P_d(X)$ is monic of degree $(n-1)^2$. At $n = 2$, $\Delta(\{\{1\},\{2\}\}) = 0$, so $Z_2(X) = 2X - 1$ has leading coefficient $2$, whereas for $d = (a, -a)$ with $a \neq 0$ only $\sigma_0$ lies in $\Pi_2(d)$, giving $P_d(X) = X - 1$ (monic of degree $1$).

4. **Sharp polynomial invariants.**
   - *Low-degree $X$-adic valuation:* From $P_d(X) = X^{\binom{n-1}{2}} \sum_{\sigma \in \Pi_n(d)} X^{|\sigma|-1} \prod_{C \in \sigma} c_{|C|}(X)$, clearly $X^{\binom{n-1}{2}} \mid P_d(X)$. Every $\sigma \neq \sigma_0$ has $|\sigma| - 1 \ge 1$ and vanishes upon dividing by $X^{\binom{n-1}{2}}$ and setting $X = 0$. Hence $[X^{\binom{n-1}{2}}] P_d(X) = c_n(0)$. Evaluating Lemma L3(1) at $X = 0$ for $m \ge 2$ kills $0^{\binom{m}{2}}$ and all terms with $m - k \ge 2$ (where $\binom{m-k}{2} \ge 1$), leaving $0 = \binom{m-1}{m-2} c_{m-1}(0) + c_m(0)$, i.e. $c_m(0) = -(m - 1) c_{m-1}(0)$. With $c_1(0) = 1$, induction yields $c_n(0) = (-1)^{n-1} (n-1)!$.
   - *Top-degree spectral gap ($n \ge 4$):* First, in $X^{\binom{m}{2}} - c_m(X) = \sum_{G \notin \mathcal{C}_m} (X - 1)^{|E(G)|}$, any disconnected graph on $[m]$ splits vertices into nonempty $A \sqcup B$ ($|A| = a$, $1 \le a \le m-1$) and thus has at most $\binom{a}{2} + \binom{m-a}{2} = \binom{m}{2} - a(m-a)$ edges. For $m \ge 4$, $a(m-a)$ attains its minimum $m - 1$ only at $a \in \{1, m-1\}$ (since $2(m-2) > m - 1$), achieved uniquely by the $m$ graphs $K_{m-1} \sqcup K_1$, while every other disconnected graph has at most $\binom{m}{2} - m$ edges. Thus for every $m \ge 4$,
     $$c_m(X) = X^{\binom{m}{2}} - m \, X^{\binom{m}{2} - (m-1)} + O\!\left(X^{\binom{m}{2} - m}\right).$$
     Next, among partitions $\sigma \in \Pi_n$ with a fixed number of blocks $r \ge 2$, replacing two blocks of sizes $u \ge v \ge 2$ by $(u + 1, v - 1)$ strictly increases $\sum_j \binom{|C_j|}{2}$ (by $u - v + 1 \ge 1$) and thus strictly decreases $\Delta(\sigma)$. Hence for fixed $r \ge 2$, $\Delta(\sigma)$ is uniquely minimized by the partition type $(n - r + 1, 1^{r-1})$, where
     $$\Delta(n - r + 1, 1^{r-1}) = \binom{n}{2} - \binom{n - r + 1}{2} - (r - 1) = (r - 1)\!\left(n - 1 - \frac{r}{2}\right).$$
     For $r = 2$: type $(n-1, 1)$ has $\Delta = n - 2$, and any other $2$-block partition has $\Delta = a(n-a) - 1 \ge 2n - 5$. For $3 \le r \le n$, $(r - 1)(n - 1 - r/2)$ is concave in $r$, so its minimum on $[3, n]$ is $\min\!\bigl(2n - 5,\, \binom{n-1}{2}\bigr) = 2n - 5$ for all $n \ge 4$ (as $\binom{n-1}{2} - (2n - 5) = \frac{(n-3)(n-4)}{2} \ge 0$).
     Now compare with $n - 2$: for $n \ge 4$, $2n - 5 \ge n - 1 > n - 2$ (and for $n \ge 5$, $2n - 5 \ge n > n - 1$). A partition $\{[n] \setminus \{i\}, \{i\}\}$ of type $(n-1, 1)$ lies in $\Pi_n(d)$ if and only if $d_i = 0$ (since $\sum_{j \neq i} d_j = -d_i$); there are $z(d)$ such partitions, each contributing $X^{\binom{n-1}{2} + 1} c_{n-1}(X) = X^{(n-1)^2 - (n-2)} + O(X^{(n-1)^2 - (2n-4)})$ (via Lemma L3(3) for $c_3(X) = X^3 - 3X + 2$ at $n = 4$, and via the expansion of $c_{n-1}(X)$ above for $n \ge 5$). Combining this with $T_{\sigma_0}(X) = X^{\binom{n-1}{2}} c_n(X) = X^{(n-1)^2} - n X^{(n-1)^2 - (n-1)} + O(X^{(n-1)^2 - n})$ yields
     $$P_d(X) = X^{(n-1)^2} + z(d)\, X^{(n-1)^2 - (n-2)} + O\!\left(X^{(n-1)^2 - (n-1)}\right) \qquad (n \ge 4),$$
     and $[X^{(n-1)^2 - (n-1)}] P_d(X) = -n$ for all $n \ge 5$ (since $2n - 5 \ge n$ and $2n - 4 > n - 1$).
   - *Order of vanishing at $X = 1$:* By Lemma L3(2), $c_m(X) = (X - 1)^{m-1} J_m(X)$ where $J_m(1) = |\mathcal{T}_m| = m^{m-2} > 0$ (Cayley's formula). Hence each term $T_\sigma(X)$ factors as
     $$T_\sigma(X) = (X - 1)^{\sum_{C \in \sigma} (|C| - 1)} X^{\binom{n-1}{2} + |\sigma| - 1} \prod_{C \in \sigma} J_{|C|}(X) = (X - 1)^{n - |\sigma|} \left(\prod_{C \in \sigma} |C|^{|C|-2} + O(X - 1)\right).$$
     Because every coefficient $\prod_{C \in \sigma} |C|^{|C|-2}$ is strictly positive, no cancellation occurs at the minimal exponent $\min_{\sigma \in \Pi_n(d)} (n - |\sigma|) = n - r_{\max}(d)$, establishing both the exact order of vanishing and the leading coefficient at $X = 1$. Since $r_{\max}(d) = n$ if and only if $\{\{1\}, \dots, \{n\}\} \in \Pi_n(d)$ if and only if $d = 0$, we obtain $P_d(1) = \mathbf{1}[d = 0]$. $\square$

---

### 3.6 Proof of Corollary A2 (Geometric Irreducibility and Integrality)

Fix a finite field $\mathbb{F}_q$, an integer $n \ge 3$, and $d \in \mathbb{F}_q^n$ with $\sum_{i=1}^n d_i = 0$. Identify the affine space of $n \times n$ matrices with prescribed diagonal $d$ with $\mathbb{A}^{n(n-1)}_{\mathbb{F}_q}$, whose coordinate ring is $R := \mathbb{F}_q[x_{ij} : 1 \le i \neq j \le n]$. Write the characteristic polynomial of the generic matrix $A$ with diagonal $d$ as
$$\det(t I_n - A) = t^n + \sum_{k=1}^n (-1)^k e_k(A) \, t^{n-k}, \qquad e_k \in R.$$
Since $e_1(A) = \operatorname{tr}(A) = \sum_{i=1}^n d_i = 0$ identically in $R$, a matrix $A \in M_n(\overline{\mathbb{F}}_q)$ with diagonal $d$ satisfies $A^n = 0$ if and only if all its eigenvalues over $\overline{\mathbb{F}}_q$ are $0$, i.e. if and only if $e_2(A) = \cdots = e_n(A) = 0$. Thus the zero locus $\mathcal{N}_d(\overline{\mathbb{F}}_q) \subset \mathbb{A}^{n(n-1)}(\overline{\mathbb{F}}_q)$ is cut out set-theoretically by the $n - 1$ polynomials $e_2, \dots, e_n \in \overline{R} := \overline{\mathbb{F}}_q[x_{ij}]_{i \neq j}$.

**Step 1 (Non-emptiness and Krull-height lower bound on component dimensions).**
By Theorem M1 and Lemma L3(2), $|\mathcal{N}_d(\mathbb{F}_q)| \ge q^{\binom{n-1}{2}}(q-1)^{n-1} J_n(q) > 0$, so $\mathcal{N}_d(\overline{\mathbb{F}}_q) \neq \emptyset$ (alternatively, the explicit Hessenberg matrix constructed in Step 3 below lies in $\mathcal{N}_d(\mathbb{F}_q)$). Let $Y_1, \dots, Y_s$ be the distinct irreducible components of $\mathcal{N}_{d, \overline{\mathbb{F}}_q}$ and $\mathfrak{p}_1, \dots, \mathfrak{p}_s \subset \overline{R}$ their corresponding minimal primes over the ideal $I := (e_2, \dots, e_n) \subset \overline{R}$. Since $\overline{R}$ is a polynomial ring in $n(n-1)$ variables over a field (hence Noetherian, catenary, and equidimensional), Krull's Generalized Principal Ideal Theorem (Krull's Height Theorem) implies $\operatorname{ht}(\mathfrak{p}_i) \le n - 1$ for every $1 \le i \le s$, and therefore
$$d_i := \dim(Y_i) = n(n-1) - \operatorname{ht}(\mathfrak{p}_i) \ge n(n-1) - (n-1) = (n-1)^2 \qquad (1 \le i \le s).$$

**Step 2 (Affine Lang–Weil comparison forces a unique component).**
Choose a finite field extension $\mathbb{F}_{q_0} / \mathbb{F}_q$ over which each prime ideal $\mathfrak{p}_i$ ($1 \le i \le s$) is generated by polynomials with coefficients in $\mathbb{F}_{q_0}$; then each $Y_i$ is a geometrically irreducible closed subvariety of $\mathbb{A}^{n(n-1)}_{\mathbb{F}_{q_0}}$. For each $i$, let $\overline{Y}_i \subset \mathbb{P}^{n(n-1)}_{\mathbb{F}_{q_0}}$ be the projective closure of $Y_i$, and let $H_\infty := \mathbb{P}^{n(n-1)} \setminus \mathbb{A}^{n(n-1)}$ be the hyperplane at infinity. Because $Y_i$ is irreducible and not contained in $H_\infty$, $\overline{Y}_i \cap H_\infty$ is a proper closed subset of $\overline{Y}_i$ of dimension at most $d_i - 1$, so $|(\overline{Y}_i \cap H_\infty)(\mathbb{F}_Q)| = O(Q^{d_i - 1})$ as $Q = q_0^k \to \infty$ (by the projective Lang–Weil Lemma 1 upper bound $|W(\mathbb{F}_Q)| \le (\deg W)\frac{Q^{\dim W + 1} - 1}{Q - 1} = O(Q^{\dim W})$). Applying the Lang–Weil theorem (1954) to each geometrically irreducible projective variety $\overline{Y}_i$ over $\mathbb{F}_{q_0}$ gives, along $Q = q_0^k$ ($k \ge 1$),
$$|Y_i(\mathbb{F}_Q)| = |\overline{Y}_i(\mathbb{F}_Q)| - |(\overline{Y}_i \cap H_\infty)(\mathbb{F}_Q)| = Q^{d_i} + O(Q^{d_i - 1/2}).$$
For $1 \le i < j \le s$, $Y_i \cap Y_j$ is a proper closed subset of both $Y_i$ and $Y_j$, so $\dim(Y_i \cap Y_j) \le \min(d_i, d_j) - 1$, whence $|(Y_i \cap Y_j)(\mathbb{F}_Q)| = O(Q^{D - 1})$, where $D := \max_{1 \le i \le s} d_i$. By Bonferroni's inequalities,
$$\sum_{i=1}^s |Y_i(\mathbb{F}_Q)| - \sum_{1 \le i < j \le s} |(Y_i \cap Y_j)(\mathbb{F}_Q)| \le |\mathcal{N}_d(\mathbb{F}_Q)| \le \sum_{i=1}^s |Y_i(\mathbb{F}_Q)|,$$
yielding, with $c := \#\{1 \le i \le s : d_i = D\} \ge 1$,
$$|\mathcal{N}_d(\mathbb{F}_Q)| = c \, Q^D + O(Q^{D - 1/2}) \qquad (Q = q_0^k,\; k \to \infty).$$
On the other hand, by Corollary A1(2)–(3), since $n \ge 3$,
$$|\mathcal{N}_d(\mathbb{F}_Q)| = P_d(Q) = Q^{(n-1)^2} + O(Q^{(n-1)^2 - 1}) \qquad (\forall k \ge 1).$$
Comparing leading terms as $k \to \infty$ forces $D = (n-1)^2$ and $c = 1$. Since Step 1 gives $d_i \ge (n-1)^2 = D$ for every $i$, we have $d_i = D$ for all $1 \le i \le s$, so $s = c = 1$. Thus $\mathcal{N}_d$ is geometrically irreducible of dimension $(n-1)^2$.

**Step 3 (Exact smooth locus and geometric integrality of the complete intersection).**
Consider the scheme $X_d := \operatorname{Spec} \overline{R} / (e_2, \dots, e_n)$. Since $\dim(X_d) = (n-1)^2 = n(n-1) - (n-1)$, $X_d$ is a complete intersection in $\mathbb{A}^{n(n-1)}_{\overline{\mathbb{F}}_q}$, hence Cohen–Macaulay (so $\overline{R}/(e_2, \dots, e_n)$ has no embedded primes; in particular, being irreducible, it is reduced if and only if it is smooth at some point).

Compute the differentials $d e_2|_{A_0}, \dots, d e_n|_{A_0}$ at any point $A_0 \in \mathcal{N}_d(\overline{\mathbb{F}}_q)$ on the tangent space $\mathfrak{g}_0 := \{B \in M_n(\overline{\mathbb{F}}_q) : B_{ii} = 0 \text{ for all } i\}$ of $\mathbb{A}^{n(n-1)}_{\overline{\mathbb{F}}_q}$. Since $A_0^n = 0$, the identity
$$(t I_n - A_0) \sum_{k=1}^n t^{n-k} A_0^{k-1} = t^n I_n - A_0^n = t^n I_n = \det(t I_n - A_0) I_n$$
holds in $M_n(\overline{\mathbb{F}}_q)[t]$, so the adjugate matrix is $\operatorname{adj}(t I_n - A_0) = \sum_{k=1}^n t^{n-k} A_0^{k-1}$ in every characteristic. By Jacobi's determinant differentiation formula over $\overline{\mathbb{F}}_q[\varepsilon]/(\varepsilon^2)$,
$$\det(t I_n - (A_0 + \varepsilon B)) = \det(t I_n - A_0) - \varepsilon \operatorname{tr}\!\bigl(\operatorname{adj}(t I_n - A_0) \, B\bigr) = t^n - \varepsilon \sum_{k=1}^n t^{n-k} \operatorname{tr}(A_0^{k-1} B).$$
Comparing coefficients of $t^{n-k}$ yields $d e_k|_{A_0}(B) = (-1)^{k-1} \operatorname{tr}(A_0^{k-1} B)$ for all $2 \le k \le n$ and all $B \in \mathfrak{g}_0$. Under the nondegenerate trace pairing on $M_n(\overline{\mathbb{F}}_q)$, the orthogonal complement $\mathfrak{g}_0^\perp$ is the space $\mathfrak{t}$ of diagonal matrices. Hence a linear combination $\sum_{k=2}^n c_k d e_k|_{A_0}$ vanishes on $\mathfrak{g}_0$ if and only if $M := \sum_{k=2}^n (-1)^{k-1} c_k A_0^{k-1} \in \mathfrak{t}$. However, $A_0$ is nilpotent, so $M = A_0 \sum_{k=2}^n (-1)^{k-1} c_k A_0^{k-2}$ is also nilpotent; a matrix that is simultaneously diagonal and nilpotent is $0$. Therefore $d e_2|_{A_0}, \dots, d e_n|_{A_0}$ are linearly independent on $\mathfrak{g}_0$ (i.e., $A_0$ is a smooth point of $X_d$) if and only if $A_0, A_0^2, \dots, A_0^{n-1}$ are linearly independent — equivalently, if and only if $A_0^{n-1} \neq 0$ (since if $A_0^{n-1} \neq 0$ and $\sum_{k=1}^{n-1} a_k A_0^k = 0$ with smallest nonzero index $k_0$, multiplying by $A_0^{n - 1 - k_0}$ gives $a_{k_0} A_0^{n-1} = 0$, contradiction).

Finally, we exhibit an explicit regular nilpotent matrix $A(d) \in \mathcal{N}_d(\mathbb{F}_q)$ over $\mathbb{F}_q$ (indeed over any field): define the upper Hessenberg matrix $A(d)$ with diagonal $A(d)_{ii} = d_i$ ($1 \le i \le n$), subdiagonal $A(d)_{i+1, i} = 1$ ($1 \le i \le n-1$), first row $A(d)_{1, j} = c_j$ ($2 \le j \le n$), and all other entries $0$. Expanding $\det(t I_n - A(d))$ along the first row gives
$$\det(t I_n - A(d)) = \prod_{i=1}^n (t - d_i) - \sum_{j=2}^n c_j \prod_{i=j+1}^n (t - d_i),$$
since the $(1, j)$ entry of $t I_n - A(d)$ is $-c_j$, the cofactor sign is $(-1)^{1+j}$, and the $(1, j)$-minor is block-triangular with a $(j-1) \times (j-1)$ upper-triangular block of diagonal $-1$ (determinant $(-1)^{j-1}$) and an $(n-j) \times (n-j)$ lower-triangular block of diagonal entries $t - d_{j+1}, \dots, t - d_n$. Because $\sum_{i=1}^n d_i = 0$, the difference $\prod_{i=1}^n (t - d_i) - t^n$ has degree at most $n - 2$, while the monic polynomials $\prod_{i=j+1}^n (t - d_i)$ ($j = 2, \dots, n$) have distinct degrees $n - 2, n - 3, \dots, 0$ and form a basis of $\mathbb{F}_q[t]_{\le n-2}$. Hence there exist unique $c_2, \dots, c_n \in \mathbb{F}_q$ making $\det(t I_n - A(d)) = t^n$, so $A(d) \in \mathcal{N}_d(\mathbb{F}_q)$. Moreover, since $A(d)_{i, j} = 0$ for $i > j + 1$, induction on $k$ gives $(A(d)^k)_{j+k, j} = \prod_{s=0}^{k-1} A(d)_{j+s+1, j+s} = 1$, so $(A(d)^{n-1})_{n, 1} = 1 \neq 0$, proving $A(d)^{n-1} \neq 0$. Thus $X_d$ is generically smooth and Cohen–Macaulay, hence geometrically reduced, and therefore geometrically integral.

**Sharpness at $n = 2$.** A $2 \times 2$ trace-zero matrix $A = \begin{pmatrix} a & b \\ c & -a \end{pmatrix}$ is nilpotent if and only if $e_2(A) = -a^2 - bc = 0 \iff bc = -a^2$. For $a = 0$, $\mathcal{N}_{(0,0)} = \{bc = 0\}$ is the union of two coordinate lines; for $a \neq 0$, $\mathcal{N}_{(a,-a)} = \{bc = -a^2\} \cong \mathbb{G}_m$ is smooth and geometrically irreducible of dimension $1$. $\square$

---

### 3.7 Proof of Corollary B1 (Generic Diagonal and Torus Quotient)

If $\sum_{i=1}^n d_i = 0$ and no proper nonempty subset $S \subsetneq [n]$ has $\sum_{i \in S} d_i = 0$, then every block $C$ of any $\sigma \in \Pi_n(d)$ must equal $[n]$, so $\Pi_n(d) = \{\{[n]\}\}$. By Theorem M1 and Lemma L3(2),
$$N(d) = q^{\binom{n-1}{2}} c_n(q) = q^{\binom{n-1}{2}} (q - 1)^{n-1} J_n(q).$$

For the torus action, the diagonal torus $T(\mathbb{F}_q) = (\mathbb{F}_q^\times)^n$ acts on $\mathcal{N}_d(\mathbb{F}_q)$ by conjugation $(t A t^{-1})_{ij} = (t_i / t_j) A_{ij}$, preserving the diagonal $d$ and nilpotency, with scalar matrices $\mathbb{F}_q^\times \cdot I_n$ acting trivially. For any $A \in \mathcal{N}_d(\mathbb{F}_q)$, let $G(A)$ be the undirected support graph on $[n]$ with edge $\{i, j\}$ ($i \neq j$) if and only if $A_{ij} \neq 0$ or $A_{ji} \neq 0$. Then $t \in \operatorname{Stab}_{T(\mathbb{F}_q)}(A)$ if and only if $t_i = t_j$ for every edge $\{i, j\} \in E(G(A))$, if and only if $t$ is constant on each connected component $C \in \pi_0(G(A))$. On each component $C \in \pi_0(G(A))$, $A$ restricts to an isolated block $A|_{C \times C}$, which must itself be nilpotent and hence satisfy $\sum_{i \in C} d_i = 0$. When $d$ is generic, the only nonempty zero-sum subset of $[n]$ is $[n]$ itself, so $G(A)$ is connected and $\operatorname{Stab}_{T(\mathbb{F}_q)}(A) = \mathbb{F}_q^\times \cdot I_n$. Thus $PT(\mathbb{F}_q) = T(\mathbb{F}_q) / \mathbb{F}_q^\times$ (of order $(q - 1)^{n-1}$) acts freely on $\mathcal{N}_d(\mathbb{F}_q)$, yielding exactly $N(d) / (q - 1)^{n-1} = q^{\binom{n-1}{2}} J_n(q)$ orbits. $\square$

---

### 3.8 Proof of Corollary C1 (Zero-Sum Invariance, Monotonicity, and Total Sum)

1. **Zero-sum subset invariance.** In Theorem M1, $N(d)$ depends on $d$ solely through $\Pi_n(d)$, which is determined by $\mathcal{Z}(d) = \{S \subseteq [n] : \sum_{i \in S} d_i = 0\}$. Permuting coordinates relabels the elements of $\Pi_n(d)$ while preserving block sizes, and scaling $d \mapsto \lambda d$ ($\lambda \in \mathbb{F}_q^\times$) preserves $\mathcal{Z}(d)$ identically; hence both preserve $N(d)$.
2. **Strict monotonicity and extremizers.** For every prime power $q \ge 2$ and every $m \ge 1$, $c_m(q) = \sum_{G \in \mathcal{C}_m} (q - 1)^{|E(G)|} > 0$ (since $q - 1 \ge 1$ and $\mathcal{C}_m$ is nonempty). Hence every term $q^{\binom{n-1}{2} + |\sigma| - 1} \prod_{C \in \sigma} c_{|C|}(q)$ in Theorem M1 is strictly positive. Therefore $\Pi_n(d) \subsetneq \Pi_n(d')$ implies $N(d) < N(d')$. For every trace-zero $d \in \mathbb{F}_q^n$, we have $\{\{[n]\}\} \subseteq \Pi_n(d) \subseteq \Pi_n$:
   - The left inclusion is an equality if and only if $d$ is generic, giving $N(d) \ge q^{\binom{n-1}{2}}(q - 1)^{n-1} J_n(q)$ with equality if and only if $d$ is generic.
   - For $n \ge 2$, the right inclusion is an equality if and only if $\{\{1\}, \dots, \{n\}\} \in \Pi_n(d)$ if and only if $d = 0$, giving $N(d) \le Z_n(q)$ with equality if and only if $d = 0$.
3. **Total sum.** Directly from the definition, $\bigsqcup_{d \in \mathbb{F}_q^n} \{A \in \mathcal{N}_n(\mathbb{F}_q) : \operatorname{diag}(A) = d\} = \mathcal{N}_n(\mathbb{F}_q)$, so $\sum_{d \in \mathbb{F}_q^n} N(d) = |\mathcal{N}_n(\mathbb{F}_q)| = q^{n^2 - n}$ by Lemma L1. (Equivalently, summing the spanning-subgraph formula over $d \in \mathbb{F}_q^n$ gives $q^{\binom{n}{2} - n} \sum_E (q - 1)^{|E|} q^{|\pi_0|} \cdot q^{n - |\pi_0|} = q^{\binom{n}{2}} (1 + (q - 1))^{\binom{n}{2}} = q^{n^2 - n}$.) $\square$

## 4. Credits

The proof above is self-contained except for standard results that it cites (Cayley's formula in Section 3.5, and Krull's height theorem, the Lang–Weil theorem and the Cohen–Macaulay property of complete intersections in Section 3.6), but its algebraic and combinatorial mechanisms build directly on the following credited works (all verified from open-access primary copies except where explicitly marked `[to check]`):

1. **Fine & Herstein (1958) / Gerstenhaber (1961) (`[to check]`):** The unrestricted nilpotent count $|\mathcal{N}_m(\mathbb{F}_q)| = q^{m^2 - m}$ (Lemma L1) is the classical Fine–Herstein theorem (Illinois J. Math. 1958) and Gerstenhaber (Illinois J. Math. 1961); Lemma L1 provides a self-contained Fitting-decomposition derivation.
2. **Hausel, Wong, and Wyss (`arXiv:1807.04057v3`, Proc. LMS 2023, Lemma 5.2.1 proof, pp. 33–34) and Letellier (`arXiv:1408.1433v2`, IMRN 2015, Theorem 3.6):** Hausel–Wong–Wyss record the nilpotent-cone Fourier transform via Letellier's Theorem 3.6, $\mathcal{F}(1_{\mathcal{N}}) = U_{1^n} = q^{\frac{1}{2}\dim \mathcal{O}_{(n)}} \mathrm{St}_n$, whose value on split semisimple elements with multiplicity partition $\lambda$ is $q^{\frac{1}{2}\sum_i \lambda_i(\lambda_i - 1)}$ times $q^{\binom{n}{2}}$, matching our Lemma L2 ($q^{n^2 - n - e(D)}$). Lemma L2 re-derives the diagonal specialization directly by elementary block-unitriangular conjugation without invoking Deligne–Lusztig theory or unipotent characters. Neither paper counts nilpotent matrices with a prescribed diagonal.
3. **Scott and Sokal (`arXiv:0803.1477v2`, Section 4, eq. (4.16), venue `[to check]`):** Records the connected-graph / tree-inversion identity $C_n(v) = v^{n-1} I_n(1 + v)$ (citing Mallows–Riordan, Kreweras, Gessel–Wang, Beissinger) and the Potts partition-function expansion over set partitions; Lemma L3 supplies a self-contained largest-neighbor DFS bijection proving $c_m(X) = (X - 1)^{m-1} J_m(X)$.
4. **Letellier and Rodriguez-Villegas (`arXiv:2611.31602v1`, 23 Nov 2026, pp. 21–22):** In the multiplicative (group) setting for a generic torus character $\theta$ of $T(\mathbb{F}_q) \subset GL_n(\mathbb{F}_q)$, they expand $(\mathrm{St}|_T)^{\otimes(m-1)}(t) = q^{(m-1)N(t)} = \sum_B (q - 1)^{|B|}$ over compatible edge sets $B$ of $K_n^{(m-1)}$ and obtain $\langle \mathrm{St}^{\otimes m}, R_T^{GL_n}(\theta)\rangle = (q - 1)^{1-n} \sum_{B \text{ connected}} (q - 1)^{|B|}$ (where $m = 2$ uses $K_n$). Theorem M1 is the Lie-algebra (additive) transcription of that expansion at $m = 2$, extended beyond generic characters to **arbitrary non-generic prescribed diagonals $d \in \mathbb{F}_q^n$** (where disconnected spanning subgraphs with zero-sum components survive to form the zero-sum set-partition sum $\Pi_n(d)$), together with the consequences A1, A2, B1, and C1.
5. **Setiabrata (`arXiv:2410.16217v2`, 17 Jun 2026; Math. Z. 2026 `[to check]`):** Studies the complex torus Hamiltonian reduction $\mathcal{N}///T = \{x \in \mathcal{N}_{\mathfrak{sl}_n} : \operatorname{diag}(x) = 0\} // T$ as a Nakajima bouquet-quiver variety, without giving finite-field counts or the dimension/irreducibility of the affine fibers $\mathcal{N}_d$ over finite fields.
