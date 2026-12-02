# Solution to Problem 4: Transposition Cayley Spectra — Conjecture 1 (`arXiv:2610.14373v1`)

We prove all three parts of **Conjecture 1 (Genus-zero closed formulae)** from `arXiv:2610.14373v1`:

> Let $F$ be a finite simple graph with no isolated vertices, and regard each edge $e = \{a,b\} \in E(F)$ as the transposition $\tau_e = (ab) \in S_{V(F)}$. For $k \ge 0$, let
> $$c_k(F) = \#\bigl\{ (e_1, \dots, e_k) \in E(F)^k : \{e_1, \dots, e_k\} = E(F) \text{ and } \tau_{e_1} \cdots \tau_{e_k} = 1 \bigr\}.$$
> 1. **(Part (iii) — Trees)** For any finite tree $T$ with $e = |E(T)|$ edges, a word $w = (e_1, \dots, e_{2e}) \in E(T)^{2e}$ using every edge of $T$ has product $\tau_{e_1} \cdots \tau_{e_{2e}} = 1$ if and only if every edge of $T$ occurs exactly twice in $w$ and, for every vertex $x \in V(T)$, the subword $w|_x$ formed by the edges incident to $x$ is a non-crossing double-occurrence word.
> 2. **(Part (i) — Stars)** For every $e \ge 1$,
>    $$c_{2e}(K_{1,e}) = \frac{(2e)!}{(e+1)!} = e!\,\mathrm{Cat}_e.$$
> 3. **(Part (ii) — Cycles)** For every $v \ge 3$,
>    $$c_{2(v-1)}(C_v) = v(v-1)^2\,\mathrm{Cat}_{v-2}.$$

All conventions use standard left multiplication in $S_V$: $(\sigma \tau)(x) = \sigma(\tau(x))$. (Because every transposition is an involution, a word has product $1$ iff its reverse has product $1$, so the results are independent of multiplication order.)

---

## Proof of Part (iii) (Trees)

### Definition (Non-crossing double-occurrence word)
A word $u = (a_1, \dots, a_{2m})$ over a finite alphabet $\Sigma$ of size $m$ is a **double-occurrence word** if every letter $a \in \Sigma$ appears exactly twice in $u$, say at indices $i_a < j_a$. It is **non-crossing** if there are no two letters $a, b \in \Sigma$ with $i_a < i_b < j_a < j_b$.

### Direction ($\Leftarrow$): Non-crossing at every vertex implies product $1$
We prove a stronger statement for **any** finite simple graph $G$ (in particular any forest or tree):

**Lemma 1.** *Let $G$ be a finite simple graph with $m = |E(G)|$ edges, and let $w = (e_1, \dots, e_{2m}) \in E(G)^{2m}$ be a double-occurrence word on $E(G)$ such that for every vertex $x \in V(G)$, the incident subword $w|_x$ is non-crossing. Then $\tau_{e_1} \cdots \tau_{e_{2m}} = 1$.*

*Proof.* By induction on $m = |E(G)|$. For $m = 0$, the empty product is $1$.
Suppose $m \ge 1$. For each edge $e \in E(G)$, let $i_e < j_e$ be the two indices where $e$ occurs in $w$. Choose an edge $e = \{a,b\} \in E(G)$ minimizing the span $j_e - i_e$.

We claim that no edge $e' \in E(G) \setminus \{e\}$ incident to $a$ or $b$ occurs at any index $t$ with $i_e < t < j_e$. Indeed, if such an $e'$ occurred at $t \in (i_e, j_e)$ and shared endpoint $a$ (resp. $b$) with $e$, then because $w|_a$ (resp. $w|_b$) is non-crossing, the other occurrence $t'$ of $e'$ would also satisfy $i_e < t' < j_e$. Hence $j_{e'} - i_{e'} < j_e - i_e$, contradicting the minimality of $j_e - i_e$.

Therefore, every edge occurring strictly between indices $i_e$ and $j_e$ is vertex-disjoint from $\{a, b\}$, so its transposition commutes with $\tau_e = (ab)$. Writing $w = w_1 \cdot e \cdot w_2 \cdot e \cdot w_3$, we have $\tau_e \cdot \mathrm{prod}(w_2) \cdot \tau_e = \tau_e^2 \cdot \mathrm{prod}(w_2) = \mathrm{prod}(w_2)$, whence
$$\mathrm{prod}(w) = \mathrm{prod}(w_1 w_2 w_3).$$
Now let $G' = G \setminus \{e\}$ and $w' = w_1 w_2 w_3$. Then $w'$ is a double-occurrence word on $E(G')$ with $|E(G')| = m - 1$, and deleting both occurrences of $e$ preserves the non-crossing property of $w|_x$ for every vertex $x$. By the induction hypothesis, $\mathrm{prod}(w') = 1$, hence $\mathrm{prod}(w) = 1$. $\square$

---

### Direction ($\Rightarrow$): Product $1$ on a tree implies double-occurrence and non-crossing at every vertex

**Lemma 2 (Bridge multiplicity lower bound).** *Let $G$ be a finite simple graph and let $f = \{u, v\} \in E(G)$ be a bridge of $G$ (so $G \setminus \{f\}$ has no path between $u$ and $v$). If $w = (e_1, \dots, e_k) \in E(G)^k$ has $\mathrm{prod}(w) = 1$ and $f$ appears at least once in $w$, then $f$ appears at least twice in $w$.*

*Proof.* Partition $V(G)$ into the set $A$ of vertices reachable from $u$ in $G \setminus \{f\}$ and $B = V(G) \setminus A$ (so $u \in A$, $v \in B$). Every edge $e \in E(G) \setminus \{f\}$ has both endpoints in $A$ or both endpoints in $B$, hence $\tau_e$ preserves both $A$ and $B$.
If $f$ appeared exactly once in $w$, say $w = w_1 \cdot f \cdot w_2$ with $f$ absent from $w_1$ and $w_2$, let $x = \mathrm{prod}(w_2)^{-1}(u) \in A$. Then $\mathrm{prod}(w_2)(x) = u$, $\tau_f(u) = v \in B$, and $\mathrm{prod}(w_1)(v) \in B$, so $\mathrm{prod}(w)(x) \in B$ whereas $x \in A$, contradicting $\mathrm{prod}(w) = 1$. $\square$

**Proof of ($\Rightarrow$).** Let $T$ be a finite tree with $e = |E(T)|$ edges and $w \in E(T)^{2e}$ be a word using every edge of $T$ with $\mathrm{prod}(w) = 1$.
Every edge of $T$ is a bridge, so by Lemma 2 every edge occurs at least twice in $w$. Since $\sum_{f \in E(T)} \mathrm{mult}_w(f) = 2e$, every edge of $T$ occurs **exact twice** in $w$.

We now prove by induction on $e = |E(T)|$ that $w|_x$ is non-crossing for every $x \in V(T)$.
- Base case $e = 0$: vacuously true.
- Inductive step $e \ge 1$: Since $T$ is a finite tree with at least one edge, $T$ has a leaf $u$ with a unique incident edge $f = \{u, x\}$. Write
  $$w = w_1 \cdot f \cdot w_2 \cdot f \cdot w_3$$
  where $f$ does not occur in $w_1, w_2, w_3$. Since $u$ is not incident to any edge of $T' := T \setminus \{f\}$, the permutations $\sigma_i = \mathrm{prod}(w_i)$ ($i = 1, 2, 3$) all fix $u$. Therefore:
  $$u = \mathrm{prod}(w)(u) = \sigma_1(\tau_f(\sigma_2(\tau_f(\sigma_3(u))))) = \sigma_1(\tau_f(\sigma_2(x))).$$
  Since $\sigma_1$ is a bijection fixing $u$, this forces $\tau_f(\sigma_2(x)) = u$, hence
  $$\sigma_2(x) = x.$$
  Consequently, $\tau_f \sigma_2 \tau_f = \sigma_2$ (check on $u, x$, and $z \notin \{u, x\}$: $\sigma_2$ fixes $u$ and $x$, so it commutes with $(ux)$). Thus $w' := w_1 w_2 w_3$ has $\mathrm{prod}(w') = \sigma_1 \sigma_2 \sigma_3 = \mathrm{prod}(w) = 1$.

  Deleting the leaf $u$ and edge $f$ yields a tree $T'$ with $e - 1$ edges, and $w'$ is a double-occurrence word on $E(T')$ with $\mathrm{prod}(w') = 1$. By the induction hypothesis, $w'|_y$ is non-crossing for every vertex $y \in V(T')$.

  It remains to check that $w|_y$ is non-crossing for every $y \in V(T)$:
  - For $y = u$: $w|_u = (f, f)$, which is non-crossing.
  - For $y \notin \{u, x\}$: $w|_y = w'|_y$, which is non-crossing by induction.
  - For $y = x$: $w|_x$ is obtained from the non-crossing word $w'|_x$ by inserting the two occurrences of $f$ right before and right after $w_2$. Thus $w|_x$ is non-crossing if and only if no edge $g \in E(T')$ incident to $x$ occurs exactly once in $w_2$ (and once outside $w_2$).

  Write $w_2 = (h_r, \dots, h_2, h_1)$ and trace the trajectory of $x$ under the suffixes of $w_2$: set $p_0 = x$ and $p_t = \tau_{h_t}(p_{t-1})$ for $1 \le t \le r$, so that $p_r = \sigma_2(x) = x$.
  In $T' \setminus \{x\}$, each edge $g = \{x, y_g\}$ incident to $x$ separates its branch component $C_g \ni y_g$ from $V(T') \setminus C_g$ as a unique bridge.
  Whenever $p_{t_1 - 1} = x$ and $h_{t_1}$ is an edge $g = \{x, y_g\}$ incident to $x$, we get $p_{t_1} = y_g \in C_g$. Since $p_r = x \notin C_g$, there is a least $t_2 \in (t_1, r]$ with $p_{t_2} \notin C_g$. Because $g$ is the unique edge of $T'$ between $C_g$ and $V(T') \setminus C_g$, we must have $h_{t_2} = g$ and $p_{t_2} = x$.
  Since $g$ occurs only twice in the entire word $w$, **both** occurrences of $g$ lie in $w_2$ (at $t_1$ and $t_2$).

  Iterating this partitions the indices $\{1, \dots, r\}$ of $w_2$ into:
  - indices outside all excursion intervals $[t_1^{(q)}, t_2^{(q)}]$, where $p_{t-1} = x$ and $h_t$ is NOT incident to $x$;
  - pairwise disjoint excursion intervals $[t_1^{(q)}, t_2^{(q)}]$ whose endpoints are the two occurrences of an edge $g_q$ incident to $x$.

  Now take **any** edge $g' \in E(T')$ incident to $x$ occurring at some index $t \in \{1, \dots, r\}$ in $w_2$. By the partition above, either $t$ is an endpoint of some excursion $[t_1^{(q)}, t_2^{(q)}]$ (so $g' = g_q$ has both occurrences in $w_2$), or $t$ lies strictly inside some excursion $(t_1^{(q)}, t_2^{(q)})$. In the latter case, $g'$ appears strictly between the two occurrences of $g_q$ in $w'|_x$; since $w'|_x$ is non-crossing, the other occurrence of $g'$ must also lie strictly between $t_1^{(q)}$ and $t_2^{(q)}$, hence also inside $w_2$.

  Therefore every edge of $T'$ incident to $x$ occurs $0$ or $2$ times in $w_2$, so $w|_x$ is non-crossing. This completes the induction and proves Part (iii). $\square$

---

## Proof of Part (i) (Stars)

Let $T = K_{1,e}$ be the star with $e$ edges and center $x$. Every edge of $K_{1,e}$ is incident to $x$, so $w|_x = w$ (and for every leaf $u$, $w|_u = (f, f)$ is automatically non-crossing).
By Part (iii), $c_{2e}(K_{1,e})$ equals the number of non-crossing double-occurrence words of length $2e$ over an $e$-element alphabet $E(K_{1,e})$.
Every non-crossing double-occurrence word uniquely determines:
1. A non-crossing matching of $\{1, \dots, 2e\}$ (the pairs $\{i_a, j_a\}$ for $a \in E(K_{1,e})$), of which there are $\mathrm{Cat}_e = \frac{1}{e+1}\binom{2e}{e}$;
2. A bijection assigning the $e$ distinct edges to the $e$ matched pairs (ordered e.g. by their left endpoints), of which there are $e!$.

Hence
$$c_{2e}(K_{1,e}) = e!\,\mathrm{Cat}_e = \frac{e!}{e+1}\binom{2e}{e} = \frac{(2e)!}{(e+1)!}. \qquad \square$$

---

## Proof of Part (ii) (Cycles)

Let $v \ge 3$ and let $C_v$ be the cycle on vertices $\{0, 1, \dots, v-1\}$ with edges $e_r = \{r, (r+1)\bmod v\}$. Let $W(C_v)$ be the set of words $w = (a_1, \dots, a_{2v-2}) \in E(C_v)^{2v-2}$ using all $v$ edges of $C_v$ with $\mathrm{prod}(w) = 1$, so $c_{2(v-1)}(C_v) = |W(C_v)|$.

### Step 1: Exact multiplicity profile $(1, 1, 2, \dots, 2)$
**Lemma 3.** *Every word $w \in W(C_v)$ has exactly two edges occurring once and $v - 2$ edges occurring twice.*

*Proof.* Set $\pi_0 = 1$ and $\pi_t = \pi_{t-1}\tau_{a_t}$ for $1 \le t \le 2v-2$, so $\pi_{2v-2} = 1$. Let $\mathrm{cyc}(\sigma)$ denote the number of cycles of $\sigma \in S_v$ (including fixed points). Multiplying $\pi_{t-1}$ on the right by a transposition $\tau_{a_t} = (xy)$ changes $\mathrm{cyc}$ by $-1$ if $x, y$ are in distinct cycles of $\pi_{t-1}$ (a **merge** step), and by $+1$ if $x, y$ are in the same cycle of $\pi_{t-1}$ (a **split** step). Since $\mathrm{cyc}(\pi_0) = \mathrm{cyc}(\pi_{2v-2}) = v$, there are exactly $v - 1$ merge steps and $v - 1$ split steps.

Let $M_t \subseteq E(C_v)$ be the set of edges used at merge steps $s \le t$, and let $H_t = (V(C_v), M_t)$. By induction on $t$, every cycle of $\pi_t$ is contained inside a single connected component of $H_t$:
- At $t = 0$, every cycle is a singleton.
- At a split step $t$, the endpoints of $a_t$ lie in the same cycle of $\pi_{t-1}$, hence in the same component of $H_{t-1} = H_t$, and splitting that cycle preserves containment in the same component.
- At a merge step $t$, adding edge $a_t$ merges the components of its endpoints, so the merged cycle lies in the merged component of $H_t$.

In particular, for every step $t \in \{1, \dots, 2v-2\}$ (merge or split), the endpoints of $a_t$ lie in the same connected component of $H_{2v-2}$. Since $w$ uses all edges of the connected graph $C_v$, the graph $H_{2v-2}$ must be connected on $v$ vertices. Because $|M_{2v-2}| \le \#\text{merges} = v - 1$ and any connected graph on $v$ vertices has at least $v - 1$ edges, we must have $|M_{2v-2}| = v - 1$. That is, the $v - 1$ merge steps use **$v - 1$ distinct edges** of $C_v$, omitting a unique edge $e_{\mathrm{no\text{-}merge}} \in E(C_v)$.

Now apply the exact same argument to the reversed word $w^{\mathrm{rev}} = (a_{2v-2}, \dots, a_1) \in W(C_v)$. Its prefix products satisfy $\rho_s = \tau_{a_{2v-2}} \cdots \tau_{a_{2v-1-s}} = \pi_{2v-2-s}$, since reversing the suffix inverts its product and the full word has product $1$. Thus
$$\mathrm{cyc}(\rho_s) - \mathrm{cyc}(\rho_{s-1}) = \mathrm{cyc}(\pi_{2v-2-s}) - \mathrm{cyc}(\pi_{2v-1-s}) = -\bigl(\mathrm{cyc}(\pi_{2v-1-s}) - \mathrm{cyc}(\pi_{2v-2-s})\bigr).$$
Thus step $t = 2v-1-s$ is a **split** in $w$ if and only if step $s$ is a **merge** in $w^{\mathrm{rev}}$. Therefore the $v - 1$ split steps of $w$ also use **$v - 1$ distinct edges** of $C_v$, omitting a unique edge $e_{\mathrm{no\text{-}split}} \in E(C_v)$.

For each $e \in E(C_v)$, its total multiplicity in $w$ is $\mathbf{1}_{e \neq e_{\mathrm{no\text{-}merge}}} + \mathbf{1}_{e \neq e_{\mathrm{no\text{-}split}}}$. Since every edge of $C_v$ occurs at least once in $w$, we cannot have $e_{\mathrm{no\text{-}merge}} = e_{\mathrm{no\text{-}split}}$. Hence those two distinct edges occur once, and the remaining $v - 2$ edges occur twice. $\square$

### Step 2: Reduction to path words producing the endpoint transposition
Double-count pairs $(w, i)$ where $w \in W(C_v)$ and $i \in \{1, \dots, 2v-2\}$ is an index whose letter $a_i$ occurs only once in $w$.
- By Lemma 3, each $w \in W(C_v)$ contributes exactly $2$ such pairs, so the total number of pairs is $2\,c_{2(v-1)}(C_v)$.
- On the other hand, fixing $e_* = a_i$ ($v$ choices) and the index $i$ ($2v-2$ choices), cyclic rotation $w \mapsto (a_i, a_{i+1}, \dots, a_{2v-2}, a_1, \dots, a_{i-1})$ gives a bijection onto words of the form $e_* \cdot u$ with product $1$, where $u$ has length $2v-3$, uses every edge of the path $C_v \setminus \{e_*\}$ at least once (and never uses $e_*$), and satisfies $\mathrm{prod}(u) = \tau_{e_*}$.

Relabeling $C_v \setminus \{e_*\}$ as the standard path $P_v$ on $\{1, \dots, v\}$ with edges $s_r = (r, r+1)$ ($1 \le r \le v-1$) and $e_* = (1, v)$, let $N(v)$ be the number of words $u \in \{s_1, \dots, s_{v-1}\}^{2v-3}$ using every $s_r$ at least once with $\mathrm{prod}(u) = (1, v)$. Then
$$2\,c_{2(v-1)}(C_v) = v \cdot (2v-2) \cdot N(v) \implies c_{2(v-1)}(C_v) = v(v-1)\,N(v).$$

### Step 3: Exact evaluation $N(v) = \binom{2v-4}{v-2} = (v-1)\,\mathrm{Cat}_{v-2}$
For any word $u$ counted by $N(v)$, the word $e_* \cdot u \in W(C_v)$ has $e_*$ occurring once, so by Lemma 3 **exactly one** path edge $s_{a+1}$ ($0 \le a \le v-2$) occurs once in $u$, and the remaining $v-2$ path edges occur twice.

Fix $a \in \{0, 1, \dots, v-2\}$ and set $b = v - 2 - a$. Partition the remaining path edges into the left path $L = \{s_1, \dots, s_a\}$ acting on $A = \{1, \dots, a+1\}$ and the right path $R = \{s_{a+2}, \dots, s_{v-1}\}$ acting on $B = \{a+2, \dots, v\}$. Write
$$u = u_1 \cdot s_{a+1} \cdot u_2$$
where $u_1, u_2 \in (L \cup R)^*$. Since $A \cap B = \varnothing$, every transposition in $L$ commutes with every transposition in $R$. Let $\alpha_1, \alpha_2 \in L^*$ be the $L$-subwords of $u_1, u_2$ and $\beta_1, \beta_2 \in R^*$ be the $R$-subwords of $u_1, u_2$. In $S_v$, we have
$$\mathrm{prod}(u) = \mathrm{prod}(\alpha_1)\,\mathrm{prod}(\beta_1)\,(a+1,\;a+2)\,\mathrm{prod}(\alpha_2)\,\mathrm{prod}(\beta_2).$$

Evaluating on $x \in A$: $\mathrm{prod}(\beta_2)$ fixes $A$, so $\mathrm{prod}(\alpha_2)(x) \in A$. Applying $(a+1, a+2)$ sends $x$ into $B$ iff $\mathrm{prod}(\alpha_2)(x) = a+1$, in which case $\mathrm{prod}(u)(x) = \mathrm{prod}(\beta_1)(a+2) \in B$; otherwise $\mathrm{prod}(u)(x) = \mathrm{prod}(\alpha_1)(\mathrm{prod}(\alpha_2)(x)) \in A$.
Comparing with $(1, v)$ (which maps $1 \mapsto v \in B$ and fixes every $x \in A \setminus \{1\}$) and doing the symmetric check on $B$, we obtain:
$$\mathrm{prod}(u) = (1, v) \iff \begin{cases} \mathrm{prod}(\alpha_1)\,\mathrm{prod}(\alpha_2) = 1, & \mathrm{prod}(\alpha_1)(a+1) = 1, \\ \mathrm{prod}(\beta_1)\,\mathrm{prod}(\beta_2) = 1, & \mathrm{prod}(\beta_1)(a+2) = v. \end{cases}$$

Now analyze $(\alpha_1, \alpha_2)$:
- Every edge $s_r \in L$ separates $\{1, \dots, r\}$ from $\{r+1, \dots, a+1\}$. Since $\mathrm{prod}(\alpha_1)(a+1) = 1$ and $\mathrm{prod}(\alpha_2)(1) = a+1$, each $s_r \in L$ must appear at least once in $\alpha_1$ and at least once in $\alpha_2$.
- Because each $s_r \in L$ appears exactly twice in total across $(\alpha_1, \alpha_2)$, each $s_r \in L$ appears **exactly once** in $\alpha_1$ and **exactly once** in $\alpha_2$.

**Lemma 4 (Unique single-use path word).** *The unique word $\alpha$ of length $a$ using each of $s_1, \dots, s_a$ once such that $\mathrm{prod}(\alpha)(a+1) = 1$ is $\alpha = (s_1, s_2, \dots, s_a)$.*

*Proof.* Induction on $a$. Base case $a = 0$ is trivial. For $a \ge 1$, write $\alpha = (\sigma_1, \dots, \sigma_a)$ and let $j$ be the unique index with $\sigma_j = s_a$. Every $\sigma_t$ with $t > j$ lies in $\{s_1, \dots, s_{a-1}\}$ and thus fixes $a+1$, so $(\sigma_j \cdots \sigma_a)(a+1) = s_a(a+1) = a$. If $j < a$, then the prefix $(\sigma_1, \dots, \sigma_{j-1})$ has length $j - 1 < a - 1$, so it omits at least one edge $s_r \in \{s_1, \dots, s_{a-1}\}$, which disconnects $a$ from $1$ and prevents $(\sigma_1 \cdots \sigma_{j-1})(a) = 1$. Hence $j = a$, i.e. $\sigma_a = s_a$, and $(\sigma_1, \dots, \sigma_{a-1})$ uses $s_1, \dots, s_{a-1}$ once and sends $a \mapsto 1$. By induction, $\alpha = (s_1, \dots, s_a)$. $\square$

By Lemma 4 (and its mirror images for $\alpha_2, \beta_1, \beta_2$):
- $\alpha_1 = (s_1, s_2, \dots, s_a)$ and $\alpha_2 = (s_a, \dots, s_2, s_1)$ are **uniquely** determined (and indeed satisfy $\mathrm{prod}(\alpha_1)\mathrm{prod}(\alpha_2) = 1$);
- $\beta_1 = (s_{v-1}, \dots, s_{a+2})$ and $\beta_2 = (s_{a+2}, \dots, s_{v-1})$ are **uniquely** determined (and satisfy $\mathrm{prod}(\beta_1)\mathrm{prod}(\beta_2) = 1$).

Therefore, for fixed $a \in \{0, \dots, v-2\}$, a valid word $u = u_1 \cdot s_{a+1} \cdot u_2$ is uniquely and freely specified by choosing:
- an interleaving (shuffle) $u_1$ of $\alpha_1$ (length $a$) and $\beta_1$ (length $b = v-2-a$): $\binom{v-2}{a}$ choices;
- an interleaving (shuffle) $u_2$ of $\alpha_2$ (length $a$) and $\beta_2$ (length $b = v-2-a$): $\binom{v-2}{a}$ choices.

Summing over $a = 0, \dots, v-2$ via Vandermonde's identity yields:
$$N(v) = \sum_{a=0}^{v-2} \binom{v-2}{a}^2 = \binom{2(v-2)}{v-2} = (v-1)\,\mathrm{Cat}_{v-2}.$$
Hence
$$c_{2(v-1)}(C_v) = v(v-1)\,N(v) = v(v-1)^2\,\mathrm{Cat}_{v-2}. \qquad \square$$
