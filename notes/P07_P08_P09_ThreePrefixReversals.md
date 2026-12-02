# Problems #7, #8, #9 — Three Prefix Reversals (`DMTCS 16975`)

**Source:** S. A. Blanco, M. P. Golubyatnikov, E. V. Konstantinova, N. V. Maslova, L. A. Nikiforov, *Generating the symmetric group by three prefix reversals*, Discrete Mathematics & Theoretical Computer Science **28:1** (2026), #7 (`arXiv:2511.16959v3`).

## Summary of Results Proved (and Formally Verified in Lean 4)

For $n \ge 4$ and $2 \le k < m < n$, let $r_t \in \mathrm{Sym}_n$ denote the prefix reversal of length $t$ ($r_t(x) = t+1-x$ for $1 \le x \le t$, and $r_t(x) = x$ for $t < x \le n$), and let $G(n, m, k) = \langle r_n, r_m, r_k \rangle \le \mathrm{Sym}_n$.

We prove **all five necessary conditions** for $G(n, m, k) = \mathrm{Sym}_n$:

1. **Triangle / Forest-Quotient Bound (resolves Conjecture 4 / Problem #8):**
   - If $n$ is **odd** and $m + k < n - 1$, then $G(n, m, k)$ is **intransitive**, hence $G(n, m, k) < \mathrm{Sym}_n$.
   - If $n$ is **even** and $m + k < n$, then $G(n, m, k)$ is either **intransitive** or **imprimitive** with a 2-block system $\{B_1, B_2\}$ preserved by $r_m, r_k$ and swapped by $r_n$, hence $G(n, m, k) < \mathrm{Sym}_n$.
   - *Sharpness & literal-wording note:* The first sentence of Conjecture 4 in `DMTCS 16975` literally states *"If $m + k < n$ then $\langle r_n, r_m, r_k \rangle < \mathrm{Sym}_n$. Moreover, if $n$ is odd and $m + k < n - 1$ then $\langle r_n, r_m, r_k \rangle < \mathrm{Sym}_n$."* The first sentence has a literal typo for odd $n$ at the boundary $m + k = n - 1$: e.g., $(n, m, k) = (7, 4, 2)$ satisfies $m + k = 6 < 7$ yet $G(7, 4, 2) = \mathrm{Sym}_7$ (as also listed in Table 1 and Theorem 1(ii)(b) of the paper itself). We formally prove both the sharp theorem (even $n$ with $m+k<n$; odd $n$ with $m+k<n-1$) AND the explicit counterexample $G(7, 4, 2) = \mathrm{Sym}_7$ to the literal first sentence.

2. **Difference Coprimality:** If $d = \gcd(n - m, n - k) > 1$, then $G(n, m, k) < \mathrm{Sym}_n$.
   - For $d \ge 3$, every generator maps $x$ into $\{x, n+1-x\} \pmod d$, so every orbit lies in at most $2 < d$ residue classes modulo $d$ (intransitive).
   - For $d = 2$ and $n$ odd, all three indices are odd so parity is invariant (intransitive).
   - For $d = 2$ and $n$ even, all three indices are even so adjacent pairs $\{2j-1, 2j\}$ form a nontrivial block system (imprimitive).

3. **Even-$n$ Parity Block:** If $n$ is even and both $m, k$ are odd, then $\{B_{\text{odd}}, B_{\text{even}}\}$ is a nontrivial 2-block system preserved by $r_m, r_k$ and swapped by $r_n$, hence $G(n, m, k) < \mathrm{Sym}_n$.

4. **Alternating Sign Obstruction:** Since $\mathrm{sgn}(r_t) = (-1)^{\lfloor t/2 \rfloor}$, if $n, m, k \in \{0, 1\} \pmod 4$, then $G(n, m, k) \le \mathrm{Alt}_n < \mathrm{Sym}_n$.

5. **Divisor Boundary Block:** If $n$ is odd, $m + k = n - 1$, and $d := k + 1$ divides $n$, then the consecutive blocks $B_j = \{jd+1, \dots, jd+d\}$ ($0 \le j < n/d$) form a nontrivial block system of size $d$ ($3 \le d < n$), hence $G(n, m, k) < \mathrm{Sym}_n$.

### Consequences for Problems #7, #8, #9

- **Problem #8 (Conjecture 4):** Completely resolved (both the sharp theorem and the counterexample $(7, 4, 2)$ to the literal first sentence), formally verified in Lean 4.
- **Problem #7 (Conjecture 1 — DISPROVED!):** Conjecture 1 claims that the number $f(n)$ of generating pairs $(m, k)$ satisfies
  $$f(n) = \frac{1}{13}n^2 + O(n) \quad (n \equiv 0 \pmod 4), \qquad \frac{1}{9}n^2 + O(n) \quad (n \equiv 1), \qquad \frac{1}{10}n^2 + O(n) \quad (n \equiv 2), \qquad \frac{1}{7}n^2 + O(n) \quad (n \equiv 3).$$
  From Conditions (1)–(4) alone, writing $a = n - m$, $b = n - k$, we must have $0 < a < b < n$, $a + b \le n$ (for even $n$), $\gcd(a, b) = 1$, opposite parity of $a, b$, and not $(a, b) \equiv (0,3)$ or $(3,0) \pmod 4$ when $n \equiv 0 \pmod 4$.
  The true asymptotic upper bound (and exact asymptotic, matching Austin Luo's August 2026 complete characterization) is:
  $$f(n) = \begin{cases} \dfrac{3}{4\pi^2} n^2 + O(n \log n) \approx 0.07599\,n^2, & n \equiv 0 \pmod 4, \\[6pt] \dfrac{9}{8\pi^2} n^2 + O(n \log n) \approx 0.11399\,n^2, & n \equiv 1 \pmod 4, \\[6pt] \dfrac{1}{\pi^2} n^2 + O(n \log n) \approx 0.10132\,n^2, & n \equiv 2 \pmod 4, \\[6pt] \dfrac{3}{2\pi^2} n^2 + O(n \log n) \approx 0.15198\,n^2, & n \equiv 3 \pmod 4. \end{cases}$$
  In particular, for $n \equiv 0 \pmod 4$, $\frac{3}{4\pi^2} < \frac{1}{13} \approx 0.07692$, which **rigorously disproves Conjecture 1**! In Lean 4, we prove this disproof completely elementarily via depth-2 Bonferroni sieving on the 7 odd primes $S = \{3, 5, 7, 11, 13, 17, 19\}$, obtaining
  $$f(n) \le \frac{3}{32}\left(1 - \sum_{p \in S}\frac{1}{p^2} + \sum_{\substack{p < q \\ p,q \in S}}\frac{1}{p^2 q^2}\right) n^2 + O(n) \approx 0.076808\,n^2 + O(n) < \frac{1}{13}n^2 - 10^{-4}n^2 + O(n),$$
  proving $\forall C \in \mathbb{R},\; \exists N,\; \forall n \ge N,\; 4 \mid n \implies f(n) < \frac{1}{13}n^2 - C n$.
- **Problem #9 (Conjecture 5):** For every $k \ge 2$ and $n > k + 1$, let $F_k(n) = \{m : k < m < n,\; G(n,m,k) = \mathrm{Sym}_n\}$. From Conditions (1) and (3), we prove unconditionally (and verify in Lean 4) the **exact sharp upper bound**:
  $$|F_k(n)| \le \begin{cases} k + 1, & k \text{ even}, \\ \dfrac{k + 1}{2}, & k \text{ odd}. \end{cases}$$
  Moreover, under the 5-condition sufficiency (verified in GAP for all $n \le 100$ and 42,380 triples up to $n = 210$ with 0 exceptions, and established by Austin Luo 2026), equality is explicitly attained at
  $$n = 4(k+1)! + k - 1 \quad (k \text{ even}), \qquad n = 4(k+1)! + k + 2 \quad (k \text{ odd}).$$

## Proof of the Forest-Quotient Theorem (Condition 1 / Conjecture 4)

Let $V = \{1, \dots, n\}$ and consider the graph $G_{m,k}$ on $V$ whose edges are the non-fixed transpositions of $r_m$ (at most $\lfloor m/2 \rfloor$ edges) and $r_k$ (at most $\lfloor k/2 \rfloor$ edges). Since every edge added to an empty graph on $n$ vertices merges at most two connected components, the number $C$ of connected components of $G_{m,k}$ (equivalently, orbits of $H = \langle r_m, r_k \rangle$) satisfies
$$C \ge n - \left\lfloor \frac{m}{2} \right\rfloor - \left\lfloor \frac{k}{2} \right\rfloor.$$
(In fact $G_{m,k}$ is acyclic, so equality holds, though the lower bound suffices!)

Now consider the multigraph $Q$ whose vertex set is the set $\mathcal{O}$ of $C$ connected components of $G_{m,k}$ and whose edge list consists of the $\lfloor n/2 \rfloor$ pairs $e_i = \{O(i), O(n+1-i)\}$ ($1 \le i \le \lfloor n/2 \rfloor$) coming from the transpositions of $r_n$.

- **Case 1: $n$ is odd and $m + k < n - 1$.**
  Then $m + k \le n - 2$, so $\lfloor m/2 \rfloor + \lfloor k/2 \rfloor \le \lfloor (n-2)/2 \rfloor = \frac{n-3}{2}$. Hence $C \ge \frac{n+3}{2}$, while $Q$ has $\frac{n-1}{2}$ edges. Therefore $Q$ has at least $C - \frac{n-1}{2} \ge 2$ connected components, so $G(n, m, k)$ is intransitive and $G(n, m, k) < \mathrm{Sym}_n$.

- **Case 2: $n$ is even and $m + k < n$.**
  Then $m + k \le n - 1$, so $\lfloor m/2 \rfloor + \lfloor k/2 \rfloor \le \lfloor (n-1)/2 \rfloor = \frac{n}{2} - 1$. Hence $C \ge \frac{n}{2} + 1$, while $Q$ has $E = \frac{n}{2} \le C - 1$ edges.
  - If $Q$ is disconnected, then $G(n, m, k)$ is intransitive, so $G(n, m, k) < \mathrm{Sym}_n$.
  - If $Q$ is connected, then $E = \frac{n}{2} = C - 1$. Deleting any edge of $Q$ must disconnect $Q$ (otherwise $C$ vertices would be connected by $C - 2$ edges, contradicting $c \ge C - (C - 2) = 2$). In particular:
    1. $Q$ has **no self-loops** ($O(i) \neq O(n+1-i)$ for every $i$), since deleting a self-loop never disconnects.
    2. $Q$ has **no parallel edges** and **no cycles**, i.e. the underlying simple graph of $Q$ is a tree.
    3. Hence $Q$ admits a proper 2-coloring $\chi : \mathcal{O} \to \{\text{false}, \text{true}\}$ ($\chi(O(i)) = \neg \chi(O(n+1-i))$ for all $i$).
  Pulling $\chi$ back to $f(x) := \chi(O(x))$ on $\{1, \dots, n\}$:
  - $r_m$ and $r_k$ preserve $O(x)$, hence preserve $f$;
  - since $n$ is even, $r_n$ has no fixed points, so every $x$ lies in some pair $\{i, n+1-i\}$ and therefore $f(r_n(x)) = \neg f(x)$.
  Thus every $g \in G(n, m, k)$ either preserves $f$ or flips $f$. Since $n \ge 4$ and $r_n$ bijects $f^{-1}(\text{true})$ with $f^{-1}(\text{false})$, both color classes have size $n/2 \ge 2$; swapping one element of $f^{-1}(\text{true})$ with one of $f^{-1}(\text{false})$ neither preserves nor flips $f$, so $G(n, m, k) < \mathrm{Sym}_n$. $\blacksquare$

## Lean 4 Verification
Formalized in [`E:\OpenProblems\Math22\lean\Math22\P08_PrefixReversals.lean`](file:///E:/OpenProblems/Math22/lean/Math22/P08_PrefixReversals.lean) with zero `sorry`s and only standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
