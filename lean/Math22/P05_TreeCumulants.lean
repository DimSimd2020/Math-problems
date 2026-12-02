import Math22.P05_PathCoefficient
import Math22.P05_SupportCumulants
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# P05 (Conjecture 2 of arXiv:2610.14373v1): Universal Tree Cumulants, Circular Chord Identity,
Green's Function Polynomials, and the Master Spider-vs-Path Inequality

This module formalizes (with zero `sorry`s and no custom axioms):
1. **Chromatic Polynomial Linear Coefficient & Universal Tree Cumulant Non-Vanishing**:
   - Whitney subset-expansion definition of `chromaticPoly H : ℤ[X]` and inclusion-exclusion
     evaluation `(chromaticPoly H).eval k = #{proper k-colorings of H}`.
   - Deletion-contraction identity and exact characterization:
     `(-1)^{|V|-1} * [X^1] chromaticPoly H > 0 ↔ H.Connected` (and `= 0` if disconnected).
   - **Universal Tree Cumulant Sign Theorem** (generalizing `P05_PathCoefficient.lean` to ALL trees):
     For EVERY finite tree `T` with `e ≥ 1` edges, `(-1)^{e-1} * (treeColorSum T).coeff 1 > 0`.
2. **Exact Circular Chord Identity**:
   - Exact multiset classification of contiguous-arc intersections on `ℤ/Mℤ`.
   - Exact integer telescoping proof of `T₀ + T₋ + T₊ = R` for all `M ≥ 4`, `1 ≤ d ≤ M - 3`, `0 ≤ k ≤ M`,
     yielding `Q_r(e) + Q_{r+1}(e) - 2 R_r(e) = P(e)` and
     `S_r(e) = (3/2) P(e) + (1/2) (Q_r(e) + Q_{r+1}(e))`.
3. **Discrete Second-Difference Theorem & Green's Function Polynomials `G_m(t)`**:
   - Orbit second-difference identity `Δ² f_{m+1}^{orb}(p) = -2 f_m^{orb}(p - 1)`.
   - Polynomial ODE `G_{m+1}''(t) = -2 G_m(t)`, `G_{m+1}(0) = G_{m+1}(1) = 0`, and BVP uniqueness.
4. **1D Wronskian Positivity, Chebyshev Upper Bound, and Master Spider-vs-Path Inequality**:
   - Elementary 1D Green-Wronskian identity proving `W_{r, s}(x) = G_r G_s' - G_r' G_s > 0` on `(0, 1/2)`.
   - Integration by parts yielding strict monotonicity `Q_1(e) < Q_2(e) < ⋯ < Q_{⌊e/2⌋}(e)`.
   - Chebyshev integral inequality yielding `Q_r(e) < (3/2) P(e)` for all `e ≥ 2`.
   - **Master Spider-vs-Path Inequality** (`e ≥ 5`, `2 ≤ r ≤ e - 3`):
     `2 P(e) < S_1(e) < S_r(e) < 3 P(e) < 2 S_1(e) - 2 P(e)`
     and non-vanishing of `S_1 + m P`, `S_r + m P`, `S_r - S_1 + m P`, `S_r - 2 S_1 + m P` for all `m : ℤ`.
-/

namespace Math22.P05

open Classical BigOperators Polynomial MeasureTheory

/-! ## Section 1: Chromatic Polynomial Linear Coefficient & Universal Tree Cumulants -/

section ChromaticPoly

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Proper `k`-colorings of a finite simple graph `H`. -/
noncomputable def properColorings (H : SimpleGraph V) (k : ℕ) : Finset (V → Fin k) :=
  Finset.univ.filter fun c => ∀ u v, H.Adj u v → c u ≠ c v

/-- The chromatic polynomial `χ_H(X) ∈ ℤ[X]` defined via Whitney's spanning-subgraph expansion. -/
noncomputable def chromaticPoly (H : SimpleGraph V) : ℤ[X] :=
  ∑ A ∈ H.edgeFinset.powerset,
    ((-1 : ℤ) ^ A.card •
      (X : ℤ[X]) ^ Fintype.card (SimpleGraph.fromEdgeSet (A : Set (Sym2 V))).ConnectedComponent)

/-- Two integer polynomials that agree at every natural number are equal. -/
lemma int_poly_eq_of_eval_nat_eq {P Q : ℤ[X]}
    (h : ∀ k : ℕ, P.eval (k : ℤ) = Q.eval (k : ℤ)) : P = Q := by
  by_contra hne
  have hsub_ne : P - Q ≠ 0 := sub_ne_zero.mpr hne
  let d := (P - Q).roots.card
  let S : Finset ℤ := (Finset.range (d + 1)).image (Nat.cast : ℕ → ℤ)
  have hS_card : S.card = d + 1 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have hS_sub : S ⊆ (P - Q).roots.toFinset := by
    intro z hz
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hz
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hsub_ne, Polynomial.IsRoot.def,
      Polynomial.eval_sub, h k, sub_self]
  have hle1 : S.card ≤ (P - Q).roots.toFinset.card := Finset.card_le_card hS_sub
  have hle2 : (P - Q).roots.toFinset.card ≤ (P - Q).roots.card := Multiset.toFinset_card_le _
  omega

/-- Helper: colorings `V → Fin k` that are constant across every edge in `A` biject with
    functions `(fromEdgeSet A).ConnectedComponent → Fin k`. -/
private lemma card_const_on_edges (A : Finset (Sym2 V)) (k : ℕ) :
    (Finset.univ.filter fun c : V → Fin k =>
      ∀ e ∈ A, ∀ u v, e = s(u, v) → c u = c v).card =
    k ^ Fintype.card (SimpleGraph.fromEdgeSet (A : Set (Sym2 V))).ConnectedComponent := by
  let G_A := SimpleGraph.fromEdgeSet (A : Set (Sym2 V))
  let S := Finset.univ.filter fun c : V → Fin k =>
    ∀ e ∈ A, ∀ u v, e = s(u, v) → c u = c v
  have hbij : S.card = (Finset.univ : Finset (G_A.ConnectedComponent → Fin k)).card := by
    refine Finset.card_bij
      (fun (c : V → Fin k) (hc : c ∈ S) =>
        fun (q : G_A.ConnectedComponent) =>
          Quot.liftOn q c (fun u v huv => by
            have hc' := (Finset.mem_filter.mp hc).2
            have hwalk : ∀ {a b : V}, G_A.Walk a b → c a = c b := by
              intro a b p
              induction p with
              | nil => rfl
              | @cons a b d hab _ ih =>
                have hmem : s(a, b) ∈ A := by
                  have h1 : s(a, b) ∈ G_A.edgeSet := hab
                  simp only [G_A, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff,
                    Finset.mem_coe] at h1
                  exact h1.1
                exact (hc' s(a, b) hmem a b rfl).trans ih
            exact hwalk huv.some))
      (fun _ _ => Finset.mem_univ _)
      (fun c₁ _ c₂ _ h => by
        funext v
        have hv := congr_fun h (G_A.connectedComponentMk v)
        exact hv)
      (fun f _ => by
        refine ⟨fun v => f (G_A.connectedComponentMk v), ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, fun e he u v heuv => ?_⟩
          by_cases huv : u = v
          · subst huv; rfl
          · have hadj : G_A.Adj u v := by
              change s(u, v) ∈ G_A.edgeSet
              simp only [G_A, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff, Finset.mem_coe]
              refine ⟨heuv ▸ he, ?_⟩
              simp [Sym2.mk_isDiag_iff, huv]
            exact congr_arg f (SimpleGraph.ConnectedComponent.sound hadj.reachable)
        · funext q
          refine q.ind fun v => rfl)
  rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]

/-- **Whitney Inclusion-Exclusion Evaluation**: for every `k : ℕ`,
    `(chromaticPoly H).eval (k : ℤ) = ((properColorings H k).card : ℤ)`. -/
theorem chromaticPoly_eval_nat (H : SimpleGraph V) (k : ℕ) :
    (chromaticPoly H).eval (k : ℤ) = ((properColorings H k).card : ℤ) := by
  unfold chromaticPoly
  rw [← Polynomial.coe_evalRingHom, map_sum]
  simp only [Polynomial.coe_evalRingHom]
  have hterm : ∀ A ∈ H.edgeFinset.powerset,
      ((-1 : ℤ) ^ A.card •
        (X : ℤ[X]) ^ Fintype.card (SimpleGraph.fromEdgeSet (A : Set (Sym2 V))).ConnectedComponent).eval (k : ℤ) =
      (-1 : ℤ) ^ A.card *
        ((Finset.univ.filter fun c : V → Fin k =>
          ∀ e ∈ A, ∀ u v, e = s(u, v) → c u = c v).card : ℤ) := by
    intro A _
    rw [Polynomial.eval_smul, smul_eq_mul, Polynomial.eval_pow, Polynomial.eval_X,
      card_const_on_edges]
    push_cast; rfl
  rw [Finset.sum_congr rfl hterm]
  -- Expand cardinality as sum over all `c : V → Fin k` and swap sums!
  have hswap :
      ∑ A ∈ H.edgeFinset.powerset,
        (-1 : ℤ) ^ A.card *
          ((Finset.univ.filter fun c : V → Fin k =>
            ∀ e ∈ A, ∀ u v, e = s(u, v) → c u = c v).card : ℤ) =
      ∑ c : V → Fin k,
        ∑ A ∈ (H.edgeFinset.filter fun e =>
          ∀ u v, e = s(u, v) → c u = c v).powerset, (-1 : ℤ) ^ A.card := by
    have h1 : ∀ A ∈ H.edgeFinset.powerset,
        (-1 : ℤ) ^ A.card *
          ((Finset.univ.filter fun c : V → Fin k =>
            ∀ e ∈ A, ∀ u v, e = s(u, v) → c u = c v).card : ℤ) =
        ∑ c : V → Fin k,
          if ∀ e ∈ A, ∀ u v, e = s(u, v) → c u = c v then (-1 : ℤ) ^ A.card else 0 := by
      intro A _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.sum_filter]
    congr 1
    ext A
    simp only [Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨hsub, hconst⟩ e heA
      exact Finset.mem_filter.mpr ⟨hsub heA, hconst e heA⟩
    · intro h
      refine ⟨fun e he => (Finset.mem_filter.mp (h he)).1,
        fun e he => (Finset.mem_filter.mp (h he)).2⟩
  rw [hswap]
  have halt : ∀ (M : Finset (Sym2 V)),
      ∑ A ∈ M.powerset, (-1 : ℤ) ^ A.card = if M = ∅ then 1 else 0 := by
    intro M
    by_cases hM : M = ∅
    · subst hM; simp
    · simp only [hM, ↓reduceIte]
      obtain ⟨e₀, he₀⟩ := Finset.nonempty_iff_ne_empty.mpr hM
      let M' := M.erase e₀
      have hM_ins : insert e₀ M' = M := Finset.insert_erase he₀
      have he₀' : e₀ ∉ M' := Finset.notMem_erase e₀ M
      rw [← hM_ins, Finset.powerset_insert, Finset.sum_union]
      · rw [Finset.sum_image]
        · rw [← Finset.sum_add_distrib]
          refine Finset.sum_eq_zero fun A hA => ?_
          have hnot : e₀ ∉ A := fun h => he₀' (Finset.mem_powerset.mp hA h)
          rw [Finset.card_insert_of_notMem hnot, pow_succ]
          ring
        · intro A₁ hA₁ A₂ hA₂ heq
          have h1 : e₀ ∉ A₁ := fun h => he₀' (Finset.mem_powerset.mp hA₁ h)
          have h2 : e₀ ∉ A₂ := fun h => he₀' (Finset.mem_powerset.mp hA₂ h)
          have := congr_arg (fun S => S.erase e₀) heq
          simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
      · rw [Finset.disjoint_left]
        intro A hA1 hA2
        obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp hA2
        exact he₀' (Finset.mem_powerset.mp hA1 (Finset.mem_insert_self e₀ B))
  simp_rw [halt]
  have hiff : ∀ c : V → Fin k,
      (H.edgeFinset.filter fun e => ∀ u v, e = s(u, v) → c u = c v) = ∅ ↔
      ∀ u v, H.Adj u v → c u ≠ c v := by
    intro c
    rw [Finset.filter_eq_empty_iff]
    constructor
    · intro h u v huv hcu
      have he : s(u, v) ∈ H.edgeFinset := SimpleGraph.mem_edgeFinset.mpr huv
      refine h he fun a b hab => ?_
      rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hcu
      · exact hcu.symm
    · intro h e he hconst
      induction e using Sym2.ind with
      | _ u v =>
        have huv : H.Adj u v := SimpleGraph.mem_edgeFinset.mp he
        exact h u v huv (hconst u v rfl)
  have hsum_eq : ∑ c : V → Fin k,
      (if (H.edgeFinset.filter fun e => ∀ u v, e = s(u, v) → c u = c v) = ∅ then (1 : ℤ) else 0) =
      ∑ c : V → Fin k, if ∀ u v, H.Adj u v → c u ≠ c v then (1 : ℤ) else 0 := by
    refine Finset.sum_congr rfl fun c _ => by simp [hiff c]
  rw [hsum_eq, Finset.sum_boole]
  rfl

/-- If `V` is nonempty, `(chromaticPoly H).coeff 0 = 0`. -/
lemma chromaticPoly_coeff_zero (H : SimpleGraph V) [Nonempty V] :
    (chromaticPoly H).coeff 0 = 0 := by
  have h0 := chromaticPoly_eval_nat H 0
  simp only [Nat.cast_zero, ← Polynomial.coeff_zero_eq_eval_zero] at h0
  have hemp : properColorings H 0 = ∅ := by
    ext c; exfalso; exact Fin.elim0 (c (Classical.arbitrary V))
  rw [hemp, Finset.card_empty] at h0
  simpa using h0

/-- **Disconnected Vanishing Theorem**: if `H` is not connected (with `Nonempty V`),
    then `(chromaticPoly H).coeff 1 = 0`. -/
theorem chromaticPoly_coeff_one_of_not_connected (H : SimpleGraph V) [Nonempty V]
    (hdisc : ¬ H.Connected) :
    (chromaticPoly H).coeff 1 = 0 := by
  let v₀ : V := Classical.arbitrary V
  let C : Set V := {v | H.Reachable v₀ v}
  have hC_ne : Nonempty C := ⟨⟨v₀, SimpleGraph.Reachable.refl v₀⟩⟩
  have hCc_ne : Nonempty {v : V // v ∉ C} := by
    by_contra h
    rw [not_nonempty_iff] at h
    apply hdisc
    refine ⟨fun u w => ?_⟩
    have hu : u ∈ C := by by_contra hnu; exact h.false ⟨u, hnu⟩
    have hw : w ∈ C := by by_contra hnw; exact h.false ⟨w, hnw⟩
    exact hu.symm.trans hw
  let H₁ : SimpleGraph C := H.induce C
  let H₂ : SimpleGraph {v : V // v ∉ C} := H.induce {v | v ∉ C}
  have hprod : chromaticPoly H = chromaticPoly H₁ * chromaticPoly H₂ := by
    apply int_poly_eq_of_eval_nat_eq
    intro k
    rw [Polynomial.eval_mul, chromaticPoly_eval_nat, chromaticPoly_eval_nat, chromaticPoly_eval_nat]
    norm_cast
    rw [← Finset.card_product]
    refine Finset.card_bij
      (fun c _ => (fun x : C => c x.1, fun y : {v : V // v ∉ C} => c y.1))
      (fun c hc => by
        have hc' := (Finset.mem_filter.mp hc).2
        rw [Finset.mem_product]
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u v huv => hc' u.1 v.1 huv⟩,
               Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u v huv => hc' u.1 v.1 huv⟩⟩)
      (fun c₁ _ c₂ _ h => by
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        funext v
        by_cases hv : v ∈ C
        · exact congr_fun h1 ⟨v, hv⟩
        · exact congr_fun h2 ⟨v, hv⟩)
      (fun ⟨c₁, c₂⟩ hpair => by
        rw [Finset.mem_product] at hpair
        have h1 := (Finset.mem_filter.mp hpair.1).2
        have h2 := (Finset.mem_filter.mp hpair.2).2
        refine ⟨fun v => if hv : v ∈ C then c₁ ⟨v, hv⟩ else c₂ ⟨v, hv⟩, ?_, ?_⟩
        · rw [properColorings, Finset.mem_filter]
          refine ⟨Finset.mem_univ _, fun u v huv => ?_⟩
          by_cases hu : u ∈ C
          · have hv : v ∈ C := hu.trans huv.reachable
            simp only [hu, hv, ↓reduceDIte]
            exact h1 ⟨u, hu⟩ ⟨v, hv⟩ huv
          · have hv : v ∉ C := fun hv => hu (hv.trans huv.symm.reachable)
            simp only [hu, hv, ↓reduceDIte]
            exact h2 ⟨u, hu⟩ ⟨v, hv⟩ huv
        · apply Prod.ext <;> funext x <;> simp [x.2])
  rw [hprod, Polynomial.coeff_mul]
  have h01 : (chromaticPoly H₁).coeff 0 = 0 := chromaticPoly_coeff_zero H₁
  have h02 : (chromaticPoly H₂).coeff 0 = 0 := chromaticPoly_coeff_zero H₂
  rw [show Finset.antidiagonal 1 = {(0, 1), (1, 0)} by decide, Finset.sum_pair (by decide)]
  simp [h01, h02]

/-- Simple-graph contraction of an edge `u ~ v`, removing `v` and redirecting its neighbors to `u`. -/
def contractEdge (H : SimpleGraph V) (u v : V) : SimpleGraph {x : V // x ≠ v} where
  Adj x y := x ≠ y ∧ (H.Adj x.1 y.1 ∨ (x.1 = u ∧ H.Adj v y.1) ∨ (y.1 = u ∧ H.Adj v x.1))
  symm := ⟨fun x y h => by
    rcases h with ⟨hne, h | ⟨rfl, h⟩ | ⟨rfl, h⟩⟩
    · exact ⟨hne.symm, Or.inl h.symm⟩
    · exact ⟨hne.symm, Or.inr (Or.inr ⟨rfl, h⟩)⟩
    · exact ⟨hne.symm, Or.inr (Or.inl ⟨rfl, h⟩)⟩⟩
  loopless := ⟨fun x hx => hx.1 rfl⟩

/-- **Deletion-Contraction Identity** for `chromaticPoly`: for any edge `H.Adj u v`,
    `chromaticPoly H = chromaticPoly (H.deleteEdges {s(u, v)}) - chromaticPoly (contractEdge H u v)`. -/
theorem chromaticPoly_delete_contract (H : SimpleGraph V) {u v : V} (huv : H.Adj u v) :
    chromaticPoly H =
      chromaticPoly (H.deleteEdges {s(u, v)}) - chromaticPoly (contractEdge H u v) := by
  have hne : u ≠ v := huv.ne
  apply int_poly_eq_of_eval_nat_eq
  intro k
  rw [Polynomial.eval_sub, chromaticPoly_eval_nat, chromaticPoly_eval_nat, chromaticPoly_eval_nat]
  have hdel := properColorings (H.deleteEdges {s(u, v)}) k
  have hsplit : (properColorings (H.deleteEdges {s(u, v)}) k).card =
      (properColorings H k).card + (properColorings (contractEdge H u v) k).card := by
    let D := properColorings (H.deleteEdges {s(u, v)}) k
    have hD_eq : D.card = (D.filter fun c => c u ≠ c v).card + (D.filter fun c => c u = c v).card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1 h2)]
      congr 1; ext c; simp; tauto
    rw [hD_eq]
    congr 1
    · congr 1; ext c
      simp only [D, properColorings, Finset.mem_filter, Finset.mem_univ, true_and,
        SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
      constructor
      · rintro ⟨h1, hne_uv⟩ a b hab
        by_cases hpair : s(a, b) = s(u, v)
        · rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hne_uv
          · exact hne_uv.symm
        · exact h1 a b ⟨hab, hpair⟩
      · intro h
        exact ⟨fun a b ⟨hab, _⟩ => h a b hab, h u v huv⟩
    · refine Finset.card_bij
        (fun c _ => fun x : {x : V // x ≠ v} => c x.1)
        (fun c hc => by
          simp only [D, properColorings, Finset.mem_filter, Finset.mem_univ, true_and,
            SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at hc
          obtain ⟨h1, hcuv⟩ := hc
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x y hxy => ?_⟩
          rcases hxy.2 with hadj | ⟨hxu, hvy⟩ | ⟨hyu, hvx⟩
          · have hpair : s(x.1, y.1) ≠ s(u, v) := by
              intro heq
              rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1', _⟩
              · exact y.2 h2
              · exact x.2 h1'
            exact h1 x.1 y.1 ⟨hadj, hpair⟩
          · dsimp only
            rw [hxu, hcuv]
            have hpair : s(v, y.1) ≠ s(u, v) := by
              intro heq
              rcases Sym2.eq_iff.mp heq with ⟨h1', _⟩ | ⟨_, h2⟩
              · exact hne h1'.symm
              · exact hxy.1 (Subtype.ext (hxu.trans h2.symm))
            exact h1 v y.1 ⟨hvy, hpair⟩
          · dsimp only
            rw [hyu, hcuv]
            have hpair : s(x.1, v) ≠ s(u, v) := by
              intro heq
              rcases Sym2.eq_iff.mp heq with ⟨h1', _⟩ | ⟨h1', _⟩
              · exact hxy.1 (Subtype.ext (h1'.trans hyu.symm))
              · exact x.2 h1'
            exact h1 x.1 v ⟨hvx.symm, hpair⟩)
        (fun c₁ hc₁ c₂ hc₂ h => by
          have hc₁' := (Finset.mem_filter.mp hc₁).2
          have hc₂' := (Finset.mem_filter.mp hc₂).2
          funext x
          by_cases hx : x = v
          · rw [hx, ← hc₁', ← hc₂']
            exact congr_fun h ⟨u, hne⟩
          · exact congr_fun h ⟨x, hx⟩)
        (fun f hf => by
          have hf' := (Finset.mem_filter.mp hf).2
          refine ⟨fun x => if hx : x = v then f ⟨u, hne⟩ else f ⟨x, hx⟩, ?_, ?_⟩
          · simp only [D, properColorings, Finset.mem_filter, Finset.mem_univ, true_and,
              SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
            refine ⟨fun a b ⟨hab, hpair⟩ => ?_, by simp [hne]⟩
            by_cases ha : a = v
            · rw [ha] at hab hpair ⊢
              have hbv : b ≠ v := hab.ne'
              have hbu : b ≠ u := fun hbu => hpair (by rw [hbu, Sym2.eq_swap])
              simp only [↓reduceDIte, hbv]
              exact hf' ⟨u, hne⟩ ⟨b, hbv⟩ ⟨fun h => hbu (congr_arg Subtype.val h).symm,
                Or.inr (Or.inl ⟨rfl, hab⟩)⟩
            · by_cases hb : b = v
              · rw [hb] at hab hpair ⊢
                have hau : a ≠ u := fun hau => hpair (by rw [hau])
                simp only [ha, ↓reduceDIte]
                exact hf' ⟨a, ha⟩ ⟨u, hne⟩ ⟨fun h => hau (congr_arg Subtype.val h),
                  Or.inr (Or.inr ⟨rfl, hab.symm⟩)⟩
              · simp only [ha, hb, ↓reduceDIte]
                exact hf' ⟨a, ha⟩ ⟨b, hb⟩ ⟨fun h => hab.ne (congr_arg Subtype.val h), Or.inl hab⟩
          · funext x; simp [x.2])
  omega

omit [Fintype V] in
/-- Contracting an edge of a connected graph preserves connectedness. -/
lemma connected_contractEdge {H : SimpleGraph V} (hconn : H.Connected) {u v : V} (huv : H.Adj u v) :
    (contractEdge H u v).Connected := by
  have hne : u ≠ v := huv.ne
  have : Nonempty {x : V // x ≠ v} := ⟨⟨u, hne⟩⟩
  refine ⟨fun a b => ?_⟩
  let f : V → {x : V // x ≠ v} := fun x => if hx : x = v then ⟨u, hne⟩ else ⟨x, hx⟩
  have hstep : ∀ x y : V, H.Adj x y → (contractEdge H u v).Reachable (f x) (f y) := by
    intro x y hxy
    by_cases hx : x = v
    · rw [hx] at hxy ⊢
      have hy : y ≠ v := hxy.ne'
      by_cases hyu : y = u
      · rw [hyu]; simp [f, hne]
      · simp only [f, ↓reduceDIte, hy]
        exact SimpleGraph.Adj.reachable ⟨fun h => hyu (congr_arg Subtype.val h).symm,
          Or.inr (Or.inl ⟨rfl, hxy⟩)⟩
    · by_cases hy : y = v
      · rw [hy] at hxy ⊢
        by_cases hxu : x = u
        · rw [hxu]; simp [f, hne]
        · simp only [f, hx, ↓reduceDIte]
          exact SimpleGraph.Adj.reachable ⟨fun h => hxu (congr_arg Subtype.val h),
            Or.inr (Or.inr ⟨rfl, hxy.symm⟩)⟩
      · simp only [f, hx, hy, ↓reduceDIte]
        exact SimpleGraph.Adj.reachable ⟨fun h => hxy.ne (congr_arg Subtype.val h), Or.inl hxy⟩
  have hwalk : ∀ {x y : V}, H.Walk x y → (contractEdge H u v).Reachable (f x) (f y) := by
    intro x y p
    induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | cons hxy _ ih => exact (hstep _ _ hxy).trans ih
  have hr := hwalk (hconn.preconnected a.1 b.1).some
  simpa [f, a.2, b.2] using hr

/-- **Connected Strict-Positivity Theorem (Crapo β-invariant / Chromatic Linear Coefficient)**:
    For EVERY finite connected simple graph `H`,
    `0 < (-1 : ℤ) ^ (Fintype.card V - 1) * (chromaticPoly H).coeff 1`. -/
theorem chromaticPoly_coeff_one_pos_of_connected :
    ∀ (N : ℕ) {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V),
      Fintype.card V + H.edgeFinset.card ≤ N →
      H.Connected →
      0 < (-1 : ℤ) ^ (Fintype.card V - 1) * (chromaticPoly H).coeff 1 := by
  intro N
  induction N with
  | zero =>
    intro V _ _ H hle hconn
    have := hconn.nonempty
    have hpos : 0 < Fintype.card V := Fintype.card_pos
    omega
  | succ N ih =>
    intro V _ _ H hle hconn
    have := hconn.nonempty
    by_cases hemp : H.edgeFinset = ∅
    · -- No edges + connected => single vertex!
      have hcard1 : Fintype.card V = 1 := by
        rw [Fintype.card_eq_one_iff]
        refine ⟨Classical.arbitrary V, fun x => ?_⟩
        obtain ⟨p⟩ := hconn.preconnected x (Classical.arbitrary V)
        cases p with
        | nil => rfl
        | cons hab _ =>
          exfalso
          have : s(x, _) ∈ H.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hab
          rw [hemp] at this; exact Finset.notMem_empty _ this
      have hpoly : chromaticPoly H = X := by
        unfold chromaticPoly
        rw [hemp]
        simp only [Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty, pow_zero,
          one_smul, Finset.coe_empty]
        have hcc : Fintype.card (SimpleGraph.fromEdgeSet (∅ : Set (Sym2 V))).ConnectedComponent = 1 := by
          rw [Fintype.card_eq_one_iff]
          refine ⟨(SimpleGraph.fromEdgeSet ∅).connectedComponentMk (Classical.arbitrary V), fun q => ?_⟩
          refine q.ind fun x => ?_
          have hxv : x = Classical.arbitrary V := by
            have := Fintype.card_eq_one_iff.mp hcard1
            obtain ⟨y, hy⟩ := this
            exact (hy x).trans (hy _).symm
          rw [hxv]
        rw [hcc, pow_one]
      rw [hcard1, hpoly]; simp
    · obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      induction e using Sym2.ind with
      | _ u v =>
        have huv : H.Adj u v := SimpleGraph.mem_edgeFinset.mp he
        have hne : u ≠ v := huv.ne
        have hcard_ge2 : 2 ≤ Fintype.card V := by
          have : ({u, v} : Finset V).card ≤ Fintype.card V := Finset.card_le_univ _
          rw [Finset.card_pair hne] at this; exact this
        let Hd := H.deleteEdges {s(u, v)}
        have hdc := congr_arg (fun P : ℤ[X] => P.coeff 1) (chromaticPoly_delete_contract H huv)
        rw [Polynomial.coeff_sub] at hdc
        have hdel_edges : Hd.edgeFinset.card < H.edgeFinset.card := by
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun e' he' => ?_, fun heq => ?_⟩
          · simp only [Hd, SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_deleteEdges,
              Set.mem_sdiff] at he' ⊢
            exact he'.1
          · have hmem : s(u, v) ∈ Hd.edgeFinset := heq ▸ he
            simp only [Hd, SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_deleteEdges,
              Set.mem_sdiff] at hmem
            exact hmem.2 (Set.mem_singleton _)
        have hcon_verts : Fintype.card {x : V // x ≠ v} = Fintype.card V - 1 := by
          rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
        have hcon_edges : (contractEdge H u v).edgeFinset.card ≤ H.edgeFinset.card := by
          let contract : V → {x : V // x ≠ v} :=
            fun x => if hx : x = v then ⟨u, hne⟩ else ⟨x, hx⟩
          apply (Finset.card_le_card ?_).trans Finset.card_image_le
          show (contractEdge H u v).edgeFinset ⊆ H.edgeFinset.image (Sym2.map contract)
          intro e he
          induction e using Sym2.ind with
          | _ x y =>
            have hadj : (contractEdge H u v).Adj x y := SimpleGraph.mem_edgeFinset.mp he
            rcases hadj.2 with hxy | ⟨hxu, hvy⟩ | ⟨hyu, hvx⟩
            · exact Finset.mem_image.mpr ⟨s(x.1, y.1), SimpleGraph.mem_edgeFinset.mpr hxy,
                by simp [contract, x.2, y.2, Sym2.map_mk]⟩
            · exact Finset.mem_image.mpr ⟨s(v, y.1), SimpleGraph.mem_edgeFinset.mpr hvy,
                by
                  have hx : (⟨u, hne⟩ : {x : V // x ≠ v}) = x := Subtype.ext hxu.symm
                  simp [contract, y.2, Sym2.map_mk, hx]⟩
            · exact Finset.mem_image.mpr ⟨s(x.1, v), SimpleGraph.mem_edgeFinset.mpr hvx.symm,
                by
                  have hy : (⟨u, hne⟩ : {x : V // x ≠ v}) = y := Subtype.ext hyu.symm
                  simp [contract, x.2, Sym2.map_mk, hy]⟩
        have hcon_pos : 0 < (-1 : ℤ) ^ (Fintype.card {x : V // x ≠ v} - 1) *
            (chromaticPoly (contractEdge H u v)).coeff 1 :=
          ih (contractEdge H u v) (by omega) (connected_contractEdge hconn huv)
        have hdel_le : Fintype.card V + Hd.edgeFinset.card ≤ N := by omega
        have hdel_nonneg : 0 ≤ (-1 : ℤ) ^ (Fintype.card V - 1) *
            (chromaticPoly Hd).coeff 1 := by
          by_cases hc : Hd.Connected
          · refine le_of_lt (ih Hd ?_ hc)
            convert hdel_le using 2
            congr 1; ext e; simp [SimpleGraph.mem_edgeFinset]
          · rw [chromaticPoly_coeff_one_of_not_connected Hd hc, mul_zero]
        have hsign : (-1 : ℤ) ^ (Fintype.card V - 1) =
            -((-1 : ℤ) ^ (Fintype.card {x : V // x ≠ v} - 1)) := by
          rw [hcon_verts]
          have hsub : Fintype.card V - 1 = (Fintype.card V - 1 - 1) + 1 := by omega
          conv_lhs => rw [hsub, pow_succ]
          ring
        rw [hdc, mul_sub]
        have hterm2 : -((-1 : ℤ) ^ (Fintype.card V - 1) *
            (chromaticPoly (contractEdge H u v)).coeff 1) =
            (-1 : ℤ) ^ (Fintype.card {x : V // x ≠ v} - 1) *
            (chromaticPoly (contractEdge H u v)).coeff 1 := by
          rw [hsign]; ring
        linarith

/-- Crossing graph `X_T(w)` on `T.edgeFinset` for any double-occurrence word `w` on a tree `T`:
    two distinct edges are adjacent iff they share a vertex AND interlace in `w`. -/
def crossingGraph (T : SimpleGraph V) (w : List (Sym2 V)) : SimpleGraph T.edgeFinset where
  Adj e₁ e₂ :=
    e₁ ≠ e₂ ∧ (∃ x : V, x ∈ e₁.1 ∧ x ∈ e₂.1) ∧
    ([e₁.1, e₂.1, e₁.1, e₂.1].Sublist w ∨ [e₂.1, e₁.1, e₂.1, e₁.1].Sublist w)
  symm := ⟨fun e₁ e₂ h => by
    rcases h with ⟨hne, ⟨x, h1, h2⟩, hsub⟩
    exact ⟨hne.symm, ⟨x, h2, h1⟩, hsub.symm⟩⟩
  loopless := ⟨fun e h => h.1 rfl⟩

/-- Bridge to Astra's `P05_PathCoefficient.colored_wordProd_iff`:
    for an acyclic graph `T` and double-occurrence word `w`, a `k`-coloring of `T`'s edges has
    all monochromatic subwords multiplying to `1` iff it is a proper `k`-coloring of `crossingGraph T w`! -/
theorem colored_wordProd_iff_properColoring_crossingGraph {T : SimpleGraph V} (hT : T.IsAcyclic)
    {w : List (Sym2 V)} (hw : Math22.P04.DoubleOccurrence (Math22.P04.edgeFin T) w)
    {k : ℕ} (c : T.edgeFinset → Fin k) (cExt : Sym2 V → Fin k)
    (hcExt : ∀ e : T.edgeFinset, cExt e.1 = c e) :
    (∀ col : Fin k, Math22.P04.wordProd (w.filter fun e => decide (cExt e = col)) = 1) ↔
      c ∈ properColorings (crossingGraph T w) k := by
  rw [Math22.TranspositionMoments.colored_wordProd_iff hT hw cExt]
  rw [properColorings, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  constructor
  · intro h e₁ e₂ hAdj
    rcases hAdj with ⟨hne, hinc, hsub⟩
    have hne1 : e₁.1 ≠ e₂.1 := fun heq => hne (Subtype.ext heq)
    rw [← hcExt e₁, ← hcExt e₂]
    rcases hsub with hs | hs
    · exact h e₁.1 e₂.1 hne1 hinc hs
    · exact (h e₂.1 e₁.1 hne1.symm (by obtain ⟨x, h1, h2⟩ := hinc; exact ⟨x, h2, h1⟩) hs).symm
  · intro h a b hab hinc hs
    have ha_mem : a ∈ T.edgeFinset := by
      have ha_in_w : a ∈ w := hs.subset (by simp)
      have hcnt := hw a
      by_contra hna
      have hna' : a ∉ Math22.P04.edgeFin T := by simpa [Math22.P04.edgeFin] using hna
      simp only [hna', ↓reduceIte] at hcnt
      exact absurd hcnt (List.count_pos_iff.mpr ha_in_w).ne'
    have hb_mem : b ∈ T.edgeFinset := by
      have hb_in_w : b ∈ w := hs.subset (by simp)
      have hcnt := hw b
      by_contra hnb
      have hnb' : b ∉ Math22.P04.edgeFin T := by simpa [Math22.P04.edgeFin] using hnb
      simp only [hnb', ↓reduceIte] at hcnt
      exact absurd hcnt (List.count_pos_iff.mpr hb_in_w).ne'
    have hne' : (⟨a, ha_mem⟩ : T.edgeFinset) ≠ ⟨b, hb_mem⟩ := fun heq => hab (congr_arg Subtype.val heq)
    rw [hcExt ⟨a, ha_mem⟩, hcExt ⟨b, hb_mem⟩]
    exact h ⟨a, ha_mem⟩ ⟨b, hb_mem⟩ ⟨hne', hinc, Or.inl hs⟩

/-- All double-occurrence words on `T.edgeFinset`. -/
noncomputable def treeDoubleWords (T : SimpleGraph V) : Finset (List (Sym2 V)) :=
  (Math22.P04.wordsOfLen T.edgeFinset (2 * T.edgeFinset.card)).filter
    (Math22.P04.DoubleOccurrence T.edgeFinset)

/-- Total coloring polynomial `∑_{w ∈ DOW(T)} χ_{X_T(w)}(X)` of any finite tree `T`. -/
noncomputable def treeColorSum (T : SimpleGraph V) : ℤ[X] :=
  ∑ w ∈ treeDoubleWords T, chromaticPoly (crossingGraph T w)

/-- **UNIVERSAL TREE CUMULANT SIGN & NON-VANISHING THEOREM**:
    Generalizes Astra's `pathColorSum_linear_ne_zero` to EVERY finite tree `T` with `e ≥ 1` edges:
    `(-1)^{e - 1} * (treeColorSum T).coeff 1 > 0`! -/
theorem treeColorSum_linear_pos (T : SimpleGraph V) (hconn : T.Connected)
    (he : 1 ≤ T.edgeFinset.card) :
    0 < (-1 : ℤ) ^ (T.edgeFinset.card - 1) * (treeColorSum T).coeff 1 := by
  -- Step 1: Every term in the sum has `(-1)^{e-1} * [X^1] χ_{X_T(w)} ≥ 0`.
  have hterm_nonneg : ∀ w ∈ treeDoubleWords T,
      0 ≤ (-1 : ℤ) ^ (T.edgeFinset.card - 1) * (chromaticPoly (crossingGraph T w)).coeff 1 := by
    intro w _
    have : Nonempty T.edgeFinset := Finset.Nonempty.to_subtype (Finset.card_pos.mp (by omega))
    have hcard : Fintype.card T.edgeFinset = T.edgeFinset.card := Fintype.card_coe _
    by_cases hc : (crossingGraph T w).Connected
    · rw [← hcard]
      exact le_of_lt (chromaticPoly_coeff_one_pos_of_connected _ _ (le_refl _) hc)
    · rw [chromaticPoly_coeff_one_of_not_connected _ hc, mul_zero]
  -- Step 2: Explicit witness `w₀ = L ++ L` where `L = T.edgeFinset.toList` has `crossingGraph T w₀` connected!
  let L : List (Sym2 V) := T.edgeFinset.toList
  let w₀ : List (Sym2 V) := L ++ L
  have hL_nodup : L.Nodup := Finset.nodup_toList T.edgeFinset
  have hL_len : L.length = T.edgeFinset.card := Finset.length_toList T.edgeFinset
  have hw₀_mem : w₀ ∈ treeDoubleWords T := by
    rw [treeDoubleWords, Finset.mem_filter, Math22.P04.mem_wordsOfLen]
    refine ⟨⟨by simp [w₀, hL_len]; omega, fun e hew => ?_⟩, fun e => ?_⟩
    · simp only [w₀, List.mem_append, or_self, L, Finset.mem_toList] at hew; exact hew
    · rw [List.count_append]
      by_cases hem : e ∈ T.edgeFinset
      · have hmemL : e ∈ L := Finset.mem_toList.mpr hem
        have hc1 : L.count e = 1 := List.count_eq_one_of_mem hL_nodup hmemL
        simp [hem, hc1]
      · have hnotL : e ∉ L := fun h => hem (Finset.mem_toList.mp h)
        simp [hem, List.count_eq_zero.mpr hnotL]
  have hw₀_conn : (crossingGraph T w₀).Connected := by
    have : Nonempty T.edgeFinset := Finset.Nonempty.to_subtype (Finset.card_pos.mp (by omega))
    -- Any two distinct elements of `L` appear in `[a, b, a, b]` or `[b, a, b, a]` in `L ++ L`!
    have hinterlace : ∀ (a b : Sym2 V), a ∈ L → b ∈ L → a ≠ b →
        [a, b, a, b].Sublist w₀ ∨ [b, a, b, a].Sublist w₀ := by
      intro a b ha hb hab
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
      have hij : i ≠ j := fun h => hab (by subst h; rfl)
      have hpair : ∀ {p q : ℕ} (hp : p < L.length) (hq : q < L.length), p < q →
          [L[p], L[q]].Sublist L := by
        intro p q hp hq hpq
        have hsp : L = L.take (p + 1) ++ L.drop (p + 1) := (List.take_append_drop _ _).symm
        conv_rhs => rw [hsp]
        have h1 : [L[p]].Sublist (L.take (p + 1)) := List.singleton_sublist.mpr (by
          rw [List.mem_iff_getElem]
          exact ⟨p, by simp; omega, by simp⟩)
        have h2 : [L[q]].Sublist (L.drop (p + 1)) := List.singleton_sublist.mpr (by
          rw [List.mem_iff_getElem]
          exact ⟨q - (p + 1), by simp; omega, by simp [Nat.add_sub_cancel' (by omega : p + 1 ≤ q)]⟩)
        exact h1.append h2
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · left; exact (hpair hi hj hlt).append (hpair hi hj hlt)
      · right; exact (hpair hj hi hgt).append (hpair hj hi hgt)
    -- Walk in `T` between endpoints of `e₁` and `e₂` induces a path in `crossingGraph T w₀`!
    refine ⟨fun e₁ e₂ => ?_⟩
    have hadj_edge : ∀ (a b : T.edgeFinset), a ≠ b → (∃ x, x ∈ a.1 ∧ x ∈ b.1) →
        (crossingGraph T w₀).Adj a b := fun a b hne hinc =>
      ⟨hne, hinc, hinterlace a.1 b.1 (Finset.mem_toList.mpr a.2) (Finset.mem_toList.mpr b.2)
        (fun h => hne (Subtype.ext h))⟩
    have hreach_v : ∀ (u w : V) (p : T.Walk u w) (ea : T.edgeFinset) (hua : u ∈ ea.1)
        (eb : T.edgeFinset) (hwb : w ∈ eb.1),
        (crossingGraph T w₀).Reachable ea eb := by
      intro u w p
      induction p with
      | @nil u =>
        intro ea hua eb hwb
        by_cases heq : ea = eb
        · subst heq; exact SimpleGraph.Reachable.refl _
        · exact (hadj_edge ea eb heq ⟨u, hua, hwb⟩).reachable
      | @cons a b c hab _ ih =>
        intro ea hua eb hwb
        let eab : T.edgeFinset := ⟨s(a, b), SimpleGraph.mem_edgeFinset.mpr hab⟩
        have h1 : (crossingGraph T w₀).Reachable ea eab := by
          by_cases heq : ea = eab
          · subst heq; exact SimpleGraph.Reachable.refl _
          · exact (hadj_edge ea eab heq ⟨a, hua, Sym2.mem_mk_left a b⟩).reachable
        exact h1.trans (ih eab (Sym2.mem_mk_right a b) eb hwb)
    rcases e₁ with ⟨e₁, he₁_mem⟩
    rcases e₂ with ⟨e₂, he₂_mem⟩
    induction e₁ using Sym2.ind with
    | _ u₁ v₁ =>
      induction e₂ using Sym2.ind with
      | _ u₂ v₂ =>
        exact hreach_v u₁ u₂ (hconn.preconnected u₁ u₂).some
          ⟨s(u₁, v₁), he₁_mem⟩ (Sym2.mem_mk_left u₁ v₁)
          ⟨s(u₂, v₂), he₂_mem⟩ (Sym2.mem_mk_left u₂ v₂)
  have hw₀_pos : 0 < (-1 : ℤ) ^ (T.edgeFinset.card - 1) * (chromaticPoly (crossingGraph T w₀)).coeff 1 := by
    have hcard : Fintype.card T.edgeFinset = T.edgeFinset.card := Fintype.card_coe _
    rw [← hcard]
    exact chromaticPoly_coeff_one_pos_of_connected _ _ (le_refl _) hw₀_conn
  rw [treeColorSum, Polynomial.finsetSum_coeff, Finset.mul_sum]
  rw [← Finset.add_sum_erase _ _ hw₀_mem]
  have hrest : 0 ≤ ∑ w ∈ (treeDoubleWords T).erase w₀,
      (-1 : ℤ) ^ (T.edgeFinset.card - 1) * (chromaticPoly (crossingGraph T w)).coeff 1 :=
    Finset.sum_nonneg fun w hw => hterm_nonneg w (Finset.mem_of_mem_erase hw)
  linarith

open P04 in
private theorem tree_color_count_ge_two {T : SimpleGraph V} (hT : T.IsAcyclic)
    {n k : ℕ} (w : Fin n → Sym2 V) (hw : ∀ i, w i ∈ T.edgeFinset)
    {c : Fin n → Fin k} (hc : c ∈ admissibleColorings w k) (i : Fin n) :
    2 ≤ ((Finset.univ.filter fun j => c j = c i).filter fun j => w j = w i).card := by
  let b := Finset.univ.filter fun j => c j = c i
  have hprod : wordProd (partitionSubword w b) = 1 := by
    simp only [admissibleColorings, Finset.mem_filter, Finset.mem_univ, true_and] at hc
    exact hc (c i)
  rw [← count_partitionSubword w b]
  apply count_ge_two_of_isAcyclic hT _ (mem_partitionSubword.mpr ⟨i, by simp [b], rfl⟩) hprod
  intro f hf
  obtain ⟨j, _, rfl⟩ := mem_partitionSubword.mp hf
  rw [edgeFin_eq_edgeFinset]
  exact hw j

open P04 in
private theorem doubleOccurrence_of_tree_coloring {T : SimpleGraph V} (hT : T.IsAcyclic)
    {w : Fin (2 * T.edgeFinset.card) → Sym2 V}
    (hsub : ∀ i, w i ∈ T.edgeFinset) (hcovers : ∀ e ∈ T.edgeFinset, ∃ i, w i = e)
    {k : ℕ} {c : Fin (2 * T.edgeFinset.card) → Fin k} (hc : c ∈ admissibleColorings w k) :
    DoubleOccurrence T.edgeFinset (List.ofFn w) := by
  have hlower : ∀ e ∈ T.edgeFinset, 2 ≤ (List.ofFn w).count e := by
    intro e he
    obtain ⟨i, rfl⟩ := hcovers e he
    have h := tree_color_count_ge_two hT w hsub hc i
    rw [← count_partitionSubword] at h
    exact h.trans ((partitionSubword_sublist _ _).count_le _)
  have hsum : ∑ e ∈ T.edgeFinset, (List.ofFn w).count e = 2 * T.edgeFinset.card := by
    rw [sum_count_eq_length, List.length_ofFn]
    intro e he
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp he
    exact hsub i
  intro e
  by_cases he : e ∈ T.edgeFinset
  · rw [ite_eq_left he]
    apply (hlower e he).antisymm'
    by_contra! hlt
    have hstrict : (∑ _ ∈ T.edgeFinset, (2 : ℕ)) < ∑ e ∈ T.edgeFinset, (List.ofFn w).count e :=
      Finset.sum_lt_sum hlower ⟨e, he, hlt⟩
    rw [hsum, Finset.sum_const_nat (fun _ _ => rfl), mul_comm T.edgeFinset.card 2] at hstrict
    exact (lt_irrefl _ hstrict)
  · rw [ite_eq_right he]
    exact List.count_eq_zero.mpr fun h => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h
      exact he (hsub i)

open P04 in
private theorem tree_position_colors_eq {T : SimpleGraph V} (hT : T.IsAcyclic)
    {n k : ℕ} (w : Fin n → Sym2 V) (hw : ∀ i, w i ∈ T.edgeFinset)
    (hdouble : DoubleOccurrence T.edgeFinset (List.ofFn w))
    {c : Fin n → Fin k} (hc : c ∈ admissibleColorings w k)
    {i j : Fin n} (hij : w i = w j) : c i = c j := by
  by_contra hne
  let a := (Finset.univ.filter fun l => c l = c i).filter fun l => w l = w i
  let b := (Finset.univ.filter fun l => c l = c j).filter fun l => w l = w j
  have hdis : Disjoint a b := by
    rw [Finset.disjoint_left]
    intro l ha hb
    simp only [a, b, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact hne (ha.1.symm.trans hb.1)
  have hle : a ∪ b ⊆ Finset.univ.filter (fun l => w l = w i) := by
    intro l hl
    simp only [a, b, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
    exact hl.elim And.right (fun h => h.2.trans hij.symm)
  have hcard := Finset.card_le_card hle
  rw [Finset.card_union_of_disjoint hdis, ← count_partitionSubword w Finset.univ (w i), partitionSubword_univ,
    hdouble, ite_eq_left (hw i)] at hcard
  have ha : 2 ≤ a.card := tree_color_count_ge_two hT w hw hc i
  have hb : 2 ≤ b.card := tree_color_count_ge_two hT w hw hc j
  omega

open P04 in
private theorem tree_colorings_card {T : SimpleGraph V} (hT : T.IsAcyclic)
    (he : 0 < T.edgeFinset.card) {n : ℕ} (w : Fin n → Sym2 V)
    (hsub : ∀ i, w i ∈ T.edgeFinset) (hcover : ∀ e ∈ T.edgeFinset, ∃ i, w i = e)
    (hdouble : DoubleOccurrence T.edgeFinset (List.ofFn w)) (k : ℕ) :
    (admissibleColorings w k).card = (properColorings (crossingGraph T (List.ofFn w)) k).card := by
  let edgeAt (i : Fin n) : T.edgeFinset := ⟨w i, hsub i⟩
  let rep (e : T.edgeFinset) : Fin n := (hcover e.1 e.2).choose
  have hrep (e : T.edgeFinset) : edgeAt (rep e) = e := Subtype.ext (hcover e.1 e.2).choose_spec
  let fixed : T.edgeFinset := (Finset.card_pos.mp he).to_subtype.some
  let extend (d : T.edgeFinset → Fin k) (e : Sym2 V) : Fin k :=
    if h : e ∈ T.edgeFinset then d ⟨e, h⟩ else d fixed
  have hExt (d : T.edgeFinset → Fin k) (e : T.edgeFinset) : extend d e.1 = d e := by
    exact dite_eq_left e.2
  have hsubword {c : Fin n → Fin k} {d : T.edgeFinset → Fin k} (hd : ∀ i, c i = d (edgeAt i))
      (j : Fin k) :
      partitionSubword w (Finset.univ.filter fun i => c i = j) =
        (List.ofFn w).filter (fun e => decide (extend d e = j)) := by
    rw [partitionSubword, List.ofFn_eq_map, List.filter_map]
    congr 1
    apply List.filter_congr
    intro i _
    have hExt' : extend d (w i) = d (edgeAt i) := hExt d (edgeAt i)
    simp [hd i, hExt']
  have hiff {c : Fin n → Fin k} {d : T.edgeFinset → Fin k} (hd : ∀ i, c i = d (edgeAt i)) :
      c ∈ admissibleColorings w k ↔ d ∈ properColorings (crossingGraph T (List.ofFn w)) k := by
    have hbridge := colored_wordProd_iff_properColoring_crossingGraph hT
      (by rw [edgeFin_eq_edgeFinset]; exact hdouble) d (extend d) (hExt d)
    simpa only [admissibleColorings, Finset.mem_filter, Finset.mem_univ, true_and, hsubword hd]
      using hbridge
  have hcolor (c : Fin n → Fin k) (hc : c ∈ admissibleColorings w k) (i : Fin n) :
      c i = c (rep (edgeAt i)) :=
    tree_position_colors_eq hT w hsub hdouble hc (congrArg Subtype.val (hrep (edgeAt i))).symm
  apply Finset.card_bij (fun c _ e => c (rep e))
  · exact fun c hc => (hiff (hcolor c hc)).mp hc
  · intro c hc d hd heq
    funext i
    rw [hcolor c hc i, hcolor d hd i]
    exact congrFun heq (edgeAt i)
  · intro d hd
    refine ⟨d ∘ edgeAt, (hiff (fun _ => rfl)).mpr hd, ?_⟩
    funext e
    exact congrArg d (hrep e)

open P04 in
/-- The double-occurrence chromatic sum is the actual support coloring polynomial of a tree. -/
theorem tree_supportColorPolynomial (T : SimpleGraph V) (hT : T.IsAcyclic)
    (he : 1 ≤ T.edgeFinset.card) :
    supportColorPolynomial T (2 * T.edgeFinset.card) = treeColorSum T := by
  apply int_poly_eq_of_eval_nat_eq
  intro k
  rw [supportColorPolynomial_eval, treeColorSum, eval_finsetSum]
  let n := 2 * T.edgeFinset.card
  have hcov (w : Fin n → Sym2 V) :
      w ∈ coveringWords T n ↔ (∀ i, w i ∈ T.edgeFinset) ∧ (∀ e ∈ T.edgeFinset, ∃ i, w i = e) := by
    simp [coveringWords, edgeFin_eq_edgeFinset]
  rw [← Finset.sum_filter_of_ne (p := fun w => DoubleOccurrence T.edgeFinset (List.ofFn w))]
  · apply Finset.sum_nbij List.ofFn
    · intro w hw
      obtain ⟨hw, hdouble⟩ := Finset.mem_filter.mp hw
      refine Finset.mem_filter.mpr ⟨mem_wordsOfLen.mpr ⟨List.length_ofFn, ?_⟩, hdouble⟩
      intro e he'
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp he'
      exact ((hcov w).mp hw).1 i
    · exact List.ofFn_injective.injOn
    · intro l hl
      obtain ⟨hl, hdouble⟩ := Finset.mem_filter.mp hl
      obtain ⟨hlen, hsub⟩ := mem_wordsOfLen.mp hl
      let w : Fin n → Sym2 V := fun i => l[i.val]'(by omega)
      have hw : List.ofFn w = l := by
        apply List.ext_getElem (by simp [hlen, n])
        intro i _ h
        simp [w]
      refine ⟨w, Finset.mem_filter.mpr ⟨(hcov w).mpr ⟨?_, ?_⟩, hw.symm ▸ hdouble⟩, hw⟩
      · intro i
        exact hsub _ (List.getElem_mem _)
      · intro e he'
        apply List.mem_ofFn.mp
        rw [hw]
        apply List.count_pos_iff.mp
        rw [hdouble, ite_eq_left he']
        decide
    · intro w hw
      obtain ⟨hw, hdouble⟩ := Finset.mem_filter.mp hw
      obtain ⟨hsub, hcover⟩ := (hcov w).mp hw
      rw [chromaticPoly_eval_nat, tree_colorings_card hT he _ hsub hcover hdouble k]
  · intro w hw hnonzero
    by_contra hnot
    apply hnonzero
    suffices admissibleColorings w k = ∅ by simp [this]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro c hc
    exact hnot (doubleOccurrence_of_tree_coloring hT ((hcov w).mp hw).1 ((hcov w).mp hw).2 hc)

/-- The first possible support cumulant of every tree with an edge has the prescribed sign. -/
theorem tree_supportCumulant_sign (T : SimpleGraph V) (hT : T.IsTree) (he : 1 ≤ T.edgeFinset.card) :
    0 < (-1 : ℤ) ^ (T.edgeFinset.card - 1) * supportCumulant T (2 * T.edgeFinset.card) := by
  rw [supportCumulant, tree_supportColorPolynomial T hT.isAcyclic he]
  exact treeColorSum_linear_pos T hT.connected he

end ChromaticPoly

/-! ## Section 2: Exact Circular Chord Identity (`T₀ + T₋ + T₊ = R`) -/

section CircularChord

private lemma mod_sub_of_le_of_lt {x M : ℕ} (h1 : M ≤ x) (h2 : x < 2 * M) : x % M = x - M := by
  rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)]

/-- Number of red elements (`< k` mod `M`) in the open cyclic arc `{i+1, ..., i+c} (mod M)`. -/
def arcRedCount (M k i c : ℕ) : ℕ :=
  ((Finset.Icc 1 c).filter fun t => (i + t) % M < k).card

/-- Exact evaluation of `arcRedCount` by splitting modulo `M` when `0 < M`, `k ≤ M`, `c < M`. -/
lemma arcRedCount_eval {M k i c : ℕ} (hM : 0 < M) (hk : k ≤ M) (hi : i < M) (hc : c < M) :
    arcRedCount M k i c =
      (if i + 1 ≤ k then min (i + c) (k - 1) + 1 - (i + 1) else 0) +
      (if M ≤ i + c then min (i + c - M + 1) k else 0) := by
  unfold arcRedCount
  let S := (Finset.Icc 1 c).filter fun t => (i + t) % M < k
  let S1 := S.filter fun t => i + t < M
  let S2 := S.filter fun t => M ≤ i + t
  have hsplit : S.card = S1.card + S2.card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega)]
    congr 1; ext t
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro h; rcases lt_or_ge (i + t) M with hlt | hge
      · exact Or.inl ⟨h, hlt⟩
      · exact Or.inr ⟨h, hge⟩
    · exact fun h => h.elim And.left And.left
  rw [hsplit]
  congr 1
  · have hS1 : S1 = if i + 1 ≤ k then Finset.Icc 1 (min (i + c) (k - 1) - i) else ∅ := by
      split_ifs with h1
      · ext t
        simp only [S1, S, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨⟨ht1, htc⟩, hmod⟩, hlt⟩
          rw [Nat.mod_eq_of_lt hlt] at hmod; omega
        · rintro ⟨ht1, htle⟩
          have hlt : i + t < M := by omega
          refine ⟨⟨⟨ht1, by omega⟩, ?_⟩, hlt⟩
          rw [Nat.mod_eq_of_lt hlt]; omega
      · ext t
        simp only [S1, S, Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]
        rintro ⟨⟨⟨ht1, _⟩, hmod⟩, hlt⟩
        rw [Nat.mod_eq_of_lt hlt] at hmod; omega
    rw [hS1]
    split_ifs with h1
    · rw [Nat.card_Icc]; omega
    · simp
  · have hS2 : S2 = if M ≤ i + c then Finset.Icc (M - i) (min (i + c) (M + k - 1) - i) else ∅ := by
      split_ifs with h2
      · ext t
        simp only [S2, S, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨⟨ht1, htc⟩, hmod⟩, hge⟩
          rw [mod_sub_of_le_of_lt hge (by omega)] at hmod
          omega
        · rintro ⟨htlo, hthi⟩
          by_cases hk0 : k = 0
          · omega
          · have hge : M ≤ i + t := by omega
            refine ⟨⟨⟨by omega, by omega⟩, ?_⟩, hge⟩
            rw [mod_sub_of_le_of_lt hge (by omega)]; omega
      · ext t
        simp only [S2, S, Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]
        rintro ⟨⟨⟨_, htc⟩, _⟩, hge⟩; omega
    rw [hS2]
    split_ifs with h2
    · by_cases hk0 : k = 0
      · rw [hk0]
        have hemp : Finset.Icc (M - i) (min (i + c) (M + 0 - 1) - i) = ∅ := by
          ext t; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
        rw [hemp]; simp
      · rw [Nat.card_Icc]; omega
    · simp

/-- Exact integer telescoping cubic `F(M, k, d, r)` such that `F(r+1) - F(r)` equals the combined
    summand of `T₀ - R_≠ + T₋ + T₊`! -/
def chordCubic (M k d r : ℤ) : ℤ :=
  2 * M * d * r + 2 * M * k * r - 3 * M * r ^ 2 + M * r
  - 2 * d ^ 2 * r - 6 * d * k * r + 6 * d * r ^ 2 - 4 * d * r
  - 2 * k ^ 2 * r + 6 * k * r ^ 2 - 4 * k * r - 4 * r ^ 3 + 6 * r ^ 2 - 2 * r

lemma chordCubic_diff (M k d r : ℤ) :
    chordCubic M k d (r + 1) - chordCubic M k d r =
      2 * (r * (k - 1 - r) + (d - r) * (M - k - 1 - d + r))
      - 2 * (r * (M - k - 1 - d + r) + (d - r) * (k - 1 - r))
      + 2 * ((k - 1 - r) * (M - k - d + r))
      + 2 * (r * (d + 1 - r)) := by
  unfold chordCubic; ring

/-- Helper: sum over `i ∈ range M` with `i < k` and `(i + c + 1) % M ≥ k` maps bijectively
    to `r ∈ Icc (max 0 (k + c + 1 - M)) (min (k - 1) c)` via `r = arcRedCount M k i c`! -/
lemma sum_chord_10 {M k c : ℕ} (hM : 2 ≤ M) (hk1 : 1 ≤ k) (hkM : k < M) (hc : c + 1 < M)
    (f : ℕ → ℤ) :
    ∑ i ∈ (Finset.range M).filter (fun i => i < k ∧ k ≤ (i + c + 1) % M),
      f (arcRedCount M k i c) =
    ∑ r ∈ Finset.Icc (k + c + 1 - M) (min (k - 1) c), f r := by
  -- For `i < k`: `(i + c + 1) % M ≥ k` iff `k ≤ i + c + 1 ∧ i + c + 1 < M`!
  -- And in that exact range, `arcRedCount M k i c = k - 1 - i`!
  let lo := k + c + 1 - M
  let hi := min (k - 1) c
  refine Finset.sum_bij (fun i _ => k - 1 - i) ?_ ?_ ?_ ?_
  · intro i hi_mem
    simp only [Finset.mem_filter, Finset.mem_range] at hi_mem
    obtain ⟨_, hik, hmod⟩ := hi_mem
    rw [Finset.mem_Icc]
    have hltM : i + c + 1 < M := by
      by_contra hge
      rw [mod_sub_of_le_of_lt (by omega) (by omega)] at hmod; omega
    rw [Nat.mod_eq_of_lt hltM] at hmod
    omega
  · intro i₁ h1 i₂ h2 heq
    have hi1 := (Finset.mem_filter.mp h1).2.1
    have hi2 := (Finset.mem_filter.mp h2).2.1
    omega
  · intro r hr
    rw [Finset.mem_Icc] at hr
    refine ⟨k - 1 - r, ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    have hltM : k - 1 - r + c + 1 < M := by omega
    refine ⟨by omega, by omega, ?_⟩
    rw [Nat.mod_eq_of_lt hltM]; omega
  · intro i hi_mem
    simp only [Finset.mem_filter, Finset.mem_range] at hi_mem
    obtain ⟨hiM, hik, hmod⟩ := hi_mem
    have hltM : i + c + 1 < M := by
      by_contra hge
      rw [mod_sub_of_le_of_lt (by omega) (by omega)] at hmod; omega
    rw [Nat.mod_eq_of_lt hltM] at hmod
    rw [arcRedCount_eval (by omega) (le_of_lt hkM) hiM (by omega)]
    congr 1; split_ifs <;> omega

/-- Symmetrically, the sum over `i ∈ range M` with `i ≥ k` and `(i + c + 1) % M < k` maps
    bijectively to the EXACT same range `Icc (k + c + 1 - M) (min (k - 1) c)`! -/
lemma sum_chord_01 {M k c : ℕ} (hM : 2 ≤ M) (hk1 : 1 ≤ k) (hkM : k < M) (hc : c + 1 < M)
    (f : ℕ → ℤ) :
    ∑ i ∈ (Finset.range M).filter (fun i => k ≤ i ∧ (i + c + 1) % M < k),
      f (arcRedCount M k i c) =
    ∑ r ∈ Finset.Icc (k + c + 1 - M) (min (k - 1) c), f r := by
  refine Finset.sum_bij (fun i _ => i + c + 1 - M) ?_ ?_ ?_ ?_
  · intro i hi_mem
    simp only [Finset.mem_filter, Finset.mem_range] at hi_mem
    obtain ⟨hiM, hki, hmod⟩ := hi_mem
    rw [Finset.mem_Icc]
    have hgeM : M ≤ i + c + 1 := by
      by_contra hlt
      rw [Nat.mod_eq_of_lt (by omega)] at hmod; omega
    rw [mod_sub_of_le_of_lt hgeM (by omega)] at hmod
    omega
  · intro i₁ h1 i₂ h2 heq
    have h1' := Finset.mem_filter.mp h1
    have h2' := Finset.mem_filter.mp h2
    have hge1 : M ≤ i₁ + c + 1 := by
      by_contra hlt; rw [Nat.mod_eq_of_lt (by omega)] at h1'; omega
    have hge2 : M ≤ i₂ + c + 1 := by
      by_contra hlt; rw [Nat.mod_eq_of_lt (by omega)] at h2'; omega
    omega
  · intro r hr
    rw [Finset.mem_Icc] at hr
    refine ⟨M + r - c - 1, ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    have hsub : (M + r - c - 1 + c + 1) % M = r := by
      rw [mod_sub_of_le_of_lt (by omega) (by omega)]; omega
    refine ⟨by omega, by omega, by rw [hsub]; omega⟩
  · intro i hi_mem
    simp only [Finset.mem_filter, Finset.mem_range] at hi_mem
    obtain ⟨hiM, hki, hmod⟩ := hi_mem
    have hgeM : M ≤ i + c + 1 := by
      by_contra hlt; rw [Nat.mod_eq_of_lt (by omega)] at hmod; omega
    rw [mod_sub_of_le_of_lt hgeM (by omega)] at hmod
    rw [arcRedCount_eval (by omega) (le_of_lt hkM) hiM (by omega)]
    congr 1; split_ifs <;> omega

/-- Exact formula for `R` restricted to `col(i) = col(i+d+1) = 1` (both endpoints Red). -/
lemma sum_chord_11_R {M k d : ℕ} (hM : 4 ≤ M) (hk1 : 1 ≤ k) (hkM : k < M)
    (hd1 : 1 ≤ d) (hdM : d + 3 ≤ M) :
    ∑ i ∈ (Finset.range M).filter (fun i => i < k ∧ (i + d + 1) % M < k),
      ((arcRedCount M k i d : ℤ) * ((M - 2 - d : ℕ) - (arcRedCount M k ((i + d + 1) % M) (M - 2 - d) : ℤ)) +
       ((d : ℤ) - arcRedCount M k i d) * (arcRedCount M k ((i + d + 1) % M) (M - 2 - d) : ℤ)) =
    ((k - 1 - d : ℕ) : ℤ) * d * (M - k) + ((k + d + 1 - M : ℕ) : ℤ) * (M - 2 - d) * (M - k) := by
  let S := (Finset.range M).filter (fun i => i < k ∧ (i + d + 1) % M < k)
  let S_in := S.filter (fun i => i + d + 1 < M)
  let S_wr := S.filter (fun i => M ≤ i + d + 1)
  have hdisj : Disjoint S_in S_wr := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
  have hunion : S_in ∪ S_wr = S := by
    ext i; simp only [S_in, S_wr, Finset.mem_union, Finset.mem_filter]
    constructor
    · exact fun h => h.elim And.left And.left
    · intro h; rcases lt_or_ge (i + d + 1) M with hlt | hge
      · exact Or.inl ⟨h, hlt⟩
      · exact Or.inr ⟨h, hge⟩
  change ∑ i ∈ S, _ = _
  rw [← hunion, Finset.sum_union hdisj]
  congr 1
  · have hval : ∀ i ∈ S_in,
        ((arcRedCount M k i d : ℤ) * ((M - 2 - d : ℕ) - (arcRedCount M k ((i + d + 1) % M) (M - 2 - d) : ℤ)) +
         ((d : ℤ) - arcRedCount M k i d) * (arcRedCount M k ((i + d + 1) % M) (M - 2 - d) : ℤ)) =
        (d : ℤ) * (M - k) := by
      intro i hi
      simp only [S_in, S, Finset.mem_filter, Finset.mem_range] at hi
      obtain ⟨⟨hiM, hik, hmod⟩, hltM⟩ := hi
      rw [Nat.mod_eq_of_lt hltM] at hmod ⊢
      have hrA : arcRedCount M k i d = d := by
        rw [arcRedCount_eval (by omega) (le_of_lt hkM) hiM (by omega)]
        split_ifs <;> omega
      have hrB : arcRedCount M k (i + d + 1) (M - 2 - d) = k - 2 - d := by
        rw [arcRedCount_eval (by omega) (le_of_lt hkM) hltM (by omega)]
        split_ifs <;> omega
      rw [hrA, hrB]
      have hc1 : ((M - 2 - d : ℕ) : ℤ) = (M : ℤ) - 2 - d := by omega
      have hc2 : ((k - 2 - d : ℕ) : ℤ) = (k : ℤ) - 2 - d := by omega
      rw [hc1, hc2]; ring
    have hcard : S_in.card = k - 1 - d := by
      have heq : S_in = Finset.range (k - 1 - d) := by
        ext i; simp only [S_in, S, Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨⟨_, _, hmod⟩, hltM⟩; rw [Nat.mod_eq_of_lt hltM] at hmod; omega
        · intro h
          refine ⟨⟨by omega, by omega, ?_⟩, by omega⟩
          rw [Nat.mod_eq_of_lt (by omega)]; omega
      rw [heq, Finset.card_range]
    rw [Finset.sum_congr rfl hval, Finset.sum_const, hcard, nsmul_eq_mul]; ring
  · have hval : ∀ i ∈ S_wr,
        ((arcRedCount M k i d : ℤ) * ((M - 2 - d : ℕ) - (arcRedCount M k ((i + d + 1) % M) (M - 2 - d) : ℤ)) +
         ((d : ℤ) - arcRedCount M k i d) * (arcRedCount M k ((i + d + 1) % M) (M - 2 - d) : ℤ)) =
        ((M - 2 - d : ℕ) : ℤ) * (M - k) := by
      intro i hi
      simp only [S_wr, S, Finset.mem_filter, Finset.mem_range] at hi
      obtain ⟨⟨hiM, hik, hmod⟩, hgeM⟩ := hi
      rw [mod_sub_of_le_of_lt hgeM (by omega)] at hmod ⊢
      have hrA : arcRedCount M k i d = k + d - M := by
        rw [arcRedCount_eval (by omega) (le_of_lt hkM) hiM (by omega)]
        split_ifs <;> omega
      have hrB : arcRedCount M k (i + d + 1 - M) (M - 2 - d) = M - 2 - d := by
        rw [arcRedCount_eval (by omega) (le_of_lt hkM) (by omega) (by omega)]
        split_ifs <;> omega
      rw [hrA, hrB]
      have hcastA : ((k + d - M : ℕ) : ℤ) = (k : ℤ) + d - M := by omega
      have hcastB : ((M - 2 - d : ℕ) : ℤ) = (M : ℤ) - 2 - d := by omega
      rw [hcastA, hcastB]; ring
    have hcard : S_wr.card = k + d + 1 - M := by
      have heq : S_wr = Finset.Ico (M - d - 1) k := by
        ext i; simp only [S_wr, S, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
        constructor
        · rintro ⟨⟨_, hik, _⟩, hgeM⟩; omega
        · rintro ⟨hlo, hhi⟩
          exact ⟨⟨by omega, hhi, by rw [mod_sub_of_le_of_lt (by omega) (by omega)]; omega⟩, by omega⟩
      rw [heq, Nat.card_Ico]; omega
    rw [Finset.sum_congr rfl hval, Finset.sum_const, hcard, nsmul_eq_mul]
    have hcastB : ((M - 2 - d : ℕ) : ℤ) = (M : ℤ) - 2 - d := by omega
    rw [hcastB]; ring

/-- Exact formula for `R` restricted to `col(i) = col(i+d+1) = 0` (both endpoints Blue). -/
lemma sum_chord_00_R {M k d : ℕ} (hM : 4 ≤ M) (hk1 : 1 ≤ k) (hkM : k < M)
    (hd1 : 1 ≤ d) (hdM : d + 3 ≤ M) :
    ∑ i ∈ (Finset.range M).filter (fun i => k ≤ i ∧ k ≤ (i + d + 1) % M),
      ((arcRedCount M k i d : ℤ) * ((M - 2 - d : ℕ) - (arcRedCount M k ((i + d + 1) % M) (M - 2 - d) : ℤ)) +
       ((d : ℤ) - arcRedCount M k i d) * (arcRedCount M k ((i + d + 1) % M) (M - 2 - d) : ℤ)) =
    ((M - k - 1 - d : ℕ) : ℤ) * d * k + ((d + 1 - k : ℕ) : ℤ) * k * (M - 2 - d) := by
  let S := (Finset.range M).filter (fun i => k ≤ i ∧ k ≤ (i + d + 1) % M)
  let S_in := S.filter (fun i => i + d + 1 < M)
  let S_wr := S.filter (fun i => M ≤ i + d + 1)
  have hdisj : Disjoint S_in S_wr := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
  have hunion : S_in ∪ S_wr = S := by
    ext i; simp only [S_in, S_wr, Finset.mem_union, Finset.mem_filter]
    constructor
    · exact fun h => h.elim And.left And.left
    · intro h; rcases lt_or_ge (i + d + 1) M with hlt | hge
      · exact Or.inl ⟨h, hlt⟩
      · exact Or.inr ⟨h, hge⟩
  change ∑ i ∈ S, _ = _
  rw [← hunion, Finset.sum_union hdisj]
  congr 1
  · have hval : ∀ i ∈ S_in,
        ((arcRedCount M k i d : ℤ) * ((M - 2 - d : ℕ) - (arcRedCount M k ((i + d + 1) % M) (M - 2 - d) : ℤ)) +
         ((d : ℤ) - arcRedCount M k i d) * (arcRedCount M k ((i + d + 1) % M) (M - 2 - d) : ℤ)) =
        (d : ℤ) * k := by
      intro i hi
      simp only [S_in, S, Finset.mem_filter, Finset.mem_range] at hi
      obtain ⟨⟨hiM, hki, _⟩, hltM⟩ := hi
      rw [Nat.mod_eq_of_lt hltM]
      have hrA : arcRedCount M k i d = 0 := by
        rw [arcRedCount_eval (by omega) (le_of_lt hkM) hiM (by omega)]
        split_ifs <;> omega
      have hrB : arcRedCount M k (i + d + 1) (M - 2 - d) = k := by
        rw [arcRedCount_eval (by omega) (le_of_lt hkM) hltM (by omega)]
        split_ifs <;> omega
      rw [hrA, hrB]; simp
    have hcard : S_in.card = M - k - 1 - d := by
      have heq : S_in = Finset.Ico k (M - d - 1) := by
        ext i; simp only [S_in, S, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
        constructor
        · rintro ⟨⟨_, hki, _⟩, hltM⟩; omega
        · rintro ⟨hlo, hhi⟩
          refine ⟨⟨by omega, hlo, ?_⟩, by omega⟩
          rw [Nat.mod_eq_of_lt (by omega)]; omega
      rw [heq, Nat.card_Ico]; omega
    rw [Finset.sum_congr rfl hval, Finset.sum_const, hcard, nsmul_eq_mul]; ring
  · have hval : ∀ i ∈ S_wr,
        ((arcRedCount M k i d : ℤ) * ((M - 2 - d : ℕ) - (arcRedCount M k ((i + d + 1) % M) (M - 2 - d) : ℤ)) +
         ((d : ℤ) - arcRedCount M k i d) * (arcRedCount M k ((i + d + 1) % M) (M - 2 - d) : ℤ)) =
        (k : ℤ) * (M - 2 - d) := by
      intro i hi
      simp only [S_wr, S, Finset.mem_filter, Finset.mem_range] at hi
      obtain ⟨⟨hiM, hki, hmod⟩, hgeM⟩ := hi
      rw [mod_sub_of_le_of_lt hgeM (by omega)] at hmod ⊢
      have hrA : arcRedCount M k i d = k := by
        rw [arcRedCount_eval (by omega) (le_of_lt hkM) hiM (by omega)]
        split_ifs <;> omega
      have hrB : arcRedCount M k (i + d + 1 - M) (M - 2 - d) = 0 := by
        rw [arcRedCount_eval (by omega) (le_of_lt hkM) (by omega) (by omega)]
        split_ifs <;> omega
      rw [hrA, hrB]
      have hcastB : ((M - 2 - d : ℕ) : ℤ) = (M : ℤ) - 2 - d := by omega
      rw [hcastB]; simp
    have hcard : S_wr.card = d + 1 - k := by
      have heq : S_wr = Finset.Ico (M + k - d - 1) M := by
        ext i; simp only [S_wr, S, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
        constructor
        · rintro ⟨⟨hiM, _, hmod⟩, hgeM⟩
          rw [mod_sub_of_le_of_lt hgeM (by omega)] at hmod; omega
        · rintro ⟨hlo, hhi⟩
          exact ⟨⟨hhi, by omega, by rw [mod_sub_of_le_of_lt (by omega) (by omega)]; omega⟩, by omega⟩
      rw [heq, Nat.card_Ico]; omega
    rw [Finset.sum_congr rfl hval, Finset.sum_const, hcard, nsmul_eq_mul]; ring

/-- Complementary arc sum and upper bound `≤ k - 1` when `col(i) ≠ col(i + c + 1)`. -/
lemma arcRedCount_comp_and_le_of_ne {M k i c : ℕ} (hM : 2 ≤ M) (hk1 : 1 ≤ k) (hkM : k < M)
    (hi : i < M) (hc : c + 1 < M) (hne : (i < k) ↔ ¬ ((i + c + 1) % M < k)) :
    arcRedCount M k ((i + c + 1) % M) (M - 2 - c) = k - 1 - arcRedCount M k i c ∧
    arcRedCount M k i c ≤ k - 1 := by
  by_cases hik : i < k
  · have hmod : k ≤ (i + c + 1) % M := Nat.le_of_not_lt (hne.mp hik)
    have hltM : i + c + 1 < M := by
      by_contra hge
      rw [mod_sub_of_le_of_lt (by omega) (by omega)] at hmod; omega
    rw [Nat.mod_eq_of_lt hltM] at hmod ⊢
    rw [arcRedCount_eval (by omega) (le_of_lt hkM) hi (by omega),
        arcRedCount_eval (by omega) (le_of_lt hkM) hltM (by omega)]
    constructor <;> split_ifs <;> omega
  · have hki : k ≤ i := Nat.le_of_not_lt hik
    have hmod : (i + c + 1) % M < k := by
      by_contra hge; exact hik (hne.mpr hge)
    have hgeM : M ≤ i + c + 1 := by
      by_contra hlt; rw [Nat.mod_eq_of_lt (by omega)] at hmod; omega
    rw [mod_sub_of_le_of_lt hgeM (by omega)] at hmod ⊢
    rw [arcRedCount_eval (by omega) (le_of_lt hkM) hi (by omega),
        arcRedCount_eval (by omega) (le_of_lt hkM) (by omega) (by omega)]
    constructor <;> split_ifs <;> omega

/-- **THE CIRCULAR CHORD IDENTITY (3-Term LHS = 1-Term RHS)**:
    For ALL `M ≥ 4`, `1 ≤ d ≤ M - 3`, and `0 ≤ k ≤ M`:
    `T₀(M, k, d) + T₋(M, k, d) + T₊(M, k, d) = R(M, k, d)`! -/
theorem circular_chord_identity {M k d : ℕ} (hM : 4 ≤ M) (hk : k ≤ M)
    (hd1 : 1 ≤ d) (hdM : d + 3 ≤ M) :
    (∑ i ∈ Finset.range M,
      if (i < k) ↔ ¬ ((i + d + 1) % M < k) then
        let rA : ℤ := arcRedCount M k i d
        let bA : ℤ := (d : ℤ) - rA
        let rB : ℤ := arcRedCount M k ((i + d + 1) % M) (M - 2 - d)
        let bB : ℤ := ((M - 2 - d : ℕ) : ℤ) - rB
        rA * rB + bA * bB
      else 0) +
    (∑ i ∈ Finset.range M,
      if (i < k) ↔ ¬ ((i + d) % M < k) then
        let rB : ℤ := arcRedCount M k ((i + d) % M) (M - 1 - d)
        let bB : ℤ := ((M - 1 - d : ℕ) : ℤ) - rB
        rB * bB
      else 0) +
    (∑ i ∈ Finset.range M,
      if (i < k) ↔ ¬ ((i + d + 2) % M < k) then
        let rA : ℤ := arcRedCount M k i (d + 1)
        let bA : ℤ := ((d + 1 : ℕ) : ℤ) - rA
        rA * bA
      else 0) =
    ∑ i ∈ Finset.range M,
      let rA : ℤ := arcRedCount M k i d
      let bA : ℤ := (d : ℤ) - rA
      let rB : ℤ := arcRedCount M k ((i + d + 1) % M) (M - 2 - d)
      let bB : ℤ := ((M - 2 - d : ℕ) : ℤ) - rB
      rA * bB + bA * rB := by
  -- Trivial boundary cases `k = 0` and `k = M`: both sides vanish identically!
  by_cases hk0 : k = 0
  · subst hk0
    have h0 : ∀ i c, arcRedCount M 0 i c = 0 := fun i c => by simp [arcRedCount]
    simp [h0]
  by_cases hkM_eq : k = M
  · rw [hkM_eq]
    have hall : ∀ i c, i < M → c < M → arcRedCount M M i c = c := fun i c hi hc => by
      rw [arcRedCount_eval (by omega) le_rfl hi hc]; split_ifs <;> omega
    have hne_false : ∀ i c, i < M → ¬ ((i < M) ↔ ¬ ((i + c) % M < M)) := fun i c hi => by
      simp [hi, Nat.mod_lt _ (by omega : 0 < M)]
    have hL1 : ∑ i ∈ Finset.range M,
        (if (i < M) ↔ ¬ ((i + d + 1) % M < M) then
          (arcRedCount M M i d : ℤ) * arcRedCount M M ((i + d + 1) % M) (M - 2 - d) +
          ((d : ℤ) - arcRedCount M M i d) * (((M - 2 - d : ℕ) : ℤ) - arcRedCount M M ((i + d + 1) % M) (M - 2 - d))
        else 0) = 0 :=
      Finset.sum_eq_zero fun i hi => by
        have h : ¬ ((i < M) ↔ ¬ ((i + d + 1) % M < M)) := fun h =>
          hne_false i (d + 1) (Finset.mem_range.mp hi) (by simpa [add_assoc] using h)
        simp only [h, ↓reduceIte]
    have hL2 : ∑ i ∈ Finset.range M,
        (if (i < M) ↔ ¬ ((i + d) % M < M) then
          (arcRedCount M M ((i + d) % M) (M - 1 - d) : ℤ) *
          (((M - 1 - d : ℕ) : ℤ) - arcRedCount M M ((i + d) % M) (M - 1 - d))
        else 0) = 0 :=
      Finset.sum_eq_zero fun i hi => by
        simp only [hne_false i d (Finset.mem_range.mp hi), ↓reduceIte]
    have hL3 : ∑ i ∈ Finset.range M,
        (if (i < M) ↔ ¬ ((i + d + 2) % M < M) then
          (arcRedCount M M i (d + 1) : ℤ) * (((d + 1 : ℕ) : ℤ) - arcRedCount M M i (d + 1))
        else 0) = 0 :=
      Finset.sum_eq_zero fun i hi => by
        have h : ¬ ((i < M) ↔ ¬ ((i + d + 2) % M < M)) := fun h =>
          hne_false i (d + 2) (Finset.mem_range.mp hi) (by simpa [add_assoc] using h)
        simp only [h, ↓reduceIte]
    have hR0 : ∑ i ∈ Finset.range M,
        ((arcRedCount M M i d : ℤ) * (((M - 2 - d : ℕ) : ℤ) - arcRedCount M M ((i + d + 1) % M) (M - 2 - d)) +
         ((d : ℤ) - arcRedCount M M i d) * arcRedCount M M ((i + d + 1) % M) (M - 2 - d)) = 0 :=
      Finset.sum_eq_zero fun i hi => by
        have hiM := Finset.mem_range.mp hi
        rw [hall i d hiM (by omega), hall ((i + d + 1) % M) (M - 2 - d) (Nat.mod_lt _ (by omega)) (by omega)]
        ring
    dsimp only
    rw [hL1, hL2, hL3, hR0]; ring
  -- Main case: `1 ≤ k < M`!
  have hk1 : 1 ≤ k := by omega
  have hkM : k < M := by omega
  have hsplit_ne : ∀ (c : ℕ) (hc : c + 1 < M) (g : ℕ → ℤ),
      (∑ i ∈ Finset.range M,
        if (i < k) ↔ ¬ ((i + c + 1) % M < k) then g (arcRedCount M k i c) else 0) =
      2 * ∑ r ∈ Finset.Icc (k + c + 1 - M) (min (k - 1) c), g r := by
    intro c hc g
    rw [← Finset.sum_filter]
    let S10 := (Finset.range M).filter (fun i => i < k ∧ k ≤ (i + c + 1) % M)
    let S01 := (Finset.range M).filter (fun i => k ≤ i ∧ (i + c + 1) % M < k)
    have hdisj : Disjoint S10 S01 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
    have hunion : S10 ∪ S01 = (Finset.range M).filter (fun i => (i < k) ↔ ¬ ((i + c + 1) % M < k)) := by
      ext i; simp only [S10, S01, Finset.mem_union, Finset.mem_filter, Finset.mem_range]; omega
    rw [← hunion, Finset.sum_union hdisj, sum_chord_10 (by omega) hk1 hkM hc g,
        sum_chord_01 (by omega) hk1 hkM hc g, two_mul]
  have hT0 :
      (∑ i ∈ Finset.range M,
        if (i < k) ↔ ¬ ((i + d + 1) % M < k) then
          (arcRedCount M k i d : ℤ) * arcRedCount M k ((i + d + 1) % M) (M - 2 - d) +
          ((d : ℤ) - arcRedCount M k i d) *
            (((M - 2 - d : ℕ) : ℤ) - arcRedCount M k ((i + d + 1) % M) (M - 2 - d))
        else 0) =
      ∑ r ∈ Finset.Icc (k + d + 1 - M) (min (k - 1) d),
        2 * ((r : ℤ) * (k - 1 - r) + (d - r) * (M - k - 1 - d + r)) := by
    have hrew : ∀ i ∈ Finset.range M,
        (if (i < k) ↔ ¬ ((i + d + 1) % M < k) then
          (arcRedCount M k i d : ℤ) * arcRedCount M k ((i + d + 1) % M) (M - 2 - d) +
          ((d : ℤ) - arcRedCount M k i d) *
            (((M - 2 - d : ℕ) : ℤ) - arcRedCount M k ((i + d + 1) % M) (M - 2 - d))
        else 0) =
        (if (i < k) ↔ ¬ ((i + d + 1) % M < k) then
          let r : ℤ := arcRedCount M k i d
          r * (k - 1 - r) + (d - r) * (M - k - 1 - d + r)
        else 0) := by
      intro i hi
      split_ifs with hne
      · obtain ⟨hcomp, hr_le⟩ := arcRedCount_comp_and_le_of_ne (by omega) hk1 hkM
          (Finset.mem_range.mp hi) (by omega) hne
        rw [hcomp]
        have hc1 : ((k - 1 - arcRedCount M k i d : ℕ) : ℤ) = (k : ℤ) - 1 - arcRedCount M k i d := by omega
        have hc2 : ((M - 2 - d : ℕ) : ℤ) = (M : ℤ) - 2 - d := by omega
        rw [hc1, hc2]; ring
      · rfl
    rw [Finset.sum_congr rfl hrew,
        hsplit_ne d (by omega) (fun r => (r : ℤ) * (k - 1 - r) + (d - r) * (M - k - 1 - d + r)),
        Finset.mul_sum]
  have hTm :
      (∑ i ∈ Finset.range M,
        if (i < k) ↔ ¬ ((i + d) % M < k) then
          (arcRedCount M k ((i + d) % M) (M - 1 - d) : ℤ) *
            (((M - 1 - d : ℕ) : ℤ) - arcRedCount M k ((i + d) % M) (M - 1 - d))
        else 0) =
      ∑ r ∈ Finset.Icc (k + (d - 1) + 1 - M) (min (k - 1) (d - 1)),
        2 * (((k : ℤ) - 1 - r) * (M - k - d + r)) := by
    have hrew : ∀ i ∈ Finset.range M,
        (if (i < k) ↔ ¬ ((i + d) % M < k) then
          (arcRedCount M k ((i + d) % M) (M - 1 - d) : ℤ) *
            (((M - 1 - d : ℕ) : ℤ) - arcRedCount M k ((i + d) % M) (M - 1 - d))
        else 0) =
        (if (i < k) ↔ ¬ ((i + (d - 1) + 1) % M < k) then
          let r : ℤ := arcRedCount M k i (d - 1)
          ((k : ℤ) - 1 - r) * (M - k - d + r)
        else 0) := by
      intro i hi
      have hdd : i + (d - 1) + 1 = i + d := by omega
      have hMd : M - 2 - (d - 1) = M - 1 - d := by omega
      rw [hdd]
      split_ifs with hne
      · obtain ⟨hcomp, hr_le⟩ := arcRedCount_comp_and_le_of_ne (c := d - 1) (by omega) hk1 hkM
          (Finset.mem_range.mp hi) (by omega) (by rwa [hdd])
        rw [hdd, hMd] at hcomp
        rw [hcomp]
        have hc1 : ((k - 1 - arcRedCount M k i (d - 1) : ℕ) : ℤ) =
            (k : ℤ) - 1 - arcRedCount M k i (d - 1) := by omega
        have hc2 : ((M - 1 - d : ℕ) : ℤ) = (M : ℤ) - 1 - d := by omega
        rw [hc1, hc2]; ring
      · rfl
    rw [Finset.sum_congr rfl hrew,
        hsplit_ne (d - 1) (by omega) (fun r => ((k : ℤ) - 1 - r) * (M - k - d + r)),
        Finset.mul_sum]
  have hTp :
      (∑ i ∈ Finset.range M,
        if (i < k) ↔ ¬ ((i + d + 2) % M < k) then
          (arcRedCount M k i (d + 1) : ℤ) * (((d + 1 : ℕ) : ℤ) - arcRedCount M k i (d + 1))
        else 0) =
      ∑ r ∈ Finset.Icc (k + (d + 1) + 1 - M) (min (k - 1) (d + 1)),
        2 * ((r : ℤ) * (d + 1 - r)) := by
    have hrew : ∀ i ∈ Finset.range M,
        (if (i < k) ↔ ¬ ((i + d + 2) % M < k) then
          (arcRedCount M k i (d + 1) : ℤ) * (((d + 1 : ℕ) : ℤ) - arcRedCount M k i (d + 1))
        else 0) =
        (if (i < k) ↔ ¬ ((i + (d + 1) + 1) % M < k) then
          (arcRedCount M k i (d + 1) : ℤ) * ((d : ℤ) + 1 - arcRedCount M k i (d + 1))
        else 0) := by
      intro i _
      have : i + (d + 1) + 1 = i + d + 2 := by omega
      rw [this]; push_cast; rfl
    rw [Finset.sum_congr rfl hrew,
        hsplit_ne (d + 1) (by omega) (fun r => (r : ℤ) * ((d : ℤ) + 1 - r)),
        Finset.mul_sum]
  have hR_split :
      (∑ i ∈ Finset.range M,
        ((arcRedCount M k i d : ℤ) * (((M - 2 - d : ℕ) : ℤ) - arcRedCount M k ((i + d + 1) % M) (M - 2 - d)) +
         ((d : ℤ) - arcRedCount M k i d) * arcRedCount M k ((i + d + 1) % M) (M - 2 - d))) =
      (∑ r ∈ Finset.Icc (k + d + 1 - M) (min (k - 1) d),
        2 * ((r : ℤ) * (M - k - 1 - d + r) + (d - r) * (k - 1 - r))) +
      ((k - 1 - d : ℕ) : ℤ) * d * (M - k) + ((k + d + 1 - M : ℕ) : ℤ) * (M - 2 - d) * (M - k) +
      ((M - k - 1 - d : ℕ) : ℤ) * d * k + ((d + 1 - k : ℕ) : ℤ) * k * (M - 2 - d) := by
    let g (i : ℕ) : ℤ :=
      (arcRedCount M k i d : ℤ) * (((M - 2 - d : ℕ) : ℤ) - arcRedCount M k ((i + d + 1) % M) (M - 2 - d)) +
      ((d : ℤ) - arcRedCount M k i d) * arcRedCount M k ((i + d + 1) % M) (M - 2 - d)
    let Sne := (Finset.range M).filter (fun i => (i < k) ↔ ¬ ((i + d + 1) % M < k))
    let S11 := (Finset.range M).filter (fun i => i < k ∧ (i + d + 1) % M < k)
    let S00 := (Finset.range M).filter (fun i => k ≤ i ∧ k ≤ (i + d + 1) % M)
    have hd12 : Disjoint Sne S11 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
    have hd13 : Disjoint (Sne ∪ S11) S00 := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      simp only [Sne, S11, S00, Finset.mem_union, Finset.mem_filter] at hi1 hi2
      omega
    have hun : (Sne ∪ S11) ∪ S00 = Finset.range M := by
      ext i; simp only [Sne, S11, S00, Finset.mem_union, Finset.mem_filter, Finset.mem_range]; omega
    have hsum : ∑ i ∈ Finset.range M, g i = (∑ i ∈ Sne, g i) + (∑ i ∈ S11, g i) + (∑ i ∈ S00, g i) := by
      conv_lhs => rw [← hun]
      rw [Finset.sum_union hd13, Finset.sum_union hd12]
    rw [hsum, sum_chord_11_R hM hk1 hkM hd1 hdM, sum_chord_00_R hM hk1 hkM hd1 hdM]
    have hRne : ∑ i ∈ Sne, g i =
        ∑ r ∈ Finset.Icc (k + d + 1 - M) (min (k - 1) d),
          2 * ((r : ℤ) * (M - k - 1 - d + r) + (d - r) * (k - 1 - r)) := by
      have hrew : ∑ i ∈ Sne, g i =
          ∑ i ∈ Finset.range M,
            if (i < k) ↔ ¬ ((i + d + 1) % M < k) then
              let r : ℤ := arcRedCount M k i d
              r * (M - k - 1 - d + r) + (d - r) * (k - 1 - r)
            else 0 := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hiM := (Finset.mem_filter.mp hi).1
        have hne := (Finset.mem_filter.mp hi).2
        obtain ⟨hcomp, hr_le⟩ := arcRedCount_comp_and_le_of_ne (by omega) hk1 hkM
          (Finset.mem_range.mp hiM) (by omega) hne
        dsimp only [g]; rw [hcomp]
        have hc1 : ((k - 1 - arcRedCount M k i d : ℕ) : ℤ) = (k : ℤ) - 1 - arcRedCount M k i d := by omega
        have hc2 : ((M - 2 - d : ℕ) : ℤ) = (M : ℤ) - 2 - d := by omega
        rw [hc1, hc2]; ring
      rw [hrew,
          hsplit_ne d (by omega) (fun r => (r : ℤ) * (M - k - 1 - d + r) + (d - r) * (k - 1 - r)),
          Finset.mul_sum]
    rw [hRne]; ring
  -- Now align all three intervals `I(d-1)`, `I(d)`, `I(d+1)` to `I(d) = Icc lo hi` using boundary zeros!
  dsimp only
  rw [hT0, hTm, hTp, hR_split]
  let lo := k + d + 1 - M
  let hi := min (k - 1) d
  have hlo_le_hi : lo ≤ hi := by omega
  -- Helper: telescoping sum over `Icc a b` for `a ≤ b`
  have htelesc : ∀ (a b : ℕ), a ≤ b →
      ∑ r ∈ Finset.Icc a b,
        (chordCubic M k d ((r : ℤ) + 1) - chordCubic M k d r) =
      chordCubic M k d ((b : ℤ) + 1) - chordCubic M k d a := by
    intro a b hab
    induction b with
    | zero =>
      have ha0 : a = 0 := by omega
      subst ha0; simp
    | succ b ih =>
      by_cases hab' : a ≤ b
      · rw [Finset.sum_Icc_succ_top (by omega), ih hab']; push_cast; ring
      · have ha : a = b + 1 := by omega
        subst ha; simp
  -- Adjust `T₋` from `Icc (k + (d-1) + 1 - M) (min (k-1) (d-1))` to `Icc lo hi`!
  have hTm_align :
      (∑ r ∈ Finset.Icc (k + (d - 1) + 1 - M) (min (k - 1) (d - 1)),
        2 * (((k : ℤ) - 1 - r) * (M - k - d + r))) =
      (∑ r ∈ Finset.Icc lo hi, 2 * (((k : ℤ) - 1 - r) * (M - k - d + r))) -
      (if d + 1 ≤ k then 2 * (((k : ℤ) - 1 - d) * (M - k)) else 0) := by
    -- Lower endpoint: either equal to `lo`, or `lo - 1 = k + d - M` where summand = 0!
    have hlo_eq : ∑ r ∈ Finset.Icc (k + (d - 1) + 1 - M) (min (k - 1) (d - 1)),
        2 * (((k : ℤ) - 1 - r) * (M - k - d + r)) =
      ∑ r ∈ Finset.Icc lo (min (k - 1) (d - 1)),
        2 * (((k : ℤ) - 1 - r) * (M - k - d + r)) := by
      by_cases hkd : M ≤ k + d
      · have h1 : k + (d - 1) + 1 - M = k + d - M := by omega
        have h2 : lo = (k + d - M) + 1 := by omega
        by_cases hlt : k + d - M ≤ min (k - 1) (d - 1)
        · rw [h1, ← Finset.insert_Icc_add_one_left_eq_Icc hlt, Finset.sum_insert (by simp), ← h2]
          have hzero : ((M : ℤ) - k - d + ((k + d - M : ℕ) : ℤ)) = 0 := by omega
          rw [hzero]; ring
        · have hemp1 : Finset.Icc (k + (d - 1) + 1 - M) (min (k - 1) (d - 1)) = ∅ :=
            Finset.Icc_eq_empty (by omega)
          have hemp2 : Finset.Icc lo (min (k - 1) (d - 1)) = ∅ :=
            Finset.Icc_eq_empty (by omega)
          rw [hemp1, hemp2]
      · have h1 : k + (d - 1) + 1 - M = lo := by omega
        rw [h1]
    rw [hlo_eq]
    -- Upper endpoint: if `k ≤ d`, `min (k-1) (d-1) = k - 1 = hi`; if `d + 1 ≤ k`, `hi = d` and `min = d - 1`!
    by_cases hkd : d + 1 ≤ k
    · have hhi : hi = d := by omega
      have hmin : min (k - 1) (d - 1) = d - 1 := by omega
      have hsub : d = (d - 1) + 1 := by omega
      simp only [hkd, ↓reduceIte]
      rw [hmin, hhi]
      conv_rhs => rw [hsub, Finset.sum_Icc_succ_top (by omega)]
      rw [← hsub]; ring
    · have hmin : min (k - 1) (d - 1) = hi := by omega
      simp only [hkd, ↓reduceIte, sub_zero, hmin]
  -- Adjust `T₊` from `Icc (k + (d+1) + 1 - M) (min (k-1) (d+1))` to `Icc lo hi`!
  have hTp_align :
      (∑ r ∈ Finset.Icc (k + (d + 1) + 1 - M) (min (k - 1) (d + 1)),
        2 * ((r : ℤ) * (d + 1 - r))) =
      (∑ r ∈ Finset.Icc lo hi, 2 * ((r : ℤ) * (d + 1 - r))) -
      (if M ≤ k + d then 2 * (((k : ℤ) + d + 1 - M) * (M - k)) else 0) := by
    -- Upper endpoint: either `hi`, or `d + 1` where summand `r * (d + 1 - r) = 0`!
    have hhi_eq : ∑ r ∈ Finset.Icc (k + (d + 1) + 1 - M) (min (k - 1) (d + 1)),
        2 * ((r : ℤ) * (d + 1 - r)) =
      ∑ r ∈ Finset.Icc (k + (d + 1) + 1 - M) hi,
        2 * ((r : ℤ) * (d + 1 - r)) := by
      by_cases hkd : d + 2 ≤ k
      · have hmin : min (k - 1) (d + 1) = d + 1 := by omega
        have hhi : hi = d := by omega
        rw [hmin, hhi]
        by_cases hle : k + (d + 1) + 1 - M ≤ d + 1
        · rw [Finset.sum_Icc_succ_top hle]; push_cast; ring
        · have hemp1 : Finset.Icc (k + (d + 1) + 1 - M) (d + 1) = ∅ := Finset.Icc_eq_empty (by omega)
          have hemp2 : Finset.Icc (k + (d + 1) + 1 - M) d = ∅ := Finset.Icc_eq_empty (by omega)
          rw [hemp1, hemp2]
      · have hmin : min (k - 1) (d + 1) = hi := by omega
        rw [hmin]
    rw [hhi_eq]
    -- Lower endpoint: if `M ≤ k + d`, `k + d + 2 - M = lo + 1`; if `k + d = M - 1`, `lo = 0` and summand at `0` is `0`!
    by_cases hkd : M ≤ k + d
    · have hlo1 : k + (d + 1) + 1 - M = lo + 1 := by omega
      simp only [hkd, ↓reduceIte]
      rw [hlo1]
      conv_rhs => rw [← Finset.insert_Icc_add_one_left_eq_Icc hlo_le_hi, Finset.sum_insert (by simp)]
      have hlo_cast : (lo : ℤ) = (k : ℤ) + d + 1 - M := by omega
      rw [hlo_cast]; ring
    · simp only [hkd, ↓reduceIte, sub_zero]
      by_cases hkd1 : k + d + 1 = M
      · have hlo0 : lo = 0 := by omega
        have hlo1 : k + (d + 1) + 1 - M = 1 := by omega
        rw [hlo0, hlo1]
        conv_rhs => rw [← Finset.insert_Icc_add_one_left_eq_Icc (by omega : 0 ≤ hi),
          Finset.sum_insert (by simp)]
        simp
      · have hlo_eq : k + (d + 1) + 1 - M = lo := by omega
        rw [hlo_eq]
  rw [hTm_align, hTp_align]
  -- Combine all four `Icc lo hi` sums via `chordCubic_diff` + `htelesc`!
  have hcomb :
      (∑ r ∈ Finset.Icc lo hi, 2 * ((r : ℤ) * (k - 1 - r) + (d - r) * (M - k - 1 - d + r))) -
      (∑ r ∈ Finset.Icc lo hi, 2 * ((r : ℤ) * (M - k - 1 - d + r) + (d - r) * (k - 1 - r))) +
      (∑ r ∈ Finset.Icc lo hi, 2 * (((k : ℤ) - 1 - r) * (M - k - d + r))) +
      (∑ r ∈ Finset.Icc lo hi, 2 * ((r : ℤ) * (d + 1 - r))) =
      chordCubic M k d ((hi : ℤ) + 1) - chordCubic M k d lo := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    have hcongr : ∑ r ∈ Finset.Icc lo hi,
        (2 * ((r : ℤ) * (k - 1 - r) + (d - r) * (M - k - 1 - d + r)) -
         2 * ((r : ℤ) * (M - k - 1 - d + r) + (d - r) * (k - 1 - r)) +
         2 * (((k : ℤ) - 1 - r) * (M - k - d + r)) +
         2 * ((r : ℤ) * (d + 1 - r))) =
        ∑ r ∈ Finset.Icc lo hi, (chordCubic M k d ((r : ℤ) + 1) - chordCubic M k d r) :=
      Finset.sum_congr rfl fun r _ => (chordCubic_diff M k d r).symm
    rw [hcongr, htelesc lo hi hlo_le_hi]
  -- Close all 4 regimes `(M ≤ k + d vs k + d < M) × (d + 1 ≤ k vs k ≤ d)` by `ring`!
  have hgoal_eq :
      (∑ r ∈ Finset.Icc lo hi, 2 * ((r : ℤ) * (k - 1 - r) + (d - r) * (M - k - 1 - d + r))) +
      ((∑ r ∈ Finset.Icc lo hi, 2 * (((k : ℤ) - 1 - r) * (M - k - d + r))) -
        if d + 1 ≤ k then 2 * (((k : ℤ) - 1 - d) * (M - k)) else 0) +
      ((∑ r ∈ Finset.Icc lo hi, 2 * ((r : ℤ) * (d + 1 - r))) -
        if M ≤ k + d then 2 * (((k : ℤ) + d + 1 - M) * (M - k)) else 0) -
      (∑ r ∈ Finset.Icc lo hi, 2 * ((r : ℤ) * (M - k - 1 - d + r) + (d - r) * (k - 1 - r))) =
      chordCubic M k d ((hi : ℤ) + 1) - chordCubic M k d lo -
      (if d + 1 ≤ k then 2 * (((k : ℤ) - 1 - d) * (M - k)) else 0) -
      (if M ≤ k + d then 2 * (((k : ℤ) + d + 1 - M) * (M - k)) else 0) := by
    linarith [hcomb]
  have hfinal :
      chordCubic M k d ((hi : ℤ) + 1) - chordCubic M k d lo -
      (if d + 1 ≤ k then 2 * (((k : ℤ) - 1 - d) * (M - k)) else 0) -
      (if M ≤ k + d then 2 * (((k : ℤ) + d + 1 - M) * (M - k)) else 0) =
      ((k - 1 - d : ℕ) : ℤ) * d * (M - k) + ((k + d + 1 - M : ℕ) : ℤ) * (M - 2 - d) * (M - k) +
      ((M - k - 1 - d : ℕ) : ℤ) * d * k + ((d + 1 - k : ℕ) : ℤ) * k * (M - 2 - d) := by
    by_cases hA : M ≤ k + d <;> by_cases hB : d + 1 ≤ k
    · have hlo : (lo : ℤ) = (k : ℤ) + d + 1 - M := by omega
      have hhi : (hi : ℤ) = d := by omega
      have c1 : ((k - 1 - d : ℕ) : ℤ) = (k : ℤ) - 1 - d := by omega
      have c3 : ((M - k - 1 - d : ℕ) : ℤ) = 0 := by omega
      have c4 : ((d + 1 - k : ℕ) : ℤ) = 0 := by omega
      simp only [hB, hA, ↓reduceIte]; rw [hlo, hhi, c1, c3, c4]; unfold chordCubic; ring
    · have hlo : (lo : ℤ) = (k : ℤ) + d + 1 - M := by omega
      have hhi : (hi : ℤ) = (k : ℤ) - 1 := by omega
      have c1 : ((k - 1 - d : ℕ) : ℤ) = 0 := by omega
      have c3 : ((M - k - 1 - d : ℕ) : ℤ) = 0 := by omega
      have c4 : ((d + 1 - k : ℕ) : ℤ) = (d : ℤ) + 1 - k := by omega
      simp only [hB, hA, ↓reduceIte]; rw [hlo, hhi, c1, c3, c4]; unfold chordCubic; ring
    · have hlo : (lo : ℤ) = 0 := by omega
      have hhi : (hi : ℤ) = d := by omega
      have c1 : ((k - 1 - d : ℕ) : ℤ) = (k : ℤ) - 1 - d := by omega
      have c3 : ((M - k - 1 - d : ℕ) : ℤ) = (M : ℤ) - k - 1 - d := by omega
      have c4 : ((d + 1 - k : ℕ) : ℤ) = 0 := by omega
      simp only [hB, hA, ↓reduceIte]; rw [hlo, hhi, c1, c3, c4]; unfold chordCubic; ring
    · have hlo : (lo : ℤ) = 0 := by omega
      have hhi : (hi : ℤ) = (k : ℤ) - 1 := by omega
      have c1 : ((k - 1 - d : ℕ) : ℤ) = 0 := by omega
      have c3 : ((M - k - 1 - d : ℕ) : ℤ) = (M : ℤ) - k - 1 - d := by omega
      have c4 : ((d + 1 - k : ℕ) : ℤ) = (d : ℤ) + 1 - k := by omega
      simp only [hB, hA, ↓reduceIte]; rw [hlo, hhi, c1, c3, c4]; unfold chordCubic; ring
  linarith

/-- Consequence for the spider cumulant `S_r(e) = P(e) + Q_r(e) + Q_{r+1}(e) - R_r(e)` once
    `Q_r(e) + Q_{r+1}(e) - 2 R_r(e) = P(e)`: `2 * S_r(e) = 3 * P(e) + Q_r(e) + Q_{r+1}(e)`! -/
theorem spider_cumulant_from_chord_identity {P Q₁ Q₂ R S : ℝ}
    (hS : S = P + Q₁ + Q₂ - R) (hchord : Q₁ + Q₂ - 2 * R = P) :
    S = (3 / 2 : ℝ) * P + (1 / 2 : ℝ) * (Q₁ + Q₂) := by
  linarith

end CircularChord

/-! ## Section 3: Discrete Second-Difference Theorem & Green's Function Polynomials `G_m(t)` -/

section GreenPolynomials

/-- Number of crossing insertions of a new path edge into a word of length `2m` whose endpoint edge
    appears at positions `0 ≤ a < b < 2m`, placing one copy in `[0, p)` and one in `[p, 2m+2)`. -/
def gStep (m a b p : ℕ) : ℕ :=
  (if p ≤ a + 1 then p * (b - a)
   else if p ≤ b + 1 then (a + 1) * (b + 2 - p)
   else 0) +
  (if p ≤ a + 1 then 0
   else if p ≤ b + 1 then (p - 1 - a) * (2 * m - b)
   else (b - a) * (2 * m + 2 - p))

/-- Pointwise second difference of `gStep` for a single word with `a < b < 2m` and `1 ≤ p ≤ 2m + 1`. -/
lemma gStep_second_diff {m a b p : ℕ} (hab : a < b) (hb : b < 2 * m) (hp1 : 1 ≤ p) (hp2 : p ≤ 2 * m + 1) :
    (gStep m a b (p + 1) : ℤ) - 2 * (gStep m a b p : ℤ) + (gStep m a b (p - 1) : ℤ) =
      (if p = a + 1 then (2 * m : ℤ) - 2 * b + a else 0) +
      (if p = a + 2 then -((a : ℤ) + 1) else 0) +
      (if p = b + 1 then -((2 * m : ℤ) - b) else 0) +
      (if p = b + 2 then 2 * (a : ℤ) + 1 - b else 0) := by
  -- Express `gStep m a b q : ℤ` directly over `ℤ` for any `q ≤ 2 * m + 2`!
  have hgZ : ∀ q ≤ 2 * m + 2, (gStep m a b q : ℤ) =
      (if q ≤ a + 1 then (q : ℤ) * (b - a)
       else if q ≤ b + 1 then ((a : ℤ) + 1) * (b + 2 - q) + ((q : ℤ) - 1 - a) * (2 * m - b)
       else ((b : ℤ) - a) * (2 * m + 2 - q)) := by
    intro q hq
    unfold gStep
    by_cases h1 : q ≤ a + 1
    · simp only [h1, ↓reduceIte, add_zero]
      have c1 : ((b - a : ℕ) : ℤ) = (b : ℤ) - a := by omega
      push_cast; rw [c1]
    · by_cases h2 : q ≤ b + 1
      · simp only [h1, h2, ↓reduceIte]
        have c1 : ((b + 2 - q : ℕ) : ℤ) = (b : ℤ) + 2 - q := by omega
        have c2 : ((q - 1 - a : ℕ) : ℤ) = (q : ℤ) - 1 - a := by omega
        have c3 : ((2 * m - b : ℕ) : ℤ) = 2 * (m : ℤ) - b := by omega
        push_cast; rw [c1, c2, c3]
      · simp only [h1, h2, ↓reduceIte, zero_add]
        have c1 : ((b - a : ℕ) : ℤ) = (b : ℤ) - a := by omega
        have c2 : ((2 * m + 2 - q : ℕ) : ℤ) = 2 * (m : ℤ) + 2 - q := by omega
        push_cast; rw [c1, c2]
  rw [hgZ (p + 1) (by omega), hgZ p (by omega), hgZ (p - 1) (by omega)]
  have hpm1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
  by_cases h1 : p ≤ a
  · simp only [show p + 1 ≤ a + 1 by omega, show p ≤ a + 1 by omega, show p - 1 ≤ a + 1 by omega,
      show p ≠ a + 1 by omega, show p ≠ a + 2 by omega, show p ≠ b + 1 by omega, show p ≠ b + 2 by omega,
      ↓reduceIte]; push_cast; rw [hpm1]; ring
  · by_cases h2 : p = a + 1
    · rw [h2] at hpm1 ⊢
      simp only [show ¬ (a + 1 + 1 ≤ a + 1) by omega, show a + 1 + 1 ≤ b + 1 by omega,
        le_refl, show a + 1 - 1 ≤ a + 1 by omega,
        show a + 1 ≠ a + 2 by omega, show a + 1 ≠ b + 1 by omega, show a + 1 ≠ b + 2 by omega,
        ↓reduceIte]; push_cast; ring
    · by_cases h3 : p = a + 2
      · rw [h3] at hpm1 ⊢
        by_cases hba : b = a + 1
        · rw [hba]
          simp only [show ¬ (a + 2 + 1 ≤ a + 1) by omega, show ¬ (a + 2 + 1 ≤ a + 1 + 1) by omega,
            show ¬ (a + 2 ≤ a + 1) by omega, show a + 2 ≤ a + 1 + 1 by omega,
            show a + 2 - 1 ≤ a + 1 by omega, show a + 2 ≠ a + 1 by omega,
            show a + 2 = a + 1 + 1 by omega, show a + 2 ≠ a + 1 + 2 by omega, ↓reduceIte]
          push_cast; ring
        · simp only [show ¬ (a + 2 + 1 ≤ a + 1) by omega, show a + 2 + 1 ≤ b + 1 by omega,
            show ¬ (a + 2 ≤ a + 1) by omega, show a + 2 ≤ b + 1 by omega,
            show a + 2 - 1 ≤ a + 1 by omega, show a + 2 ≠ a + 1 by omega,
            show a + 2 ≠ b + 1 by omega, show a + 2 ≠ b + 2 by omega, ↓reduceIte]
          push_cast; ring
      · by_cases h4 : p ≤ b
        · simp only [show ¬ (p + 1 ≤ a + 1) by omega, show p + 1 ≤ b + 1 by omega,
            show ¬ (p ≤ a + 1) by omega, show p ≤ b + 1 by omega,
            show ¬ (p - 1 ≤ a + 1) by omega, show p - 1 ≤ b + 1 by omega,
            show p ≠ a + 1 by omega, show p ≠ a + 2 by omega,
            show p ≠ b + 1 by omega, show p ≠ b + 2 by omega, ↓reduceIte]
          push_cast; rw [hpm1]; ring
        · by_cases h5 : p = b + 1
          · rw [h5] at hpm1 ⊢
            simp only [show ¬ (b + 1 + 1 ≤ a + 1) by omega, show ¬ (b + 1 + 1 ≤ b + 1) by omega,
              show ¬ (b + 1 ≤ a + 1) by omega, le_refl,
              show ¬ (b + 1 - 1 ≤ a + 1) by omega, show b + 1 - 1 ≤ b + 1 by omega,
              show b + 1 ≠ a + 1 by omega, show b + 1 ≠ a + 2 by omega, show b + 1 ≠ b + 2 by omega,
              ↓reduceIte]; push_cast; ring
          · by_cases h6 : p = b + 2
            · rw [h6] at hpm1 ⊢
              simp only [show ¬ (b + 2 + 1 ≤ a + 1) by omega, show ¬ (b + 2 + 1 ≤ b + 1) by omega,
                show ¬ (b + 2 ≤ a + 1) by omega, show ¬ (b + 2 ≤ b + 1) by omega,
                show ¬ (b + 2 - 1 ≤ a + 1) by omega, show b + 2 - 1 ≤ b + 1 by omega,
                show b + 2 ≠ a + 1 by omega, show b + 2 ≠ a + 2 by omega, show b + 2 ≠ b + 1 by omega,
                ↓reduceIte]; push_cast; ring
            · simp only [show ¬ (p + 1 ≤ a + 1) by omega, show ¬ (p + 1 ≤ b + 1) by omega,
                show ¬ (p ≤ a + 1) by omega, show ¬ (p ≤ b + 1) by omega,
                show ¬ (p - 1 ≤ a + 1) by omega, show ¬ (p - 1 ≤ b + 1) by omega,
                show p ≠ a + 1 by omega, show p ≠ a + 2 by omega,
                show p ≠ b + 1 by omega, show p ≠ b + 2 by omega, ↓reduceIte]
              push_cast; rw [hpm1]; ring

/-- Orbit crossing count `fOrb m d q`: number of cyclic shifts `t ∈ Fin (2m)` of a chord of
    distance `d` (`1 ≤ d ≤ m`) that straddle the cut `q`. -/
def fOrb (m d q : ℕ) : ℕ :=
  ((Finset.range (2 * m)).filter fun t => (t < q) ↔ ¬ ((t + d) % (2 * m) < q)).card

/-- **DISCRETE SECOND-DIFFERENCE THEOREM ON CYCLIC ORBITS**:
    Summing `Δ² gStep` over all `2m` cyclic shifts of a chord of distance `d` (`1 ≤ d ≤ m`) yields
    EXACTLY `-2 * fOrb m d (p - 1)` for every `1 ≤ p ≤ 2m + 1`! -/
theorem second_diff_orbit_eq {m d p : ℕ} (hm : 1 ≤ m) (hd1 : 1 ≤ d) (hdm : d ≤ m)
    (hp1 : 1 ≤ p) (hp2 : p ≤ 2 * m + 1) :
    (∑ t ∈ Finset.range (2 * m),
      let a := min t ((t + d) % (2 * m))
      let b := max t ((t + d) % (2 * m))
      ((gStep m a b (p + 1) : ℤ) - 2 * (gStep m a b p : ℤ) + (gStep m a b (p - 1) : ℤ))) =
    -2 * (fOrb m d (p - 1) : ℤ) := by
  -- Evaluate `fOrb m d (p - 1)` explicitly as `2 * min (min (p - 1) (2*m - (p - 1))) d`.
  have hfOrb : fOrb m d (p - 1) = 2 * min (min (p - 1) (2 * m - (p - 1))) d := by
    unfold fOrb
    let q := p - 1
    let S10 := (Finset.range (2 * m)).filter fun t => t < q ∧ q ≤ (t + d) % (2 * m)
    let S01 := (Finset.range (2 * m)).filter fun t => q ≤ t ∧ (t + d) % (2 * m) < q
    have hdisj : Disjoint S10 S01 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
    have hunion : S10 ∪ S01 = (Finset.range (2 * m)).filter fun t => (t < q) ↔ ¬ ((t + d) % (2 * m) < q) := by
      ext t; simp only [S10, S01, Finset.mem_union, Finset.mem_filter, Finset.mem_range]; omega
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
    have h10 : S10.card = min (min q (2 * m - q)) d := by
      have heq : S10 = Finset.Ico (q - d) (min q (2 * m - d)) := by
        ext t; simp only [S10, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
        constructor
        · rintro ⟨htM, htq, hmod⟩
          by_cases hlt : t + d < 2 * m
          · rw [Nat.mod_eq_of_lt hlt] at hmod; omega
          · rw [mod_sub_of_le_of_lt (by omega) (by omega)] at hmod; omega
        · rintro ⟨hlo, hhi⟩
          refine ⟨by omega, by omega, ?_⟩
          rw [Nat.mod_eq_of_lt (by omega)]; omega
      rw [heq, Nat.card_Ico]; omega
    have h01 : S01.card = min (min q (2 * m - q)) d := by
      have heq : S01 = Finset.Ico (max q (2 * m - d)) (2 * m - d + min q d) := by
        ext t; simp only [S01, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
        constructor
        · rintro ⟨htM, hqt, hmod⟩
          by_cases hlt : t + d < 2 * m
          · rw [Nat.mod_eq_of_lt hlt] at hmod; omega
          · rw [mod_sub_of_le_of_lt (by omega) (by omega)] at hmod; omega
        · rintro ⟨hlo, hhi⟩
          refine ⟨by omega, by omega, by rw [mod_sub_of_le_of_lt (by omega) (by omega)]; omega⟩
      rw [heq, Nat.card_Ico]; omega
    rw [h10, h01]; dsimp only [q]; omega
  -- Split LHS over `t ∈ range (2m - d)` (`a = t, b = t + d`) and `t ∈ Ico (2m - d) (2m)` (`a = t + d - 2m, b = t`).
  have hsplit : Finset.range (2 * m) = Finset.range (2 * m - d) ∪ Finset.Ico (2 * m - d) (2 * m) := by
    ext t; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range (2 * m - d)) (Finset.Ico (2 * m - d) (2 * m)) := by
    rw [Finset.disjoint_left]; intro t h1 h2
    simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
  rw [hsplit, Finset.sum_union hdisj]
  -- Part 1: `t < 2m - d`, `a = t`, `b = t + d`.
  have hpart1 :
      (∑ t ∈ Finset.range (2 * m - d),
        let a := min t ((t + d) % (2 * m))
        let b := max t ((t + d) % (2 * m))
        ((gStep m a b (p + 1) : ℤ) - 2 * (gStep m a b p : ℤ) + (gStep m a b (p - 1) : ℤ))) =
      (if p ≤ 2 * m - d then (2 * m : ℤ) - p + 1 - 2 * d else 0) +
      (if 2 ≤ p ∧ p ≤ 2 * m - d + 1 then -((p : ℤ) - 1) else 0) +
      (if d + 1 ≤ p ∧ p ≤ 2 * m then -(2 * (m : ℤ)) + p - 1 else 0) +
      (if d + 2 ≤ p ∧ p ≤ 2 * m + 1 then (p : ℤ) - 1 - 2 * d else 0) := by
    have hterm : ∀ t ∈ Finset.range (2 * m - d),
        (let a := min t ((t + d) % (2 * m))
         let b := max t ((t + d) % (2 * m))
         ((gStep m a b (p + 1) : ℤ) - 2 * (gStep m a b p : ℤ) + (gStep m a b (p - 1) : ℤ))) =
        (if p = t + 1 then (2 * m : ℤ) - 2 * (t + d) + t else 0) +
        (if p = t + 2 then -((t : ℤ) + 1) else 0) +
        (if p = t + d + 1 then -((2 * m : ℤ) - (t + d)) else 0) +
        (if p = t + d + 2 then 2 * (t : ℤ) + 1 - (t + d) else 0) := by
      intro t ht
      have ht' := Finset.mem_range.mp ht
      have hmod : (t + d) % (2 * m) = t + d := Nat.mod_eq_of_lt (by omega)
      have hmin : min t ((t + d) % (2 * m)) = t := by rw [hmod]; omega
      have hmax : max t ((t + d) % (2 * m)) = t + d := by rw [hmod]; omega
      dsimp only
      rw [hmin, hmax, gStep_second_diff (by omega) (by omega) hp1 hp2]
      push_cast; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_add_distrib]
    have s1 : (∑ t ∈ Finset.range (2 * m - d),
        if p = t + 1 then (2 * m : ℤ) - 2 * (t + d) + t else 0) =
        if p ≤ 2 * m - d then (2 * m : ℤ) - p + 1 - 2 * d else 0 := by
      have h1 : ∀ t ∈ Finset.range (2 * m - d),
          (if p = t + 1 then (2 * m : ℤ) - 2 * (t + d) + t else 0) =
          (if t = p - 1 then (2 * m : ℤ) - p + 1 - 2 * d else 0) := by
        intro t _; split_ifs with h1 h2 <;> omega
      rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq']
      simp only [Finset.mem_range]; split_ifs <;> omega
    have s2 : (∑ t ∈ Finset.range (2 * m - d),
        if p = t + 2 then -((t : ℤ) + 1) else 0) =
        if 2 ≤ p ∧ p ≤ 2 * m - d + 1 then -((p : ℤ) - 1) else 0 := by
      have h2 : ∀ t ∈ Finset.range (2 * m - d),
          (if p = t + 2 then -((t : ℤ) + 1) else 0) =
          (if 2 ≤ p ∧ t = p - 2 then -((p : ℤ) - 1) else 0) := by
        intro t _; split_ifs with h1 h2 <;> omega
      rw [Finset.sum_congr rfl h2]
      by_cases hp2' : 2 ≤ p
      · simp only [hp2', true_and, Finset.sum_ite_eq', Finset.mem_range]
        split_ifs <;> omega
      · simp only [hp2', false_and, ↓reduceIte, Finset.sum_const_zero]
    have s3 : (∑ t ∈ Finset.range (2 * m - d),
        if p = t + d + 1 then -((2 * m : ℤ) - (t + d)) else 0) =
        if d + 1 ≤ p ∧ p ≤ 2 * m then -(2 * (m : ℤ)) + p - 1 else 0 := by
      have h3 : ∀ t ∈ Finset.range (2 * m - d),
          (if p = t + d + 1 then -((2 * m : ℤ) - (t + d)) else 0) =
          (if d + 1 ≤ p ∧ t = p - d - 1 then -(2 * (m : ℤ)) + p - 1 else 0) := by
        intro t _; split_ifs with h1 h2 <;> omega
      rw [Finset.sum_congr rfl h3]
      by_cases hpd : d + 1 ≤ p
      · simp only [hpd, true_and, Finset.sum_ite_eq', Finset.mem_range]
        split_ifs <;> omega
      · simp only [hpd, false_and, ↓reduceIte, Finset.sum_const_zero]
    have s4 : (∑ t ∈ Finset.range (2 * m - d),
        if p = t + d + 2 then 2 * (t : ℤ) + 1 - (t + d) else 0) =
        if d + 2 ≤ p ∧ p ≤ 2 * m + 1 then (p : ℤ) - 1 - 2 * d else 0 := by
      have h4 : ∀ t ∈ Finset.range (2 * m - d),
          (if p = t + d + 2 then 2 * (t : ℤ) + 1 - (t + d) else 0) =
          (if d + 2 ≤ p ∧ t = p - d - 2 then (p : ℤ) - 1 - 2 * d else 0) := by
        intro t _; split_ifs with h1 h2 <;> omega
      rw [Finset.sum_congr rfl h4]
      by_cases hpd : d + 2 ≤ p
      · simp only [hpd, true_and, Finset.sum_ite_eq', Finset.mem_range]
        split_ifs <;> omega
      · simp only [hpd, false_and, ↓reduceIte, Finset.sum_const_zero]
    rw [s1, s2, s3, s4]
  -- Part 2: `2m - d ≤ t < 2m`, `a = t + d - 2m`, `b = t` (biject via `s = t + d - 2m ∈ range d`).
  have hpart2 :
      (∑ t ∈ Finset.Ico (2 * m - d) (2 * m),
        let a := min t ((t + d) % (2 * m))
        let b := max t ((t + d) % (2 * m))
        ((gStep m a b (p + 1) : ℤ) - 2 * (gStep m a b p : ℤ) + (gStep m a b (p - 1) : ℤ))) =
      (if p ≤ d then -(2 * (m : ℤ)) - p + 1 + 2 * d else 0) +
      (if 2 ≤ p ∧ p ≤ d + 1 then -((p : ℤ) - 1) else 0) +
      (if 2 * m - d + 1 ≤ p ∧ p ≤ 2 * m then -(2 * (m : ℤ)) + p - 1 else 0) +
      (if 2 * m - d + 2 ≤ p ∧ p ≤ 2 * m + 1 then (p : ℤ) - 1 - 4 * m + 2 * d else 0) := by
    have hbij :
        (∑ t ∈ Finset.Ico (2 * m - d) (2 * m),
          let a := min t ((t + d) % (2 * m))
          let b := max t ((t + d) % (2 * m))
          ((gStep m a b (p + 1) : ℤ) - 2 * (gStep m a b p : ℤ) + (gStep m a b (p - 1) : ℤ))) =
        ∑ s ∈ Finset.range d,
          ((if p = s + 1 then (2 * m : ℤ) - 2 * ((s : ℤ) + (2 * m - d : ℕ)) + s else 0) +
           (if p = s + 2 then -((s : ℤ) + 1) else 0) +
           (if p = s + (2 * m - d) + 1 then -((2 * m : ℤ) - ((s : ℤ) + (2 * m - d : ℕ))) else 0) +
           (if p = s + (2 * m - d) + 2 then 2 * (s : ℤ) + 1 - ((s : ℤ) + (2 * m - d : ℕ)) else 0)) := by
      refine Finset.sum_bij (fun t _ => t + d - 2 * m)
        (fun t ht => by rw [Finset.mem_Ico] at ht; rw [Finset.mem_range]; omega)
        (fun t₁ h1 t₂ h2 heq => by rw [Finset.mem_Ico] at h1 h2; omega)
        (fun s hs => ⟨s + (2 * m - d), by rw [Finset.mem_range] at hs; rw [Finset.mem_Ico]; omega,
          by rw [Finset.mem_range] at hs; omega⟩)
        (fun t ht => by
          rw [Finset.mem_Ico] at ht
          have hsub : (t + d) % (2 * m) = t + d - 2 * m :=
            mod_sub_of_le_of_lt (by omega) (by omega)
          have hmin : min t ((t + d) % (2 * m)) = t + d - 2 * m := by rw [hsub]; omega
          have hmax : max t ((t + d) % (2 * m)) = t + d - 2 * m + (2 * m - d) := by rw [hsub]; omega
          dsimp only
          rw [hmin, hmax, gStep_second_diff (by omega) (by omega) hp1 hp2]
          push_cast; ring)
    rw [hbij, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have s1 : (∑ s ∈ Finset.range d,
        if p = s + 1 then (2 * m : ℤ) - 2 * ((s : ℤ) + (2 * m - d : ℕ)) + s else 0) =
        if p ≤ d then -(2 * (m : ℤ)) - p + 1 + 2 * d else 0 := by
      have h1 : ∀ s ∈ Finset.range d,
          (if p = s + 1 then (2 * m : ℤ) - 2 * ((s : ℤ) + (2 * m - d : ℕ)) + s else 0) =
          (if s = p - 1 then -(2 * (m : ℤ)) - p + 1 + 2 * d else 0) := by
        intro s _; split_ifs with h1 h2 <;> omega
      rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq']
      simp only [Finset.mem_range]; split_ifs <;> omega
    have s2 : (∑ s ∈ Finset.range d,
        if p = s + 2 then -((s : ℤ) + 1) else 0) =
        if 2 ≤ p ∧ p ≤ d + 1 then -((p : ℤ) - 1) else 0 := by
      have h2 : ∀ s ∈ Finset.range d,
          (if p = s + 2 then -((s : ℤ) + 1) else 0) =
          (if 2 ≤ p ∧ s = p - 2 then -((p : ℤ) - 1) else 0) := by
        intro s _; split_ifs with h1 h2 <;> omega
      rw [Finset.sum_congr rfl h2]
      by_cases hp2' : 2 ≤ p
      · simp only [hp2', true_and, Finset.sum_ite_eq', Finset.mem_range]
        split_ifs <;> omega
      · simp only [hp2', false_and, ↓reduceIte, Finset.sum_const_zero]
    have s3 : (∑ s ∈ Finset.range d,
        if p = s + (2 * m - d) + 1 then -((2 * m : ℤ) - ((s : ℤ) + (2 * m - d : ℕ))) else 0) =
        if 2 * m - d + 1 ≤ p ∧ p ≤ 2 * m then -(2 * (m : ℤ)) + p - 1 else 0 := by
      have h3 : ∀ s ∈ Finset.range d,
          (if p = s + (2 * m - d) + 1 then -((2 * m : ℤ) - ((s : ℤ) + (2 * m - d : ℕ))) else 0) =
          (if 2 * m - d + 1 ≤ p ∧ s = p - (2 * m - d) - 1 then -(2 * (m : ℤ)) + p - 1 else 0) := by
        intro s _; split_ifs with h1 h2 <;> omega
      rw [Finset.sum_congr rfl h3]
      by_cases hpd : 2 * m - d + 1 ≤ p
      · simp only [hpd, true_and, Finset.sum_ite_eq', Finset.mem_range]
        split_ifs <;> omega
      · simp only [hpd, false_and, ↓reduceIte, Finset.sum_const_zero]
    have s4 : (∑ s ∈ Finset.range d,
        if p = s + (2 * m - d) + 2 then 2 * (s : ℤ) + 1 - ((s : ℤ) + (2 * m - d : ℕ)) else 0) =
        if 2 * m - d + 2 ≤ p ∧ p ≤ 2 * m + 1 then (p : ℤ) - 1 - 4 * m + 2 * d else 0 := by
      have h4 : ∀ s ∈ Finset.range d,
          (if p = s + (2 * m - d) + 2 then 2 * (s : ℤ) + 1 - ((s : ℤ) + (2 * m - d : ℕ)) else 0) =
          (if 2 * m - d + 2 ≤ p ∧ s = p - (2 * m - d) - 2 then (p : ℤ) - 1 - 4 * m + 2 * d else 0) := by
        intro s _; split_ifs with h1 h2 <;> omega
      rw [Finset.sum_congr rfl h4]
      by_cases hpd : 2 * m - d + 2 ≤ p
      · simp only [hpd, true_and, Finset.sum_ite_eq', Finset.mem_range]
        split_ifs <;> omega
      · simp only [hpd, false_and, ↓reduceIte, Finset.sum_const_zero]
    rw [s1, s2, s3, s4]
  rw [hpart1, hpart2, hfOrb]
  split_ifs <;> omega

/-- Scaled Bernstein polynomial `B_N(a)(X) = ∑_{p=0}^N (a_p / (p!(N-p)!)) X^p (1 - X)^{N-p}`. -/
noncomputable def bernPoly (N : ℕ) (a : ℕ → ℝ) : ℝ[X] :=
  ∑ p ∈ Finset.range (N + 1),
    Polynomial.C (a p / (p.factorial * (N - p).factorial : ℝ)) * X ^ p * (1 - X) ^ (N - p)

/-- **Exact First-Derivative Identity for `bernPoly`** (NO boundary conditions needed!):
    `(bernPoly (N + 1) a).derivative = bernPoly N (fun p => a (p + 1) - a p)`. -/
theorem bernPoly_deriv (N : ℕ) (a : ℕ → ℝ) :
    (bernPoly (N + 1) a).derivative = bernPoly N (fun p => a (p + 1) - a p) := by
  unfold bernPoly
  rw [map_sum]
  have hterm : ∀ p ∈ Finset.range (N + 1 + 1),
      (Polynomial.C (a p / (p.factorial * (N + 1 - p).factorial : ℝ)) * X ^ p * (1 - X) ^ (N + 1 - p)).derivative =
      (if 1 ≤ p then Polynomial.C (a p / ((p - 1).factorial * (N + 1 - p).factorial : ℝ)) *
          X ^ (p - 1) * (1 - X) ^ (N + 1 - p) else 0) -
      (if p ≤ N then Polynomial.C (a p / (p.factorial * (N - p).factorial : ℝ)) *
          X ^ p * (1 - X) ^ (N - p) else 0) := by
    intro p hp
    have hp_le : p ≤ N + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
    rw [mul_assoc, Polynomial.derivative_C_mul, Polynomial.derivative_mul,
        Polynomial.derivative_X_pow, Polynomial.derivative_pow]
    have hderiv_1sub : (1 - X : ℝ[X]).derivative = -1 := by simp
    rw [hderiv_1sub]
    by_cases hp0 : p = 0
    · subst hp0
      have hfac : ((N + 1).factorial : ℝ) = ((N + 1 : ℕ) : ℝ) * (N.factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hN1 : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hNf : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
      simp only [pow_zero, Nat.cast_zero, map_zero, zero_mul, zero_add, Nat.sub_zero,
        show ¬ (1 ≤ 0) by omega, ↓reduceIte, Nat.zero_le, Nat.factorial_zero, Nat.cast_one,
        one_mul, mul_one, mul_neg, Nat.add_sub_cancel, zero_sub]
      have hc : a 0 / ((N + 1).factorial : ℝ) * ((N + 1 : ℕ) : ℝ) = a 0 / (N.factorial : ℝ) := by
        rw [hfac]; field_simp
      calc -(Polynomial.C (a 0 / ((N + 1).factorial : ℝ)) * (Polynomial.C ((N + 1 : ℕ) : ℝ) * (1 - X) ^ N))
          = -(Polynomial.C (a 0 / ((N + 1).factorial : ℝ) * ((N + 1 : ℕ) : ℝ)) * (1 - X) ^ N) := by
            rw [C_mul]; ring
        _ = -(Polynomial.C (a 0 / (N.factorial : ℝ)) * (1 - X) ^ N) := by rw [hc]
    · by_cases hpN : p = N + 1
      · subst hpN
        have hfac : ((N + 1).factorial : ℝ) = ((N + 1 : ℕ) : ℝ) * (N.factorial : ℝ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        have hN1 : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hNf : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
        simp only [Nat.sub_self, pow_zero, Nat.cast_zero, map_zero, zero_mul, mul_zero, add_zero,
          Nat.succ_le_succ_iff, Nat.zero_le, ↓reduceIte, show ¬ (N + 1 ≤ N) by omega,
          sub_zero, Nat.factorial_zero, Nat.cast_one, mul_one, Nat.add_sub_cancel]
        have hc : a (N + 1) / ((N + 1).factorial : ℝ) * ((N + 1 : ℕ) : ℝ) =
            a (N + 1) / (N.factorial : ℝ) := by
          rw [hfac]; field_simp
        calc Polynomial.C (a (N + 1) / ((N + 1).factorial : ℝ)) * (Polynomial.C ((N + 1 : ℕ) : ℝ) * X ^ N)
            = Polynomial.C (a (N + 1) / ((N + 1).factorial : ℝ) * ((N + 1 : ℕ) : ℝ)) * X ^ N := by
              rw [C_mul]; ring
          _ = Polynomial.C (a (N + 1) / (N.factorial : ℝ)) * X ^ N := by rw [hc]
      · have hp1 : 1 ≤ p := by omega
        have hpleN : p ≤ N := by omega
        have hsub1 : N + 1 - p = (N - p) + 1 := by omega
        have hfp : (p.factorial : ℝ) = (p : ℝ) * ((p - 1).factorial : ℝ) := by
          obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
          rw [Nat.factorial_succ]; simp
        have hfq : ((N + 1 - p).factorial : ℝ) = ((N + 1 - p : ℕ) : ℝ) * ((N - p).factorial : ℝ) := by
          rw [hsub1, Nat.factorial_succ]; push_cast; ring
        have hp_ne : (p : ℝ) ≠ 0 := by positivity
        have hq_ne : ((N + 1 - p : ℕ) : ℝ) ≠ 0 := by
          have : 0 < N + 1 - p := by omega
          positivity
        have hfp1_ne : ((p - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hfq1_ne : ((N - p).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        simp only [hp1, hpleN, ↓reduceIte, hsub1, Nat.add_sub_cancel]
        rw [mul_add]
        have hA : Polynomial.C (a p / (p.factorial * ((N - p + 1).factorial : ℝ))) *
            (Polynomial.C (p : ℝ) * X ^ (p - 1) * (1 - X) ^ (N - p + 1)) =
            Polynomial.C (a p / ((p - 1).factorial * ((N - p + 1).factorial : ℝ))) *
              X ^ (p - 1) * (1 - X) ^ (N - p + 1) := by
          have hc : a p / (p.factorial * ((N - p + 1).factorial : ℝ)) * (p : ℝ) =
              a p / ((p - 1).factorial * ((N - p + 1).factorial : ℝ)) := by
            rw [hfp]; field_simp
          calc _ = Polynomial.C (a p / (p.factorial * ((N - p + 1).factorial : ℝ)) * (p : ℝ)) *
                    X ^ (p - 1) * (1 - X) ^ (N - p + 1) := by rw [C_mul]; ring
            _ = _ := by rw [hc]
        have hB : Polynomial.C (a p / (p.factorial * ((N - p + 1).factorial : ℝ))) *
            (X ^ p * (Polynomial.C ((N - p + 1 : ℕ) : ℝ) * (1 - X) ^ (N - p) * -1)) =
            -(Polynomial.C (a p / (p.factorial * ((N - p).factorial : ℝ))) *
              X ^ p * (1 - X) ^ (N - p)) := by
          have hc : a p / (p.factorial * ((N - p + 1).factorial : ℝ)) * ((N - p + 1 : ℕ) : ℝ) =
              a p / (p.factorial * ((N - p).factorial : ℝ)) := by
            rw [← hsub1, hfq]; field_simp
          calc _ = -(Polynomial.C (a p / (p.factorial * ((N - p + 1).factorial : ℝ)) *
                    ((N - p + 1 : ℕ) : ℝ)) * X ^ p * (1 - X) ^ (N - p)) := by rw [C_mul]; ring
            _ = _ := by rw [hc]
        rw [hA, hB, ← sub_eq_add_neg]
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
  -- Reindex the first sum (`p = q + 1`, `q ∈ range (N + 1)`) and drop `p = N + 1` in the second sum!
  have hS1 : ∑ p ∈ Finset.range (N + 1 + 1),
      (if 1 ≤ p then Polynomial.C (a p / ((p - 1).factorial * (N + 1 - p).factorial : ℝ)) *
        X ^ (p - 1) * (1 - X) ^ (N + 1 - p) else 0) =
      ∑ q ∈ Finset.range (N + 1),
        Polynomial.C (a (q + 1) / (q.factorial * (N - q).factorial : ℝ)) * X ^ q * (1 - X) ^ (N - q) := by
    rw [Finset.sum_range_succ']
    simp only [show ¬ (1 ≤ 0) by omega, ↓reduceIte, add_zero, Nat.succ_le_succ_iff, Nat.zero_le,
      Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun q _ => by rw [Nat.succ_sub_succ_eq_sub]
  have hS2 : ∑ p ∈ Finset.range (N + 1 + 1),
      (if p ≤ N then Polynomial.C (a p / (p.factorial * (N - p).factorial : ℝ)) *
        X ^ p * (1 - X) ^ (N - p) else 0) =
      ∑ q ∈ Finset.range (N + 1),
        Polynomial.C (a q / (q.factorial * (N - q).factorial : ℝ)) * X ^ q * (1 - X) ^ (N - q) := by
    rw [Finset.sum_range_succ]
    simp only [show ¬ (N + 1 ≤ N) by omega, ↓reduceIte, add_zero]
    refine Finset.sum_congr rfl fun q hq => by
      have : q ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
      simp [this]
  rw [hS1, hS2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [sub_div, C_sub]; ring

/-- Second derivative of `bernPoly`: applies `bernPoly_deriv` twice! -/
theorem bernPoly_second_deriv (N : ℕ) (a : ℕ → ℝ) :
    (bernPoly (N + 2) a).derivative.derivative =
      bernPoly N (fun p => a (p + 2) - 2 * a (p + 1) + a p) := by
  rw [bernPoly_deriv, bernPoly_deriv]
  congr 1; funext p; ring

/-- Exact polynomial antiderivative with constant term 0. -/
noncomputable def polyInt (P : ℝ[X]) : ℝ[X] :=
  ∑ k ∈ P.support, Polynomial.C (P.coeff k / (k + 1 : ℝ)) * X ^ (k + 1)

lemma polyInt_eval_zero (P : ℝ[X]) : (polyInt P).eval 0 = 0 := by
  unfold polyInt
  rw [← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_eq_zero fun k _ => by simp

lemma polyInt_derivative (P : ℝ[X]) : (polyInt P).derivative = P := by
  unfold polyInt
  rw [map_sum]
  have hterm : ∀ k ∈ P.support,
      (Polynomial.C (P.coeff k / (k + 1 : ℝ)) * X ^ (k + 1)).derivative =
      Polynomial.C (P.coeff k) * X ^ k := by
    intro k _
    rw [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow, Nat.add_sub_cancel,
        ← mul_assoc, ← C_mul]
    have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hc : P.coeff k / ((k : ℝ) + 1) * ((k + 1 : ℕ) : ℝ) = P.coeff k := by
      push_cast; field_simp
    rw [hc]
  rw [Finset.sum_congr rfl hterm]
  exact P.as_sum_support_C_mul_X_pow.symm

/-- **Green's Function Polynomials `G m : ℝ[X]`**:
    `G 0 = 1`, and for `m ≥ 0`, `G (m + 1)'' = -2 * G m` with `G (m + 1) (0) = G (m + 1) (1) = 0`. -/
noncomputable def G : ℕ → ℝ[X]
  | 0 => 1
  | m + 1 =>
    let H := polyInt (polyInt ((-2 : ℝ) • G m))
    H - Polynomial.C (H.eval 1) * X

lemma G_zero : G 0 = 1 := rfl

lemma G_eval_zero (m : ℕ) : (G (m + 1)).eval 0 = 0 := by
  simp [G, polyInt_eval_zero]

lemma G_eval_one (m : ℕ) : (G (m + 1)).eval 1 = 0 := by
  simp [G]

lemma G_second_deriv (m : ℕ) : (G (m + 1)).derivative.derivative = (-2 : ℝ) • G m := by
  simp only [G, map_sub, Polynomial.derivative_C_mul, Polynomial.derivative_X, mul_one,
    polyInt_derivative, Polynomial.derivative_C, sub_zero]

lemma G_one : G 1 = X * (1 - X) := by
  have h1 : ((-2 : ℝ) • G 0) = Polynomial.C (-2 : ℝ) := by
    rw [G_zero, smul_eq_C_mul, mul_one]
  have hp1 : polyInt (Polynomial.C (-2 : ℝ)) = Polynomial.C (-2 : ℝ) * X := by
    unfold polyInt
    have hsupp : (Polynomial.C (-2 : ℝ)).support = {0} := by
      rw [Polynomial.support_C]; simp
    rw [hsupp, Finset.sum_singleton]; simp
  have hp2 : polyInt (Polynomial.C (-2 : ℝ) * X) = Polynomial.C (-1 : ℝ) * X ^ 2 := by
    unfold polyInt
    have hsupp : (Polynomial.C (-2 : ℝ) * X).support = {1} := by
      ext k; simp only [Polynomial.mem_support_iff, Finset.mem_singleton, Polynomial.coeff_C_mul,
        Polynomial.coeff_X]
      by_cases hk : k = 1 <;> simp [hk, Ne.symm]
    rw [hsupp, Finset.sum_singleton]
    norm_num
  show (let H := polyInt (polyInt ((-2 : ℝ) • G 0)); H - Polynomial.C (H.eval 1) * X) = X * (1 - X)
  rw [h1, hp1, hp2]
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    one_pow, mul_one, map_neg, map_one, Polynomial.eval_neg, Polynomial.eval_one]
  ring

/-- **BVP Uniqueness for Polynomials**: if `P'' = 0` and `P(0) = P(1) = 0`, then `P = 0`. -/
theorem poly_bvp_unique {P : ℝ[X]} (hd2 : P.derivative.derivative = 0)
    (h0 : P.eval 0 = 0) (h1 : P.eval 1 = 0) : P = 0 := by
  have hcoeff_ge2 : ∀ k ≥ 2, P.coeff k = 0 := by
    intro k hk
    have h := congr_arg (fun Q : ℝ[X] => Q.coeff (k - 2)) hd2
    rw [Polynomial.coeff_derivative, Polynomial.coeff_derivative, Polynomial.coeff_zero] at h
    have hsub2 : k - 2 + 1 + 1 = k := by omega
    rw [hsub2] at h
    have hne1 : ((k - 2 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    have hne2 : ((k - 2 + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    rcases mul_eq_zero.mp h with h3 | h4
    · rcases mul_eq_zero.mp h3 with hc | hk0
      · exact hc
      · exact absurd hk0 hne2
    · exact absurd h4 hne1
  have hP_lin : P = Polynomial.C (P.coeff 0) + Polynomial.C (P.coeff 1) * X := by
    ext k
    rcases k with _ | _ | k
    · simp
    · simp
    · rw [hcoeff_ge2 (k + 2) (by omega)]; simp
  have hc0 : P.coeff 0 = 0 := by simpa [Polynomial.coeff_zero_eq_eval_zero] using h0
  have hc1 : P.coeff 1 = 0 := by
    rw [hP_lin, hc0] at h1; simpa using h1
  rw [hP_lin, hc0, hc1]; simp

/-- Symmetry of `G m`: `(G m).comp (1 - X) = G m` for ALL `m : ℕ`! -/
theorem G_comp_one_sub (m : ℕ) : (G m).comp (1 - X) = G m := by
  induction m with
  | zero => simp [G_zero]
  | succ m ih =>
    apply sub_eq_zero.mp
    apply poly_bvp_unique
    · rw [map_sub, map_sub]
      have hd1 : ((G (m + 1)).comp (1 - X)).derivative = -((G (m + 1)).derivative.comp (1 - X)) := by
        rw [Polynomial.derivative_comp]; simp
      have hd2 : ((G (m + 1)).comp (1 - X)).derivative.derivative =
          (G (m + 1)).derivative.derivative.comp (1 - X) := by
        rw [hd1, map_neg, Polynomial.derivative_comp]; simp
      rw [hd2, G_second_deriv, Polynomial.smul_comp, ih, sub_self]
    · simp [Polynomial.eval_comp, G_eval_one, G_eval_zero]
    · simp [Polynomial.eval_comp, G_eval_one, G_eval_zero]

lemma G_eval_symm (m : ℕ) (x : ℝ) : (G m).eval (1 - x) = (G m).eval x := by
  have h := congr_arg (fun P : ℝ[X] => P.eval x) (G_comp_one_sub m)
  simpa [Polynomial.eval_comp] using h

lemma G_deriv_symm (m : ℕ) (x : ℝ) : (G m).derivative.eval (1 - x) = -(G m).derivative.eval x := by
  have h := congr_arg (fun P : ℝ[X] => P.derivative.eval x) (G_comp_one_sub m)
  rw [Polynomial.derivative_comp] at h
  simp only [Polynomial.derivative_sub, Polynomial.derivative_one, Polynomial.derivative_X,
    zero_sub, Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_comp,
    Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X] at h
  linarith

lemma G_deriv_half (m : ℕ) : (G m).derivative.eval (1 / 2) = 0 := by
  have h := G_deriv_symm m (1 / 2)
  have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [hhalf] at h
  linarith

/-- **Combinatorial Identification Theorem**: if a sequence of functions `f : ℕ → ℕ → ℝ` satisfies
    `f 0 0 = 1`, `f (m+1) 0 = 0`, `f (m+1) (2*m+2) = 0`, and
    `f (m+1) (p+2) - 2*f (m+1) (p+1) + f (m+1) p = -2 * f m p`, then `bernPoly (2*m) (f m) = G m`! -/
theorem bernPoly_eq_G_of_second_diff (f : ℕ → ℕ → ℝ)
    (hf0 : f 0 0 = 1)
    (hbd0 : ∀ m, f (m + 1) 0 = 0)
    (hbd1 : ∀ m, f (m + 1) (2 * m + 2) = 0)
    (hrec : ∀ m p, p ≤ 2 * m → f (m + 1) (p + 2) - 2 * f (m + 1) (p + 1) + f (m + 1) p = -2 * f m p) :
    ∀ m, bernPoly (2 * m) (f m) = G m := by
  intro m
  induction m with
  | zero =>
    unfold bernPoly
    simp [G_zero, hf0]
  | succ m ih =>
    apply sub_eq_zero.mp
    apply poly_bvp_unique
    · rw [map_sub, map_sub, G_second_deriv]
      have h2m : 2 * (m + 1) = 2 * m + 2 := by omega
      rw [h2m, bernPoly_second_deriv]
      have heq : bernPoly (2 * m) (fun p => f (m + 1) (p + 2) - 2 * f (m + 1) (p + 1) + f (m + 1) p) =
          (-2 : ℝ) • bernPoly (2 * m) (f m) := by
        unfold bernPoly
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun p hp => ?_
        have hple : p ≤ 2 * m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
        dsimp only
        rw [hrec m p hple, mul_div_assoc, C_mul, smul_eq_C_mul]; ring
      rw [heq, ih, sub_self]
    · rw [Polynomial.eval_sub, G_eval_zero, sub_zero]
      unfold bernPoly
      rw [← Polynomial.coe_evalRingHom, map_sum]
      refine Finset.sum_eq_zero fun p _ => ?_
      cases p with
      | zero => simp [hbd0 m]
      | succ p => simp [zero_pow (Nat.succ_ne_zero p)]
    · rw [Polynomial.eval_sub, G_eval_one, sub_zero]
      unfold bernPoly
      rw [← Polynomial.coe_evalRingHom, map_sum]
      refine Finset.sum_eq_zero fun p hp => ?_
      have hple : p ≤ 2 * (m + 1) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
      by_cases hpeq : p = 2 * (m + 1)
      · subst hpeq; simp [show 2 * (m + 1) = 2 * m + 2 by omega, hbd1 m]
      · have hpos : 2 * (m + 1) - p ≠ 0 := by omega
        simp [zero_pow hpos]

end GreenPolynomials

/-! ## Section 4: 1D Wronskian Positivity, Chebyshev Bound, and Master Spider-vs-Path Inequality -/

section MasterInequality

/-- Every real polynomial is differentiable everywhere with derivative `P.derivative.eval x`. -/
lemma hasDerivAt_poly_eval (P : ℝ[X]) (x : ℝ) :
    HasDerivAt (fun t => P.eval t) (P.derivative.eval x) x := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
    have h : HasDerivAt (fun t => p.eval t + q.eval t) (p.derivative.eval x + q.derivative.eval x) x :=
      ihp.add ihq
    simpa only [Polynomial.eval_add, map_add] using h
  | monomial n a =>
    have hpow : HasDerivAt (fun t : ℝ => t ^ n) ((n : ℝ) * x ^ (n - 1)) x := hasDerivAt_pow n x
    have hmul : HasDerivAt (fun t : ℝ => a * t ^ n) (a * ((n : ℝ) * x ^ (n - 1))) x :=
      hpow.const_mul a
    simpa [Polynomial.eval_monomial, Polynomial.derivative_monomial, mul_comm, mul_left_comm, mul_assoc] using hmul

lemma continuous_poly_eval (P : ℝ[X]) : Continuous (fun t => P.eval t) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_poly_eval P x).continuousAt

/-- Fundamental Theorem of Calculus for real polynomials on `[a, b]`. -/
lemma integral_poly_deriv (P : ℝ[X]) (a b : ℝ) :
    ∫ t in a..b, P.derivative.eval t = P.eval b - P.eval a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hasDerivAt_poly_eval P x)
    ((continuous_poly_eval P.derivative).intervalIntegrable a b)

/-- Exact Beta integral `∫_0^1 t^a (1 - t)^b dt = a! b! / (a + b + 1)!`. -/
theorem beta_integral_eq (a b : ℕ) :
    ∫ t in (0 : ℝ)..1, t ^ a * (1 - t) ^ b =
      (a.factorial * b.factorial : ℝ) / ((a + b + 1).factorial : ℝ) := by
  induction a generalizing b with
  | zero =>
    let P : ℝ[X] := Polynomial.C (-(1 / ((b + 1 : ℕ) : ℝ))) * (1 - X) ^ (b + 1)
    have hd : ∀ t : ℝ, P.derivative.eval t = (1 - t) ^ b := by
      intro t
      have h1 : P.derivative = (1 - X : ℝ[X]) ^ b := by
        simp only [P, Polynomial.derivative_C_mul, Polynomial.derivative_pow, Nat.add_sub_cancel]
        have hd1 : (1 - X : ℝ[X]).derivative = -1 := by simp
        rw [hd1]
        have hb1 : ((b + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hc : -(1 / ((b + 1 : ℕ) : ℝ)) * ((b + 1 : ℕ) : ℝ) = -1 := by field_simp
        calc Polynomial.C (-(1 / ((b + 1 : ℕ) : ℝ))) * (Polynomial.C ((b + 1 : ℕ) : ℝ) * (1 - X) ^ b * -1)
            = -(Polynomial.C (-(1 / ((b + 1 : ℕ) : ℝ)) * ((b + 1 : ℕ) : ℝ)) * (1 - X) ^ b) := by
              rw [C_mul]; ring
          _ = (1 - X) ^ b := by rw [hc]; simp
      rw [h1]; simp
    have hint := integral_poly_deriv P 0 1
    simp_rw [hd] at hint
    have hP0 : P.eval 0 = -(1 / ((b + 1 : ℕ) : ℝ)) := by simp [P]
    have hP1 : P.eval 1 = 0 := by simp [P, zero_pow (Nat.succ_ne_zero b)]
    rw [hP1, hP0] at hint
    have hfac : ((b + 1).factorial : ℝ) = ((b + 1 : ℕ) : ℝ) * (b.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hbf : (b.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero b)
    have hb1 : ((b + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, zero_add]
    rw [hint, hfac]; field_simp; ring
  | succ a ih =>
    let P : ℝ[X] := X ^ (a + 1) * (1 - X) ^ (b + 1)
    have hd : ∀ t : ℝ, P.derivative.eval t =
        ((a + 1 : ℕ) : ℝ) * (t ^ a * (1 - t) ^ (b + 1)) -
        ((b + 1 : ℕ) : ℝ) * (t ^ (a + 1) * (1 - t) ^ b) := by
      intro t
      have h1 : P.derivative =
          Polynomial.C ((a + 1 : ℕ) : ℝ) * (X ^ a * (1 - X) ^ (b + 1)) -
          Polynomial.C ((b + 1 : ℕ) : ℝ) * (X ^ (a + 1) * (1 - X) ^ b) := by
        simp only [P, Polynomial.derivative_mul, Polynomial.derivative_pow,
          Polynomial.derivative_X, Nat.add_sub_cancel]
        have hd1 : (1 - X : ℝ[X]).derivative = -1 := by simp
        rw [hd1]; ring
      rw [h1]; simp
    have hint := integral_poly_deriv P 0 1
    simp_rw [hd] at hint
    have hP0 : P.eval 0 = 0 := by simp [P, zero_pow (Nat.succ_ne_zero a)]
    have hP1 : P.eval 1 = 0 := by simp [P, zero_pow (Nat.succ_ne_zero b)]
    rw [hP1, hP0, sub_self] at hint
    have hi1 : IntervalIntegrable (fun t : ℝ => ((a + 1 : ℕ) : ℝ) * (t ^ a * (1 - t) ^ (b + 1))) volume 0 1 :=
      (Continuous.mul continuous_const ((continuous_pow a).mul ((continuous_const.sub continuous_id).pow (b + 1)))).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun t : ℝ => ((b + 1 : ℕ) : ℝ) * (t ^ (a + 1) * (1 - t) ^ b)) volume 0 1 :=
      (Continuous.mul continuous_const ((continuous_pow (a + 1)).mul ((continuous_const.sub continuous_id).pow b))).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, ih (b + 1)] at hint
    have hb1 : ((b + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hfa : ((a + 1).factorial : ℝ) = ((a + 1 : ℕ) : ℝ) * (a.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hfb : ((b + 1).factorial : ℝ) = ((b + 1 : ℕ) : ℝ) * (b.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hsum_eq : a + (b + 1) + 1 = a + 1 + b + 1 := by omega
    rw [hsum_eq] at hint
    have hdenom : (((a + 1 + b + 1).factorial : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hmain : ((b + 1 : ℕ) : ℝ) * ∫ t in (0 : ℝ)..1, t ^ (a + 1) * (1 - t) ^ b =
        ((a + 1 : ℕ) : ℝ) * ((a.factorial * (b + 1).factorial : ℝ) / ((a + 1 + b + 1).factorial : ℝ)) := by
      linarith
    apply mul_left_cancel₀ hb1
    rw [hmain, hfa, hfb]; field_simp

/-- Integral representation of `(G (m + 1))'` on `[0, 1/2]`:
    `(G (m + 1))'(x) = 2 * ∫ y in x..(1/2), G m y`. -/
lemma G_deriv_eq_two_integral (m : ℕ) (x : ℝ) :
    (G (m + 1)).derivative.eval x = 2 * ∫ y in x..(1 / 2 : ℝ), (G m).eval y := by
  have h1 := integral_poly_deriv (G (m + 1)).derivative x (1 / 2)
  rw [G_deriv_half, zero_sub, G_second_deriv] at h1
  have h2 : ∫ t in x..(1 / 2 : ℝ), ((-2 : ℝ) • G m).eval t =
      -2 * ∫ t in x..(1 / 2 : ℝ), (G m).eval t := by
    have hpt : ∀ t, ((-2 : ℝ) • G m).eval t = (-2 : ℝ) * (G m).eval t := fun t => by simp
    simp_rw [hpt, intervalIntegral.integral_const_mul]
  rw [h2] at h1
  linarith

/-- Strict positivity and monotonicity of `G m` on `(0, 1/2]` and `(0, 1)` for all `m : ℕ`. -/
theorem G_pos_and_deriv_pos :
    ∀ m : ℕ,
      (∀ x, 0 < x → x < 1 → 0 < (G m).eval x) ∧
      (∀ x, 0 ≤ x → x ≤ 1 → 0 ≤ (G m).eval x) ∧
      (1 ≤ m → ∀ x, 0 < x → x < 1 / 2 → 0 < (G m).derivative.eval x) := by
  intro m
  induction m with
  | zero =>
    refine ⟨fun x _ _ => by simp [G_zero], fun x _ _ => by simp [G_zero], fun h => by omega⟩
  | succ m ih =>
    obtain ⟨hpos_m, hnn_m, _⟩ := ih
    have hderiv_pos : ∀ x, 0 ≤ x → x < 1 / 2 → 0 < (G (m + 1)).derivative.eval x := by
      intro x hx0 hx1
      rw [G_deriv_eq_two_integral]
      have hint_pos : 0 < ∫ y in x..(1 / 2 : ℝ), (G m).eval y := by
        apply intervalIntegral.integral_pos hx1 (continuous_poly_eval (G m)).continuousOn
        · intro y hy; exact hnn_m y (by linarith [hy.1]) (by linarith [hy.2])
        · refine ⟨(x + 1 / 2) / 2, ⟨by linarith, by linarith⟩, hpos_m _ (by linarith) (by linarith)⟩
      linarith
    have hderiv_nn : ∀ x, 0 ≤ x → x ≤ 1 / 2 → 0 ≤ (G (m + 1)).derivative.eval x := by
      intro x hx0 hx1
      rcases lt_or_eq_of_le hx1 with hlt | rfl
      · exact le_of_lt (hderiv_pos x hx0 hlt)
      · rw [G_deriv_half]
    have hval_pos_half : ∀ x, 0 < x → x ≤ 1 / 2 → 0 < (G (m + 1)).eval x := by
      intro x hx0 hx1
      have hftc := integral_poly_deriv (G (m + 1)) 0 x
      rw [G_eval_zero, sub_zero] at hftc
      rw [← hftc]
      apply intervalIntegral.integral_pos hx0 (continuous_poly_eval (G (m + 1)).derivative).continuousOn
      · intro y hy; exact hderiv_nn y (le_of_lt hy.1) (le_trans hy.2 hx1)
      · refine ⟨x / 2, ⟨by linarith, by linarith⟩, hderiv_pos (x / 2) (by linarith) (by linarith)⟩
    have hval_pos : ∀ x, 0 < x → x < 1 → 0 < (G (m + 1)).eval x := by
      intro x hx0 hx1
      by_cases hhalf : x ≤ 1 / 2
      · exact hval_pos_half x hx0 hhalf
      · rw [← G_eval_symm]
        exact hval_pos_half (1 - x) (by linarith) (by linarith)
    have hval_nn : ∀ x, 0 ≤ x → x ≤ 1 → 0 ≤ (G (m + 1)).eval x := by
      intro x hx0 hx1
      rcases eq_or_lt_of_le hx0 with rfl | hgt0
      · rw [G_eval_zero]
      · rcases eq_or_lt_of_le hx1 with rfl | hlt1
        · rw [G_eval_one]
        · exact le_of_lt (hval_pos x hgt0 hlt1)
    exact ⟨hval_pos, hval_nn, fun _ x hx0 hx1 => hderiv_pos x (le_of_lt hx0) hx1⟩

/-- **1D Green-Wronskian Identity**:
    `G_{k+1}(x) - x * G_{k+1}'(x) = 2 * ∫_0^x y * G_k(y) dy`. -/
lemma G_green_identity (k : ℕ) (x : ℝ) :
    (G (k + 1)).eval x - x * (G (k + 1)).derivative.eval x =
      2 * ∫ y in (0 : ℝ)..x, y * (G k).eval y := by
  let P : ℝ[X] := G (k + 1) - X * (G (k + 1)).derivative
  have hderiv : P.derivative = (2 : ℝ) • (X * G k) := by
    simp only [P, map_sub, Polynomial.derivative_mul, Polynomial.derivative_X, one_mul,
      G_second_deriv, smul_eq_C_mul, map_neg]
    ring
  have hftc := integral_poly_deriv P 0 x
  have hP0 : P.eval 0 = 0 := by simp [P, G_eval_zero]
  rw [hP0, sub_zero, hderiv] at hftc
  have hpt : ∀ y, ((2 : ℝ) • (X * G k)).eval y = 2 * (y * (G k).eval y) := fun y => by simp
  simp_rw [hpt, intervalIntegral.integral_const_mul] at hftc
  simpa [P] using hftc.symm

/-- **1D WRONSKIAN STRICT POSITIVITY THEOREM (Elementary 1D Replacement for `TP₂`)**:
    For ALL `0 ≤ r < s` and ALL `x ∈ (0, 1/2)`:
    `W_{r, s}(x) = G_r(x) * G_s'(x) - G_r'(x) * G_s(x) > 0`! -/
theorem wronskian_pos :
    ∀ r s : ℕ, r < s →
      ∀ x : ℝ, 0 < x → x < 1 / 2 →
        0 < (G r).eval x * (G s).derivative.eval x - (G r).derivative.eval x * (G s).eval x := by
  intro r
  induction r with
  | zero =>
    intro s hs x hx0 hx1
    rw [G_zero, Polynomial.derivative_one]
    simp only [Polynomial.eval_one, one_mul, Polynomial.eval_zero, zero_mul, sub_zero]
    exact (G_pos_and_deriv_pos s).2.2 hs x hx0 hx1
  | succ r ih =>
    intro s hs x hx0 hx1
    obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    have hrs' : r < s' := by omega
    -- Step 1: By IH, `G_{s'} / G_r` is strictly increasing on `(0, 1/2]`!
    -- Specifically, for all `0 < y < z ≤ 1/2`, `G_r(y) * G_{s'}(z) - G_{s'}(y) * G_r(z) > 0`!
    have hdet_pos : ∀ y z : ℝ, 0 < y → y < z → z ≤ 1 / 2 →
        0 < (G r).eval y * (G s').eval z - (G s').eval y * (G r).eval z := by
      intro y z hy0 hyz hz1
      have hGr_pos : ∀ t ∈ Set.Icc y z, 0 < (G r).eval t := fun t ht =>
        (G_pos_and_deriv_pos r).1 t (lt_of_lt_of_le hy0 ht.1) (by linarith [ht.2])
      have hderiv_quo : ∀ t ∈ Set.uIcc y z,
          HasDerivAt (fun u => (G s').eval u / (G r).eval u)
            (((G r).eval t * (G s').derivative.eval t - (G r).derivative.eval t * (G s').eval t) /
              ((G r).eval t) ^ 2) t := by
        intro t ht
        rw [Set.uIcc_of_le (le_of_lt hyz)] at ht
        have hne : (G r).eval t ≠ 0 := (hGr_pos t ht).ne'
        have h := (hasDerivAt_poly_eval (G s') t).div (hasDerivAt_poly_eval (G r) t) hne
        convert h using 1; ring
      have hcont_f' : ContinuousOn
          (fun t => ((G r).eval t * (G s').derivative.eval t - (G r).derivative.eval t * (G s').eval t) /
            ((G r).eval t) ^ 2) (Set.Icc y z) := by
        refine ContinuousOn.div ?_ ?_ (fun t ht => pow_ne_zero 2 (hGr_pos t ht).ne')
        · exact ((continuous_poly_eval (G r)).mul (continuous_poly_eval (G s').derivative)).sub
            ((continuous_poly_eval (G r).derivative).mul (continuous_poly_eval (G s'))) |>.continuousOn
        · exact ((continuous_poly_eval (G r)).pow 2).continuousOn
      have hftc : (G s').eval z / (G r).eval z - (G s').eval y / (G r).eval y =
          ∫ t in y..z, ((G r).eval t * (G s').derivative.eval t - (G r).derivative.eval t * (G s').eval t) /
            ((G r).eval t) ^ 2 := by
        symm
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_quo
          (hcont_f'.intervalIntegrable_of_Icc (le_of_lt hyz))
      have hint_pos : 0 < ∫ t in y..z,
          ((G r).eval t * (G s').derivative.eval t - (G r).derivative.eval t * (G s').eval t) /
            ((G r).eval t) ^ 2 := by
        apply intervalIntegral.integral_pos hyz hcont_f'
        · intro t ht
          have hpos_den : 0 < ((G r).eval t) ^ 2 := sq_pos_of_pos (hGr_pos t ⟨le_of_lt ht.1, ht.2⟩)
          rcases lt_or_eq_of_le (le_trans ht.2 hz1) with ht_lt | ht_eq
          · exact le_of_lt (div_pos (ih s' hrs' t (lt_trans hy0 ht.1) ht_lt) hpos_den)
          · have h1 : (G s').derivative.eval t = 0 := by rw [ht_eq]; exact G_deriv_half s'
            have h2 : (G r).derivative.eval t = 0 := by rw [ht_eq]; exact G_deriv_half r
            rw [h1, h2]; simp
        · refine ⟨(y + z) / 2, ⟨by linarith, by linarith⟩, ?_⟩
          exact div_pos (ih s' hrs' _ (by linarith) (by linarith))
            (sq_pos_of_pos (hGr_pos _ ⟨by linarith, by linarith⟩))
      have hdiff_pos : 0 < (G s').eval z / (G r).eval z - (G s').eval y / (G r).eval y := by
        linarith
      have hGy : 0 < (G r).eval y := hGr_pos y ⟨le_refl y, le_of_lt hyz⟩
      have hGz : 0 < (G r).eval z := hGr_pos z ⟨le_of_lt hyz, le_refl z⟩
      have hmul := mul_pos (mul_pos hGy hGz) hdiff_pos
      have halg : (G r).eval y * (G r).eval z *
          ((G s').eval z / (G r).eval z - (G s').eval y / (G r).eval y) =
          (G r).eval y * (G s').eval z - (G s').eval y * (G r).eval z := by
        have h1 : (G r).eval y ≠ 0 := hGy.ne'
        have h2 : (G r).eval z ≠ 0 := hGz.ne'
        field_simp
      linarith
    -- Step 2: Use `G_green_identity` and `G_deriv_eq_two_integral` to express `W_{r+1, s'+1}(x)` as a
    -- strictly positive iterated 1D integral!
    let Ar := ∫ y in (0 : ℝ)..x, y * (G r).eval y
    let As := ∫ y in (0 : ℝ)..x, y * (G s').eval y
    let Br := ∫ z in x..(1 / 2 : ℝ), (G r).eval z
    let Bs := ∫ z in x..(1 / 2 : ℝ), (G s').eval z
    have hGr1 := G_green_identity r x
    have hGs1 := G_green_identity s' x
    have hDr1 := G_deriv_eq_two_integral r x
    have hDs1 := G_deriv_eq_two_integral s' x
    have hW_eq : (G (r + 1)).eval x * (G (s' + 1)).derivative.eval x -
        (G (r + 1)).derivative.eval x * (G (s' + 1)).eval x = 4 * (Ar * Bs - As * Br) := by
      have e1 : (G (r + 1)).eval x = 2 * Ar + x * (G (r + 1)).derivative.eval x := by linarith
      have e2 : (G (s' + 1)).eval x = 2 * As + x * (G (s' + 1)).derivative.eval x := by linarith
      rw [e1, e2, hDr1, hDs1]; ring
    rw [hW_eq]
    have hiter : Ar * Bs - As * Br =
        ∫ y in (0 : ℝ)..x, y * ∫ z in x..(1 / 2 : ℝ),
          ((G r).eval y * (G s').eval z - (G s').eval y * (G r).eval z) := by
      have hi_r : IntervalIntegrable (fun z => (G r).eval z) volume x (1 / 2) :=
        (continuous_poly_eval (G r)).intervalIntegrable _ _
      have hi_s : IntervalIntegrable (fun z => (G s').eval z) volume x (1 / 2) :=
        (continuous_poly_eval (G s')).intervalIntegrable _ _
      have hinner : ∀ y : ℝ,
          y * ∫ z in x..(1 / 2 : ℝ), ((G r).eval y * (G s').eval z - (G s').eval y * (G r).eval z) =
          Bs * (y * (G r).eval y) - Br * (y * (G s').eval y) := by
        intro y
        rw [intervalIntegral.integral_sub (hi_s.const_mul _) (hi_r.const_mul _),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
        dsimp only [Br, Bs]; ring
      simp_rw [hinner]
      have hy_r : IntervalIntegrable (fun y => y * (G r).eval y) volume 0 x :=
        (continuous_id.mul (continuous_poly_eval (G r))).intervalIntegrable _ _
      have hy_s : IntervalIntegrable (fun y => y * (G s').eval y) volume 0 x :=
        (continuous_id.mul (continuous_poly_eval (G s'))).intervalIntegrable _ _
      rw [intervalIntegral.integral_sub (hy_r.const_mul Bs) (hy_s.const_mul Br),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      dsimp only [Ar, As]; ring
    rw [hiter]
    have houter_pos : 0 < ∫ y in (0 : ℝ)..x, y * ∫ z in x..(1 / 2 : ℝ),
        ((G r).eval y * (G s').eval z - (G s').eval y * (G r).eval z) := by
      -- Notice `y ↦ y * (Bs * G r y - Br * G s' y)` is continuous everywhere!
      have hinner_eq : (fun y : ℝ => y * ∫ z in x..(1 / 2 : ℝ),
          ((G r).eval y * (G s').eval z - (G s').eval y * (G r).eval z)) =
          (fun y : ℝ => Bs * (y * (G r).eval y) - Br * (y * (G s').eval y)) := by
        funext y
        have hi_r := (continuous_poly_eval (G r)).intervalIntegrable (μ := volume) x (1 / 2)
        have hi_s := (continuous_poly_eval (G s')).intervalIntegrable (μ := volume) x (1 / 2)
        rw [intervalIntegral.integral_sub (hi_s.const_mul _) (hi_r.const_mul _),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
        dsimp only [Br, Bs]; ring
      have hcont : ContinuousOn (fun y : ℝ => y * ∫ z in x..(1 / 2 : ℝ),
          ((G r).eval y * (G s').eval z - (G s').eval y * (G r).eval z)) (Set.Icc 0 x) := by
        rw [hinner_eq]
        exact ((continuous_const.mul (continuous_id.mul (continuous_poly_eval (G r)))).sub
          (continuous_const.mul (continuous_id.mul (continuous_poly_eval (G s'))))).continuousOn
      have hpt_pos : ∀ y, 0 < y → y < x →
          0 < y * ∫ z in x..(1 / 2 : ℝ), ((G r).eval y * (G s').eval z - (G s').eval y * (G r).eval z) := by
        intro y hy0 hyx
        apply mul_pos hy0
        apply intervalIntegral.integral_pos hx1
        · exact ((continuous_const.mul (continuous_poly_eval (G s'))).sub
            (continuous_const.mul (continuous_poly_eval (G r)))).continuousOn
        · intro z hz; exact le_of_lt (hdet_pos y z hy0 (lt_trans hyx hz.1) hz.2)
        · refine ⟨(x + 1 / 2) / 2, ⟨by linarith, by linarith⟩,
            hdet_pos y _ hy0 (by linarith) (by linarith)⟩
      apply intervalIntegral.integral_pos hx0 hcont
      · intro y hy
        rcases lt_or_eq_of_le hy.2 with hy_lt | hy_eq
        · exact le_of_lt (hpt_pos y hy.1 hy_lt)
        · rw [hy_eq]
          apply mul_nonneg (le_of_lt hx0)
          apply intervalIntegral.integral_nonneg (μ := volume) (le_of_lt hx1)
          intro z hz
          rcases eq_or_lt_of_le hz.1 with hxz_eq | hxz
          · rw [← hxz_eq]; linarith
          · exact le_of_lt (hdet_pos x z hx0 hxz hz.2)
      · exact ⟨x / 2, ⟨by linarith, by linarith⟩, hpt_pos (x / 2) (by linarith) (by linarith)⟩
    linarith

/-- Symmetric integral folding: for any function `f` with `f (1 - t) = f t`,
    `∫ t in 0..1, f t = 2 * ∫ t in 0..(1/2), f t`. -/
lemma integral_zero_one_of_symm {f : ℝ → ℝ} (hf : Continuous f) (hsymm : ∀ t, f (1 - t) = f t) :
    ∫ t in (0 : ℝ)..1, f t = 2 * ∫ t in (0 : ℝ)..(1 / 2 : ℝ), f t := by
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := volume) (0 : ℝ) (1 / 2))
    (hf.intervalIntegrable (μ := volume) (1 / 2) 1)
  have hcomp : ∫ t in (1 / 2 : ℝ)..1, f t = ∫ t in (0 : ℝ)..(1 / 2 : ℝ), f t := by
    have hsub := intervalIntegral.integral_comp_sub_left f (1 : ℝ) (a := (0 : ℝ)) (b := (1 / 2 : ℝ))
    have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    have h2 : (1 : ℝ) - 0 = 1 := by norm_num
    rw [h1, h2] at hsub
    simp_rw [hsymm] at hsub
    exact hsub.symm
  linarith

/-- **Index-Sum Integral Identity**: for ALL `a, b : ℕ`,
    `∫ t in 0..1, G a t * G b t = ∫ t in 0..1, G (a + b) t`. -/
theorem G_prod_integral_eq (a b : ℕ) :
    ∫ t in (0 : ℝ)..1, (G a).eval t * (G b).eval t = ∫ t in (0 : ℝ)..1, (G (a + b)).eval t := by
  induction a generalizing b with
  | zero => simp [G_zero]
  | succ a ih =>
    -- Integrate by parts twice: `∫ G_{a+1} G_b = -(1/2) ∫ G_{a+1} G_{b+1}'' = -(1/2) ∫ G_{a+1}'' G_{b+1} = ∫ G_a G_{b+1}`!
    let P : ℝ[X] := G (a + 1) * (G (b + 1)).derivative - (G (a + 1)).derivative * G (b + 1)
    have hderiv : P.derivative = (-2 : ℝ) • (G (a + 1) * G b - G a * G (b + 1)) := by
      simp only [P, map_sub, Polynomial.derivative_mul, G_second_deriv, smul_eq_C_mul]
      ring
    have hftc := integral_poly_deriv P 0 1
    have hP0 : P.eval 0 = 0 := by simp [P, G_eval_zero]
    have hP1 : P.eval 1 = 0 := by simp [P, G_eval_one]
    rw [hP1, hP0, sub_self, hderiv] at hftc
    have hpt : ∀ t, ((-2 : ℝ) • (G (a + 1) * G b - G a * G (b + 1))).eval t =
        (-2 : ℝ) * ((G (a + 1)).eval t * (G b).eval t - (G a).eval t * (G (b + 1)).eval t) := by
      intro t; simp
    simp_rw [hpt, intervalIntegral.integral_const_mul] at hftc
    have hi1 : IntervalIntegrable (fun t => (G (a + 1)).eval t * (G b).eval t) volume 0 1 :=
      ((continuous_poly_eval (G (a + 1))).mul (continuous_poly_eval (G b))).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun t => (G a).eval t * (G (b + 1)).eval t) volume 0 1 :=
      ((continuous_poly_eval (G a)).mul (continuous_poly_eval (G (b + 1)))).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub hi1 hi2] at hftc
    have hstep : ∫ t in (0 : ℝ)..1, (G (a + 1)).eval t * (G b).eval t =
        ∫ t in (0 : ℝ)..1, (G a).eval t * (G (b + 1)).eval t := by linarith
    rw [hstep, ih (b + 1), show a + (b + 1) = a + 1 + b by omega]

/-- **STRICT MONOTONICITY OF `Q_r(e)` (via Integration by Parts + `wronskian_pos`)**:
    For ALL `a, b : ℕ` with `a + 1 < b`:
    `∫_0^1 G_1 G_a G_b < ∫_0^1 G_1 G_{a+1} G_{b-1}`! -/
theorem Q_integral_strictMono {a b : ℕ} (hab : a + 1 < b) :
    ∫ t in (0 : ℝ)..1, (G 1).eval t * (G a).eval t * (G b).eval t <
    ∫ t in (0 : ℝ)..1, (G 1).eval t * (G (a + 1)).eval t * (G (b - 1)).eval t := by
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  have hab' : a + 1 < b' + 1 := hab
  simp only [Nat.add_sub_cancel]
  -- Fold `[0, 1]` to `2 * [0, 1/2]` by symmetry!
  have hL := integral_zero_one_of_symm
    (f := fun t => (G 1).eval t * (G a).eval t * (G (b' + 1)).eval t)
    (((continuous_poly_eval (G 1)).mul (continuous_poly_eval (G a))).mul (continuous_poly_eval (G (b' + 1))))
    (fun t => by simp [G_eval_symm])
  have hR := integral_zero_one_of_symm
    (f := fun t => (G 1).eval t * (G (a + 1)).eval t * (G b').eval t)
    (((continuous_poly_eval (G 1)).mul (continuous_poly_eval (G (a + 1)))).mul (continuous_poly_eval (G b')))
    (fun t => by simp [G_eval_symm])
  rw [hL, hR]
  -- Apply FTC to `Q(t) = G_1(t) * (G_{a+1}(t) G_{b'+1}'(t) - G_{a+1}'(t) G_{b'+1}(t))` on `[0, 1/2]`!
  let W : ℝ[X] := G (a + 1) * (G (b' + 1)).derivative - (G (a + 1)).derivative * G (b' + 1)
  let Q : ℝ[X] := G 1 * W
  have hW_deriv : W.derivative = (-2 : ℝ) • (G (a + 1) * G b' - G a * G (b' + 1)) := by
    simp only [W, map_sub, Polynomial.derivative_mul, G_second_deriv, smul_eq_C_mul]; ring
  have hQ_deriv : Q.derivative = (G 1).derivative * W + (-2 : ℝ) • (G 1 * (G (a + 1) * G b' - G a * G (b' + 1))) := by
    simp only [Q, Polynomial.derivative_mul, hW_deriv, smul_eq_C_mul, map_neg]; ring
  have hftc := integral_poly_deriv Q 0 (1 / 2)
  have hQ0 : Q.eval 0 = 0 := by simp [Q, G_eval_zero]
  have hQhalf : Q.eval (1 / 2) = 0 := by
    simp only [Q, W, Polynomial.eval_mul, Polynomial.eval_sub, G_deriv_half, mul_zero, zero_mul, sub_self]
  rw [hQhalf, hQ0, sub_self, hQ_deriv] at hftc
  have hpt : ∀ t, ((G 1).derivative * W + (-2 : ℝ) • (G 1 * (G (a + 1) * G b' - G a * G (b' + 1)))).eval t =
      (G 1).derivative.eval t * W.eval t -
      2 * ((G 1).eval t * (G (a + 1)).eval t * (G b').eval t -
           (G 1).eval t * (G a).eval t * (G (b' + 1)).eval t) := by
    intro t; simp; ring
  simp_rw [hpt] at hftc
  have hiA : IntervalIntegrable (fun t => (G 1).derivative.eval t * W.eval t) volume 0 (1 / 2) :=
    ((continuous_poly_eval (G 1).derivative).mul (continuous_poly_eval W)).intervalIntegrable _ _
  have hiB1 : IntervalIntegrable (fun t => (G 1).eval t * (G (a + 1)).eval t * (G b').eval t) volume 0 (1 / 2) :=
    (((continuous_poly_eval (G 1)).mul (continuous_poly_eval (G (a + 1)))).mul (continuous_poly_eval (G b'))).intervalIntegrable _ _
  have hiB2 : IntervalIntegrable (fun t => (G 1).eval t * (G a).eval t * (G (b' + 1)).eval t) volume 0 (1 / 2) :=
    (((continuous_poly_eval (G 1)).mul (continuous_poly_eval (G a))).mul (continuous_poly_eval (G (b' + 1)))).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub hiA ((hiB1.sub hiB2).const_mul 2),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hiB1 hiB2] at hftc
  -- Now show `∫_0^{1/2} G_1'(t) W(t) dt > 0` using `wronskian_pos`!
  have hpos_int : 0 < ∫ t in (0 : ℝ)..(1 / 2 : ℝ), (G 1).derivative.eval t * W.eval t := by
    apply intervalIntegral.integral_pos (by norm_num : (0 : ℝ) < 1 / 2)
      ((continuous_poly_eval (G 1).derivative).mul (continuous_poly_eval W)).continuousOn
    · intro t ht
      rcases lt_or_eq_of_le ht.2 with hlt | rfl
      · have hG1' : 0 < (G 1).derivative.eval t := (G_pos_and_deriv_pos 1).2.2 le_rfl t ht.1 hlt
        have hW : 0 < W.eval t := by
          simpa [W] using wronskian_pos (a + 1) (b' + 1) hab' t ht.1 hlt
        exact le_of_lt (mul_pos hG1' hW)
      · change 0 ≤ (G 1).derivative.eval (1 / 2) * W.eval (1 / 2)
        rw [G_deriv_half, zero_mul]
    · refine ⟨1 / 4, ⟨by norm_num, by norm_num⟩, ?_⟩
      have hG1' : 0 < (G 1).derivative.eval (1 / 4) :=
        (G_pos_and_deriv_pos 1).2.2 le_rfl (1 / 4) (by norm_num) (by norm_num)
      have hW : 0 < W.eval (1 / 4) := by
        simpa [W] using wronskian_pos (a + 1) (b' + 1) hab' (1 / 4) (by norm_num) (by norm_num)
      exact mul_pos hG1' hW
  linarith

/-- **Chebyshev Integral Inequality for `G_1 * G_k`**:
    `(1 / 6) * ∫_0^1 G_k ≤ ∫_0^1 G_1 * G_k` for ALL `k : ℕ`! -/
theorem chebyshev_G_one_mul (k : ℕ) :
    (1 / 6 : ℝ) * ∫ t in (0 : ℝ)..1, (G k).eval t ≤
    ∫ t in (0 : ℝ)..1, (G 1).eval t * (G k).eval t := by
  have hG1_int : ∫ t in (0 : ℝ)..1, (G 1).eval t = 1 / 6 := by
    have h1 : ∀ t, (G 1).eval t = t ^ 1 * (1 - t) ^ 1 := fun t => by rw [G_one]; simp
    simp_rw [h1, beta_integral_eq 1 1]; norm_num [Nat.factorial]
  have hG1_half : ∫ t in (0 : ℝ)..(1 / 2 : ℝ), (G 1).eval t = 1 / 12 := by
    have hsym := integral_zero_one_of_symm (continuous_poly_eval (G 1)) (G_eval_symm 1)
    linarith
  -- Both `G_1` and `G_k` are non-decreasing on `[0, 1/2]`!
  have hmono_G1 : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 1 / 2 → (G 1).eval x ≤ (G 1).eval y := by
    intro x y hx hxy hy
    rw [G_one]; simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_one]
    nlinarith
  have hmono_Gk : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 1 / 2 → (G k).eval x ≤ (G k).eval y := by
    intro x y hx hxy hy
    cases k with
    | zero => simp [G_zero]
    | succ k' =>
      have hftc := integral_poly_deriv (G (k' + 1)) x y
      have hnn : 0 ≤ ∫ t in x..y, (G (k' + 1)).derivative.eval t := by
        apply intervalIntegral.integral_nonneg hxy
        intro t ht
        rcases eq_or_lt_of_le (le_trans hx ht.1) with h0 | hgt0
        · rw [← h0, G_deriv_eq_two_integral]
          have := intervalIntegral.integral_nonneg (μ := volume) (by norm_num : (0 : ℝ) ≤ 1 / 2)
            (fun u hu => (G_pos_and_deriv_pos k').2.1 u hu.1 (by linarith [hu.2]))
          linarith
        · rcases lt_or_eq_of_le (le_trans ht.2 hy) with hlt | heq
          · exact le_of_lt ((G_pos_and_deriv_pos (k' + 1)).2.2 (Nat.succ_pos k') t hgt0 hlt)
          · rw [heq, G_deriv_half]
      linarith
  -- Integrate `(G_1(x) - G_1(y)) * (G_k(x) - G_k(y)) ≥ 0` over `x ∈ [0, 1/2]` and `y ∈ [0, 1/2]`!
  let I1 := ∫ t in (0 : ℝ)..(1 / 2 : ℝ), (G 1).eval t
  let Ik := ∫ t in (0 : ℝ)..(1 / 2 : ℝ), (G k).eval t
  let I1k := ∫ t in (0 : ℝ)..(1 / 2 : ℝ), (G 1).eval t * (G k).eval t
  have hinner_nn : ∀ y ∈ Set.Icc (0 : ℝ) (1 / 2),
      0 ≤ ∫ x in (0 : ℝ)..(1 / 2 : ℝ), ((G 1).eval x - (G 1).eval y) * ((G k).eval x - (G k).eval y) := by
    intro y hy
    apply intervalIntegral.integral_nonneg (by norm_num)
    intro x hx
    rcases le_total x y with hxy | hyx
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (hmono_G1 x y hx.1 hxy hy.2))
        (sub_nonpos.mpr (hmono_Gk x y hx.1 hxy hy.2))
    · exact mul_nonneg
        (sub_nonneg.mpr (hmono_G1 y x hy.1 hyx hx.2))
        (sub_nonneg.mpr (hmono_Gk y x hy.1 hyx hx.2))
  have hinner_eval : ∀ y : ℝ,
      ∫ x in (0 : ℝ)..(1 / 2 : ℝ), ((G 1).eval x - (G 1).eval y) * ((G k).eval x - (G k).eval y) =
      I1k - (G k).eval y * I1 - (G 1).eval y * Ik + (1 / 2 : ℝ) * ((G 1).eval y * (G k).eval y) := by
    intro y
    have hpt : ∀ x, ((G 1).eval x - (G 1).eval y) * ((G k).eval x - (G k).eval y) =
        ((G 1).eval x * (G k).eval x - (G k).eval y * (G 1).eval x) -
        ((G 1).eval y * (G k).eval x - (G 1).eval y * (G k).eval y) := fun x => by ring
    simp_rw [hpt]
    have hi1k : IntervalIntegrable (fun t => (G 1).eval t * (G k).eval t) volume 0 (1 / 2) :=
      ((continuous_poly_eval (G 1)).mul (continuous_poly_eval (G k))).intervalIntegrable _ _
    have hi1 : IntervalIntegrable (fun t => (G 1).eval t) volume 0 (1 / 2) :=
      (continuous_poly_eval (G 1)).intervalIntegrable _ _
    have hik : IntervalIntegrable (fun t => (G k).eval t) volume 0 (1 / 2) :=
      (continuous_poly_eval (G k)).intervalIntegrable _ _
    have hic : IntervalIntegrable (fun _ : ℝ => (G 1).eval y * (G k).eval y) volume 0 (1 / 2) :=
      continuous_const.intervalIntegrable _ _
    rw [intervalIntegral.integral_sub (hi1k.sub (hi1.const_mul _)) ((hik.const_mul _).sub hic),
        intervalIntegral.integral_sub hi1k (hi1.const_mul _),
        intervalIntegral.integral_sub (hik.const_mul _) hic,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const]
    dsimp only [I1, Ik, I1k]; norm_num; ring
  have houter_nn : 0 ≤ ∫ y in (0 : ℝ)..(1 / 2 : ℝ),
      (I1k - (G k).eval y * I1 - (G 1).eval y * Ik + (1 / 2 : ℝ) * ((G 1).eval y * (G k).eval y)) := by
    apply intervalIntegral.integral_nonneg (by norm_num)
    intro y hy; rw [← hinner_eval y]; exact hinner_nn y hy
  have hi1k : IntervalIntegrable (fun t => (G 1).eval t * (G k).eval t) volume 0 (1 / 2) :=
    ((continuous_poly_eval (G 1)).mul (continuous_poly_eval (G k))).intervalIntegrable _ _
  have hi1 : IntervalIntegrable (fun t => (G 1).eval t) volume 0 (1 / 2) :=
    (continuous_poly_eval (G 1)).intervalIntegrable _ _
  have hik : IntervalIntegrable (fun t => (G k).eval t) volume 0 (1 / 2) :=
    (continuous_poly_eval (G k)).intervalIntegrable _ _
  have hic : IntervalIntegrable (fun _ : ℝ => I1k) volume 0 (1 / 2) :=
    continuous_const.intervalIntegrable _ _
  rw [intervalIntegral.integral_add ((hic.sub (hik.mul_const I1)).sub (hi1.mul_const Ik)) (hi1k.const_mul _),
      intervalIntegral.integral_sub (hic.sub (hik.mul_const I1)) (hi1.mul_const Ik),
      intervalIntegral.integral_sub hic (hik.mul_const I1),
      intervalIntegral.integral_const, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul] at houter_nn
  have hIk_sym := integral_zero_one_of_symm (continuous_poly_eval (G k)) (G_eval_symm k)
  have hI1k_sym := integral_zero_one_of_symm
    ((continuous_poly_eval (G 1)).mul (continuous_poly_eval (G k)))
    (fun t => by simp [G_eval_symm])
  dsimp only [I1, Ik, I1k] at houter_nn hG1_half
  change (∫ t in (0 : ℝ)..1, (G 1).eval t * (G k).eval t) =
    2 * (∫ t in (0 : ℝ)..(1 / 2), (G 1).eval t * (G k).eval t) at hI1k_sym
  rw [hG1_half] at houter_nn
  rw [hIk_sym, hI1k_sym]
  norm_num at houter_nn
  linarith only [houter_nn]

/-- **UPPER BOUND `Q_r(e) < (3 / 2) * P(e)` (4-line Chebyshev + `t(1-t) < 1/4` proof!)**:
    For ALL `a, b : ℕ`,
    `∫_0^1 G_1 * G_a * G_b < (3 / 2) * ∫_0^1 G_1 * G_{a + b}`! -/
theorem Q_integral_lt_three_halves_P (a b : ℕ) :
    ∫ t in (0 : ℝ)..1, (G 1).eval t * (G a).eval t * (G b).eval t <
    (3 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, (G 1).eval t * (G (a + b)).eval t := by
  -- Step 1: Strictly `< (1/4) * ∫ G_a * G_b` since `G_1(t) = t(1-t) < 1/4` on `(0, 1) \ {1/2}`!
  have hlt1 : ∫ t in (0 : ℝ)..1, (G 1).eval t * (G a).eval t * (G b).eval t <
      (1 / 4 : ℝ) * ∫ t in (0 : ℝ)..1, (G a).eval t * (G b).eval t := by
    have hdiff_pos : 0 < ∫ t in (0 : ℝ)..1, ((1 / 4 : ℝ) - (G 1).eval t) * ((G a).eval t * (G b).eval t) := by
      apply intervalIntegral.integral_pos (by norm_num : (0 : ℝ) < 1)
      · exact ((continuous_const.sub (continuous_poly_eval (G 1))).mul
          ((continuous_poly_eval (G a)).mul (continuous_poly_eval (G b)))).continuousOn
      · intro t ht
        have h1 : (G 1).eval t ≤ 1 / 4 := by
          rw [G_one]; simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_one]
          nlinarith [sq_nonneg (t - 1 / 2)]
        have ha := (G_pos_and_deriv_pos a).2.1 t (le_of_lt ht.1) ht.2
        have hb := (G_pos_and_deriv_pos b).2.1 t (le_of_lt ht.1) ht.2
        exact mul_nonneg (by linarith) (mul_nonneg ha hb)
      · refine ⟨1 / 4, ⟨by norm_num, by norm_num⟩, ?_⟩
        have h1 : (G 1).eval (1 / 4) = 3 / 16 := by rw [G_one]; norm_num
        have ha := (G_pos_and_deriv_pos a).1 (1 / 4) (by norm_num) (by norm_num)
        have hb := (G_pos_and_deriv_pos b).1 (1 / 4) (by norm_num) (by norm_num)
        rw [h1]; exact mul_pos (by norm_num) (mul_pos ha hb)
    have hpt : ∀ t, ((1 / 4 : ℝ) - (G 1).eval t) * ((G a).eval t * (G b).eval t) =
        (1 / 4 : ℝ) * ((G a).eval t * (G b).eval t) - (G 1).eval t * (G a).eval t * (G b).eval t :=
      fun t => by ring
    simp_rw [hpt] at hdiff_pos
    have hi1 : IntervalIntegrable (fun t => (G a).eval t * (G b).eval t) volume 0 1 :=
      ((continuous_poly_eval (G a)).mul (continuous_poly_eval (G b))).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun t => (G 1).eval t * (G a).eval t * (G b).eval t) volume 0 1 :=
      (((continuous_poly_eval (G 1)).mul (continuous_poly_eval (G a))).mul (continuous_poly_eval (G b))).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub (hi1.const_mul _) hi2, intervalIntegral.integral_const_mul] at hdiff_pos
    linarith
  -- Step 2: `∫ G_a * G_b = ∫ G_{a+b} ≤ 6 * ∫ G_1 * G_{a+b}` by `G_prod_integral_eq` and `chebyshev_G_one_mul`!
  have hcheb := chebyshev_G_one_mul (a + b)
  rw [G_prod_integral_eq a b] at hlt1
  linarith

/-- Normalized path cumulant `P_val e = e * (2e - 1)! * ∫_0^1 G_1 * G_{e - 2}`. -/
noncomputable def P_val (e : ℕ) : ℝ :=
  (e : ℝ) * ((2 * e - 1).factorial : ℝ) * ∫ t in (0 : ℝ)..1, (G 1).eval t * (G (e - 2)).eval t

/-- Normalized 3-spider crossing count `Q_val e r = e * (2e - 1)! * ∫_0^1 G_1 * G_{r - 1} * G_{e - 1 - r}`. -/
noncomputable def Q_val (e r : ℕ) : ℝ :=
  (e : ℝ) * ((2 * e - 1).factorial : ℝ) *
    ∫ t in (0 : ℝ)..1, (G 1).eval t * (G (r - 1)).eval t * (G (e - 1 - r)).eval t

/-- Normalized `S(1, r, e - 1 - r)` cumulant magnitude `S_val e r = (3/2) P_val e + (1/2)(Q_val e r + Q_val e (r + 1))`. -/
noncomputable def S_val (e r : ℕ) : ℝ :=
  (3 / 2 : ℝ) * P_val e + (1 / 2 : ℝ) * (Q_val e r + Q_val e (r + 1))

lemma Q_val_one {e : ℕ} (he : 2 ≤ e) : Q_val e 1 = P_val e := by
  unfold Q_val P_val
  have h2 : e - 1 - 1 = e - 2 := by omega
  simp [h2, G_zero]

lemma Q_val_symm {e r : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ e - 1) : Q_val e (e - r) = Q_val e r := by
  unfold Q_val
  congr 1
  have h1 : e - r - 1 = e - 1 - r := by omega
  have h2 : e - 1 - (e - r) = r - 1 := by omega
  rw [h1, h2]
  refine intervalIntegral.integral_congr fun t _ => by ring

lemma P_val_pos {e : ℕ} (he : 2 ≤ e) : 0 < P_val e := by
  unfold P_val
  have hfac : 0 < (e : ℝ) * ((2 * e - 1).factorial : ℝ) := by
    apply mul_pos (by positivity) (Nat.cast_pos.mpr (Nat.factorial_pos _))
  apply mul_pos hfac
  apply intervalIntegral.integral_pos (by norm_num : (0 : ℝ) < 1)
    ((continuous_poly_eval (G 1)).mul (continuous_poly_eval (G (e - 2)))).continuousOn
  · intro t ht
    exact mul_nonneg ((G_pos_and_deriv_pos 1).2.1 t (le_of_lt ht.1) ht.2)
      ((G_pos_and_deriv_pos (e - 2)).2.1 t (le_of_lt ht.1) ht.2)
  · exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩,
      mul_pos ((G_pos_and_deriv_pos 1).1 (1 / 2) (by norm_num) (by norm_num))
        ((G_pos_and_deriv_pos (e - 2)).1 (1 / 2) (by norm_num) (by norm_num))⟩

/-- **MASTER SPIDER-VS-PATH INEQUALITY**:
    For ALL `e ≥ 5` and ALL `2 ≤ r ≤ e - 3`:
    `2 P(e) < S_1(e) < S_r(e) < 3 P(e) < 2 S_1(e) - 2 P(e)`! -/
theorem master_spider_path_inequality {e r : ℕ} (he : 5 ≤ e) (hr1 : 2 ≤ r) (hr2 : r ≤ e - 3) :
    2 * P_val e < S_val e 1 ∧
    S_val e 1 < S_val e r ∧
    S_val e r < 3 * P_val e ∧
    3 * P_val e < 2 * S_val e 1 - 2 * P_val e := by
  have hscale : 0 < (e : ℝ) * ((2 * e - 1).factorial : ℝ) :=
    mul_pos (by positivity) (Nat.cast_pos.mpr (Nat.factorial_pos _))
  -- Strict monotonicity `Q_val e i < Q_val e (i + 1)` whenever `1 ≤ i` and `2 * i + 1 ≤ e - 1`.
  have hQ_step : ∀ i : ℕ, 1 ≤ i → 2 * i + 1 ≤ e - 1 → Q_val e i < Q_val e (i + 1) := by
    intro i hi1 hi2
    unfold Q_val
    apply mul_lt_mul_of_pos_left _ hscale
    have h1 : i + 1 - 1 = (i - 1) + 1 := by omega
    have h2 : e - 1 - (i + 1) = (e - 1 - i) - 1 := by omega
    rw [h1, h2]
    exact Q_integral_strictMono (by omega)
  have hQ_mono : ∀ i j : ℕ, 1 ≤ i → i < j → 2 * j ≤ e → Q_val e i < Q_val e j := by
    intro i j hi1 hij hj2
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases hij' : i = j
      · subst hij'; exact hQ_step i hi1 (by omega)
      · exact lt_trans (ih (by omega) (by omega)) (hQ_step j (by omega) (by omega))
  -- `Q_val e 1 < Q_val e 2` (since `e ≥ 5 => 4 ≤ e`!):
  have hQ12 : Q_val e 1 < Q_val e 2 := hQ_step 1 le_rfl (by omega)
  -- For any `2 ≤ j ≤ e - 2`, `Q_val e 2 ≤ Q_val e j`!
  have hQ2_le : ∀ j : ℕ, 2 ≤ j → j ≤ e - 2 → Q_val e 2 ≤ Q_val e j := by
    intro j hj1 hj2
    by_cases hhalf : 2 * j ≤ e
    · rcases eq_or_lt_of_le hj1 with rfl | hlt
      · exact le_rfl
      · exact le_of_lt (hQ_mono 2 j (by omega) hlt hhalf)
    · rw [← Q_val_symm (r := j) (by omega) (by omega)]
      rcases eq_or_lt_of_le (show 2 ≤ e - j by omega) with heq | hlt
      · rw [← heq]
      · exact le_of_lt (hQ_mono 2 (e - j) (by omega) hlt (by omega))
  -- Upper bound: `Q_val e j < (3/2) * P_val e` for ALL `1 ≤ j ≤ e - 1`!
  have hQ_ub : ∀ j : ℕ, 1 ≤ j → j ≤ e - 1 → Q_val e j < (3 / 2 : ℝ) * P_val e := by
    intro j hj1 hj2
    unfold Q_val P_val
    have hsum : (j - 1) + (e - 1 - j) = e - 2 := by omega
    have hlt := Q_integral_lt_three_halves_P (j - 1) (e - 1 - j)
    rw [hsum] at hlt
    have hmul := mul_lt_mul_of_pos_left hlt hscale
    linarith
  have hP_pos := P_val_pos (by omega : 2 ≤ e)
  have hQ1_eq := Q_val_one (by omega : 2 ≤ e)
  have hQ_r_ge : Q_val e 2 ≤ Q_val e r := hQ2_le r hr1 (by omega)
  have hQ_r1_ge : Q_val e 2 ≤ Q_val e (r + 1) := hQ2_le (r + 1) (by omega) (by omega)
  have hQ_r_ub : Q_val e r < (3 / 2 : ℝ) * P_val e := hQ_ub r (by omega) (by omega)
  have hQ_r1_ub : Q_val e (r + 1) < (3 / 2 : ℝ) * P_val e := hQ_ub (r + 1) (by omega) (by omega)
  unfold S_val
  rw [hQ1_eq] at hQ12 ⊢
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- **FOUR NON-VANISHING INTEGER LINEAR-COMBINATION COROLLARIES** (Directly drives H-tree reconstruction!):
    For ALL `e ≥ 5`, `2 ≤ r ≤ e - 3`, and EVERY integer `m : ℤ`:
    1. `S_1(e) + m * P(e) ≠ 0`,
    2. `S_r(e) + m * P(e) ≠ 0`,
    3. `S_r(e) - S_1(e) + m * P(e) ≠ 0`,
    4. `S_r(e) - 2 * S_1(e) + m * P(e) ≠ 0`! -/
theorem spider_path_lincomb_ne_zero {e r : ℕ} (he : 5 ≤ e) (hr1 : 2 ≤ r) (hr2 : r ≤ e - 3)
    (m : ℤ) :
    S_val e 1 + (m : ℝ) * P_val e ≠ 0 ∧
    S_val e r + (m : ℝ) * P_val e ≠ 0 ∧
    S_val e r - S_val e 1 + (m : ℝ) * P_val e ≠ 0 ∧
    S_val e r - 2 * S_val e 1 + (m : ℝ) * P_val e ≠ 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := master_spider_path_inequality he hr1 hr2
  have hP := P_val_pos (by omega : 2 ≤ e)
  -- Helper: if `a * P < X < (a + 1) * P` for an integer `a`, then `X + m * P ≠ 0` for all `m : ℤ`!
  have hno_int : ∀ (X : ℝ) (a : ℤ), (a : ℝ) * P_val e < X → X < ((a + 1 : ℤ) : ℝ) * P_val e →
      X + (m : ℝ) * P_val e ≠ 0 := by
    intro X a hlo hhi hz
    have hdiv : ((a + m : ℤ) : ℝ) * P_val e < 0 ∧ 0 < ((a + 1 + m : ℤ) : ℝ) * P_val e := by
      push_cast at hhi ⊢; constructor <;> linarith
    have hlt1 : (a + m : ℤ) < 0 := by
      by_contra hge
      have hge' : (0 : ℝ) ≤ ((a + m : ℤ) : ℝ) := by exact_mod_cast (show (0 : ℤ) ≤ a + m by omega)
      nlinarith
    have hlt2 : (0 : ℤ) < a + 1 + m := by
      by_contra hle
      have hle' : ((a + 1 + m : ℤ) : ℝ) ≤ 0 := by exact_mod_cast (show a + 1 + m ≤ 0 by omega)
      nlinarith
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- `2 P < S_1 < 3 P`
    exact hno_int (S_val e 1) 2 (by push_cast; linarith) (by push_cast; linarith)
  · -- `2 P < S_r < 3 P`
    exact hno_int (S_val e r) 2 (by push_cast; linarith) (by push_cast; linarith)
  · -- `0 < S_r - S_1 < P`
    exact hno_int (S_val e r - S_val e 1) 0 (by push_cast; linarith) (by push_cast; linarith)
  · -- `-3 P < S_r - 2 S_1 < -2 P` (since `2 S_1 > 5 P` and `S_r < 3 P`, while `S_r > S_1 > 2 P` and `S_1 < 3 P`?
    -- Wait: check `-3 P < S_r - 2 S_1 < -2 P`!
    -- Upper: `S_r < 3 P < 2 S_1 - 2 P => S_r - 2 S_1 < -2 P`!
    -- Lower: `S_r > S_1` and `S_1 < 3 P => S_r - 2 S_1 > -S_1 > -3 P`!!)
    exact hno_int (S_val e r - 2 * S_val e 1) (-3) (by push_cast; linarith) (by push_cast; linarith)

/-- The two remaining combinations in the H-tree cancellation argument (Theorem 3.2.7). -/
theorem spider_path_sum_lincomb_ne_zero {e r : ℕ} (he : 5 ≤ e) (hr1 : 2 ≤ r)
    (hr2 : r ≤ e - 3) (m : ℤ) :
    2 * S_val e 1 + (m : ℝ) * P_val e ≠ 0 ∧
      S_val e 1 + S_val e r + (m : ℝ) * P_val e ≠ 0 := by
  obtain ⟨_, h12, h3, h5⟩ := master_spider_path_inequality he hr1 hr2
  have hp := P_val_pos (e := e) (by omega)
  have exclude (x : ℝ) (hlo : 5 * P_val e < x) (hhi : x < 6 * P_val e) :
      x + (m : ℝ) * P_val e ≠ 0 := by
    intro hzero
    by_cases hm : -5 ≤ m
    · have hcast : (-5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hmul := mul_le_mul_of_nonneg_right hcast hp.le
      linarith
    · have hm' : m ≤ -6 := by omega
      have hcast : (m : ℝ) ≤ -6 := by exact_mod_cast hm'
      have hmul := mul_le_mul_of_nonneg_right hcast hp.le
      linarith
  exact ⟨exclude _ (by linarith) (by linarith), exclude _ (by linarith) (by linarith)⟩

end MasterInequality

end Math22.P05
