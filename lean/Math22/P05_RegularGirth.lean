import Math22.P04_Cycles
import Math22.P05_SupportCumulants
import Mathlib.Combinatorics.SimpleGraph.Girth
import Mathlib.Combinatorics.SimpleGraph.Matching

/-!
# Connected transposition words and girth

The connected-support length bound, the cycle support coefficient and the
tree embedding count at high girth from §4 of `P05_P06_Investigation.md`.
-/

namespace Math22.P05

open Classical BigOperators Polynomial P04 SimpleGraph

private theorem twice_card_merge_edges_le_length {V : Type*} [Fintype V] [DecidableEq V]
    {w : List (Sym2 V)} (hnd : ∀ e ∈ w, ¬ e.IsDiag) (hprod : wordProd w = 1) :
    2 * (edgeFin (mergeGraph w w.length)).card ≤ w.length := by
  let merges := Finset.univ.filter (isMergeStep w)
  have hsub_image : edgeFin (mergeGraph w w.length) ⊆
      merges.image (fun i : Fin w.length => w[i.val]) := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      obtain ⟨_, i, _, hi, hEdge⟩ := mem_edgeFin.mp he
      exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, hEdge⟩
  have hcard := (Finset.card_le_card hsub_image).trans Finset.card_image_le
  obtain ⟨heq, hsum⟩ := card_merges_eq_splits hnd hprod
  change merges.card = _ at heq
  change merges.card + _ = _ at hsum
  omega

/-- An identity word covering a connected graph has even length, and at least twice as many
letters as a spanning tree has edges. -/
theorem connected_word_length_bound {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) {w : List (Sym2 V)}
    (hsub : ∀ e ∈ w, e ∈ edgeFin G) (hcover : ∀ e ∈ edgeFin G, e ∈ w)
    (hprod : wordProd w = 1) :
    Even w.length ∧ 2 * (Fintype.card V - 1) ≤ w.length := by
  have hnd : ∀ e ∈ w, ¬ e.IsDiag :=
    fun e he => G.not_isDiag_of_mem_edgeSet (mem_edgeFin.mp (hsub e he))
  obtain ⟨heq, hsum⟩ := card_merges_eq_splits hnd hprod
  have hconnected : (mergeGraph w w.length).Connected := by
    have : Nonempty V := hG.nonempty
    refine ⟨fun u v => ?_⟩
    obtain ⟨p⟩ := hG.preconnected u v
    induction p with
    | nil => exact Reachable.refl _
    | cons h _ ih =>
      exact (reachable_mergeGraph_of_mem hnd (hcover _ (mem_edgeFin.mpr h))).trans ih
  exact ⟨⟨(Finset.univ.filter (isMergeStep w)).card, by omega⟩,
    (Nat.mul_le_mul_left 2 (card_edgeFin_ge_of_connected hconnected)).trans
      (twice_card_merge_edges_le_length hnd hprod)⟩

/-- The length bound also applies to covering words that multiply to the identity within each
color separately. The union of the merge graphs of the colored subwords still spans the support. -/
theorem connected_colored_word_length_bound {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) {n : ℕ} {w : Fin n → Sym2 V}
    (hw : w ∈ coveringWords G n) {P : Finpartition (Finset.univ : Finset (Fin n))}
    (hP : P ∈ admissiblePartitions w) : 2 * (Fintype.card V - 1) ≤ n := by
  classical
  simp only [coveringWords, Finset.mem_filter, Finset.mem_univ, true_and] at hw
  simp only [admissiblePartitions, Finset.mem_filter, Finset.mem_univ, true_and] at hP
  let subword (b : Finset (Fin n)) := partitionSubword w b
  let merges (b : Finset (Fin n)) := mergeGraph (subword b) (subword b).length
  let A := P.parts.biUnion fun b => edgeFin (merges b)
  let H := SimpleGraph.fromEdgeSet (A : Set (Sym2 V))
  have hnd (b : Finset (Fin n)) : ∀ e ∈ subword b, ¬ e.IsDiag := by
    intro e he
    obtain ⟨i, _, rfl⟩ := mem_partitionSubword.mp he
    exact G.not_isDiag_of_mem_edgeSet (mem_edgeFin.mp (hw.1 i))
  have hle (b : Finset (Fin n)) (hb : b ∈ P.parts) : merges b ≤ H := by
    intro u v huv
    exact ⟨Finset.mem_biUnion.mpr ⟨b, hb, mem_edgeFin.mpr huv⟩, huv.ne⟩
  have hconnected : H.Connected := by
    have : Nonempty V := hG.nonempty
    refine ⟨fun u v => ?_⟩
    obtain ⟨p⟩ := hG.preconnected u v
    induction p with
    | nil => exact Reachable.refl _
    | @cons u v _ h _ ih =>
      have he : s(u, v) ∈ edgeFin G := mem_edgeFin.mpr h
      obtain ⟨i, hi⟩ := hw.2 _ he
      obtain ⟨b, hb, hib⟩ := P.exists_mem (Finset.mem_univ i)
      have hr := reachable_mergeGraph_of_mem (hnd b) (mem_partitionSubword.mpr ⟨i, hib, hi⟩)
      exact (hr.mono (hle b hb)).trans ih
  have hA : edgeFin H ⊆ A := by
    intro e he
    have hh := mem_edgeFin.mp he
    change e ∈ (SimpleGraph.fromEdgeSet (A : Set (Sym2 V))).edgeSet at hh
    rw [edgeSet_fromEdgeSet] at hh
    exact hh.1
  calc
    2 * (Fintype.card V - 1) ≤ 2 * (edgeFin H).card :=
      Nat.mul_le_mul_left 2 (card_edgeFin_ge_of_connected hconnected)
    _ ≤ 2 * A.card := Nat.mul_le_mul_left 2 (Finset.card_le_card hA)
    _ ≤ ∑ b ∈ P.parts, 2 * (edgeFin (merges b)).card := by
      rw [← Finset.mul_sum]
      exact Nat.mul_le_mul_left 2 Finset.card_biUnion_le
    _ ≤ ∑ b ∈ P.parts, (subword b).length :=
      Finset.sum_le_sum fun b hb => twice_card_merge_edges_le_length (hnd b) (hP b hb)
    _ = n := by
      simp [subword, P.sum_card_parts]

/-- A connected support with too many vertices contributes the zero polynomial. -/
theorem supportColorPolynomial_eq_zero_of_connected_length_lt
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} (hG : G.Connected)
    {n : ℕ} (hn : n < 2 * (Fintype.card V - 1)) : supportColorPolynomial G n = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro w hw
  have hnone : admissiblePartitions w = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun P hP =>
    hn.not_ge (connected_colored_word_length_bound hG hw hP)
  simp [wordColorPolynomial, hnone]

/-- Under a locally injective homomorphism a path shorter than the target's girth stays a path. -/
theorem isPath_map_of_lt_egirth {V W : Type*} {T : SimpleGraph V} {G : SimpleGraph W}
    (f : T →g G) (hlocal : ∀ ⦃u v w⦄, T.Adj u v → T.Adj u w → f v = f w → v = w)
    {u v : V} (p : T.Walk u v) (hp : p.IsPath) (hshort : (p.length : ℕ∞) < G.egirth) :
    (p.map f).IsPath := by
  classical
  induction p with
  | nil => exact Walk.IsPath.nil
  | @cons u v w huv p ih =>
    obtain ⟨hp, hnot⟩ := (Walk.cons_isPath_iff huv p).mp hp
    have htail : (p.length : ℕ∞) < G.egirth :=
      (show (p.length : ℕ∞) ≤ ((Walk.cons huv p).length : ℕ∞) by
        exact_mod_cast p.length.le_succ).trans_lt hshort
    have hpath := ih hp htail
    change (Walk.cons (f.map_adj huv) (p.map f)).IsPath
    apply hpath.cons
    intro hmem
    let q := (p.map f).takeUntil (f u) hmem
    have hqpath : q.IsPath := hpath.takeUntil hmem
    have hvne : f v ≠ f u := (f.map_adj huv).ne'
    have hsecond : (p.map f).getVert 1 ≠ f u := by
      cases p with
      | nil => simpa using hvne
      | @cons _ x _ hvx tail =>
        intro heq
        have hxu : x = u := hlocal hvx huv.symm (by simpa using heq)
        exact hnot (by simp [← hxu, Walk.start_mem_support])
    have hqmin : 2 ≤ q.length := by
      have hend : (p.map f).getVert q.length = f u := Walk.getVert_length_takeUntil hmem
      by_contra! hlt
      rcases (show q.length = 0 ∨ q.length = 1 by omega) with h | h
      · exact hvne (by simpa [h] using hend)
      · exact hsecond (h ▸ hend)
    have hcycle : (Walk.cons (f.map_adj huv) q).IsCycle :=
      Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨by simpa using hqpath, by simpa using hqmin⟩
    have hlen : (Walk.cons (f.map_adj huv) q).length ≤ (Walk.cons huv p).length := by
      simpa [q] using (p.map f).length_takeUntil_le_length hmem
    exact (hcycle.egirth_le_length.trans (by exact_mod_cast hlen)).not_gt hshort

/-- Lemma 4.3. The order bound includes the case of equality with the girth. -/
theorem injective_of_locally_injective_of_card_le_egirth
    {V W : Type*} [Fintype V] {T : SimpleGraph V} {G : SimpleGraph W}
    (hT : T.Preconnected) (hcard : (Fintype.card V : ℕ∞) ≤ G.egirth)
    (f : T →g G) (hlocal : ∀ ⦃u v w⦄, T.Adj u v → T.Adj u w → f v = f w → v = w) :
    Function.Injective f := by
  intro u v huv
  obtain ⟨p⟩ := hT u v
  let q := p.bypass
  have hshort : (q.length : ℕ∞) < G.egirth :=
    (show (q.length : ℕ∞) < (Fintype.card V : ℕ∞) by
      exact_mod_cast p.bypass_isPath.length_lt).trans_le hcard
  exact (Walk.IsPath.injOn_support_of_isPath_map
    (isPath_map_of_lt_egirth f hlocal q p.bypass_isPath hshort))
    q.start_mem_support q.end_mem_support huv

theorem cycleGraph_eq_mathlib {v : ℕ} (hv : 3 ≤ v) :
    P04.cycleGraph v = SimpleGraph.cycleGraph v := by
  obtain ⟨k, rfl⟩ : ∃ k, v = k + 3 := Nat.exists_eq_add_of_le' hv
  ext a b
  have hadd (x y : Fin (k + 3)) : (x.val + 1) % (k + 3) = y.val ↔ x + 1 = y := by
    rw [Fin.ext_iff, Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < k + 3)]
  change a ≠ b ∧ ((a.val + 1) % (k + 3) = b.val ∨ (b.val + 1) % (k + 3) = a.val) ↔ _
  simp only [hadd]
  have hc : (SimpleGraph.cycleGraph (k + 3)).Adj a b ↔ a + 1 = b ∨ b + 1 = a := by
    rw [SimpleGraph.cycleGraph_adj, sub_eq_iff_eq_add, sub_eq_iff_eq_add]
    simp [add_comm, eq_comm, or_comm]
  exact ⟨fun h => hc.mpr h.2, fun h => ⟨h.ne, hc.mp h⟩⟩

private theorem isAcyclic_of_lt_cycleGraph {v : ℕ} (hv : 3 ≤ v)
    {H : SimpleGraph (Fin v)} (hle : H ≤ P04.cycleGraph v) (hne : H ≠ P04.cycleGraph v) :
    H.IsAcyclic := by
  classical
  let C := P04.cycleGraph v
  have hcycles : C.IsCycles := by
    intro x _
    change ((P04.cycleGraph v).neighborSet x).ncard = 2
    rw [cycleGraph_eq_mathlib hv, ncard_neighborSet]
    obtain ⟨k, rfl⟩ : ∃ k, v = k + 3 := Nat.exists_eq_add_of_le' hv
    exact SimpleGraph.cycleGraph_degree_three_le
  intro u p hp
  let q := p.mapLe hle
  have hq : q.IsCycle := hp.mapLe hle
  have hclosed {x y : Fin v} (r : C.Walk x y) (hx : x ∈ q.toSubgraph.verts) :
      y ∈ q.toSubgraph.verts := by
    induction r with
    | nil => exact hx
    | cons h _ ih =>
      exact ih (q.toSubgraph.edge_vert
        ((hq.adj_toSubgraph_iff_of_isCycles hcycles hx _).mpr h).symm)
  have hverts : ∀ x, x ∈ q.toSubgraph.verts := by
    intro x
    obtain ⟨r⟩ := (P04.cycleGraph_connected hv).preconnected u x
    exact hclosed r (q.mem_verts_toSubgraph.mpr q.start_mem_support)
  apply hne (hle.antisymm ?_)
  intro x y hxy
  exact p.toSubgraph.adj_sub ((Walk.adj_toSubgraph_mapLe hle).mp
    ((hq.adj_toSubgraph_iff_of_isCycles hcycles (hverts x) y).mpr hxy))

private theorem cycle_partition_length {v n : ℕ} (hv : 3 ≤ v)
    {w : Fin n → Sym2 (Fin v)} (hw : w ∈ coveringWords (P04.cycleGraph v) n)
    {P : Finpartition (Finset.univ : Finset (Fin n))} (hP : P ∈ admissiblePartitions w) :
    2 * (v - 1) ≤ n ∧ (n = 2 * (v - 1) → Finset.univ ∈ P.parts) := by
  classical
  simp only [coveringWords, Finset.mem_filter, Finset.mem_univ, true_and] at hw
  simp only [admissiblePartitions, Finset.mem_filter, Finset.mem_univ, true_and] at hP
  have hsub {b : Finset (Fin n)} (e : Sym2 (Fin v)) (he : e ∈ partitionSubword w b) :
      e ∈ edgeFin (P04.cycleGraph v) := by
    obtain ⟨i, _, rfl⟩ := mem_partitionSubword.mp he
    exact hw.1 i
  by_cases hfull : ∃ b ∈ P.parts,
      ∀ e ∈ edgeFin (P04.cycleGraph v), e ∈ partitionSubword w b
  · obtain ⟨b, hb, hcover⟩ := hfull
    have hlen := (connected_word_length_bound (P04.cycleGraph_connected hv)
      hsub hcover (hP b hb)).2
    rw [Fintype.card_fin] at hlen
    have hmax := (partitionSubword_sublist w b).length_le
    rw [List.length_ofFn] at hmax
    refine ⟨hlen.trans hmax, fun hn => ?_⟩
    have hblen : ((List.finRange n).filter fun i => decide (i ∈ b)).length =
        (List.finRange n).length := by
      simp only [partitionSubword, List.length_map] at hlen
      simp only [partitionSubword, List.length_map] at hmax
      simp only [List.length_finRange]
      omega
    have hb' : b = Finset.univ := by
      ext i
      simpa using (List.length_filter_eq_length_iff.mp hblen) i (List.mem_finRange i)
    exact hb' ▸ hb
  · have hcount : ∀ e ∈ edgeFin (P04.cycleGraph v), 2 ≤ (List.ofFn w).count e := by
      intro e he
      obtain ⟨i, rfl⟩ := hw.2 e he
      obtain ⟨b, hb, hib⟩ := P.exists_mem (Finset.mem_univ i)
      let u := partitionSubword w b
      let H := SimpleGraph.fromEdgeSet {e | e ∈ u}
      have hle : H ≤ P04.cycleGraph v := by
        intro x y hxy
        exact mem_edgeFin.mp (hsub _ hxy.1)
      have hne : H ≠ P04.cycleGraph v := by
        intro h
        apply hfull
        refine ⟨b, hb, fun f hf => ?_⟩
        have he' : f ∈ H.edgeSet := h ▸ (mem_edgeFin.mp hf)
        rw [edgeSet_fromEdgeSet] at he'
        exact he'.1
      have hu : ∀ f ∈ u, f ∈ edgeFin H := by
        intro f hf
        apply mem_edgeFin.mpr
        rw [edgeSet_fromEdgeSet]
        exact ⟨hf, (P04.cycleGraph v).not_isDiag_of_mem_edgeSet (mem_edgeFin.mp (hsub _ hf))⟩
      exact (count_ge_two_of_isAcyclic (isAcyclic_of_lt_cycleGraph hv hle hne) hu
        (mem_partitionSubword.mpr ⟨i, hib, rfl⟩) (hP b hb)).trans
        ((partitionSubword_sublist w b).count_le _)
    have hsum : 2 * v ≤ n := by
      calc
        2 * v = ∑ _ ∈ edgeFin (P04.cycleGraph v), 2 := by simp [card_edgeFin_cycleGraph hv, mul_comm]
        _ ≤ ∑ e ∈ edgeFin (P04.cycleGraph v), (List.ofFn w).count e :=
          Finset.sum_le_sum hcount
        _ = n := by
          rw [sum_count_eq_length, List.length_ofFn]
          intro e he
          obtain ⟨i, rfl⟩ := List.mem_ofFn.mp he
          exact hw.1 i
    exact ⟨by omega, fun hn => False.elim (by omega)⟩

/-- No admissible coloring covers a cycle at any shorter word length. -/
theorem supportColorPolynomial_cycle_eq_zero_of_lt {v n : ℕ} (hv : 3 ≤ v)
    (hn : n < 2 * (v - 1)) : supportColorPolynomial (P04.cycleGraph v) n = 0 := by
  exact supportColorPolynomial_eq_zero_of_connected_length_lt (P04.cycleGraph_connected hv)
    (by simpa using hn)

/-- At the minimum length, every admissible partition of a covering word has one block.
The coefficient is the genus-zero word count calculated in P04. -/
theorem supportColorPolynomial_cycle_minimum {v : ℕ} (hv : 3 ≤ v) :
    supportColorPolynomial (P04.cycleGraph v) (2 * (v - 1)) = C (c_cycle v : ℤ) * X := by
  classical
  let n := 2 * (v - 1)
  let U := (Finset.univ : Finset (Fin n))
  have hnonempty : U ≠ ⊥ := by
    let i : Fin n := ⟨0, by dsimp [n]; omega⟩
    exact Finset.nonempty_iff_ne_empty.mp ⟨i, Finset.mem_univ _⟩
  let P₀ := Finpartition.indiscrete hnonempty
  have hP₀ : P₀.parts = {U} := rfl
  have hsingle (w : Fin n → Sym2 (Fin v)) (hw : w ∈ coveringWords (P04.cycleGraph v) n) :
      ∀ P ∈ admissiblePartitions w, P = P₀ := by
    intro P hP
    have hU := (cycle_partition_length hv hw hP).2 rfl
    apply Finpartition.ext
    rw [hP₀]
    ext b
    refine ⟨fun hb => ?_, fun hb => (Finset.mem_singleton.mp hb).symm ▸ hU⟩
    obtain ⟨i, hi⟩ := P.nonempty_of_mem_parts hb
    exact Finset.mem_singleton.mpr (P.eq_of_mem_parts hb hU hi (Finset.mem_univ _))
  have hterm (w : Fin n → Sym2 (Fin v)) (hw : w ∈ coveringWords (P04.cycleGraph v) n) :
      (∑ P ∈ admissiblePartitions w, ∏ j ∈ Finset.range P.parts.card, (X - C (j : ℤ))) =
        if wordProd (List.ofFn w) = 1 then X else 0 := by
    have hmem : P₀ ∈ admissiblePartitions w ↔ wordProd (List.ofFn w) = 1 := by
      simp [admissiblePartitions, hP₀, U]
    by_cases hwprod : wordProd (List.ofFn w) = 1
    · have hset : admissiblePartitions w = {P₀} :=
        Finset.Subset.antisymm (fun P hP => Finset.mem_singleton.mpr (hsingle w hw P hP))
          (Finset.singleton_subset_iff.mpr (hmem.mpr hwprod))
      simp [hwprod, hset, hP₀]
    · have hset : admissiblePartitions w = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
        fun P hP => hwprod (hmem.mp (hsingle w hw P hP ▸ hP))
      simp [hwprod, hset]
  simp only [supportColorPolynomial, wordColorPolynomial]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard : ((coveringWords (P04.cycleGraph v) n).filter
      fun w => wordProd (List.ofFn w) = 1).card = c_cycle v := by
    simp only [coveringWords, Finset.filter_filter, c_cycle, n, and_assoc]
  rw [hcard, C_eq_natCast]

/-- The exact positive coefficient of a cycle in its first contributing cumulant. -/
theorem supportCumulant_cycle_minimum {v : ℕ} (hv : 3 ≤ v) :
    supportCumulant (P04.cycleGraph v) (2 * (v - 1)) =
      (v * (v - 1) ^ 2 * catalan (v - 2) : ℕ) := by
  rw [supportCumulant, supportColorPolynomial_cycle_minimum hv, coeff_C_mul, coeff_X_one,
    mul_one, conjecture1_cycles v hv]

/-- The first cycle support coefficient is strictly positive. -/
theorem supportCumulant_cycle_pos {v : ℕ} (hv : 3 ≤ v) :
    0 < supportCumulant (P04.cycleGraph v) (2 * (v - 1)) := by
  have hcat : 0 < catalan (v - 2) := by
    have hp := Nat.centralBinom_pos (v - 2)
    rw [← succ_mul_catalan_eq_centralBinom] at hp
    exact (Nat.pos_of_mul_pos_left hp)
  rw [supportCumulant_cycle_minimum hv]
  exact_mod_cast (mul_pos (mul_pos (by omega : 0 < v) (pow_pos (by omega : 0 < v - 1) 2)) hcat)

/-- Homomorphisms whose restrictions to each neighbor set are injective. -/
def LocallyInjectiveHom {V W : Type*} (T : SimpleGraph V) (G : SimpleGraph W) :=
  {f : T →g G // ∀ ⦃u v w⦄, T.Adj u v → T.Adj u w → f v = f w → v = w}

instance {V W : Type*} [Finite V] [Finite W] (T : SimpleGraph V) (G : SimpleGraph W) :
    Finite (LocallyInjectiveHom T G) :=
  Finite.of_injective (fun f : LocallyInjectiveHom T G => (f.val : V → W))
    (fun f g h => Subtype.ext (DFunLike.ext f.val g.val (congrFun h)))

theorem card_injectiveHom_eq_card_locallyInjectiveHom
    {V W : Type*} [Fintype V] {T : SimpleGraph V} {G : SimpleGraph W}
    (hT : T.Preconnected) (hcard : (Fintype.card V : ℕ∞) ≤ G.egirth) :
    Nat.card {f : T →g G // Function.Injective f} = Nat.card (LocallyInjectiveHom T G) := by
  apply Nat.card_congr
  exact Equiv.subtypeEquivRight fun f => ⟨fun h _ _ _ _ _ => @h _ _, fun h =>
    injective_of_locally_injective_of_card_le_egirth hT hcard f h⟩

private def restrictLocallyInjectiveHom {V W : Type*} {T : SimpleGraph V} {G : SimpleGraph W}
    (s : Set V) (f : LocallyInjectiveHom T G) : LocallyInjectiveHom (T.induce s) G :=
  ⟨⟨fun v => f.val v.val, fun h => f.val.map_adj h⟩,
    fun _ _ _ hv hw he => Subtype.ext (f.2 hv hw he)⟩

private noncomputable def leafExtensions {V W : Type*} [Fintype V] [Fintype W]
    {T : SimpleGraph V} {G : SimpleGraph W} {l : V} (u : ({l}ᶜ : Set V))
    (f : LocallyInjectiveHom (T.induce {l}ᶜ) G) : Finset W :=
  G.neighborFinset (f.val u) \ ((T.induce {l}ᶜ).neighborFinset u).image f.val

/-- When adding a leaf with neighbor `u`, the allowed images are the neighbors of
the image of `u` that have yet to be used by a neighbor of `u`. -/
private noncomputable def locallyInjectiveHomLeafEquiv {V W : Type*} [Fintype V] [Fintype W]
    {T : SimpleGraph V} {G : SimpleGraph W} {l u : V}
    (hlu : T.Adj l u) (huniq : ∀ v, T.Adj l v → v = u) :
    LocallyInjectiveHom T G ≃
      Σ f : LocallyInjectiveHom (T.induce {l}ᶜ) G, ↥(leafExtensions ⟨u, hlu.ne'⟩ f) := by
  classical
  let u' : ({l}ᶜ : Set V) := ⟨u, hlu.ne'⟩
  let restrict := restrictLocallyInjectiveHom (T := T) (G := G) {l}ᶜ
  let pack (f : LocallyInjectiveHom T G) :
      Σ g : LocallyInjectiveHom (T.induce {l}ᶜ) G, ↥(leafExtensions u' g) :=
    ⟨restrict f, ⟨f.val l, by
      apply Finset.mem_sdiff.mpr
      refine ⟨(mem_neighborFinset _ _ _).mpr (f.val.map_adj hlu.symm), ?_⟩
      intro hx
      obtain ⟨z, hz, he⟩ := Finset.mem_image.mp hx
      have huz : T.Adj u z.val := (mem_neighborFinset (T.induce {l}ᶜ) u' z).mp hz
      exact z.2 (f.2 huz hlu.symm he)⟩⟩
  apply Equiv.ofBijective pack
  constructor
  · intro f g h
    have hr := congrArg Sigma.fst h
    have hl := congrArg (fun x : Σ g : LocallyInjectiveHom (T.induce {l}ᶜ) G,
      ↥(leafExtensions u' g) => x.2.val) h
    apply Subtype.ext
    apply DFunLike.ext
    intro x
    by_cases hx : x = l
    · simpa [hx, pack] using hl
    · exact congrArg (fun r : LocallyInjectiveHom (T.induce {l}ᶜ) G =>
        r.val ⟨x, hx⟩) hr
  · rintro ⟨g, x⟩
    obtain ⟨hx, hnot⟩ := Finset.mem_sdiff.mp x.2
    have hxu : G.Adj (g.val u') x.val := (mem_neighborFinset _ _ _).mp hx
    let extend (v : V) : W := if hv : v = l then x.val else g.val ⟨v, hv⟩
    have at_leaf : extend l = x.val := by simp [extend]
    have at_other {v : V} (hv : v ≠ l) : extend v = g.val ⟨v, hv⟩ := dite_eq_right hv
    have hadj {v w : V} (h : T.Adj v w) : G.Adj (extend v) (extend w) := by
      by_cases hv : v = l
      · subst v
        obtain rfl := huniq w h
        rw [at_leaf, at_other hlu.ne']
        exact hxu.symm
      · by_cases hw : w = l
        · subst w
          obtain rfl := huniq v h.symm
          rw [at_leaf, at_other hlu.ne']
          exact hxu
        · rw [at_other hv, at_other hw]
          exact g.val.map_adj (show (T.induce {l}ᶜ).Adj ⟨v, hv⟩ ⟨w, hw⟩ from h)
    have hlocal {a b c : V} (hb : T.Adj a b) (hc : T.Adj a c) (he : extend b = extend c) :
        b = c := by
      by_cases ha : a = l
      · subst a
        exact (huniq b hb).trans (huniq c hc).symm
      · by_cases hbl : b = l <;> by_cases hcl : c = l
        · exact hbl.trans hcl.symm
        · subst b
          obtain rfl := huniq a hb.symm
          apply False.elim
          apply hnot
          exact Finset.mem_image.mpr ⟨⟨c, hcl⟩, (mem_neighborFinset _ _ _).mpr hc,
            ((at_other hcl).symm.trans (he.symm.trans at_leaf))⟩
        · subst c
          obtain rfl := huniq a hc.symm
          apply False.elim
          apply hnot
          exact Finset.mem_image.mpr ⟨⟨b, hbl⟩, (mem_neighborFinset _ _ _).mpr hb,
            ((at_other hbl).symm.trans (he.trans at_leaf))⟩
        · rw [at_other hbl, at_other hcl] at he
          exact congrArg Subtype.val
            (g.2 (u := ⟨a, ha⟩) (v := ⟨b, hbl⟩) (w := ⟨c, hcl⟩) hb hc he)
    let f : LocallyInjectiveHom T G := ⟨⟨extend, hadj⟩, fun _ _ _ => hlocal⟩
    have hrestrict : restrict f = g := by
      apply Subtype.ext
      apply DFunLike.ext
      intro y
      exact at_other y.2
    refine ⟨f, Sigma.ext hrestrict ?_⟩
    refine (Subtype.heq_iff_coe_eq ?_).mpr at_leaf
    intro y
    change y ∈ leafExtensions u' (restrict f) ↔ y ∈ leafExtensions u' g
    rw [hrestrict]

/-- The leaf step in the count of locally injective homomorphisms into a regular graph. -/
theorem card_locallyInjectiveHom_leaf {V W : Type*} [Fintype V] [Fintype W]
    {T : SimpleGraph V} {G : SimpleGraph W} {l u : V}
    (hlu : T.Adj l u) (huniq : ∀ v, T.Adj l v → v = u)
    {d : ℕ} (hreg : ∀ x, G.degree x = d) :
    Nat.card (LocallyInjectiveHom T G) =
      Nat.card (LocallyInjectiveHom (T.induce {l}ᶜ) G) *
        (d - (T.induce {l}ᶜ).degree ⟨u, hlu.ne'⟩) := by
  classical
  let U := T.induce {l}ᶜ
  let u' : ({l}ᶜ : Set V) := ⟨u, hlu.ne'⟩
  let : Fintype (LocallyInjectiveHom U G) := Fintype.ofFinite _
  rw [Nat.card_congr (locallyInjectiveHomLeafEquiv hlu huniq)]
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma, Nat.card_eq_fintype_card]
  refine Finset.sum_const_nat fun f _ => ?_
  rw [Fintype.card_coe]
  have hsub : (U.neighborFinset u').image f.val ⊆ G.neighborFinset (f.val u') := by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
    exact (mem_neighborFinset _ _ _).mpr (f.val.map_adj ((mem_neighborFinset _ _ _).mp hv))
  have hinj : Set.InjOn f.val (U.neighborFinset u' : Set _) := by
    intro a ha b hb heq
    exact f.2 ((mem_neighborFinset _ _ _).mp ha) ((mem_neighborFinset _ _ _).mp hb) heq
  change (G.neighborFinset (f.val u') \ (U.neighborFinset u').image f.val).card =
    d - U.degree u'
  rw [Finset.card_sdiff_of_subset hsub, Finset.card_image_of_injOn hinj,
    card_neighborFinset_eq_degree, card_neighborFinset_eq_degree, hreg]

private theorem degree_without_leaf {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} {l u : V} (hlu : T.Adj l u) (huniq : ∀ v, T.Adj l v → v = u)
    (v : ({l}ᶜ : Set V)) :
    T.degree v.val = (T.induce {l}ᶜ).degree v + if v.val = u then 1 else 0 := by
  have hs : T.neighborFinset v.val ∩ ({l}ᶜ : Set V).toFinset = (T.neighborFinset v.val).erase l := by
    ext x
    simp [and_comm]
  have hc := congrArg Finset.card (T.map_neighborFinset_induce v)
  rw [Finset.card_map, hs, card_neighborFinset_eq_degree] at hc
  by_cases hv : v.val = u
  · have hm : l ∈ T.neighborFinset v.val :=
      (mem_neighborFinset T _ _).mpr (hv.symm ▸ hlu.symm)
    rw [Finset.card_erase_of_mem hm, card_neighborFinset_eq_degree] at hc
    have hpos : 0 < T.degree v.val := (T.degree_pos _).mpr
      ((mem_neighborFinset T _ _).mp hm).not_isIsolated_left
    rw [ite_eq_left hv]
    omega
  · have hn : l ∉ T.neighborFinset v.val := fun h =>
      hv (huniq _ ((mem_neighborFinset T _ _).mp h).symm)
    rw [Finset.erase_eq_of_notMem hn, card_neighborFinset_eq_degree] at hc
    simpa [hv] using hc.symm

private noncomputable def rootedWeight {V : Type*} [Fintype V]
    (T : SimpleGraph V) (r : V) (d : ℕ) (v : V) : ℕ :=
  if v = r then d.descFactorial (T.degree v) else (d - 1).descFactorial (T.degree v - 1)

private theorem prod_rootedWeight_leaf {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} {l u r : V} (hlu : T.Adj l u) (huniq : ∀ v, T.Adj l v → v = u)
    (hdeg : T.degree l = 1) (hr : r ≠ l) (hT : T.Connected) (d : ℕ) :
    (∏ v, rootedWeight T r d v) =
      (d - (T.induce {l}ᶜ).degree ⟨u, hlu.ne'⟩) *
        ∏ v, rootedWeight (T.induce {l}ᶜ) ⟨r, hr⟩ d v := by
  classical
  let U := T.induce {l}ᶜ
  let u' : ({l}ᶜ : Set V) := ⟨u, hlu.ne'⟩
  let r' : ({l}ᶜ : Set V) := ⟨r, hr⟩
  let factor := d - U.degree u'
  have hl : rootedWeight T r d l = 1 := by simp [rootedWeight, hr.symm, hdeg]
  rw [← Finset.prod_erase_mul Finset.univ (rootedWeight T r d) (Finset.mem_univ l), hl, mul_one]
  rw [Finset.prod_subtype (p := fun v => v ∈ ({l}ᶜ : Set V)) (Finset.univ.erase l)
    (by intro v; simp) (rootedWeight T r d)]
  change (∏ v : ({l}ᶜ : Set V), rootedWeight T r d v.val) =
    factor * ∏ v, rootedWeight U r' d v
  have hpoint (v : ({l}ᶜ : Set V)) : rootedWeight T r d v.val =
      (if v = u' then factor else 1) * rootedWeight U r' d v := by
    have hvr : v.val = r ↔ v = r' := by
      change v.val = r'.val ↔ v = r'
      exact Subtype.ext_iff.symm
    have hvu : v.val = u ↔ v = u' := by
      change v.val = u'.val ↔ v = u'
      exact Subtype.ext_iff.symm
    have hdegree := degree_without_leaf hlu huniq v
    change T.degree v.val = U.degree v + (if v.val = u then 1 else 0) at hdegree
    unfold rootedWeight
    rw [hdegree]
    simp only [hvr, hvu]
    by_cases h : v = u'
    · subst v
      rw [ite_eq_left rfl, ite_eq_left rfl]
      by_cases hroot : u' = r'
      · simp only [hroot, Nat.descFactorial_succ]
        rfl
      · rw [ite_eq_right hroot, ite_eq_right hroot]
        have : Nontrivial ({l}ᶜ : Set V) := ⟨u', r', hroot⟩
        have hpos := (hT.induce_compl_singleton_of_degree_eq_one hdeg).preconnected
          |>.degree_pos_of_nontrivial u'
        have hchange : U.degree u' + 1 - 1 = (U.degree u' - 1) + 1 := by
          change 0 < U.degree u' at hpos
          omega
        rw [hchange, Nat.descFactorial_succ]
        congr 1
        unfold factor
        omega
    · simp only [ite_eq_right h, add_zero, one_mul]
      by_cases hroot : v = r'
      · simp only [ite_eq_left hroot]
        congr 3
      · simp only [ite_eq_right hroot]
        congr 4
  simp_rw [hpoint]
  rw [Finset.prod_mul_distrib]
  simp

universe u v

private theorem card_locallyInjectiveHom_rooted
    {W : Type v} [Fintype W] (G : SimpleGraph W) (d : ℕ) (hreg : ∀ x, G.degree x = d) :
    ∀ {V : Type u} [Fintype V] [DecidableEq V] (T : SimpleGraph V) (r : V),
      T.IsTree → Nat.card (LocallyInjectiveHom T G) =
        Fintype.card W * ∏ x, rootedWeight T r d x := by
  intro V _ _ T r hT
  suffices general : ∀ n {V : Type u} [Fintype V] [DecidableEq V]
      (T : SimpleGraph V) (r : V), Fintype.card V = n → T.IsTree →
        Nat.card (LocallyInjectiveHom T G) = Fintype.card W * ∏ x, rootedWeight T r d x by
    exact general _ T r rfl hT
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ _ T r hcard hT
    classical
    by_cases hsmall : n ≤ 1
    · have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (hcard ▸ hsmall)
      let e : LocallyInjectiveHom T G ≃ W :=
        { toFun := fun f => f.val r
          invFun := fun y => ⟨⟨fun _ => y, fun h => False.elim (h.ne (Subsingleton.elim _ _))⟩,
            fun _ _ _ _ _ _ => Subsingleton.elim _ _⟩
          left_inv := fun f => Subtype.ext (DFunLike.ext _ _ fun x => by
            change f.val r = f.val x
            rw [Subsingleton.elim x r])
          right_inv := fun _ => rfl }
      rw [Nat.card_congr e, Nat.card_eq_fintype_card]
      simp [rootedWeight]
    · have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨a, b, hab, ha, hb⟩ := hT.exists_ne_and_degree_eq_one
      obtain ⟨l, hlr, hl⟩ : ∃ l, l ≠ r ∧ T.degree l = 1 := by
        by_cases h : a = r
        · exact ⟨b, h ▸ hab.symm, hb⟩
        · exact ⟨a, h, ha⟩
      obtain ⟨u, hlu, huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hl
      have hU : (T.induce {l}ᶜ).IsTree :=
        ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hl, hT.isAcyclic.induce _⟩
      have hlt : Fintype.card ({l}ᶜ : Set V) < n := by
        change Fintype.card {v : V // ¬ v = l} < n
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcard]
        omega
      have hprod := prod_rootedWeight_leaf hlu huniq hl hlr.symm hT.connected d
      rw [card_locallyInjectiveHom_leaf hlu huniq hreg, ih _ hlt _ ⟨r, hlr.symm⟩ rfl hU,
        hprod, mul_assoc]
      congr 1
      rw [mul_comm]
      congr 1
      congr 2
      exact Subsingleton.elim _ _

/-- Every finite tree with an edge has the indicated number of locally injective maps
into a regular graph. A girth bound makes these maps precisely the injective maps. -/
theorem card_locallyInjectiveHom_of_isTree {V W : Type*} [Fintype V] [Fintype W] [Nontrivial V]
    {T : SimpleGraph V} {G : SimpleGraph W} (hT : T.IsTree)
    {d : ℕ} (hreg : ∀ x, G.degree x = d) :
    Nat.card (LocallyInjectiveHom T G) =
      Fintype.card W * d * ∏ v : V, (d - 1).descFactorial (T.degree v - 1) := by
  classical
  let r := hT.connected.nonempty.some
  have hpos := hT.connected.preconnected.degree_pos_of_nontrivial r
  have hroot : d.descFactorial (T.degree r) = d * (d - 1).descFactorial (T.degree r - 1) := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    rw [hk]
    cases d with
    | zero => simp
    | succ d =>
      change (d + 1).descFactorial (k + 1) = (d + 1) * d.descFactorial k
      exact Nat.succ_descFactorial_succ d k
  rw [card_locallyInjectiveHom_rooted G d hreg T r hT,
    ← Finset.prod_erase_mul Finset.univ (rootedWeight T r d) (Finset.mem_univ r),
    ← Finset.prod_erase_mul Finset.univ (fun v => (d - 1).descFactorial (T.degree v - 1))
      (Finset.mem_univ r)]
  have hother : (∏ v ∈ Finset.univ.erase r, rootedWeight T r d v) =
      ∏ v ∈ Finset.univ.erase r, (d - 1).descFactorial (T.degree v - 1) :=
    Finset.prod_congr rfl fun v hv => ite_eq_right (Finset.ne_of_mem_erase hv)
  rw [hother]
  simp [rootedWeight, hroot]
  ring

/-- Lemma 4.4. The number of injective homomorphisms into a regular graph of
girth at least the order of the tree. -/
theorem card_injectiveHom_of_isTree_of_card_le_egirth
    {V W : Type*} [Fintype V] [Fintype W] [Nontrivial V]
    {T : SimpleGraph V} {G : SimpleGraph W} (hT : T.IsTree)
    (hcard : (Fintype.card V : ℕ∞) ≤ G.egirth) {d : ℕ} (hreg : ∀ x, G.degree x = d) :
    Nat.card {f : T →g G // Function.Injective f} =
      Fintype.card W * d * ∏ v : V, (d - 1).descFactorial (T.degree v - 1) := by
  rw [card_injectiveHom_eq_card_locallyInjectiveHom hT.connected.preconnected hcard,
    card_locallyInjectiveHom_of_isTree hT hreg]

end Math22.P05
