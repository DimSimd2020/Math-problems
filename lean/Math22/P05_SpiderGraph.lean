import Math22.P05_SpiderReconstruction
import Mathlib.Logic.Equiv.Option

/-! # Concrete spider graphs
The center is none; a branch vertex is a branch index and a zero-based depth.
Truncation preserves adjacency and embeds into the original spider. -/

namespace Math22.P05.Spider

open Classical BigOperators SimpleGraph

abbrev Vertex {ι : Type*} (arms : ι → ℕ) := Option (Σ i, Fin (arms i))

def adj {ι : Type*} {arms : ι → ℕ} : Vertex arms → Vertex arms → Prop
  | none, none => False
  | none, some p => p.2.val = 0
  | some p, none => p.2.val = 0
  | some p, some q =>
      p.1 = q.1 ∧ (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val)

def graph {ι : Type*} (arms : ι → ℕ) : SimpleGraph (Vertex arms) where
  Adj := adj
  symm := ⟨by
    intro x y h
    cases x <;> cases y <;> simp only [adj] at *
    all_goals first | exact h | exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by
    intro x
    cases x with
    | none => exact id
    | some p =>
      simp only [adj, true_and]
      omega⟩

def depth {ι : Type*} {arms : ι → ℕ} : Vertex arms → ℕ
  | none => 0
  | some p => p.2.val + 1

theorem depth_adj {ι : Type*} {arms : ι → ℕ} {u v : Vertex arms}
    (h : (graph arms).Adj u v) : depth u + 1 = depth v ∨ depth v + 1 = depth u := by
  cases u <;> cases v <;> simp [graph, adj, depth] at *
  all_goals omega

theorem reachable_center {ι : Type*} (arms : ι → ℕ) (u : Vertex arms) :
    (graph arms).Reachable none u := by
  cases u with
  | none => exact SimpleGraph.Reachable.refl _
  | some p =>
    obtain ⟨i, j⟩ := p
    have h : ∀ n : ℕ, ∀ hn : n < arms i,
        (graph arms).Reachable none (some ⟨i, ⟨n, hn⟩⟩) := by
      intro n
      induction n with
      | zero =>
        intro hn
        exact SimpleGraph.Adj.reachable (by change 0 = 0; rfl)
      | succ n ih =>
        intro hn
        have hprev : n < arms i := by omega
        have hadj : (graph arms).Adj (some ⟨i, ⟨n, hprev⟩⟩)
            (some ⟨i, ⟨n+1, hn⟩⟩) := by
          exact ⟨rfl, Or.inl rfl⟩
        exact (ih hprev).trans hadj.reachable
    exact h j.val j.isLt

theorem graph_connected {ι : Type*} (arms : ι → ℕ) : (graph arms).Connected := by
  haveI : Nonempty (Vertex arms) := ⟨none⟩
  exact ⟨fun u v => (reachable_center arms u).symm.trans (reachable_center arms v)⟩

/-- Reindexing arms by a length-preserving equivalence preserves the entire graph. -/
def graphIso {ι κ : Type*} (a : ι → ℕ) (b : κ → ℕ)
    (e : ι ≃ κ) (he : ∀ i, a i = b (e i)) : graph a ≃g graph b where
  toEquiv := (Equiv.sigmaCongr e (fun i => finCongr (he i))).optionCongr
  map_rel_iff' := by
    intro x y
    cases x <;> cases y
    · rfl
    · rfl
    · rfl
    · simp [graph, adj, Equiv.sigmaCongr, Equiv.optionCongr, finCongr]

/-- Shortening each arm to length at most L produces an induced graph embedding. -/
def truncateEmbedding {ι : Type*} (a : ι → ℕ) (L : ℕ) :
    graph (fun i => min L (a i)) ↪g graph a where
  toFun := Option.map (fun p => ⟨p.1, ⟨p.2.val, lt_of_lt_of_le p.2.isLt (min_le_right ..)⟩⟩)
  inj' := by
    intro x y h
    rcases x with _ | ⟨i, x⟩ <;> rcases y with _ | ⟨j, y⟩
    · rfl
    · simp at h
    · simp at h
    · simp only [Option.map_some, Option.some.injEq] at h ⊢
      have hij : i = j := congrArg Sigma.fst h
      subst j
      have hxy : x.val = y.val := congrArg (fun p : Σ i, Fin (a i) => p.2.val) h
      have hh : x = y := Fin.ext hxy
      subst y
      rfl
  map_rel_iff' := by
    intro x y
    cases x <;> cases y <;> rfl

/-- Each noncentral vertex has its unique predecessor towards the center. -/
def parent {ι : Type*} {a : ι → ℕ} (p : Σ i, Fin (a i)) : Vertex a :=
  if h : p.2.val = 0 then none else
    some ⟨p.1, ⟨p.2.val - 1, by have := p.2.isLt; omega⟩⟩

theorem parent_adj {ι : Type*} {a : ι → ℕ} (p : Σ i, Fin (a i)) :
    (graph a).Adj (parent p) (some p) := by
  unfold parent
  split_ifs with h
  · exact h
  · change p.1 = p.1 ∧ (p.2.val - 1 + 1 = p.2.val ∨ p.2.val + 1 = p.2.val - 1)
    exact ⟨rfl, Or.inl (by omega)⟩

theorem eq_parent_of_adj_of_depth_lt {ι : Type*} {a : ι → ℕ}
    {u : Vertex a} {p : Σ i, Fin (a i)}
    (h : (graph a).Adj u (some p)) (hlt : depth u < depth (some p)) :
    u = parent p := by
  rcases u with _ | ⟨i, j⟩
  · change p.2.val = 0 at h
    simp [parent, h]
  · obtain ⟨k, l⟩ := p
    change i = k ∧ (j.val + 1 = l.val ∨ l.val + 1 = j.val) at h
    change j.val + 1 < l.val + 1 at hlt
    obtain ⟨rfl, hstep⟩ := h
    have hl : l.val ≠ 0 := by omega
    simp only [parent, dif_neg hl, Option.some.injEq]
    congr 1
    apply Fin.ext
    change j.val = l.val - 1
    omega

def parentEdge {ι : Type*} {a : ι → ℕ} (p : Σ i, Fin (a i)) :
    (graph a).edgeSet :=
  ⟨s(parent p, some p), by exact parent_adj p⟩

theorem parentEdge_surjective {ι : Type*} (a : ι → ℕ) :
    Function.Surjective (@parentEdge ι a) := by
  intro ⟨e, he⟩
  induction e using Sym2.inductionOn with
  | _ u v =>
    have h : (graph a).Adj u v := he
    have hcase := depth_adj h
    rcases hcase with hlt | hgt
    · cases v with
      | none => simp [depth] at hlt
      | some p =>
        have hp := eq_parent_of_adj_of_depth_lt h (by omega)
        exact ⟨p, Subtype.ext (by change s(parent p, some p) = s(u, some p); rw [← hp])⟩
    · cases u with
      | none => simp [depth] at hgt
      | some p =>
        have hp := eq_parent_of_adj_of_depth_lt h.symm (by omega)
        exact ⟨p, Subtype.ext (by change s(parent p, some p) = s(some p, v); rw [← hp, Sym2.eq_swap])⟩

/-- The concrete spider graph is a tree, including degenerate zero arms. -/
theorem graph_isTree {ι : Type*} [Fintype ι] (a : ι → ℕ) :
    (graph a).IsTree := by
  classical
  have hc := graph_connected a
  apply SimpleGraph.isTree_iff_connected_and_card.mpr
  refine ⟨hc, ?_⟩
  have hle := Nat.card_le_card_of_surjective (@parentEdge ι a) (parentEdge_surjective a)
  have hlo := hc.card_vert_le_card_edgeSet_add_one
  have hv : Nat.card (Vertex a) = Nat.card (Σ i, Fin (a i)) + 1 := by
    simp [Vertex, Nat.card_eq_fintype_card, Fintype.card_option]
  omega

/-- Multiset of actual lengths, with each branch counted once. -/
noncomputable def armLengths {ι : Type*} [Fintype ι] (a : ι → ℕ) : Multiset ℕ :=
  Finset.univ.val.map a

theorem armLengths_count {ι : Type*} [Fintype ι] (a : ι → ℕ) (n : ℕ) :
    (armLengths a).count n = Nat.card {i // a i = n} := by
  classical
  rw [armLengths, Multiset.count_map, Nat.card_eq_fintype_card, Fintype.card_subtype]
  change ((Finset.univ : Finset ι).filter (fun i => n = a i)).card = _
  congr 1
  ext i
  simp [eq_comm]

/-- Equality of arm multisets yields an actual isomorphism, not just numerical agreement. -/
theorem graph_iso_of_armLengths_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → ℕ) (b : κ → ℕ) (h : armLengths a = armLengths b) :
    Nonempty (graph a ≃g graph b) := by
  classical
  have hc (n : ℕ) : Nat.card {i // a i = n} = Nat.card {j // b j = n} := by
    rw [← armLengths_count a, ← armLengths_count b, h]
  let e (n : ℕ) : {i // a i = n} ≃ {j // b j = n} :=
    Fintype.equivOfCardEq (by simpa only [Nat.card_eq_fintype_card] using hc n)
  exact ⟨graphIso a b (Equiv.ofFiberEquiv e) (fun i => (Equiv.ofFiberEquiv_map e i).symm)⟩

theorem graph_card {ι : Type*} [Fintype ι] (a : ι → ℕ) :
    Fintype.card (Vertex a) = (∑ i, a i) + 1 := by
  classical
  simp [Vertex, Fintype.card_option]

/-- The distance to the center is the depth, since every edge changes depth by one. -/
theorem walk_depth_le {ι : Type*} {a : ι → ℕ} {u v : Vertex a}
    (w : (graph a).Walk u v) : depth v ≤ depth u + w.length := by
  induction w with
  | nil => simp
  | cons h w ih =>
    have hd := depth_adj h
    simp only [SimpleGraph.Walk.length_cons]
    omega

theorem depth_dist_center {ι : Type*} {a : ι → ℕ} (u : Vertex a) :
    (graph a).dist none u = depth u := by
  apply le_antisymm
  · rcases u with _ | ⟨i, j⟩
    · simp [depth]
    · have h : ∀ n : ℕ, ∀ hn : n < a i,
          (graph a).dist none (some ⟨i, ⟨n, hn⟩⟩) ≤ n+1 := by
        intro n
        induction n with
        | zero =>
          intro hn
          exact le_of_eq (SimpleGraph.dist_eq_one_iff_adj.mpr (by change 0 = 0; rfl))
        | succ n ih =>
          intro hn
          have hp : n < a i := by omega
          have hadj : (graph a).Adj (some ⟨i, ⟨n, hp⟩⟩)
              (some ⟨i, ⟨n+1, hn⟩⟩) := ⟨rfl, Or.inl rfl⟩
          have ht := (graph_connected a).dist_triangle (u := none)
            (v := some ⟨i, ⟨n, hp⟩⟩) (w := some ⟨i, ⟨n+1, hn⟩⟩)
          rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj] at ht
          have hprev := ih hp
          omega
      exact h j.val j.isLt
  · obtain ⟨w, hw⟩ := (graph_connected a).exists_walk_length_eq_dist none u
    have h := walk_depth_le w
    simpa [depth, hw] using h

/-- Two neighbors of a noncentral vertex at the same depth are the same vertex. -/
theorem eq_of_adj_of_same_depth {ι : Type*} {a : ι → ℕ}
    (p : Σ i, Fin (a i)) {u v : Vertex a}
    (hu : (graph a).Adj (some p) u) (hv : (graph a).Adj (some p) v)
    (hd : depth u = depth v) : u = v := by
  rcases u with _ | ⟨i,j⟩ <;> rcases v with _ | ⟨k,l⟩
  · rfl
  · change 0 = l.val + 1 at hd
    omega
  · change j.val + 1 = 0 at hd
    omega
  · obtain ⟨m,r⟩ := p
    change m = i ∧ _ at hu
    change m = k ∧ _ at hv
    change j.val + 1 = l.val + 1 at hd
    obtain ⟨rfl,_⟩ := hu
    obtain ⟨rfl,_⟩ := hv
    have h : j = l := Fin.ext (by omega)
    subst l
    rfl

theorem degree_noncenter_le_two {ι : Type*} [Fintype ι] (a : ι → ℕ)
    (p : Σ i, Fin (a i)) :
    (graph a).degree (some p) ≤ 2 := by
  classical
  let f : (graph a).neighborSet (some p) → Bool :=
    fun u => decide (depth u.val < depth (some p))
  have hi : Function.Injective f := by
    intro u v h
    apply Subtype.ext
    apply eq_of_adj_of_same_depth p u.property v.property
    have hu := depth_adj u.property
    have hv := depth_adj v.property
    have he : (depth u.val < depth (some p)) ↔ (depth v.val < depth (some p)) := by
      simpa only [f, decide_eq_decide] using h
    omega
  have hc := Fintype.card_le_of_injective f hi
  rwa [SimpleGraph.card_neighborSet_eq_degree, Fintype.card_bool] at hc

/-- A vertex with at least three neighbors must be sent to the center by any copy. -/
theorem copy_branch_to_center {ι W : Type*} [Fintype ι] [Fintype W]
    {a : ι → ℕ} {T : SimpleGraph W} (f : T.Copy (graph a))
    (v : W) (hv : 3 ≤ T.degree v) : f v = none := by
  classical
  cases h : f v with
  | none => rfl
  | some p =>
    have hle := f.degree_le v
    rw [h] at hle
    have hp := degree_noncenter_le_two a p
    omega

/-- A simple path from a branching vertex leaves at least two neighbors unused. -/
theorem path_length_add_three_le_card {W : Type*} [Fintype W]
    {T : SimpleGraph W} (hT : T.IsTree) {u v : W}
    (p : T.Walk u v) (hp : p.IsPath) (hd : 3 ≤ T.degree u) :
    p.length + 3 ≤ Fintype.card W := by
  classical
  let S := p.support.toFinset
  let N := T.neighborFinset u
  have hcS : S.card = p.length + 1 := by
    exact (List.toFinset_card_of_nodup hp.support_nodup).trans p.length_support
  have hcN : N.card = T.degree u := rfl
  have hidx (x : W) (hx : x ∈ S ∩ N) : x = p.getVert 1 := by
    have hm : x ∈ p.support := List.mem_toFinset.mp (Finset.mem_inter.mp hx).1
    have ha : T.Adj u x := (T.mem_neighborFinset u x).mp (Finset.mem_inter.mp hx).2
    have hq : (p.takeUntil x hm).IsPath := hp.takeUntil hm
    have he : p.takeUntil x hm = SimpleGraph.Walk.cons ha SimpleGraph.Walk.nil := by
      haveI := hT.isAcyclic.subsingleton_path u x
      have hsingle : (SimpleGraph.Walk.cons ha SimpleGraph.Walk.nil).IsPath := by
        simp [SimpleGraph.Walk.isPath_def, ha.ne]
      exact congrArg (fun q : T.Path u x => q.val)
        (Subsingleton.elim ⟨_, hq⟩ ⟨_, hsingle⟩)
    have hl : (p.takeUntil x hm).length = 1 := by simp [he]
    simpa [hl] using (p.getVert_length_takeUntil hm).symm
  have hi : (S ∩ N).card ≤ 1 := Finset.card_le_one.mpr
    (fun x hx y hy => (hidx x hx).trans (hidx y hy).symm)
  have hu := Finset.card_union_add_card_inter S N
  have hall := Finset.card_le_univ (S ∪ N)
  omega

/-- Every connected copy with a branching vertex lies within depth |V(T)|-3. -/
theorem copy_depth_add_three_le_card {ι W : Type*} [Fintype ι] [Fintype W]
    {a : ι → ℕ} {T : SimpleGraph W} (hT : T.Connected)
    (f : T.Copy (graph a)) {u : W} (hu : 3 ≤ T.degree u) (v : W) :
    depth (f v) + 3 ≤ Fintype.card W := by
  classical
  have htree : T.IsTree := ⟨hT, (graph_isTree a).isAcyclic.comap f.toHom f.injective⟩
  obtain ⟨p, hp, _⟩ := htree.existsUnique_path u v
  have hbound := path_length_add_three_le_card htree p hp hu
  have h := walk_depth_le (p.map f.toHom)
  have hc := copy_branch_to_center f u hu
  simp only [SimpleGraph.Walk.length_map] at h
  change depth (f v) ≤ depth (f u) + p.length at h
  rw [hc] at h
  change depth (f v) ≤ 0 + p.length at h
  have hd : depth (f v) ≤ p.length := by simpa only [zero_add] using h
  exact (Nat.add_le_add_right hd 3).trans hbound

/-- Vertices of depth at most L lift uniquely to the truncated spider. -/
def truncateLift {ι : Type*} (a : ι → ℕ) (L : ℕ) (v : Vertex a)
    (h : depth v ≤ L) : Vertex (fun i => min L (a i)) :=
  match v with
  | none => none
  | some ⟨i, j⟩ => some ⟨i, ⟨j.val, lt_min (by change j.val + 1 ≤ L at h; omega) j.isLt⟩⟩

theorem truncateEmbedding_lift {ι : Type*} (a : ι → ℕ) (L : ℕ) (v : Vertex a)
    (h : depth v ≤ L) : truncateEmbedding a L (truncateLift a L v h) = v := by
  rcases v with _ | ⟨i,j⟩
  · rfl
  · rfl

/-- All connected branching copies are preserved when the host arms are truncated
to L, provided the source has at most L+3 vertices. -/
noncomputable def truncationCopyEquiv {ι W : Type*} [Fintype ι] [Fintype W]
    (a : ι → ℕ) (L : ℕ) (T : SimpleGraph W) (hT : T.Connected)
    (hu : ∃ u, 3 ≤ T.degree u) (hcard : Fintype.card W ≤ L+3) :
    T.Copy (graph (fun i => min L (a i))) ≃ T.Copy (graph a) := by
  classical
  let e := truncateEmbedding a L
  let F : T.Copy (graph (fun i => min L (a i))) → T.Copy (graph a) :=
    fun f => e.toCopy.comp f
  apply Equiv.ofBijective F
  constructor
  · intro f g h
    apply SimpleGraph.Copy.ext
    intro x
    apply e.injective
    exact congrArg (fun c : T.Copy (graph a) => c x) h
  · intro f
    obtain ⟨u, hu⟩ := hu
    have hdepth (v : W) : depth (f v) ≤ L := by
      have hh := copy_depth_add_three_le_card hT f hu v
      omega
    let l (v : W) := truncateLift a L (f v) (hdepth v)
    have hl (v : W) : e (l v) = f v := truncateEmbedding_lift a L _ _
    let g : T.Copy (graph (fun i => min L (a i))) :=
      ⟨⟨l, by
        intro x y hxy
        apply e.map_adj_iff.mp
        rw [hl, hl]
        exact f.toHom.map_adj hxy⟩, by
        intro x y hxy
        apply f.injective
        change f x = f y
        change l x = l y at hxy
        rw [← hl x, ← hl y, hxy]⟩
    refine ⟨g, ?_⟩
    apply SimpleGraph.Copy.ext
    intro x
    exact hl x

private theorem labelledCopyCount_eq_natCard {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (T : SimpleGraph W) :
    G.labelledCopyCount T = Nat.card (T.Copy G) := by
  classical
  unfold SimpleGraph.labelledCopyCount
  exact Nat.card_eq_fintype_card.symm

theorem branching_copyCount_eq_truncation {ι W : Type*} [Fintype ι] [Fintype W]
    (a : ι → ℕ) (L : ℕ) (T : SimpleGraph W) (hT : T.Connected)
    (hu : ∃ u, 3 ≤ T.degree u) (hcard : Fintype.card W ≤ L+3) :
    (graph (fun i => min L (a i))).copyCount T = (graph a).copyCount T := by
  classical
  apply Math22.P05.copyCount_eq_of_labelledCopyCount_eq
  rw [labelledCopyCount_eq_natCard, labelledCopyCount_eq_natCard]
  exact Nat.card_congr (truncationCopyEquiv a L T hT hu hcard)

theorem armLengths_truncation {ι : Type*} [Fintype ι] (a : ι → ℕ) (L : ℕ) :
    armLengths (fun i => min L (a i)) = truncate L (armLengths a) := by
  simp [armLengths, truncate, Multiset.map_map, Function.comp_def]

/-- At the first differing arm length, all bounded branching subgraph counts agree. -/
theorem branching_copyCount_eq_of_prefix {ι κ W : Type*}
    [Fintype ι] [Fintype κ] [Fintype W] (a : ι → ℕ) (b : κ → ℕ)
    (L : ℕ) (T : SimpleGraph W) (hT : T.Connected)
    (hu : ∃ u, 3 ≤ T.degree u) (hcard : Fintype.card W ≤ L+3)
    (hc : (armLengths a).card = (armLengths b).card)
    (hprefix : ∀ j < L, (armLengths a).count j = (armLengths b).count j) :
    (graph a).copyCount T = (graph b).copyCount T := by
  classical
  have ht := truncate_eq_of_prefix hc hprefix
  obtain ⟨i⟩ := graph_iso_of_armLengths_eq (fun j => min L (a j)) (fun j => min L (b j))
    (by rw [armLengths_truncation, armLengths_truncation, ht])
  rw [← branching_copyCount_eq_truncation a L T hT hu hcard,
    ← branching_copyCount_eq_truncation b L T hT hu hcard]
  apply Math22.P05.copyCount_eq_of_labelledCopyCount_eq
  rw [labelledCopyCount_eq_natCard, labelledCopyCount_eq_natCard]
  exact Nat.card_congr (Equiv.ofBijective
    (fun f : T.Copy (graph (fun j => min L (a j))) => i.toCopy.comp f) (by
      constructor
      · intro f g h
        apply SimpleGraph.Copy.ext
        intro x
        apply i.injective
        exact congrArg (fun c : T.Copy (graph (fun j => min L (b j))) => c x) h
      · intro f
        refine ⟨i.symm.toCopy.comp f, ?_⟩
        apply SimpleGraph.Copy.ext
        intro x
        exact i.apply_symm_apply (f x)))

end Math22.P05.Spider
