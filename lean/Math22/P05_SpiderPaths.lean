import Math22.P05_SpiderGraph
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Data.List.GetD

/-! # Path copies and ordered endpoint pairs in trees. -/
namespace Math22.P05.Spider

open Classical BigOperators SimpleGraph

/-- The increasing walk from zero to k in a path graph. -/
def ascendingWalk (n k : ℕ) (hk : k < n) :
    (pathGraph n).Walk ⟨0, by omega⟩ ⟨k, hk⟩ :=
  match k with
  | 0 => .nil
  | k+1 => (ascendingWalk n k (by omega)).concat (pathGraph_adj.mpr (Or.inl rfl))

theorem ascendingWalk_length (n k : ℕ) (hk : k < n) :
    (ascendingWalk n k hk).length = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [ascendingWalk, SimpleGraph.Walk.length_concat, ih]

theorem ascendingWalk_support_bound (n k : ℕ) (hk : k < n)
    (v : Fin n) (hv : v ∈ (ascendingWalk n k hk).support) : v.val ≤ k := by
  induction k with
  | zero =>
    simp [ascendingWalk] at hv
    subst v
    rfl
  | succ k ih =>
    rw [ascendingWalk, SimpleGraph.Walk.support_concat] at hv
    simp only [List.mem_append, List.mem_singleton] at hv
    rcases hv with h | rfl
    · exact (ih _ h).trans (Nat.le_succ k)
    · exact le_rfl

theorem ascendingWalk_isPath (n k : ℕ) (hk : k < n) :
    (ascendingWalk n k hk).IsPath := by
  induction k with
  | zero => simp [ascendingWalk]
  | succ k ih =>
    rw [ascendingWalk]
    apply SimpleGraph.Walk.IsPath.concat (ih _)
    intro hm
    have hh := ascendingWalk_support_bound n k (by omega) ⟨k+1,hk⟩ hm
    change k+1 ≤ k at hh
    omega

theorem ascendingWalk_getVert (n k : ℕ) (hk : k < n) (i : ℕ) (hi : i ≤ k) :
    ((ascendingWalk n k hk).getVert i).val = i := by
  induction k with
  | zero =>
    have : i = 0 := by omega
    subst i
    rfl
  | succ k ih =>
    by_cases h : i ≤ k
    · let q := ascendingWalk n k (by omega)
      have hh : i < q.support.length := by
        rw [SimpleGraph.Walk.length_support]
        change i < (ascendingWalk n k _).length + 1
        rw [ascendingWalk_length]
        omega
      rw [ascendingWalk, SimpleGraph.Walk.getVert_eq_getD_support, SimpleGraph.Walk.support_concat]
      change ((q.support ++ [(⟨k+1,hk⟩ : Fin n)]).getD i (⟨k+1,hk⟩ : Fin n)).val = i
      rw [List.getD_append _ _ _ _ hh, List.getD_eq_getElem _ _ hh]
      have hq : i ≤ q.length := by simpa [q, ascendingWalk_length] using h
      rw [← q.getVert_eq_support_getElem hq]
      exact ih _ h
    · have he : i = k+1 := by omega
      subst i
      let q := ascendingWalk n (k+1) hk
      have hh : q.length = k+1 := ascendingWalk_length _ _ _
      change (q.getVert (k+1)).val = k+1
      exact congrArg Fin.val (q.getVert_of_length_le hh.le)

/-- Every path in a tree is a shortest walk between its endpoints. -/
theorem tree_path_length_eq_dist {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) {u v : V} (p : G.Walk u v) (hp : p.IsPath) :
    p.length = G.dist u v := by
  obtain ⟨q,hq,hlen⟩ := hG.connected.exists_path_of_dist u v
  have he := (hG.existsUnique_path u v).unique hp hq
  rwa [he]

/-- Ordered endpoint pairs at distance k. -/
def EndpointPairs {V : Type*} (G : SimpleGraph V) (k : ℕ) :=
  {p : V × V // G.dist p.1 p.2 = k}

/-- A tree has precisely one labelled copy of the k-edge path per ordered pair
of vertices at distance k. -/
noncomputable def pathCopyEndpointEquiv {V : Type*} (G : SimpleGraph V)
    (hG : G.IsTree) (k : ℕ) :
    (pathGraph (k+1)).Copy G ≃ EndpointPairs G k := by
  classical
  let p := ascendingWalk (k+1) k (by omega)
  have hp := ascendingWalk_isPath (k+1) k (by omega)
  let F (f : (pathGraph (k+1)).Copy G) : EndpointPairs G k :=
    ⟨(f 0, f (Fin.last k)), by
      have hh := hp.map f.injective
      have hlen := tree_path_length_eq_dist hG (p.map f.toHom) hh
      rw [SimpleGraph.Walk.length_map] at hlen
      change p.length = G.dist (f 0) (f (Fin.last k)) at hlen
      rw [← hlen]
      exact ascendingWalk_length _ _ _⟩
  apply Equiv.ofBijective F
  constructor
  · intro f g h
    have hfst : f 0 = g 0 := congrArg (fun x : EndpointPairs G k => x.val.1) h
    have hsnd : f (Fin.last k) = g (Fin.last k) :=
      congrArg (fun x : EndpointPairs G k => x.val.2) h
    let pf := p.map f.toHom
    let pg := p.map g.toHom
    have hpf : pf.IsPath := hp.map f.injective
    have hpg : pg.IsPath := hp.map g.injective
    have heq : ∀ i : ℕ, pf.getVert i = pg.getVert i := by
      have hpf' : (pf.copy hfst hsnd).IsPath := (SimpleGraph.Walk.isPath_copy pf hfst hsnd).mpr hpf
      have hh := (hG.existsUnique_path (g 0) (g (Fin.last k))).unique hpf' hpg
      intro i
      have hh' := congrArg (fun w : G.Walk (g 0) (g (Fin.last k)) => w.getVert i) hh
      exact (SimpleGraph.Walk.getVert_copy pf i hfst hsnd).symm.trans hh'
    apply SimpleGraph.Copy.ext
    intro i
    have hi : p.getVert i.val = i := Fin.ext (ascendingWalk_getVert _ _ _ _ (by omega))
    have hh := heq i.val
    change (p.map f.toHom).getVert i.val = (p.map g.toHom).getVert i.val at hh
    rw [SimpleGraph.Walk.getVert_map, SimpleGraph.Walk.getVert_map, hi] at hh
    exact hh
  · intro ⟨⟨u,v⟩,h⟩
    obtain ⟨q,hq,hlen⟩ := hG.connected.exists_path_of_dist u v
    have hl : q.length = k := hlen.trans h
    let f : (pathGraph (k+1)).Copy G :=
      (cast (by rw [hl]) hq.pathGraphCopy)
    refine ⟨f, Subtype.ext ?_⟩
    cases hl
    change (hq.pathGraphCopy 0, hq.pathGraphCopy (Fin.last q.length)) = (u,v)
    apply Prod.ext
    · change q.support[0] = u
      rw [← q.getVert_eq_support_getElem (Nat.zero_le _), SimpleGraph.Walk.getVert_zero]
    · change q.support[q.length] = v
      rw [← q.getVert_eq_support_getElem le_rfl, SimpleGraph.Walk.getVert_length]

end Math22.P05.Spider
