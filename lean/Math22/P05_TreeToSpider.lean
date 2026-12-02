import Math22.P05_RigidityHelpers

/-! # Trees with a single branching vertex are spiders -/

namespace Math22.P05

open Classical BigOperators P04 Polynomial SimpleGraph TranspositionMoments

section TreeToSpider

private theorem tree_path_step_dichotomy {W : Type*} [Fintype W] {H : SimpleGraph W}
    (hH : H.IsTree) {c u v : W} (huv : H.Adj u v)
    (pu : H.Walk c u) (hpu : pu.IsPath) (pv : H.Walk c v) (hpv : pv.IsPath) :
    pv = pu.concat huv ∨ pu = pv.concat huv.symm := by
  by_cases hmem : v ∈ pu.support
  · exact Or.inr (hH.isAcyclic.path_concat hpv hpu huv.symm hmem)
  · exact Or.inl ((hH.existsUnique_path c v).unique hpv (hpu.concat hmem huv))

private theorem walk_prefix_of_isPath {W : Type*} {H : SimpleGraph W} {c v : W}
    (p : H.Walk c v) (hp : p.IsPath) (r : ℕ) (hr : r ≤ p.length) :
    ∃ q : H.Walk c (p.getVert r),
      q.IsPath ∧ q.length = r ∧ (∀ x ∈ q.support, x ∈ p.support) ∧
      (1 ≤ r → q.getVert 1 = p.getVert 1) := by
  induction p generalizing r with
  | nil =>
    have hr0 : r = 0 := by simp at hr; omega
    subst hr0
    exact ⟨.nil, SimpleGraph.Walk.IsPath.nil, rfl, fun _ h => h, fun h => by omega⟩
  | @cons a b d hab p' ih =>
    cases r with
    | zero =>
      exact ⟨.nil, SimpleGraph.Walk.IsPath.nil, rfl,
        fun x hx => by
          change x ∈ [a] at hx
          change x ∈ a :: p'.support
          exact List.mem_cons.mpr (Or.inl (List.mem_singleton.mp hx)),
        fun h => by omega⟩
    | succ r' =>
      have hr' : r' ≤ p'.length := by simp at hr; omega
      obtain ⟨q', hq'_path, hq'_len, hq'_supp, _⟩ := ih hp.of_cons r' hr'
      have ha_not : a ∉ q'.support := fun ha =>
        (List.nodup_cons.mp hp.support_nodup).1 (hq'_supp a ha)
      refine ⟨SimpleGraph.Walk.cons hab q', hq'_path.cons ha_not, by simp [hq'_len], ?_, fun _ => by simp [SimpleGraph.Walk.getVert]⟩
      intro x hx
      change x ∈ a :: q'.support at hx
      change x ∈ a :: p'.support
      exact List.mem_cons.mpr ((List.mem_cons.mp hx).imp id (hq'_supp x))

/-- A finite tree with a unique vertex of degree at least `3` (of degree `d ≥ 3`) is isomorphic
to a concrete spider `Spider.graph b` on `Fin d` arms with positive arm lengths. -/
theorem tree_of_branchDegrees_singleton_iso_spider {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} (hH : H.IsTree) {d : ℕ} (hd : 3 ≤ d)
    (hbr : branchDegrees H = {d}) :
    ∃ (b : Fin d → ℕ), (∀ i, 0 < b i) ∧ Nonempty (H ≃g Spider.graph b) := by
  have hmem_d : d ∈ branchDegrees H := by rw [hbr]; simp
  obtain ⟨c, hc_mem, hc_deg⟩ := Multiset.mem_map.mp hmem_d
  have hc_ge3 : 3 ≤ H.degree c := (Finset.mem_filter.mp (Finset.mem_def.mpr hc_mem)).2
  have hdeg_other : ∀ v : W, v ≠ c → H.degree v ≤ 2 := by
    intro v hvc
    by_contra hbig
    have hv3 : 3 ≤ H.degree v := by omega
    have hcard_br : (Finset.univ.filter fun u : W => 3 ≤ H.degree u).card = 1 := by
      have := congrArg Multiset.card hbr
      simpa [branchDegrees, Finset.card_def] using this
    have hsub : ({c, v} : Finset W) ⊆ Finset.univ.filter fun u : W => 3 ≤ H.degree u := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc_ge3⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv3⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_pair hvc.symm, hcard_br] at this
    omega
  let eNb : Fin d ≃ H.neighborSet c :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, SimpleGraph.card_neighborSet_eq_degree, hc_deg])
  let pathTo (v : W) : {p : H.Walk c v // p.IsPath} :=
    ⟨(hH.existsUnique_path c v).choose, (hH.existsUnique_path c v).choose_spec.1⟩
  have pathTo_unique {v : W} (p : H.Walk c v) (hp : p.IsPath) : p = (pathTo v).1 :=
    (hH.existsUnique_path c v).unique hp (pathTo v).2
  have pathTo_len (v : W) : (pathTo v).1.length = H.dist c v :=
    Spider.tree_path_length_eq_dist hH (pathTo v).1 (pathTo v).2
  have getVert_inj {v : W} {i j : ℕ} (hi : i ≤ (pathTo v).1.length)
      (hj : j ≤ (pathTo v).1.length)
      (heq : (pathTo v).1.getVert i = (pathTo v).1.getVert j) : i = j := by
    have hnd := (pathTo v).2.support_nodup
    have hls := (pathTo v).1.length_support
    have h1 := SimpleGraph.Walk.getVert_eq_support_getElem (pathTo v).1 hi
    have h2 := SimpleGraph.Walk.getVert_eq_support_getElem (pathTo v).1 hj
    have hfin := (List.nodup_iff_injective_getElem.mp hnd)
      (a₁ := ⟨i, by omega⟩) (a₂ := ⟨j, by omega⟩) (h1.symm.trans (heq.trans h2))
    exact congrArg Fin.val hfin
  let firstStep (v : W) (hv : v ≠ c) : H.neighborSet c :=
    ⟨(pathTo v).1.getVert 1, by
      cases hp : (pathTo v).1 with
      | nil => exact absurd rfl hv
      | @cons _ w _ hcw _ => simp [SimpleGraph.Walk.getVert, SimpleGraph.mem_neighborSet, hcw]⟩
  let armOf (v : W) (hv : v ≠ c) : Fin d := eNb.symm (firstStep v hv)
  have armOf_concat {u v : W} (hu : u ≠ c) (hv : v ≠ c) (huv : H.Adj u v)
      (hcat : (pathTo v).1 = (pathTo u).1.concat huv) :
      armOf v hv = armOf u hu ∧ H.dist c v = H.dist c u + 1 := by
    have hlen : H.dist c v = H.dist c u + 1 := by
      rw [← pathTo_len v, ← pathTo_len u, hcat, SimpleGraph.Walk.length_concat]
    have hfs : firstStep v hv = firstStep u hu := by
      apply Subtype.ext
      change (pathTo v).1.getVert 1 = (pathTo u).1.getVert 1
      rw [hcat]
      cases hp : (pathTo u).1 with
      | nil => exact absurd rfl hu
      | cons _ _ => simp [SimpleGraph.Walk.concat_cons]
    exact ⟨congrArg eNb.symm hfs, hlen⟩
  have dist_pos {v : W} (hv : v ≠ c) : 1 ≤ H.dist c v := by
    rw [← pathTo_len v]
    cases hp : (pathTo v).1 with
    | nil => exact absurd rfl hv
    | cons _ _ => simp
  have armOf_getVert {v : W} (hv : v ≠ c) {r : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ (pathTo v).1.length) :
      ∃ hr_ne : (pathTo v).1.getVert r ≠ c,
        armOf ((pathTo v).1.getVert r) hr_ne = armOf v hv ∧
        H.dist c ((pathTo v).1.getVert r) = r := by
    obtain ⟨q, hq_path, hq_len, _, hq_step⟩ := walk_prefix_of_isPath (pathTo v).1 (pathTo v).2 r hr2
    have hne : (pathTo v).1.getVert r ≠ c := by
      intro heq
      have h0 : (pathTo v).1.getVert 0 = c := SimpleGraph.Walk.getVert_zero _
      have := getVert_inj (by omega) hr2 (h0.trans heq.symm)
      omega
    refine ⟨hne, ?_, ?_⟩
    · have hp_eq : (pathTo ((pathTo v).1.getVert r)).1 = q := (pathTo_unique q hq_path).symm
      have hfs : firstStep ((pathTo v).1.getVert r) hne = firstStep v hv := by
        apply Subtype.ext
        change (pathTo _).1.getVert 1 = (pathTo v).1.getVert 1
        rw [hp_eq]
        exact hq_step hr1
      exact congrArg eNb.symm hfs
    · rw [← pathTo_len, ← pathTo_unique q hq_path, hq_len]
  have dist_inj_on_arm {u v : W} (hu : u ≠ c) (hv : v ≠ c)
      (harm : armOf u hu = armOf v hv) (hdist : H.dist c u = H.dist c v) : u = v := by
    by_contra huv
    have hlen_eq : (pathTo u).1.length = (pathTo v).1.length := by
      rw [pathTo_len u, pathTo_len v, hdist]
    have h1_eq : (pathTo u).1.getVert 1 = (pathTo v).1.getVert 1 := by
      have := congrArg (fun i => (eNb i).1) harm
      simpa [armOf, firstStep] using this
    let S := (Finset.range ((pathTo u).1.length + 1)).filter
      fun k => (pathTo u).1.getVert k = (pathTo v).1.getVert k
    have h1_mem : 1 ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, h1_eq⟩
      have := dist_pos hu; rw [← pathTo_len u] at this; omega
    have hS_ne : S.Nonempty := ⟨1, h1_mem⟩
    let k := S.max' hS_ne
    have hk_mem : k ∈ S := Finset.max'_mem S hS_ne
    have hk_ge1 : 1 ≤ k := Finset.le_max' S 1 h1_mem
    have hk_le : k ≤ (pathTo u).1.length := by
      have := Finset.mem_range.mp (Finset.mem_filter.mp hk_mem).1; omega
    have hk_eq : (pathTo u).1.getVert k = (pathTo v).1.getVert k := (Finset.mem_filter.mp hk_mem).2
    have hk_lt : k < (pathTo u).1.length := by
      by_contra hge
      have hkeq : k = (pathTo u).1.length := by omega
      have hu_end := SimpleGraph.Walk.getVert_length (pathTo u).1
      have hv_end := SimpleGraph.Walk.getVert_length (pathTo v).1
      rw [hkeq, hu_end, hlen_eq, hv_end] at hk_eq
      exact huv hk_eq
    have hk1_ne : (pathTo u).1.getVert (k + 1) ≠ (pathTo v).1.getVert (k + 1) := by
      intro heq
      have hmem1 : k + 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), heq⟩
      have := Finset.le_max' S (k + 1) hmem1
      omega
    let x := (pathTo u).1.getVert k
    obtain ⟨hx_ne, _, hx_dist⟩ := armOf_getVert hu hk_ge1 hk_le
    let y0 := (pathTo u).1.getVert (k - 1)
    let y1 := (pathTo u).1.getVert (k + 1)
    let y2 := (pathTo v).1.getVert (k + 1)
    have hxy0 : H.Adj x y0 := by
      have := (pathTo u).1.adj_getVert_succ (i := k - 1) (by omega)
      have hkk : k - 1 + 1 = k := by omega
      rw [hkk] at this
      exact this.symm
    have hxy1 : H.Adj x y1 := (pathTo u).1.adj_getVert_succ hk_lt
    have hxy2 : H.Adj x y2 := by
      change H.Adj ((pathTo u).1.getVert k) ((pathTo v).1.getVert (k + 1))
      rw [hk_eq]
      exact (pathTo v).1.adj_getVert_succ (by omega)
    have hy01 : y0 ≠ y1 := by
      intro h
      have := getVert_inj (by omega) (by omega) h
      omega
    have hy02 : y0 ≠ y2 := by
      intro h
      obtain ⟨_, _, hy2_dist⟩ := armOf_getVert hv (by omega : 1 ≤ k + 1) (by omega)
      have hy0_dist : H.dist c y0 = k - 1 := by
        by_cases hk1 : k = 1
        · have hy0c : y0 = c := by simp [y0, hk1]
          rw [hy0c, SimpleGraph.dist_self, hk1]
        · obtain ⟨_, _, hd0⟩ := armOf_getVert hu (by omega : 1 ≤ k - 1) (by omega)
          exact hd0
      change H.dist c y2 = k + 1 at hy2_dist
      have h_eq_d : H.dist c y0 = H.dist c y2 := congrArg (H.dist c) h
      omega
    have hsub3 : ({y0, y1, y2} : Finset W) ⊆ H.neighborFinset x := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [SimpleGraph.mem_neighborFinset]
      rcases hz with rfl | rfl | rfl
      · exact hxy0
      · exact hxy1
      · exact hxy2
    have hcard3 : ({y0, y1, y2} : Finset W).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hy01, hy02]),
        Finset.card_pair hk1_ne]
    have hdeg3 : 3 ≤ H.degree x := by
      rw [SimpleGraph.degree, ← hcard3]
      exact Finset.card_le_card hsub3
    have hdeg2 := hdeg_other x hx_ne
    omega
  let armSet (i : Fin d) : Finset W :=
    Finset.univ.filter fun v => ∃ hv : v ≠ c, armOf v hv = i
  let b (i : Fin d) : ℕ := (armSet i).card
  have hb_pos (i : Fin d) : 0 < b i := by
    have hmem : (eNb i).1 ∈ armSet i := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (eNb i).2.ne', ?_⟩
      have hwalk : (pathTo (eNb i).1).1 = SimpleGraph.Walk.cons (eNb i).2 .nil :=
        (pathTo_unique _ (SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by
          simp [(eNb i).2.ne]))).symm
      have hfs : firstStep (eNb i).1 (eNb i).2.ne' = eNb i := by
        apply Subtype.ext
        change (pathTo (eNb i).1).1.getVert 1 = (eNb i).1
        rw [hwalk]; rfl
      simp [armOf, hfs]
    exact Finset.card_pos.mpr ⟨_, hmem⟩
  have hdist_le_b {v : W} (hv : v ≠ c) : H.dist c v ≤ b (armOf v hv) := by
    let f : Fin (H.dist c v) ↪ W :=
      ⟨fun r => (pathTo v).1.getVert (r.val + 1), fun r1 r2 h => by
        have hlen_p := pathTo_len v
        have := getVert_inj (v := v) (by omega) (by omega) h
        exact Fin.ext (by omega)⟩
    have hsub : Finset.univ.image f ⊆ armSet (armOf v hv) := by
      intro x hx
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx
      have hlen_p := pathTo_len v
      obtain ⟨hne, harm, _⟩ := armOf_getVert hv (by omega : 1 ≤ r.val + 1) (by omega)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, harm⟩
    have := Finset.card_le_card hsub
    rwa [Finset.card_image_of_injective _ f.injective, Finset.card_univ, Fintype.card_fin] at this
  refine ⟨b, hb_pos, ?_⟩
  let toFun : W → Spider.Vertex b := fun v =>
    if hv : v = c then none
    else some ⟨armOf v hv, ⟨H.dist c v - 1, by
      have h1 := dist_pos hv; have h2 := hdist_le_b hv; omega⟩⟩
  have hinj : Function.Injective toFun := by
    intro u v huv
    by_cases hu : u = c
    · by_cases hv : v = c
      · exact hu.trans hv.symm
      · simp [toFun, hu, hv] at huv
    · by_cases hv : v = c
      · simp [toFun, hu, hv] at huv
      · simp only [toFun, dif_neg hu, dif_neg hv] at huv
        have hp : (⟨armOf u hu, ⟨H.dist c u - 1, _⟩⟩ : Σ i : Fin d, Fin (b i)) =
            ⟨armOf v hv, ⟨H.dist c v - 1, _⟩⟩ := Option.some.inj huv
        have harm : armOf u hu = armOf v hv := congrArg Sigma.fst hp
        have hd_sub : H.dist c u - 1 = H.dist c v - 1 := by
          exact congrArg (fun p : Σ i, Fin (b i) => p.2.val) hp
        have hdu := dist_pos hu
        have hdv := dist_pos hv
        exact dist_inj_on_arm hu hv harm (by omega)
  let hhom : H →g Spider.graph b :=
    ⟨toFun, fun {u v} huv => by
      dsimp [toFun]
      split_ifs with hu hv hv
      · exact absurd (hu.trans hv.symm) huv.ne
      · subst hu
        change H.dist u v - 1 = 0
        have : H.dist u v = 1 :=
          (Spider.tree_path_length_eq_dist hH (SimpleGraph.Walk.cons huv .nil)
            (SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [huv.ne]))).symm
        omega
      · subst hv
        change H.dist v u - 1 = 0
        have : H.dist v u = 1 :=
          (Spider.tree_path_length_eq_dist hH (SimpleGraph.Walk.cons huv.symm .nil)
            (SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [huv.ne']))).symm
        omega
      · rcases tree_path_step_dichotomy hH huv (pathTo u).1 (pathTo u).2 (pathTo v).1 (pathTo v).2 with
          hcat | hcat
        · obtain ⟨harm, hdist⟩ := armOf_concat hu hv huv hcat
          have hdu := dist_pos hu
          refine ⟨harm.symm, Or.inl (by dsimp; omega)⟩
        · obtain ⟨harm, hdist⟩ := armOf_concat hv hu huv.symm hcat
          have hdv := dist_pos hv
          refine ⟨harm, Or.inr (by dsimp; omega)⟩⟩
  have hcardV : Fintype.card W = Fintype.card (Spider.Vertex b) := by
    rw [Fintype.card_option, Fintype.card_sigma]
    have hpart : (Finset.univ.erase c : Finset W) = Finset.univ.biUnion armSet := by
      ext x
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_biUnion, armSet,
        Finset.mem_filter, true_and]
      exact ⟨fun hx => ⟨armOf x hx, hx, rfl⟩, fun ⟨_, hx, _⟩ => hx⟩
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin d)) armSet := by
      intro i _ j _ hij
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨hx, hi⟩ := (Finset.mem_filter.mp hx1).2
      obtain ⟨_, hj⟩ := (Finset.mem_filter.mp hx2).2
      exact hij (hi.symm.trans hj)
    have hsum : ∑ i : Fin d, b i = (Finset.univ.erase c : Finset W).card := by
      rw [hpart, Finset.card_biUnion hdisj]
    have hcard_erase : (Finset.univ.erase c : Finset W).card + 1 = Fintype.card W := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ]
      have : 1 ≤ Fintype.card W := Fintype.card_pos_iff.mpr ⟨c⟩
      omega
    have hfin : ∑ i : Fin d, Fintype.card (Fin (b i)) = ∑ i : Fin d, b i := by
      simp [Fintype.card_fin]
    omega
  have hcardE : (edgeFin H).card = (edgeFin (Spider.graph b)).card := by
    have h1 := card_edgeFin_of_isTree hH
    have h2 := card_edgeFin_of_isTree (Spider.graph_isTree b)
    omega
  exact ⟨isoOfInjectiveHomCardEdge' hhom hinj hcardV hcardE⟩
end TreeToSpider

end Math22.P05
