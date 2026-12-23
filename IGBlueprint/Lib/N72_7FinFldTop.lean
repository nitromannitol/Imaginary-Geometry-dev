import IGBlueprint.Lib.N57_2FinUnq
import InteractingSLE.Foundations.Topology.PathComplement.Torhorst

/-!
# Node 72.7, `DenseStep`: a band has no dead end

`core`: an open set `G` of the sphere whose boundary, up to one point `z`, is off the band, and which contains neither the start of the path nor, up to its boundary,
the finish, does not meet the band. A side of the band which enters `G` passes the boundary of `G` in the band before and after, so twice at `z`. A disk of the band
which meets `G` is in `G` up to `z`; then its two corners are both `z`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N72_7Fin.Fld

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (front_rim)
open IGBlueprint.Lib.N57_2Fin (rim_of of_rim disk_open disk_conn enter_front)

variable {W : BankPair} {X : Curve} {G : Set Sph} {z : Sph}

/-- A connected set with a point in `G` and a point off `G` meets the boundary of `G`. -/
theorem meets {α : Type*} [TopologicalSpace α] {S G : Set α} (hS : IsPreconnected S) {a b : α} (ha : a ∈ S) (haG : a ∈ G) (hb : b ∈ S) (hbG : b ∉ G) :
    ∃ c ∈ S, c ∈ frontier G := by
  by_contra h
  push Not at h
  have h1 : S ⊆ interior G ∪ interior Gᶜ := fun x hx => by
    have h2 := h x hx
    rw [frontier_eq_closure_inter_closure, mem_inter_iff, not_and_or] at h2
    rcases h2 with h2 | h2
    · right; rw [interior_compl]; exact h2
    · left; rw [closure_compl] at h2; exact not_not.1 h2
  have h3 : a ∈ interior G := (h1 ha).resolve_right fun h => interior_subset h haG
  exact hbG (interior_subset (hS.subset_left_of_subset_union isOpen_interior isOpen_interior
    (disjoint_compl_right.mono interior_subset interior_subset) h1 ⟨a, ha, h3⟩ hb))

/-- An open connected set of the open half-plane stays connected without one point, and is not one point. -/
theorem punct {U : Set Sph} (ho : IsOpen U) (hc : IsConnected U) (hU : U ⊆ half) (z : Sph) :
    IsPreconnected (U \ {z}) ∧ ∀ V : Set Sph, IsOpen V → (U ∩ V).Nonempty → ∃ x ∈ U \ {z}, x ∈ V := by
  let U' : Set ℂ := pt ⁻¹' U
  have hpt : Topology.IsOpenEmbedding (pt : ℂ → Sph) := OnePoint.isOpenEmbedding_coe
  have hU' : IsOpen U' := ho.preimage hpt.continuous
  have e : pt '' U' = U := image_preimage_eq_of_subset fun x hx => by obtain ⟨w, -, rfl⟩ := hU hx; exact ⟨w, rfl⟩
  have hc' : IsPreconnected U' := hc.isPreconnected.preimage_of_isOpenMap hpt.injective hpt.isOpenMap fun x hx => by
    obtain ⟨w, -, rfl⟩ := hU hx; exact ⟨w, rfl⟩
  constructor
  · by_cases hz : z ∈ U
    · obtain ⟨w, hw, rfl⟩ := e ▸ hz
      obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hU' w hw
      have h1 := (InteractingSLE.isPreconnected_diff_singleton_of_ball_subset hc' hε hb).image pt hpt.continuous.continuousOn
      rwa [image_sdiff hpt.injective, e, image_singleton] at h1
    · rw [sdiff_singleton_eq_self hz]; exact hc.isPreconnected
  · rintro V hV ⟨x, hx, hxV⟩
    obtain ⟨w, hw, rfl⟩ := e ▸ hx
    have h1 : IsOpen (U' ∩ pt ⁻¹' V) := hU'.inter (hV.preimage hpt.continuous)
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 h1 w ⟨hw, hxV⟩
    have hd : (⟨w.re + ε / 2, w.im⟩ : ℂ) ∈ Metric.ball w ε := by
      rw [Metric.mem_ball, dist_eq_norm, show (⟨w.re + ε / 2, w.im⟩ : ℂ) - w = ((ε / 2 : ℝ) : ℂ) from Complex.ext (by simp) (by simp), Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
      linarith
    by_cases hz : pt w = z
    · refine ⟨_, ⟨(hb hd).1, fun h => ?_⟩, (hb hd).2⟩
      have h2 := congrArg Complex.re (hpt.injective ((show pt _ = z from h).trans hz.symm))
      simp only at h2; linarith
    · exact ⟨_, ⟨hw, hz⟩, hxV⟩

/-- **The sides.** -/
theorem side_off (h : W.ordered X) (hG : IsOpen G) (hf : ∀ w ∈ frontier G, w = z ∨ w ∉ W.closed) (h0 : X.start ∉ G) (h1 : X.finish ∉ G) (s : Side) :
    ∀ x ∈ (W s).trace, x ∉ G := by
  rintro _ ⟨u, hu, rfl⟩ hx
  obtain ⟨hs, e0, e1⟩ : (W s).Simple ∧ (W s).run 0 = X.finish ∧ (W s).run 1 = X.start := by
    have := h.1 s; exact ⟨this.1, this.2.1, this.2.2⟩
  have hc := N17_2Window.continuous_run (W s)
  have key : ∀ v ∈ Icc (0 : ℝ) 1, (W s).run v ∈ frontier G → (W s).run v = z := fun v hv hv' =>
    (hf _ hv').resolve_right fun h => h (Or.inr (rim_of ⟨v, hv, rfl⟩))
  obtain ⟨_, ⟨a, ha, rfl⟩, ha'⟩ := meets (isPreconnected_Icc.image _ hc.continuousOn) (mem_image_of_mem _ (⟨hu.1, le_rfl⟩ : u ∈ Icc 0 u)) hx
    (mem_image_of_mem _ (⟨le_rfl, hu.1⟩ : (0 : ℝ) ∈ Icc 0 u)) (e0 ▸ h1)
  obtain ⟨_, ⟨b, hb, rfl⟩, hb'⟩ := meets (isPreconnected_Icc.image _ hc.continuousOn) (mem_image_of_mem _ (⟨le_rfl, hu.2⟩ : u ∈ Icc u 1)) hx
    (mem_image_of_mem _ (⟨hu.2, le_rfl⟩ : (1 : ℝ) ∈ Icc u 1)) (e1 ▸ h0)
  have ha1 : a ∈ Icc (0 : ℝ) 1 := ⟨ha.1, ha.2.trans hu.2⟩
  have hb1 : b ∈ Icc (0 : ℝ) 1 := ⟨hu.1.trans hb.1, hb.2⟩
  have e : a = b := hs ha1 hb1 ((key a ha1 ha').trans (key b hb1 hb').symm)
  have e2 : a = u := le_antisymm ha.2 (e ▸ hb.1)
  rw [e2, hG.frontier_eq] at ha'
  exact ha'.2 hx

/-- **A band has no dead end.** -/
theorem core (h : W.ordered X) (hU : ∀ C ∈ W.disks, C.U ⊆ half) (hG : IsOpen G) (hf : ∀ w ∈ frontier G, w = z ∨ w ∉ W.closed) (h0 : X.start ∉ G)
    (h1 : X.finish ∉ G) : ∀ x ∈ W.closed, x ∉ G := by
  have hr : ∀ x ∈ W.rim, x ∉ G := fun x hx => by
    obtain ⟨s, hs⟩ := of_rim hx; exact side_off h hG hf h0 h1 s x hs
  rintro x (hx | hx) hxG
  · obtain ⟨C, hC, hxC⟩ := mem_iUnion₂.1 hx
    obtain ⟨p1, p2⟩ := punct (disk_open hC) (disk_conn hC) (hU C hC) z
    obtain ⟨y, hy, hyG⟩ := p2 G hG ⟨x, hxC, hxG⟩
    have h2 : C.U \ {z} ⊆ G := fun w hw => by
      by_contra hwG
      obtain ⟨c, hc, hc'⟩ := meets p1 hy hyG hw hwG
      exact (hf c hc').elim hc.2 fun h => h (Or.inl (mem_iUnion₂.2 ⟨C, hC, hc.1⟩))
    have h3 : C.U ⊆ closure G := fun w hw => by
      refine mem_closure_iff.2 fun V hV hwV => ?_
      obtain ⟨y, hy, hyV⟩ := p2 V hV ⟨w, hw, hwV⟩
      exact ⟨y, hyV, h2 hy⟩
    have h4 : ∀ w ∈ frontier C.U, w = z := fun w hw => by
      have hw' := front_rim hC hw
      refine (hf w ?_).resolve_right fun h => h (Or.inr hw')
      rw [hG.frontier_eq]
      exact ⟨closure_minimal h3 isClosed_closure (frontier_subset_closure hw), hr w hw'⟩
    obtain ⟨e1, e2⟩ := enter_front hC
    exact N47_2Fin.disk_ne hC ((h4 _ e2).trans (h4 _ e1).symm)
  · exact hr x hx hxG

end IGBlueprint.Lib.N72_7Fin.Fld
