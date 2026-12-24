import IGBlueprint.Lib.N14_1FinTrcRomSlt
import IGBlueprint.Lib.N37_4FinTop

/-!
# Node 14.1, room at a tip: the pockets

The slit is `S₀ ∪ K₁`: the last part `S₀` is in a disk `B` of the plane, the first part `K₁` is off a small ball `D` around the tip.

* `join_goal`: a point of the region off `B` is joined to the goal in the region off `D` (Janiszewski's theorem).
* **`pocket`**: if `Φ z` is not in `B`, then `z` is farther from the origin of the chart than the images of the points in front of the tip.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N14_1FinTrcRom
open IGBlueprint IGBlueprint.Lib.N14_1FinTrcFwd
open IGBlueprint.Lib.N10_7Fin (Zp)
open IGBlueprint.Lib.N9_3Fin (ext)
open QuantumZipper (H)

attribute [-instance] curveTopology

variable {Φ : SphereMap} {j σ : Side} {X S : Set Sph} {τ : Sph} {u : ℂ → ℝ} {E : ℝ}

/-- The parts of the slit. -/
structure Prt (X S : Set Sph) (S₀ K₁ B D : Set ℂ) : Prop where
  eq : pt ⁻¹' S = S₀ ∪ K₁
  cpt : IsCompact S₀
  cl : IsClosed (Hᶜ ∪ (K₁ ∪ pt ⁻¹' X))
  one : (S₀ ∩ (K₁ ∪ pt ⁻¹' X)).Subsingleton
  dsk : IsCompact D
  off : Disjoint D (K₁ ∪ pt ⁻¹' X)
  subS : S₀ ⊆ B
  subD : D ⊆ B
  up : B ⊆ H
  cmp : IsCompact B
  con : IsPreconnected Bᶜ

theorem H_iff {z : ℂ} : z ∈ H ↔ pt z ∈ half := N17_2Chart.mem_half.symm

theorem join_goal {S₀ K₁ B D : Set ℂ} (h : Slt Φ j σ X S τ) (hτ : τ ∈ S) (hP : Prt X S S₀ K₁ B D) {z g : ℂ} (hz : pt z ∈ Φ '' half) (hg : pt g ∈ Φ '' half)
    (hzB : z ∉ B) (hgB : g ∉ B) : ∃ C : Set ℂ, IsPreconnected C ∧ z ∈ C ∧ g ∈ C ∧ pt '' C ⊆ Φ '' half ∧ Disjoint C D := by
  have hsub : D ∪ S₀ ⊆ B := union_subset hP.subD hP.subS
  have h1 : g ∈ connectedComponentIn (D ∪ S₀)ᶜ z :=
    hP.con.subset_connectedComponentIn hzB (compl_subset_compl.2 hsub) hgB
  have hW : pt ⁻¹' (Φ '' half) ⊆ H \ (K₁ ∪ pt ⁻¹' X) := by
    rintro w ⟨p, hp, e⟩
    refine ⟨H_iff.2 (e ▸ h.zp.up hp), ?_⟩
    rintro (h2 | h2)
    · exact h.offS p hp (e ▸ (show w ∈ pt ⁻¹' S by rw [hP.eq]; exact .inr h2))
    · exact h.offX p hp (e ▸ h2)
  have hWc : IsPreconnected (pt ⁻¹' (Φ '' half)) := by
    have e : Φ '' half = pt '' (pt ⁻¹' (Φ '' half)) := by
      rw [image_preimage_eq_inter_range]; symm
      refine inter_eq_left.2 ?_
      rintro _ ⟨p, hp, rfl⟩
      obtain ⟨w, -, e⟩ := h.zp.up hp
      exact ⟨w, e⟩
    have h2 : IsPreconnected (Φ '' half) := ((convex_halfSpace_im_gt 0).isPreconnected.image _ OnePoint.continuous_coe.continuousOn : IsPreconnected half).image _ (h.zp.cont.mono subset_closure)
    rw [e] at h2
    exact (OnePoint.isOpenEmbedding_coe.isInducing.isPreconnected_image).1 h2
  have h2 : g ∈ connectedComponentIn (H \ (K₁ ∪ pt ⁻¹' X)) z := hWc.subset_connectedComponentIn hz hW hg
  have h3 : ((D ∪ S₀) ∩ (K₁ ∪ pt ⁻¹' X)).Subsingleton := by
    rw [union_inter_distrib_right, hP.off.inter_eq, empty_union]; exact hP.one
  have h4 := N37_4Fin.sep (hP.dsk.union hP.cpt) (hsub.trans hP.up) hP.cl h3.isPreconnected h1 h2
  have hzm : z ∈ H \ ((D ∪ S₀) ∪ (K₁ ∪ pt ⁻¹' X)) := by
    by_contra hn
    rw [connectedComponentIn_eq_empty hn] at h4
    exact h4
  set C := connectedComponentIn (H \ ((D ∪ S₀) ∪ (K₁ ∪ pt ⁻¹' X))) z
  have hC := connectedComponentIn_subset (H \ ((D ∪ S₀) ∪ (K₁ ∪ pt ⁻¹' X))) z
  refine ⟨C, isPreconnected_connectedComponentIn, mem_connectedComponentIn hzm, h4, ?_, ?_⟩
  · refine h.stay hτ (isPreconnected_connectedComponentIn.image _ OnePoint.continuous_coe.continuousOn) ?_ ?_ ?_
      ⟨pt z, ⟨z, mem_connectedComponentIn hzm, rfl⟩, hz⟩
    · rintro _ ⟨w, hw, rfl⟩; exact H_iff.1 (hC hw).1
    · refine disjoint_left.2 ?_
      rintro _ ⟨w, hw, rfl⟩ h5
      have h6 : w ∈ S₀ ∪ K₁ := by rw [← hP.eq]; exact h5
      exact (hC hw).2 (h6.elim (fun h7 => .inl (.inr h7)) fun h7 => .inr (.inl h7))
    · refine disjoint_left.2 ?_
      rintro _ ⟨w, hw, rfl⟩ h5
      exact (hC hw).2 (.inr (.inr h5))
  · exact disjoint_left.2 fun w hw hd => (hC hw).2 (.inl (.inl hd))

/-- **No pocket at the tip reaches out of `B`.** -/
theorem pocket {S₀ K₁ B D : Set ℂ} (h : Slt Φ j σ X S τ) (hτ : τ ∈ S) (hP : Prt X S S₀ K₁ B D) (hu : Tfn u E) (hE : E ≤ 1 / 100) (hu0 : ∀ z ∉ D, u z = 0)
    {I : Set Sph} (hI : IsPreconnected I) (hIc : I ⊆ closure half) (hI0 : pt 0 ∈ I) (hIu : ∀ p ∈ I, ext u (Φ p) = 1)
    {v z : ℂ} (hv : pt v ∈ I) (hz : 0 ≤ z.im) (hzB : ∀ w ∈ B, Φ (pt z) ≠ pt w) : ‖v‖ ≤ ‖z‖ := by
  have hBc : IsClosed (pt '' B) := (hP.cmp.image OnePoint.continuous_coe).isClosed
  have h0B : pt 0 ∉ pt '' B := by
    rintro ⟨w, hw, e⟩
    have := hP.up hw
    rw [OnePoint.coe_injective e] at this
    exact lt_irrefl (0 : ℝ) (by simpa using (show 0 < (0 : ℂ).im from this))
  -- near the infinity of the chart the images are off `B`
  obtain ⟨N, hN0, hN⟩ : ∃ N : ℝ, 0 < N ∧ ∀ y, N ≤ y → Φ (pt ((y : ℂ) * Complex.I)) ∈ (pt '' B)ᶜ := by
    have h1 : Tendsto (fun y : ℝ => pt ((y : ℂ) * Complex.I)) atTop (𝓝[closure half] pole) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · refine N9_3Fin.tendsto_pt_pole_norm.comp (tendsto_comap_iff.2 ?_)
        refine tendsto_abs_atTop_atTop.congr fun y => ?_
        simp
      · filter_upwards [eventually_ge_atTop 0] with y hy
        exact closed_pt (by simpa using hy)
    have h2 := (h.zp.cont pole N1_1.pole_mem_closure_half).tendsto.comp h1
    rw [h.top] at h2
    obtain ⟨N, hN⟩ := eventually_atTop.1 (h2.eventually (hBc.isOpen_compl.mem_nhds h0B))
    exact ⟨max N 1, by positivity, fun y hy => hN y ((le_max_left _ _).trans hy)⟩
  have hN' : pt ((N : ℂ) * Complex.I) ∈ half := N17_2Chart.mem_half.2 (by simpa using hN0)
  have hoff : ∀ w : ℂ, w ∉ B → u w = 0 := fun w hw => hu0 w fun h => hw (hP.subD h)
  -- the points of the open half-plane
  have key : ∀ z : ℂ, 0 < z.im → Φ (pt z) ∉ pt '' B → ‖v‖ < ‖z‖ := fun z hz hzB => by
    have hzh : pt z ∈ half := N17_2Chart.mem_half.2 hz
    obtain ⟨z', hz', ez⟩ := h.zp.up hzh
    obtain ⟨g, hg', eg⟩ := h.zp.up hN'
    obtain ⟨C, c1, c2, c3, c4, c5⟩ := join_goal h hτ hP (z := z') (g := g) ⟨_, hzh, ez.symm⟩ ⟨_, hN', eg.symm⟩
      (fun h1 => hzB ⟨z', h1, ez⟩) (fun h1 => hN N le_rfl ⟨g, h1, eg⟩)
    set L : Set Sph := (fun y : ℝ => pt ((y : ℂ) * Complex.I)) '' Ici N
    have hL : IsPreconnected (insert pole L) := by
      refine (isPreconnected_Ici.image _ (OnePoint.continuous_coe.comp (by fun_prop)).continuousOn).subset_closure (subset_insert _ _)
        (insert_subset ?_ subset_closure)
      refine mem_closure_of_tendsto (b := atTop) (f := fun y : ℝ => pt ((y : ℂ) * Complex.I)) ?_ ?_
      · refine N9_3Fin.tendsto_pt_pole_norm.comp (tendsto_comap_iff.2 ?_)
        refine tendsto_abs_atTop_atTop.congr fun y => ?_
        simp
      · filter_upwards [eventually_ge_atTop N] with y hy using ⟨y, hy, rfl⟩
    have hCc : IsPreconnected (iv Φ '' (pt '' C)) := iv_conn h.zp (c1.image _ OnePoint.continuous_coe.continuousOn) c4
    have hgm : iv Φ (pt g) = pt ((N : ℂ) * Complex.I) := by
      rw [show pt g = _ from eg]; exact iv_of h.zp (subset_closure hN') ⟨_, hN', rfl⟩
    have hzm : iv Φ (pt z') = pt z := by
      rw [show pt z' = _ from ez]; exact iv_of h.zp (subset_closure hzh) ⟨_, hzh, rfl⟩
    have hO : IsPreconnected (iv Φ '' (pt '' C) ∪ insert pole L) :=
      hCc.union _ ⟨pt g, ⟨g, c3, rfl⟩, rfl⟩ (.inr ⟨N, le_refl N, hgm.symm⟩) hL
    refine order h.zp hu hE (c₀ := 1) (c₁ := 0) (by norm_num) hI hIc hI0 hIu hO ?_ (.inr (.inl rfl)) ?_ hv (.inl ⟨pt z', ⟨z', c2, rfl⟩, hzm⟩)
    · refine union_subset ?_ (insert_subset N1_1.pole_mem_closure_half ?_)
      · rintro _ ⟨q, hq, rfl⟩; exact subset_closure (iv_spec (c4 hq)).1
      · rintro _ ⟨y, hy, rfl⟩
        exact closed_pt (by simpa using hN0.le.trans hy)
    · rintro p (⟨_, ⟨w, hw, rfl⟩, rfl⟩ | rfl | ⟨y, hy, rfl⟩)
      · rw [(iv_spec (c4 ⟨w, hw, rfl⟩)).2]; exact hu0 w (disjoint_left.1 c5 hw)
      · rw [h.top]; exact hoff 0 fun h1 => h0B ⟨0, h1, rfl⟩
      · have h1 := hN y hy
        have h2 : pt ((y : ℂ) * Complex.I) ∈ half := N17_2Chart.mem_half.2 (by simpa using hN0.trans_le hy)
        obtain ⟨w, -, ew⟩ := h.zp.up h2
        show ext u (Φ (pt ((y : ℂ) * Complex.I))) = 0
        have h1 : Φ (pt ((y : ℂ) * Complex.I)) ∉ pt '' B := h1
        rw [← ew] at h1 ⊢
        exact hoff w fun h3 => h1 ⟨w, h3, rfl⟩
  -- the points of the real line
  have hzB' : Φ (pt z) ∈ (pt '' B)ᶜ := by rintro ⟨w, hw, e⟩; exact hzB w hw e.symm
  have h1 : Tendsto (fun e : ℝ => z + (e : ℂ) * Complex.I) (𝓝[>] 0) (𝓝 z) := by
    have : Continuous fun e : ℝ => z + (e : ℂ) * Complex.I := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun e : ℝ => pt (z + (e : ℂ) * Complex.I)) (𝓝[>] 0) (𝓝[closure half] pt z) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(OnePoint.continuous_coe.tendsto z).comp h1, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with e he
    exact closed_pt (by simpa using add_nonneg hz (le_of_lt he))
  have h3 := (h.zp.cont _ (closed_pt hz)).tendsto.comp h2
  refine le_of_tendsto_of_tendsto tendsto_const_nhds h1.norm ?_
  filter_upwards [h3.eventually (hBc.isOpen_compl.mem_nhds hzB'), self_mem_nhdsWithin] with e he h0
  exact (key _ (by simpa using add_pos_of_nonneg_of_pos hz h0) he).le

end IGBlueprint.Lib.N14_1FinTrcRom
