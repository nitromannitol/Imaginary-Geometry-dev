import IGBlueprint.Lib.N11_4LrsExt

/-!
# Node 11.4, the room clause for the labels: ways along a curve, and their last piece

`tube_along`: beside a curve of the closed half plane there is a connected set in the open half plane, off a closed set which the curve misses.
`path_of_conn`: a connected set in the half plane off a closed set gives a path.  `glue`: two paths one after the other.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex

namespace IGBlueprint.Lib.N11_4Lrs
open IGBlueprint IGBlueprint.Lib

theorem exists_pt {p : Sph} (h : p ≠ pole) : ∃ z : ℂ, p = pt z := by
  induction p using OnePoint.rec with
  | infty => exact absurd rfl h
  | coe z => exact ⟨z, rfl⟩

/-- **Beside a curve.** -/
theorem tube_along {κ : ℝ → Sph} {β : ℝ} (hβ : 0 ≤ β) (hc : ContinuousOn κ (Icc 0 β)) (hcl : ∀ u ∈ Icc 0 β, κ u ∈ closure half)
    (hp : ∀ u ∈ Icc 0 β, κ u ≠ pole) (h0 : κ 0 ∈ half) {O V : Set Sph} (hO : IsClosed O) (hd : ∀ u ∈ Icc 0 β, κ u ∉ O)
    (hV : IsOpen V) (hβV : κ β ∈ V) : ∃ E : Set Sph, IsPreconnected E ∧ E ⊆ half ∧ κ 0 ∈ E ∧ Disjoint E O ∧ (E ∩ V).Nonempty := by
  have cpt : Continuous pt := OnePoint.continuous_coe
  have ex : ∀ u, ∃ z : ℂ, u ∈ Icc 0 β → κ u = pt z := fun u => by
    by_cases hu : u ∈ Icc 0 β
    · obtain ⟨z, hz⟩ := exists_pt (hp u hu)
      exact ⟨z, fun _ => hz⟩
    · exact ⟨0, fun h => absurd h hu⟩
  choose g hg using ex
  have cg : ContinuousOn g (Icc 0 β) := by
    rw [OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_iff]
    exact hc.congr fun u hu => (hg u hu).symm
  have im : ∀ u ∈ Icc 0 β, 0 ≤ (g u).im := fun u hu =>
    IGBlueprint.Lib.N9_3.im_nonneg_of_mem_closure_half (hg u hu ▸ hcl u hu)
  have I0 : (0 : ℝ) ∈ Icc 0 β := ⟨le_rfl, hβ⟩
  have I1 : β ∈ Icc 0 β := ⟨hβ, le_rfl⟩
  obtain ⟨ε, hε, hsub⟩ := (isCompact_Icc.image_of_continuousOn cg).exists_thickening_subset_open (hO.isOpen_compl.preimage cpt)
    (by rintro _ ⟨u, hu, rfl⟩; exact fun h => hd u hu (hg u hu ▸ h))
  let W : Set ℂ := ball 0 ε ∩ {w | 0 < w.im}
  have cW : IsPreconnected W := ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected
  let E₀ : Set Sph := (fun q : ℝ × ℂ => pt (g q.1 + q.2)) '' (Icc 0 β ×ˢ W)
  have cE₀ : IsPreconnected E₀ := by
    refine (isPreconnected_Icc.prod cW).image _ (cpt.comp_continuousOn ?_)
    exact (cg.comp continuousOn_fst fun q hq => hq.1).add continuousOn_snd
  have hE₀ : E₀ ⊆ half := by
    rintro _ ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩
    refine pt_half.2 ?_
    have h1 := im u hu
    have h2 : 0 < w.im := hw.2
    change 0 < (g u + w).im
    rw [Complex.add_im]; linarith
  have dE₀ : Disjoint E₀ O := by
    rw [disjoint_left]
    rintro _ ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩ h
    refine hsub (mem_thickening_iff.2 ⟨g u, mem_image_of_mem _ hu, ?_⟩) h
    have := mem_ball_zero_iff.1 hw.1
    simpa [dist_eq_norm] using this
  have cl : ∀ u ∈ Icc 0 β, κ u ∈ closure E₀ := by
    intro u hu
    rw [hg u hu, mem_closure_iff_nhds]
    intro N hN
    have h1 : Tendsto (fun x : ℝ => pt (g u + (x : ℂ) * Complex.I)) (𝓝[>] 0) (𝓝 (pt (g u))) := by
      have h2 : Continuous fun x : ℝ => pt (g u + (x : ℂ) * Complex.I) := cpt.comp (by fun_prop)
      have h3 := h2.tendsto 0
      simp only [Complex.ofReal_zero, zero_mul, add_zero] at h3
      exact h3.mono_left nhdsWithin_le_nhds
    have h4 : ∀ᶠ x : ℝ in 𝓝[>] 0, x ∈ Ioo 0 ε := Ioo_mem_nhdsGT hε
    obtain ⟨x, hx1, hx2⟩ := ((h1.eventually hN).and h4).exists
    refine ⟨_, hx1, ⟨u, (x : ℂ) * Complex.I⟩, ⟨hu, ?_, ?_⟩, rfl⟩
    · rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hx2.1.le]
      exact hx2.2
    · change 0 < ((x : ℂ) * Complex.I).im
      simpa using hx2.1
  refine ⟨insert (κ 0) E₀, cE₀.subset_closure (subset_insert _ _) (insert_subset (cl 0 I0) subset_closure), insert_subset h0 hE₀,
    mem_insert _ _, ?_, ?_⟩
  · rw [disjoint_left]
    rintro q (rfl | hq) h
    · exact hd 0 I0 h
    · exact disjoint_left.1 dE₀ hq h
  · obtain ⟨q, hq1, hq2⟩ := mem_closure_iff.1 (cl β I1) V hV hβV
    exact ⟨q, mem_insert_of_mem _ hq2, hq1⟩

/-- A path from a connected set. -/
theorem path_of_conn {Z E : Set Sph} (hZ : IsClosed Z) (hE : IsPreconnected E) (hEh : E ⊆ half) (hd : Disjoint E Z) {p f : Sph} (hp : p ∈ E)
    (hf : f ∈ E) : ∃ g : ℝ → Sph, ContinuousOn g (Icc 0 1) ∧ g 0 = p ∧ g 1 = f ∧ ∀ u ∈ Icc (0 : ℝ) 1, g u ∈ half ∧ g u ∉ Z := by
  have cpt : Continuous pt := OnePoint.continuous_coe
  set U : Set ℂ := pt ⁻¹' (half ∩ Zᶜ) with hU
  have oU : IsOpen U := (isOpen_half.inter hZ.isOpen_compl).preimage cpt
  have rng : pt '' (pt ⁻¹' E) = E := image_preimage_eq_of_subset fun q hq => let ⟨z, _, h⟩ := hEh hq; ⟨z, h⟩
  have hE' : IsPreconnected (pt ⁻¹' E) := (OnePoint.isOpenEmbedding_coe.isInducing.isPreconnected_image).1 (rng.symm ▸ hE)
  obtain ⟨z, hz, rfl⟩ := hEh hp
  obtain ⟨w, hw, rfl⟩ := hEh hf
  have hsub : pt ⁻¹' E ⊆ connectedComponentIn U z :=
    hE'.subset_connectedComponentIn hp fun x hx => ⟨hEh hx, disjoint_left.1 hd hx⟩
  have hzU : z ∈ U := ⟨hEh hp, disjoint_left.1 hd hp⟩
  have hpath : IsPathConnected (connectedComponentIn U z) :=
    (oU.connectedComponentIn.isConnected_iff_isPathConnected).1 (isConnected_connectedComponentIn_iff.2 hzU)
  have hj := hpath.joinedIn z (hsub hp) w (hsub hf)
  refine ⟨fun u => pt (hj.somePath.extend u), (cpt.comp hj.somePath.continuous_extend).continuousOn, by simp, by simp, fun u hu => ?_⟩
  change pt (hj.somePath.extend u) ∈ half ∧ pt (hj.somePath.extend u) ∉ Z
  rw [Path.extend_apply _ hu]
  have h1 : hj.somePath ⟨u, hu⟩ ∈ U := connectedComponentIn_subset _ _ (hj.somePath_mem ⟨u, hu⟩)
  exact h1

/-- Two paths one after the other. -/
def glue (g h : ℝ → Sph) : ℝ → Sph := fun u => if u ≤ 1 / 2 then g (2 * u) else h (2 * u - 1)

section
variable {g h : ℝ → Sph}

theorem glue_left {u : ℝ} (hu : u ≤ 1 / 2) : glue g h u = g (2 * u) := ite_eq_left hu

theorem glue_right (hgh : g 1 = h 0) {u : ℝ} (hu : 1 / 2 ≤ u) : glue g h u = h (2 * u - 1) := by
  rcases hu.eq_or_lt with rfl | h1
  · rw [glue_left le_rfl]; norm_num [hgh]
  · exact ite_eq_right (not_le.2 h1)

theorem glue_cont (hg : ContinuousOn g (Icc 0 1)) (hh : ContinuousOn h (Icc 0 1)) (hgh : g 1 = h 0) :
    ContinuousOn (glue g h) (Icc 0 1) := by
  have e : Icc (0 : ℝ) 1 = Icc 0 (1 / 2) ∪ Icc (1 / 2) 1 := (Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm
  rw [e]
  refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
  · exact (hg.comp (by fun_prop : ContinuousOn (fun u : ℝ => 2 * u) _) fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩).congr
      fun u hu => glue_left hu.2
  · exact (hh.comp (by fun_prop : ContinuousOn (fun u : ℝ => 2 * u - 1) _) fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩).congr
      fun u hu => glue_right hgh hu.1
end

end IGBlueprint.Lib.N11_4Lrs
