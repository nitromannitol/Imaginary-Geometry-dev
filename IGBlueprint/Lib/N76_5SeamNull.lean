import IGBlueprint.Lib.N76_5TailPremises
import IGBlueprint.Lib.SeamLaw
import IGBlueprint.Lib.N28_4FinDimD
import IGBlueprint.Lib.ExtMillerWuLg
import IGBlueprint.Lib.N4_7

/-!
Both premises on the cone seam, for the law of the oriented zipper curve.

`SeamFieldNull`: a set of Hausdorff dimension below `2 - 2/8` carries no `H^{-1/8}` field
(`N4_7.eq_zero_of_dimH_lt`); the seam is the inversion of a whole-plane `SLE_κ(ρ)` with `κ = γ² < 4`,
of dimension at most `1 + γ²/8 < 3/2`. `SeamShadow` is `seam_shadow_law` of `SeamLaw`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N76_5Tail

open IGBlueprint IGBlueprint.Lib.N24_5 IGBlueprint.Lib.N23_1Fin IGBlueprint.Lib.SeamLaw

/-- A closed set of dimension below `7/4` carries no `H^{-1/8}` field. -/
theorem seamFieldNull_of_dimH {E : Set ℂ} (hE : IsClosed E)
    (hdim : dimH E < ENNReal.ofReal (2 - 2 * (1/8))) : SeamFieldNull E := by
  intro W d hd hsupp
  refine IGBlueprint.Lib.N4_7.eq_zero_of_dimH_lt (s := 1/8) (by norm_num) (by norm_num)
    ?_ hdim ?_ hsupp
  · rw [hE.closure_eq]
    exact inter_subset_left
  · exact hd

/-- What holds of the trace for almost every whole-plane ray holds for the oriented zipper curve.
The transfer is that of `seam_shadow_law`. -/
theorem ae_zipper_of_ray (γ W : ℝ) (hγ : γ ∈ Ioo 0 2) (hW : W ∈ Ioo 0 (γ^2/2)) (p : Set ℂ → Prop)
    (hp : ∀ᵐ a ∂(wpLaw (γ^2) (W-2) 0), a.generated →
      Tendsto a.η atTop (Bornology.cobounded ℂ) → p (pt ⁻¹' ((a.path.map invert).rev.trace))) :
    ∀ᵐ A ∂(zipperOrientedLaw γ W), p (pt ⁻¹' A.trace) := by
  have hq : 0 < γ^2 := pow_pos hγ.1 2
  have hρ : -2 < W - 2 := by linarith [hW.1]
  set M := wpLaw (γ^2) (W-2) 0 with hM
  have hP : PlaneLaw (γ^2) (W-2) 0 M := IGBlueprint.Lib.N73_1Fin.wp_law 0 hq hρ
  haveI : IsProbabilityMeasure M := hP.1
  have htend : ∀ᵐ a ∂M, Tendsto (pt ∘ a.η) atTop (𝓝 pole) :=
    (IGBlueprint.Lib.N20_1.n20_1_from_planeLaw _ _ _ hq hρ ⟨M, hP⟩).2
  have hray : ∀ᵐ a ∂M, a ∈ Good ∧ a.path = pathM a ∧
      p (pt ⁻¹' ((a.path.map invert).rev.trace)) := by
    filter_upwards [hp, htend, hP.2.1] with a h1 h2 h4
    have ht := tendsto_cobounded_of_pt h2
    have hreg := mem_regSet h4.1 ht
    exact ⟨⟨hreg.1.1, hreg.1.2, h4.2.1⟩, path_eq_pathM hreg, h1 h4.1 ht⟩
  -- code the rays by a standard Borel space
  set ν := M.map encodeRay with hν
  have hdec : ∀ᵐ a ∂M, decodeRay (encodeRay a) = a := hray.mono fun a h => decode_encode h.1
  have hνM : ν.map decodeRay = M := by
    rw [hν, Measure.map_map measurable_decodeRay measurable_encodeRay]
    exact (Measure.map_congr hdec).trans Measure.map_id
  have hcode : ∀ᵐ c ∂ν, (decodeRay c).path = pathM (decodeRay c) ∧
      p (pt ⁻¹' (((decodeRay c).path.map invert).rev.trace)) := by
    have h := hray.mono fun _ h => h.2
    rw [← hνM] at h
    exact ae_of_ae_map measurable_decodeRay.aemeasurable h
  have hpath : ν.map (fun c => pathM (decodeRay c)) = M.map PlaneRay.path := by
    have e1 : ν.map (fun c => pathM (decodeRay c)) = (ν.map decodeRay).map pathM :=
      (Measure.map_map measurable_pathM measurable_decodeRay).symm
    rw [e1, hνM]
    exact (Measure.map_congr (hray.mono fun _ h => h.2.1)).symm
  have h1 : ∀ᵐ C ∂(wpTrace (γ^2) (W-2) 0), p (pt ⁻¹' ((C.map invert).rev.trace)) := by
    show ∀ᵐ C ∂(M.map PlaneRay.path), _
    rw [← hpath]
    refine IGBlueprint.Lib.AeFactor.ae_map_of_ae
      (measurable_pathM.comp measurable_decodeRay) (hcode.mono fun c h => ?_)
    show p (pt ⁻¹' (((pathM (decodeRay c)).map invert).rev.trace))
    rw [← h.1]
    exact h.2
  haveI : IsFiniteMeasure (wpTrace (γ^2) (W-2) 0) := by
    show IsFiniteMeasure (M.map PlaneRay.path)
    infer_instance
  have h2 : ∀ᵐ B ∂(thinInwardLaw γ W), p (pt ⁻¹' (B.rev.trace)) :=
    IGBlueprint.Lib.AeFactor.ae_map_of_ae measurable_map_invert h1
  haveI : IsFiniteMeasure (thinInwardLaw γ W) := by
    unfold thinInwardLaw
    infer_instance
  exact IGBlueprint.Lib.AeFactor.ae_map_of_ae measurable_curve_rev h2

/-- **The seam carries no `H^{-1/8}` field**, almost surely. -/
theorem seam_fieldNull_law (γ W : ℝ) (hγ : γ ∈ Ioo 0 2) (hW : W ∈ Ioo 0 (γ^2/2)) :
    ∀ᵐ A ∂(zipperOrientedLaw γ W), SeamFieldNull (pt ⁻¹' A.trace) := by
  have hq : 0 < γ^2 := pow_pos hγ.1 2
  have hq4 : γ^2 < 4 := by nlinarith [hγ.1, hγ.2]
  have hρ : -2 < W - 2 := by linarith [hW.1]
  have hdim : ∀ᵐ A ∂(zipperOrientedLaw γ W),
      dimH (pt ⁻¹' A.trace) ≤ ENNReal.ofReal (1 + γ^2/8) := by
    refine ae_zipper_of_ray γ W hγ hW (fun E => dimH E ≤ ENNReal.ofReal (1 + γ^2/8)) ?_
    have hd : ∀ᵐ a ∂(wpLaw (γ^2) (W-2) 0),
        dimH (range a.η) ≤ ENNReal.ofReal (1 + γ^2/8) := by
      have h := IGBlueprint.Lib.N28_4Fin.ae_dimH_range (p := ⟨γ^2, W-2, 0⟩) ⟨hq, hρ⟩ hq4
      have e : (⟨γ^2, W-2, 0⟩ : Seed).rayLaw = wpLaw (γ^2) (W-2) 0 := by
        show wpLaw (γ^2) (W-2) (-0 / Real.sqrt (γ^2)) = wpLaw (γ^2) (W-2) 0
        rw [neg_zero, zero_div]
      rwa [e] at h
    filter_upwards [hd] with a ha hg ht
    have hsub : pt ⁻¹' ((a.path.map invert).rev.trace) ⊆
        {0} ∪ Inv.inv '' (range a.η ∩ {0}ᶜ) := by
      intro z hz
      by_cases hz0 : z = 0
      · exact Or.inl hz0
      obtain ⟨t, ht0, htz⟩ := inverted_points hg ht ⟨hz, hz0⟩
      exact Or.inr ⟨a.η t, ⟨mem_range_self t, ht0⟩, htz⟩
    refine (dimH_mono hsub).trans ?_
    rw [dimH_union, dimH_singleton]
    refine max_le zero_le ?_
    have hinv : DifferentiableOn ℂ (Inv.inv : ℂ → ℂ) {0}ᶜ := differentiableOn_inv
    exact (IGBlueprint.Lib.ExtMillerWu.dimH_image_open isOpen_compl_singleton hinv
      inter_subset_right).trans ((dimH_mono inter_subset_left).trans ha)
  filter_upwards [hdim] with A hA
  have hcl : IsClosed (pt ⁻¹' A.trace) := by
    have hc : IsCompact A.trace :=
      isCompact_Icc.image_of_continuousOn (IGBlueprint.Lib.N1_2.continuousOn_run A)
    exact hc.isClosed.preimage OnePoint.continuous_coe
  refine seamFieldNull_of_dimH hcl (hA.trans_lt ?_)
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by nlinarith [hγ.1, hγ.2])

/-- **Both premises on the cone seam hold.** -/
theorem coneSeamPremise (γ W : ℝ) (hγ : γ ∈ Ioo 0 2) (hW : W ∈ Ioo 0 (γ^2/2)) :
    ConeSeamPremise γ W := by
  filter_upwards [seam_shadow_law γ W hγ hW, seam_fieldNull_law γ W hγ hW] with A h1 h2
  exact ⟨h1, h2⟩

end IGBlueprint.Lib.N76_5Tail
