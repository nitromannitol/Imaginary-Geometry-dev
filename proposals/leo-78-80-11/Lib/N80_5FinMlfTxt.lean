import IGBlueprint.Lib.N80_5FinMlfCnv
import IGBlueprint.Lib.N22_1GroundSource
import IGBlueprint.Lib.N21_2FinRestart
import IGBlueprint.Lib.N21_2FinKoebe

/-!
# Node 80.5, `MeanLimitF`: the text `grounded`, read in the exterior

`grounded_eq`: on tests in the exterior the prescribed grounded mean is `groundMean` for the domain `U ∩ exterior`; the filled holes are not seen.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric
open scoped Real ENNReal

namespace IGBlueprint.Lib.N80_5FinMlf

open IGBlueprint IGBlueprint.Lib LQGMetric N26_1Fin

variable {U : Window} {m ψ : ℂ → ℝ} {e : PlaneRay} {t : ℝ}

/-- The exterior as a window. -/
def extW (e : PlaneRay) (t : ℝ) : Window := win (e.exterior t)

theorem points_extW (ho : IsOpen (e.exterior t)) : points (extW e t) = e.exterior t := ho.interior_eq

theorem exterior_sub_outside (e : PlaneRay) (t : ℝ) : e.exterior t ⊆ e.outside t := fun z hz h =>
  connectedComponentIn_subset _ _ hz ⟨z, h, rfl⟩

/-- The exterior is open and closed in the complement of the trace. -/
theorem open_rest (hK : IsClosed (e.trace t)) (ho : IsOpen (e.domain t)) : IsOpen (e.outside t \ e.exterior t) := by
  have h := N21_3.isOpen_compl_diff_planePart (K := e.trace t) hK ho
  convert h using 1
  ext z
  exact and_congr Iff.rfl (not_congr (N21_3.mem_planePart (V := unboundedComp (e.trace t)) (hV := ho)).symm)

/-- The transition region of a plateau, in the exterior, is compact. -/
theorem band_compact (hψc : HasCompactSupport ψ) (hK : IsClosed (e.trace t)) (ho : IsOpen (e.domain t)) {N : Set ℂ} (hN : IsOpen N)
    (hKN : e.trace t ⊆ N) : IsCompact (tsupport ψ ∩ e.exterior t ∩ Nᶜ) := by
  have h : tsupport ψ ∩ e.exterior t ∩ Nᶜ = tsupport ψ ∩ (Nᶜ ∩ (e.outside t \ e.exterior t)ᶜ) := by
    ext z
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h3, fun h => h.2 h2⟩
    · rintro ⟨h1, h3, h4⟩
      refine ⟨⟨h1, ?_⟩, h3⟩
      by_contra h5
      exact h4 ⟨fun h => h3 (hKN h), h5⟩
  rw [h]
  exact IsCompact.inter_right hψc (hN.isClosed_compl.inter (open_rest hK ho).isClosed_compl)

theorem grounded_eq (hU : ZBAdmissible U) (hm : Harmonic (points U) m) {p : Seed} (hK : IsClosed (e.trace t))
    (hKU : e.trace t ⊆ points U) (ho : IsOpen (e.domain t)) (hoe : IsOpen (e.exterior t)) (hh : Harmonic (e.exterior t) (e.extMean p t))
    {N : Fld U} (hg : e.grounded p m t N) (hψ : plateau (e.trace t) U ψ 1) (φ : Test U) (hφ : tsupport φ ⊆ e.exterior t) :
    N φ = groundMean U (extW e t) m ψ (e.extMean p t) φ := by
  have hpE := points_extW hoe
  have hEO := exterior_sub_outside e t
  obtain ⟨hb, hN⟩ := hg
  have hφA : tsupport φ ⊆ points U \ e.trace t := fun z hz => ⟨φ.tsupport_subset hz, hEO (hφ hz)⟩
  rw [hN ψ hψ φ hφA]
  unfold groundMean
  have hmean : ∀ z ∈ e.exterior t, e.mean p t z = e.extMean p t z := fun z hz => if_pos hz
  congr 1
  · refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    show (m z + ψ z * (e.mean p t z - m z)) * φ z = (m z + ψ z * (e.extMean p t z - m z)) * φ z
    by_cases hz : z ∈ tsupport φ
    · rw [hmean z (hφ hz)]
    · rw [image_eq_zero_of_notMem_tsupport hz, mul_zero, mul_zero]
  · -- the source splits into the part in the exterior and the part in the holes
    obtain ⟨S, hS, hSt⟩ := N22_1.sourceTerm_test p t hm hb hK hKU hψ
    obtain ⟨-, hψc, hψU, V, hV, hKV, hV1⟩ := id hψ
    obtain ⟨S1, hS1, hS1t⟩ := src_test (E := extW e t) (W := extW e t) le_rfl hψ.1 hψU hm (hpE ▸ hh) hV hV1
      (hpE ▸ band_compact hψc hK ho hV hKV) fun z hz => hz.1.2
    set A : Window := ⟨points U \ e.trace t, U.isOpen.sdiff hK⟩ with hA
    set B : Window := U ⊓ extW e t with hB
    have hAp : points A = points U \ e.trace t := rfl
    have hBp : points B = points U ∩ e.exterior t := by
      show points U ∩ points (extW e t) = _; rw [hpE]
    have hBA : B ≤ A := fun z hz => by
      have hz' : z ∈ points U ∩ e.exterior t := hBp ▸ hz
      exact ⟨hz'.1, hEO hz'.2⟩
    have hAU : A ≤ U := fun z hz => hz.1
    have hrest : points A \ points B = points U ∩ (e.outside t \ e.exterior t) := by
      rw [hAp, hBp]; ext z
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, fun h => h3 ⟨h1, h⟩⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, fun h => h3 h.2⟩
    have hAB : IsOpen (points A \ points B) := hrest ▸ U.isOpen.inter (open_rest hK ho)
    have hφB : tsupport φ ⊆ points B := hBp ▸ subset_inter φ.tsupport_subset hφ
    have hS1B : tsupport S1 ⊆ points B := fun z hz => by
      rw [hBp]; have := hS1t hz; rw [hpE] at this; exact ⟨hψU this.1.1, this.1.2⟩
    set S2 : Test U := (-1 : ℝ) • S1 + S with hS2
    have hin : ∀ z ∈ e.exterior t, S2 z = 0 := fun z hz => by
      show -1 * S1 z + S z = 0
      rw [hS1, hS]
      unfold src PlaneRay.sourceTerm
      rw [hpE, indicator_of_mem hz, indicator_of_mem (hEO hz)]
      have h1 : ψ * (e.mean p t - m) =ᶠ[𝓝 z] ψ * (e.extMean p t - m) := by
        filter_upwards [hoe.mem_nhds hz] with w hw
        show ψ w * (e.mean p t w - m w) = ψ w * (e.extMean p t w - m w)
        rw [hmean w hw]
      rw [N22_1Fin.negLap_congr h1]; ring
    have hS2A : tsupport S2 ⊆ points A := by
      refine (closure_mono (Function.support_subset_iff'.2 fun z hz => ?_)).trans
        (closure_minimal (Subset.refl (tsupport S1 ∪ tsupport S)) ((isClosed_tsupport _).union (isClosed_tsupport _)) |>.trans
          (union_subset (hS1B.trans hBA) hSt))
      show -1 * S1 z + S z = 0
      rw [image_eq_zero_of_notMem_tsupport fun h => hz (Or.inl h), image_eq_zero_of_notMem_tsupport fun h => hz (Or.inr h)]
      ring
    have hS2t : tsupport S2 ⊆ points A \ points B := fun z hz => ⟨hS2A hz, fun hzB => by
      have hzE : z ∈ e.exterior t := (hBp ▸ hzB : z ∈ points U ∩ e.exterior t).2
      refine notMem_tsupport_iff_eventuallyEq.2 ?_ hz
      filter_upwards [hoe.mem_nhds hzE] with w hw using hin w hw⟩
    have e1 : S = S1 + S2 := test_ext fun z => by show S z = S1 z + (-1 * S1 z + S z); ring
    show greenCov (points A) (e.sourceTerm p t m ψ) φ = greenCov (points B) (src (extW e t) m ψ (e.extMean p t)) φ
    rw [← hS, ← hS1, e1, greenCov_add_left hU hAU, greenCov_comm hU hAU S2 φ,
      cross_zero hU hAU B.isOpen hBA hAB φ S2 hφB hS2t, add_zero, inside_eq hBA hAB φ S1 hφB hS1B]

end IGBlueprint.Lib.N80_5FinMlf
