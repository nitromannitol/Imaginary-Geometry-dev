import MoT.S08IE
import MoT.S07C

/-!
# Piece 8i1, part F: the field law on the reverse side

`block_law`: if the terminal field `y` is independent of the driver and free with the mean `- (w/γ) log|z|`, then given the stopped
marked path through the time `t`, on the event that the gap is open, the field in the frame at `t` is free with the mean `eq:kernelmean`
(piece 7.3, `S07C.chord_force`, at a deterministic time).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint IGBlueprint.Lib
open QuantumZipper (fwdMap fwdMapInv fwdHull)
open scoped Real NNReal ENNReal Classical

namespace MoT.S08I
open Anc6 S05M6

section Block

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
variable {γ w : ℝ} {u : ℝ≥0} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} {B U V : ℝ≥0 → Ω → ℝ} {ℓ : Ω → ℝ≥0 → ℝ≥0} {T : Ω → ℝ≥0}

/-- **The field on the reverse side.** -/
theorem block_law (hγ : 0 < γ) (h : Sk07.Block γ w u P 𝓕 B U V ℓ T) {G : Set Ω} (hG : ∀ ω ∈ G, GoodRev U V T ω) (hGm : MeasurableSet G)
    (hG1 : ∀ᵐ ω ∂P, ω ∈ G) {y : Ω → HField} (hy : Measurable y) (hi : Indep (MeasurableSpace.comap y inferInstance) (⨆ t, 𝓕 t) P)
    (hc : ∀ φ : Test hWin, ∫ z, φ z = 0 →
      ∫ g, cis (g φ) ∂(P.map y) = charGaussian (∫ z, -(w / γ) * Real.log ‖z‖ * φ z) (S03F1.pair S03F1.kerH φ φ)) (t : ℝ≥0) :
    FreeGivenOn (MeasurableSpace.comap (fun ω => fun s : Iic t => stp (two G U V ω) (T ω) s) inferInstance) P
      ((fun ω => fun s : Iic t => stp (two G U V ω) (T ω) s) ⁻¹' {z | 0 < lastGap z}) hWin S03F1.kerH
      (fun ω => recMean γ (w + 2) (fun s : Iic t => stp (two G U V ω) (T ω) s))
      (fun ω => chg γ hWin (tr (stp (two G U V ω) (T ω)) t (T ω)) (y ω)) := by
  have hD := h.driver 0
  have hG0 : MeasurableSet[𝓕 0] G := by
    have := hD.filt.null Gᶜ hGm.compl (ae_iff.1 hG1)
    simpa using this.compl
  have hTle : h.stop.measurableSpace ≤ ⨆ t, 𝓕 t := h.stop.measurableSpace_le'
  have hsup : (⨆ t, 𝓕 t) ≤ mΩ := iSup_le 𝓕.le
  have hK : FreeGiven h.stop.measurableSpace P hWin S03F1.kerH
      (fun ω => Frame.half.mean γ (w + 2) 0 ((V (T ω) ω - U (T ω) ω : ℝ) : ℂ)) y := by
    have h1 := free_of_indep (hTle.trans hsup) hy.aemeasurable (indep_of_indep_of_le_right hi hTle) hc
    refine congr_mean h1 ?_
    filter_upwards [hG1] with ω hω _
    rw [(hG ω hω).stop, sub_self, mean_zero]
  have hσ : IsStoppingTime 𝓕 fun _ : Ω => ((t : ℝ≥0) : WithTop ℝ≥0) := isStoppingTime_const 𝓕 t
  have key := S07C.chord_force hγ hD.brown hD.filt hD.adaptedU hD.adaptedV h.stop
    (by
      filter_upwards [ae_all_iff.2 fun N : ℕ => (h.driver N).marked] with ω h1
      obtain ⟨N, hN⟩ := exists_nat_ge (T ω)
      exact (h1 N).mono le_rfl (T ω).coe_nonneg (NNReal.coe_le_coe.2 hN))
    (by
      filter_upwards [ae_all_iff.2 fun N : ℕ => (h.driver N).drive] with ω h1 s hs
      obtain ⟨N, hN⟩ := exists_nat_ge (T ω)
      exact h1 N s (hs.trans hN)) hK hσ
  rw [IsStoppingTime.measurableSpace_const] at key
  set Z : Ω → Rec t := fun ω => fun s : Iic t => stp (two G U V ω) (T ω) s with hZ
  have hZm : Measurable[𝓕 t] Z := (@measurable_pi_iff _ _ _ (𝓕 t) _ _).2 fun s => (measurable_stp hG hG0 hD.adaptedU hD.adaptedV h.stop s).mono (𝓕.mono s.2) le_rfl
  have hZle : MeasurableSpace.comap Z inferInstance ≤ 𝓕 t := hZm.comap_le
  have hZG : ∀ ω ∈ G, lastGap (Z ω) = V (min t (T ω)) ω - U (min t (T ω)) ω := fun ω hω => by
    show (stp (two G U V ω) (T ω) t).2 - (stp (two G U V ω) (T ω) t).1 = _
    rw [stp_two hω (hG ω hω)]
  have hE : MeasurableSet {z : Rec t | 0 < lastGap z} := measurableSet_lt measurable_const measurable_lastGap
  have hEE : ∀ᵐ ω ∂P, ω ∈ Z ⁻¹' {z | 0 < lastGap z} → t ≤ T ω := by
    filter_upwards [hG1] with ω hω h1
    by_contra! hlt
    have h2 : 0 < lastGap (Z ω) := h1
    rw [hZG ω hω, min_eq_right hlt.le, (hG ω hω).stop, sub_self] at h2
    exact lt_irrefl _ h2
  have k1 := of_set (𝒟 := 𝓕 t) (E := Z ⁻¹' {z | 0 < lastGap z}) (K := S03F1.kerH) (M := fun ω => recMean γ (w + 2) (Z ω)) (P := P)
    (h := fun ω => chg γ hWin (S07A.FRev (fun r => U r.toNNReal ω) t (T ω)) (y ω)) (𝓕.le t) (hZm hE)
    (key.meas.mono_measure (Measure.restrict_mono_ae hEE)) (fun φ => (measurable_recMean γ (w + 2) φ).comp hZm) fun φ hφ A hA hAE => by
      have hAe : (A ∩ {ω | t ≤ T ω} : Set Ω) =ᵐ[P] A := by
        filter_upwards [hEE] with ω h1
        exact propext ⟨fun h2 => h2.1, fun h2 => ⟨h2, h1 (hAE h2)⟩⟩
      rw [← setIntegral_congr_set hAe, set_eq key hφ (hA.inter key.event) inter_subset_right, setIntegral_congr_set hAe]
      refine setIntegral_congr_ae (𝓕.le t _ hA) ?_
      filter_upwards [hG1, hEE] with ω hω h1 hωA
      have h2 : lastGap (Z ω) = V t ω - U t ω := by rw [hZG ω hω, min_eq_left (h1 (hAE hωA))]
      rw [recMean, h2]
  have k2 := coarsen k1 hZle ⟨_, hE, rfl⟩ (ae_of_all _ fun ω h => h) fun φ => (measurable_recMean γ (w + 2) φ).comp (comap_measurable Z)
  have e : ∀ᵐ ω ∂P, ω ∈ Z ⁻¹' {z | 0 < lastGap z} → chg γ hWin (tr (stp (two G U V ω) (T ω)) t (T ω)) (y ω) =
      chg γ hWin (S07A.FRev (fun r => U r.toNNReal ω) t (T ω)) (y ω) := by
    filter_upwards [hG1, hEE] with ω hω h1 h2
    exact (chg_congr γ (FRev_eq_tr hω (hG ω hω) (h1 h2)) _).symm
  refine congr_field k2 (k2.meas.congr ?_) fun φ _ => e.mono fun ω h1 h2 => by rw [h1 h2]
  exact ((ae_restrict_iff' (𝓕.le t _ (hZm hE))).2 (e.mono fun ω h1 h2 => (h1 h2).symm))

end Block

end MoT.S08I
