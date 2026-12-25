import MoT.S07CN
import MoT.S05M6
import MoT.S07ADef
import MoT.S07CM

/-!
# 7.3, part O: the core

`core`: the statement of 7.3 for a driver `Y` of `𝓕` whose restart at `σ` is `γ B' - r ∫ ζ` on `[0, T - σ]`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open InteractingSLE InteractingSLE.Ito InteractingSLE.Sec2.Restart
open QuantumZipper
open MoT.S03F1 (kerH pair Model)
open scoped NNReal

namespace MoT.S07C

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P] {γ r : ℝ}

/-- The tower step: from the conditional characteristic function at `T` to the one at `σ`. -/
theorem tower {m₁ m₂ : MeasurableSpace Ω} (h1 : m₁ ≤ mΩ) (h2 : m₂ ≤ mΩ) {E : Set Ω} (hE : MeasurableSet[m₁] E)
    (hE2 : ∀ A, MeasurableSet[m₁] A → MeasurableSet[m₂] (A ∩ E)) {H X X0 e : Ω → ℂ} (hH : Integrable H P)
    (hX : AEStronglyMeasurable[mΩ] X P) (hXb : ∀ ω, ‖X ω‖ ≤ 1) (hX0 : Measurable[m₁] X0) (hX0b : ∀ ω, ‖X0 ω‖ ≤ 1)
    (he : Measurable[m₁] e) (heb : ∀ ω, ‖e ω‖ = 1)
    (hc : ∀ᵐ ω ∂P, ω ∈ E → (P[H | m₂]) ω = X ω * e ω)
    (hs : ∀ G, MeasurableSet[m₁] G → ∫ ω in G, X ω ∂P = ∫ ω in G, X0 ω ∂P) :
    ∀ᵐ ω ∂P, ω ∈ E → (P[E.indicator H | m₁]) ω = X0 ω * e ω := by
  have hEm := h1 _ hE
  have iX : Integrable X P := Integrable.of_bound hX 1 (Eventually.of_forall hXb)
  have iX0 : Integrable X0 P := Integrable.of_bound (hX0.mono h1 le_rfl).aestronglyMeasurable 1 (Eventually.of_forall hX0b)
  have iXe : Integrable (fun ω => X ω * e ω) P :=
    iX.mul_bdd (c := 1) (he.mono h1 le_rfl).aestronglyMeasurable (Eventually.of_forall fun ω => (heb ω).le)
  have iX0e : Integrable (fun ω => X0 ω * e ω) P :=
    iX0.mul_bdd (c := 1) (he.mono h1 le_rfl).aestronglyMeasurable (Eventually.of_forall fun ω => (heb ω).le)
  have c1 : P[X | m₁] =ᵐ[P] X0 := (ae_eq_condExp_of_forall_setIntegral_eq h1 iX (fun _ _ _ => iX0.integrableOn)
    (fun A hA _ => (hs A hA).symm) hX0.stronglyMeasurable.aestronglyMeasurable).symm
  have c2 : P[fun ω => X ω * e ω | m₁] =ᵐ[P] fun ω => X0 ω * e ω := by
    have h := condExp_bilin_of_stronglyMeasurable_right (μ := P) (m := m₁) (ContinuousLinearMap.mul ℝ ℂ) (f := X) (g := e)
      he.stronglyMeasurable iXe iX
    filter_upwards [h, c1] with ω a b
    simp only [ContinuousLinearMap.mul_apply'] at a
    rw [a, b]
  have c3 : (E.indicator fun ω => X0 ω * e ω) =ᵐ[P] P[E.indicator H | m₁] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq h1 (hH.indicator hEm) (fun _ _ _ => (iX0e.indicator hEm).integrableOn)
      (fun A hA _ => ?_) ((hX0.mul he).indicator hE).stronglyMeasurable.aestronglyMeasurable
    have hAE : MeasurableSet[m₁] (A ∩ E) := hA.inter hE
    rw [setIntegral_indicator hEm, setIntegral_indicator hEm, ← setIntegral_condExp h2 hH (hE2 A hA),
      setIntegral_congr_ae (h1 _ hAE) (hc.mono fun ω h hω => h hω.2), ← setIntegral_condExp h1 iXe hAE]
    exact (setIntegral_congr_ae (h1 _ hAE) (c2.mono fun ω h _ => h)).symm
  filter_upwards [c3] with ω h hω
  rw [← h, indicator_of_mem hω]

omit mΩ in
theorem gap_meas {m : MeasurableSpace Ω} {σ T : Ω → ℝ≥0} (hT : Measurable T) (h : Measurable fun ω => min (σ ω) (T ω)) :
    Measurable fun ω => ((T ω - σ ω : ℝ≥0) : ℝ) := by
  have e : (fun ω => ((T ω - σ ω : ℝ≥0) : ℝ)) = fun ω => ((T ω - min (σ ω) (T ω) : ℝ≥0) : ℝ) := by
    funext ω
    rcases le_total (σ ω) (T ω) with h | h
    · simp only [min_eq_left h]
    · simp only [min_eq_right h, tsub_self, tsub_eq_zero_of_le h]
  rw [e]
  exact measurable_subtype_coe.comp (hT.sub h)

theorem core (hγ : 0 < γ) {σ T : Ω → ℝ≥0} (hσ : IsStoppingTime 𝓕 fun ω => (σ ω : WithTop ℝ≥0))
    (hT : IsStoppingTime 𝓕 fun ω => (T ω : WithTop ℝ≥0)) {B' : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ → ℝ}
    (D : Dat (restartFiltration 𝓕 σ hσ) P B' ζ) {Y : ℝ≥0 → Ω → ℝ} (hY : ∀ t, Measurable[𝓕 t] (Y t))
    (hYc : ∀ ω, Continuous (Y · ω))
    (hW : ∀ᵐ ω ∂P, σ ω ≤ T ω → ∀ s : ℝ≥0, σ ω + s ≤ T ω →
      Y (σ ω + s) ω - Y (σ ω) ω = drv γ r (pth B' ω) (ζ ω) s)
    {Z0 ZT : Ω → ℝ} (hZ0 : Measurable[hσ.measurableSpace] Z0)
    (hZ : ∀ᵐ ω ∂P, σ ω ≤ T ω → ∃ Z : ℝ → ℝ, Z 0 = Z0 ω ∧ Z (T ω - σ ω : ℝ≥0) = ZT ω ∧
      (∀ s ∈ Icc (0 : ℝ) (T ω - σ ω : ℝ≥0), Z s = Z 0 - 2 * (∫ x in (0 : ℝ)..s, ζ ω x) - drv γ r (pth B' ω) (ζ ω) s) ∧
      (r ≠ 0 → ∀ᵐ s, s ∈ Icc (0 : ℝ) (T ω - σ ω : ℝ≥0) → Z s ≠ 0 ∧ ζ ω s = (Z s)⁻¹))
    {K : Ω → HField} (hK : Anc6.FreeGiven hT.measurableSpace P hWin kerH (fun ω => mn γ r (ZT ω)) K) :
    Anc6.FreeGivenOn hσ.measurableSpace P {ω | σ ω ≤ T ω} hWin kerH (fun ω => mn γ r (Z0 ω))
      (fun ω => chg γ hWin (S07A.FRev (fun t => Y t.toNNReal ω) (σ ω) (T ω)) (K ω)) := by
  let E : Set Ω := {ω | σ ω ≤ T ω}
  have hE : MeasurableSet[hσ.measurableSpace] E := by
    have h := hσ.measurableSet_le_stopping_time hT
    convert h using 1
    ext ω; exact (WithTop.coe_le_coe (a := T ω) (b := σ ω)).symm
  have hE2 : ∀ A, MeasurableSet[hσ.measurableSpace] A → MeasurableSet[hT.measurableSpace] (A ∩ E) := fun A hA => by
    have h := (hσ.min hT).measurableSpace_mono hT (fun ω => min_le_right _ _) _ (hσ.measurableSet_inter_le hT A hA)
    convert h using 2
    ext ω; exact (WithTop.coe_le_coe (a := T ω) (b := σ ω)).symm
  have hEm : MeasurableSet E := hσ.measurableSpace_le _ hE
  let S : Ω → ℝ → ℝ := fun ω s => Y (min (σ ω + s.toNNReal) (T ω)) ω - Y (min (σ ω + 0) (T ω)) ω
  let τ : Ω → ℝ := fun ω => ((T ω - σ ω : ℝ≥0) : ℝ)
  let F : Ω → ℂ → ℂ := fun ω => revMap (S ω) (τ ω)
  have hSm : ∀ s, Measurable[hT.measurableSpace] fun ω => S ω s := fun s =>
    (frozen hY hYc hσ hT s.toNNReal).sub (frozen hY hYc hσ hT 0)
  have hSc : ∀ ω, Continuous (S ω) := fun ω =>
    ((hYc ω).comp ((continuous_const.add continuous_real_toNNReal).min continuous_const)).sub continuous_const
  have hτm : Measurable[hT.measurableSpace] τ := by
    have h := st_meas (hσ.min hT : IsStoppingTime 𝓕 fun ω => ((min (σ ω) (T ω) : ℝ≥0) : WithTop ℝ≥0))
    have h' := h.mono ((hσ.min hT).measurableSpace_mono hT fun ω => min_le_right _ _) le_rfl
    exact gap_meas (st_meas hT) h'
  have hτ0 : ∀ ω, 0 ≤ τ ω := fun ω => NNReal.coe_nonneg _
  have hFc : ∀ ω, Conf (F ω) hWin hWin := fun ω => revMap_conf (hSc ω) (hτ0 ω)
  have hFm : ∀ z ∈ points hWin, S05M6.KnownBy hT.measurableSpace P fun ω => F ω z := fun z hz =>
    S05M6.KnownBy.of_measurable (meas_F hSm hSc hτm hτ0 hz)
  have hFR : ∀ ω, ω ∈ E → S07A.FRev (fun t => Y t.toNNReal ω) (σ ω) (T ω) = F ω := fun ω hω => by
    have hω' : σ ω ≤ T ω := hω
    funext z
    have e : (T ω : ℝ) - σ ω = τ ω := (NNReal.coe_sub hω').symm
    unfold S07A.FRev
    rw [e]
    refine ReverseFlow.revMap_congr_drive z fun s hs => ?_
    have h1 : ((σ ω : ℝ) + s).toNNReal = σ ω + s.toNNReal := by
      rw [Real.toNNReal_add (NNReal.coe_nonneg _) hs.1, Real.toNNReal_coe]
    have h2 : σ ω + s.toNNReal ≤ T ω := by
      rw [← NNReal.coe_le_coe, NNReal.coe_add, Real.coe_toNNReal _ hs.1]
      have := hs.2; rw [← e] at this; linarith
    simp only [S, h1, Real.toNNReal_coe, add_zero, min_eq_left h2, min_eq_left hω']
  have hKm : AEMeasurable K P := by simpa using hK.meas
  have hHm : AEMeasurable (fun ω => chg γ hWin (F ω) (K ω)) P :=
    S05M6.aemeasurable_chg γ hKm (Eventually.of_forall hFc) fun z hz => (hFm z hz).aemeasurable hK.le
  refine ⟨inferInstance, hσ.measurableSpace_le, hE, ?_, fun φ hφ => ?_⟩
  · refine hHm.restrict.congr ?_
    filter_upwards [ae_restrict_mem hEm] with ω hω
    rw [hFR ω hω]
  obtain ⟨δ, hδ, hs⟩ := exists_delta φ
  let H : Ω → ℂ := fun ω => cis (chg γ hWin (F ω) (K ω) φ)
  have hHe : (E.indicator fun ω => cis (chg γ hWin (S07A.FRev (fun t => Y t.toNNReal ω) (σ ω) (T ω)) (K ω) φ)) =
      E.indicator H := by
    funext ω
    by_cases hω : ω ∈ E
    · rw [indicator_of_mem hω, indicator_of_mem hω, hFR ω hω]
    · rw [indicator_of_notMem hω, indicator_of_notMem hω]
  have hHi : Integrable H P := by
    refine Integrable.of_bound ?_ 1 (Eventually.of_forall fun ω => (norm_cis _).le)
    have h1 : Measurable fun h : HField => cis (h φ) :=
      Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp (S03F1.measurable_eval φ)).mul_const _)
    exact (h1.comp_aemeasurable hHm).aestronglyMeasurable
  -- the characteristic function given the driver through `T`
  have hT1 : ∀ᵐ ω ∂P, (P[H | hT.measurableSpace]) ω =
      charGaussian (∫ z, (mn γ r (ZT ω) (F ω z) + corr γ (F ω) z) * φ z) (pair (fun z w => kerH (F ω z) (F ω w)) φ φ) := by
    have hsφ : ⇑(asTest ⊤ φ) = ⇑φ := Lib.N2_3.coe_asTest φ (subset_univ _)
    have h1 := S05M6.freeze_chg γ hK Model.half.ker (Eventually.of_forall fun ω _ => mn_loc (ZT ω) _)
      (V := fun _ => hWin) (F := F) (T := fun _ => asTest ⊤ φ)
      (S05M6.KnownBy.of_measurable (@measurable_const _ _ _ hT.measurableSpace _))
      (fun z => by
        by_cases hz : z ∈ points hWin
        · simpa only [indicator_of_mem hz] using hFm z hz
        · simpa only [indicator_of_notMem hz] using
            S05M6.KnownBy.of_measurable (@measurable_const _ _ _ hT.measurableSpace _))
      (Eventually.of_forall fun ω _ => hFc ω)
      (fun z => S05M6.KnownBy.of_measurable (@measurable_const _ _ _ hT.measurableSpace _))
      (Eventually.of_forall fun ω _ => by rw [hsφ]; exact φ.tsupport_subset)
      (Eventually.of_forall fun ω _ => by rw [hsφ]; exact hφ)
    have e : asTest hWin φ = φ := Lib.N2_3.asTest_self φ
    simp only [hsφ, e, indicator_univ] at h1
    exact h1.mono fun ω h => h (mem_univ ω)
  have hT2 : ∀ᵐ ω ∂P, ω ∈ E → (P[H | hT.measurableSpace]) ω =
      Dat.WW γ r B' ζ δ φ (T ω - σ ω) ω * fc γ r φ (Z0 ω) := by
    filter_upwards [hT1, hW, hZ] with ω h1 h2 h3 hω
    obtain ⟨Z, z0, zT, z1, z2⟩ := h3 hω
    have hω' : σ ω ≤ T ω := hω
    have eF : F ω = revMap (drv γ r (pth B' ω) (ζ ω)) (T ω - σ ω : ℝ≥0) := by
      funext z
      refine ReverseFlow.revMap_congr_drive z fun s hs => ?_
      have b1 : s.toNNReal ≤ T ω - σ ω := Real.toNNReal_le_iff_le_coe.2 hs.2
      have b2 : σ ω + s.toNNReal ≤ T ω := by
        rw [add_comm]; exact (le_tsub_iff_right hω').1 b1
      have b3 := h2 hω s.toNNReal b2
      rw [Real.coe_toNNReal _ hs.1] at b3
      simp only [S, add_zero, min_eq_left b2, min_eq_left hω', b3]
    rw [h1, eF, ← zT, ← z0]
    exact char_end (D.dc r ω) (D.drv0 ω) hδ (NNReal.coe_nonneg _) ((D.int ω).intervalIntegrable) z1 z2 hs
  have hst := fun G (hG : MeasurableSet[hσ.measurableSpace] G) =>
    D.stop (r := r) hγ hδ hs hφ (st_sub hσ hT) (G := G) (by rw [restartFiltration_zero]; exact hG)
  have hX0 : Measurable[hσ.measurableSpace] (Dat.WW γ r B' ζ δ φ 0) := by
    have h := (D.WW_adap (γ := γ) (r := r) (φ := φ) hδ 0).measurable
    rw [restartFiltration_zero] at h; exact h
  have hfin := tower hσ.measurableSpace_le hT.measurableSpace_le hE hE2 hHi (hst univ MeasurableSet.univ).1
    (fun ω => D.WW_norm hδ hs hφ _ ω) hX0 (fun ω => D.WW_norm hδ hs hφ _ ω) (fc_meas.comp hZ0) (fun ω => fc_norm _)
    hT2 (fun G hG => (hst G hG).2)
  rw [hHe]
  filter_upwards [hfin] with ω h hω
  rw [h hω]
  exact char_start (D.dc r ω) (D.drv0 ω) hδ (Z0 ω) hs

end MoT.S07C
