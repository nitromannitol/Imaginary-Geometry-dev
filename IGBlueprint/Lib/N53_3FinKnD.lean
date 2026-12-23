import IGBlueprint.Lib.N53_3FinKnA
import IGBlueprint.Lib.N32_3FinSpA
import IGBlueprint.Lib.N26_1FinTiltB
import IGBlueprint.Lib.N4_1Gen
import IGBlueprint.Lib.N2_3Patch
import IGBlueprint.Lib.N37_3

/-!
# Node 53.3: outside the target the mean is the field

`res_outside`: a field with a Green conditional kernel in `A` and mean zero vanishes on all tests outside of `A`, almost surely for all tests at once.
`mean_outside`: at a visit the mean and the field agree outside of the target.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N53_3Fin

open IGBlueprint IGBlueprint.Lib

theorem res_one {Ω : Type} {G mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] (hG : G ≤ mΩ) {Y : Ω → PlaneField}
    {A : Ω → Window} (hc : GreenGiven P G Y (fun _ => 0) (points ∘ A)) (hA : ∀ᵐ x ∂P, LQGMetric.ZBAdmissible (A x)) (ψ : PlaneTest) :
    ∀ᵐ x ∂P, (∀ z ∈ points (A x), ψ z = 0) → Y x ψ = 0 := by
  obtain ⟨f, hf, h1⟩ := N26_1Fin.exists_var_version hc ψ
  have hE : MeasurableSet[G] (f ⁻¹' {0}) := hf (measurableSet_singleton 0)
  have h2 := N25_5Fin.lintegral_sq_le hG hc ψ hE le_rfl (by
    filter_upwards [h1, hA] with x hx hx2 h0 t
    rw [green_smul_sq hx2]
    have h3 : greenCov (points (A x)) ψ ψ = 0 := Eq.trans hx h0
    rw [h3])
  rw [ENNReal.ofReal_zero, zero_mul] at h2
  have h3 := (lintegral_eq_zero_iff' (((N25_5Fin.aemeasurable_apply hc ψ).pow_const 2).ennreal_ofReal.restrict)).1 (le_antisymm h2 zero_le)
  have h4 := (ae_restrict_iff' (hG _ hE)).1 h3
  filter_upwards [h4, h1, hA] with x a1 a2 a3 h0
  have h5 : f x = 0 := by
    rw [← N32_3FinSp.gc_zero a3 h0]; exact a2.symm
  have h6 := ENNReal.ofReal_eq_zero.1 (a1 h5)
  exact pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm h6 (sq_nonneg _))

/-- **Outside of the domain the residual vanishes.** -/
theorem res_outside {Ω : Type} {G mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] (hG : G ≤ mΩ) {Y : Ω → PlaneField}
    {A : Ω → Window} (hc : GreenGiven P G Y (fun _ => 0) (points ∘ A)) (hA : ∀ᵐ x ∂P, LQGMetric.ZBAdmissible (A x)) :
    ∀ᵐ x ∂P, ∀ φ : PlaneTest, tsupport (φ : ℂ → ℝ) ⊆ interior (points (A x))ᶜ → Y x φ = 0 := by
  have hdet : ∀ s : Finset ℕ, ∃ ψ : ℕ → Test (N2_3.oWin s), ∀ T : Fld (N2_3.oWin s), (∀ n, T (ψ n) = 0) → T = 0 := fun s => by
    have := LQGMetric.standardBorelSpace_distOn (N2_3.oWin s)
    have : Nonempty (Fld (N2_3.oWin s)) := ⟨0⟩
    obtain ⟨ψ, F, -, hF⟩ := N4_1.exists_seq_factor (U := N2_3.oWin s) (F := fun h : Fld (N2_3.oWin s) => h) measurable_id
    refine ⟨ψ, fun T h => ?_⟩
    rw [hF T, hF 0]
    congr 1
    funext n
    rw [h n]; rfl
  choose ψ hψ using hdet
  have h1 := ae_all_iff.2 fun s : Finset ℕ => ae_all_iff.2 fun n : ℕ => res_one hG hc hA (asTest ⊤ (ψ s n))
  filter_upwards [h1] with x hx φ hφ
  set V : Window := win (points (A x))ᶜ with hV
  obtain ⟨n, hn⟩ := N2_3.exists_sn (V := V) φ.hasCompactSupport.isCompact hφ
  set s := N2_3.sn V n with hs
  have h2 : restrictField (N2_3.oWin s) (Y x) = 0 := by
    refine hψ s _ fun m => ?_
    rw [N37_3.restrictField_apply le_top]
    refine hx s m fun z hz => ?_
    rw [N2_3.asTest_val _ (subset_univ _)]
    refine image_eq_zero_of_notMem_tsupport fun hzs => ?_
    have h3 : z ∈ points V := N2_3.oWin_sn_le V n ((ψ s m).tsupport_subset hzs)
    have h4 : z ∈ (points (A x))ᶜ := interior_subset h3
    exact h4 hz
  have h5 := N37_3.restrictField_apply (V := N2_3.oWin s) (U := ⊤) le_top (Y x) (asTest (N2_3.oWin s) φ)
  have h6 : asTest (⊤ : Window) (asTest (N2_3.oWin s) φ) = φ := by
    ext z
    rw [N2_3.asTest_val _ (subset_univ _), N2_3.asTest_val (U := N2_3.oWin s) φ hn]
  rw [h6, h2] at h5
  exact h5.symm

variable {K : ℝ} {G : HGraph} {p : Seed} {z : SeedList} {i : ℕ} {o : WPField p.r → OuterView} {M : WPField p.r → PlaneField}

/-- **At a visit the mean is the field outside of the target.** -/
theorem mean_outside (E : Env K G p z) (ho : IsView K G p z i o) {X : Type} [MeasurableSpace X] {Z : WPField p.r → X} (hM : IsMean K G p z Z i M) :
    ∀ᵐ h ∂(lowVisits K G p z).event (wpField p.r) i, ∀ φ : PlaneTest, tsupport (φ : ℂ → ℝ) ⊆ interior (points ((lowVisits K G p z).target h i))ᶜ →
      M h φ = (lowVisits K G p z).realField i h φ := by
  have := N42_4Fin.prob_wp E.sector
  set Q := (lowVisits K G p z).event (wpField p.r) i with hQ
  have hfQ : IsFiniteMeasure Q := by rw [hQ]; unfold ConeVisits.event; infer_instance
  by_cases h0 : Q univ = 0
  · rw [Measure.measure_univ_eq_zero.1 h0]; exact ae_zero.symm ▸ Filter.eventually_bot
  have hc : (Q univ)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (measure_ne_top _ _)
  have hc' : (Q univ)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 h0
  have hP : IsProbabilityMeasure ((Q univ)⁻¹ • Q) := ⟨by rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel h0 (measure_ne_top _ _)]⟩
  have hac : (Q univ)⁻¹ • Q ≪ Q := Measure.smul_absolutelyContinuous
  obtain ⟨g1, g2⟩ := N62_2Fin.green_residual (N21_3.readSigma_le _ _) (hM.fld.mono_ac hac) (N46_3Fin.green_smul hc hc' hM.fld hM.green)
  have h1 := (N46_3Fin.ae_smul hc _).1 (res_outside (N21_3.readSigma_le _ _) (A := fun h => (lowVisits K G p z).target h i) g2
    ((N46_3Fin.ae_smul hc _).2 ((disk_ae E ho).mono fun g h => (N46_3Fin.chart_adm h).1)))
  filter_upwards [h1] with h a φ hφ
  have h2 : (lowVisits K G p z).realField i h φ - M h φ = 0 := a φ hφ
  linarith

end IGBlueprint.Lib.N53_3Fin
