import IGBlueprint.Lib.N9_5FinGeo
import IGBlueprint.Lib.N9_5FinSob
import IGBlueprint.Lib.N4_1FieldCov

/-!
# Node 9.5, final part: the fibre identity

`fibre`: given one chord, the reversed, re-lifted and re-centered field has the conditional law
which belongs to the reversed chord. Off the trace this is an identity of characters; the trace is
thin, and both laws live on `H^{-s}` fields, so `law_off` finishes.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N9_5Fin

open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N7_1F (J)
open IGBlueprint.Lib.N4_5K (offTr gCF)
open SupercriticalConformalCovariance (IsConformalBijection confPushTest)

variable {k : ℝ} {c : Curve}

theorem J_off {z : ℂ} (hz : z ∈ IGBlueprint.H) : z ∈ (changeEnds c).finiteTrace ↔ J z ∈ c.finiteTrace := by
  have hz0 : z ≠ 0 := N7_1F.ne_zero_of_mem hz
  show pt z ∈ (changeEnds c).trace ↔ pt (-z⁻¹) ∈ c.trace
  rw [N6_6Pocket.trace_changeEnds, ← N6_3.exchange_pt hz0]
  constructor
  · rintro ⟨x, hx, e⟩; rw [← e, N3_2.exchange_exchange]; exact hx
  · exact fun h => ⟨_, h, N3_2.exchange_exchange _⟩

theorem mem_off {z : ℂ} (hz : z ∈ IGBlueprint.H) : z ∈ offTr (changeEnds c) ↔ J z ∈ offTr c := by
  show z ∈ IGBlueprint.H ∧ z ∉ _ ↔ J z ∈ IGBlueprint.H ∧ J z ∉ _
  rw [J_off hz]
  exact ⟨fun h => ⟨N7_1F.J_mem hz, h.2⟩, fun h => ⟨hz, h.2⟩⟩

theorem J_image : J '' (offTr (changeEnds c) : Set ℂ) = offTr c := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩; exact (mem_off hz.1).1 hz
  · intro hy
    have hy' : y ∈ IGBlueprint.H := hy.1
    have e := N7_1F.J_J (N7_1F.ne_zero_of_mem hy')
    exact ⟨J y, (mem_off (N7_1F.J_mem hy')).2 (by rw [e]; exact hy), e⟩

theorem push_supp (Φ : HTest) (hΦ : tsupport (Φ : ℂ → ℝ) ⊆ offTr (changeEnds c)) :
    tsupport (confPushTest J_bij Φ : ℂ → ℝ) ⊆ offTr c :=
  (InteractingSLE.WangWu.tsupport_confPushTest_subset J_bij Φ).trans
    ((image_mono hΦ).trans J_image.subset)

/-- The covariance off the trace is invariant. -/
theorem cov_flip (Φ : HTest) :
    QuantumZipper.zeroGFFTestCov (offTr c) (confPushTest J_bij Φ) (confPushTest J_bij Φ) =
      QuantumZipper.zeroGFFTestCov (offTr (changeEnds c)) Φ Φ := by
  have hR : offTr (changeEnds c) ≤ hWin := fun z hz => hz.1
  have h := N4_1Field.cov_push (m := hWin) (R := offTr (changeEnds c)) J_bij.1 J_bij.2.injOn hR Φ
  rw [J_image] at h
  rw [← h]
  have e : ⇑(confPushTest J_bij Φ) =
      ⇑(confPushTest (N4_1Field.conf_image hWin J_bij.1 J_bij.2.injOn) Φ) := by
    funext y
    by_cases hy : y ∈ points hWin
    · obtain ⟨z, hz, rfl⟩ := J_bij.2.surjOn hy
      have hd : deriv J z ≠ 0 := QuantumZipper.CA.deriv_ne_zero_of_injOn hWin.isOpen J_bij.1
        J_bij.2.injOn hz
      have h1 := confPush_val J_bij Φ hz
      have h2 := confPush_val (N4_1Field.conf_image hWin J_bij.1 J_bij.2.injOn) Φ hz
      exact mul_right_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.2 hd)) (h1.trans h2.symm)
    · rw [TestFunction.zero_on_compl _ hy, TestFunction.zero_on_compl _ fun hh => hy ?_]
      obtain ⟨z, hz, rfl⟩ := hh
      exact J_bij.2.mapsTo hz
  rw [e]

theorem lift_J {z : ℂ} (hz : z ∈ IGBlueprint.H) : lift k (J z) = -lift k z := by
  unfold lift; rw [arg_J hz]; ring

/-- The reversed, re-lifted and re-centered field. -/
def shf (k : ℝ) (E : ℂ → ℝ) (h : HField) : HField :=
  pullAdd hWin J (fun z => 2 * lift k z) h + regular hWin fun z => -E (J z)

theorem cont_two_lift (k : ℝ) : ContinuousOn (fun z => 2 * lift k z) (points hWin) :=
  continuousOn_const.mul (cont_lift k)

theorem int_test {v φ : ℂ → ℝ} {O : TopologicalSpace.Opens ℂ} (hv : LocallyIntegrableOn v (O : Set ℂ))
    (hφ : Continuous φ) (hc : HasCompactSupport φ) (hO : tsupport φ ⊆ O) :
    Integrable fun z => v z * φ z := by
  have h1 : IntegrableOn (fun z => v z * φ z) (tsupport φ) :=
    (hv.integrableOn_compact_subset hO hc).mul_continuousOn hφ.continuousOn hc
  refine (integrableOn_iff_integrable_of_support_subset fun z hz => ?_).1 h1
  exact subset_tsupport φ fun h => hz (by show v z * φ z = 0; rw [h, mul_zero])

theorem int_H {v : ℂ → ℝ} (hv : LocallyIntegrableOn v (points hWin)) (Φ : HTest) :
    Integrable fun z => v z * Φ z :=
  int_test (O := hWin) hv Φ.continuous Φ.hasCompactSupport Φ.tsupport_subset

theorem meas_J : Measurable J := (measurable_id.inv).neg

theorem bdd_loc {u : ℂ → ℝ} {C : ℝ} (hu : Measurable u) (hC : ∀ z, |u z| ≤ C) :
    LocallyIntegrable u :=
  (locallyIntegrable_const C).mono hu.aestronglyMeasurable
    (Eventually.of_forall fun z => (hC z).trans (le_abs_self C))

theorem shf_apply {E : ℂ → ℝ} {B : ℝ} (hE : Measurable E) (hB : ∀ z, |E z| ≤ B) (h : HField)
    (Φ : HTest) : shf k E h Φ = h (confPushTest J_bij Φ) +
      ∫ z, (2 * lift k z - E (J z)) * Φ z := by
  have hl : LocallyIntegrable fun z => -E (J z) :=
    bdd_loc (hE.comp meas_J).neg fun z => by rw [abs_neg]; exact hB _
  show pullAdd hWin J (fun z => 2 * lift k z) h Φ + regular hWin (fun z => -E (J z)) Φ = _
  rw [pull_eq J_bij (cont_two_lift k), N25_2.regular_apply (hl.locallyIntegrableOn _), add_assoc,
    ← integral_add]
  · congr 1; exact integral_congr_ae (Eventually.of_forall fun z => by ring)
  · exact int_H ((cont_two_lift k).locallyIntegrableOn hWin.isOpen.measurableSet) Φ
  · exact int_H (hl.locallyIntegrableOn _) Φ

theorem meas_shf {E : ℂ → ℝ} {B : ℝ} (hE : Measurable E) (hB : ∀ z, |E z| ≤ B) :
    Measurable (shf k E) :=
  N25_2.measurable_fld_iff.2 fun Φ => by
    simp only [shf_apply hE hB]; exact (N25_2.measurable_eval _).add_const _

/-- **The fibre identity.** -/
theorem fibre {κ₁ κ₂ : Measure HField} [IsFiniteMeasure κ₁] [IsFiniteMeasure κ₂]
    {m₁ m₂ E : ℂ → ℝ} {B : ℝ} (hE : Measurable E) (hB : ∀ z, |E z| ≤ B)
    (h1 : ∀ Φ : HTest, tsupport (Φ : ℂ → ℝ) ⊆ offTr c →
      ∫ u, Complex.exp (Complex.I * (u Φ : ℂ)) ∂κ₁ = gCF (offTr c) m₁ Φ)
    (h2 : ∀ Φ : HTest, tsupport (Φ : ℂ → ℝ) ⊆ offTr (changeEnds c) →
      ∫ u, Complex.exp (Complex.I * (u Φ : ℂ)) ∂κ₂ = gCF (offTr (changeEnds c)) m₂ Φ)
    (hl : LocallyIntegrableOn m₂ (offTr (changeEnds c)))
    (hm : ∀ y ∈ offTr c, E y = m₁ y - 2 * lift k y - m₂ (J y))
    (hd : dimH (IGBlueprint.H ∩ (changeEnds c).finiteTrace) < 2)
    (r1 : ∀ᵐ h ∂κ₁, ∀ s : ℝ, 0 < s → NegSobolev s (pullAdd hWin J (fun z => 2 * lift k z) h))
    (r2 : ∀ᵐ h ∂κ₂, ∀ s : ℝ, 0 < s → NegSobolev s h) :
    κ₁.map (shf k E) = κ₂ := by
  have hT := meas_shf (k := k) hE hB
  have hoff : points hWin \ (IGBlueprint.H ∩ (changeEnds c).finiteTrace) = offTr (changeEnds c) := by
    ext z; exact ⟨fun h => ⟨h.1, fun h' => h.2 ⟨h.1, h'⟩⟩, fun h => ⟨h.1, fun h' => h.2 h'.2⟩⟩
  refine law_off (K := IGBlueprint.H ∩ (changeEnds c).finiteTrace) hT inter_subset_left
    (by rw [hoff]; exact (offTr (changeEnds c)).isOpen) hd ?_ r2 fun Φ hΦ => ?_
  · filter_upwards [r1] with h hh s hs
    exact neg_add (hh s hs) (neg_bdd (hE.comp meas_J).neg (fun z => by
      show |-E (J z)| ≤ B; rw [abs_neg]; exact hB _) hs.le)
  · rw [hoff] at hΦ
    have hf : Measurable fun g : HField => Complex.exp (Complex.I * (g Φ : ℂ)) :=
      N4_5ZR.measurable_cexp_apply _
    rw [integral_map hT.aemeasurable hf.aestronglyMeasurable, h2 Φ hΦ]
    simp only [shf_apply hE hB]
    set A := ∫ z, (2 * lift k z - E (J z)) * Φ z with hA
    have e1 : ∀ u : HField, Complex.exp (Complex.I * ((u (confPushTest J_bij Φ) + A : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (u (confPushTest J_bij Φ) : ℂ)) * Complex.exp (Complex.I * (A : ℂ)) :=
      fun u => by rw [← Complex.exp_add]; congr 1; push_cast; ring
    simp only [e1]
    rw [integral_mul_const, h1 _ (push_supp Φ hΦ)]
    unfold gCF
    rw [cov_flip, SupercriticalConformalCovariance.ZBConformal.integral_mul_confPushTest,
      ← Complex.exp_add]
    have hi1 : Integrable fun z => (2 * lift k z - E (J z)) * Φ z := by
      refine int_H (LocallyIntegrableOn.sub ((cont_two_lift k).locallyIntegrableOn
        hWin.isOpen.measurableSet) ((bdd_loc (hE.comp meas_J) fun z => hB _).locallyIntegrableOn _)) Φ
    have hi2 : Integrable fun z => m₂ z * Φ z :=
      int_test hl Φ.continuous Φ.hasCompactSupport hΦ
    have key : ∀ z, m₁ (J z) * Φ z = m₂ z * Φ z - (2 * lift k z - E (J z)) * Φ z := fun z => by
      by_cases hz : z ∈ offTr (changeEnds c)
      · have hz' : z ∈ IGBlueprint.H := hz.1
        rw [hm _ ((mem_off hz').1 hz), lift_J hz', N7_1F.J_J (N7_1F.ne_zero_of_mem hz')]; ring
      · rw [image_eq_zero_of_notMem_tsupport fun h => hz (hΦ h)]; ring
    simp only [key]
    rw [integral_sub hi2 hi1, ← hA]
    congr 1; push_cast; ring

end IGBlueprint.Lib.N9_5Fin
