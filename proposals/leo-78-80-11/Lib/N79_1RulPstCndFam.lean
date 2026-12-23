import IGBlueprint.Lib.N79_1RulPstCndChr
import IGBlueprint.Lib.N79_1RulWllTop
import IGBlueprint.Lib.N48_2FinPrjDns

/-!
# `CondStep`: the characters given the held line

`tfam`: the countable family of tests in the window. `pair_fibre`: for almost every held line `A` and all tests of the family: on an event `G` of the stop
on which the means of all events agree at the first test, the field at this test can be replaced by the mean and the variance.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1RulPst

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Rul IGBlueprint.Lib.N79_1Rul.Law LQGMetric
open IGBlueprint.Lib.N4_7Inv (fam)
open IGBlueprint.Lib.N25_1Fin (egau)

attribute [local instance] LQGMetric.standardBorelSpace_distOn

variable {p : PairParameters} {I : AnnularCut} {second : Bool}

/-- The countable family of tests, in a window. -/
def tfam (U : Window) (i : ℕ) : Test U :=
  if h : tsupport (fam i : ℂ → ℝ) ⊆ points U then ⟨fam i, (fam i).contDiff, (fam i).hasCompactSupport, h⟩ else 0

theorem tfam_eq {U : Window} {i : ℕ} (h : tsupport (fam i : ℂ → ℝ) ⊆ points U) : (tfam U i : ℂ → ℝ) = fam i := by
  unfold tfam; rw [dite_eq_left h]; rfl

theorem ev2_zero {U : Window} (V : Window) (ψ : Test U) : ev2 V 0 ψ = 1 := by
  unfold ev2; rw [zero_add, sub_self]; unfold egau; simp

theorem cis_zero : cis 0 = 1 := by unfold cis; simp

/-- The right side of the identity. -/
def rhs (V : Window) (M h : Fld I.window) (χ ψ : Test I.window) : ℂ := cis (M χ) * ev2 V χ ψ * cis (h ψ)

theorem norm_rhs (hI : I.marked) {V : Window} (hV : V ≤ I.window) (M h : Fld I.window) (χ ψ : Test I.window) : ‖rhs V M h χ ψ‖ ≤ top2 I ψ := by
  unfold rhs; rw [norm_mul, norm_mul, norm_cis1, norm_cis1, one_mul, mul_one]; exact norm_ev2 hI hV χ ψ

theorem meas_cis {U : Window} (φ : Test U) : Measurable fun h : Fld U => cis (h φ) :=
  N22_1Fin.continuous_cis.measurable.comp (measurable_distOn_apply φ)

theorem meas_rhs {Ω : Type} [MeasurableSpace Ω] {V : Ω → Window} (hV : Measurable V) {M h : Ω → Fld I.window} (hM : Measurable M) (hh : Measurable h)
    (χ ψ : Test I.window) : Measurable fun x => rhs (V x) (M x) (h x) χ ψ :=
  (((meas_cis χ).comp hM).mul ((measurable_ev2 χ ψ).comp hV)).mul ((meas_cis ψ).comp hh)

/-- The two sides, where the test is free. -/
def dif (I : AnnularCut) (ℓ S : Fld I.window → Curve) (m : Fld I.window → Fld I.window) (χ ψ : Test I.window) : Fld I.window → ℂ :=
  {h | tsupport (χ : ℂ → ℝ) ⊆ points (offTwo I (ℓ h) (S h))}.indicator fun h => cis (h (χ + ψ)) - rhs (offTwo I (ℓ h) (S h)) (m h) h χ ψ

/-- The bound, where two means differ at the test. -/
def bnd (I : AnnularCut) (ℓ S : Fld I.window → Curve) (E : ℕ → Set (Curve × Curve)) (M : ℕ → Fld I.window → Fld I.window) (χ ψ : Test I.window) :
    Fld I.window → ℝ :=
  {h | ∃ k, (ℓ h, S h) ∈ E k ∧ M k h χ ≠ M 0 h χ}.indicator fun _ => 2 * top2 I ψ

section
variable {ℓ S : Fld I.window → Curve} (mℓ : Measurable ℓ) (mS : Measurable S) (hI : I.marked) (χ ψ : Test I.window)
include hI

theorem free_meas (mℓ : Measurable ℓ) (mS : Measurable S) : MeasurableSet {h | tsupport (χ : ℂ → ℝ) ⊆ points (offTwo I (ℓ h) (S h))} :=
  ((measurable_offTwo hI).comp (mℓ.prodMk mS)) (N2_3.measurableSet_subset_window χ.hasCompactSupport.isCompact)

theorem rhs_meas (mℓ : Measurable ℓ) (mS : Measurable S) {m : Fld I.window → Fld I.window} (hm : Measurable m) :
    Measurable fun h => rhs (offTwo I (ℓ h) (S h)) (m h) h χ ψ :=
  meas_rhs ((measurable_offTwo hI).comp (mℓ.prodMk mS)) hm measurable_id χ ψ

theorem rhs_int (mℓ : Measurable ℓ) (mS : Measurable S) {m : Fld I.window → Fld I.window} (hm : Measurable m) (Q : Measure (Fld I.window)) [IsFiniteMeasure Q] :
    Integrable (fun h => rhs (offTwo I (ℓ h) (S h)) (m h) h χ ψ) Q :=
  .of_bound (rhs_meas hI χ ψ mℓ mS hm).aestronglyMeasurable (top2 I ψ) (.of_forall fun h => norm_rhs hI (offTwo_le _ _) _ h χ ψ)

omit hI in
theorem cis_int (φ : Test I.window) (Q : Measure (Fld I.window)) [IsFiniteMeasure Q] : Integrable (fun h : Fld I.window => cis (h φ)) Q :=
  .of_bound (meas_cis φ).aestronglyMeasurable 1 (.of_forall fun _ => (norm_cis1 _).le)

theorem dif_meas (mℓ : Measurable ℓ) (mS : Measurable S) {m : Fld I.window → Fld I.window} (hm : Measurable m) : Measurable (dif I ℓ S m χ ψ) :=
  ((meas_cis _).sub (rhs_meas hI χ ψ mℓ mS hm)).indicator (free_meas hI χ mℓ mS)

theorem dif_le (m : Fld I.window → Fld I.window) (h : Fld I.window) : ‖dif I ℓ S m χ ψ h‖ ≤ 2 * top2 I ψ := by
  refine (norm_indicator_le_norm_self _ h).trans ((norm_sub_le _ _).trans ?_)
  rw [norm_cis1]
  have := norm_rhs hI (offTwo_le (ℓ h) (S h)) (m h) h χ ψ
  have := one_le_top2 hI ψ
  linarith

omit hI in
theorem bnd_meas (mℓ : Measurable ℓ) (mS : Measurable S) {E : ℕ → Set (Curve × Curve)} (hE : ∀ k, MeasurableSet (E k))
    {M : ℕ → Fld I.window → Fld I.window} (mM : ∀ k, Measurable (M k)) : Measurable (bnd I ℓ S E M χ ψ) := by
  refine measurable_const.indicator ?_
  have : {h | ∃ k, (ℓ h, S h) ∈ E k ∧ M k h χ ≠ M 0 h χ} = ⋃ k, {h | (ℓ h, S h) ∈ E k} ∩ {h | M k h χ = M 0 h χ}ᶜ := by ext h; simp
  rw [this]
  exact .iUnion fun k => ((mℓ.prodMk mS) (hE k)).inter
    (measurableSet_eq_fun ((measurable_distOn_apply χ).comp (mM k)) ((measurable_distOn_apply χ).comp (mM 0))).compl

theorem bnd_le {E : ℕ → Set (Curve × Curve)} {M : ℕ → Fld I.window → Fld I.window} (h : Fld I.window) : ‖bnd I ℓ S E M χ ψ h‖ ≤ 2 * top2 I ψ := by
  refine (norm_indicator_le_norm_self _ h).trans ?_
  have := one_le_top2 hI ψ
  rw [Real.norm_eq_abs, abs_of_pos (by linarith)]

/-- **The inequality on one event.** -/
theorem dif_event (mℓ : Measurable ℓ) (mS : Measurable S) {E : ℕ → Set (Curve × Curve)} (hE : ∀ k, MeasurableSet (E k))
    {M : ℕ → Fld I.window → Fld I.window} (mM : ∀ k, Measurable (M k)) {Q : Measure (Fld I.window)} [IsFiniteMeasure Q] (k : ℕ)
    (h0 : ∫ h in {h | (ℓ h, S h) ∈ E k}, dif I ℓ S (M k) χ ψ h ∂Q = 0) :
    ‖∫ h in {h | (ℓ h, S h) ∈ E k}, dif I ℓ S (M 0) χ ψ h ∂Q‖ ≤ ∫ h in {h | (ℓ h, S h) ∈ E k}, bnd I ℓ S E M χ ψ h ∂Q := by
  have i1 : ∀ k, Integrable (dif I ℓ S (M k) χ ψ) Q := fun k =>
    .of_bound (dif_meas hI χ ψ mℓ mS (mM k)).aestronglyMeasurable _ (.of_forall (dif_le hI χ ψ (M k)))
  have e : ∫ h in {h | (ℓ h, S h) ∈ E k}, dif I ℓ S (M 0) χ ψ h ∂Q =
      ∫ h in {h | (ℓ h, S h) ∈ E k}, (dif I ℓ S (M 0) χ ψ h - dif I ℓ S (M k) χ ψ h) ∂Q := by
    rw [integral_sub (i1 0).integrableOn (i1 k).integrableOn, h0, sub_zero]
  rw [e]
  refine norm_integral_le_of_norm_le
    (Integrable.of_bound (bnd_meas χ ψ mℓ mS hE mM).aestronglyMeasurable _ (.of_forall (bnd_le hI χ ψ))).integrableOn ?_
  filter_upwards [ae_restrict_mem ((mℓ.prodMk mS) (hE k))] with h hh
  have hc := one_le_top2 hI ψ
  by_cases hF : h ∈ {h | tsupport (χ : ℂ → ℝ) ⊆ points (offTwo I (ℓ h) (S h))}
  · by_cases hb : M k h χ = M 0 h χ
    · have : dif I ℓ S (M 0) χ ψ h - dif I ℓ S (M k) χ ψ h = 0 := by unfold dif rhs; rw [indicator_of_mem hF, indicator_of_mem hF, hb, sub_self]
      rw [this, norm_zero]
      exact indicator_nonneg (fun _ _ => by linarith) h
    · have h1 : bnd I ℓ S E M χ ψ h = 2 * top2 I ψ := indicator_of_mem (show h ∈ {h | ∃ k, (ℓ h, S h) ∈ E k ∧ M k h χ ≠ M 0 h χ} from ⟨k, hh, hb⟩) _
      have h2 : dif I ℓ S (M 0) χ ψ h - dif I ℓ S (M k) χ ψ h =
          rhs (offTwo I (ℓ h) (S h)) (M k h) h χ ψ - rhs (offTwo I (ℓ h) (S h)) (M 0 h) h χ ψ := by
        unfold dif; rw [indicator_of_mem hF, indicator_of_mem hF]; ring
      rw [h1, h2]
      refine (norm_sub_le _ _).trans ?_
      have := norm_rhs hI (offTwo_le (ℓ h) (S h)) (M 0 h) h χ ψ
      have := norm_rhs hI (offTwo_le (ℓ h) (S h)) (M k h) h χ ψ
      linarith
  · have : dif I ℓ S (M 0) χ ψ h - dif I ℓ S (M k) χ ψ h = 0 := by unfold dif; rw [indicator_of_notMem hF, indicator_of_notMem hF, sub_self]
    rw [this, norm_zero]
    exact indicator_nonneg (fun _ _ => by linarith) h

end

/-- The two sides are equal on each event, for measurable versions. -/
theorem dif_zero [IsProbabilityMeasure (I.gaussian p)] (hI : I.marked) {n i : ℕ} (hℓ : AEMeasurable (line p I second) (I.gaussian p))
    {E : Set (Curve × Curve)} {M : Fld I.window → Fld I.window} (hM : PairMean p I second n i E M) {χ : Test I.window}
    (h0 : (tsupport (χ : ℂ → ℝ)).Nonempty) (ψ : Test I.window) {ℓ S : Fld I.window → Curve} {m : Fld I.window → Fld I.window} (mℓ : Measurable ℓ)
    (mS : Measurable S) (mm : Measurable m)
    (same : ∀ᵐ h ∂onHeld p I second, line p I second h = ℓ h ∧ stopAt p I second n i h = S h ∧ M h = m h) [IsFiniteMeasure (onHeld p I second)] :
    ∫ h in {h | (ℓ h, S h) ∈ E}, dif I ℓ S m χ ψ h ∂onHeld p I second = 0 := by
  have h1 := pair_char hI hM hℓ h0 ψ
  have hset : ({h | (line p I second h, stopAt p I second n i h) ∈ E} ∩ free2 p I second n i χ : Set (Fld I.window)) =ᵐ[onHeld p I second]
      ({h | (ℓ h, S h) ∈ E} ∩ {h | tsupport (χ : ℂ → ℝ) ⊆ points (offTwo I (ℓ h) (S h))} : Set (Fld I.window)) := by
    filter_upwards [same] with h ⟨a1, a2, _⟩
    refine propext ?_
    show ((line p I second h, stopAt p I second n i h) ∈ E ∧
      tsupport (χ : ℂ → ℝ) ⊆ points (offTwo I (line p I second h) (stopAt p I second n i h))) ↔ _
    rw [a1, a2]; rfl
  rw [setIntegral_congr_set hset, setIntegral_congr_set hset] at h1
  unfold dif
  rw [setIntegral_indicator (free_meas hI χ mℓ mS), integral_sub (cis_int _ _).integrableOn (rhs_int hI χ ψ mℓ mS mm _).integrableOn, h1, sub_eq_zero]
  refine integral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [same] with h ⟨a1, a2, a3⟩
  show _ = rhs (offTwo I (ℓ h) (S h)) (m h) h χ ψ
  rw [← a1, ← a2, ← a3]; rfl

/-- **One pair of tests.** -/
theorem pair_one [IsProbabilityMeasure (I.gaussian p)] (hI : I.marked) {n i : ℕ} (hℓ : AEMeasurable (line p I second) (I.gaussian p))
    (hS : AEMeasurable (stopAt p I second n i) (I.gaussian p)) {K : Curve → Measure (Fld I.window)} (hK : Version p I second K)
    {E : ℕ → Set (Curve × Curve)} (hE : ∀ k, MeasurableSet (E k)) (ha : IsSetAlgebra (range E))
    (hgen : (inferInstance : MeasurableSpace (Curve × Curve)) = MeasurableSpace.generateFrom (range E))
    {M : ℕ → Fld I.window → Fld I.window} (hM : ∀ k, PairMean p I second n i (E k) (M k)) (χ ψ : Test I.window) :
    ∀ᵐ A ∂(onHeld p I second).map (line p I second), ∀ T : Fld I.window → Curve, Measurable T → T =ᵐ[K A] stopAt p I second n i →
      ∀ G, MeasurableSet G → (∀ᵐ h ∂K A, T h ∈ G → tsupport (χ : ℂ → ℝ) ⊆ points (offTwo I A (T h)) ∧ ∀ k, (A, T h) ∈ E k → M k h χ = M 0 h χ) →
        ∫ h in T ⁻¹' G, cis (h (χ + ψ)) ∂K A = ∫ h in T ⁻¹' G, rhs (offTwo I A (T h)) (M 0 h) h χ ψ ∂K A := by
  rcases (tsupport (χ : ℂ → ℝ)).eq_empty_or_nonempty with h0 | h0
  · have h1 : χ = 0 := DFunLike.ext _ _ fun x => image_eq_zero_of_notMem_tsupport (by rw [h0]; exact notMem_empty x)
    refine .of_forall fun A T _ _ G _ _ => ?_
    unfold rhs
    simp only [h1, zero_add, map_zero, ev2_zero, cis_zero, one_mul]
  have hQP : onHeld p I second ≪ I.gaussian p := Measure.restrict_le_self.absolutelyContinuous
  have hQf : IsFiniteMeasure (onHeld p I second) := by unfold onHeld; infer_instance
  have hne : Nonempty (Fld I.window) := ⟨0⟩
  have hMm : ∀ k, AEMeasurable (M k) (I.gaussian p) := fun k => (hM k).2.1
  obtain ⟨ℓ', mℓ, eℓ⟩ := hℓ
  obtain ⟨S', mS, eS⟩ := hS
  choose M' mM eM using hMm
  have same : ∀ᵐ h ∂onHeld p I second, line p I second h = ℓ' h ∧ stopAt p I second n i h = S' h ∧ ∀ k, M k h = M' k h :=
    hQP.ae_le (eℓ.and (eS.and (ae_all_iff.2 eM)))
  obtain ⟨κ, hκ, hκK, hj⟩ := N1_1.map_pair_eq_compProd hK
  have hmap : (onHeld p I second).map (line p I second) = (onHeld p I second).map ℓ' := Measure.map_congr (same.mono fun h hh => hh.1)
  have hj' : (onHeld p I second).map (fun h => (ℓ' h, h)) = (onHeld p I second).map ℓ' ⊗ₘ κ := by
    rw [← hmap, ← Measure.map_congr (f := fun h => (line p I second h, h)) (same.mono fun h hh => by show (line p I second h, h) = _; rw [hh.1])]; exact hj
  have fin := fibre mℓ mS hj' ha hgen (dif_meas hI χ ψ mℓ mS (mM 0)) (bnd_meas χ ψ mℓ mS hE mM) (dif_le hI χ ψ (M' 0)) (bnd_le hI χ ψ) (by
    rintro _ ⟨k, rfl⟩
    exact dif_event hI χ ψ mℓ mS hE mM k
      (dif_zero hI ⟨ℓ', mℓ, eℓ⟩ (hM k) h0 ψ mℓ mS (mM k) (same.mono fun h hh => ⟨hh.1, hh.2.1, hh.2.2 k⟩)))
  rw [← hmap] at fin
  have h2 := push (T := fun A => ∀ᵐ h ∂K A, line p I second h = A ∧ line p I second h = ℓ' h ∧ stopAt p I second n i h = S' h ∧ ∀ k, M k h = M' k h) hK.1
    (N8_1Fin.given_ae hK (p := fun z => line p I second z.2 = z.1 ∧ line p I second z.2 = ℓ' z.2 ∧ stopAt p I second n i z.2 = S' z.2 ∧ ∀ k, M k z.2 = M' k z.2)
      (same.mono fun h hh => ⟨rfl, hh⟩))
  filter_upwards [fin, hκK, h2] with A a1 a2 a3 T mT hT G hG hgood
  rw [a2] at a1
  have hKf : IsProbabilityMeasure (K A) := a2 ▸ inferInstance
  have hall : ∀ᵐ h ∂K A, T h = S' h ∧ ℓ' h = A ∧ M 0 h = M' 0 h := by
    filter_upwards [a3, hT] with h ⟨b1, b2, b3, b4⟩ b5
    exact ⟨b5.trans b3, b2.symm.trans b1, b4 0⟩
  have h3 := a1 G hG (by
    filter_upwards [a3, hT, hgood] with h ⟨b1, b2, b3, b4⟩ b5 b6 b7
    refine indicator_of_notMem ?_ _
    rintro ⟨k, hk, hk'⟩
    refine hk' ?_
    rw [← b2, b1, ← b3, ← b5] at hk
    rw [← b4 k, ← b4 0]
    exact (b6 (by rw [b5, b3]; exact b7)).2 k hk)
  have hset : (S' ⁻¹' G : Set (Fld I.window)) =ᵐ[K A] (T ⁻¹' G : Set (Fld I.window)) := by
    filter_upwards [hall] with h b1
    exact propext (by show S' h ∈ G ↔ T h ∈ G; rw [b1.1])
  rw [setIntegral_congr_set hset] at h3
  have h4 : ∫ h in T ⁻¹' G, (cis (h (χ + ψ)) - rhs (offTwo I (ℓ' h) (S' h)) (M' 0 h) h χ ψ) ∂K A = 0 := by
    rw [← h3]
    refine setIntegral_congr_ae (mT hG) ?_
    filter_upwards [hall, hgood] with h ⟨b1, b2, b3⟩ b4 b5
    have b6 : h ∈ {h | tsupport (χ : ℂ → ℝ) ⊆ points (offTwo I (ℓ' h) (S' h))} := by
      show tsupport (χ : ℂ → ℝ) ⊆ points (offTwo I (ℓ' h) (S' h))
      rw [b2, ← b1]; exact (b4 b5).1
    unfold dif; rw [indicator_of_mem b6]
  rw [integral_sub (cis_int _ _).integrableOn (rhs_int hI χ ψ mℓ mS (mM 0) _).integrableOn, sub_eq_zero] at h4
  rw [h4]
  refine integral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [hall] with h ⟨b1, b2, b3⟩
  show rhs (offTwo I (ℓ' h) (S' h)) (M' 0 h) h χ ψ = _
  rw [b2, ← b1, b3]

end IGBlueprint.Lib.N79_1RulPst
