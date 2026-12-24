import IGBlueprint.Lib.PrintedP5Core
import IGBlueprint.Lib.N30_4FinMix
import IGBlueprint.Lib.N27_1FinUni
import IGBlueprint.Lib.N26_1FinBank
import IGBlueprint.Lib.N46_2FinLocC
import IGBlueprint.Lib.N21_2FinOut
import IGBlueprint.Lib.N4_1Transfer
import IGBlueprint.Lib.N46_1ReadoutArms
import IGBlueprint.Lib.N53_1FinHPth

/-!
# IG IV, Theorem 1.7, last part: the core with the integer as a variable

`OffStopRead` (one line) and `OffPairRead` (one line stopped, another line whole) are the strong forms of
`OffStopCore` and `OffPairCore`. The integer is a function `K` of the field, and `K` may depend on the
stopping time. The field is described given the record **and** `K`. `offStopCore_of_read` averages over `K`.
The strong forms are not proved here.

**One `K` for all stopping times is not claimed.** A line which is stopped while it is still very short does
not show a multiple of the period that is added to the field near its start. So no single integer is expected
to serve all small stopping times.

**The start.** Two lines may be stopped at size zero for the first line. There the first integer is not yet
seen on the record, and knowing it would say something about the rest of the first line. So it is replaced
by zero there. Whether the size is zero is read from the stopped line (`clock_offStopped`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedP5

open IGBlueprint IGBlueprint.Lib

/-- One line, stopped at any positive stopping time, with an integer `K` for this stopping time. -/
def OffStopRead (b : Background) (p : Seed) (u : ℂ) (v : ℝ) : Prop :=
  ∀ F : Fld b.U → OffRay, OffGraph b p u v F →
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → Fld b.U),
    IsProbabilityMeasure P → HasLawOn P h b.law →
    let a := fun x => F (h x)
    ∀ τ : Ω → ℝ, RecordStop P (fun x => offPast (a x)) τ →
      (∀ᵐ x ∂P, 0 < τ x ∧ ∃ t : ℝ, 0 ≤ t ∧ (a x).size t = τ x) →
      ∃ K : Fld b.U → ℤ, Measurable K ∧ (b.U = ⊤ → ∀ f, K f = 0) ∧
      let H := fun x => offStopped (a x) (τ x)
      let J := fun x => K (h x)
      ∃ (ν : Curve → Measure ℤ) (M : Curve × ℤ → Fld b.U),
        Given P H J ν ∧ Measurable M ∧
        (∀ᵐ x ∂P, ∀ᵐ k ∂ν (H x),
          offOuter b.U b.m (offSet (H x)) (M (H x, k)) ∧
          offLine p (a x) (Icc 0 (offTime (a x) (τ x))) v (k * period p.q)
            (offSet (H x)) (M (H x, k))) ∧
        ∀ φ : Test b.U, (b.U = ⊤ → resonant (period p.q) φ) →
          condExp (readSigma P fun x => (H x, J x)) P (fun x => cis (h x φ)) =ᵐ[P]
            fun x => charGaussian (M (H x, J x) φ) (greenCov (points b.U \ offSet (H x)) φ φ)

/-- One line stopped at any stopping time given the other line, and all of the other line, with two
integers `K` for this stopping time. The first integer counts only where the first line has started. -/
def OffPairRead (b : Background) (p : Seed) (u₁ u₂ : ℂ) (v₁ v₂ : ℝ) : Prop :=
  ∀ F₁ F₂ : Fld b.U → OffRay, OffGraph b p u₁ v₁ F₁ → OffGraph b p u₂ v₂ F₂ →
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → Fld b.U),
    IsProbabilityMeasure P → HasLawOn P h b.law →
    let a₁ := fun x => F₁ (h x)
    let a₂ := fun x => F₂ (h x)
    ∀ τ : Ω → ℝ, RecordStop P (fun x s => ((a₂ x).sample, offPast (a₁ x) s)) τ →
      (∀ᵐ x ∂P, ∃ t : ℝ, 0 ≤ t ∧ (a₁ x).size t = τ x) →
      ∃ K : Fld b.U → ℤ × ℤ, Measurable K ∧ (b.U = ⊤ → ∀ f, (K f).2 = 0) ∧
      let H := fun x => ((a₂ x).sample, offStopped (a₁ x) (τ x))
      let J := fun x => (if 0 < τ x then (K (h x)).1 else 0, (K (h x)).2)
      let S := fun D : (ℚ → Option Curve) × Curve => offWhole D.1 ∪ offHit D.2
      ∃ (ν : (ℚ → Option Curve) × Curve → Measure (ℤ × ℤ))
        (M : ((ℚ → Option Curve) × Curve) × ℤ × ℤ → Fld b.U),
        Given P H J ν ∧ Measurable M ∧
        (∀ᵐ x ∂P, ∀ᵐ k ∂ν (H x),
          offOuter b.U b.m (S (H x)) (M (H x, k)) ∧
          offLine p (a₁ x) (Icc 0 (offTime (a₁ x) (τ x))) v₁ (k.1 * period p.q)
            (S (H x)) (M (H x, k)) ∧
          offLine p (a₂ x) (Ici 0) v₂ (k.2 * period p.q) (S (H x)) (M (H x, k))) ∧
        ∀ φ : Test b.U, (b.U = ⊤ → resonant (period p.q) φ) →
          condExp (readSigma P fun x => (H x, J x)) P (fun x => cis (h x φ)) =ᵐ[P]
            fun x => charGaussian (M (H x, J x) φ) (greenCov (points b.U \ S (H x)) φ φ)

/-! ### The stopped line -/

theorem offTime_nonneg (a : OffRay) (s : ℝ) : 0 ≤ offTime a s := Real.sInf_nonneg fun _ h => h.1

/-- The clock of the stopped line is the size at which it was stopped. In particular the event that the
size is zero is read from the stopped line. -/
theorem clock_offStopped {a : OffRay} (ha : N46_2Fin.Arcy a) {s : ℝ} (hs : ∃ t : ℝ, 0 ≤ t ∧ a.size t = s) :
    Curve.clock (offStopped a s).rep 1 = s := by
  obtain ⟨t, ht, rfl⟩ := hs
  have e : {r : ℝ | 0 ≤ r ∧ a.size r = a.size t} = {t} := by
    ext r
    constructor
    · rintro ⟨h1, h2⟩
      exact N53_1Fin.size_inj ha h1 ht h2
    · rintro rfl
      exact ⟨ht, rfl⟩
  have e2 : offTime a (a.size t) = t := by
    unfold offTime
    rw [e, csInf_singleton]
  show a.size (offTime a (a.size t)) = a.size t
  rw [e2]

/-- The points on a stopped line form a closed set. -/
theorem isClosed_offSet {a : OffRay} (ha : Continuous a.u) (s : ℝ) : IsClosed (offSet (offStopped a s)) := by
  have e : (offStopped a s).finiteTrace = a.u '' Icc 0 (offTime a s) := by
    unfold Curve.finiteTrace offStopped
    rw [N46_1.trace_liftedPart a ha (offTime_nonneg a s)]
    exact preimage_image_eq _ (OnePoint.coe_injective)
  unfold offSet
  rw [e]
  exact ((isCompact_Icc.image ha).image Complex.continuous_exp).isClosed

/-! ### The variance is measurable in the record -/

/-- The Green function off a random set is measurable if its hits of closed sets are. -/
theorem measurable_green_closure {X : Type} [MeasurableSpace X] (U : Window) {S : X → Set ℂ}
    (hS : ∀ C, IsClosed C → MeasurableSet {x | Disjoint (S x) C}) (φ : ℂ → ℝ) :
    Measurable fun x => greenCov (points U \ closure (S x)) φ φ := by
  refine N21_2Fin.measurable_greenCov_open (U := fun x => points U \ closure (S x))
    (fun x => U.isOpen.sdiff isClosed_closure) (fun K hK => ?_) φ φ
  by_cases hKU : K ⊆ points U
  · have e : {x | K ⊆ points U \ closure (S x)} =
        ⋃ n : ℕ, {x | Disjoint (S x) (Metric.cthickening (1 / ((n : ℝ) + 1)) K)} := by
      ext x
      simp only [mem_setOf_eq, mem_iUnion]
      constructor
      · intro h
        obtain ⟨δ, hδ, h1⟩ := hK.exists_cthickening_subset_open (isClosed_closure (s := S x)).isOpen_compl
          fun z hz => (h hz).2
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
        refine ⟨n, Set.disjoint_left.2 fun z hz hz' => ?_⟩
        exact h1 (Metric.cthickening_mono hn.le K hz') (subset_closure hz)
      · rintro ⟨n, hn⟩ z hz
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        have h1 : Disjoint (S x) (Metric.thickening (1 / ((n : ℝ) + 1)) K) :=
          hn.mono_right (Metric.thickening_subset_cthickening _ _)
        have h2 := h1.closure_left Metric.isOpen_thickening
        exact ⟨hKU hz, fun h3 => Set.disjoint_left.1 h2 h3 (Metric.self_subset_thickening hpos K hz)⟩
    rw [e]
    exact MeasurableSet.iUnion fun n => hS _ Metric.isClosed_cthickening
  · have e : {x | K ⊆ points U \ closure (S x)} = ∅ :=
      eq_empty_of_forall_notMem fun x h => hKU fun z hz => (h hz).1
    rw [e]
    exact MeasurableSet.empty

theorem measurableSet_disjoint_offSet {C : Set ℂ} (hC : IsClosed C) :
    MeasurableSet {D : Curve | Disjoint (offSet D) C} := by
  have e : {D : Curve | Disjoint (offSet D) C} =
      {D : Curve | Disjoint D.finiteTrace (Complex.exp ⁻¹' C)} := by
    ext D
    simp only [mem_setOf_eq, offSet, Set.disjoint_left]
    constructor
    · intro h z hz hz'
      exact h ⟨z, hz, rfl⟩ hz'
    · rintro h _ ⟨z, hz, rfl⟩ hz'
      exact h hz hz'
  rw [e]
  exact N4_1.measurableSet_disjoint_finiteTrace (hC.preimage Complex.continuous_exp)

/-! ### Averaging over the integer -/

/-- **The strong form for one line gives the core for one line.** -/
theorem offStopCore_of_read (b : Background) (p : Seed) (u : ℂ) (v : ℝ) (hr : OffStopRead b p u v) :
    OffStopCore b p u v := by
  intro F hF Ω _ P h hP hh a τ hτ hpos H
  obtain ⟨K, hK, hK0, hr⟩ := hr F hF P h hP hh τ hτ hpos
  obtain ⟨ν, M, hν, hM, hval, hlaw⟩ := hr
  set J : Ω → ℤ := fun x => K (h x) with hJd
  have hH : AEMeasurable H P := hν.1
  have hJ : AEMeasurable J P := hν.2.1
  have hc : Given P H J (condDistrib J H P) := N30_4Fin.given_cond hH hJ
  have heq : ∀ᵐ x ∂P, ν (H x) = condDistrib J H P (H x) :=
    N27_1Fin.given_unique hν hc (N26_1Fin.stdAe_std _)
  refine ⟨hH, fun D => condDistrib J H P D, M, (condDistrib J H P).measurable, hM, ?_, ?_, ?_⟩
  · by_cases hU : b.U = ⊤
    · have hz : Given P H J fun _ => Measure.dirac 0 := by
        refine ⟨hH, hJ, aemeasurable_const, ae_of_all _ fun _ => inferInstance, fun A B hA hB => ?_⟩
        have hJ0 : ∀ x, J x = 0 := fun x => hK0 hU _
        rw [setLIntegral_const]
        by_cases h0 : (0 : ℤ) ∈ B
        · have e : {ω | H ω ∈ A ∧ J ω ∈ B} = H ⁻¹' A := by
            ext ω; simp [hJ0, h0]
          rw [e, Measure.dirac_apply' _ hB, indicator_of_mem h0, Pi.one_apply, one_mul]
        · have e : {ω | H ω ∈ A ∧ J ω ∈ B} = ∅ := by
            ext ω; simp [hJ0, h0]
          rw [e, Measure.dirac_apply' _ hB, indicator_of_notMem h0, zero_mul, measure_empty]
      filter_upwards [N27_1Fin.given_unique hc hz (N26_1Fin.stdAe_std _)] with x hx
      exact ⟨inferInstance, fun _ => hx⟩
    · exact ae_of_all _ fun x => ⟨inferInstance, fun h => absurd h hU⟩
  · filter_upwards [hval, heq] with x h1 h2
    rw [h2] at h1
    exact h1
  · intro φ hφ
    have hcont : ∀ᵐ x ∂P, Continuous (a x).u := by
      have h1 : ∀ᵐ f ∂P.map h, Continuous (F f).u := by
        rw [hh.2]
        exact hF.2.mono fun f hf => hf.1.1.1
      exact ae_of_ae_map hh.1 h1
    have hgr : Measurable fun D : Curve => greenCov (points b.U \ closure (offSet D)) φ φ :=
      measurable_green_closure b.U (fun C hC => measurableSet_disjoint_offSet hC) φ
    have hq : Measurable fun y : Curve × ℤ =>
        charGaussian (M y φ) (greenCov (points b.U \ closure (offSet y.1)) φ φ) :=
      N30_4Fin.measurable_charGaussian ((N30_2Ker.measurable_eval_fld φ).comp hM) (hgr.comp measurable_fst)
    have hle : readSigma P H ≤ readSigma P fun x => (H x, J x) :=
      N42_1Fin.readSigma_mono_of measurable_fst (ae_of_all _ fun _ => rfl)
    have h1 : condExp (readSigma P fun x => (H x, J x)) P (fun x => cis (h x φ)) =ᵐ[P]
        fun x => charGaussian (M (H x, J x) φ) (greenCov (points b.U \ closure (offSet (H x))) φ φ) := by
      filter_upwards [hlaw φ hφ, hcont] with x h2 h3
      rw [h2, (isClosed_offSet h3 (τ x)).closure_eq]
    refine (N30_4Fin.condExp_mix hH hJ hle hq h1).trans ?_
    filter_upwards [hcont] with x h3
    have hcl : closure (offSet (H x)) = offSet (H x) := (isClosed_offSet h3 (τ x)).closure_eq
    have hb : ∀ c : ℝ, ‖charGaussian c (greenCov (points b.U \ offSet (H x)) φ φ)‖ =
        ‖charGaussian 0 (greenCov (points b.U \ offSet (H x)) φ φ)‖ := fun c => by
      unfold charGaussian
      simp [Complex.norm_exp]
    have hi : Integrable (fun k : ℤ => charGaussian (M (H x, k) φ)
        (greenCov (points b.U \ offSet (H x)) φ φ)) (condDistrib J H P (H x)) :=
      Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable _
        (ae_of_all _ fun k => (hb _).le)
    show _ = ∫ k, _ ∂condDistrib J H P (H x)
    rw [integral_countable hi]
    refine tsum_congr fun k => ?_
    simp only [hcl]
    exact Complex.real_smul.symm

end IGBlueprint.PrintedP5
