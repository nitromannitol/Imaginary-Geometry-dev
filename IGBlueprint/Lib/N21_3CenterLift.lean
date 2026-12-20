import IGBlueprint.Lib.N21_3Circle
import IGBlueprint.Lib.N21_3Lift
import IGBlueprint.Lib.N21_3Stop

set_option autoImplicit false
noncomputable section

open Complex Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Real NNReal

/-! # Node 21.3: the real lift of the centre

IG.tex 9185-9187: "Iteration on rationals gives a continuous circle version whose real lift `N`
has Brownian increments in this filtration by lifting each future path."

* `circleLift`: the continuous real lift of a continuous circle path (covering space lifting);
* `measurable_readSigma_of_ae`: a measurable function that is a.e. read is read (record
  σ-algebras contain the null sets), so a.e. adaptedness gives adaptedness;
* `exists_lift_center`: on `[0, T]` the centre has a continuous real version `L`, adapted to the
  record filtration, with `L_u ≡ N_u` mod `r` a.s., whose conditional characters at **all** real
  frequencies are Gaussian: `∫_A exp(iλ(L_t − L_s)) = P(A) e^{−λ²(t−s)/2}` for `A ∈ 𝓖_s`. -/

namespace IGBlueprint.Lib.N21_3

open IGBlueprint

section ReadSigma

variable {Ω H : Type} [MeasurableSpace Ω] [MeasurableSpace H] {Y : Type*} [MeasurableSpace Y]
  [TopologicalSpace Y] [TopologicalSpace.PseudoMetrizableSpace Y] [BorelSpace Y]

/-- **A measurable function that is a.e. read is read.** -/
theorem measurable_readSigma_of_ae (P : Measure Ω) (F : Ω → H) {f : Ω → Y} (hf : Measurable f)
    (hfa : AEStronglyMeasurable[readSigma P F] f P) : Measurable[readSigma P F] f := by
  intro B hB
  have hg : Measurable[readSigma P F] (hfa.mk f) := hfa.stronglyMeasurable_mk.measurable
  obtain ⟨C, hC, hCe⟩ := known_of_readSigma P F (hg hB)
  refine MeasurableSpace.measurableSet_generateFrom ⟨hf hB, C, hC, ?_⟩
  filter_upwards [hfa.ae_eq_mk, hCe] with x h1 h2
  simp only [mem_preimage] at h2 ⊢
  rw [h1]; exact h2

end ReadSigma

section CircleLift

variable (r : ℝ) [hr : Fact (0 < r)]

theorem coe_circRep (z : AddCircle r) : (circRep r z : AddCircle r) = z :=
  AddCircle.coe_equivIco

/-- The continuous real lift of a continuous circle path, starting at the representative. -/
def circleLift (f : C(ℝ, AddCircle r)) : C(ℝ, ℝ) :=
  ((AddCircle.isCoveringMap_coe r).existsUnique_continuousMap_lifts f 0 (circRep r (f 0))
    (coe_circRep r _)).exists.choose

theorem circleLift_spec (f : C(ℝ, AddCircle r)) :
    circleLift r f 0 = circRep r (f 0) ∧ ∀ x, (circleLift r f x : AddCircle r) = f x := by
  have h := ((AddCircle.isCoveringMap_coe r).existsUnique_continuousMap_lifts f 0 (circRep r (f 0))
    (coe_circRep r _)).exists.choose_spec
  exact ⟨h.1, fun x => congrFun h.2 x⟩

end CircleLift

section Center

variable {p : Seed} {J : Measure (PlanePair p)} (hJ : PlanePrescription p J)
  (ψ : LQGMetric.TestOn puncPlane) (hψ0 : ∀ x, 0 ≤ ψ x) (hψ1 : ∫ z, ψ z = 1) {δ T : ℝ}
  (hδ0 : 0 ≤ δ) (hδ : δ < QuantumZipper.CA.Koebe.koebeCovConst * Real.exp (-T))
  (hsupp : ∀ x, δ < ‖x‖ → ψ x = 0) (hrad : ∀ (c : Circle) (y : ℂ), ψ (c * y) = ψ y)
  (hr : 0 < p.r)

include hJ hψ1 hδ hsupp hrad hr in
/-- The centre modulo `r` is a.e. read at its time. -/
theorem aestronglyMeasurable_coe_center {u : ℝ} (hu : u ≤ T) :
    AEStronglyMeasurable[recFilt J p.ρ u]
      (fun x => ((centerValue x.1 p u : ℝ) : AddCircle p.r)) J := by
  have : Fact (0 < p.r) := ⟨hr⟩
  have hω : ∃ m : ℤ, p.r * (2 * π / p.r) = 2 * π * m := by
    obtain ⟨m, hm⟩ := resonant_int_omega hr 1; exact ⟨m, by simpa using hm⟩
  have hg : Measurable fun w : ℂ => ((Complex.arg w / (2 * π / p.r) : ℝ) : AddCircle p.r) :=
    AddCircle.measurable_mk'.comp (Complex.measurable_arg.div_const _)
  have hph := aestronglyMeasurable_expCenter hJ ψ hψ1 hδ hsupp hrad hω hu
  refine ((hg.comp hph.stronglyMeasurable_mk.measurable).stronglyMeasurable
    ).aestronglyMeasurable.congr ?_
  filter_upwards [hph.ae_eq_mk] with ω h'
  rw [Function.comp_apply, ← h']
  exact coe_arg_exp hr _

include hJ hψ0 hψ1 hδ0 hδ hsupp hrad hr in
/-- The resonant characters of the increments on past events. -/
theorem setIntegral_exp_center (n : ℤ) {s t : ℝ} (hst : s ≤ t) (htT : t ≤ T) {A : Set (PlanePair p)}
    (hA : MeasurableSet[recFilt J p.ρ s] A) :
    ∫ x in A, cexp (I * ((2 * π * n / p.r * (centerValue x.1 p t - centerValue x.1 p s) : ℝ) : ℂ))
        ∂J = J.real A * ((Real.exp (-((2 * π * n / p.r) ^ 2 * (t - s)) / 2) : ℝ) : ℂ) := by
  haveI : IsProbabilityMeasure J := hJ.1
  have hξ : ∃ k : ℤ, p.r * (2 * π * n / p.r) = 2 * π * k := ⟨n, by field_simp⟩
  have hAm := (recFilt J p.ρ).le s A hA
  have h := integral_mul_exp_increment hJ ψ hψ0 hψ1 hδ0 hδ hsupp hrad hξ hst htT
    (g := A.indicator fun _ => (1 : ℂ)) (stronglyMeasurable_const.indicator hA).aestronglyMeasurable
    (C := 1) (Eventually.of_forall fun x => by by_cases hx : x ∈ A <;> simp [hx])
  rw [integral_indicator_const _ hAm, Complex.real_smul, mul_one] at h
  rw [← integral_indicator hAm, mul_comm (J.real A : ℂ), ← h]
  congr 1; ext x
  by_cases hx : x ∈ A <;> simp [hx]

include hJ hψ0 hψ1 hδ0 hδ hsupp hrad hr in
/-- **The real lift of the centre has Brownian increments on `[0, T]`** (IG.tex 9185-9187). -/
theorem exists_lift_center :
    ∃ L : ℝ → PlanePair p → ℝ, (∀ u, Measurable (L u)) ∧
      (∀ u, 0 ≤ u → u ≤ T → Measurable[recFilt J p.ρ u] (L u)) ∧
      (∀ ω, Continuous fun u => L u ω) ∧
      (∀ u, 0 ≤ u → u ≤ T → ∀ᵐ ω ∂J, (L u ω : AddCircle p.r) = centerValue ω.1 p u) ∧
      ∀ s t, 0 ≤ s → s ≤ t → t ≤ T → ∀ (l : ℝ) (A : Set (PlanePair p)),
        MeasurableSet[recFilt J p.ρ s] A →
        ∫ ω in A, cexp (I * ((l * (L t ω - L s ω) : ℝ) : ℂ)) ∂J =
          J.real A * ((Real.exp (-(l ^ 2 * (t - s)) / 2) : ℝ) : ℂ) := by
  haveI : IsProbabilityMeasure J := hJ.1
  haveI : Fact (0 < p.r) := ⟨hr⟩
  obtain ⟨Y, hYm, hYeq, hYad, hYc⟩ :=
    exists_continuous_circle_center hJ ψ hψ0 hψ1 hδ0 hδ hsupp hrad hr
  set Lp : PlanePair p → C(ℝ, ℝ) := fun ω => circleLift p.r ⟨fun x => Y x ω, hYc ω⟩
  set L : ℝ → PlanePair p → ℝ := fun u ω => Lp ω (max u 0)
  have hLY : ∀ u ω, (L u ω : AddCircle p.r) = Y (max u 0) ω := fun u ω =>
    (circleLift_spec p.r _).2 _
  -- measurability through the dyadic formula
  have hS : ∀ u ω, Tendsto (fun m : ℕ => circRep p.r (Y 0 ω) + ∑ i ∈ Finset.range m,
      circRep p.r (Y (tgrid 0 (max u 0) m (i + 1)) ω - Y (tgrid 0 (max u 0) m i) ω)) atTop
      (𝓝 (L u ω)) := by
    intro u ω
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_sum_rep_eq (r := p.r) (le_max_right u 0)
      (Lp ω).continuous.continuousOn] with m hm
    have h0 : Lp ω 0 = circRep p.r (Y 0 ω) := (circleLift_spec p.r _).1
    have hcoe : ∀ x, ((Lp ω x : ℝ) : AddCircle p.r) = Y x ω := fun x =>
      (circleLift_spec p.r _).2 x
    simp only [AddCircle.coe_sub, hcoe] at hm
    simp only [L]
    rw [hm, h0]; ring
  have hSm : ∀ {m₀ : MeasurableSpace (PlanePair p)} (u : ℝ),
      (∀ x, 0 ≤ x → x ≤ max u 0 → Measurable[m₀] (Y x)) → Measurable[m₀] (L u) := by
    intro m₀ u hY
    refine measurable_of_tendsto_metrizable (fun m => ?_) (tendsto_pi_nhds.2 (hS u))
    refine ((measurable_circRep p.r).comp (hY 0 le_rfl (le_max_right u 0))).add
      (Finset.measurable_sum _ fun i hi => (measurable_circRep p.r).comp ?_)
    have hle : ∀ j ≤ m, 0 ≤ tgrid 0 (max u 0) m j ∧ tgrid 0 (max u 0) m j ≤ max u 0 :=
      fun j hj => ⟨tgrid_ge 0 _ (le_max_right u 0) m j, by
        rcases Nat.eq_zero_or_pos m with h | h
        · simp [tgrid, h]
        · exact tgrid_le 0 _ (le_max_right u 0) hj h⟩
    have hi' := Finset.mem_range.1 hi
    exact (hY _ (hle (i + 1) hi').1 (hle (i + 1) hi').2).sub
      (hY _ (hle i hi'.le).1 (hle i hi'.le).2)
  have hLm : ∀ u, Measurable (L u) := fun u => hSm u fun x _ _ => hYm x
  refine ⟨L, hLm, fun u hu huT => hSm u fun x hx hxu => ?_, fun ω => ?_, fun u hu huT => ?_,
    fun s t hs hst htT l A hA => ?_⟩
  · have hxT : x ≤ T := hxu.trans (max_le huT (hu.trans huT))
    have hxu' : x ≤ u := hxu.trans_eq (max_eq_left hu)
    exact (measurable_readSigma_of_ae J _ (hYm x) (hYad x hxT)).mono
      ((recFilt J p.ρ).mono hxu') le_rfl
  · exact (Lp ω).continuous.comp (continuous_id.max continuous_const)
  · filter_upwards [hYeq u huT] with ω h
    rw [hLY, max_eq_left hu, h]
  · refine setIntegral_exp_lift (𝓖 := fun u => recFilt J p.ρ u)
      (fun a b hab => (recFilt J p.ρ).mono hab)
      (recFilt J p.ρ).le (N := fun u x => centerValue x.1 p u) (T := T)
      (fun u hu => aestronglyMeasurable_coe_center hJ ψ hψ1 hδ hsupp hrad hr hu)
      (fun n s t hst htT A hA => setIntegral_exp_center hJ ψ hψ0 hψ1 hδ0 hδ hsupp hrad hr n hst
        htT hA) hLm hst htT (fun ω => ?_) (fun u hu => ?_) l hA
    · exact ((Lp ω).continuous.comp (continuous_id.max continuous_const)).continuousOn
    · filter_upwards [hYeq u (hu.2.trans htT)] with ω h
      rw [hLY, max_eq_left (hs.trans hu.1), h]

end Center

end IGBlueprint.Lib.N21_3
