import IGBlueprint.Lib.N25_1FinKnow
import IGBlueprint.Lib.N22_1FinCG
import LQGMetric.Field.RandomDistVersion
import Mathlib.Probability.Process.FiniteDimensionalLaws

/-!
# Node 25.1: the conditional mean is a random distribution

If `H` is a random distribution and `H = X + N`, where `X` is read from `G` and `N` is conditionally
centred Gaussian given `G`, then `X` has a version in distributions (`exists_mean`): `X - N` has the
law of `X + N`, so it is a distribution as well, and `X` is the average of the two.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped Real ENNReal

namespace IGBlueprint.Lib.N25_1Fin

open LQGMetric N22_1Fin

theorem ae_sum_smul {Ω V : Type} [MeasurableSpace Ω] {P : Measure Ω} [AddCommGroup V] [Module ℝ V]
    {N : V → Ω → ℝ} (hadd : ∀ φ ψ, ∀ᵐ x ∂P, N (φ + ψ) x = N φ x + N ψ x)
    (hsmul : ∀ (c : ℝ) φ, ∀ᵐ x ∂P, N (c • φ) x = c * N φ x) {ι : Type} (s : Finset ι) (a : ι → ℝ)
    (φ : ι → V) : ∀ᵐ x ∂P, N (∑ i ∈ s, a i • φ i) x = ∑ i ∈ s, a i * N (φ i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [hsmul 0 0] with x hx
    rw [Finset.sum_empty, Finset.sum_empty]
    rw [smul_zero, zero_mul] at hx; exact hx
  | insert i s hi ih =>
    filter_upwards [ih, hadd (a i • φ i) (∑ i ∈ s, a i • φ i), hsmul (a i) (φ i)] with x h1 h2 h3
    rw [Finset.sum_insert hi, Finset.sum_insert hi, h2, h3, h1]

variable {Ω : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P]

/-- Reflection of the conditional Gaussian part. -/
theorem CG.reflect (hG : G ≤ mΩ) {Y v X : Ω → ℝ} (h : CG P G Y v)
    (hX : AEStronglyMeasurable[G] X P) :
    ∫ x, cis (X x + Y x) ∂P = ∫ x, cis (X x - Y x) ∂P := by
  let e : Ω → ℂ := fun x => ((Real.exp (-(v x / 2)) : ℝ) : ℂ)
  have hem : AEStronglyMeasurable[G] e P := by
    have hc : Continuous fun y : ℝ => ((Real.exp (-(y / 2)) : ℝ) : ℂ) := by fun_prop
    exact hc.comp_aestronglyMeasurable h.vm
  have hei : Integrable e P := by
    refine Integrable.of_bound (hem.mono hG) 1 ?_
    filter_upwards [h.nn] with x hx
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.2 (by linarith)
  have key : ∀ s : ℝ, s ^ 2 = 1 → P[fun x => cis (s * Y x) | G] =ᵐ[P] e := fun s hs => by
    have hi : Integrable (fun x => cis (s * Y x)) P := integrable_cis (h.meas.const_mul s)
    refine (ae_eq_condExp_of_forall_setIntegral_eq hG hi (fun _ _ _ => hei.integrableOn)
      (fun S hS _ => ?_) hem).symm
    rw [h.char s S hS]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    show e x = _
    simp only [e, hs, one_mul]
  have hW : AEStronglyMeasurable[G] (fun x => cis (X x)) P :=
    continuous_cis.comp_aestronglyMeasurable hX
  have hs : ∀ s : ℝ, s ^ 2 = 1 → ∫ x, cis (X x) * cis (s * Y x) ∂P = ∫ x, cis (X x) * e x ∂P :=
    fun s h1 => by
      rw [integral_mul_condExp hG hW (fun x => (norm_cis _).le) (integrable_cis (h.meas.const_mul s))]
      refine integral_congr_ae ?_
      filter_upwards [key s h1] with x hx
      rw [hx]
  have h1 := hs 1 (by norm_num)
  have h2 := hs (-1) (by norm_num)
  calc ∫ x, cis (X x + Y x) ∂P = ∫ x, cis (X x) * cis (1 * Y x) ∂P :=
        integral_congr_ae (ae_of_all _ fun x => by
          show cis _ = cis (X x) * cis (1 * Y x)
          rw [cis_add, one_mul])
    _ = ∫ x, cis (X x) * cis (-1 * Y x) ∂P := h1.trans h2.symm
    _ = _ := integral_congr_ae (ae_of_all _ fun x => by
          show cis (X x) * cis (-1 * Y x) = cis _
          rw [sub_eq_add_neg, cis_add, neg_one_mul])

/-- **The reflected family has the same law.** -/
theorem law_reflect (hG : G ≤ mΩ) {V : Type} [AddCommGroup V] [Module ℝ V] {X N : V → Ω → ℝ}
    {v : V → Ω → ℝ} (hN : ∀ φ, CG P G (N φ) (v φ))
    (hadd : ∀ φ ψ, ∀ᵐ x ∂P, N (φ + ψ) x = N φ x + N ψ x)
    (hsmul : ∀ (c : ℝ) φ, ∀ᵐ x ∂P, N (c • φ) x = c * N φ x)
    (hadd' : ∀ φ ψ, ∀ᵐ x ∂P, X (φ + ψ) x = X φ x + X ψ x)
    (hsmul' : ∀ (c : ℝ) φ, ∀ᵐ x ∂P, X (c • φ) x = c * X φ x)
    (hX : ∀ φ, AEStronglyMeasurable[G] (X φ) P) {ι : Type} [Countable ι] (φ : ι → V) :
    P.map (fun x i => X (φ i) x + N (φ i) x) = P.map (fun x i => X (φ i) x - N (φ i) x) := by
  have hXm : ∀ φ, AEMeasurable (X φ) P := fun φ => ((hX φ).mono hG).aemeasurable
  have hp : AEMeasurable (fun x i => X (φ i) x + N (φ i) x) P :=
    AEMeasurable.of_eval fun i => (hXm _).add (hN _).meas
  have hm : AEMeasurable (fun x i => X (φ i) x - N (φ i) x) P :=
    AEMeasurable.of_eval fun i => (hXm _).sub (hN _).meas
  refine (map_eq_iff_forall_finset_map_restrict_eq (X := fun i x => X (φ i) x + N (φ i) x)
    (Y := fun i x => X (φ i) x - N (φ i) x) hp hm).2 fun I => ?_
  have hp' : AEMeasurable (fun x => I.restrict fun i => X (φ i) x + N (φ i) x) P :=
    (Finset.measurable_restrict I).comp_aemeasurable hp
  have hm' : AEMeasurable (fun x => I.restrict fun i => X (φ i) x - N (φ i) x) P :=
    (Finset.measurable_restrict I).comp_aemeasurable hm
  have : IsProbabilityMeasure (P.map fun x => I.restrict fun i => X (φ i) x + N (φ i) x) :=
    (Measure.isProbabilityMeasure_map_iff hp').2 inferInstance
  have : IsProbabilityMeasure (P.map fun x => I.restrict fun i => X (φ i) x - N (φ i) x) :=
    (Measure.isProbabilityMeasure_map_iff hm').2 inferInstance
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  classical
  have hc : Continuous fun y : I → ℝ => Complex.exp (L y * Complex.I) := by fun_prop
  rw [charFunDual_apply, charFunDual_apply, integral_map hp' hc.aestronglyMeasurable,
    integral_map hm' hc.aestronglyMeasurable]
  let a : I → ℝ := fun i => L (Pi.single i 1)
  let ψ : V := ∑ i : I, a i • φ i
  have hL : ∀ y : I → ℝ, L y = ∑ i, a i * y i := fun y => by
    conv_lhs => rw [← Finset.univ_sum_single y, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : (Pi.single i (y i) : I → ℝ) = y i • Pi.single i 1 := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [this, map_smul, smul_eq_mul, mul_comm]
  have h1 := ae_sum_smul hadd hsmul Finset.univ a (fun i : I => φ i)
  have h2 := ae_sum_smul hadd' hsmul' Finset.univ a (fun i : I => φ i)
  have h3 := CG.reflect hG (hN ψ) (hX ψ)
  refine Eq.trans (integral_congr_ae ?_) (h3.trans (integral_congr_ae ?_))
  · filter_upwards [h1, h2] with x h4 h5
    show Complex.exp ((L fun i : I => X (φ i) x + N (φ i) x : ℝ) * Complex.I) = cis _
    rw [hL]
    show _ = cis (X (∑ i : I, a i • φ i) x + N (∑ i : I, a i • φ i) x)
    rw [h4, h5, ← Finset.sum_add_distrib]
    unfold cis
    congr 3
    exact Finset.sum_congr rfl fun i _ => mul_add _ _ _
  · filter_upwards [h1, h2] with x h4 h5
    show cis _ = Complex.exp ((L fun i : I => X (φ i) x - N (φ i) x : ℝ) * Complex.I)
    rw [hL]
    show cis (X (∑ i : I, a i • φ i) x - N (∑ i : I, a i • φ i) x) = _
    rw [h4, h5, ← Finset.sum_sub_distrib]
    unfold cis
    congr 3
    exact Finset.sum_congr rfl fun i _ => (mul_sub _ _ _).symm

/-- The average of two distributions. -/
def half {U : Opens ℂ} (g k : DistOn U) : DistOn U := (2⁻¹ : ℝ) • (g + k)

theorem half_apply {U : Opens ℂ} (g k : DistOn U) (φ : TestOn U) :
    half g k φ = 2⁻¹ * (g φ + k φ) := rfl

theorem measurable_half {U : Opens ℂ} :
    Measurable fun q : DistOn U × DistOn U => half q.1 q.2 := by
  refine InteractingSLE.Sobolev.measurable_distOn_iff.2 fun φ => ?_
  have h1 : Measurable fun q : DistOn U × DistOn U => q.1 φ :=
    (InteractingSLE.Sobolev.measurable_distOn_apply φ).comp measurable_fst
  have h2 : Measurable fun q : DistOn U × DistOn U => q.2 φ :=
    (InteractingSLE.Sobolev.measurable_distOn_apply φ).comp measurable_snd
  simp only [half_apply]
  exact (h1.add h2).const_mul _

omit [IsProbabilityMeasure P] in
theorem aemeasurable_half {U : Opens ℂ} {H H' : Ω → DistOn U} (h : AEMeasurable H P)
    (h' : AEMeasurable H' P) : AEMeasurable (fun x => half (H x) (H' x)) P := by
  have h1 : AEMeasurable (fun x => (H x, H' x)) P := h.prodMk h'
  obtain ⟨F, hF⟩ : ∃ F : DistOn U × DistOn U → DistOn U, ∀ q, F q = half q.1 q.2 :=
    ⟨_, fun _ => rfl⟩
  have h2 : Measurable F := by rw [funext hF]; exact measurable_half
  have h3 : AEMeasurable (fun x => F (H x, H' x)) P := h2.comp_aemeasurable h1
  exact h3.congr (ae_of_all _ fun x => hF (H x, H' x))

/-- The reflected distribution. -/
theorem exists_reflect (hG : G ≤ mΩ) {U : Opens ℂ} {H : Ω → DistOn U}
    {N v : TestOn U → Ω → ℝ} (hN : ∀ φ, CG P G (N φ) (v φ))
    (hadd : ∀ φ ψ, ∀ᵐ x ∂P, N (φ + ψ) x = N φ x + N ψ x)
    (hsmul : ∀ (c : ℝ) φ, ∀ᵐ x ∂P, N (c • φ) x = c * N φ x)
    (hX : ∀ φ, AEStronglyMeasurable[G] (fun x => H x φ - N φ x) P) :
    ∃ H' : Ω → DistOn U, AEMeasurable H' P ∧
      ∀ φ, ∀ᵐ x ∂P, H' x φ = (H x φ - N φ x) - N φ x := by
  classical
  let X : TestOn U → Ω → ℝ := fun φ x => H x φ - N φ x
  have hadd' : ∀ φ ψ, ∀ᵐ x ∂P, X (φ + ψ) x = X φ x + X ψ x := fun φ ψ => by
    filter_upwards [hadd φ ψ] with x h
    show H x (φ + ψ) - N (φ + ψ) x = (H x φ - N φ x) + (H x ψ - N ψ x)
    rw [h, map_add]; ring
  have hsmul' : ∀ (c : ℝ) φ, ∀ᵐ x ∂P, X (c • φ) x = c * X φ x := fun c φ => by
    filter_upwards [hsmul c φ] with x h
    show H x (c • φ) - N (c • φ) x = c * (H x φ - N φ x)
    rw [h, map_smul, smul_eq_mul]; ring
  have hsum : ∀ φ x, X φ x + N φ x = H x φ := fun φ x => sub_add_cancel _ _
  have hXm : ∀ φ, AEMeasurable (X φ) P := fun φ => ((hX φ).mono hG).aemeasurable
  -- the reflected distribution
  let R : Ω → CoordJ → ℝ := fun x c => X (comb U c) x - N (comb U c) x
  have hR : AEMeasurable R P := AEMeasurable.of_eval fun c => (hXm _).sub (hN _).meas
  let H' : Ω → DistOn U := fun x => pairJInv U (R x)
  have hH' : AEMeasurable H' P := (measurable_pairJInv U).comp_aemeasurable hR
  have key : ∀ φ, ∀ᵐ x ∂P, H' x φ = X φ x - N φ x := fun φ => by
    let φs : Option CoordJ → TestOn U := fun o => o.elim φ (comb U)
    have hlaw := law_reflect hG hN hadd hsmul hadd' hsmul' hX φs
    let S : Set (Option CoordJ → ℝ) := {y | pairJInv U (fun c => y (some c)) φ = y none}
    have hS : MeasurableSet S := measurableSet_eq_fun
      ((InteractingSLE.Sobolev.measurable_distOn_apply φ).comp ((measurable_pairJInv U).comp
        (Measurable.of_eval fun c => measurable_pi_apply (some c)))) (measurable_pi_apply none)
    have hp : AEMeasurable (fun x i => X (φs i) x + N (φs i) x) P :=
      AEMeasurable.of_eval fun i => (hXm _).add (hN _).meas
    have hm : AEMeasurable (fun x i => X (φs i) x - N (φs i) x) P :=
      AEMeasurable.of_eval fun i => (hXm _).sub (hN _).meas
    have h1 : ∀ᵐ y ∂P.map (fun x i => X (φs i) x + N (φs i) x), y ∈ S := by
      refine (ae_map_iff hp hS).2 (ae_of_all _ fun x => ?_)
      show pairJInv U (fun c => X (comb U c) x + N (comb U c) x) φ = X φ x + N φ x
      have e : (fun c => X (comb U c) x + N (comb U c) x) = pairJ U (H x) :=
        funext fun c => hsum _ x
      rw [e, pairJInv_pairJ, hsum]
    rw [hlaw] at h1
    exact (ae_map_iff hm hS).1 h1
  exact ⟨H', hH', key⟩

/-- **The conditional mean is a random distribution.** -/
theorem exists_mean (hG : G ≤ mΩ) {U : Opens ℂ} {H : Ω → DistOn U} (hH : Measurable H)
    {N v : TestOn U → Ω → ℝ} (hN : ∀ φ, CG P G (N φ) (v φ))
    (hadd : ∀ φ ψ, ∀ᵐ x ∂P, N (φ + ψ) x = N φ x + N ψ x)
    (hsmul : ∀ (c : ℝ) φ, ∀ᵐ x ∂P, N (c • φ) x = c * N φ x)
    (hX : ∀ φ, AEStronglyMeasurable[G] (fun x => H x φ - N φ x) P) :
    ∃ M : Ω → DistOn U, AEMeasurable M P ∧ ∀ φ, ∀ᵐ x ∂P, M x φ = H x φ - N φ x := by
  obtain ⟨H', hH', key⟩ := exists_reflect hG hN hadd hsmul hX
  refine ⟨fun x => half (H x) (H' x), aemeasurable_half hH.aemeasurable hH', fun φ => ?_⟩
  filter_upwards [key φ] with x hx
  rw [half_apply, hx]; ring

end IGBlueprint.Lib.N25_1Fin
