import IGBlueprint.Lib.N4_1AmbientWeightedDifference
import IGBlueprint.Lib.N4_1AmbientPointTargetIntegrable

/-! Exhaust the equivalent chart law by bounded-discrepancy sample
events. The full tested identity follows from the point identities on
each event and the true full tested block limit. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N2_2Ito
variable {Ω Z : Type} [mΩ : MeasurableSpace Ω] [mZ : MeasurableSpace Z]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Z} [IsProbabilityMeasure Q]
    {F : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ}

set_option maxHeartbeats 1000000 in
theorem ambient_tested_exhaustion {τ : Ω → ℝ≥0}
    (hX : IsSqMart F P X (clockA (fun ω => (τ ω:ℝ≥0∞)))) (hτ : Measurable τ)
    {g : Ω × Z → ℝ → ℝ} {T : ℝ≥0}
    (hgm : Measurable (fun p : Ω × (Z × ℝ) => g (p.1,p.2.1) p.2.2))
    (hgs : ∀ t : ℝ≥0, @Measurable (ℝ × (Ω × Z)) ℝ
      ((borel ℝ).prod (WholeField.prodFiltration F (⊤ : Filtration ℝ≥0 mZ) t)) _
      (fun p => g p.2 (min p.1 (t:ℝ))))
    (hzero : ∀ p u, (T:ℝ)<u → g p u=0)
    (hbound : ∀ ω, ∃ C : ℝ, ∀ z u, |g (ω,z) u|≤C)
    {Kφ : ℝ} (hKφ : 0≤Kφ) {φ : Z → ℝ} (hφ : Measurable φ) (hφb : ∀ z, |φ z|≤Kφ)
    {J : Ω → ℝ} {m : Z → ℝ} {V d : Ω × Z → ℝ}
    (hm : Integrable (fun z => m z*φ z) Q) (hmm : Measurable m)
    (hVm : Measurable V) (hdm : Measurable d)
    (hVi : ∀ᵐ ω ∂P, Integrable (fun z => V (ω,z)*φ z) Q)
    (hJ : TendstoInMeasure P (predSum X (fun ω u => ∫ z,g (ω,z) u*φ z ∂Q)) atTop J)
    (hpoint : ∀ n : ℕ, ∀ᵐ z ∂Q, TendstoInMeasure (P.restrict (ambientCoeffEvent Q g n))
      (predSum X (fun ω u => ambientClip n (g (ω,z) u))) atTop
      (fun ω => d (ω,z)-m z+V (ω,z))) :
    (fun ω => (∫ z,m z*φ z ∂Q)+J ω-(∫ z,V (ω,z)*φ z ∂Q)) =ᵐ[P]
      fun ω => ∫ z,d (ω,z)*φ z ∂Q := by
  let E (n : ℕ) := ambientCoeffEvent Q g n
  have hE (n : ℕ) : MeasurableSet (E n) := ambientCoeffEvent_measurable hgm n
  have hEq (n : ℕ) : (fun ω => (∫ z,m z*φ z ∂Q)+J ω-(∫ z,V (ω,z)*φ z ∂Q)) =ᵐ[P.restrict (E n)]
      fun ω => ∫ z,d (ω,z)*φ z ∂Q := by
    let ν := P.restrict (E n)
    let b (p : Ω × Z) (u : ℝ) := ambientClip n (g p u)*φ p.2
    have hb (p : Ω × Z) (u : ℝ) : |b p u|≤(n:ℝ)*Kφ := by
      rw [show b p u=ambientClip n (g p u)*φ p.2 from rfl,abs_mul]
      exact mul_le_mul (ambientClip_bound (Nat.cast_nonneg n) _) (hφb _) (abs_nonneg _) (Nat.cast_nonneg n)
    have hcut (p : Ω × Z) (u : ℝ) (hu : (T:ℝ)<u) : b p u=0 := by
      simp only [b,hzero p u hu,ambientClip_zero (Nat.cast_nonneg n),zero_mul]
    have hslab (t : ℝ≥0) : @Measurable (ℝ × (Ω × Z)) ℝ
        ((borel ℝ).prod (WholeField.prodFiltration F (⊤ : Filtration ℝ≥0 mZ) t)) _
        (fun p => b p.2 (min p.1 (t:ℝ))) := by
      letI : MeasurableSpace Ω := F t
      exact ((ambientClip_continuous n).measurable.comp (hgs t)).mul (hφ.comp measurable_snd.snd)
    have hbs := isIntegrand_of_bounded_slab (T:=T) (mul_nonneg (Nat.cast_nonneg n) hKφ) hb hcut hslab
    have hsection (z : Z) (t : ℝ≥0) :
        @Measurable (ℝ × Ω) ℝ ((borel ℝ).prod (F t)) _ (fun p => b (p.2,z) (min p.1 (t:ℝ))) := by
      letI : MeasurableSpace Ω := F t
      exact (hslab t).comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
    have hbi (z : Z) := isIntegrand_of_bounded_slab (T:=T) (mul_nonneg (Nat.cast_nonneg n) hKφ)
      (fun ω u => hb (ω,z) u) (fun ω u => hcut (ω,z) u) (hsection z)
    have hclip (z : Z) : IsIntegrand F (fun ω u => ambientClip n (g (ω,z) u)) ((n:ℝ)^2*(T:ℝ)) := by
      apply ambient_clipped_integrand (Nat.cast_nonneg n) (fun ω u => hzero (ω,z) u)
      intro t
      letI : MeasurableSpace Ω := F t
      exact (hgs t).comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
    have hpoint' : ∀ᵐ z ∂Q, TendstoInMeasure ν (predSum X (fun ω => b (ω,z))) atTop
        (fun ω => d (ω,z)*φ z-m z*φ z+V (ω,z)*φ z) := by
      filter_upwards [hpoint n] with z hz
      have h := ambient_tendstoInMeasure_mul_const
        (fun k => ((hX.memLp_elemSum ((hclip z).adapted k) ((hclip z).abs_coef_le k)).aestronglyMeasurable).mono_ac
          (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)) hz (φ z)
      refine (h.congr_left (fun k => ae_of_all _ fun ω => ?_)).congr_right (ae_of_all _ fun ω => ?_)
      · exact (ambient_predSum_mul_const (X:=X) (fun ω u => ambientClip n (g (ω,z) u)) (φ z) k ω).symm
      · ring
    have hVi' := (Measure.absolutelyContinuous_of_le (Measure.restrict_le_self : ν≤P)).ae_le hVi
    have hdi := ambient_point_target_integrable (ν:=ν) Measure.restrict_le_self hX
      (measurable_coe_nnreal_ennreal.comp hτ) hbs hbi hm (hmm.mul hφ)
      (hVm.mul (hφ.comp measurable_snd)) (hdm.mul (hφ.comp measurable_snd)) hVi' hpoint'
    exact ambient_weighted_tested_difference hX hτ hgm hgs hzero (Nat.cast_nonneg n) hKφ hφ hφb
      hm hmm hVm hdm hVi' hdi (ambient_tendstoInMeasure_of_le (ν:=ν) Measure.restrict_le_self hJ) (hpoint n)
  have hAll : ∀ᵐ ω ∂P, ∀ n, ω∈E n →
      (∫ z,m z*φ z ∂Q)+J ω-(∫ z,V (ω,z)*φ z ∂Q)=∫ z,d (ω,z)*φ z ∂Q :=
    ae_all_iff.2 fun n => (ae_restrict_iff' (hE n)).1 (hEq n)
  filter_upwards [hAll] with ω hω
  obtain ⟨n,hn⟩ := ambientCoeffEvent_cover (Q:=Q) hbound ω
  exact hω n hn

end IGBlueprint.Lib.N4_1
