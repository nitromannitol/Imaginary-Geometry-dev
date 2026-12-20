import IGBlueprint.Lib.N4_1AmbientTestedClipTransfer

/-! Spatially test the clipped point comparison against a bounded
deterministic test, then identify the full tested block integral. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N2_2Ito N2_2Avg
variable {Ω Z : Type} [mΩ : MeasurableSpace Ω] [mZ : MeasurableSpace Z]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Z} [IsProbabilityMeasure Q]
    {F : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ}

theorem ambient_tendstoInMeasure_mul_const {ν : Measure Ω} [IsFiniteMeasure ν]
    {f : ℕ → Ω → ℝ} {g : Ω → ℝ}
    (hm : ∀ n, AEStronglyMeasurable (f n) ν) (h : TendstoInMeasure ν f atTop g) (c : ℝ) :
    TendstoInMeasure ν (fun n ω => f n ω*c) atTop (fun ω => g ω*c) := by
  apply (exists_seq_tendstoInMeasure_atTop_iff (fun n => (hm n).mul aestronglyMeasurable_const)).2
  intro ns hns
  obtain ⟨ms,hms,h'⟩ := (h.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  exact ⟨ms,hms,h'.mono fun ω hω => hω.mul_const c⟩

theorem ambient_predSum_mul_const (g : Ω → ℝ → ℝ) (c : ℝ) (n : ℕ) (ω : Ω) :
    predSum X (fun ω u => g ω u*c) n ω=predSum X g n ω*c := by
  unfold predSum elemSum coef avgB
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [intervalIntegral.integral_mul_const]
  ring

set_option maxHeartbeats 1000000 in
theorem ambient_weighted_tested_difference {τ : Ω → ℝ≥0}
    (hX : IsSqMart F P X (clockA (fun ω => (τ ω:ℝ≥0∞)))) (hτ : Measurable τ)
    {g : Ω × Z → ℝ → ℝ} {T : ℝ≥0}
    (hgm : Measurable (fun p : Ω × (Z × ℝ) => g (p.1,p.2.1) p.2.2))
    (hgs : ∀ t : ℝ≥0, @Measurable (ℝ × (Ω × Z)) ℝ
      ((borel ℝ).prod (WholeField.prodFiltration F (⊤ : Filtration ℝ≥0 mZ) t)) _
      (fun p => g p.2 (min p.1 (t:ℝ))))
    (hzero : ∀ p u, (T:ℝ)<u → g p u=0)
    {L Kφ : ℝ} (hL : 0≤L) (hKφ : 0≤Kφ) {φ : Z → ℝ} (hφ : Measurable φ)
    (hφb : ∀ z, |φ z|≤Kφ)
    {J : Ω → ℝ} {m : Z → ℝ} {V d : Ω × Z → ℝ}
    (hm : Integrable (fun z => m z*φ z) Q) (hmm : Measurable m)
    (hVm : Measurable V) (hdm : Measurable d)
    (hVi : ∀ᵐ ω ∂P.restrict (ambientCoeffEvent Q g L), Integrable (fun z => V (ω,z)*φ z) Q)
    (hdi : ∀ᵐ ω ∂P.restrict (ambientCoeffEvent Q g L), Integrable (fun z => d (ω,z)*φ z) Q)
    (hJ : TendstoInMeasure (P.restrict (ambientCoeffEvent Q g L))
      (predSum X (fun ω u => ∫ z,g (ω,z) u*φ z ∂Q)) atTop J)
    (hpoint : ∀ᵐ z ∂Q, TendstoInMeasure (P.restrict (ambientCoeffEvent Q g L))
      (predSum X (fun ω u => ambientClip L (g (ω,z) u))) atTop
      (fun ω => d (ω,z)-m z+V (ω,z))) :
    (fun ω => (∫ z,m z*φ z ∂Q)+J ω-(∫ z,V (ω,z)*φ z ∂Q)) =ᵐ[P.restrict (ambientCoeffEvent Q g L)]
      fun ω => ∫ z,d (ω,z)*φ z ∂Q := by
  let ν := P.restrict (ambientCoeffEvent Q g L)
  let b (p : Ω × Z) (u : ℝ) := ambientClip L (g p u)*φ p.2
  have hb (p : Ω × Z) (u : ℝ) : |b p u|≤L*Kφ := by
    rw [show b p u=ambientClip L (g p u)*φ p.2 from rfl,abs_mul]
    exact mul_le_mul (ambientClip_bound hL _) (hφb _) (abs_nonneg _) hL
  have hcut (p : Ω × Z) (u : ℝ) (hu : (T:ℝ)<u) : b p u=0 := by
    simp only [b,hzero p u hu,ambientClip_zero hL,zero_mul]
  have hslab (t : ℝ≥0) : @Measurable (ℝ × (Ω × Z)) ℝ
      ((borel ℝ).prod (WholeField.prodFiltration F (⊤ : Filtration ℝ≥0 mZ) t)) _
      (fun p => b p.2 (min p.1 (t:ℝ))) := by
    letI : MeasurableSpace Ω := F t
    exact ((ambientClip_continuous L).measurable.comp (hgs t)).mul (hφ.comp measurable_snd.snd)
  have hbs := isIntegrand_of_bounded_slab (T:=T) (mul_nonneg hL hKφ) hb hcut hslab
  have hsection (z : Z) (t : ℝ≥0) :
      @Measurable (ℝ × Ω) ℝ ((borel ℝ).prod (F t)) _
      (fun p => b (p.2,z) (min p.1 (t:ℝ))) := by
    letI : MeasurableSpace Ω := F t
    exact (hslab t).comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
  have hbi (z : Z) := isIntegrand_of_bounded_slab (T:=T) (mul_nonneg hL hKφ)
    (fun ω u => hb (ω,z) u) (fun ω u => hcut (ω,z) u) (hsection z)
  have hclip (z : Z) : IsIntegrand F (fun ω u => ambientClip L (g (ω,z) u)) (L^2*(T:ℝ)) := by
    apply ambient_clipped_integrand hL (fun ω u => hzero (ω,z) u)
    intro t
    letI : MeasurableSpace Ω := F t
    exact (hgs t).comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
  have hbm (ω : Ω) : Measurable (fun p : ℝ × Z => b (ω,p.2) p.1) :=
    ((ambientClip_continuous L).measurable.comp (hgm.comp (measurable_const.prodMk (measurable_snd.prodMk measurable_fst)))).mul
      (hφ.comp measurable_snd)
  have hJ' := hJ.congr_left (fun n => (ambient_tested_clip_sum (P:=P) (Q:=Q) (X:=X) hgm hL φ hφ n).symm)
  have hpoint' : ∀ᵐ z ∂Q, TendstoInMeasure ν (predSum X (fun ω => b (ω,z))) atTop
      (fun ω => d (ω,z)*φ z-m z*φ z+V (ω,z)*φ z) := by
    filter_upwards [hpoint] with z hz
    have h := ambient_tendstoInMeasure_mul_const
      (fun n => ((hX.memLp_elemSum ((hclip z).adapted n) ((hclip z).abs_coef_le n)).aestronglyMeasurable).mono_ac
        (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)) hz (φ z)
    refine (h.congr_left (fun n => ae_of_all _ fun ω => ?_)).congr_right (ae_of_all _ fun ω => ?_)
    · exact (ambient_predSum_mul_const (X:=X) (fun ω u => ambientClip L (g (ω,z) u)) (φ z) n ω).symm
    · ring
  exact ambient_tested_point_difference_of_le (ν:=ν) Measure.restrict_le_self hX
    (measurable_coe_nnreal_ennreal.comp hτ) hbs hbi hbm hb hJ' hm (hmm.mul hφ)
    (hVm.mul (hφ.comp measurable_snd)) (hdm.mul (hφ.comp measurable_snd)) hVi hdi hpoint'

end IGBlueprint.Lib.N4_1
