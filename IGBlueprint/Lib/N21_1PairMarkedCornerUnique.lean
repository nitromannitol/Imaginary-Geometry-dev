import IGBlueprint.Lib.N21_1PairMarkedCornerTest
import IGBlueprint.Lib.N21_1PairCornerUnique

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal Real

namespace IGBlueprint.Lib.N21_1Pair

/-- At a common finite stop of two extended corner solutions, every
coordinate agrees almost surely. -/
theorem marked_corner_equal {Ω : Type} {ι : Type*} [Fintype ι] [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ}
    {q μ l r : ℝ} (hq : 0 < q) (hl : -2 < l) (hr : -2 < r)
    {R : ℝ → ℝ} (dr : MarkedPairDrifts ι) (hR : LipschitzWith 51 R) (hRb : ∀ x, |R x| ≤ 5)
    (hRp : ∀ x > 0, 1/x ≤ 2/x+R x) {A₀ : ℝ} (hA₀ : 0 ≤ A₀)
    {z : Ω → MarkedPairState ι} (hz : ∀ ω, (z ω).1 = 0 ∧ (z ω).2.1 = 0)
    (U₁ U₂ : IterPaths F z)
    (hnull : ∀ S : Set Ω, MeasurableSet S → P S = 0 → MeasurableSet[F 0] S)
    {B : ℝ≥0 → Ω → ℝ} (hB : IsFilteredBrownianReal F B P)
    (hBc : ∀ ω, Continuous (B · ω)) (hB₀ : ∀ ω, B 0 ω = 0)
    {T : ℝ≥0} (hT : 0 < T) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime F fun ω => (τ ω : WithTop ℝ≥0))
    (hτT : ∀ ω, τ ω ≤ T)
    (hpath : ∀ᵐ ω ∂P, 0 < τ ω ∧
      MarkedPairPath q μ l r R dr (B · ω) (U₁.1 · ω) (τ ω) ∧
      MarkedPairPath q μ l r R dr (B · ω) (U₂.1 · ω) (τ ω) ∧
      ∀ t ≤ τ ω, ‖U₁.1 t ω‖ ≤ A₀ ∧ ‖U₂.1 t ω‖ ≤ A₀) :
    ∀ᵐ ω ∂P, U₁.1 (τ ω) ω = U₂.1 (τ ω) ω := by
  have hcoord (p : MarkedPairState ι → ℝ) (hp : LipschitzWith 1 p) (hpb : ∀ v, |p v| ≤ ‖v‖) :
      ∀ᵐ ω ∂P, p (U₁.1 (τ ω) ω) = p (U₂.1 (τ ω) ω) := by
    obtain ⟨ψ,L,hψ,hψb,hψsupp,hψeq⟩ := exists_bounded_width_test hA₀ hp hpb
    have he := marked_corner_test_equal hq hl hr dr hR hRb hRp hψ hA₀ (show 1 ≤ 2*A₀+1 by linarith) hA₀ hψb hψsupp hz U₁ U₂ hnull hB hBc hB₀ hT hτ hτT hpath
    filter_upwards [he,hpath] with ω hw hp'
    have hb := hp'.2.2.2 (τ ω) le_rfl
    rwa [hψeq _ hb.1,hψeq _ hb.2] at hw
  have hfst : LipschitzWith 1 (fun v : MarkedPairState ι => v.1) := by
    apply LipschitzWith.of_dist_le_mul
    intro v w
    simp only [Real.dist_eq,dist_eq_norm,Prod.norm_def,Prod.fst_sub,Real.norm_eq_abs,NNReal.coe_one,one_mul]
    exact le_max_left _ _
  have hsnd₁ : LipschitzWith 1 (fun v : MarkedPairState ι => v.2.1) := by
    apply LipschitzWith.of_dist_le_mul
    intro v w
    simp only [Real.dist_eq,dist_eq_norm,Prod.norm_def,Prod.snd_sub,Prod.fst_sub,Real.norm_eq_abs,NNReal.coe_one,one_mul]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have hdriver : LipschitzWith 1 (fun v : MarkedPairState ι => v.2.2.1) := by
    apply LipschitzWith.of_dist_le_mul
    intro v w
    simp only [Real.dist_eq,dist_eq_norm,NNReal.coe_one,one_mul]
    exact (norm_prod_le_iff.1 (norm_prod_le_iff.1 (norm_prod_le_iff.1 (le_refl ‖v-w‖)).2).2).1
  have hmark (i : ι) : LipschitzWith 1 (fun v : MarkedPairState ι => v.2.2.2 i) := by
    apply LipschitzWith.of_dist_le_mul
    intro v w
    simp only [Real.dist_eq,dist_eq_norm,NNReal.coe_one,one_mul]
    have h : |v.2.2.2 i-w.2.2.2 i| ≤ ‖v.2.2.2-w.2.2.2‖ := by
      simpa only [Real.norm_eq_abs,Pi.sub_apply] using norm_le_pi_norm (v.2.2.2-w.2.2.2) i
    exact h.trans (norm_prod_le_iff.1 (norm_prod_le_iff.1 (norm_prod_le_iff.1 (le_refl ‖v-w‖)).2).2).2
  have hb₁ (v : MarkedPairState ι) : |v.1| ≤ ‖v‖ := (norm_prod_le_iff.1 (le_refl ‖v‖)).1
  have hb₂ (v : MarkedPairState ι) : |v.2.1| ≤ ‖v‖ := (norm_prod_le_iff.1 (norm_prod_le_iff.1 (le_refl ‖v‖)).2).1
  have hb₃ (v : MarkedPairState ι) : |v.2.2.1| ≤ ‖v‖ := (norm_prod_le_iff.1 (norm_prod_le_iff.1 (norm_prod_le_iff.1 (le_refl ‖v‖)).2).2).1
  have hb₄ (i : ι) (v : MarkedPairState ι) : |v.2.2.2 i| ≤ ‖v‖ := by
    have h : |v.2.2.2 i| ≤ ‖v.2.2.2‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm v.2.2.2 i
    exact h.trans (norm_prod_le_iff.1 (norm_prod_le_iff.1 (norm_prod_le_iff.1 (le_refl ‖v‖)).2).2).2
  have hall := ae_all_iff.2 (fun i => hcoord _ (hmark i) (hb₄ i))
  filter_upwards [hcoord _ hfst hb₁,hcoord _ hsnd₁ hb₂,hcoord _ hdriver hb₃,hall] with ω h₁ h₂ h₃ h₄
  exact Prod.ext h₁ (Prod.ext h₂ (Prod.ext h₃ (funext h₄)))

/-- Two corner solutions agree simultaneously throughout their common
localized lifetime. -/
theorem marked_corner_indistinguishable {Ω : Type} {ι : Type*} [Fintype ι] [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ}
    {q μ l r : ℝ} (hq : 0 < q) (hl : -2 < l) (hr : -2 < r)
    {R : ℝ → ℝ} (dr : MarkedPairDrifts ι) (hR : LipschitzWith 51 R) (hRb : ∀ x, |R x| ≤ 5)
    (hRp : ∀ x > 0, 1/x ≤ 2/x+R x) {A₀ : ℝ} (hA₀ : 0 ≤ A₀)
    {z : Ω → MarkedPairState ι} (hz : ∀ ω, (z ω).1 = 0 ∧ (z ω).2.1 = 0)
    (U₁ U₂ : IterPaths F z)
    (hnull : ∀ S : Set Ω, MeasurableSet S → P S = 0 → MeasurableSet[F 0] S)
    {B : ℝ≥0 → Ω → ℝ} (hB : IsFilteredBrownianReal F B P)
    (hBc : ∀ ω, Continuous (B · ω)) (hB₀ : ∀ ω, B 0 ω = 0)
    {T : ℝ≥0} (hT : 0 < T) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime F fun ω => (τ ω : WithTop ℝ≥0))
    (hτT : ∀ ω, τ ω ≤ T)
    (hpath : ∀ᵐ ω ∂P, 0 < τ ω ∧
      MarkedPairPath q μ l r R dr (B · ω) (U₁.1 · ω) (τ ω) ∧
      MarkedPairPath q μ l r R dr (B · ω) (U₂.1 · ω) (τ ω) ∧
      ∀ t ≤ τ ω, ‖U₁.1 t ω‖ ≤ A₀ ∧ ‖U₂.1 t ω‖ ≤ A₀) :
    ∀ᵐ ω ∂P, ∀ t ≤ τ ω, U₁.1 t ω = U₂.1 t ω := by
  have hrat (v : ℚ) : ∀ᵐ ω ∂P,
      U₁.1 (min (v:ℝ).toNNReal (τ ω)) ω = U₂.1 (min (v:ℝ).toNNReal (τ ω)) ω := by
    let u := (v:ℝ).toNNReal
    by_cases hr' : u = 0
    · exact ae_of_all P fun ω => by
        change U₁.1 (min u (τ ω)) ω = U₂.1 (min u (τ ω)) ω
        simp only [hr',zero_min,U₁.2.2.2,U₂.2.2.2]
    let σ (ω : Ω) := min u (τ ω)
    have hσ : IsStoppingTime F (fun ω => (σ ω : WithTop ℝ≥0)) := by
      simpa only [σ,WithTop.coe_min] using (isStoppingTime_const F u).min hτ
    have hσT (ω : Ω) : σ ω ≤ T := (min_le_right _ _).trans (hτT ω)
    have hpath' : ∀ᵐ ω ∂P, 0 < σ ω ∧
        MarkedPairPath q μ l r R dr (B · ω) (U₁.1 · ω) (σ ω) ∧
        MarkedPairPath q μ l r R dr (B · ω) (U₂.1 · ω) (σ ω) ∧
        ∀ t ≤ σ ω, ‖U₁.1 t ω‖ ≤ A₀ ∧ ‖U₂.1 t ω‖ ≤ A₀ := by
      filter_upwards [hpath] with ω hp
      have hle : σ ω ≤ τ ω := min_le_right _ _
      exact ⟨lt_min (lt_of_le_of_ne zero_le (Ne.symm hr')) hp.1,hp.2.1.restrict hle,hp.2.2.1.restrict hle,
        fun t ht => hp.2.2.2 t (ht.trans hle)⟩
    exact marked_corner_equal hq hl hr dr hR hRb hRp hA₀ hz U₁ U₂ hnull hB hBc hB₀ hT hσ hσT hpath'
  have hall : ∀ᵐ ω ∂P, ∀ v : ℚ,
      U₁.1 (min (v:ℝ).toNNReal (τ ω)) ω = U₂.1 (min (v:ℝ).toNNReal (τ ω)) ω := ae_all_iff.2 hrat
  filter_upwards [hall] with ω hω t ht
  have hto : Function.Surjective (Real.toNNReal : ℝ → ℝ≥0) := fun u => ⟨u, Real.toNNReal_coe⟩
  have hd := hto.denseRange.comp Rat.denseRange_cast continuous_real_toNNReal
  have he : (fun s => U₁.1 (min s (τ ω)) ω) = fun s => U₂.1 (min s (τ ω)) ω :=
    Continuous.ext_on hd ((U₁.2.2.1 ω).comp (continuous_id.min continuous_const))
      ((U₂.2.2.1 ω).comp (continuous_id.min continuous_const)) (fun _ ⟨v,hv⟩ => hv ▸ hω v)
  simpa only [min_eq_left ht] using congrFun he t

end IGBlueprint.Lib.N21_1Pair
