import IGBlueprint.Lib.N21_1PairCornerTest

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal Real

namespace IGBlueprint.Lib.N21_1Pair

/-- Truncation of a Lipschitz coordinate, multiplied by a width cutoff,
gives a bounded Lipschitz test agreeing with that coordinate on a bounded
state set. -/
theorem exists_bounded_width_test {E : Type*} [NormedAddCommGroup E] {A₀ : ℝ} (hA₀ : 0 ≤ A₀)
    {p : ℝ × (ℝ × E) → ℝ} (hp : LipschitzWith 1 p)
    (hpb : ∀ v, |p v| ≤ ‖v‖) :
    ∃ (ψ : ℝ × (ℝ × E) → ℝ) (L : ℝ≥0), LipschitzWith L ψ ∧
      (∀ v, |ψ v| ≤ A₀) ∧ (∀ v, 2*A₀+1 < v.1+v.2.1 → ψ v = 0) ∧
      ∀ v, ‖v‖ ≤ A₀ → ψ v = p v := by
  let g (v : ℝ × (ℝ × E)) := max (-A₀) (min (p v) A₀)
  let h (v : ℝ × (ℝ × E)) := 2*A₀+1-(v.1+v.2.1)
  let χ (v : ℝ × (ℝ × E)) := max 0 (min (h v) 1)
  let ψ (v : ℝ × (ℝ × E)) := χ v*g v
  have hg : LipschitzWith 1 g := (hp.min_const A₀).const_max (-A₀)
  have hgb (v : ℝ × (ℝ × E)) : |g v| ≤ A₀ := by
    rw [abs_le]
    exact ⟨le_max_left _ _,max_le (by linarith) (min_le_right _ _)⟩
  have hh : LipschitzWith 2 h := by
    apply LipschitzWith.of_dist_le_mul
    intro v w
    rw [Real.dist_eq,dist_eq_norm]
    change |h v-h w| ≤ (2:ℝ)*‖v-w‖
    have he : h v-h w = -(v.1-w.1)-(v.2.1-w.2.1) := by dsimp [h]; ring
    rw [he]
    have hd₁ : |v.1-w.1| ≤ ‖v-w‖ := by
      simp only [Prod.norm_def,Prod.fst_sub,Real.norm_eq_abs]; exact le_max_left _ _
    have hd₂ : |v.2.1-w.2.1| ≤ ‖v-w‖ := by
      simp only [Prod.norm_def,Prod.snd_sub,Prod.fst_sub,Real.norm_eq_abs]
      exact (le_max_left _ _).trans (le_max_right _ _)
    exact (abs_sub _ _).trans (by rw [abs_neg]; linarith)
  have hχ : LipschitzWith 2 χ := (hh.min_const 1).const_max 0
  have hχb (v : ℝ × (ℝ × E)) : χ v ∈ Icc 0 1 :=
    ⟨le_max_left _ _,max_le zero_le_one (min_le_right _ _)⟩
  let L : ℝ≥0 := (1+2*A₀).toNNReal
  have hL : (L:ℝ) = 1+2*A₀ := Real.coe_toNNReal _ (by positivity)
  have hψ : LipschitzWith L ψ := by
    apply LipschitzWith.of_dist_le_mul
    intro v w
    rw [Real.dist_eq,dist_eq_norm,hL]
    have h1 := hg.dist_le_mul v w
    have h2 := hχ.dist_le_mul v w
    simp only [dist_eq_norm,Real.norm_eq_abs,NNReal.coe_one,one_mul,NNReal.coe_ofNat] at h1 h2
    change |χ v*g v-χ w*g w| ≤ _
    rw [show χ v*g v-χ w*g w = χ v*(g v-g w)+(χ v-χ w)*g w by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (hχb v).1]
    have ha := mul_le_mul (hχb v).2 h1 (abs_nonneg _) zero_le_one
    have hb := mul_le_mul h2 (hgb w) (abs_nonneg _) (by positivity)
    linarith
  refine ⟨ψ,L,hψ,?_,?_,?_⟩
  · intro v
    change |χ v*g v| ≤ A₀
    rw [abs_mul,abs_of_nonneg (hχb v).1]
    exact (mul_le_mul (hχb v).2 (hgb v) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  · intro v hv
    have he : χ v = 0 := by
      have hnon : h v ≤ 0 := by dsimp [h]; linarith
      unfold χ
      rw [min_eq_left (hnon.trans zero_le_one),max_eq_left hnon]
    simp [ψ,he]
  · intro v hv
    have hgp := abs_le.1 ((hpb v).trans hv)
    have hg' : g v = p v := by unfold g; rw [min_eq_left hgp.2,max_eq_right hgp.1]
    have hv' := hv
    simp only [Prod.norm_def,max_le_iff,Real.norm_eq_abs] at hv'
    have hχ' : χ v = 1 := by
      have hge : 1 ≤ h v := by dsimp [h]; linarith [le_abs_self v.1,le_abs_self v.2.1,hv'.1,hv'.2.1]
      unfold χ; rw [min_eq_right hge,max_eq_right zero_le_one]
    simp [ψ,hg',hχ']

/-- At a common finite stop of two extended corner solutions, every
coordinate agrees almost surely. -/
theorem extended_corner_equal {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ}
    {q μ l r : ℝ} (hq : 0 < q) (hl : -2 < l) (hr : -2 < r)
    {R : ℝ → ℝ} (hR : LipschitzWith 51 R) (hRb : ∀ x, |R x| ≤ 5)
    (hRp : ∀ x > 0, 1/x ≤ 2/x+R x) {A₀ : ℝ} (hA₀ : 0 ≤ A₀)
    {z : Ω → ℝ × (ℝ × ℝ)} (hz : ∀ ω, (z ω).1 = 0 ∧ (z ω).2.1 = 0)
    (U₁ U₂ : IterPaths F z)
    (hnull : ∀ S : Set Ω, MeasurableSet S → P S = 0 → MeasurableSet[F 0] S)
    {B : ℝ≥0 → Ω → ℝ} (hB : IsFilteredBrownianReal F B P)
    (hBc : ∀ ω, Continuous (B · ω)) (hB₀ : ∀ ω, B 0 ω = 0)
    {T : ℝ≥0} (hT : 0 < T) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime F fun ω => (τ ω : WithTop ℝ≥0))
    (hτT : ∀ ω, τ ω ≤ T)
    (hpath : ∀ᵐ ω ∂P, 0 < τ ω ∧
      ExtendedPairPath q μ l r R (B · ω) (fun t => (U₁.1 t ω).1)
        (fun t => (U₁.1 t ω).2.1) (fun t => (U₁.1 t ω).2.2) (τ ω) ∧
      ExtendedPairPath q μ l r R (B · ω) (fun t => (U₂.1 t ω).1)
        (fun t => (U₂.1 t ω).2.1) (fun t => (U₂.1 t ω).2.2) (τ ω) ∧
      ∀ t ≤ τ ω, ‖U₁.1 t ω‖ ≤ A₀ ∧ ‖U₂.1 t ω‖ ≤ A₀) :
    ∀ᵐ ω ∂P, U₁.1 (τ ω) ω = U₂.1 (τ ω) ω := by
  have hcoord (p : ℝ × (ℝ × ℝ) → ℝ) (hp : LipschitzWith 1 p) (hpb : ∀ v, |p v| ≤ ‖v‖) :
      ∀ᵐ ω ∂P, p (U₁.1 (τ ω) ω) = p (U₂.1 (τ ω) ω) := by
    obtain ⟨ψ,L,hψ,hψb,hψsupp,hψeq⟩ := exists_bounded_width_test hA₀ hp hpb
    have he := extended_corner_test_equal hq hl hr hR hRb hRp hψ hA₀ (show 1 ≤ 2*A₀+1 by linarith) hA₀ hψb hψsupp hz U₁ U₂ hnull hB hBc hB₀ hT hτ hτT hpath
    filter_upwards [he,hpath] with ω hw hp'
    have hb := hp'.2.2.2 (τ ω) le_rfl
    rwa [hψeq _ hb.1,hψeq _ hb.2] at hw
  have hfst : LipschitzWith 1 (fun v : ℝ × (ℝ × ℝ) => v.1) := by
    apply LipschitzWith.of_dist_le_mul
    intro v w
    simp only [Real.dist_eq,dist_eq_norm,Prod.norm_def,Prod.fst_sub,Real.norm_eq_abs,NNReal.coe_one,one_mul]
    exact le_max_left _ _
  have hsnd₁ : LipschitzWith 1 (fun v : ℝ × (ℝ × ℝ) => v.2.1) := by
    apply LipschitzWith.of_dist_le_mul
    intro v w
    simp only [Real.dist_eq,dist_eq_norm,Prod.norm_def,Prod.snd_sub,Prod.fst_sub,Real.norm_eq_abs,NNReal.coe_one,one_mul]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have hsnd₂ : LipschitzWith 1 (fun v : ℝ × (ℝ × ℝ) => v.2.2) := by
    apply LipschitzWith.of_dist_le_mul
    intro v w
    simp only [Real.dist_eq,dist_eq_norm,Prod.norm_def,Prod.snd_sub,Real.norm_eq_abs,NNReal.coe_one,one_mul]
    exact (le_max_right _ _).trans (le_max_right _ _)
  have hb₁ (v : ℝ × (ℝ × ℝ)) : |v.1| ≤ ‖v‖ := by
    simp only [Prod.norm_def,Real.norm_eq_abs]; exact le_max_left _ _
  have hb₂ (v : ℝ × (ℝ × ℝ)) : |v.2.1| ≤ ‖v‖ := by
    simp only [Prod.norm_def,Real.norm_eq_abs]; exact (le_max_left _ _).trans (le_max_right _ _)
  have hb₃ (v : ℝ × (ℝ × ℝ)) : |v.2.2| ≤ ‖v‖ := by
    simp only [Prod.norm_def,Real.norm_eq_abs]; exact (le_max_right _ _).trans (le_max_right _ _)
  filter_upwards [hcoord _ hfst hb₁,hcoord _ hsnd₁ hb₂,hcoord _ hsnd₂ hb₃] with ω h₁ h₂ h₃
  exact Prod.ext h₁ (Prod.ext h₂ h₃)

/-- Two corner solutions agree simultaneously throughout their common
localized lifetime. -/
theorem extended_corner_indistinguishable {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ}
    {q μ l r : ℝ} (hq : 0 < q) (hl : -2 < l) (hr : -2 < r)
    {R : ℝ → ℝ} (hR : LipschitzWith 51 R) (hRb : ∀ x, |R x| ≤ 5)
    (hRp : ∀ x > 0, 1/x ≤ 2/x+R x) {A₀ : ℝ} (hA₀ : 0 ≤ A₀)
    {z : Ω → ℝ × (ℝ × ℝ)} (hz : ∀ ω, (z ω).1 = 0 ∧ (z ω).2.1 = 0)
    (U₁ U₂ : IterPaths F z)
    (hnull : ∀ S : Set Ω, MeasurableSet S → P S = 0 → MeasurableSet[F 0] S)
    {B : ℝ≥0 → Ω → ℝ} (hB : IsFilteredBrownianReal F B P)
    (hBc : ∀ ω, Continuous (B · ω)) (hB₀ : ∀ ω, B 0 ω = 0)
    {T : ℝ≥0} (hT : 0 < T) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime F fun ω => (τ ω : WithTop ℝ≥0))
    (hτT : ∀ ω, τ ω ≤ T)
    (hpath : ∀ᵐ ω ∂P, 0 < τ ω ∧
      ExtendedPairPath q μ l r R (B · ω) (fun t => (U₁.1 t ω).1)
        (fun t => (U₁.1 t ω).2.1) (fun t => (U₁.1 t ω).2.2) (τ ω) ∧
      ExtendedPairPath q μ l r R (B · ω) (fun t => (U₂.1 t ω).1)
        (fun t => (U₂.1 t ω).2.1) (fun t => (U₂.1 t ω).2.2) (τ ω) ∧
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
        ExtendedPairPath q μ l r R (B · ω) (fun t => (U₁.1 t ω).1)
          (fun t => (U₁.1 t ω).2.1) (fun t => (U₁.1 t ω).2.2) (σ ω) ∧
        ExtendedPairPath q μ l r R (B · ω) (fun t => (U₂.1 t ω).1)
          (fun t => (U₂.1 t ω).2.1) (fun t => (U₂.1 t ω).2.2) (σ ω) ∧
        ∀ t ≤ σ ω, ‖U₁.1 t ω‖ ≤ A₀ ∧ ‖U₂.1 t ω‖ ≤ A₀ := by
      filter_upwards [hpath] with ω hp
      have hle : σ ω ≤ τ ω := min_le_right _ _
      exact ⟨lt_min (lt_of_le_of_ne zero_le (Ne.symm hr')) hp.1,hp.2.1.restrict hle,hp.2.2.1.restrict hle,
        fun t ht => hp.2.2.2 t (ht.trans hle)⟩
    exact extended_corner_equal hq hl hr hR hRb hRp hA₀ hz U₁ U₂ hnull hB hBc hB₀ hT hσ hσT hpath'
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
