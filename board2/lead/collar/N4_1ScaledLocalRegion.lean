import IGBlueprint.Lib.N4_1ItoNormalize
import IGBlueprint.Lib.N4_1ChartOpenTube
import IGBlueprint.Lib.N4_1LocalVelocity
import IGBlueprint.Lib.N4_1LocalReflectedTime

/-! Rescale the protected local complex chart at unit Brownian
variance and freeze it after the stopped old capacity. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex
open scoped NNReal
namespace IGBlueprint.Lib.N4_1

set_option maxHeartbeats 300000 in
theorem scaled_chart_region {T : ℝ≥0} {a b : ℝ} {O : Set ℂ} (hO : IsOpen O)
    (hconv : Convex ℝ O) {k : ℝ} (hk : 0<k) (y : ℝ)
    {f : ℝ → ℂ → ℂ} {w : ℝ → ℝ}
    (hw : Continuous w)
    (hwO : ∀ t ∈ Icc (max 0 a) (min (T:ℝ) b), (w t : ℂ)∈O)
    (hf : ∀ t ∈ Icc (max 0 a) (min (T:ℝ) b), DifferentiableOn ℂ (f t) O)
    (hi : ∀ t ∈ Icc (max 0 a) (min (T:ℝ) b), InjOn (f t) O)
    (ha : ∀ t ∈ Icc (max 0 a) (min (T:ℝ) b), deriv (f t) (w t)≠0)
    (hfc : ContinuousOn (fun p : ℝ × ℂ => f p.1 p.2) (Icc (max 0 a) (min (T:ℝ) b) ×ˢ O))
    (hpde : ∀ t∈Ioo (max 0 a) (min (T:ℝ) b), ∀ z∈O, z.im≠0 →
      HasDerivAt (fun u => f u z)
        (2*deriv (f t) (w t)^2/(f t z-f t (w t))-2*deriv (f t) z/(z-w t)) t)
    (hab : max 0 a ≤ min (T:ℝ) b) :
    let τ := fun t : ℝ≥0 => ((min t T:ℝ≥0):ℝ)
    let F := fun t x => ((f (τ t) (k*x : ℝ)).re-y)/k
    let D := fun t x => (deriv (f (τ t)) (k*x : ℝ)).re
    let H := fun t x => k*(deriv (deriv (f (τ t))) (k*x : ℝ)).re/2
    let J := fun t x => k^2*(deriv (deriv (deriv (f (τ t)))) (k*x : ℝ)).re/2
    let V := fun p : ℝ≥0 × ℝ => (chartVelocity (f (τ p.1)) (w (τ p.1)) (k*p.2 : ℝ)).re/k
    let U := {p : ℝ≥0 × ℝ | τ p.1 ∈ Ioo a b ∧ ((k*p.2:ℝ):ℂ)∈O}
    RealChartRegion T F D H J V U := by
  intro τ F D H J V U
  let R := Icc (max 0 a) (min (T:ℝ) b)
  let Ψ := fun p : ℝ≥0 × ℝ => (τ p.1,((k*p.2:ℝ):ℂ))
  have hτ : Continuous τ := NNReal.continuous_coe.comp (continuous_id.min continuous_const)
  have hΨ : Continuous Ψ := (hτ.comp continuous_fst).prodMk
    (Complex.continuous_ofReal.comp (continuous_const.mul continuous_snd))
  have hU : U = Ψ ⁻¹' (Ioo a b ×ˢ O) := rfl
  have hΨU : MapsTo Ψ U (R ×ˢ O) := by
    intro p hp
    change τ p.1 ∈ Ioo a b ∧ ((k*p.2:ℝ):ℂ)∈O at hp
    exact ⟨⟨max_le (min p.1 T).coe_nonneg hp.1.1.le,
      le_min (NNReal.coe_le_coe.2 (min_le_right _ _)) hp.1.2.le⟩,hp.2⟩
  have h₁ := continuousOn_deriv_family (J := R) isCompact_Icc hO hf hfc
  have h₂ := continuousOn_second_deriv_family (J := R) isCompact_Icc hO hf hfc
  have h₃ := continuousOn_third_deriv_family (J := R) isCompact_Icc hO hf hfc
  have hV := continuousOn_local_velocity hO hconv hw.continuousOn hwO hf hi ha h₁ h₂
  have hpde' (t : ℝ) (ht : t∈Ioo (max 0 a) (min (T:ℝ) b)) (z : ℂ) (hz : z∈O) (hn : z.im≠0) :
      HasDerivAt (fun u => f u z) (chartVelocity (f t) (w t) z) t := by
    have hti := Ioo_subset_Icc_self ht
    have hne : (w t:ℂ)≠z := fun he => hn (by rw [← he]; simp)
    rw [chartVelocity_off hne (fun e => hne (hi t hti (hwO t hti) hz e))]
    exact hpde t ht z hz hn
  have htime := reflected_derivative_interval hab hO (fun t ht => (hf t ht).continuousOn) hfc hV hpde'
  refine ⟨hU ▸ (isOpen_Ioo.prod hO).preimage hΨ,?_,?_,?_,?_,?_,?_,?_⟩
  · exact ((Complex.continuous_re.comp_continuousOn (hfc.comp hΨ.continuousOn hΨU)).sub continuousOn_const).div_const k
  · exact (Complex.continuous_re.comp_continuousOn (hV.comp hΨ.continuousOn hΨU)).div_const k
  · exact Complex.continuous_re.comp_continuousOn (h₁.comp hΨ.continuousOn hΨU)
  · exact (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn (h₂.comp hΨ.continuousOn hΨU))).div_const 2
  · exact (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn (h₃.comp hΨ.continuousOn hΨU))).div_const 2
  · intro p hp
    exact scaled_slice_derivatives hO (hf _ (hΨU hp).1) hk y p.2 (hΨU hp).2
  · intro r hr hrT x hx
    change τ r.toNNReal ∈ Ioo a b ∧ ((k*x:ℝ):ℂ)∈O at hx
    have hτr : τ r.toNNReal=r := by
      dsimp only [τ]
      rw [min_eq_left (Real.toNNReal_le_iff_le_coe.2 hrT.le),Real.coe_toNNReal _ hr.le]
    rw [hτr] at hx
    have hr' : r ∈ Ioo (max 0 a) (min (T:ℝ) b) := ⟨max_lt hr hx.1.1,lt_min hrT hx.1.2⟩
    have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (htime r hr' _ hx.2)
    have he := (h.sub_const y).div_const k
    have he' : HasDerivAt (fun t : ℝ => F t.toNNReal x) ((chartVelocity (f r) (w r) (k*x : ℝ)).re/k) r := by
      refine he.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hr hrT] with t ht
      have hτt : τ t.toNNReal=t := by
        dsimp only [τ]
        rw [min_eq_left (Real.toNNReal_le_iff_le_coe.2 ht.2.le),Real.coe_toNNReal _ ht.1.le]
      simp only [F,hτt]
      rfl
    simpa only [V,hτr] using he'

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.scaled_chart_region
