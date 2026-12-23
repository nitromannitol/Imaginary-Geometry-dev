import IGBlueprint.Lib.N75_1FinStp
import IGBlueprint.Lib.N73_1Fin

/-!
# Node 75.1: changing the drift in a colliding ordinary law

`n75_1`: the frozen statement, without inputs. The switched laws of node 73.1 (drift zero up to `-n`, drift `μ` on `[-n,n]`, drift zero after `n`)
give the path the law with the density `zn` of Cameron and Martin with respect to the stationary law at drift zero (`switch_path`). By the hypothesis
the latter is symmetric. The density is, up to factors with all moments, a function of the winding of the path between the circles of radius
`4e^{-n}` and `e^n/4`, which the inverted reversal keeps up to a bounded error; so there are symmetric laws with densities bounded in `L²` (`sym_step`),
and the last clause of 73.1 gives the symmetry at drift `μ`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N75_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N73_1Fin

attribute [-instance] curveTopology

theorem oo_nonneg (q ρ : ℝ) (n : ℕ) (e : PlaneRay) : 0 ≤ oo q ρ n e :=
  add_nonneg (QuantumZipper.BMOsc.bmOsc_nonneg _ _ _) (mul_nonneg zero_le_two (QuantumZipper.BMOsc.bmOsc_nonneg _ _ _))

/-- Large oscillations are unlikely, uniformly in the window. -/
theorem oo_tail {q ρ : ℝ} {n : ℕ} {P : Measure PlaneRay} {lam : ℝ} (hl : 1 ≤ lam) {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (h : ∫⁻ e, ENNReal.ofReal (Real.exp (lam*oo q ρ n e)) ∂P ≤ M) : P {e | 4*(M.toReal+1) < oo q ρ n e} ≤ 1/4 := by
  have hm : 0 ≤ M.toReal := ENNReal.toReal_nonneg
  have hL : 0 < 4*(M.toReal+1) := by positivity
  have hF : Measurable fun e => ENNReal.ofReal (Real.exp (lam*oo q ρ n e)) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp ((measurable_oo n).const_mul lam))
  have h1 : {e | 4*(M.toReal+1) < oo q ρ n e} ⊆ {e | ENNReal.ofReal (4*(M.toReal+1)) ≤ ENNReal.ofReal (Real.exp (lam*oo q ρ n e))} := by
    intro e he
    have h2 : 4*(M.toReal+1) < oo q ρ n e := he
    refine ENNReal.ofReal_le_ofReal (h2.le.trans ?_)
    have h3 := Real.add_one_le_exp (lam*oo q ρ n e)
    have h4 := oo_nonneg q ρ n e
    nlinarith
  refine (measure_mono h1).trans ((meas_ge_le_lintegral_div hF.aemeasurable (ENNReal.ofReal_pos.2 hL).ne' ENNReal.ofReal_ne_top).trans ?_)
  refine (ENNReal.div_le_div_right h _).trans ?_
  rw [ENNReal.div_le_iff (ENNReal.ofReal_pos.2 hL).ne' ENNReal.ofReal_ne_top, ENNReal.ofReal_mul (by norm_num), ← mul_assoc]
  have h5 : (1 : ℝ≥0∞)/4*ENNReal.ofReal 4 = 1 := by
    rw [show ENNReal.ofReal 4 = 4 by simp, ENNReal.div_mul_cancel (by norm_num) (by norm_num)]
  rw [h5, one_mul]
  exact (ENNReal.ofReal_toReal hM).symm.le.trans (ENNReal.ofReal_le_ofReal (by linarith))

/-- **Node 75.1.** -/
theorem n75_1 (q ρ : ℝ) (hq : 0 < q ∧ q < 4) (hρ : -2 < ρ ∧ ρ < avoid q)
    (h : (wpTrace q ρ 0).map invertedReverse = wpTrace q ρ 0) :
    ∀ μ : ℝ, (wpTrace q ρ μ).map invertedReverse = wpTrace q ρ μ := by
  intro μ
  obtain ⟨K₀, K₁, D⟩ := exists_data (ρ₀ := ρ) (ρ₁ := ρ) 0 μ hq.1 hρ.1 hρ.1
  have hb : avoid q ≤ ρ ↔ avoid q ≤ ρ := Iff.rfl
  have hq4 := hq.2
  haveI := D.p₁
  haveI := D.jl_prob
  haveI := D.symm.jl_prob
  let H (n : ℕ) := (sw q ρ 0 K₁ K₀ n).map PlaneRay.path
  have hH (n : ℕ) : H n = (N73_1Fin.two (wpLaw q ρ 0) K₁ K₀ n).map fun x => (ray2 n x).path := D.sw_path₀ hq4 hb n
  have hmid : AsDom H (wpTrace q ρ μ) := by
    have := D.asDom_mid hq4 hb
    rw [show H = _ from funext hH]
    exact this
  -- the switched law is a weighted law
  have hsw (n : ℕ) (hn : 0 < n) : IsProbabilityMeasure (weight (wpLaw q ρ 0) (zn q ρ μ n)) ∧
      H n = (weight (wpLaw q ρ 0) (zn q ρ μ n)).map PlaneRay.path := by
    refine switch_path hq.1 hρ.1 hn (D.switched n) ?_ (wp_ae_good hq hρ.1)
    have hg := (D.ae_trip hq4 hb n).mono fun x hx => hx.2.2.2.1
    letI := D.one_prob (-(n : ℝ)); letI := D.m₀
    have hj := (D.swit_two n).ae_join
    exact ae_map_ray (D.two_std n) (D.aemeasurable_ray2 n) (hj.mono fun x h => ⟨N20_0.continuous_of_generated h.1, h.2⟩)
      (hg.and (hj.mono fun x h => h.2))
  -- compact sets at both ends
  have h8 : (0 : ℝ≥0∞) < 1/8 := by simp
  obtain ⟨B₁, hs₁, hc₁, hm₁, hB₁⟩ :=
    (D.asDom_out hq4 hb).tight (tight_path (D.jl_good hq4 hb)) (fun n => D.view_tight hq4 hb n _) h8
  obtain ⟨B₂, hs₂, hc₂, hm₂, hB₂⟩ :=
    (D.asDom_in hq4 hb).tight (tight_path (D.symm.jl_good hq4 hb.symm)) (fun n => D.view_tight hq4 hb n _) h8
  have e₁ (n : ℕ) : (H n).map (sc n) B₁ᶜ ≤ 1/8 := by
    rw [show (H n).map (sc n) = _ from D.sw_path hq4 hb n n]; exact hB₁ n
  have e₂ (n : ℕ) : (H n).map (sc (-(n : ℝ))) B₂ᶜ ≤ 1/8 := by
    have := D.sw_path hq4 hb n (-(n : ℝ))
    rw [neg_neg] at this
    rw [show (H n).map (sc (-(n : ℝ))) = _ from this]; exact hB₂ n
  obtain ⟨k₁, hk₁⟩ := wnd_compact hc₁ (hs₁.trans (carrier_sub _)) (R := 4) (by norm_num)
  obtain ⟨k₂, hk₂⟩ := wnd_compact hc₂ (hs₂.trans (carrier_sub _)) (R := 4⁻¹) (by norm_num)
  obtain ⟨C, hC⟩ := wind_rev q ρ hq.1 hρ.1
  set k := max k₁ k₂
  set L₀ := C + (ρ+2)/(2*Real.sqrt q)*(2*k)
  set b := Real.sqrt q*μ
  obtain ⟨M, hM, hMn⟩ := osc_moment hq.1 hρ.1 μ (2 * |b| + 1) (by positivity)
  set L := 4*(M.toReal+1)
  have hL : 0 ≤ L := by have : 0 ≤ M.toReal := ENNReal.toReal_nonneg; positivity
  set M' := ((ENNReal.ofReal (Real.exp (-(|b| * L)))*(1/2))⁻¹)^2*(4*((1+ENNReal.ofReal (Real.exp (|b| * L₀)))^2*M))
  have hM' : M' < ⊤ := by
    have h1 : ENNReal.ofReal (Real.exp (-(|b| * L)))*(1/2) ≠ 0 := mul_ne_zero (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' (by simp)
    have h2 : (ENNReal.ofReal (Real.exp (-(|b| * L)))*(1/2))⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 h1
    simp only [M']
    finiteness
  have key (n : ℕ) (hn : 3 ≤ n) : ∃ Q : Measure Curve, IsProbabilityMeasure Q ∧ Q.map invertedReverse = Q ∧ ∃ f : Curve → ℝ≥0∞, Measurable f ∧
      Q = (H n).withDensity f ∧ ∫⁻ x, f x^2 ∂H n ≤ M' := by
    obtain ⟨hp, he⟩ := hsw n (by omega)
    haveI := hp
    have hmo : ∫⁻ e, ENNReal.ofReal (Real.exp ((2 * |b| + 1)*oo q ρ n e)) ∂weight (wpLaw q ρ 0) (zn q ρ μ n) ≤ M := hMn n _
    let A : Set Curve := sc n ⁻¹' B₁ ∩ sc (-(n : ℝ)) ⁻¹' B₂
    have a₁ : MeasurableSet (sc n ⁻¹' B₁) := (continuous_sc _).measurable hm₁
    have a₂ : MeasurableSet (sc (-(n : ℝ)) ⁻¹' B₂) := (continuous_sc _).measurable hm₂
    have hφ := N24_5.measurable_pathM
    have hpath : H n = (weight (wpLaw q ρ 0) (zn q ρ μ n)).map N24_5.pathM := by
      rw [he]
      exact map_path ((withDensity_absolutelyContinuous _ _).ae_le (wp_ae_good hq hρ.1))
    rw [he]
    refine sym_step hq hρ.1 h hn hM hL ((lintegral_mono fun e => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)).trans hmo)
      (oo_tail (by linarith [abs_nonneg b]) hM hmo) (G := N24_5.pathM ⁻¹' A) (hφ (a₁.inter a₂)) ?_ ?_
    · have := oo_nonneg q ρ n e
      show 2 * |b| * oo q ρ n e ≤ _
      linarith
    · rw [← preimage_compl, ← Measure.map_apply hφ (a₁.inter a₂).compl, ← hpath, compl_inter]
      refine (measure_union_le _ _).trans ?_
      have f₁ := e₁ n
      have f₂ := e₂ n
      rw [Measure.map_apply (continuous_sc _).measurable hm₁.compl] at f₁
      rw [Measure.map_apply (continuous_sc _).measurable hm₂.compl] at f₂
      refine (add_le_add f₁ f₂).trans (le_of_eq ?_)
      rw [ENNReal.div_add_div_same, one_add_one_eq_two, ENNReal.div_eq_div_iff] <;> norm_num
    · intro r r' hr hr' hp hrG
      have hE := Real.exp_pos (-(n : ℝ))
      have hee : Real.exp (n : ℝ)*Real.exp (-(n : ℝ)) = 1 := by rw [← Real.exp_add]; simp
      have hrA : r.path ∈ A := by rw [path_eq_M hr]; exact hrG
      refine hC _ r r' hr hr' hp _ (by positivity) k ?_ ?_
      · refine osc_of_wnd hr (s := n) ?_
        rw [show Real.exp (n : ℝ)*(4*Real.exp (-(n : ℝ))) = 4 by linear_combination 4*hee]
        exact (hk₁ _ hrA.1).mono (le_max_left _ _)
      · refine osc_of_wnd hr (s := -(n : ℝ)) ?_
        rw [show Real.exp (-(n : ℝ))*(4*Real.exp (-(n : ℝ)))⁻¹ = 4⁻¹ by field_simp]
        exact (hk₂ _ hrA.2).mono (le_max_right _ _)
  have all (n : ℕ) : ∃ Q : Measure Curve, (IsProbabilityMeasure Q ∧ Q.map invertedReverse = Q) ∧ (3 ≤ n → ∃ f : Curve → ℝ≥0∞, Measurable f ∧
      Q = (H n).withDensity f ∧ ∫⁻ x, f x^2 ∂H n ≤ M') := by
    by_cases hn : 3 ≤ n
    · obtain ⟨Q, h1, h2, h3⟩ := key n hn
      exact ⟨Q, ⟨h1, h2⟩, fun _ => h3⟩
    · exact ⟨wpTrace q ρ 0, ⟨wpTrace_prob hq hρ.1, h⟩, fun h => absurd h hn⟩
  choose Q hQ hf using all
  refine wpTrace_symm hq hρ.1 hmid hQ ⟨3, M', fun n hn => ?_⟩
  obtain ⟨f, h1, h2, h3⟩ := hf n hn
  exact ⟨f, h1, h2, h3, hM'⟩

end IGBlueprint.Lib.N75_1Fin
