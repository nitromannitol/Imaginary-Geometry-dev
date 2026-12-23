import IGBlueprint.Lib.N24_3FinSeq
import IGBlueprint.Lib.N4_1ChainRefl
import InteractingSLE.Foundations.Topology.SimplyConnected

/-! # Node 24.3: strips, collars and reflection

The covering `E ζ = exp (i ζ)` of the collar of the circle by a strip, reflection of a map of the
upper strip across the real line, and logarithms on convex sets. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real ComplexConjugate

namespace IGBlueprint.Lib.N24_3Fin
open IGBlueprint IGBlueprint.Lib
open InteractingSLE InteractingSLE.ConformalImage

local notation "QH" => QuantumZipper.H

/-- The symmetric strip and its upper half. -/
def T (h : ℝ) : Set ℂ := {z | |z.im| < h}
def S (h : ℝ) : Set ℂ := {z | 0 < z.im ∧ z.im < h}
/-- The collar of the circle. -/
def Col (h : ℝ) : Set ℂ := {w | Real.exp (-h) < ‖w‖ ∧ ‖w‖ < 1}

/-- The covering of the circle. -/
def E (ζ : ℂ) : ℂ := Complex.exp (ζ * Complex.I)

theorem isOpen_T (h : ℝ) : IsOpen (T h) := isOpen_lt (Complex.continuous_im.abs) continuous_const
theorem isOpen_S (h : ℝ) : IsOpen (S h) :=
  (isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_lt Complex.continuous_im continuous_const)
theorem isOpen_Col (h : ℝ) : IsOpen (Col h) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
theorem S_sub_T {h : ℝ} : S h ⊆ T h := fun z hz => by
  show |z.im| < h
  rw [abs_of_pos hz.1]; exact hz.2
theorem ofReal_mem_T {h : ℝ} (h0 : 0 < h) (x : ℝ) : (x : ℂ) ∈ T h := by simp [T,h0]

theorem convex_T (h : ℝ) : Convex ℝ (T h) := by
  have : T h = Complex.im ⁻¹' Ioo (-h) h := by ext z; simp [T,abs_lt]
  rw [this]
  exact (convex_Ioo _ _).is_linear_preimage Complex.imLm.isLinear
theorem convex_S (h : ℝ) : Convex ℝ (S h) := (convex_Ioo 0 h).is_linear_preimage Complex.imLm.isLinear
theorem add_mem_T {h : ℝ} {z : ℂ} (hz : z ∈ T h) (x : ℝ) : z + x ∈ T h := by simpa [T] using hz
theorem add_mem_S {h : ℝ} {z : ℂ} (hz : z ∈ S h) (x : ℝ) : z + x ∈ S h := by simpa [S] using hz

theorem norm_E (ζ : ℂ) : ‖E ζ‖ = Real.exp (-ζ.im) := by simp [E,Complex.norm_exp]
theorem E_ofReal (x : ℝ) : E x = cis x := rfl
theorem E_ne (ζ : ℂ) : E ζ ≠ 0 := Complex.exp_ne_zero _
theorem E_add (a b : ℂ) : E (a+b) = E a * E b := by simp [E,add_mul,Complex.exp_add]
theorem E_turn : E (2*π) = 1 := by simp [E,Complex.exp_two_pi_mul_I]
theorem E_int (n : ℤ) : E (n*(2*π)) = 1 := by
  rw [E,mul_assoc]; exact Complex.exp_int_mul_two_pi_mul_I n
theorem E_mem {h : ℝ} {ζ : ℂ} (hζ : ζ ∈ S h) : E ζ ∈ Col h := by
  refine ⟨?_,?_⟩ <;> rw [norm_E]
  · exact Real.exp_lt_exp.2 (by linarith [hζ.2])
  · exact Real.exp_lt_one_iff.2 (by linarith [hζ.1])
theorem E_diff : Differentiable ℂ E := (differentiable_id.mul_const _).cexp
theorem E_cont : Continuous E := E_diff.continuous
theorem E_deriv (ζ : ℂ) : HasDerivAt E (E ζ * Complex.I) ζ := by
  have h1 := ((hasDerivAt_id ζ).mul_const Complex.I).cexp
  rw [one_mul] at h1
  exact h1
theorem E_eq {u v : ℂ} (he : E u = E v) : ∃ n : ℤ, u = v + n*(2*π) := by
  obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 he
  refine ⟨n,mul_right_cancel₀ Complex.I_ne_zero ?_⟩
  rw [hn]; ring
theorem exists_E {w : ℂ} (hw : w ≠ 0) : ∃ ζ, E ζ = w := by
  refine ⟨-Complex.I*Complex.log w,?_⟩
  rw [E,show -Complex.I*Complex.log w*Complex.I = Complex.log w by
    linear_combination (-Complex.log w)*Complex.I_mul_I]
  exact Complex.exp_log hw
theorem mem_S_of_E {h : ℝ} {ζ : ℂ} (hz : E ζ ∈ Col h) : ζ ∈ S h := by
  obtain ⟨h1,h2⟩ := hz
  rw [norm_E] at h1 h2
  rw [Real.exp_lt_exp] at h1
  rw [Real.exp_lt_one_iff] at h2
  exact ⟨by linarith,by linarith⟩

theorem conj_mem_T {h : ℝ} {z : ℂ} (hz : z ∈ T h) : conj z ∈ T h := by simpa [T] using hz

/-! ### Reflection on the strip -/

theorem strip_reflect {Ξ : ℂ → ℂ} {h : ℝ} (h0 : 0 < h) (h1 : h ≤ 1) (hd : DifferentiableOn ℂ Ξ (S h))
    (hm : ∀ ζ ∈ S h, 0 < (Ξ ζ).im) (hi : ∀ u ∈ S h, ∀ v ∈ S h, ‖u-v‖ < 4 → Ξ u = Ξ v → u = v)
    (him : ∀ x : ℝ, Tendsto (fun w => (Ξ w).im) (𝓝[QH] (x : ℂ)) (𝓝 0)) :
    DifferentiableOn ℂ (reflectMapOut Ξ) (T h) ∧
      (∀ w ∈ T h, reflectMapOut Ξ (conj w) = conj (reflectMapOut Ξ w)) ∧
      (∀ x : ℝ, (reflectMapOut Ξ x).im = 0) ∧
      (∀ x : ℝ, 0 < (deriv (reflectMapOut Ξ) x).re ∧ (deriv (reflectMapOut Ξ) x).im = 0) ∧
      ∀ w ∈ S h, reflectMapOut Ξ w = Ξ w := by
  set G := reflectMapOut Ξ with hG
  have hup : ∀ w, 0 < w.im → G w = Ξ w := fun w hw => reflectMapOut_of_pos Ξ hw
  have hlow : ∀ w, w.im < 0 → G w = conj (Ξ (conj w)) := fun w hw => reflectMapOut_of_neg Ξ hw
  have hsub : ∀ x : ℝ, QH ∩ ball (x : ℂ) h ⊆ S h := fun x w hw => by
    have h2 : ‖w-x‖ < h := by simpa [dist_eq_norm] using hw.2
    have h3 := (Complex.abs_im_le_norm (w-x)).trans_lt h2
    simp only [Complex.sub_im,Complex.ofReal_im,sub_zero] at h3
    exact ⟨hw.1,(le_abs_self _).trans_lt h3⟩
  have hloc : ∀ x : ℝ, ∃ F, Sec5.Aux61TwoS.IsPosReflect Ξ F x h ∧ EqOn G F (ball (x : ℂ) h) := by
    intro x
    obtain ⟨F,hF⟩ := Sec5.Aux61TwoS.exists_isPosReflect h0 (hd.mono (hsub x)) (fun w hw => hm w (hsub x hw))
      (fun u hu v hv huv => hi u (hsub x hu) v (hsub x hv) (by
        have h2 : dist u v < h+h := (dist_triangle_right u v (x : ℂ)).trans_lt (add_lt_add hu.2 hv.2)
        rw [dist_eq_norm] at h2; linarith) huv) fun y _ => him y
    refine ⟨F,hF,fun w hw => ?_⟩
    rcases lt_trichotomy w.im 0 with hw0 | hw0 | hw0
    · have hcw : conj w ∈ ball (x : ℂ) h := QuantumZipper.CA.conj_mem_ball_ofReal hw
      rw [hlow w hw0,← hF.eqOn ⟨show 0 < (conj w).im by simpa using hw0,hcw⟩,hF.conj_eq w hw,Complex.conj_conj]
    · have hwre : ((w.re : ℝ) : ℂ) = w := Complex.ext (by simp) (by simp [hw0])
      have ht := hF.tendsto (y := w.re) (by rwa [hwre])
      rw [hwre] at ht
      have hne : (𝓝[QH] w).NeBot := by
        rw [← hwre]
        exact FiniteEndpoint.neBot_nhdsWithin_H (by simp)
      rw [hG,reflectMapOut_of_eq Ξ hw0]
      exact ht.limUnder_eq
    · rw [hup w hw0,hF.eqOn ⟨hw0,hw⟩]
  have hbase : ∀ x : ℝ, (x : ℂ) ∈ ball (x : ℂ) h := fun x => mem_ball_self h0
  refine ⟨fun w hw => DifferentiableAt.differentiableWithinAt ?_,fun w hw => ?_,fun x => ?_,fun x => ?_,fun w hw => hup w hw.1⟩
  · rcases lt_trichotomy w.im 0 with hw0 | hw0 | hw0
    · have hw' : |w.im| < h := hw
      have hcw : conj w ∈ S h := ⟨by simpa using hw0,by rw [abs_of_neg hw0] at hw'; simpa using hw'⟩
      have h2 : DifferentiableAt ℂ (conj ∘ Ξ ∘ conj) w := by
        have := (hd.differentiableAt ((isOpen_S h).mem_nhds hcw)).conj_conj
        rwa [Complex.conj_conj] at this
      refine h2.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt Complex.continuous_im continuous_const).mem_nhds hw0] with u hu
      exact hlow u hu
    · have hwre : ((w.re : ℝ) : ℂ) = w := Complex.ext (by simp) (by simp [hw0])
      obtain ⟨F,hF,hEq⟩ := hloc w.re
      have hb := hbase w.re
      rw [hwre] at hb hEq
      have hFd := hF.diff
      rw [hwre] at hFd
      exact (hFd.differentiableAt (isOpen_ball.mem_nhds hb)).congr_of_eventuallyEq
        (hEq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hb))
    · have hw' : |w.im| < h := hw
      rw [abs_of_pos hw0] at hw'
      refine (hd.differentiableAt ((isOpen_S h).mem_nhds ⟨hw0,hw'⟩)).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hw0] with u hu
      exact hup u hu
  · rcases lt_trichotomy w.im 0 with hw0 | hw0 | hw0
    · rw [hlow w hw0,hup _ (by simpa using hw0),Complex.conj_conj]
    · obtain ⟨F,hF,hEq⟩ := hloc w.re
      have hwre : ((w.re : ℝ) : ℂ) = w := Complex.ext (by simp) (by simp [hw0])
      have h2 := hF.im_eq_zero (hbase w.re)
      rw [← hEq (hbase w.re),hwre] at h2
      rw [Complex.conj_eq_iff_im.2 hw0,eq_comm]
      exact Complex.conj_eq_iff_im.2 h2
    · rw [hup w hw0,hlow _ (by simpa using hw0),Complex.conj_conj]
  · obtain ⟨F,hF,hEq⟩ := hloc x
    rw [hEq (hbase x)]
    exact hF.im_eq_zero (hbase x)
  · obtain ⟨F,hF,hEq⟩ := hloc x
    rw [(hEq.eventuallyEq_of_mem (isOpen_ball.mem_nhds (hbase x))).deriv_eq]
    exact ⟨(hF.deriv_pos (hbase x)).2,(hF.deriv_pos (hbase x)).1⟩

theorem log_on_convex {O : Set ℂ} (hO : IsOpen O) (hc : Convex ℝ O) (hne : O.Nonempty) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f O) (hf0 : ∀ z ∈ O, f z ≠ 0) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g O ∧ ∀ z ∈ O, Complex.exp (g z) = f z :=
  have := hc.contractibleSpace hne
  exists_differentiableOn_exp_eq_of_isSimplyConnected hO (inferInstanceAs (SimplyConnectedSpace O)) hf hf0

end IGBlueprint.Lib.N24_3Fin
