import IGBlueprint.Lib.N24_3FinStrip

/-! # Node 24.3: the lift of a collar map to the strip

A holomorphic injective map `L` of a collar `exp (-h) < |w| < 1` into the disk, with `|L| → 1` at
the circle, lifts through `ζ ↦ exp (i ζ)` to a map `G` of the strip `|Im ζ| < h`, real and
increasing on the real line. The integer in the lift is fixed by a continuous argument `κ` of
`(L w / w)² / L' w`. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real ComplexConjugate

namespace IGBlueprint.Lib.N24_3Fin
open IGBlueprint IGBlueprint.Lib
open InteractingSLE InteractingSLE.ConformalImage

local notation "QH" => QuantumZipper.H

/-! ### The lift -/

/-- A map of the collar into the disk, continuous modulus one at the circle, with a continuous
argument `κ` of `(L w / w)² / L' w`. -/
structure CollarMap (L : ℂ → ℂ) (κ : ℂ → ℝ) (h : ℝ) : Prop where
  pos : 0 < h
  le : h ≤ 1
  diff : DifferentiableOn ℂ L (Col h)
  maps : ∀ w ∈ Col h, 0 < ‖L w‖ ∧ ‖L w‖ < 1
  inj : InjOn L (Col h)
  lim : ∀ w₀ : ℂ, ‖w₀‖ = 1 → Tendsto (fun w => ‖L w‖) (𝓝[ball 0 1] w₀) (𝓝 1)
  kc : ContinuousOn κ (Col h)
  rel : ∀ w ∈ Col h, ∃ r : ℝ, 0 < r ∧ L w^2 = r * E (κ w) * w^2 * deriv L w

structure StripLift (L : ℂ → ℂ) (κ : ℂ → ℝ) (h : ℝ) (G : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ G (T h)
  symm : ∀ w ∈ T h, G (conj w) = conj (G w)
  real : ∀ x : ℝ, (G x).im = 0
  dpos : ∀ x : ℝ, 0 < (deriv G x).re ∧ (deriv G x).im = 0
  upper : ∀ ζ ∈ S h, 0 < (G ζ).im
  exp : ∀ ζ ∈ S h, E (G ζ) = L (E ζ)
  per : ∀ ζ ∈ T h, G (ζ+2*π) = G ζ + 2*π
  branch : ∃ A : ℂ → ℂ, DifferentiableOn ℂ A (T h) ∧ (∀ ζ ∈ T h, Complex.exp (A ζ) = deriv G ζ) ∧
    (∀ x : ℝ, (A x).im = 0) ∧ ∀ ζ ∈ S h, κ (E ζ) = (G ζ - ζ).re - (A ζ).im

/-- The relation of the derivative of the lift with the derivative of the collar map. -/
theorem lift_deriv {L G : ℂ → ℂ} {h : ℝ} (hL : DifferentiableOn ℂ L (Col h)) (hG : DifferentiableOn ℂ G (S h))
    (he : ∀ ζ ∈ S h, E (G ζ) = L (E ζ)) {ζ : ℂ} (hζ : ζ ∈ S h) :
    L (E ζ) * deriv G ζ = deriv L (E ζ) * E ζ := by
  have h1 : HasDerivAt (fun z => E (G z)) (E (G ζ) * Complex.I * deriv G ζ) ζ :=
    (E_deriv (G ζ)).comp ζ (hG.differentiableAt ((isOpen_S h).mem_nhds hζ)).hasDerivAt
  have h2 : HasDerivAt (fun z => L (E z)) (deriv L (E ζ) * (E ζ * Complex.I)) ζ :=
    ((hL.differentiableAt ((isOpen_Col h).mem_nhds (E_mem hζ))).hasDerivAt).comp ζ (E_deriv ζ)
  have h3 := h1.unique (h2.congr_of_eventuallyEq (eventuallyEq_of_mem ((isOpen_S h).mem_nhds hζ) he))
  rw [he ζ hζ] at h3
  exact mul_right_cancel₀ Complex.I_ne_zero (by linear_combination h3)

theorem S_nonempty {h : ℝ} (h0 : 0 < h) : (S h).Nonempty :=
  ⟨(h/2 : ℝ)*Complex.I,by constructor <;> simp <;> linarith⟩

theorem T_nonempty {h : ℝ} (h0 : 0 < h) : (T h).Nonempty := ⟨0,by simp [T,h0]⟩

theorem E_real_eq {r : ℝ} (hr : 0 < r) {a b : ℝ} (hab : (r : ℂ) * E a = E b) : E a = E b := by
  have h1 := congrArg norm hab
  rw [norm_mul,norm_E,norm_E,Complex.ofReal_im,Complex.ofReal_im,Complex.norm_real,Real.norm_of_nonneg hr.le] at h1
  have h2 : r = 1 := by simpa using h1
  rw [h2] at hab
  simpa using hab

theorem CollarMap.exists_lift {L : ℂ → ℂ} {κ : ℂ → ℝ} {h : ℝ} (c : CollarMap L κ h) :
    ∃ G, StripLift L κ h G := by
  have h0 := c.pos
  have hmapsE : MapsTo E (S h) (Col h) := fun ζ hζ => E_mem hζ
  obtain ⟨g,hgd,hge⟩ := log_on_convex (isOpen_S h) (convex_S h) (S_nonempty h0)
    (c.diff.comp E_diff.differentiableOn hmapsE) (fun ζ hζ => norm_pos_iff.1 (c.maps _ (E_mem hζ)).1)
  let Ξ : ℂ → ℂ := fun ζ => -Complex.I * g ζ
  have hΞd : DifferentiableOn ℂ Ξ (S h) := hgd.const_mul _
  have hΞe : ∀ ζ ∈ S h, E (Ξ ζ) = L (E ζ) := fun ζ hζ => by
    rw [E,show Ξ ζ * Complex.I = g ζ by
      show -Complex.I * g ζ * Complex.I = _
      linear_combination (-g ζ)*Complex.I_mul_I]
    exact hge ζ hζ
  have hΞim : ∀ ζ ∈ S h, (Ξ ζ).im = -Real.log ‖L (E ζ)‖ := fun ζ hζ => by
    rw [← hΞe ζ hζ,norm_E,Real.log_exp,neg_neg]
  have hup : ∀ ζ ∈ S h, 0 < (Ξ ζ).im := fun ζ hζ => by
    rw [hΞim ζ hζ,neg_pos]
    exact Real.log_neg (c.maps _ (E_mem hζ)).1 (c.maps _ (E_mem hζ)).2
  have hnear : ∀ x : ℝ, S h ∈ 𝓝[QH] (x : ℂ) := fun x => by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds ((isOpen_T h).mem_nhds (ofReal_mem_T h0 x))]
      with ζ hζ hζ'
    have hpos : 0 < ζ.im := hζ
    have hlt : |ζ.im| < h := hζ'
    exact ⟨hpos,by rwa [abs_of_pos hpos] at hlt⟩
  have hlim : ∀ x : ℝ, Tendsto (fun ζ => (Ξ ζ).im) (𝓝[QH] (x : ℂ)) (𝓝 0) := fun x => by
    have h1 : Tendsto E (𝓝[QH] (x : ℂ)) (𝓝[ball 0 1] (E x)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨E_cont.continuousAt.mono_left nhdsWithin_le_nhds,?_⟩
      filter_upwards [hnear x] with ζ hζ using mem_ball_zero_iff.2 (E_mem hζ).2
    have h2 := (Real.continuousAt_log one_ne_zero).tendsto.comp ((c.lim (E x) (by simp [norm_E])).comp h1)
    have h3 := h2.neg
    rw [Real.log_one,neg_zero] at h3
    refine h3.congr' ?_
    filter_upwards [hnear x] with ζ hζ
    exact (hΞim ζ hζ).symm
  have hinj : ∀ u ∈ S h, ∀ v ∈ S h, ‖u-v‖ < 4 → Ξ u = Ξ v → u = v := fun u hu v hv hlt he => by
    have h1 := c.inj (E_mem hu) (E_mem hv) (by rw [← hΞe u hu,← hΞe v hv,he])
    obtain ⟨n,hn⟩ := E_eq h1
    rw [hn,add_sub_cancel_left] at hlt
    have h2 : ‖(n : ℂ)*(2*π)‖ = |(n : ℝ)| * (2*π) := by
      rw [norm_mul]; simp [abs_of_pos Real.pi_pos]
    rw [h2] at hlt
    have h3 : n = 0 := by
      by_contra hn0
      have h4 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
      nlinarith [Real.pi_gt_three]
    rw [hn,h3]; simp
  obtain ⟨hGd,hGs,hGr,hGp,hGe⟩ := strip_reflect h0 c.le hΞd hup hinj hlim
  set G₀ := reflectMapOut Ξ
  have hG₀e : ∀ ζ ∈ S h, E (G₀ ζ) = L (E ζ) := fun ζ hζ => by rw [hGe ζ hζ,hΞe ζ hζ]
  -- the derivative does not vanish
  have hLd : ∀ ζ ∈ S h, deriv L (E ζ) ≠ 0 := fun ζ hζ =>
    QuantumZipper.CA.deriv_ne_zero_of_injOn (isOpen_Col h) c.diff c.inj (E_mem hζ)
  have hrel : ∀ ζ ∈ S h, L (E ζ) * deriv G₀ ζ = deriv L (E ζ) * E ζ := fun ζ hζ =>
    lift_deriv c.diff (hGd.mono S_sub_T) hG₀e hζ
  have hGne : ∀ ζ ∈ T h, deriv G₀ ζ ≠ 0 := by
    intro ζ hζ
    have hS : ∀ ζ ∈ S h, deriv G₀ ζ ≠ 0 := fun ζ hζ hz => by
      have := hrel ζ hζ
      rw [hz,mul_zero] at this
      exact mul_ne_zero (hLd ζ hζ) (E_ne _) this.symm
    have hlt : |ζ.im| < h := hζ
    rcases lt_trichotomy ζ.im 0 with hz | hz | hz
    · have hcS : conj ζ ∈ S h := ⟨by simpa using hz,by rw [abs_of_neg hz] at hlt; simpa using hlt⟩
      have h1 : HasDerivAt G₀ (conj (deriv G₀ (conj ζ))) ζ := by
        have h2 := (hGd.differentiableAt ((isOpen_T h).mem_nhds (S_sub_T hcS))).hasDerivAt.conj_conj
        rw [Complex.conj_conj] at h2
        refine h2.congr_of_eventuallyEq (eventuallyEq_of_mem ((isOpen_T h).mem_nhds hζ) fun w hw => ?_)
        show G₀ w = conj (G₀ (conj w))
        rw [hGs w hw,Complex.conj_conj]
      rw [h1.deriv]
      exact (map_ne_zero _).2 (hS _ hcS)
    · have hre : ((ζ.re : ℝ) : ℂ) = ζ := Complex.ext (by simp) (by simp [hz])
      have h2 := (hGp ζ.re).1
      rw [hre] at h2
      intro h3
      rw [h3] at h2
      simp at h2
    · exact hS ζ ⟨hz,by rwa [abs_of_pos hz] at hlt⟩
  obtain ⟨A₀,hA₀d,hA₀e⟩ := log_on_convex (isOpen_T h) (convex_T h) (T_nonempty h0)
    (hGd.deriv (isOpen_T h)) hGne
  -- normalize the logarithm at zero
  set r₀ := (deriv G₀ 0).re
  have hr₀ : 0 < r₀ := by simpa using (hGp 0).1
  have hd0 : deriv G₀ 0 = (r₀ : ℂ) := Complex.ext (by simp [r₀]) (by simpa using (hGp 0).2)
  let A : ℂ → ℂ := fun ζ => A₀ ζ - A₀ 0 + Real.log r₀
  have hAd : DifferentiableOn ℂ A (T h) := (hA₀d.sub_const _).add_const _
  have h0T : (0 : ℂ) ∈ T h := by simp [T,h0]
  have hAe : ∀ ζ ∈ T h, Complex.exp (A ζ) = deriv G₀ ζ := fun ζ hζ => by
    show Complex.exp (A₀ ζ - A₀ 0 + Real.log r₀) = _
    rw [Complex.exp_add,Complex.exp_sub,hA₀e ζ hζ,hA₀e 0 h0T,hd0,← Complex.ofReal_exp,Real.exp_log hr₀]
    exact div_mul_cancel₀ _ (Complex.ofReal_ne_zero.2 hr₀.ne')
  have hAr : ∀ x : ℝ, (A x).im = 0 := by
    have hc : Continuous fun x : ℝ => A x := continuous_iff_continuousAt.2 fun x =>
      ((hAd.differentiableAt ((isOpen_T h).mem_nhds (ofReal_mem_T h0 x))).continuousAt).comp
        Complex.continuous_ofReal.continuousAt
    have hc2 : Continuous fun x : ℝ => ((Real.log (deriv G₀ x).re : ℝ) : ℂ) := by
      refine Complex.continuous_ofReal.comp (Continuous.log ?_ fun x => (hGp x).1.ne')
      exact Complex.continuous_re.comp (continuous_iff_continuousAt.2 fun x =>
        (((hGd.deriv (isOpen_T h)).differentiableAt ((isOpen_T h).mem_nhds (ofReal_mem_T h0 x))).continuousAt).comp
          Complex.continuous_ofReal.continuousAt)
    have h1 := eqOn_of_exp (S := (univ : Set ℝ)) isPreconnected_univ hc.continuousOn hc2.continuousOn (fun x _ => by
      rw [hAe x (ofReal_mem_T h0 x),← Complex.ofReal_exp,Real.exp_log (hGp x).1]
      exact Complex.ext (by simp) (by simpa using (hGp x).2)) (mem_univ 0) (by
        show A₀ (0 : ℝ) - A₀ 0 + Real.log r₀ = _
        simp [r₀])
    intro x
    have := h1 (mem_univ x)
    simp only at this
    rw [this,Complex.ofReal_im]
  -- compare with the given argument
  have hkey : ∀ ζ ∈ S h, E ((κ (E ζ) : ℝ) : ℂ) = E (((G₀ ζ - ζ).re - (A ζ).im : ℝ) : ℂ) := by
    intro ζ hζ
    obtain ⟨r,hr,hre⟩ := c.rel _ (E_mem hζ)
    have h1 := hrel ζ hζ
    have hLne : L (E ζ) ≠ 0 := norm_pos_iff.1 (c.maps _ (E_mem hζ)).1
    have hEne := E_ne ζ
    -- L/E = r e^{iκ} G'
    have h2 : L (E ζ) = r * E (κ (E ζ)) * E ζ * deriv G₀ ζ := by
      have h3 : L (E ζ)*(L (E ζ)) = (r * E (κ (E ζ)) * E ζ * deriv G₀ ζ) * L (E ζ) := by
        linear_combination hre + (-(r * E (κ (E ζ)) * E ζ))*h1
      exact mul_right_cancel₀ hLne h3
    rw [← hG₀e ζ hζ,← hAe ζ (S_sub_T hζ)] at h2
    have h4 : G₀ ζ = ((G₀ ζ - ζ).re : ℝ) + ((G₀ ζ - ζ).im : ℝ)*Complex.I + ζ := by
      rw [Complex.re_add_im]; ring
    have h5 : A ζ = ((A ζ).re : ℝ) + ((A ζ).im : ℝ)*Complex.I := (Complex.re_add_im _).symm
    have h6 : Complex.exp (A ζ) = Real.exp (A ζ).re * E ((A ζ).im : ℝ) := by
      conv_lhs => rw [h5]
      rw [Complex.exp_add,Complex.ofReal_exp]; rfl
    have h7 : E (((G₀ ζ - ζ).im : ℝ)*Complex.I) = Real.exp (-(G₀ ζ - ζ).im) := by
      rw [E,mul_assoc,Complex.I_mul_I,Complex.ofReal_exp]; congr 1; push_cast; ring
    have h8 : E (G₀ ζ) = E ((G₀ ζ - ζ).re : ℝ) * Real.exp (-(G₀ ζ - ζ).im) * E ζ := by
      conv_lhs => rw [h4]
      rw [E_add,E_add,h7]
    rw [h6,h8] at h2
    have h9 : E ((G₀ ζ - ζ).re : ℝ) * Real.exp (-(G₀ ζ - ζ).im) =
        r * E (κ (E ζ)) * (Real.exp (A ζ).re * E ((A ζ).im : ℝ)) :=
      mul_right_cancel₀ hEne (by linear_combination h2)
    have h10 : E (((G₀ ζ - ζ).re - (A ζ).im : ℝ) : ℂ) * E ((A ζ).im : ℝ) = E ((G₀ ζ - ζ).re : ℝ) := by
      rw [← E_add]; congr 1; push_cast; ring
    refine E_real_eq (r := r*Real.exp (A ζ).re*Real.exp ((G₀ ζ - ζ).im)) (by positivity) ?_
    have h11 : (Real.exp (-(G₀ ζ - ζ).im) : ℂ) * (Real.exp ((G₀ ζ - ζ).im) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul,← Real.exp_add]; simp
    refine mul_right_cancel₀ (E_ne ((A ζ).im : ℝ)) ?_
    push_cast
    push_cast at h9 h10 h11
    linear_combination (-(Complex.exp ((G₀ ζ - ζ).im)))*h9 - h10 + (E ((G₀ ζ - ζ).re : ℝ))*h11
  have hcG : ContinuousOn G₀ (S h) := (hGd.mono S_sub_T).continuousOn
  have hcA : ContinuousOn A (S h) := (hAd.mono S_sub_T).continuousOn
  have hcκ : ContinuousOn (fun ζ => κ (E ζ)) (S h) := c.kc.comp E_cont.continuousOn hmapsE
  -- one integer on the whole strip
  obtain ⟨ζ₀,hζ₀⟩ := S_nonempty h0
  obtain ⟨n,hn⟩ := E_eq (hkey ζ₀ hζ₀)
  have hconst : ∀ ζ ∈ S h, κ (E ζ) = (G₀ ζ - ζ).re - (A ζ).im + n*(2*π) := by
    have hc1 : ContinuousOn (fun ζ => ((κ (E ζ) : ℝ) : ℂ) * Complex.I) (S h) :=
      (Complex.continuous_ofReal.comp_continuousOn hcκ).mul continuousOn_const
    have hc2 : ContinuousOn (fun ζ => (((G₀ ζ - ζ).re - (A ζ).im + n*(2*π) : ℝ) : ℂ) * Complex.I) (S h) :=
      (Complex.continuous_ofReal.comp_continuousOn (((Complex.continuous_re.comp_continuousOn
        (hcG.sub continuousOn_id)).sub (Complex.continuous_im.comp_continuousOn hcA)).add
          continuousOn_const)).mul continuousOn_const
    have h1 := eqOn_of_exp (convex_S h).isPreconnected hc1 hc2 (fun ζ hζ => by
      have h2 := hkey ζ hζ
      have h3 : E ((((G₀ ζ - ζ).re - (A ζ).im + n*(2*π) : ℝ)) : ℂ) = E (((G₀ ζ - ζ).re - (A ζ).im : ℝ) : ℂ) := by
        have h4 : ((((G₀ ζ - ζ).re - (A ζ).im + n*(2*π) : ℝ)) : ℂ) =
          (((G₀ ζ - ζ).re - (A ζ).im : ℝ) : ℂ) + n*(2*π) := by push_cast; ring
        rw [h4,E_add,E_int,mul_one]
      exact h2.trans h3.symm) hζ₀ (by simp only [hn]; push_cast; ring)
    intro ζ hζ
    exact Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero (h1 hζ))
  -- one turn
  obtain ⟨m,hm⟩ := E_eq (show E (G₀ (ζ₀+2*π)) = E (G₀ ζ₀) by
    have h2 : ζ₀+2*π ∈ S h := by simpa using add_mem_S hζ₀ (2*π)
    rw [hG₀e _ h2,hG₀e _ hζ₀,E_add,E_turn,mul_one])
  have hshift : ∀ {O : ℝ → Set ℂ}, (∀ {z : ℂ}, z ∈ O h → ∀ x : ℝ, z+x ∈ O h) → MapsTo (fun ζ : ℂ => ζ+2*π) (O h) (O h) :=
    fun ha z hz => by simpa using ha hz (2*π)
  have hsS := hshift (O := S) add_mem_S
  have hsT := hshift (O := T) add_mem_T
  have hdadd : Differentiable ℂ fun ζ : ℂ => ζ+2*π := differentiable_id.add_const _
  have hperS : EqOn (fun ζ => G₀ (ζ+2*π)) (fun ζ => G₀ ζ + m*(2*π)) (S h) := by
    have h1 := eqOn_of_exp (a := fun ζ => G₀ (ζ+2*π) * Complex.I) (b := fun ζ => (G₀ ζ + m*(2*π)) * Complex.I)
      (convex_S h).isPreconnected ((hcG.comp hdadd.continuous.continuousOn hsS).mul continuousOn_const)
      ((hcG.add continuousOn_const).mul continuousOn_const) (fun ζ hζ => by
        have h2 : E (G₀ (ζ+2*π)) = E (G₀ ζ + m*(2*π)) := by
          rw [hG₀e _ (hsS hζ),E_add,E_turn,mul_one,E_add,E_int,mul_one,hG₀e ζ hζ]
        exact h2) hζ₀ (by simp only [hm])
    exact fun ζ hζ => mul_right_cancel₀ Complex.I_ne_zero (h1 hζ)
  have hperT : EqOn (fun ζ => G₀ (ζ+2*π)) (fun ζ => G₀ ζ + m*(2*π)) (T h) := by
    refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
      ((hGd.comp hdadd.differentiableOn hsT).analyticOnNhd (isOpen_T h))
      ((hGd.add_const _).analyticOnNhd (isOpen_T h)) (convex_T h).isPreconnected (S_sub_T hζ₀)
      (eventuallyEq_of_mem ((isOpen_S h).mem_nhds hζ₀) hperS)
  have hdper : ∀ ζ ∈ T h, deriv G₀ (ζ+2*π) = deriv G₀ ζ := fun ζ hζ => by
    have h1 := (eventuallyEq_of_mem ((isOpen_T h).mem_nhds hζ) hperT).deriv_eq
    rwa [deriv_comp_add_const,deriv_add_const] at h1
  have hAper : ∀ ζ ∈ T h, A (ζ+2*π) = A ζ := by
    refine eqOn_of_exp (a := fun ζ => A (ζ+2*π)) (convex_T h).isPreconnected
      (hAd.continuousOn.comp hdadd.continuous.continuousOn hsT) hAd.continuousOn
      (fun ζ hζ => by rw [hAe _ (hsT hζ),hAe _ hζ,hdper _ hζ]) h0T ?_
    have h1 : Complex.exp (A (0+2*π)) = Complex.exp (A 0) := by rw [hAe _ (hsT h0T),hAe _ h0T,hdper _ h0T]
    have h2 : (A (0+2*π)).im = 0 := by have := hAr (2*π); simpa using this
    have h3 : (A 0).im = 0 := by have := hAr 0; simpa using this
    have h4 := congrArg norm h1
    rw [Complex.norm_exp,Complex.norm_exp,Real.exp_eq_exp] at h4
    exact Complex.ext h4 (h2.trans h3.symm)
  have hm1 : m = 1 := by
    have h1 := hconst _ hζ₀
    have h2 := hconst _ (hsS hζ₀)
    simp only [E_add,E_turn,mul_one] at h2
    rw [h1,hAper _ (S_sub_T hζ₀),hm] at h2
    have h3 : ((G₀ ζ₀ + m*(2*π) - (ζ₀+2*π) : ℂ)).re = (G₀ ζ₀ - ζ₀).re + m*(2*π) - 2*π := by
      simp; ring
    rw [h3] at h2
    have h4 : ((m : ℝ)-1)*(2*π) = 0 := by linarith
    have h5 : (m : ℝ)-1 = 0 := (mul_eq_zero.1 h4).resolve_right (by positivity)
    exact_mod_cast sub_eq_zero.1 h5
  refine ⟨fun ζ => G₀ ζ + n*(2*π),hGd.add_const _,fun w hw => ?_,fun x => ?_,fun x => ?_,fun ζ hζ => ?_,
    fun ζ hζ => ?_,fun ζ hζ => ?_,A,hAd,fun ζ hζ => ?_,hAr,fun ζ hζ => ?_⟩
  · show G₀ (conj w) + _ = conj (G₀ w + _)
    rw [hGs w hw,map_add]
    congr 1
    rw [show (n : ℂ)*(2*π) = ((n*(2*π) : ℝ) : ℂ) by push_cast; ring,Complex.conj_ofReal]
  · simp [hGr x]
  · rw [deriv_add_const]; exact hGp x
  · have := hup ζ hζ
    rw [← hGe ζ hζ] at this
    simpa using this
  · show E (G₀ ζ + n*(2*π)) = _
    rw [E_add,E_int,mul_one,hG₀e ζ hζ]
  · have := hperT hζ
    simp only at this
    show G₀ (ζ+2*π) + _ = _
    rw [this,hm1]; push_cast; ring
  · rw [deriv_add_const]; exact hAe ζ hζ
  · rw [hconst ζ hζ]
    have : (G₀ ζ + n*(2*π) - ζ : ℂ).re = (G₀ ζ - ζ).re + n*(2*π) := by simp; ring
    rw [this]; ring


end IGBlueprint.Lib.N24_3Fin
