import IGBlueprint.Lib.N29_7FinStep
import IGBlueprint.Lib.N29_5FinLog
import IGBlueprint.Lib.N27_3FinArg
import IGBlueprint.Lib.N29_1Secants

/-! The argument of the secants of the cover map, normalized at the upper end. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N29_7Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_6Fin

variable {e : PlaneRay}

/-- Two continuous arguments of one function differ by a fixed number of turns. -/
theorem arg_const {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsPreconnected S) {x y : X → ℝ}
    (hx : ContinuousOn x S) (hy : ContinuousOn y S) {z : X → ℂ} (h1 : ∀ u ∈ S, ArgOf (x u) (z u))
    (h2 : ∀ u ∈ S, ArgOf (y u) (z u)) : ∃ j : ℤ, ∀ u ∈ S, x u = y u + j * (2 * π) := by
  rcases S.eq_empty_or_nonempty with h | ⟨u₀, h0⟩
  · exact ⟨0, by simp [h]⟩
  obtain ⟨j, hj⟩ := N27_3Fin.argOf_diff (h1 u₀ h0) (h2 u₀ h0)
  refine ⟨j, fun u hu => ?_⟩
  have hc : ContinuousOn (fun u => ((x u - y u : ℝ) : ℂ) * I) S :=
    (Complex.continuous_ofReal.comp_continuousOn (hx.sub hy)).mul continuousOn_const
  have he : ∀ u ∈ S, cexp (((x u - y u : ℝ) : ℂ) * I) = 1 := by
    intro u hu
    obtain ⟨k, hk⟩ := N27_3Fin.argOf_diff (h1 u hu) (h2 u hu)
    rw [hk, fullTurn, Complex.exp_eq_one_iff]
    exact ⟨k, by push_cast; ring⟩
  have h3 := N29_5Fin.const_of_exp_one hS hc he hu h0
  have h4 : x u - y u = x u₀ - y u₀ := by
    have := mul_right_cancel₀ Complex.I_ne_zero h3
    exact_mod_cast this
  unfold fullTurn at hj
  linarith

theorem eq_of_near_turn {x y : ℝ} {j : ℤ} (h : x = y + j * (2 * π)) (hd : |x - y| < 2 * π) : x = y := by
  have hpi := Real.pi_pos
  have h1 : |(j : ℝ)| < 1 := by
    have h2 : x - y = j * (2 * π) := by linarith
    rw [h2, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at hd
    by_contra hc
    nlinarith [not_lt.1 hc]
  have h2 : j = 0 := by
    have : |j| < 1 := by exact_mod_cast h1
    exact Int.abs_lt_one_iff.1 this
  rw [h, h2]; simp

theorem argOf_principal {z : ℂ} (hz : z ≠ 0) : ArgOf z.arg z := N27_3Fin.argOf_arg hz

/-- A continuous argument of a function which stays near `-I`. -/
theorem near_down {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsPreconnected S) {x : X → ℝ}
    (hx : ContinuousOn x S) {z : X → ℂ} (hz : ContinuousOn z S) (h1 : ∀ u ∈ S, ArgOf (x u) (z u))
    (hn : ∀ u ∈ S, ‖z u + I‖ ≤ 1 / 2) :
    ∃ j : ℤ, ∀ u ∈ S, |x u - (-(π / 2) + j * (2 * π))| < π / 2 := by
  have hre : ∀ u ∈ S, 0 < (I * z u).re := by
    intro u hu
    have h2 : I * z u = 1 + I * (z u + I) := by linear_combination (-1 : ℂ) * Complex.I_sq
    have h3 : |(I * (z u + I)).re| ≤ 1 / 2 := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, Complex.norm_I, one_mul]; exact hn u hu
    rw [h2, Complex.add_re, Complex.one_re]
    linarith [(abs_le.1 h3).1]
  have hy : ContinuousOn (fun u => (I * z u).arg - π / 2) S := by
    refine ContinuousOn.sub (fun u hu => ?_) continuousOn_const
    have hw : ContinuousWithinAt (fun u => I * z u) S u := continuousWithinAt_const.mul (hz u hu)
    exact Filter.Tendsto.comp (Complex.continuousAt_arg (Or.inl (hre u hu))) hw
  obtain ⟨j, hj⟩ := arg_const hS hx hy h1 (fun u hu => by
    have h0 : I * z u ≠ 0 := fun h => by have := hre u hu; rw [h] at this; simp at this
    have h2 := N27_3Fin.argOf_mul (argOf_principal (z := -I) (by simp)) (argOf_principal h0)
    rw [Complex.arg_neg_I] at h2
    have h3 : -I * (I * z u) = z u := by linear_combination (-z u) * Complex.I_sq
    rw [h3] at h2
    rwa [show (I * z u).arg - π / 2 = -(π / 2) + (I * z u).arg by ring])
  refine ⟨j, fun u hu => ?_⟩
  rw [hj u hu]
  have h4 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (hre u hu))
  convert h4 using 2
  ring

/-- Pairs at which the secant of the cover map has a direction. -/
def Tp (e : PlaneRay) (s : ℝ) : Set (ℂ × ℂ) :=
  {p | p ∈ H ×ˢ H ∨ (Vis e s p.1 ∧ Vis e s p.2 ∧ Psi e s p.1 ≠ Psi e s p.2)}

structure IsLam (e : PlaneRay) (s : ℝ) (Λ : ℂ × ℂ → ℝ) : Prop where
  cont : ContinuousOn Λ (Tp e s)
  arg : ∀ p ∈ Tp e s, ArgOf (Λ p) (dslope (Psi e s) p.1 p.2)
  norm : ∀ u, Vis e s u → ∃ R, ∀ v : ℂ, R ≤ v.im → |Λ (u, v) - -(π / 2)| < π / 2

theorem convex_H : Convex ℝ H := convex_halfSpace_im_gt 0
theorem H_nonempty : H.Nonempty := ⟨I, by change 0 < I.im; simp⟩
theorem H_open : IsOpen H := isOpen_lt continuous_const Complex.continuous_im

theorem H_mem_closure {y : ℂ} (hy : 0 ≤ y.im) : y ∈ closure H := by
  have h1 : closure H = {z : ℂ | 0 ≤ z.im} := Complex.closure_setOfPred_lt_im 0
  rw [h1]; exact hy

theorem Tp_closure (e : PlaneRay) (s : ℝ) : Tp e s ⊆ closure (H ×ˢ H) := by
  rintro p (hp | hp)
  · exact subset_closure hp
  · rw [closure_prod_eq]; exact ⟨H_mem_closure hp.1.1, H_mem_closure hp.2.1.1⟩

theorem Tp_sub (e : PlaneRay) (s : ℝ) : Tp e s ⊆ {z : ℂ | 0 ≤ z.im} ×ˢ {z : ℂ | 0 ≤ z.im} := by
  rintro p (hp | hp)
  · exact ⟨le_of_lt (show 0 < p.1.im from hp.1), le_of_lt (show 0 < p.2.im from hp.2)⟩
  · exact ⟨hp.1.1, hp.2.1.1⟩

theorem Tp_ne {s : ℝ} (hg : e.generated) {p : ℂ × ℂ} (hp : p ∈ Tp e s) (h : p.1 ≠ p.2) :
    Psi e s p.1 ≠ Psi e s p.2 := by
  rcases hp with hp | hp
  · exact fun he => h (Psi_inj hg s hp.1 hp.2 he)
  · exact hp.2.2

theorem Tp_vis {s : ℝ} (hg : e.generated) {p : ℂ × ℂ} (hp : p ∈ Tp e s) : Vis e s p.1 ∧ Vis e s p.2 := by
  rcases hp with hp | hp
  · exact ⟨vis_of_pos hg s hp.1, vis_of_pos hg s hp.2⟩
  · exact ⟨hp.1, hp.2.1⟩

theorem ds_ne {s : ℝ} (hg : e.generated) {p : ℂ × ℂ} (hp : p ∈ Tp e s) :
    dslope (Psi e s) p.1 p.2 ≠ 0 := by
  by_cases h : p.1 = p.2
  · rcases hp with hp | hp
    · exact N29_5Fin.dslope_ne_zero H_open (Psi_diff hg s) (Psi_inj hg s) hp.1 hp.2
    · exact absurd (congrArg _ h) hp.2.2
  · rw [dslope_of_ne _ (Ne.symm h), slope_def_field]
    exact div_ne_zero (sub_ne_zero.2 (Tp_ne hg hp h).symm) (sub_ne_zero.2 (Ne.symm h))

theorem ds_cont {s : ℝ} (hg : e.generated) :
    ContinuousOn (fun p : ℂ × ℂ => dslope (Psi e s) p.1 p.2) (Tp e s) := by
  intro p hp
  by_cases hH : p ∈ H ×ˢ H
  · exact ((N29_5Fin.continuousOn_dslope H_open (Psi_diff hg s)).continuousAt
      ((H_open.prod H_open).mem_nhds hH)).continuousWithinAt
  · have h := hp.resolve_left hH
    have hne : p.1 ≠ p.2 := fun he => h.2.2 (congrArg _ he)
    have hN : ∀ᶠ q : ℂ × ℂ in 𝓝 p, q.1 ≠ q.2 :=
      (isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hne
    have h1 : ContinuousWithinAt (fun q : ℂ × ℂ => Psi e s q.1) (Tp e s) p :=
      (Psi_cont hg h.1).comp continuous_fst.continuousWithinAt fun q hq => (Tp_sub e s hq).1
    have h2 : ContinuousWithinAt (fun q : ℂ × ℂ => Psi e s q.2) (Tp e s) p :=
      (Psi_cont hg h.2.1).comp continuous_snd.continuousWithinAt fun q hq => (Tp_sub e s hq).2
    have h3 := (h2.sub h1).div (continuous_snd.sub continuous_fst).continuousWithinAt (sub_ne_zero.2 hne.symm)
    refine h3.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [nhdsWithin_le_nhds hN] with q hq
      rw [dslope_of_ne _ (Ne.symm hq), slope_def_field]
      rfl
    · rw [dslope_of_ne _ (Ne.symm hne), slope_def_field]
      rfl

/-- Secants from a compact set to far upper points point almost downwards. -/
theorem ds_far {s : ℝ} (hg : e.generated) {K : Set ℂ} (hK : IsCompact K) (hv : ∀ u ∈ K, Vis e s u) :
    ∃ R, ∀ u ∈ K, ∀ v : ℂ, R ≤ v.im → 0 < v.im ∧ (u, v) ∈ Tp e s ∧ ‖dslope (Psi e s) u v + I‖ ≤ 1 / 2 := by
  obtain ⟨R₀, hR0, hR⟩ := Psi_infty hg s one_pos
  have hc : ContinuousOn (fun u => Psi e s u - (s - I * u)) K := fun u hu =>
    ((Psi_cont hg (hv u hu)).mono fun w hw => (hv w hw).1).sub (by fun_prop)
  have hc' : ContinuousOn (Psi e s) K := fun u hu => (Psi_cont hg (hv u hu)).mono fun w hw => (hv w hw).1
  obtain ⟨M, hM⟩ := (hK.image_of_continuousOn hc).isBounded.exists_norm_le
  obtain ⟨M₁, hM1⟩ := hK.isBounded.exists_norm_le
  obtain ⟨M₂, hM2⟩ := (hK.image_of_continuousOn hc').isBounded.exists_norm_le
  refine ⟨R₀ + |M₁| + 2 * (|M| + 1) + |M₂| + |s| + 2, fun u hu v hR' => ?_⟩
  have h1 : ‖u‖ ≤ |M₁| := (hM1 u hu).trans (le_abs_self _)
  have h2 : ‖Psi e s u - (s - I * u)‖ ≤ |M| := (hM _ ⟨u, hu, rfl⟩).trans (le_abs_self _)
  have h2' : ‖Psi e s u‖ ≤ |M₂| := (hM2 _ ⟨u, hu, rfl⟩).trans (le_abs_self _)
  have h3 := hR v (by linarith [abs_nonneg M, abs_nonneg M₁, abs_nonneg M₂, abs_nonneg s])
  have hv0 : 0 < v.im := by linarith [abs_nonneg M, abs_nonneg M₁, abs_nonneg M₂, abs_nonneg s]
  have h4 : v.im ≤ ‖v‖ := (le_abs_self _).trans (Complex.abs_im_le_norm v)
  have h5 : 2 * (|M| + 1) ≤ ‖v - u‖ := by
    linarith [norm_sub_norm_le v u, abs_nonneg M₂, abs_nonneg s]
  have hpos : 0 < ‖v - u‖ := by linarith [abs_nonneg M]
  have hne : v ≠ u := sub_ne_zero.1 (norm_pos_iff.1 hpos)
  refine ⟨hv0, Or.inr ⟨hv u hu, vis_of_pos hg s hv0, fun he => ?_⟩, ?_⟩
  · have h6 : ‖Psi e s v - (s - I * v)‖ ≥ ‖v‖ - ‖Psi e s v‖ - |s| := by
      have h7 : I * v = (Psi e s v - (s - I * v)) - Psi e s v + s := by ring
      have h8 : ‖v‖ = ‖I * v‖ := by rw [norm_mul, Complex.norm_I, one_mul]
      have h9 : ‖(s : ℂ)‖ = |s| := by rw [Complex.norm_real, Real.norm_eq_abs]
      have h10 : ‖v‖ = ‖Psi e s v - (s - I * v) - Psi e s v + s‖ := by rw [h8]; exact congrArg _ h7
      rw [h10, ← h9]
      have a1 := norm_add_le (Psi e s v - (s - I * v) - Psi e s v) (s : ℂ)
      have a2 := norm_sub_le (Psi e s v - (s - I * v)) (Psi e s v)
      simp only [ge_iff_le]
      linarith
    change Psi e s u = Psi e s v at he
    rw [← he] at h6 h3
    linarith [abs_nonneg M, abs_nonneg M₁]
  · rw [dslope_of_ne _ hne, slope_def_field]
    have h6 : (Psi e s v - Psi e s u) / (v - u) + I =
        ((Psi e s v - (s - I * v)) - (Psi e s u - (s - I * u))) / (v - u) := by
      have : v - u ≠ 0 := sub_ne_zero.2 hne
      field_simp
      ring
    rw [h6, norm_div, div_le_iff₀ hpos]
    have h7 := norm_sub_le (Psi e s v - (s - I * v)) (Psi e s u - (s - I * u))
    linarith

theorem exists_lam (hg : e.generated) (s : ℝ) : ∃ Λ, IsLam e s Λ := by
  obtain ⟨ℓ, hℓ, he⟩ := N29_5Fin.exists_log_convex (convex_H.prod convex_H) (H_open.prod H_open)
    (H_nonempty.prod H_nonempty) (N29_5Fin.continuousOn_dslope H_open (Psi_diff hg s))
    (fun p hp => ds_ne hg (Or.inl hp))
  obtain ⟨m, hmc, hme, -⟩ := N29_5Fin.extend_log (ℓ := ℓ) (fun p hp => Or.inl hp) (Tp_closure e s)
    (ds_cont hg) (fun p hp => ds_ne hg hp) hℓ he (by
      intro b _ U hU
      obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
      exact ⟨ball b ε, ball_mem_nhds b hε, hεU,
        ((convex_ball b ε).inter (convex_H.prod convex_H)).isPreconnected⟩)
  have hma : ∀ p ∈ Tp e s, ArgOf (m p).im (dslope (Psi e s) p.1 p.2) := by
    intro p hp
    rw [← hme _ hp]
    refine ⟨Complex.exp_ne_zero _, ?_⟩
    rw [cis, Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]
  have hmi : ContinuousOn (fun p => (m p).im) (Tp e s) := Complex.continuous_im.comp_continuousOn hmc
  have hIv : Vis e s I := vis_of_pos hg s (by simp)
  obtain ⟨R₀, hR0⟩ := ds_far hg (isCompact_singleton (x := I)) (fun u hu => by rw [hu]; exact hIv)
  have hcU : IsPreconnected {v : ℂ | R₀ ≤ v.im} := (convex_halfSpace_im_ge R₀).isPreconnected
  have hpair : ContinuousOn (fun v : ℂ => (I, v)) {v : ℂ | R₀ ≤ v.im} := by fun_prop
  have hmaps : MapsTo (fun v : ℂ => (I, v)) {v : ℂ | R₀ ≤ v.im} (Tp e s) := fun v hv => (hR0 I rfl v hv).2.1
  obtain ⟨j, hj⟩ := near_down hcU (hmi.comp hpair hmaps) ((ds_cont hg).comp hpair hmaps)
    (fun v hv => hma _ (hmaps hv)) (fun v hv => (hR0 I rfl v hv).2.2)
  refine ⟨fun p => (m p).im - j * (2 * π), hmi.sub continuousOn_const, fun p hp => ?_, fun u hu => ?_⟩
  · have := N27_3Fin.argOf_add_turn (hma p hp) (-j)
    convert this using 1
    unfold fullTurn; push_cast; ring
  · -- join `u` to `I`
    set γ : ℝ → ℂ := fun t => u + t * (I - u) with hγ
    have hγc : Continuous γ := by fun_prop
    have hγv : ∀ t ∈ Icc (0 : ℝ) 1, Vis e s (γ t) := by
      intro t ht
      rcases ht.1.eq_or_lt with h0 | h0
      · rw [← h0]; simpa [hγ] using hu
      · refine vis_of_pos hg s ?_
        have h1 : (γ t).im = u.im + t * (1 - u.im) := by simp [hγ]
        rw [h1]; nlinarith [hu.1, ht.2]
    obtain ⟨R, hR⟩ := ds_far hg (isCompact_Icc.image hγc) (by rintro _ ⟨t, ht, rfl⟩; exact hγv t ht)
    refine ⟨max R R₀, fun v hv => ?_⟩
    have hv1 := (le_max_left _ _).trans hv
    have hv2 := (le_max_right _ _).trans hv
    have hm2 : MapsTo (fun t : ℝ => (γ t, v)) (Icc 0 1) (Tp e s) := fun t ht => (hR _ ⟨t, ht, rfl⟩ v hv1).2.1
    have hc2 : ContinuousOn (fun t : ℝ => (γ t, v)) (Icc 0 1) := by fun_prop
    obtain ⟨i, hi⟩ := near_down isPreconnected_Icc (hmi.comp hc2 hm2) ((ds_cont hg).comp hc2 hm2)
      (fun t ht => hma _ (hm2 ht)) (fun t ht => (hR _ ⟨t, ht, rfl⟩ v hv1).2.2)
    have h0 := hi 0 (left_mem_Icc.2 zero_le_one)
    have h1 := hi 1 (right_mem_Icc.2 zero_le_one)
    have h2 := hj v hv2
    have g0 : γ 0 = u := by simp [hγ]
    have g1 : γ 1 = I := by simp [hγ]
    simp only [Function.comp_apply, g0, g1] at h0 h1 h2
    have hij : (j : ℝ) = i := by
      have h3 : |(j : ℝ) - i| < 1 := by
        rw [abs_lt] at h1 h2 ⊢
        constructor <;> nlinarith [Real.pi_pos, h1.1, h1.2, h2.1, h2.2]
      have h4 : |j - i| < 1 := by exact_mod_cast h3
      have := Int.abs_lt_one_iff.1 h4
      exact_mod_cast (sub_eq_zero.1 this)
    rw [hij]
    convert h0 using 2
    ring

/-- The normalized argument of the secants of the cover map. -/
def Lam (e : PlaneRay) (s : ℝ) : ℂ × ℂ → ℝ := Classical.epsilon (IsLam e s)

theorem Lam_spec (hg : e.generated) (s : ℝ) : IsLam e s (Lam e s) := Classical.epsilon_spec (exists_lam hg s)

end IGBlueprint.Lib.N29_7Fin
