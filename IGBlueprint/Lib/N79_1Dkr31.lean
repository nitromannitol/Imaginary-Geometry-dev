import IGBlueprint.Lib.N79_1DkrBas
import IGBlueprint.Lib.N79_1CrossMeas
import IGBlueprint.Lib.N81_2FinGmkA

/-! Taken over from the other group: `roots/79.1/Line1CutRef.lean`, branch `team/x2`, commit d5767ffc, text and names unchanged, from lines 34786 to 35190. What stands in our tree is imported and not repeated; `set_option maxHeartbeats` is left out. -/

/-! ### from CutRefRot.lean -/
section
set_option autoImplicit false

/-! The turning of a closed-up periodic curve (x2). A curve `c` with `c (2π) = c 0 + 2πi` that is injective has a
secant direction along `h ∈ [0,2π]` from the tangent direction at `0` to the direction `i`. A lift `Θ` of the tangent
direction is *upright* when the secant lift started at `Θ` ends at exactly `π/2`. Uprightness is kept under
deformations of the curve, and two upright lifts agree. -/
noncomputable section
open Set Complex MeasureTheory
open scoped Real

namespace IGBlueprint.CutRefRot

/-- the secant vector from `0` to `h`, divided by `h` -/
def sec (c' : ℝ → ℂ) (h : ℝ) : ℂ := ∫ t in (0 : ℝ)..1, c' (t * h)

def Upright (c' : ℝ → ℂ) (Θ : ℝ) : Prop :=
  ∃ A : ℝ → ℝ, ContinuousOn A (Icc 0 (2 * π)) ∧ A 0 = Θ ∧
    (∀ h ∈ Icc 0 (2 * π), ArgOf (A h) (sec c' h)) ∧ A (2 * π) = π / 2

lemma sec_zero (c' : ℝ → ℂ) : sec c' 0 = c' 0 := by
  simp [sec]

lemma mul_sec {c c' : ℝ → ℂ} (hc : ∀ y, HasDerivAt c (c' y) y) (hcont : Continuous c') (h : ℝ) :
    (h : ℂ) * sec c' h = c h - c 0 := by
  have h1 : ∫ y in (0 : ℝ)..h, c' y = c h - c 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hc y) (hcont.intervalIntegrable _ _)
  have h2 := intervalIntegral.smul_integral_comp_mul_right (a := (0 : ℝ)) (b := 1) c' h
  rw [zero_mul, one_mul, h1, real_smul] at h2
  exact h2

lemma sec_two_pi {c c' : ℝ → ℂ} (hc : ∀ y, HasDerivAt c (c' y) y) (hcont : Continuous c')
    (hper : c (2 * π) - c 0 = (2 * π : ℝ) * I) : sec c' (2 * π) = I := by
  have h := mul_sec hc hcont (2 * π)
  rw [hper] at h
  exact mul_left_cancel₀ (ofReal_ne_zero.2 Real.two_pi_pos.ne') h

lemma sec_ne_zero {c c' : ℝ → ℂ} (hc : ∀ y, HasDerivAt c (c' y) y) (hcont : Continuous c')
    (hinj : Function.Injective c) (h0 : ∀ y, c' y ≠ 0) (h : ℝ) : sec c' h ≠ 0 := by
  intro hz
  rcases eq_or_ne h 0 with rfl | hh
  · rw [sec_zero] at hz
    exact h0 0 hz
  · have h1 := mul_sec hc hcont h
    rw [hz, mul_zero] at h1
    exact hh (hinj (sub_eq_zero.1 h1.symm))

/-- two arguments of one number differ by whole turns -/
lemma argOf_sub {a b : ℝ} {z : ℂ} (ha : ArgOf a z) (hb : ArgOf b z) : ∃ n : ℤ, a - b = n * (2 * π) := by
  have hn : (‖z‖ : ℂ) ≠ 0 := by simpa using ha.1
  have h : cis a = cis b := mul_left_cancel₀ hn (ha.2.symm.trans hb.2)
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  refine ⟨n, ?_⟩
  have h2 := congrArg Complex.im hn
  simp at h2
  linarith

/-- a continuous function on a preconnected set that takes values in `x₀ + 2πℤ` is constant -/
lemma const_of_turns {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsPreconnected S) {f : X → ℝ}
    (hf : ContinuousOn f S) {x₀ : ℝ} (h : ∀ x ∈ S, ∃ n : ℤ, f x - x₀ = n * (2 * π)) {a b : X}
    (ha : a ∈ S) (hb : b ∈ S) : f a = f b := by
  by_contra hne
  have hπ := Real.pi_pos
  -- between two different values there is a value off the lattice
  have key : ∀ a ∈ S, ∀ b ∈ S, f a < f b → False := by
    intro a ha b hb hlt
    obtain ⟨n, hn⟩ := h a ha
    obtain ⟨m, hm⟩ := h b hb
    have hnm : n < m := by
      have : (n : ℝ) * (2 * π) < m * (2 * π) := by rw [← hn, ← hm]; linarith
      exact_mod_cast lt_of_mul_lt_mul_right this (by positivity)
    have hmn : (n : ℝ) + 1 ≤ m := by exact_mod_cast hnm
    have hmid : f a + π ∈ Icc (f a) (f b) := by
      have h1 := mul_le_mul_of_nonneg_right hmn (show (0 : ℝ) ≤ 2 * π by positivity)
      exact ⟨by linarith, by nlinarith [hn, hm]⟩
    obtain ⟨x, hx, hfx⟩ := hS.intermediate_value ha hb hf hmid
    obtain ⟨k, hk⟩ := h x hx
    have h2 : (2 * (k - n) : ℝ) * π = 1 * π := by rw [hfx] at hk; nlinarith [hk, hn]
    have h3 : (2 * (k - n) : ℤ) = 1 := by exact_mod_cast mul_right_cancel₀ hπ.ne' h2
    omega
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact key a ha b hb hlt
  · exact key b hb a ha hlt

lemma upright_unique {c' : ℝ → ℂ} {Θ Θ' : ℝ} (h : Upright c' Θ) (h' : Upright c' Θ') : Θ = Θ' := by
  obtain ⟨A, hA, hA0, harg, hA1⟩ := h
  obtain ⟨B, hB, hB0, hbrg, hB1⟩ := h'
  have h2π := Real.two_pi_pos
  have h := const_of_turns (S := Icc 0 (2 * π)) isPreconnected_Icc (f := fun t => A t - B t) (hA.sub hB)
    (x₀ := 0) (fun t ht => by
      obtain ⟨n, hn⟩ := argOf_sub (harg t ht) (hbrg t ht)
      exact ⟨n, by rw [sub_zero]; exact hn⟩)
    (left_mem_Icc.2 h2π.le) (right_mem_Icc.2 h2π.le)
  simp only [hA0, hB0, hA1, hB1, sub_self] at h
  linarith

lemma arg_argOf {z : ℂ} (hz : z ≠ 0) : ArgOf z.arg z :=
  ⟨hz, (Complex.norm_mul_exp_arg_mul_I z).symm⟩

/-- a curve whose tangent always points up is upright -/
lemma upright_of_im_pos {c c' : ℝ → ℂ} (hc : ∀ y, HasDerivAt c (c' y) y) (hcont : Continuous c')
    (hper : c (2 * π) - c 0 = (2 * π : ℝ) * I) (him : ∀ y, 0 < (c' y).im) {Θ : ℝ} (hΘ : Θ ∈ Ioo 0 π)
    (harg : ArgOf Θ (c' 0)) : Upright c' Θ := by
  have hsim : ∀ h : ℝ, 0 < (sec c' h).im := fun h => by
    have hcg : Continuous fun t : ℝ => c' (t * h) := hcont.comp (continuous_id.mul continuous_const)
    have hci : Continuous fun t : ℝ => (c' (t * h)).im := Complex.continuous_im.comp hcg
    have h1 : (sec c' h).im = ∫ t in (0 : ℝ)..1, (c' (t * h)).im :=
      (Complex.imCLM.intervalIntegral_comp_comm (hcg.intervalIntegrable _ _)).symm
    rw [h1]
    exact intervalIntegral.intervalIntegral_pos_of_pos (hci.intervalIntegrable _ _) (fun t => him _) one_pos
  have hsc : Continuous (sec c') := by
    unfold sec
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ _ _
    exact hcont.comp (continuous_snd.mul continuous_fst)
  refine ⟨fun h => (sec c' h).arg, ?_, ?_, fun h _ => arg_argOf fun e => ?_, ?_⟩
  · refine (continuous_iff_continuousAt.2 fun h => ?_).continuousOn
    exact ContinuousAt.comp (f := sec c') (g := Complex.arg)
      (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (Or.inr (hsim h).ne'))) hsc.continuousAt
  · show (sec c' 0).arg = Θ
    rw [sec_zero]
    obtain ⟨n, hn⟩ := argOf_sub (arg_argOf harg.1) harg
    have h0 : 0 < (c' 0).arg := by
      refine lt_of_le_of_ne (Complex.arg_nonneg_iff.2 (him 0).le) fun e => ?_
      have := (Complex.arg_eq_zero_iff.1 e.symm).2
      exact (him 0).ne' this
    have h1 : (c' 0).arg ≤ π := Complex.arg_le_pi _
    have hπ := Real.pi_pos
    have hn0 : n = 0 := by
      have h2 : ((n : ℝ)) < 1 := by
        by_contra h
        have := mul_le_mul_of_nonneg_right (not_lt.1 h) (show (0 : ℝ) ≤ 2 * π by positivity)
        linarith [hΘ.1]
      have h3 : (-1 : ℝ) < n := by
        by_contra h
        have := mul_le_mul_of_nonneg_right (not_lt.1 h) (show (0 : ℝ) ≤ 2 * π by positivity)
        linarith [hΘ.2]
      have h4 : n < 1 := by exact_mod_cast h2
      have h5 : -1 < n := by exact_mod_cast h3
      omega
    rw [hn0, Int.cast_zero, zero_mul, sub_eq_zero] at hn
    exact hn
  · have h := hsim h
    rw [e] at h
    simp at h
  · show (sec c' (2 * π)).arg = π / 2
    rw [sec_two_pi hc hcont hper, Complex.arg_I]

/-- a continuous lift of the direction of a continuous nonvanishing function on the plane -/
lemma exists_log {D : ℝ × ℝ → ℂ} (hD : Continuous D) (h0 : ∀ x, D x ≠ 0) :
    ∃ L : ℝ × ℝ → ℂ, Continuous L ∧ ∀ x, Complex.exp (L x) = D x := by
  let f : C(ℝ × ℝ, {z : ℂ // z ≠ 0}) := ⟨fun x => ⟨D x, h0 x⟩, hD.subtype_mk _⟩
  have he : Complex.exp (Complex.log (D 0)) = D 0 := Complex.exp_log (h0 0)
  obtain ⟨F, ⟨-, hF⟩, -⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts f
    (0 : ℝ × ℝ) (Complex.log (D 0)) (Subtype.ext he)
  refine ⟨F, F.continuous, fun x => ?_⟩
  exact congrArg Subtype.val (congrFun hF x)

/-- uprightness is kept along a deformation -/
lemma upright_family {p q : ℝ} {c c' : ℝ → ℝ → ℂ} {Θ : ℝ → ℝ}
    (hc : ∀ s ∈ uIcc p q, ∀ y, HasDerivAt (c s) (c' s y) y)
    (hcont : ContinuousOn (fun x : ℝ × ℝ => c' x.1 x.2) (uIcc p q ×ˢ univ))
    (hper : ∀ s ∈ uIcc p q, c s (2 * π) - c s 0 = (2 * π : ℝ) * I)
    (hinj : ∀ s ∈ uIcc p q, Function.Injective (c s))
    (h0 : ∀ s ∈ uIcc p q, ∀ y, c' s y ≠ 0)
    (hΘc : ContinuousOn Θ (uIcc p q)) (hΘ : ∀ s ∈ uIcc p q, ArgOf (Θ s) (c' s 0))
    (hp : Upright (c' p) (Θ p)) : Upright (c' q) (Θ q) := by
  have h2π := Real.two_pi_pos
  set cl : ℝ → ℝ := fun s => max (min p q) (min (max p q) s) with hcl
  have hclc : Continuous cl := continuous_const.max (continuous_const.min continuous_id)
  have hclm : ∀ s, cl s ∈ uIcc p q := fun s =>
    ⟨le_max_left _ _, max_le min_le_max (min_le_left _ _)⟩
  have hclid : ∀ s ∈ uIcc p q, cl s = s := fun s hs => by
    simp only [hcl]
    rw [min_eq_right (show s ≤ max p q from hs.2), max_eq_right (show min p q ≤ s from hs.1)]
  set hl : ℝ → ℝ := fun h => max 0 (min (2 * π) h) with hhl
  have hhlc : Continuous hl := continuous_const.max (continuous_const.min continuous_id)
  have hhlid : ∀ h ∈ Icc 0 (2 * π), hl h = h := fun h hh => by
    simp only [hhl]
    rw [min_eq_right hh.2, max_eq_right hh.1]
  have hslice : ∀ s ∈ uIcc p q, Continuous (c' s) := fun s hs =>
    hcont.comp_continuous (continuous_const.prodMk continuous_id) fun y => ⟨hs, mem_univ _⟩
  set D : ℝ × ℝ → ℂ := fun x => sec (c' (cl x.1)) (hl x.2) with hD
  have hDc : Continuous D := by
    have h : Continuous fun z : (ℝ × ℝ) × ℝ => c' (cl z.1.1) (z.2 * hl z.1.2) :=
      hcont.comp_continuous (((hclc.comp (continuous_fst.comp continuous_fst)).prodMk
        (continuous_snd.mul (hhlc.comp (continuous_snd.comp continuous_fst))))) fun z => ⟨hclm _, mem_univ _⟩
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (x : ℝ × ℝ) t => c' (cl x.1) (t * hl x.2)) h _ _
  have hD0 : ∀ x, D x ≠ 0 := fun x =>
    sec_ne_zero (hc _ (hclm _)) (hslice _ (hclm _)) (hinj _ (hclm _)) (h0 _ (hclm _)) _
  obtain ⟨L, hLc, hL⟩ := exists_log hDc hD0
  have hDarg : ∀ x, ArgOf (L x).im (D x) := fun x => by
    refine ⟨hD0 x, ?_⟩
    rw [← hL x, Complex.norm_exp]
    conv_lhs => rw [← Complex.re_add_im (L x)]
    rw [Complex.exp_add, ← Complex.ofReal_exp]
    rfl
  set A : ℝ → ℝ → ℝ := fun s h => Θ (cl s) + (L (s, h)).im - (L (s, 0)).im with hA
  have hAc : Continuous fun x : ℝ × ℝ => A x.1 x.2 := by
    have h1 : Continuous fun x : ℝ × ℝ => Θ (cl x.1) :=
      hΘc.comp_continuous (hclc.comp continuous_fst) fun x => hclm _
    have h2 := Complex.continuous_im.comp hLc
    have h3 : Continuous fun x : ℝ × ℝ => (L (x.1, 0)).im :=
      h2.comp (continuous_fst.prodMk continuous_const)
    exact (h1.add h2).sub h3
  have hAarg : ∀ s ∈ uIcc p q, ∀ h ∈ Icc 0 (2 * π), ArgOf (A s h) (sec (c' s) h) := by
    intro s hs h hh
    have hDs : D (s, h) = sec (c' s) h := by
      show sec (c' (cl s)) (hl h) = _
      rw [hclid s hs, hhlid h hh]
    have hDs0 : D (s, 0) = c' s 0 := by
      show sec (c' (cl s)) (hl 0) = _
      rw [hclid s hs, hhlid 0 (left_mem_Icc.2 h2π.le), sec_zero]
    have h1 := hDarg (s, h)
    rw [hDs] at h1
    have h2 := hDarg (s, 0)
    rw [hDs0] at h2
    obtain ⟨n, hn⟩ := argOf_sub (hΘ s hs) h2
    have e : A s h = (L (s, h)).im + n * (2 * π) := by
      simp only [hA, hclid s hs]
      linarith
    refine ⟨h1.1, h1.2.trans ?_⟩
    congr 1
    rw [e]
    show Complex.exp (((L (s, h)).im : ℂ) * I) = Complex.exp ((((L (s, h)).im + n * (2 * π) : ℝ)) * I)
    rw [show (((L (s, h)).im + n * (2 * π) : ℝ) : ℂ) * I = ((L (s, h)).im : ℂ) * I + n * (2 * π * I) by
      push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hA0 : ∀ s ∈ uIcc p q, A s 0 = Θ s := fun s hs => by
    simp only [hA, hclid s hs]
    ring
  have hAsl : ∀ s, Continuous (A s) := fun s => hAc.comp (continuous_const.prodMk continuous_id)
  have hend : ∀ s ∈ uIcc p q, ∃ n : ℤ, A s (2 * π) - π / 2 = n * (2 * π) := by
    intro s hs
    have h1 := hAarg s hs (2 * π) (right_mem_Icc.2 h2π.le)
    rw [sec_two_pi (hc s hs) (hslice s hs) (hper s hs)] at h1
    have h2 : ArgOf (π / 2) I := by
      have := arg_argOf I_ne_zero
      rwa [Complex.arg_I] at this
    exact argOf_sub h1 h2
  have hAp : A p (2 * π) = π / 2 := by
    obtain ⟨B, hB, hB0, hbrg, hB1⟩ := hp
    have h := const_of_turns (S := Icc 0 (2 * π)) isPreconnected_Icc (f := fun t => A p t - B t)
      ((hAsl p).continuousOn.sub hB) (x₀ := 0) (fun t ht => by
        obtain ⟨n, hn⟩ := argOf_sub (hAarg p left_mem_uIcc t ht) (hbrg t ht)
        exact ⟨n, by rw [sub_zero]; exact hn⟩)
      (left_mem_Icc.2 h2π.le) (right_mem_Icc.2 h2π.le)
    simp only [hA0 p left_mem_uIcc, hB0, hB1, sub_self] at h
    linarith
  have hAq : A q (2 * π) = π / 2 := by
    have h := const_of_turns (S := uIcc p q) isPreconnected_uIcc (f := fun s => A s (2 * π))
      (hAc.comp (continuous_id.prodMk continuous_const)).continuousOn hend left_mem_uIcc right_mem_uIcc
    rw [← h]; exact hAp
  exact ⟨A q, (hAsl q).continuousOn, hA0 q right_mem_uIcc, hAarg q right_mem_uIcc, hAq⟩

/-! ### Curves read through a univalent periodic map of a vertical strip -/
/-- `H` is univalent on the vertical strip over `J`, commutes with the period, and `β` is an argument of `H'` -/
structure Strip (J : Set ℝ) (H H' : ℂ → ℂ) (β : ℂ → ℝ) : Prop where
  conn : J.OrdConnected
  isOpen : IsOpen J
  deriv : ∀ v : ℂ, v.re ∈ J → HasDerivAt H (H' v) v
  cont : ContinuousOn H' (re ⁻¹' J)
  inj : InjOn H (re ⁻¹' J)
  per : ∀ v : ℂ, v.re ∈ J → H (v + (2 * π : ℝ) * I) = H v + (2 * π : ℝ) * I
  arg : ∀ v : ℂ, v.re ∈ J → ArgOf (β v) (H' v)
  argc : ContinuousOn β (re ⁻¹' J)

/-- a closed-up curve with its derivative -/
structure Loop (J : Set ℝ) (γ γ' : ℝ → ℂ) : Prop where
  mem : ∀ y, (γ y).re ∈ J
  deriv : ∀ y, HasDerivAt γ (γ' y) y
  cont : Continuous γ'
  per : γ (2 * π) = γ 0 + (2 * π : ℝ) * I
  inj : Function.Injective γ
  ne : ∀ y, γ' y ≠ 0
variable {J : Set ℝ} {H H' : ℂ → ℂ} {β : ℂ → ℝ}

lemma argOf_mul {a b : ℝ} {z w : ℂ} (ha : ArgOf a z) (hb : ArgOf b w) : ArgOf (b + a) (w * z) := by
  refine ⟨mul_ne_zero hb.1 ha.1, ?_⟩
  conv_lhs => rw [hb.2, ha.2]
  rw [norm_mul]
  push_cast
  unfold cis
  push_cast
  rw [add_mul, Complex.exp_add]
  ring

/-- uprightness of the image is kept along a deformation of loops -/
lemma comp_family (S : Strip J H H' β) {p q : ℝ} {γ γ' : ℝ → ℝ → ℂ} {Θ : ℝ → ℝ}
    (hγ : ∀ s ∈ uIcc p q, Loop J (γ s) (γ' s))
    (hγc : ContinuousOn (fun x : ℝ × ℝ => γ x.1 x.2) (uIcc p q ×ˢ univ))
    (hγ'c : ContinuousOn (fun x : ℝ × ℝ => γ' x.1 x.2) (uIcc p q ×ˢ univ))
    (hΘc : ContinuousOn Θ (uIcc p q)) (hΘ : ∀ s ∈ uIcc p q, ArgOf (Θ s) (γ' s 0))
    (hp : Upright (fun y => H' (γ p y) * γ' p y) (Θ p + β (γ p 0))) :
    Upright (fun y => H' (γ q y) * γ' q y) (Θ q + β (γ q 0)) := by
  have hmaps : MapsTo (fun x : ℝ × ℝ => γ x.1 x.2) (uIcc p q ×ˢ univ) (re ⁻¹' J) :=
    fun x hx => (hγ _ hx.1).mem _
  have h0c : ContinuousOn (fun s => γ s 0) (uIcc p q) :=
    hγc.comp (continuous_id.prodMk continuous_const).continuousOn fun s hs => ⟨hs, mem_univ _⟩
  refine upright_family (c := fun s y => H (γ s y)) (c' := fun s y => H' (γ s y) * γ' s y)
    (Θ := fun s => Θ s + β (γ s 0)) (fun s hs y => ?_) ((S.cont.comp hγc hmaps).mul hγ'c)
    (fun s hs => ?_) (fun s hs => ?_) (fun s hs y => ?_)
    (hΘc.add (S.argc.comp h0c fun s hs => (hγ s hs).mem 0)) (fun s hs => ?_) hp
  · exact (S.deriv _ ((hγ s hs).mem y)).comp y ((hγ s hs).deriv y)
  · show H (γ s (2 * π)) - H (γ s 0) = _
    rw [(hγ s hs).per, S.per _ ((hγ s hs).mem 0), add_sub_cancel_left]
  · exact fun a b e => (hγ s hs).inj (S.inj ((hγ s hs).mem a) ((hγ s hs).mem b) e)
  · exact mul_ne_zero (S.arg _ ((hγ s hs).mem y)).1 ((hγ s hs).ne y)
  · rw [add_comm]; exact argOf_mul (hΘ s hs) (S.arg _ ((hγ s hs).mem 0))

lemma line_deriv (x y : ℝ) : HasDerivAt (fun y : ℝ => (x : ℂ) + y * I) I y := by
  have h := ((hasDerivAt_id y).ofReal_comp.mul_const I).const_add (x : ℂ)
  simpa using h

lemma line_loop {x : ℝ} (hx : x ∈ J) : Loop J (fun y => (x : ℂ) + y * I) (fun _ => I) where
  mem y := by simpa using hx
  deriv y := line_deriv x y
  cont := continuous_const
  per := by simp
  inj a b h := by simpa using congrArg Complex.im h
  ne _ := I_ne_zero

lemma argOf_I : ArgOf (π / 2) I := by
  have h := arg_argOf I_ne_zero
  rwa [Complex.arg_I] at h

/-- **Loops with an upward tangent are upright in the image**, as soon as `H'` is near the positive axis on one
vertical line. -/
theorem upright_graph (S : Strip J H H' β) {x₀ : ℝ} (hx₀ : x₀ ∈ J) (hβ : ∀ y : ℝ, |β (x₀ + y * I)| < 1)
    {γ γ' : ℝ → ℂ} (hγ : Loop J γ γ') (him : ∀ y, 0 < (γ' y).im) :
    Upright (fun y => H' (γ y) * γ' y) ((γ' 0).arg + β (γ 0)) := by
  have hπ := Real.pi_gt_three
  have hL := line_loop (J := J) hx₀
  -- the line through `x₀`
  have h0 : Upright (fun y : ℝ => H' ((x₀ : ℂ) + y * I) * I) (π / 2 + β ((x₀ : ℂ) + (0 : ℝ) * I)) := by
    have harg : ∀ y : ℝ, ArgOf (π / 2 + β ((x₀ : ℂ) + y * I)) (H' ((x₀ : ℂ) + y * I) * I) := fun y => by
      rw [add_comm]; exact argOf_mul argOf_I (S.arg _ (hL.mem y))
    have hmem : ∀ y : ℝ, π / 2 + β ((x₀ : ℂ) + y * I) ∈ Ioo 0 π := fun y => by
      have h := abs_lt.1 (hβ y)
      exact ⟨by linarith [h.1], by linarith [h.2]⟩
    refine upright_of_im_pos (c := fun y : ℝ => H ((x₀ : ℂ) + y * I)) (fun y => ?_) ?_ ?_ (fun y => ?_)
      (hmem 0) (harg 0)
    · exact (S.deriv _ (hL.mem y)).comp y (line_deriv x₀ y)
    · exact (S.cont.comp_continuous (continuous_const.add
        (Complex.continuous_ofReal.mul continuous_const)) hL.mem).mul continuous_const
    · show H ((x₀ : ℂ) + ((2 * π : ℝ) : ℂ) * I) - H ((x₀ : ℂ) + ((0 : ℝ) : ℂ) * I) = _
      rw [Complex.ofReal_zero, zero_mul, add_zero, S.per _ (by simpa using hx₀), add_sub_cancel_left]
    · have h := harg y
      rw [h.2, Complex.im_ofReal_mul]
      refine mul_pos (norm_pos_iff.2 h.1) ?_
      show 0 < (Complex.exp (((π / 2 + β ((x₀ : ℂ) + y * I) : ℝ)) * I)).im
      rw [Complex.exp_ofReal_mul_I_im]
      exact Real.sin_pos_of_mem_Ioo (hmem y)
  -- from the line to the loop
  set δ : ℝ → ℝ → ℂ := fun t y => (1 - t) * ((x₀ : ℂ) + y * I) + t * γ y with hδ
  set δ' : ℝ → ℝ → ℂ := fun t y => (1 - t) * I + t * γ' y with hδ'
  have hI : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have him' : ∀ t ∈ uIcc (0 : ℝ) 1, ∀ y, 0 < (δ' t y).im := by
    intro t ht y
    rw [hI] at ht
    have e : (δ' t y).im = (1 - t) + t * (γ' y).im := by
      simp [hδ']
    rw [e]
    rcases ht.1.eq_or_lt with h | h
    · rw [← h]; simp
    · have h1 := mul_pos h (him y)
      linarith [ht.2]
  have hloop : ∀ t ∈ uIcc (0 : ℝ) 1, Loop J (δ t) (δ' t) := by
    intro t ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := hI ▸ ht
    have hd : ∀ y, HasDerivAt (δ t) (δ' t y) y := fun y =>
      ((line_deriv x₀ y).const_mul _).add ((hγ.deriv y).const_mul _)
    refine ⟨fun y => ?_, hd, continuous_const.add (continuous_const.mul hγ.cont), ?_, ?_, fun y h => ?_⟩
    · have e : (δ t y).re = (1 - t) * x₀ + t * (γ y).re := by
        simp [hδ]
      rw [e]
      have h := S.conn.convex (hL.mem 0) (hγ.mem y) (sub_nonneg.2 ht'.2) ht'.1 (by ring)
      simpa [smul_eq_mul] using h
    · simp only [hδ, hγ.per]
      push_cast
      ring
    · have hm : StrictMono fun y => (δ t y).im := by
        refine strictMono_of_hasDerivAt_pos (f' := fun y => (δ' t y).im) (fun y => ?_) (him' t ht)
        exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt y (hd y)
      exact fun a b e => hm.injective (congrArg Complex.im e)
    · have h1 := him' t ht y
      rw [h] at h1
      simp at h1
  have hγc : Continuous γ := continuous_iff_continuousAt.2 fun y => (hγ.deriv y).continuousAt
  have hδc : Continuous fun x : ℝ × ℝ => δ x.1 x.2 :=
    ((continuous_const.sub (Complex.continuous_ofReal.comp continuous_fst)).mul
      (continuous_const.add ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))).add
      ((Complex.continuous_ofReal.comp continuous_fst).mul (hγc.comp continuous_snd))
  have hδ'c : Continuous fun x : ℝ × ℝ => δ' x.1 x.2 :=
    ((continuous_const.sub (Complex.continuous_ofReal.comp continuous_fst)).mul continuous_const).add
      ((Complex.continuous_ofReal.comp continuous_fst).mul (hγ.cont.comp continuous_snd))
  have h1 := comp_family S (p := 0) (q := 1) (γ := δ) (γ' := δ') (Θ := fun t => (δ' t 0).arg) hloop
    hδc.continuousOn hδ'c.continuousOn (by
      intro t ht
      have h : ContinuousAt (fun t => δ' t 0) t :=
        (hδ'c.comp (continuous_id.prodMk continuous_const)).continuousAt
      exact (ContinuousAt.comp (f := fun t => δ' t 0) (g := Complex.arg)
        (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (Or.inr (him' t ht 0).ne'))) h).continuousWithinAt)
    (fun t ht => arg_argOf (hloop t ht |>.ne 0)) (by
      have e0 : δ 0 = fun y : ℝ => (x₀ : ℂ) + y * I := by
        funext y; simp [hδ]
      have e0' : δ' 0 = fun _ => I := by
        funext y; simp [hδ']
      rw [e0, e0', Complex.arg_I]
      exact h0)
  have e1 : δ 1 = γ := by
    funext y; simp [hδ]
  have e1' : δ' 1 = γ' := by
    funext y; simp [hδ']
  rw [e1, e1'] at h1
  exact h1

end IGBlueprint.CutRefRot

end

end
