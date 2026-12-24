import InteractingSLE.Spec.Sec6.DiskCaratheodory
import InteractingSLE.Foundations.Topology.PathComplement.Torhorst
import InteractingSLE.Foundations.Topology.Jordan.Complex
import SupercriticalConformalCovariance.GM24.Bridge
import IGBlueprint.Geometry

/-! Finite boundary limits of a conformal map of the half plane onto a component of the complement of finitely many
curves to infinity. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology Metric Complex
open scoped Real Classical

namespace IGBlueprint.PrintedIV

open IGBlueprint

namespace FiniteLimits

open SupercriticalConformalCovariance (IsConformalBijection)
open QuantumZipper.CA (cayley cayleyInv)

lemma isOpen_H : IsOpen H := isOpen_lt continuous_const Complex.continuous_im

lemma convex_H : Convex ℝ H := convex_halfSpace_im_gt 0

lemma I_mem : (I : ℂ) ∈ H := show (0 : ℝ) < I.im by simp

/-- An injective holomorphic map of the half plane is open. -/
lemma open_image {g : ℂ → ℂ} (hd : DifferentiableOn ℂ g H) (hi : InjOn g H) {s : Set ℂ} (hs : s ⊆ H)
    (so : IsOpen s) : IsOpen (g '' s) := by
  rcases (hd.analyticOnNhd isOpen_H).is_constant_or_isOpen convex_H.isPreconnected with ⟨w, hw⟩ | h
  · have h2 : (2 * I : ℂ) ∈ H := show (0 : ℝ) < (2 * I : ℂ).im by simp
    have e := hi I_mem h2 ((hw _ I_mem).trans (hw _ h2).symm)
    have := congrArg Complex.im e
    norm_num at this
  · exact h s hs so

/-- A path has a continuous square root. -/
lemma sqrt_path (c : ℝ → ℂ) (hc : Continuous c) : ∃ s : ℝ → ℂ, Continuous s ∧ ∀ t, s t ^ 2 = c t := by
  set F : Set ℝ := {t | c t ≠ 0} with hF
  have Fo : IsOpen F := isOpen_ne_fun hc continuous_const
  have loc : ∀ J : Set ℝ, ∃ σ : ℝ → ℂ, IsOpen J → Convex ℝ J → J.Nonempty → J ⊆ F →
      ContinuousOn σ J ∧ ∀ t ∈ J, σ t ^ 2 = c t := by
    intro J
    by_cases h : IsOpen J ∧ Convex ℝ J ∧ J.Nonempty ∧ J ⊆ F
    · obtain ⟨Jo, Jc, Jn, JF⟩ := h
      have : ContractibleSpace J := Jc.contractibleSpace Jn
      have : LocallyPathConnectedSpace J := Jo.locallyPathConnectedSpace
      obtain ⟨a, ha⟩ := Jn
      let g : C(J, {z : ℂ // z ≠ 0}) := ⟨fun t => ⟨c t, JF t.2⟩, (hc.comp continuous_subtype_val).subtype_mk _⟩
      obtain ⟨L, ⟨_, hL⟩, _⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts g ⟨a, ha⟩
        (Complex.log (c a)) (Subtype.ext (Complex.exp_log (JF ha)))
      have eL : ∀ x : J, Complex.exp (L x) = c x := fun x => congrArg Subtype.val (congrFun hL x)
      refine ⟨fun t => if h : t ∈ J then Complex.exp (L ⟨t, h⟩ / 2) else 0, fun _ _ _ _ => ⟨?_, fun t ht => ?_⟩⟩
      · rw [continuousOn_iff_continuous_domRestrict]
        have e : J.domRestrict (fun t => if h : t ∈ J then Complex.exp (L ⟨t, h⟩ / 2) else 0) =
            fun x => Complex.exp (L x / 2) := by
          funext x
          simp [Set.domRestrict_apply, x.2]
        rw [e]
        exact Complex.continuous_exp.comp (L.continuous.div_const 2)
      · simp only [dif_pos ht]
        rw [← Complex.exp_nat_mul]
        have : ((2 : ℕ) : ℂ) * (L ⟨t, ht⟩ / 2) = L ⟨t, ht⟩ := by push_cast; ring
        rw [this, eL]
    · exact ⟨0, fun a b d e => (h ⟨a, b, d, e⟩).elim⟩
  choose σ hσ using loc
  set s : ℝ → ℂ := fun t => if t ∈ F then σ (connectedComponentIn F t) t else 0 with hs
  have comp : ∀ t ∈ F, ContinuousOn (σ (connectedComponentIn F t)) (connectedComponentIn F t) ∧
      ∀ u ∈ connectedComponentIn F t, σ (connectedComponentIn F t) u ^ 2 = c u := fun t ht =>
    hσ _ Fo.connectedComponentIn isPreconnected_connectedComponentIn.ordConnected.convex
      ⟨t, mem_connectedComponentIn ht⟩ (connectedComponentIn_subset _ _)
  have sq : ∀ t, s t ^ 2 = c t := by
    intro t
    by_cases ht : t ∈ F
    · simp only [hs, if_pos ht]
      exact (comp t ht).2 t (mem_connectedComponentIn ht)
    · have : c t = 0 := by simpa [hF] using ht
      simp [hs, if_neg ht, this]
  refine ⟨s, continuous_iff_continuousAt.2 fun t => ?_, sq⟩
  by_cases ht : t ∈ F
  · have Jo : IsOpen (connectedComponentIn F t) := Fo.connectedComponentIn
    have m := Jo.mem_nhds (mem_connectedComponentIn ht)
    refine ((comp t ht).1.continuousAt m).congr ?_
    filter_upwards [m] with u hu
    have uF : u ∈ F := connectedComponentIn_subset _ _ hu
    simp only [hs, if_pos uF, ← connectedComponentIn_eq hu]
  · have c0 : c t = 0 := by simpa [hF] using ht
    have s0 : s t = 0 := by simp [hs, if_neg ht]
    have bound : ∀ u, ‖s u‖ ≤ √‖c u‖ := fun u => by
      rw [← sq u, norm_pow, Real.sqrt_sq (norm_nonneg _)]
    have lim : Tendsto (fun u => √‖c u‖) (𝓝 t) (𝓝 0) := by
      have := (hc.norm.sqrt).tendsto t
      simpa [c0] using this
    change Tendsto s (𝓝 t) (𝓝 (s t))
    rw [s0]
    exact squeeze_zero_norm bound lim

/-- A zero free holomorphic function on the half plane has a holomorphic square root. -/
lemma sqrt_H (h : ℂ → ℂ) (hd : DifferentiableOn ℂ h H) (h0 : ∀ z ∈ H, h z ≠ 0) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g H ∧ ∀ z ∈ H, g z ^ 2 = h z := by
  set k : ℂ → ℂ := h ∘ cayleyInv with hk
  have inv : ∀ w ∈ ball (0 : ℂ) 1, w ≠ 1 := fun w hw e => by
    rw [e, mem_ball_zero_iff, norm_one] at hw
    exact lt_irrefl _ hw
  have kd : DifferentiableOn ℂ k (ball 0 1) :=
    hd.comp (fun w hw => (QuantumZipper.CA.differentiableAt_cayleyInv (inv w hw)).differentiableWithinAt)
      fun w hw => QuantumZipper.CA.cayleyInv_mem_H hw
  have k0 : ∀ w ∈ ball (0 : ℂ) 1, k w ≠ 0 := fun w hw => h0 _ (QuantumZipper.CA.cayleyInv_mem_H hw)
  have qd : DifferentiableOn ℂ (fun w => deriv k w / k w) (ball 0 1) := (kd.deriv isOpen_ball).div kd k0
  obtain ⟨L, hL⟩ := qd.isExactOn_ball
  set E : ℂ → ℂ := fun w => Complex.exp (-L w) * k w with hE
  have Ed : ∀ w ∈ ball (0 : ℂ) 1, HasDerivAt E 0 w := by
    intro w hw
    have h1 := (hL w hw).neg.cexp
    have h2 := (kd.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
    have := h1.mul h2
    refine this.congr_deriv ?_
    have := k0 w hw
    simp only [Pi.neg_apply]
    field_simp
    ring
  have m0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have Ec : ∀ w ∈ ball (0 : ℂ) 1, E w = E 0 := fun w hw =>
    isOpen_ball.is_const_of_deriv_eq_zero (convex_ball _ _).isPreconnected
      (fun x hx => (Ed x hx).differentiableAt.differentiableWithinAt) (fun x hx => (Ed x hx).deriv) hw m0
  have E0 : E 0 ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _) (k0 0 m0)
  have Ld : DifferentiableOn ℂ L (ball 0 1) := fun w hw => (hL w hw).differentiableAt.differentiableWithinAt
  refine ⟨fun z => Complex.exp ((L (cayley z) + Complex.log (E 0)) / 2), ?_, fun z hz => ?_⟩
  · have cd : DifferentiableOn ℂ cayley H :=
      QuantumZipper.CA.differentiableOn_cayley_Hbar.mono QuantumZipper.H_subset_Hbar
    exact (((Ld.comp cd fun z hz => QuantumZipper.CA.cayley_mem_ball hz).add_const _).div_const _).cexp
  · have mz : cayley z ∈ ball (0 : ℂ) 1 := QuantumZipper.CA.cayley_mem_ball hz
    have e1 : k (cayley z) = h z := by
      rw [hk, Function.comp_apply, QuantumZipper.CA.cayleyInv_cayley
        (QuantumZipper.CA.add_I_ne_zero_of_im_nonneg (show (0 : ℝ) < z.im from hz).le)]
    rw [← Complex.exp_nat_mul]
    have : ((2 : ℕ) : ℂ) * ((L (cayley z) + Complex.log (E 0)) / 2) = L (cayley z) + Complex.log (E 0) := by
      push_cast; ring
    rw [this, Complex.exp_add, Complex.exp_log E0, ← Ec _ mz, hE]
    simp only
    rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul, e1]

/-- The image of the half plane under an injective holomorphic map is not the whole plane. -/
lemma not_onto (f : ℂ → ℂ) (hfd : DifferentiableOn ℂ f H) (hfi : InjOn f H) (hon : f '' H = univ) : False := by
  set U : TopologicalSpace.Opens ℂ := ⟨H, isOpen_H⟩ with hU
  have hb : IsConformalBijection f (U : Set ℂ) ((⊤ : TopologicalSpace.Opens ℂ) : Set ℂ) :=
    ⟨hfd, fun _ _ => mem_univ _, hfi, fun y _ => (hon ▸ mem_univ y : y ∈ f '' H)⟩
  have inv := SupercriticalConformalCovariance.GM24.isConformalBijection_invFunOn hb
  set φ := Function.invFunOn f (U : Set ℂ) with hφ
  have mH : ∀ w, φ w ∈ H := fun w => inv.2.mapsTo (mem_univ w)
  have fφ : ∀ w, f (φ w) = w := fun w =>
    Function.invFunOn_eq (show ∃ a ∈ (U : Set ℂ), f a = w from (hon ▸ mem_univ w : w ∈ f '' H))
  have ne : ∀ w, φ w + I ≠ 0 := fun w =>
    QuantumZipper.CA.add_I_ne_zero_of_im_nonneg (show (0 : ℝ) < (φ w).im from mH w).le
  have d : Differentiable ℂ (cayley ∘ φ) := fun w =>
    (QuantumZipper.CA.differentiableAt_cayley (ne w)).comp w
      (inv.1.differentiableAt (by
        change univ ∈ 𝓝 w
        exact univ_mem))
  have bd : Bornology.IsBounded (range (cayley ∘ φ)) :=
    isBounded_ball.subset (range_subset_iff.2 fun w => QuantumZipper.CA.cayley_mem_ball (mH w))
  have e := d.apply_eq_apply_of_bounded bd 0 1
  have e2 : φ 0 = φ 1 := by
    have := congrArg cayleyInv e
    simpa only [Function.comp_apply, QuantumZipper.CA.cayleyInv_cayley (ne _)] using this
  exact zero_ne_one ((fφ 0).symm.trans ((congrArg f e2).trans (fφ 1)))

lemma closed_curve (c : ℝ → ℂ) (hc : ContinuousOn c (Ici 0)) (ht : Tendsto (fun t => ‖c t‖) atTop atTop) :
    IsClosed (c '' Ici 0) := by
  refine isClosed_of_closure_subset fun w hw => ?_
  obtain ⟨T, hT⟩ := eventually_atTop.1 (ht.eventually_ge_atTop (‖w‖ + 1))
  set T' := max T 0 with hT'
  have cov : c '' Ici 0 ⊆ c '' Icc 0 T' ∪ {v | ‖w‖ + 1 ≤ ‖v‖} := by
    rintro _ ⟨t, t0, rfl⟩
    rcases le_total t T' with h | h
    · exact Or.inl ⟨t, ⟨t0, h⟩, rfl⟩
    · exact Or.inr (hT t ((le_max_left _ _).trans h))
  have cl1 : IsClosed (c '' Icc 0 T') :=
    (isCompact_Icc.image_of_continuousOn (hc.mono Icc_subset_Ici_self)).isClosed
  have cl2 : IsClosed {v : ℂ | ‖w‖ + 1 ≤ ‖v‖} := isClosed_le continuous_const continuous_norm
  rcases closure_minimal cov (cl1.union cl2) hw with h | h
  · exact image_mono Icc_subset_Ici_self h
  · exact absurd (show ‖w‖ + 1 ≤ ‖w‖ from h) (by linarith)

/-- Parts of the half plane cut out by the distance from a real centre are connected. -/
lemma polar (c : ℝ) {J : Set ℝ} (hJ : IsPreconnected J) (J0 : J ⊆ Ioi 0) :
    IsPreconnected {z : ℂ | z ∈ H ∧ ‖z - c‖ ∈ J} := by
  have e : {z : ℂ | z ∈ H ∧ ‖z - c‖ ∈ J} =
      (fun p : ℝ × ℝ => (c : ℂ) + p.1 * Complex.exp (p.2 * I)) '' (J ×ˢ Ioo 0 π) := by
    ext z
    constructor
    · rintro ⟨hz, hn⟩
      have him : 0 < (z - c).im := by simpa using (show (0 : ℝ) < z.im from hz)
      refine ⟨(‖z - c‖, arg (z - c)), ⟨hn, ?_, ?_⟩, ?_⟩
      · refine lt_of_le_of_ne (arg_nonneg_iff.2 him.le) fun h => ?_
        exact him.ne' (arg_eq_zero_iff.1 h.symm).2
      · exact arg_lt_pi_iff.2 (Or.inr him.ne')
      · simp only [norm_mul_exp_arg_mul_I]
        ring
    · rintro ⟨⟨r, t⟩, ⟨hr, ht⟩, rfl⟩
      have r0 : (0 : ℝ) < r := J0 hr
      constructor
      · change 0 < ((c : ℂ) + r * Complex.exp (t * I)).im
        simp [Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_re]
        exact mul_pos r0 (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2)
      · change ‖(c : ℂ) + r * Complex.exp (t * I) - c‖ ∈ J
        rw [add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_real,
          Real.norm_of_nonneg r0.le]
        exact hr
  rw [e]
  exact (hJ.prod isPreconnected_Ioo).image _ (by fun_prop : Continuous fun p : ℝ × ℝ =>
    (c : ℂ) + p.1 * Complex.exp (p.2 * I)).continuousOn

lemma re_between {c ρ : ℝ} (ρ0 : 0 ≤ ρ) {z : ℂ} (hz : z ∈ H) (h : ‖z - c‖ ≤ ρ) : c - ρ < z.re ∧ z.re < c + ρ := by
  have him : (0 : ℝ) < z.im := hz
  have h2 : ‖z - c‖ ^ 2 = (z.re - c) ^ 2 + z.im ^ 2 := by
    rw [← normSq_eq_norm_sq, normSq_apply]
    simp only [sub_re, ofReal_re, sub_im, ofReal_im, sub_zero]
    ring
  have h3 : (z.re - c) ^ 2 < ρ ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) h 2
    nlinarith
  have := abs_lt_of_sq_lt_sq h3 ρ0
  rw [abs_lt] at this
  exact ⟨by linarith, by linarith⟩

lemma far {c ρ : ℝ} (ρ0 : 0 ≤ ρ) {z : ℂ} (h : ρ < |z.re - c|) : ρ < ‖z - c‖ :=
  h.trans_le (by simpa using abs_re_le_norm (z - c))

/-- A cross cut from a boundary value back to the same boundary value separates its two sides. -/
lemma cross_cut {G Gt : ℂ → ℂ} (Gd : DifferentiableOn ℂ G H) (Gi : InjOn G H) (G0 : ∀ z ∈ H, G z ≠ 0)
    (Gtc : ContinuousOn Gt QuantumZipper.Hbar) (GtG : ∀ z ∈ H, Gt z = G z) {l r : ℝ} (lr : l < r)
    (hl : Gt l = 0) (hr : Gt r = 0) {c ρ : ℝ} (hc : c = (l + r) / 2) (hρ : ρ = (r - l) / 2) :
    ∃ x1 x2 : ℂ, let Γ := insert 0 (G '' {z | z ∈ H ∧ ‖z - c‖ = ρ})
      Disjoint (connectedComponentIn Γᶜ x1) (connectedComponentIn Γᶜ x2) ∧
      G '' {z | z ∈ H ∧ ‖z - c‖ < ρ} ⊆ connectedComponentIn Γᶜ x1 ∧
      G '' {z | z ∈ H ∧ ρ < ‖z - c‖} ⊆ connectedComponentIn Γᶜ x2 ∧
      closure (connectedComponentIn Γᶜ x1) ⊆ connectedComponentIn Γᶜ x1 ∪ Γ := by
  have ρ0 : 0 < ρ := by rw [hρ]; linarith
  set A := {z : ℂ | z ∈ H ∧ ‖z - c‖ = ρ} with hA
  set D := {z : ℂ | z ∈ H ∧ ‖z - c‖ < ρ} with hD
  set W := {z : ℂ | z ∈ H ∧ ρ < ‖z - c‖} with hW
  set Γ := insert 0 (G '' A) with hΓ
  set pt : ℝ → ℂ := fun θ => (c : ℂ) + ρ * Complex.exp ((θ / 2 : ℝ) * I) with hpt
  set φ : ℝ → ℂ := fun θ => Gt (pt θ) with hφ
  have ptim : ∀ θ, (pt θ).im = ρ * Real.sin (θ / 2) := fun θ => by
    simp only [hpt, add_im, ofReal_im, zero_add, im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  have ptn : ∀ θ, ‖pt θ - c‖ = ρ := fun θ => by
    simp only [hpt, add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_real,
      Real.norm_of_nonneg ρ0.le]
  have ptbar : ∀ θ ∈ Icc (0 : ℝ) (2 * π), pt θ ∈ QuantumZipper.Hbar := fun θ hθ => by
    change 0 ≤ (pt θ).im
    rw [ptim]
    exact mul_nonneg ρ0.le (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1]) (by linarith [hθ.2]))
  have ptA : ∀ θ ∈ Ioo (0 : ℝ) (2 * π), pt θ ∈ A := fun θ hθ => by
    refine ⟨?_, ptn θ⟩
    change 0 < (pt θ).im
    rw [ptim]
    exact mul_pos ρ0 (Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2]))
  have φ0 : φ 0 = 0 := by
    have : pt 0 = (r : ℂ) := by
      have e : c + ρ = r := by rw [hc, hρ]; ring
      simp only [hpt, zero_div, ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
      exact_mod_cast e
    simp only [hφ, this, hr]
  have φ2 : φ (2 * π) = 0 := by
    have : pt (2 * π) = (l : ℂ) := by
      have e : c - ρ = l := by rw [hc, hρ]; ring
      have h2 : (2 * π / 2 : ℝ) = π := by ring
      simp only [hpt, h2, Complex.exp_pi_mul_I, mul_neg, mul_one, ← sub_eq_add_neg]
      exact_mod_cast e
    simp only [hφ, this, hl]
  have φG : ∀ θ ∈ Ioo (0 : ℝ) (2 * π), φ θ = G (pt θ) := fun θ hθ => GtG _ (ptA θ hθ).1
  have φne : ∀ θ ∈ Ioo (0 : ℝ) (2 * π), φ θ ≠ 0 := fun θ hθ => (φG θ hθ) ▸ G0 _ (ptA θ hθ).1
  have φc : ContinuousOn φ (Icc 0 (2 * π)) :=
    Gtc.comp (by fun_prop : Continuous pt).continuousOn ptbar
  have inner : ∀ θ ∈ Ico (0 : ℝ) (2 * π), θ ≠ 0 → θ ∈ Ioo (0 : ℝ) (2 * π) := fun θ hθ h =>
    ⟨lt_of_le_of_ne hθ.1 (Ne.symm h), hθ.2⟩
  have φinj : InjOn φ (Ico 0 (2 * π)) := by
    intro a ha b hb e
    rcases eq_or_ne a 0 with a0 | a0 <;> rcases eq_or_ne b 0 with b0 | b0
    · rw [a0, b0]
    · rw [a0, φ0] at e
      exact absurd e.symm (φne b (inner b hb b0))
    · rw [b0, φ0] at e
      exact absurd e (φne a (inner a ha a0))
    · have ia := inner a ha a0
      have ib := inner b hb b0
      rw [φG a ia, φG b ib] at e
      have e2 := Gi (ptA a ia).1 (ptA b ib).1 e
      have e3 := congrArg Complex.re e2
      simp only [hpt, add_re, ofReal_re, re_ofReal_mul, Complex.exp_ofReal_mul_I_re] at e3
      have e4 : Real.cos (a / 2) = Real.cos (b / 2) := mul_left_cancel₀ ρ0.ne' (add_left_cancel e3)
      have := Real.injOn_cos ⟨by linarith [ha.1], by linarith [ha.2]⟩ ⟨by linarith [hb.1], by linarith [hb.2]⟩ e4
      linarith
  have φΓ : φ '' Ico 0 (2 * π) = Γ := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨θ, hθ, rfl⟩
      rcases eq_or_ne θ 0 with h | h
      · rw [h, φ0]
        exact mem_insert _ _
      · have i := inner θ hθ h
        rw [φG θ i]
        exact mem_insert_of_mem _ (mem_image_of_mem _ (ptA θ i))
    · refine insert_subset ⟨0, ⟨le_rfl, Real.two_pi_pos⟩, φ0⟩ ?_
      rintro _ ⟨z, ⟨hz, hn⟩, rfl⟩
      have him : 0 < (z - c).im := by simpa using (show (0 : ℝ) < z.im from hz)
      have a0 : 0 < arg (z - c) := lt_of_le_of_ne (arg_nonneg_iff.2 him.le) fun h =>
        him.ne' (arg_eq_zero_iff.1 h.symm).2
      have aπ : arg (z - c) < π := arg_lt_pi_iff.2 (Or.inr him.ne')
      have mem : 2 * arg (z - c) ∈ Ioo (0 : ℝ) (2 * π) := ⟨by linarith, by linarith⟩
      have e : pt (2 * arg (z - c)) = z := by
        have h2 : (2 * arg (z - c) / 2 : ℝ) = arg (z - c) := by ring
        simp only [hpt, h2, ← hn, norm_mul_exp_arg_mul_I]
        ring
      exact ⟨_, ⟨mem.1.le, mem.2⟩, by rw [φG _ mem, e]⟩
  have : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
  set f : AddCircle (2 * π) → ℂ := AddCircle.liftIco (2 * π) 0 φ with hf
  have fc : Continuous f := AddCircle.liftIco_zero_continuous (by rw [φ0, φ2]) φc
  have fv : ∀ θ ∈ Ico (0 : ℝ) (2 * π), f θ = φ θ := fun θ hθ =>
    AddCircle.liftIco_coe_apply (by rwa [zero_add])
  have rep : ∀ x : AddCircle (2 * π), ∃ θ ∈ Ico (0 : ℝ) (2 * π), (θ : AddCircle (2 * π)) = x := fun x => by
    refine ⟨(AddCircle.equivIco (2 * π) 0 x : ℝ), ?_, AddCircle.coe_equivIco⟩
    have := (AddCircle.equivIco (2 * π) 0 x).2
    exact ⟨this.1, this.2.trans_eq (zero_add _)⟩
  have finj : Function.Injective f := by
    intro x y e
    obtain ⟨a, ha, rfl⟩ := rep x
    obtain ⟨b, hb, rfl⟩ := rep y
    rw [fv a ha, fv b hb] at e
    rw [φinj ha hb e]
  have frange : range f = Γ := by
    rw [← φΓ]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      obtain ⟨a, ha, rfl⟩ := rep x
      exact ⟨a, ha, (fv a ha).symm⟩
    · rintro _ ⟨a, ha, rfl⟩
      exact ⟨a, fv a ha⟩
  set e : AddCircle (2 * π) ≃ₜ Circle := AddCircle.homeomorphCircle Real.two_pi_pos.ne' with he
  have jc : LQGMetric.JordanMap.IsJordanCurve Γ := by
    set γ : ℂ → ℂ := fun w => if h : w ∈ sphere (0 : ℂ) 1 then
      f (e.symm ⟨w, mem_sphere_zero_iff_norm.1 h |> fun n => by simpa [Submonoid.unitSphere] using n⟩) else 0 with hγ
    set ι : sphere (0 : ℂ) 1 → Circle := fun w => ⟨w.1, by simpa [Submonoid.unitSphere] using w.2⟩ with hι
    have res : (sphere (0 : ℂ) 1).domRestrict γ = fun w => f (e.symm (ι w)) := by
      funext w
      simp only [Set.domRestrict_apply, hγ, dif_pos w.2]
      rfl
    have ιc : Continuous ι := continuous_subtype_val.subtype_mk _
    have ιi : Function.Injective ι := fun a b h => Subtype.ext (congrArg (fun z : Circle => (z : ℂ)) h)
    have ιs : Function.Surjective ι := fun z => ⟨⟨(z : ℂ), mem_sphere_zero_iff_norm.2 (Circle.norm_coe z)⟩, rfl⟩
    refine ⟨γ, ?_, ?_, ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict, res]
      exact fc.comp (e.symm.continuous.comp ιc)
    · intro a ha b hb h
      have h' : f (e.symm (ι ⟨a, ha⟩)) = f (e.symm (ι ⟨b, hb⟩)) := by
        have h1 := congrFun res ⟨a, ha⟩
        have h2 := congrFun res ⟨b, hb⟩
        simp only [Set.domRestrict_apply] at h1 h2
        rw [← h1, ← h2]
        exact h
      exact congrArg Subtype.val (ιi (e.symm.injective (finj h')))
    · rw [← image_univ.trans (Subtype.range_coe (s := sphere (0 : ℂ) 1)), image_image]
      have : (fun w : sphere (0 : ℂ) 1 => γ w) = fun w => f (e.symm (ι w)) := res
      rw [this, image_univ, ← frange]
      exact (e.symm.surjective.comp ιs).range_comp f
  obtain ⟨x1, hx1, x0, hx0, _, _, dj, cover, fr1, fr0⟩ := InteractingSLE.jordan_curve_components jc
  have notΓ : ∀ z ∈ H, z ∉ A → G z ∉ Γ := by
    rintro z hz hzA (h | ⟨a, ha, h⟩)
    · exact G0 z hz h
    · exact hzA ((Gi ha.1 hz h) ▸ ha)
  have DΓ : G '' D ⊆ Γᶜ := by
    rintro _ ⟨z, hz, rfl⟩
    exact notΓ z hz.1 fun h => hz.2.ne h.2
  have WΓ : G '' W ⊆ Γᶜ := by
    rintro _ ⟨z, hz, rfl⟩
    exact notΓ z hz.1 fun h => hz.2.ne' h.2
  have Dc : IsPreconnected (G '' D) := by
    refine IsPreconnected.image ?_ _ (Gd.continuousOn.mono fun z hz => hz.1)
    have : D = {z : ℂ | z ∈ H ∧ ‖z - c‖ ∈ Ioo 0 ρ} := by
      ext z
      refine and_congr_right fun hz => ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
      refine norm_pos_iff.2 (sub_ne_zero.2 fun e => ?_)
      have him : (0 : ℝ) < z.im := hz
      rw [e, ofReal_im] at him
      exact lt_irrefl _ him
    rw [this]
    exact polar c isPreconnected_Ioo fun t ht => ht.1
  have Wc : IsPreconnected (G '' W) :=
    (polar c isPreconnected_Ioi fun t ht => ρ0.trans ht).image _ (Gd.continuousOn.mono fun z hz => hz.1)
  -- a piece which is preconnected and misses the curve lies in one of the two sides
  have side : ∀ T : Set ℂ, IsPreconnected T → T ⊆ Γᶜ → T.Nonempty →
      T ⊆ connectedComponentIn Γᶜ x1 ∨ T ⊆ connectedComponentIn Γᶜ x0 := by
    rintro T Tc TΓ ⟨t, ht⟩
    have m := TΓ ht
    rw [cover] at m
    rcases m with m | m
    · left
      rw [connectedComponentIn_eq m]
      exact Tc.subset_connectedComponentIn ht TΓ
    · right
      rw [connectedComponentIn_eq m]
      exact Tc.subset_connectedComponentIn ht TΓ
  have half : ∀ s : ℝ, 0 < s → ((c : ℂ) + s * I) ∈ H ∧ ‖(c : ℂ) + s * I - c‖ = s := fun s s0 => by
    constructor
    · change 0 < ((c : ℂ) + s * I).im
      simpa using s0
    · rw [add_sub_cancel_left, norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg s0.le]
  have Dne : (G '' D).Nonempty := by
    obtain ⟨h1, h2⟩ := half (ρ / 2) (by positivity)
    exact ⟨_, mem_image_of_mem G ⟨h1, by rw [h2]; linarith⟩⟩
  have Wne : (G '' W).Nonempty := by
    obtain ⟨h1, h2⟩ := half (2 * ρ) (by positivity)
    exact ⟨_, mem_image_of_mem G ⟨h1, by rw [h2]; linarith⟩⟩
  obtain ⟨qH, qn⟩ := half ρ ρ0
  set q : ℂ := (c : ℂ) + ρ * I with hq
  have qim : q.im = ρ := by simp [hq]
  have ballH : ball q ρ ⊆ H := fun z hz => by
    change 0 < z.im
    have h1 := (abs_im_le_norm (z - q)).trans_lt (mem_ball_iff_norm.1 hz)
    rw [sub_im, qim, abs_lt] at h1
    linarith [h1.1]
  have No : IsOpen (G '' ball q ρ) := open_image Gd Gi ballH isOpen_ball
  have meets : ∀ x : ℂ, frontier (connectedComponentIn Γᶜ x) = Γ →
      (connectedComponentIn Γᶜ x ∩ G '' D).Nonempty ∨ (connectedComponentIn Γᶜ x ∩ G '' W).Nonempty := by
    intro x fr
    have h1 : G q ∈ closure (connectedComponentIn Γᶜ x) := by
      refine frontier_subset_closure ?_
      rw [fr]
      exact mem_insert_of_mem _ (mem_image_of_mem _ ⟨qH, qn⟩)
    obtain ⟨y, ⟨z, hz, rfl⟩, hy⟩ := mem_closure_iff.1 h1 _ No (mem_image_of_mem _ (mem_ball_self ρ0))
    have yΓ := connectedComponentIn_subset _ _ hy
    rcases lt_trichotomy ‖z - c‖ ρ with h | h | h
    · exact Or.inl ⟨_, hy, mem_image_of_mem _ ⟨ballH hz, h⟩⟩
    · exact absurd (mem_insert_of_mem _ (mem_image_of_mem G (show z ∈ A from ⟨ballH hz, h⟩))) yΓ
    · exact Or.inr ⟨_, hy, mem_image_of_mem _ ⟨ballH hz, h⟩⟩
  have cl : ∀ x : ℂ, frontier (connectedComponentIn Γᶜ x) = Γ →
      closure (connectedComponentIn Γᶜ x) ⊆ connectedComponentIn Γᶜ x ∪ Γ := fun x fr => by
    rw [closure_eq_self_union_frontier, fr]
  have no : ∀ (P Q : Set ℂ), Disjoint P Q → G '' D ⊆ P → G '' W ⊆ P →
      ¬((Q ∩ G '' D).Nonempty ∨ (Q ∩ G '' W).Nonempty) := by
    rintro P Q d h1 h2 (⟨y, hy, h⟩ | ⟨y, hy, h⟩)
    · exact d.ne_of_mem (h1 h) hy rfl
    · exact d.ne_of_mem (h2 h) hy rfl
  rcases side _ Dc DΓ Dne with hD1 | hD0 <;> rcases side _ Wc WΓ Wne with hW1 | hW0
  · exact (no _ _ dj hD1 hW1 (meets x0 fr0)).elim
  · exact ⟨x1, x0, dj, hD1, hW0, cl x1 fr1⟩
  · exact ⟨x0, x1, dj.symm, hD0, hW1, cl x0 fr0⟩
  · exact (no _ _ dj.symm hD0 hW0 (meets x1 fr1)).elim

/-- A holomorphic function on the disc which vanishes on an arc of the circle vanishes at the centre. -/
lemma zero_of_arc {F : ℂ → ℂ} (Fd : DifferentiableOn ℂ F (ball 0 1)) (Fc : ContinuousOn F (closedBall 0 1))
    {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1) {ε : ℝ} (ε0 : 0 < ε) (h : ∀ w ∈ sphere (0 : ℂ) 1, ‖w - ζ‖ < ε → F w = 0) :
    F 0 = 0 := by
  have nz : ∀ w ∈ sphere (0 : ℂ) 1, ‖w‖ = 1 := fun w hw => mem_sphere_zero_iff_norm.1 hw
  have cov : sphere (0 : ℂ) 1 ⊆ ⋃ ω : sphere (0 : ℂ) 1, {w : ℂ | ‖(ω : ℂ) * w - ζ‖ < ε} := by
    intro w hw
    have w0 : w ≠ 0 := fun e => by
      have := nz w hw
      rw [e, norm_zero] at this
      exact zero_ne_one this
    have m : ζ / w ∈ sphere (0 : ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_div, nz ζ hζ, nz w hw, div_one]
    refine mem_iUnion.2 ⟨⟨_, m⟩, ?_⟩
    change ‖ζ / w * w - ζ‖ < ε
    rw [div_mul_cancel₀ _ w0, sub_self, norm_zero]
    exact ε0
  obtain ⟨T, hT⟩ := (isCompact_sphere (0 : ℂ) 1).elim_finite_subcover _
    (fun ω : sphere (0 : ℂ) 1 => isOpen_lt (by fun_prop : Continuous fun w : ℂ => ‖(ω : ℂ) * w - ζ‖)
      continuous_const) cov
  have maps : ∀ ω : sphere (0 : ℂ) 1, ∀ r : ℝ, ∀ w : ℂ, ‖w‖ < r → ‖(ω : ℂ) * w‖ < r := fun ω r w hw => by
    rwa [norm_mul, nz _ ω.2, one_mul]
  have mapsc : ∀ ω : sphere (0 : ℂ) 1, MapsTo (fun w : ℂ => (ω : ℂ) * w) (closedBall 0 1) (closedBall 0 1) :=
    fun ω w hw => by
      rw [mem_closedBall_zero_iff] at hw ⊢
      rwa [norm_mul, nz _ ω.2, one_mul]
  have mapso : ∀ ω : sphere (0 : ℂ) 1, MapsTo (fun w : ℂ => (ω : ℂ) * w) (ball 0 1) (ball 0 1) :=
    fun ω w hw => by
      rw [mem_ball_zero_iff] at hw ⊢
      exact maps ω 1 w hw
  set P : ℂ → ℂ := fun w => ∏ ω ∈ T, F ((ω : ℂ) * w) with hP
  have fd : ∀ ω : sphere (0 : ℂ) 1, DifferentiableOn ℂ (fun w => F ((ω : ℂ) * w)) (ball 0 1) := fun ω =>
    Fd.comp (differentiableOn_id.const_mul _) (mapso ω)
  have Pd : DifferentiableOn ℂ P (ball 0 1) := by
    have := DifferentiableOn.finset_prod (u := T) (s := ball (0 : ℂ) 1)
      (f := fun (ω : sphere (0 : ℂ) 1) (w : ℂ) => F ((ω : ℂ) * w)) fun ω _ => fd ω
    refine this.congr fun w _ => ?_
    simp only [hP, Finset.prod_apply]
  have Pc : ContinuousOn P (closedBall 0 1) :=
    continuousOn_finset_prod _ fun ω _ => Fc.comp (by fun_prop : Continuous fun w : ℂ => (ω : ℂ) * w).continuousOn
      (mapsc ω)
  have P0 : ∀ w ∈ ball (0 : ℂ) 1, P w = 0 := by
    intro w hw
    have hd : DiffContOnCl ℂ P (ball 0 1) := ⟨Pd, by rwa [closure_ball _ one_ne_zero]⟩
    have := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd (C := 0) (fun z hz => by
      rw [frontier_ball _ one_ne_zero] at hz
      obtain ⟨ω, hω, hz'⟩ := mem_iUnion₂.1 (hT hz)
      have m : (ω : ℂ) * z ∈ sphere (0 : ℂ) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_mul, nz _ ω.2, nz z hz, one_mul]
      have : P z = 0 := Finset.prod_eq_zero hω (h _ m hz')
      rw [this, norm_zero]) (subset_closure hw)
    exact norm_le_zero_iff.1 this
  have m0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have an : ∀ ω : sphere (0 : ℂ) 1, AnalyticAt ℂ (fun w => F ((ω : ℂ) * w)) 0 := fun ω =>
    (fd ω).analyticAt (isOpen_ball.mem_nhds m0)
  have one : ∃ ω ∈ T, ∀ᶠ w in 𝓝 (0 : ℂ), F ((ω : ℂ) * w) = 0 := by
    by_contra hc
    push Not at hc
    have ne : ∀ ω ∈ T, ∀ᶠ w in 𝓝[≠] (0 : ℂ), F ((ω : ℂ) * w) ≠ 0 := fun ω hω =>
      (an ω).eventually_eq_zero_or_eventually_ne_zero.resolve_left fun h0 =>
        (hc ω hω) (h0.mono fun w h => not_not_intro h)
    have h1 := (eventually_all_finset T).2 ne
    have h2 : ∀ᶠ w in 𝓝[≠] (0 : ℂ), P w = 0 :=
      nhdsWithin_le_nhds (mem_of_superset (isOpen_ball.mem_nhds m0) P0)
    obtain ⟨w, a, b⟩ := (h1.and h2).exists
    obtain ⟨ω, hω, h0⟩ := Finset.prod_eq_zero_iff.1 b
    exact a ω hω h0
  obtain ⟨ω, _, hω⟩ := one
  have F0 : ∀ᶠ v in 𝓝 (0 : ℂ), F v = 0 := by
    have ω0 : (ω : ℂ) ≠ 0 := fun e => by
      have := nz _ ω.2
      rw [e, norm_zero] at this
      exact zero_ne_one this
    have t : Tendsto (fun v : ℂ => (ω : ℂ)⁻¹ * v) (𝓝 0) (𝓝 0) := by
      have := (by fun_prop : Continuous fun v : ℂ => (ω : ℂ)⁻¹ * v).tendsto 0
      rwa [mul_zero] at this
    filter_upwards [t.eventually hω] with v hv
    rwa [← mul_assoc, mul_inv_cancel₀ ω0, one_mul] at hv
  exact (Fd.analyticOnNhd isOpen_ball).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball _ _).isPreconnected m0 F0 m0

lemma norm_cayley_ofReal (x : ℝ) : ‖cayley (x : ℂ)‖ = 1 := by
  have h : (x : ℂ) - I = (starRingEnd ℂ) ((x : ℂ) + I) := by simp [sub_eq_add_neg]
  rw [QuantumZipper.CA.cayley, norm_div, h, Complex.norm_conj,
    div_self (norm_ne_zero_iff.2 (QuantumZipper.CA.add_I_ne_zero_of_im_nonneg (by simp)))]

end FiniteLimits

open SupercriticalConformalCovariance (IsConformalBijection)
open QuantumZipper.CA (cayley cayleyInv)

open FiniteLimits SupercriticalConformalCovariance in
/-- A conformal map of the half plane onto a component of the complement of finitely many curves to infinity has a
finite limit at every real point outside a countable set. -/
theorem finite_limits {k : ℕ} (η : Fin k → ℝ → ℂ) (hc : ∀ i, ContinuousOn (η i) (Ici 0))
    (ht : ∀ i, Tendsto (fun t => ‖η i t‖) atTop atTop) (f : ℂ → ℂ) (hfd : DifferentiableOn ℂ f H) (hfi : InjOn f H)
    (hV : ∃ z ∉ ⋃ i, η i '' Ici 0, f '' H = connectedComponentIn (⋃ i, η i '' Ici 0)ᶜ z) :
    ∃ E : Set ℝ, E.Countable ∧
      ∀ x ∉ E, ∃ w : ℂ, Tendsto f (𝓝[H] (x : ℂ)) (𝓝 w) ∧ w ∈ ⋃ i, η i '' Ici 0 := by
  obtain ⟨z, hz, hV⟩ := hV
  set K := ⋃ i, η i '' Ici 0 with hK
  rcases Nat.eq_zero_or_pos k with k0 | kpos
  · have : IsEmpty (Fin k) := by rw [k0]; infer_instance
    have e : K = ∅ := by rw [hK]; exact iUnion_of_empty _
    rw [e, compl_empty, connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ] at hV
    exact (not_onto f hfd hfi hV).elim
  set i0 : Fin k := ⟨0, kpos⟩ with hi0
  have Kc : IsClosed K := isClosed_iUnion_of_finite fun i => closed_curve _ (hc i) (ht i)
  set V := f '' H with hVd
  have Vo : IsOpen V := by
    rw [hV]
    exact Kc.isOpen_compl.connectedComponentIn
  have VK : V ⊆ Kᶜ := by
    rw [hV]
    exact connectedComponentIn_subset _ _
  have zV : z ∈ V := by
    rw [hV]
    exact mem_connectedComponentIn hz
  have closV : ∀ v ∈ closure V, v ∉ K → v ∈ V := by
    intro v hv hvK
    have Vc : IsPreconnected V := by
      rw [hV]
      exact isPreconnected_connectedComponentIn
    have h1 : IsPreconnected (insert v V) :=
      Vc.subset_closure (subset_insert _ _) (insert_subset hv subset_closure)
    have h2 := h1.subset_connectedComponentIn (mem_insert_of_mem v zV) (insert_subset (mem_compl hvK) VK)
    rw [← hV] at h2
    exact h2 (mem_insert _ _)
  set a : ℂ := η i0 0 with ha
  have aK : a ∈ K := mem_iUnion.2 ⟨i0, 0, self_mem_Ici, rfl⟩
  obtain ⟨g, gd, gsq⟩ := sqrt_H (fun p => f p - a) (hfd.sub_const a) fun p hp h => by
    rw [sub_eq_zero] at h
    exact VK (mem_image_of_mem f hp) (h ▸ aK)
  have gf : ∀ p ∈ H, g p ^ 2 + a = f p := fun p hp => by rw [gsq p hp, sub_add_cancel]
  have gi : InjOn g H := fun p hp q hq e => hfi hp hq (by rw [← gf p hp, ← gf q hq, e])
  have dj : ∀ p ∈ H, ∀ q ∈ H, g p ≠ -g q := by
    intro p hp q hq e
    have h1 : p = q := hfi hp hq (by rw [← gf p hp, ← gf q hq, e, neg_sq])
    subst h1
    have g0 : g p = 0 := by
      have : g p + g p = 0 := by
        nth_rewrite 2 [e]
        exact add_neg_cancel _
      exact add_self_eq_zero.1 this
    have := gf p hp
    rw [g0, zero_pow two_ne_zero, zero_add] at this
    exact VK (mem_image_of_mem f hp) (this ▸ aK)
  set K' : Set ℂ := {w | w ^ 2 + a ∈ K} with hK'
  have K'c : IsClosed K' := Kc.preimage (by fun_prop : Continuous fun w : ℂ => w ^ 2 + a)
  set W := g '' H with hW
  have Wo : IsOpen W := open_image gd gi Subset.rfl isOpen_H
  have WK : W ⊆ K'ᶜ := by
    rintro _ ⟨p, hp, rfl⟩ h
    change g p ^ 2 + a ∈ K at h
    rw [gf p hp] at h
    exact VK (mem_image_of_mem f hp) h
  set N : Set ℂ := Neg.neg '' W with hN
  have No : IsOpen N := isOpenMap_neg ℂ W Wo
  have gW : W = connectedComponentIn K'ᶜ (g I) := by
    have gI : g I ∈ W := mem_image_of_mem g I_mem
    refine Subset.antisymm ((convex_H.isPreconnected.image g gd.continuousOn).subset_connectedComponentIn gI WK) ?_
    refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset Wo
      ⟨g I, mem_connectedComponentIn (WK gI), gI⟩ ?_
    rintro w ⟨hw, hwR⟩
    have wK : w ∉ K' := connectedComponentIn_subset _ _ hwR
    have h1 : w ^ 2 + a ∈ closure V := by
      refine map_mem_closure (f := fun w : ℂ => w ^ 2 + a) (by fun_prop) hw ?_
      rintro _ ⟨p, hp, rfl⟩
      change g p ^ 2 + a ∈ V
      rw [gf p hp]
      exact mem_image_of_mem f hp
    obtain ⟨q, hq, e⟩ := closV _ h1 wK
    have e2 : g q ^ 2 = w ^ 2 := by
      rw [← gf q hq] at e
      exact add_right_cancel e
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 e2 with h | h
    · exact h ▸ mem_image_of_mem g hq
    · have wN : w ∈ N := ⟨g q, mem_image_of_mem g hq, by rw [h, neg_neg]⟩
      obtain ⟨y, ⟨_, ⟨p1, hp1, rfl⟩, rfl⟩, p2, hp2, e3⟩ := mem_closure_iff.1 hw _ No wN
      exact absurd e3 (dj p2 hp2 p1 hp1)
  set b : ℂ := -g I with hb
  have bN : b ∈ N := ⟨g I, mem_image_of_mem g I_mem, rfl⟩
  obtain ⟨δ, δ0, hδ⟩ := Metric.isOpen_iff.1 No b bN
  have NK : N ⊆ K'ᶜ := by
    rintro _ ⟨y, hy, rfl⟩ h
    change (-y) ^ 2 + a ∈ K at h
    rw [neg_sq] at h
    exact WK hy h
  have away : ∀ p ∈ H, δ ≤ ‖g p - b‖ := by
    intro p hp
    by_contra h
    obtain ⟨_, ⟨q, hq, rfl⟩, e⟩ := hδ (mem_ball_iff_norm.2 (not_le.1 h))
    exact dj p hp q hq e.symm
  have gb : ∀ p ∈ H, g p - b ≠ 0 := fun p hp h => by
    have := away p hp
    rw [h, norm_zero] at this
    linarith
  have bK : b ∉ K' := NK bN
  have Kb : ∀ w ∈ K', w - b ≠ 0 := fun w hw h => bK (by rwa [sub_eq_zero.1 h] at hw)
  set G : ℂ → ℂ := fun p => (g p - b)⁻¹ with hG
  have G0 : ∀ p ∈ H, G p ≠ 0 := fun p hp => inv_ne_zero (gb p hp)
  have back : ∀ p : ℂ, b + (G p)⁻¹ = g p := fun p => by
    simp only [hG, inv_inv]
    ring
  have Gd : DifferentiableOn ℂ G H := (gd.sub_const b).inv gb
  have Gi : InjOn G H := fun p hp q hq e => gi hp hq (by rw [← back p, ← back q, e])
  set O := G '' H with hO
  have Oo : IsOpen O := open_image Gd Gi Subset.rfl isOpen_H
  have Ob : Bornology.IsBounded O := by
    refine isBounded_iff_forall_norm_le.2 ⟨δ⁻¹, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    simp only [hG, norm_inv]
    exact inv_anti₀ δ0 (away p hp)
  -- the curves in the new chart
  have path : ∀ i, ∃ s : ℝ → ℂ, Continuous s ∧ ∀ t, s t ^ 2 = η i (max t 0) - a := fun i =>
    sqrt_path _ (((hc i).comp_continuous (continuous_id.max continuous_const) fun t => show (0 : ℝ) ≤ max t 0 from le_max_right _ _).sub
      continuous_const)
  choose s sc ssq using path
  set ε : Bool → ℂ := fun e => if e then 1 else -1 with hε
  have ε2 : ∀ e, ε e ^ 2 = 1 := fun e => by cases e <;> simp [hε]
  have εn : ∀ e, ‖ε e‖ = 1 := fun e => by cases e <;> simp [hε]
  set σ : Fin k × Bool → ℝ → ℂ := fun j t => ε j.2 * s j.1 t with hσ
  have σsq : ∀ j t, σ j t ^ 2 + a = η j.1 (max t 0) := fun j t => by
    simp only [hσ, mul_pow, ε2, one_mul, ssq, sub_add_cancel]
  have σK : ∀ j t, σ j t ∈ K' := fun j t => by
    change σ j t ^ 2 + a ∈ K
    rw [σsq]
    exact mem_iUnion.2 ⟨j.1, mem_image_of_mem _ (show max t 0 ∈ Ici (0 : ℝ) from (le_max_right t 0 : (0 : ℝ) ≤ max t 0))⟩
  have ofK : ∀ w ∈ K', ∃ j, ∃ t, 0 ≤ t ∧ w = σ j t := by
    intro w hw
    obtain ⟨i, t, t0, e⟩ := mem_iUnion.1 (show w ^ 2 + a ∈ K from hw)
    have e2 : w ^ 2 = s i t ^ 2 := by
      rw [ssq, max_eq_left t0, e, add_sub_cancel_right]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 e2 with h | h
    · exact ⟨(i, true), t, t0, by simp [hσ, hε, h]⟩
    · exact ⟨(i, false), t, t0, by simp [hσ, hε, h]⟩
  set T : Fin k × Bool → ℝ → ℂ := fun j t => (σ j t - b)⁻¹ with hT
  have T0 : ∀ j t, T j t ≠ 0 := fun j t => inv_ne_zero (Kb _ (σK j t))
  have Tc : ∀ j, Continuous (T j) := fun j =>
    ((continuous_const.mul (sc j.1)).sub continuous_const).inv₀ fun t => Kb _ (σK j t)
  have Tlim : ∀ j, Tendsto (T j) atTop (𝓝 0) := by
    intro j
    have big : Tendsto (fun t => ‖σ j t - b‖) atTop atTop := by
      refine tendsto_atTop.2 fun R => ?_
      filter_upwards [(ht j.1).eventually_ge_atTop ((|R| + ‖b‖) ^ 2 + ‖a‖), eventually_ge_atTop 0] with t h t0
      have h1 : ‖σ j t‖ ^ 2 = ‖η j.1 t - a‖ := by
        have e := σsq j t
        rw [max_eq_left t0] at e
        rw [← norm_pow, ← e, add_sub_cancel_right]
      have h2 : (|R| + ‖b‖) ^ 2 ≤ ‖σ j t‖ ^ 2 := by
        rw [h1]
        linarith [norm_sub_norm_le (η j.1 t) a]
      have h3 := (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1 h2
      linarith [norm_sub_norm_le (σ j t) b, le_abs_self R]
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [hT, norm_inv]
    exact tendsto_inv_atTop_zero.comp big
  set ψ : Fin k × Bool → ℝ → ℂ := fun j τ => if τ < 1 then T j (τ / (1 - τ)) else 0 with hψ
  have ψc : ∀ j, ContinuousOn (ψ j) (Icc 0 1) := by
    intro j τ hτ
    rcases lt_or_eq_of_le hτ.2 with h | h
    · have c1 : ContinuousAt (fun τ => T j (τ / (1 - τ))) τ :=
        (Tc j).continuousAt.comp (continuousAt_id.div (continuousAt_const.sub continuousAt_id)
          (sub_pos.2 h).ne')
      refine (c1.congr ?_).continuousWithinAt
      filter_upwards [Iio_mem_nhds h] with u hu
      simp only [hψ, if_pos (show u < 1 from hu)]
    · subst h
      have v : ψ j 1 = 0 := by simp [hψ]
      have sub : Icc (0 : ℝ) 1 ⊆ insert 1 (Iio 1) := fun u hu => by
        rcases lt_or_eq_of_le hu.2 with h | h
        · exact Or.inr h
        · exact Or.inl h
      refine ContinuousWithinAt.mono ?_ sub
      rw [continuousWithinAt_insert_self]
      change Tendsto (ψ j) (𝓝[<] 1) (𝓝 (ψ j 1))
      rw [v]
      have l1 : Tendsto (fun u : ℝ => 1 - u) (𝓝[<] 1) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have : Tendsto (fun u : ℝ => 1 - u) (𝓝 1) (𝓝 0) := by
            simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_id (x := 𝓝 (1 : ℝ)))
          exact this.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with u hu
          exact sub_pos.2 (show u < 1 from hu)
      have l2 : Tendsto (fun u : ℝ => u / (1 - u)) (𝓝[<] 1) atTop := by
        have := tendsto_atTop_add_const_right _ (-1 : ℝ) (tendsto_inv_nhdsGT_zero.comp l1)
        refine this.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with u hu
        have : (1 : ℝ) - u ≠ 0 := (sub_pos.2 (show u < 1 from hu)).ne'
        simp only [Function.comp_apply]
        field_simp
        ring
      refine ((Tlim j).comp l2).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u hu
      simp only [hψ, if_pos (show u < 1 from hu), Function.comp_apply]
  set C : Set ℂ := insert 0 ((fun w => (w - b)⁻¹) '' K') with hC
  set Φ : (Σ _ : Fin k × Bool, Icc (0 : ℝ) 1) → ℂ := fun x => ψ x.1 x.2 with hΦ
  have Φc : Continuous Φ := continuous_sigma fun j => (ψc j).restrict
  have half : ∀ t : ℝ, 0 ≤ t → ∃ τ ∈ Icc (0 : ℝ) 1, τ < 1 ∧ τ / (1 - τ) = t := by
    intro t t0
    have p : (0 : ℝ) < 1 + t := by linarith
    have l : t / (1 + t) < 1 := (div_lt_one p).2 (by linarith)
    refine ⟨t / (1 + t), ⟨by positivity, l.le⟩, l, ?_⟩
    field_simp
    ring
  have rΦ : range Φ = C := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨j, τ⟩, rfl⟩
      change ψ j τ ∈ C
      by_cases h : (τ : ℝ) < 1
      · simp only [hψ, if_pos h]
        exact mem_insert_of_mem _ ⟨_, σK j _, rfl⟩
      · simp only [hψ, if_neg h]
        exact mem_insert _ _
    · refine insert_subset ⟨⟨(i0, true), 1, right_mem_Icc.2 zero_le_one⟩, ?_⟩ ?_
      · change ψ (i0, true) 1 = 0
        simp [hψ]
      · rintro _ ⟨w, hw, rfl⟩
        obtain ⟨j, t, t0, rfl⟩ := ofK w hw
        obtain ⟨τ, hτ, h1, h2⟩ := half t t0
        refine ⟨⟨j, τ, hτ⟩, ?_⟩
        change ψ j τ = _
        simp only [hψ, if_pos h1, h2, hT]
  have Cc : IsCompact C := rΦ ▸ isCompact_range Φc
  have Cconn : IsConnected C := by
    have e : C = ⋃ j, ψ j '' Icc 0 1 := by
      rw [← rΦ]
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨⟨j, τ⟩, rfl⟩
        exact mem_iUnion.2 ⟨j, τ, τ.2, rfl⟩
      · refine iUnion_subset fun j => ?_
        rintro _ ⟨τ, hτ, rfl⟩
        exact ⟨⟨j, τ, hτ⟩, rfl⟩
    refine ⟨⟨0, mem_insert _ _⟩, ?_⟩
    rw [e]
    refine isPreconnected_iUnion ⟨0, mem_iInter.2 fun j => ⟨1, right_mem_Icc.2 zero_le_one, by simp [hψ]⟩⟩
      fun j => isPreconnected_Icc.image _ (ψc j)
  have Clc : LocallyConnectedSpace C := by
    have : LocallyPathConnectedSpace (Icc (0 : ℝ) 1) :=
      (isQuotientMap_projIcc (h := (zero_le_one : (0 : ℝ) ≤ 1))).locallyPathConnectedSpace
    have q : IsQuotientMap (rangeFactorization Φ) := by
      have cont : Continuous (rangeFactorization Φ) := Φc.subtype_mk _
      exact IsClosedMap.isQuotientMap cont.isClosedMap cont rangeFactorization_surjective
    have : LocallyPathConnectedSpace (range Φ) := q.locallyPathConnectedSpace
    rw [← rΦ]
    infer_instance
  have OC : O ⊆ Cᶜ := by
    rintro _ ⟨p, hp, rfl⟩ (h | ⟨w, hw, e⟩)
    · exact G0 p hp h
    · have : w = g p := by
        have := inv_injective (show (w - b)⁻¹ = (g p - b)⁻¹ from e)
        exact sub_left_injective this
      exact WK (mem_image_of_mem g hp) (this ▸ hw)
  have GI : G I ∈ O := mem_image_of_mem G I_mem
  have OR : O = connectedComponentIn Cᶜ (G I) := by
    refine Subset.antisymm ((convex_H.isPreconnected.image G Gd.continuousOn).subset_connectedComponentIn GI OC) ?_
    intro u hu
    have u0 : ∀ v ∈ connectedComponentIn Cᶜ (G I), v ≠ 0 := fun v hv e =>
      connectedComponentIn_subset _ _ hv (e ▸ mem_insert _ _)
    have nK : ∀ v ∈ connectedComponentIn Cᶜ (G I), b + v⁻¹ ∉ K' := fun v hv h => by
      refine connectedComponentIn_subset _ _ hv (mem_insert_of_mem _ ⟨_, h, ?_⟩)
      simp only [add_sub_cancel_left, inv_inv]
    set φ : ℂ → ℂ := fun v => b + v⁻¹ with hφ
    have pc : IsPreconnected (φ '' connectedComponentIn Cᶜ (G I)) :=
      isPreconnected_connectedComponentIn.image _ (continuousOn_const.add (continuousOn_inv₀.mono u0))
    have sub : φ '' connectedComponentIn Cᶜ (G I) ⊆ connectedComponentIn K'ᶜ (g I) := by
      refine pc.subset_connectedComponentIn ⟨G I, mem_connectedComponentIn (OC GI), back I⟩ ?_
      rintro _ ⟨v, hv, rfl⟩
      exact nK v hv
    rw [← gW] at sub
    obtain ⟨p, hp, e⟩ := sub (mem_image_of_mem φ hu)
    refine ⟨p, hp, ?_⟩
    simp only [hG, e, hφ, add_sub_cancel_left, inv_inv]
  have frlc : LocallyConnectedSpace (frontier O) := by
    have := (InteractingSLE.isLocallyConnected_frontier_of_peano Cc Cconn Clc (z := G I)
      (OC GI)).2.2
    rwa [← OR] at this
  have frC : frontier O ⊆ C := fun w hw => by
    rw [OR] at hw
    simpa using InteractingSLE.frontier_connectedComponentIn_subset_compl Cc.isClosed.isOpen_compl _ hw
  -- the boundary values
  set F : ℂ → ℂ := G ∘ cayleyInv with hF
  have ne1 : ∀ w ∈ ball (0 : ℂ) 1, w ≠ 1 := fun w hw e => by
    rw [e, mem_ball_zero_iff, norm_one] at hw
    exact lt_irrefl _ hw
  have cne : ∀ p ∈ H, p + I ≠ 0 := fun p hp =>
    QuantumZipper.CA.add_I_ne_zero_of_im_nonneg (show (0 : ℝ) < p.im from hp).le
  have Fb : IsConformalBijection F (ball 0 1) O := by
    refine ⟨Gd.comp (fun w hw => (QuantumZipper.CA.differentiableAt_cayleyInv (ne1 w hw)).differentiableWithinAt)
      fun w hw => QuantumZipper.CA.cayleyInv_mem_H hw, fun w hw => ?_, ?_, ?_⟩
    · exact mem_image_of_mem G (QuantumZipper.CA.cayleyInv_mem_H hw)
    · intro u hu v hv e
      have e2 := Gi (QuantumZipper.CA.cayleyInv_mem_H hu) (QuantumZipper.CA.cayleyInv_mem_H hv)
        (show G (cayleyInv u) = G (cayleyInv v) from e)
      have := congrArg cayley e2
      rwa [QuantumZipper.CA.cayley_cayleyInv (ne1 u hu), QuantumZipper.CA.cayley_cayleyInv (ne1 v hv)] at this
    · rintro _ ⟨p, hp, rfl⟩
      refine ⟨cayley p, QuantumZipper.CA.cayley_mem_ball hp, ?_⟩
      simp only [hF, Function.comp_apply, QuantumZipper.CA.cayleyInv_cayley (cne p hp)]
  obtain ⟨Eq0, Pc, Pm⟩ := InteractingSLE.Sec6.continuousOn_extendFrom_ball Oo Ob frlc Fb
  set P := extendFrom (ball (0 : ℂ) 1) F with hP
  set Gt : ℂ → ℂ := fun p => P (cayley p) with hGt
  have Gtc : ContinuousOn Gt QuantumZipper.Hbar := by
    refine Pc.comp (QuantumZipper.CA.continuousOn_cayley.mono fun p hp => ?_)
      fun p hp => QuantumZipper.CA.cayley_mem_closedBall hp
    exact QuantumZipper.CA.ne_neg_I_iff.2 (QuantumZipper.CA.add_I_ne_zero_of_im_nonneg hp)
  have GtG : ∀ p ∈ H, Gt p = G p := fun p hp => by
    simp only [hGt, Eq0 (QuantumZipper.CA.cayley_mem_ball hp), hF, Function.comp_apply,
      QuantumZipper.CA.cayleyInv_cayley (cne p hp)]
  have Hbar_of : ∀ x : ℝ, (x : ℂ) ∈ QuantumZipper.Hbar := fun x => by
    change 0 ≤ (x : ℂ).im
    simp
  have sph : ∀ x : ℝ, cayley (x : ℂ) ∈ sphere (0 : ℂ) 1 := fun x =>
    mem_sphere_zero_iff_norm.2 (norm_cayley_ofReal x)
  have Gtfr : ∀ x : ℝ, Gt x ∈ frontier O := fun x => Pm (sph x)
  have HHbar : H ⊆ QuantumZipper.Hbar := QuantumZipper.H_subset_Hbar
  refine ⟨{x : ℝ | Gt x = 0}, ?_, fun x hx => ?_⟩
  swap
  · have mx : Gt x ≠ 0 := hx
    set m := Gt x with hm
    have tG : Tendsto G (𝓝[H] (x : ℂ)) (𝓝 m) := by
      refine (((Gtc (x : ℂ) (Hbar_of x)).mono HHbar).tendsto).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with p hp
      exact GtG p hp
    set w : ℂ := (b + m⁻¹) ^ 2 + a with hw
    have tf : Tendsto f (𝓝[H] (x : ℂ)) (𝓝 w) := by
      have := ((tendsto_const_nhds (x := b)).add (tG.inv₀ mx)).pow 2 |>.add_const a
      refine this.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with p hp
      rw [back, gf p hp]
    have nb : (𝓝[H] (x : ℂ)).NeBot := by
      refine mem_closure_iff_nhdsWithin_neBot.1 ?_
      have e : closure H = {p : ℂ | 0 ≤ p.im} := Complex.closure_setOf_lt_im 0
      rw [e]
      change 0 ≤ (x : ℂ).im
      simp
    refine ⟨w, tf, ?_⟩
    by_contra wK
    have wV : w ∈ closure V :=
      mem_closure_of_tendsto tf (eventually_nhdsWithin_of_forall fun p hp => mem_image_of_mem f hp)
    obtain ⟨q, hq, e⟩ := closV w wV wK
    have qim : (0 : ℝ) < q.im := hq
    set r := q.im / 2 with hr
    have r0 : 0 < r := by positivity
    have ballH : ball q r ⊆ H := fun p hp => by
      change 0 < p.im
      have h1 := (abs_im_le_norm (p - q)).trans_lt (mem_ball_iff_norm.1 hp)
      rw [sub_im, abs_lt] at h1
      linarith [h1.1]
    have o := open_image hfd hfi ballH isOpen_ball
    have h1 : ∀ᶠ p in 𝓝[H] (x : ℂ), f p ∈ f '' ball q r :=
      tf.eventually (o.mem_nhds (e ▸ mem_image_of_mem f (mem_ball_self r0)))
    have h2 : ∀ᶠ p in 𝓝[H] (x : ℂ), p ∈ ball (x : ℂ) r := nhdsWithin_le_nhds (ball_mem_nhds _ r0)
    obtain ⟨p, ⟨⟨p', hp', e'⟩, hpx⟩, hpH⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
    have : p' = p := hfi (ballH hp') hpH e'
    rw [this] at hp'
    have d1 : dist q (x : ℂ) < q.im := by
      have := dist_triangle q p (x : ℂ)
      rw [dist_comm q p] at this
      rw [mem_ball] at hp' hpx
      linarith
    have d2 : q.im ≤ dist q (x : ℂ) := by
      rw [dist_eq_norm]
      have := abs_im_le_norm (q - x)
      rw [sub_im, ofReal_im, sub_zero] at this
      exact (le_abs_self _).trans this
    linarith
  · refine Set.Finite.countable (Set.not_infinite.1 fun inf => ?_)
    obtain ⟨S, SE, Sc⟩ := Set.Infinite.exists_subset_card_eq inf (2 * k + 2)
    set x : Fin (2 * k + 2) → ℝ := fun n => S.orderEmbOfFin Sc n with hx
    have xm : StrictMono x := (S.orderEmbOfFin Sc).strictMono
    have xE : ∀ n, Gt (x n) = 0 := fun n => SE (S.orderEmbOfFin_mem Sc n)
    set l : Fin (2 * k + 1) → ℝ := fun n => x n.castSucc with hl
    set r : Fin (2 * k + 1) → ℝ := fun n => x n.succ with hr
    set c : Fin (2 * k + 1) → ℝ := fun n => (l n + r n) / 2 with hcd
    set ρ : Fin (2 * k + 1) → ℝ := fun n => (r n - l n) / 2 with hρ
    have lr : ∀ n, l n < r n := fun n => xm Fin.castSucc_lt_succ
    have ρ0 : ∀ n, 0 < ρ n := fun n => by
      have := lr n
      simp only [hρ]
      linarith
    have cl : ∀ n, c n - ρ n = l n := fun n => by simp only [hcd, hρ]; ring
    have cr : ∀ n, c n + ρ n = r n := fun n => by simp only [hcd, hρ]; ring
    have cut := fun n => cross_cut Gd Gi G0 Gtc GtG (lr n) (xE _) (xE _) (c := c n) (ρ := ρ n) rfl rfl
    choose x1 x2 cut using cut
    set A : Fin (2 * k + 1) → Set ℂ := fun n => {z | z ∈ H ∧ ‖z - c n‖ = ρ n} with hA
    set D : Fin (2 * k + 1) → Set ℂ := fun n => {z | z ∈ H ∧ ‖z - c n‖ < ρ n} with hD
    set Γ : Fin (2 * k + 1) → Set ℂ := fun n => insert 0 (G '' A n) with hΓ
    set P1 : Fin (2 * k + 1) → Set ℂ := fun n => connectedComponentIn (Γ n)ᶜ (x1 n) with hP1
    set P2 : Fin (2 * k + 1) → Set ℂ := fun n => connectedComponentIn (Γ n)ᶜ (x2 n) with hP2
    have d12 : ∀ n, Disjoint (P1 n) (P2 n) := fun n => (cut n).1
    have inD : ∀ n, G '' D n ⊆ P1 n := fun n => (cut n).2.1
    have inW : ∀ n, G '' {z | z ∈ H ∧ ρ n < ‖z - c n‖} ⊆ P2 n := fun n => (cut n).2.2.1
    have clP : ∀ n, closure (P1 n) ⊆ P1 n ∪ Γ n := fun n => (cut n).2.2.2
    have eat : ∀ (n : Fin (2 * k + 1)) (y : ℂ) (T : Set ℂ), IsPreconnected T → T ⊆ (Γ n)ᶜ →
        (T ∩ connectedComponentIn (Γ n)ᶜ y).Nonempty → T ⊆ connectedComponentIn (Γ n)ᶜ y := by
      rintro n y T Tc TΓ ⟨t, ht1, ht2⟩
      rw [connectedComponentIn_eq ht2]
      exact Tc.subset_connectedComponentIn ht1 TΓ
    have order : ∀ m n, m < n → r m ≤ l n := fun m n h => xm.monotone (Fin.succ_le_castSucc_iff.2 h)
    have geo : ∀ m n, m < n → (∀ z ∈ H, ‖z - c n‖ ≤ ρ n → ρ m < ‖z - c m‖) ∧
        (∀ z ∈ H, ‖z - c m‖ ≤ ρ m → ρ n < ‖z - c n‖) := by
      intro m n h
      have o := order m n h
      constructor
      · intro z hz hn
        have b := (re_between (ρ0 n).le hz hn).1
        rw [cl] at b
        refine far (ρ0 m).le (lt_of_lt_of_le ?_ (le_abs_self _))
        have := cr m
        linarith
      · intro z hz hn
        have b := (re_between (ρ0 m).le hz hn).2
        rw [cr] at b
        refine far (ρ0 n).le (lt_of_lt_of_le ?_ (neg_le_abs _))
        have := cl n
        linarith
    have Dne : ∀ n, (G '' D n).Nonempty := fun n => by
      refine ⟨_, mem_image_of_mem G (x := (c n : ℂ) + (ρ n / 2 : ℝ) * I) ⟨?_, ?_⟩⟩
      · change 0 < ((c n : ℂ) + (ρ n / 2 : ℝ) * I).im
        simpa using ρ0 n
      · rw [add_sub_cancel_left, norm_mul, norm_I, mul_one, norm_real,
          Real.norm_of_nonneg (by have := ρ0 n; positivity)]
        linarith [ρ0 n]
    have Dc : ∀ n, IsPreconnected (G '' D n) := fun n => by
      refine IsPreconnected.image ?_ _ (Gd.continuousOn.mono fun z hz => hz.1)
      have : D n = {z : ℂ | z ∈ H ∧ ‖z - c n‖ ∈ Ioo 0 (ρ n)} := by
        ext z
        refine and_congr_right fun hz => ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
        refine norm_pos_iff.2 (sub_ne_zero.2 fun e => ?_)
        have him : (0 : ℝ) < z.im := hz
        rw [e, ofReal_im] at him
        exact lt_irrefl _ him
      rw [this]
      exact polar _ isPreconnected_Ioo fun t ht => ht.1
    have disj : ∀ m n, m < n → Disjoint (P1 m) (P1 n) := by
      intro i j h
      obtain ⟨gij, gji⟩ := geo i j h
      have A_i : G '' A i ⊆ P2 j := by
        rintro _ ⟨z, ⟨hz, hn⟩, rfl⟩
        exact inW j (mem_image_of_mem G ⟨hz, gji z hz hn.le⟩)
      have Pj : P1 j ⊆ (Γ i)ᶜ := by
        rintro y hy (h0 | h1)
        · exact connectedComponentIn_subset _ _ hy (h0 ▸ mem_insert _ _)
        · exact (d12 j).ne_of_mem hy (A_i h1) rfl
      have Dj : G '' D j ⊆ P2 i := by
        rintro _ ⟨z, ⟨hz, hn⟩, rfl⟩
        exact inW i (mem_image_of_mem G ⟨hz, gij z hz hn.le⟩)
      obtain ⟨y, hy⟩ := Dne j
      have : P1 j ⊆ P2 i :=
        eat i (x2 i) _ isPreconnected_connectedComponentIn Pj ⟨y, inD j hy, Dj hy⟩
      exact (d12 i).mono_right this
    have tail : ∀ n, ∃ j : Fin k × Bool, ∃ t0 : ℝ, ∀ t ≥ t0, T j t ∈ P1 n := by
      intro n
      have some : ∃ y ∈ Ioo (l n) (r n), Gt y ≠ 0 := by
        by_contra none
        push Not at none
        set ζ := cayley (c n : ℂ) with hζ
        have cI : (c n : ℂ) + I ≠ 0 := QuantumZipper.CA.add_I_ne_zero_of_im_nonneg (by simp)
        have ζ1 : ζ ≠ 1 := QuantumZipper.CA.cayley_ne_one cI
        have cont : ContinuousAt cayleyInv ζ := (QuantumZipper.CA.differentiableAt_cayleyInv ζ1).continuousAt
        have cζ : cayleyInv ζ = c n := QuantumZipper.CA.cayleyInv_cayley cI
        have nb : ∀ᶠ w in 𝓝 ζ, (cayleyInv w).re ∈ Ioo (l n) (r n) ∧ w ≠ 1 := by
          refine Filter.Eventually.and ?_ (isOpen_ne.mem_nhds ζ1)
          have t : Tendsto (fun w => (cayleyInv w).re) (𝓝 ζ) (𝓝 (c n)) := by
            have := (Complex.continuous_re.tendsto _).comp cont.tendsto
            rwa [cζ, ofReal_re] at this
          exact t.eventually (Ioo_mem_nhds (by linarith [cl n, ρ0 n]) (by linarith [cr n, ρ0 n]))
        obtain ⟨e, e0, he⟩ := Metric.eventually_nhds_iff.1 nb
        have arc : ∀ w ∈ sphere (0 : ℂ) 1, ‖w - ζ‖ < e → P w = 0 := by
          intro w hw hwe
          obtain ⟨h1, w1⟩ := he (show dist w ζ < e by rwa [dist_eq_norm])
          have re : ((cayleyInv w).re : ℂ) = cayleyInv w := by
            refine Complex.ext (by simp) ?_
            rw [ofReal_im, QuantumZipper.CA.im_cayleyInv, mem_sphere_zero_iff_norm.1 hw]
            simp
          have := none _ h1
          simp only [hGt, re, QuantumZipper.CA.cayley_cayleyInv w1] at this
          exact this
        have m0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
        have Pd : DifferentiableOn ℂ P (ball 0 1) := Fb.1.congr Eq0
        have := zero_of_arc Pd Pc (sph (c n)) e0 arc
        rw [Eq0 m0] at this
        exact G0 _ (QuantumZipper.CA.cayleyInv_mem_H m0) this
      obtain ⟨y, hy, y0⟩ := some
      set q := Gt y with hq
      have qfr : q ∈ frontier O := Gtfr y
      have qC : q ∈ C := frC qfr
      obtain ⟨w, hw, e⟩ := qC.resolve_left y0
      obtain ⟨j, t0, _, rfl⟩ := ofK w hw
      have qT : q = T j t0 := e.symm
      have ycl : (y : ℂ) ∈ closure (D n) := by
        refine Metric.mem_closure_iff.2 fun e e0 => ?_
        have h1 : (y - c n) ^ 2 < ρ n ^ 2 := by
          refine sq_lt_sq' ?_ ?_
          · linarith [hy.1, cl n]
          · linarith [hy.2, cr n]
        set v := √(ρ n ^ 2 - (y - c n) ^ 2) with hv
        have v0 : 0 < v := Real.sqrt_pos.2 (by linarith)
        set t := min e v / 2 with ht'
        have t0' : 0 < t := by have := lt_min e0 v0; positivity
        refine ⟨(y : ℂ) + t * I, ⟨?_, ?_⟩, ?_⟩
        · change 0 < ((y : ℂ) + t * I).im
          simpa using t0'
        · have tv : t < v := by
            have := min_le_right e v
            have := lt_min e0 v0
            linarith
          have t2 : t ^ 2 < ρ n ^ 2 - (y - c n) ^ 2 := by
            have := pow_lt_pow_left₀ tv t0'.le two_ne_zero
            rwa [hv, Real.sq_sqrt (by linarith)] at this
          have n2 : ‖(y : ℂ) + t * I - c n‖ ^ 2 = (y - c n) ^ 2 + t ^ 2 := by
            rw [← normSq_eq_norm_sq, normSq_apply]
            simp
            ring
          have := ρ0 n
          exact (pow_lt_pow_iff_left₀ (norm_nonneg _) this.le two_ne_zero).1 (by rw [n2]; linarith)
        · rw [dist_eq_norm]
          have : (y : ℂ) - (y + t * I) = -(t * I) := by ring
          rw [this, norm_neg, norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg t0'.le]
          have := min_le_left e v
          linarith
      have qcl : q ∈ closure (P1 n) := by
        have h1 : ContinuousWithinAt Gt (D n) y :=
          (Gtc (y : ℂ) (Hbar_of y)).mono fun z hz => HHbar hz.1
        have h2 := h1.mem_closure_image ycl
        refine closure_mono ?_ h2
        rintro _ ⟨z, hz, rfl⟩
        rw [GtG z hz.1]
        exact inD n (mem_image_of_mem G hz)
      have CO : ∀ v ∈ C, v ∉ O := fun v hv h => OC h hv
      have qΓ : q ∉ Γ n := by
        rintro (h | ⟨z, hz, h⟩)
        · exact y0 h
        · have : q ∈ O := h ▸ mem_image_of_mem G hz.1
          rw [Oo.frontier_eq] at qfr
          exact qfr.2 this
      have qP : q ∈ P1 n := (clP n qcl).resolve_right qΓ
      have pc : IsPreconnected (T j '' Ici t0) := isPreconnected_Ici.image _ (Tc j).continuousOn
      have TΓ : T j '' Ici t0 ⊆ (Γ n)ᶜ := by
        rintro _ ⟨t, _, rfl⟩ (h | ⟨z, hz, h⟩)
        · exact T0 j t h
        · have inC : T j t ∈ C := mem_insert_of_mem _ ⟨_, σK j t, rfl⟩
          exact CO _ inC (h ▸ mem_image_of_mem G hz.1)
      have := eat n (x1 n) _ pc TΓ ⟨q, ⟨t0, self_mem_Ici, qT.symm⟩, qP⟩
      exact ⟨j, t0, fun t ht => this (mem_image_of_mem _ ht)⟩
    choose J t0 ht0 using tail
    obtain ⟨m, n, mn, e⟩ := Fintype.exists_ne_map_eq_of_card_lt J (by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Fintype.card_fin]
      omega)
    have key : ∀ m n : Fin (2 * k + 1), m < n → J m = J n → False := by
      intro m n mn e
      have h1 := ht0 m (max (t0 m) (t0 n)) (le_max_left _ _)
      have h2 := ht0 n (max (t0 m) (t0 n)) (le_max_right _ _)
      rw [e] at h1
      exact (disj m n mn).ne_of_mem h1 h2 rfl
    rcases lt_or_gt_of_ne mn with h | h
    · exact key m n h e
    · exact key n m h e.symm

end IGBlueprint.PrintedIV
