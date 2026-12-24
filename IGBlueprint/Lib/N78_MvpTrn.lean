import IGBlueprint.Lib.N78_MvaLft
import IGBlueprint.Lib.N11_1FinCyc

/-!
# Node 78.1, `PathSidesStep`: the turn of the argument between two real intervals

`turn`: `μ : H → H` is conformal and real near the real points `x₁ < x₂`, `A` is an argument of `μ'`. If the images are in the same order, the integers of
`A` at the two points agree; if they are in the opposite order, the second is larger by one.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function
open scoped Real

namespace IGBlueprint.Lib.N78_Mvp

open IGBlueprint IGBlueprint.Lib
open InteractingSLE.Sec5.Aux61TwoS (IsPosReflect)

theorem int_const {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsPreconnected S) {f : X → ℝ} (hf : ContinuousOn f S)
    (h : ∀ x ∈ S, ∃ n : ℤ, f x = 2 * π * n) (hne : S.Nonempty) : ∃ n : ℤ, ∀ x ∈ S, f x = 2 * π * n := by
  obtain ⟨a, ha⟩ := hne
  obtain ⟨n, hn⟩ := h a ha
  have ho := (hS.image f hf).ordConnected
  have hp := Real.pi_pos
  have key : ∀ x ∈ S, ∀ y ∈ S, ∀ m k : ℤ, f x = 2 * π * m → f y = 2 * π * k → ¬ m < k := fun x hx y hy m k h1 h2 hlt => by
    have h3 : (m : ℝ) + 1 ≤ k := by exact_mod_cast hlt
    obtain ⟨z, hz, e⟩ := ho.out (mem_image_of_mem f hx) (mem_image_of_mem f hy)
      (show 2 * π * ((m : ℝ) + 1 / 2) ∈ Icc (f x) (f y) from ⟨by rw [h1]; nlinarith, by rw [h2]; nlinarith⟩)
    obtain ⟨j, hj⟩ := h z hz
    rw [hj] at e
    have e2 : (j : ℝ) = m + 1 / 2 := mul_left_cancel₀ (by positivity : (2 * π) ≠ 0) e
    have e3 : (2 * j : ℤ) = 2 * m + 1 := by
      have : (2 * j : ℝ) = 2 * m + 1 := by linarith
      exact_mod_cast this
    omega
  refine ⟨n, fun x hx => ?_⟩
  obtain ⟨m, hm⟩ := h x hx
  have : m = n := le_antisymm (not_lt.1 (key a ha x hx n m hn hm)) (not_lt.1 (key x hx a ha m n hm hn))
  rw [hm, this]

/-- Pairs of points of the half plane. -/
def HH : Set (ℂ × ℂ) := H ×ˢ H

theorem exp_im {z q : ℂ} (hq : q ≠ 0) (h : Complex.exp z = q) : ∃ n : ℤ, z.im = q.arg + 2 * π * n := by
  rw [← Complex.exp_log hq] at h
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  refine ⟨n, ?_⟩
  rw [hn, Complex.add_im, Complex.log_im]
  simp; ring

variable {μ : ℂ → ℂ} {Q ℓ : ℂ × ℂ → ℂ} {A : ℂ → ℝ}

theorem box_mem {a b : ℂ} {δ : ℝ} (hδ : 0 < δ) : (ball a δ ∩ H) ×ˢ (ball b δ ∩ H) ∈ 𝓝[HH] (a, b) := by
  have h1 : ball a δ ×ˢ ball b δ ∈ 𝓝 (a, b) := prod_mem_nhds (ball_mem_nhds _ hδ) (ball_mem_nhds _ hδ)
  filter_upwards [mem_nhdsWithin_of_mem_nhds h1, self_mem_nhdsWithin] with p hp hq using ⟨⟨hp.1, hq.1⟩, hp.2, hq.2⟩

/-- Near a real pair where the quotient is positive its logarithm is the principal one up to an integer. -/
theorem near_box (hℓ : ContinuousOn ℓ HH) (he : ∀ p ∈ HH, Complex.exp (ℓ p) = Q p) {a b c : ℝ} (hc : 0 < c)
    (hQ : Tendsto Q (𝓝[HH] ((a : ℂ), (b : ℂ))) (𝓝 (c : ℂ))) : ∃ δ > 0, ∃ j : ℤ,
      (∀ p ∈ (ball (a : ℂ) δ ∩ H) ×ˢ (ball (b : ℂ) δ ∩ H), 0 < (Q p).re ∧ (ℓ p).im = (Q p).arg + 2 * π * j) ∧
      Tendsto (fun p => (ℓ p).im) (𝓝[HH] ((a : ℂ), (b : ℂ))) (𝓝 (2 * π * j)) := by
  have h1 : ∀ᶠ p in 𝓝[HH] ((a : ℂ), (b : ℂ)), 0 < (Q p).re :=
    ((Complex.continuous_re.tendsto _).comp hQ).eventually (lt_mem_nhds (by simpa using hc))
  obtain ⟨δ, hδ, h2⟩ := Metric.mem_nhdsWithin_iff.1 h1
  have hsub : ∀ p ∈ (ball (a : ℂ) δ ∩ H) ×ˢ (ball (b : ℂ) δ ∩ H), p ∈ HH ∧ 0 < (Q p).re := fun p hp =>
    ⟨⟨hp.1.2, hp.2.2⟩, h2 ⟨by rw [← ball_prod_same]; exact ⟨hp.1.1, hp.2.1⟩, hp.1.2, hp.2.2⟩⟩
  have hQc : ContinuousOn Q HH := (Complex.continuous_exp.comp_continuousOn hℓ).congr fun p hp => (he p hp).symm
  have hpre : IsPreconnected ((ball (a : ℂ) δ ∩ H) ×ˢ (ball (b : ℂ) δ ∩ H)) :=
    (((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).prod ((convex_ball _ _).inter (convex_halfSpace_im_gt 0))).isPreconnected
  have hne : ((ball (a : ℂ) δ ∩ H) ×ˢ (ball (b : ℂ) δ ∩ H)).Nonempty := by
    have h3 := N78_Mva.bot_real' a
    have h4 := N78_Mva.bot_real' b
    obtain ⟨u, hu⟩ := (inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (a : ℂ) hδ)) self_mem_nhdsWithin : ball (a : ℂ) δ ∩ H ∈ 𝓝[H] (a : ℂ)) |> h3.nonempty_of_mem
    obtain ⟨v, hv⟩ := (inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (b : ℂ) hδ)) self_mem_nhdsWithin : ball (b : ℂ) δ ∩ H ∈ 𝓝[H] (b : ℂ)) |> h4.nonempty_of_mem
    exact ⟨(u, v), hu, hv⟩
  obtain ⟨j, hj⟩ := int_const (f := fun p => (ℓ p).im - (Q p).arg) hpre (by
    refine (Complex.continuous_im.comp_continuousOn (hℓ.mono fun p hp => (hsub p hp).1)).sub fun p hp => ?_
    exact (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (Or.inl (hsub p hp).2))).comp_continuousWithinAt
      ((hQc p (hsub p hp).1).mono fun p hp => (hsub p hp).1)) (fun p hp => by
    have h3 := (hsub p hp).2
    obtain ⟨n, hn⟩ := exp_im (fun h => by rw [h] at h3; simp at h3) (he p (hsub p hp).1)
    exact ⟨n, by rw [hn]; ring⟩) hne
  refine ⟨δ, hδ, j, fun p hp => ⟨(hsub p hp).2, by have := hj p hp; linarith⟩, ?_⟩
  have h5 : Tendsto (fun p => (Q p).arg + 2 * π * j) (𝓝[HH] ((a : ℂ), (b : ℂ))) (𝓝 (2 * π * j)) := by
    have h6 := ((Complex.continuousAt_arg (x := (c : ℂ)) (Complex.mem_slitPlane_iff.2 (Or.inl (by simpa using hc)))).tendsto.comp hQ).add_const (2 * π * j)
    rwa [Complex.arg_ofReal_of_nonneg hc.le, zero_add] at h6
  refine h5.congr' ?_
  filter_upwards [box_mem hδ] with p hp
  have := hj p hp
  linarith

/-- **The integer is the same at `(a, a)` and at `(a, b)`.** -/
theorem two (hμ : ContinuousOn μ H) (hm : MapsTo μ H H) (hQ : ∀ p ∈ HH, p.1 ≠ p.2 → Q p = (μ p.1 - μ p.2) / (p.1 - p.2))
    (hℓ : ContinuousOn ℓ HH) (he : ∀ p ∈ HH, Complex.exp (ℓ p) = Q p) {a b m c c' : ℝ} (hma : Tendsto μ (𝓝[H] (a : ℂ)) (𝓝 (m : ℂ)))
    (hc : 0 < c) (hc' : 0 < c') (h1 : Tendsto Q (𝓝[HH] ((a : ℂ), (a : ℂ))) (𝓝 (c : ℂ)))
    (h2 : Tendsto Q (𝓝[HH] ((a : ℂ), (b : ℂ))) (𝓝 (c' : ℂ))) : ∃ j : ℤ,
      Tendsto (fun p => (ℓ p).im) (𝓝[HH] ((a : ℂ), (a : ℂ))) (𝓝 (2 * π * j)) ∧
      Tendsto (fun p => (ℓ p).im) (𝓝[HH] ((a : ℂ), (b : ℂ))) (𝓝 (2 * π * j)) := by
  obtain ⟨δ₁, hδ₁, j₁, b1, l1⟩ := near_box hℓ he hc h1
  obtain ⟨δ₂, hδ₂, j₂, b2, l2⟩ := near_box hℓ he hc' h2
  have ha := N78_Mva.bot_real' a
  have hb := N78_Mva.bot_real' b
  obtain ⟨v₀, hv₀⟩ := ha.nonempty_of_mem (inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (a : ℂ) hδ₁)) self_mem_nhdsWithin)
  obtain ⟨v₁, hv₁⟩ := hb.nonempty_of_mem (inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (b : ℂ) hδ₂)) self_mem_nhdsWithin)
  set K := segment ℝ v₀ v₁
  have hKH : K ⊆ H := (convex_halfSpace_im_gt 0).segment_subset hv₀.2 hv₁.2
  have hKc : IsCompact K := by
    rw [show K = AffineMap.lineMap v₀ v₁ '' Icc (0 : ℝ) 1 from segment_eq_image_lineMap ℝ v₀ v₁]
    exact isCompact_Icc.image (AffineMap.lineMap_continuous)
  have hv₀K : v₀ ∈ K := left_mem_segment ℝ _ _
  have hv₁K : v₁ ∈ K := right_mem_segment ℝ _ _
  obtain ⟨p, hp, hpm⟩ := hKc.exists_isMinOn ⟨v₀, hv₀K⟩ Complex.continuous_im.continuousOn
  obtain ⟨p', hp', hpm'⟩ := hKc.exists_isMinOn ⟨v₀, hv₀K⟩ (Complex.continuous_im.comp_continuousOn (hμ.mono hKH))
  have e1 : Tendsto (fun u : ℂ => u.im) (𝓝[H] (a : ℂ)) (𝓝 0) := by
    have := (Complex.continuous_im.tendsto (a : ℂ)).mono_left (nhdsWithin_le_nhds (s := H))
    rwa [Complex.ofReal_im] at this
  have e2 : Tendsto (fun u : ℂ => (μ u).im) (𝓝[H] (a : ℂ)) (𝓝 0) := by
    have := (Complex.continuous_im.tendsto (m : ℂ)).comp hma
    rwa [Complex.ofReal_im] at this
  obtain ⟨u, ⟨⟨hu1, hu2⟩, hu3⟩, huH⟩ := (((e1.eventually (gt_mem_nhds (show 0 < p.im from hKH hp))).and
    (e2.eventually (gt_mem_nhds (show 0 < (μ p').im from hm (hKH hp'))))).and
      (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (a : ℂ) (lt_min hδ₁ hδ₂)))).and self_mem_nhdsWithin |>.exists
  have k1 : ∀ v ∈ K, 0 < (v - u).im := fun v hv => by rw [Complex.sub_im]; have := isMinOn_iff.1 hpm v hv; linarith
  have k2 : ∀ v ∈ K, 0 < (μ v - μ u).im := fun v hv => by
    rw [Complex.sub_im]; have := isMinOn_iff.1 hpm' v hv; simp only [comp_apply] at this; linarith
  have hpair : ∀ v ∈ K, (u, v) ∈ HH := fun v hv => ⟨huH, hKH hv⟩
  have ne0 : ∀ {z : ℂ}, 0 < z.im → z ≠ 0 := fun h e => by rw [e] at h; simp at h
  have cA : ∀ {F : ℂ → ℂ}, ContinuousOn F K → (∀ v ∈ K, 0 < (F v).im) → ContinuousOn (fun v => (F v).arg) K := fun hF h v hv =>
    (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (Or.inr (h v hv).ne'))).comp_continuousWithinAt (hF v hv)
  obtain ⟨n, hn⟩ := int_const (f := fun v => (ℓ (u, v)).im - ((μ v - μ u).arg - (v - u).arg)) (convex_segment _ _).isPreconnected (by
    refine (Complex.continuous_im.comp_continuousOn (hℓ.comp (by fun_prop) fun v hv => hpair v hv)).sub ((cA ?_ k2).sub (cA (by fun_prop) k1))
    exact (hμ.mono hKH).sub continuousOn_const) (fun v hv => by
      have hne : (u, v).1 ≠ (u, v).2 := fun h => by have := k1 v hv; rw [show u = v from h] at this; simp at this
      have h3 : Complex.exp (ℓ (u, v) + Complex.log (v - u)) = μ v - μ u := by
        rw [Complex.exp_add, Complex.exp_log (ne0 (k1 v hv)), he _ (hpair v hv), hQ _ (hpair v hv) hne]
        have h4 : u - v ≠ 0 := sub_ne_zero.2 hne
        field_simp
        ring
      obtain ⟨n, hn⟩ := exp_im (ne0 (k2 v hv)) h3
      rw [Complex.add_im, Complex.log_im] at hn
      exact ⟨n, by linarith⟩) ⟨v₀, hv₀K⟩
  have hpi := Real.pi_pos
  have fin : ∀ v ∈ K, ∀ j : ℤ, 0 < (Q (u, v)).re → (ℓ (u, v)).im = (Q (u, v)).arg + 2 * π * j → j = n := fun v hv j h3 h4 => by
    have h5 : (ℓ (u, v)).im - ((μ v - μ u).arg - (v - u).arg) = 2 * π * n := hn v hv
    have h6 := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl h3))
    have q1 := Complex.arg_nonneg_iff.2 (k1 v hv).le
    have q2 := Complex.arg_nonneg_iff.2 (k2 v hv).le
    have q3 := Complex.arg_le_pi (v - u)
    have q4 := Complex.arg_le_pi (μ v - μ u)
    rw [h4] at h5
    have l1 : (j : ℝ) - n < 1 := by nlinarith
    have l2 : (-1 : ℝ) < (j : ℝ) - n := by nlinarith
    have l1' : j - n < 1 := by exact_mod_cast l1
    have l2' : -1 < j - n := by exact_mod_cast l2
    omega
  have g1 := b1 (u, v₀) ⟨⟨ball_subset_ball (min_le_left _ _) hu3, huH⟩, hv₀⟩
  have g2 := b2 (u, v₁) ⟨⟨ball_subset_ball (min_le_right _ _) hu3, huH⟩, hv₁⟩
  have i1 := fin v₀ hv₀K j₁ g1.1 g1.2
  have i2 := fin v₁ hv₁K j₂ g2.1 g2.2
  exact ⟨n, i1 ▸ l1, i2 ▸ l2⟩

/-- The boundary data of `μ` at a real point. -/
structure Bd (μ : ℂ → ℂ) (Q : ℂ × ℂ → ℂ) (A : ℂ → ℝ) (x m : ℝ) (n : ℤ) : Prop where
  lim : Tendsto μ (𝓝[H] (x : ℂ)) (𝓝 (m : ℂ))
  slo : ∃ c : ℝ, 0 < c ∧ Tendsto Q (𝓝[HH] ((x : ℂ), (x : ℂ))) (𝓝 (c : ℂ))
  arg : Tendsto A (𝓝[H] (x : ℂ)) (𝓝 (2 * π * n))

/-- The data of `μ` on the half plane. -/
structure Qu (μ : ℂ → ℂ) (Q : ℂ × ℂ → ℂ) (A : ℂ → ℝ) : Prop where
  cont : ContinuousOn μ H
  maps : MapsTo μ H H
  inj : InjOn μ H
  qc : ContinuousOn Q HH
  off : ∀ p ∈ HH, p.1 ≠ p.2 → Q p = (μ p.1 - μ p.2) / (p.1 - p.2)
  ac : ContinuousOn A H
  diag : ∀ u ∈ H, ArgOf (A u) (Q (u, u))

theorem same (h : Qu μ Q A) {x₁ x₂ m₁ m₂ : ℝ} {n₁ n₂ : ℤ} (hx : x₁ ≠ x₂) (h1 : Bd μ Q A x₁ m₁ n₁) (h2 : Bd μ Q A x₂ m₂ n₂)
    (ho : 0 < (m₁ - m₂) / (x₁ - x₂)) : n₁ = n₂ := by
  have hne : ∀ p ∈ HH, Q p ≠ 0 := fun p hp => by
    by_cases e : p.1 = p.2
    · have := (h.diag _ hp.1).1
      rwa [show (p.1, p.1) = p from Prod.ext rfl e] at this
    · rw [h.off p hp e]
      exact div_ne_zero (sub_ne_zero.2 fun e' => e (h.inj hp.1 hp.2 e')) (sub_ne_zero.2 e)
  have hI : Complex.I ∈ H := by show 0 < Complex.I.im; simp
  have hHo : IsOpen H := QuantumZipper.isOpen_H
  obtain ⟨ℓ, hℓ, he⟩ := N29_5Fin.exists_log_convex (W := HH) ((convex_halfSpace_im_gt 0).prod (convex_halfSpace_im_gt 0)) (hHo.prod hHo) ⟨(Complex.I, Complex.I), hI, hI⟩ h.qc hne
  obtain ⟨k, hk⟩ := int_const (f := fun u => (ℓ (u, u)).im - A u) (convex_halfSpace_im_gt 0).isPreconnected (S := H)
    ((Complex.continuous_im.comp_continuousOn (hℓ.comp (by fun_prop) fun u hu => ⟨hu, hu⟩)).sub h.ac) (fun u hu => by
      have h3 := h.diag u hu
      have h4 : (‖Q (u, u)‖ : ℂ) ≠ 0 := by simpa using h3.1
      have h5 : Complex.exp (ℓ (u, u)) = Complex.exp ((Real.log ‖Q (u, u)‖ : ℝ) + A u * Complex.I) := by
        rw [he _ ⟨hu, hu⟩, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.2 h3.1)]
        exact h3.2
      obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h5
      refine ⟨n, ?_⟩
      rw [hn]; simp; ring) ⟨_, hI⟩
  have hq : ∀ {a b m m' : ℝ}, a ≠ b → Tendsto μ (𝓝[H] (a : ℂ)) (𝓝 (m : ℂ)) → Tendsto μ (𝓝[H] (b : ℂ)) (𝓝 (m' : ℂ)) →
      Tendsto Q (𝓝[HH] ((a : ℂ), (b : ℂ))) (𝓝 (((m - m') / (a - b) : ℝ) : ℂ)) := fun {a b m m'} hab ha hb => by
    have e : 𝓝[HH] ((a : ℂ), (b : ℂ)) = 𝓝[H] (a : ℂ) ×ˢ 𝓝[H] (b : ℂ) := nhdsWithin_prod_eq _ _ _ _
    have hab' : (a : ℂ) - b ≠ 0 := sub_ne_zero.2 fun h => hab (Complex.ofReal_injective h)
    have t1 : Tendsto (fun p : ℂ × ℂ => p.1 - p.2) (𝓝[HH] ((a : ℂ), (b : ℂ))) (𝓝 ((a : ℂ) - b)) :=
      ((continuous_fst.sub continuous_snd).tendsto _).mono_left nhdsWithin_le_nhds
    have t2 : Tendsto (fun p : ℂ × ℂ => μ p.1 - μ p.2) (𝓝[HH] ((a : ℂ), (b : ℂ))) (𝓝 ((m : ℂ) - m')) := by
      rw [e]; exact (ha.comp tendsto_fst).sub (hb.comp tendsto_snd)
    push_cast
    refine (t2.div t1 hab').congr' ?_
    filter_upwards [self_mem_nhdsWithin, t1.eventually_ne hab'] with p hp hp'
    exact (h.off p hp (sub_ne_zero.1 hp')).symm
  have sw : ∀ a b : ℂ, Tendsto Prod.swap (𝓝[HH] (a, b)) (𝓝[HH] (b, a)) := fun a b =>
    tendsto_nhdsWithin_iff.2 ⟨(continuous_swap.tendsto (a, b)).mono_left nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun p hp => ⟨hp.2, hp.1⟩⟩
  obtain ⟨c, hc, s1⟩ := h1.slo
  obtain ⟨c', hc', s2⟩ := h2.slo
  obtain ⟨j, j1, j2⟩ := two h.cont h.maps h.off hℓ he h1.lim hc ho s1 (hq hx h1.lim h2.lim)
  have ho' : 0 < (m₂ - m₁) / (x₂ - x₁) := by rwa [← neg_sub m₁, ← neg_sub x₁, neg_div_neg_eq]
  obtain ⟨j', j1', j2'⟩ := two (Q := Q ∘ Prod.swap) (ℓ := ℓ ∘ Prod.swap) h.cont h.maps (fun p hp hp' => by
      rw [comp_apply, h.off _ ⟨hp.2, hp.1⟩ (Ne.symm hp'), Prod.fst_swap, Prod.snd_swap, ← neg_sub (μ p.1), ← neg_sub p.1, neg_div_neg_eq])
    (hℓ.comp continuous_swap.continuousOn fun p hp => ⟨hp.2, hp.1⟩) (fun p hp => he _ ⟨hp.2, hp.1⟩) h2.lim hc' ho'
    (s2.comp (sw _ _)) (by
      have := (hq hx h1.lim h2.lim).comp (sw (x₂ : ℂ) x₁)
      rwa [show (m₁ - m₂) / (x₁ - x₂) = (m₂ - m₁) / (x₂ - x₁) by rw [← neg_sub m₁, ← neg_sub x₁, neg_div_neg_eq]] at this)
  have hpi := Real.pi_pos
  have b1 := N78_Mva.bot_real' x₁
  have b2 := N78_Mva.bot_real' x₂
  have b12 : (𝓝[HH] ((x₁ : ℂ), (x₂ : ℂ))).NeBot := by
    rw [show 𝓝[HH] ((x₁ : ℂ), (x₂ : ℂ)) = 𝓝[H] (x₁ : ℂ) ×ˢ 𝓝[H] (x₂ : ℂ) from nhdsWithin_prod_eq _ _ _ _]; infer_instance
  have can : ∀ {a b : ℤ}, 2 * π * (a : ℝ) = 2 * π * b → a = b := fun e => by
    exact_mod_cast mul_left_cancel₀ (by positivity : (2 * π) ≠ 0) e
  have ejj : j = j' := can (tendsto_nhds_unique j2 (j2'.comp (sw (x₁ : ℂ) x₂)))
  have dg : ∀ x : ℂ, Tendsto (fun u : ℂ => (u, u)) (𝓝[H] x) (𝓝[HH] (x, x)) := fun x =>
    tendsto_nhdsWithin_iff.2 ⟨((continuous_id.prodMk continuous_id).tendsto x).mono_left nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun u hu => ⟨hu, hu⟩⟩
  have fin : ∀ {x m : ℝ} {n i : ℤ}, Bd μ Q A x m n → Tendsto (fun u => (ℓ (u, u)).im) (𝓝[H] (x : ℂ)) (𝓝 (2 * π * i)) → n + k = i := fun {x m n i} hb hi => by
    have := N78_Mva.bot_real' x
    refine can (tendsto_nhds_unique ?_ hi)
    have h7 := hb.arg.add_const (2 * π * (k : ℝ))
    rw [← mul_add] at h7
    push_cast
    refine h7.congr' (eventually_mem_nhdsWithin.mono fun u hu => ?_)
    have := hk u hu
    linarith
  have f1 := fin h1 (j1.comp (dg _))
  have f2 := fin h2 (j1'.comp (dg _))
  omega

end IGBlueprint.Lib.N78_Mvp
