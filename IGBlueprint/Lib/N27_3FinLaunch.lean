import IGBlueprint.Lib.N27_3FinTipL
import IGBlueprint.Lib.N27_3FinNest
import IGBlueprint.Lib.N27_1FinMatch

/-!
# Node 27.3: the launch of a tip chart on a fixed nest

`Nst`: the nest of the image caps of a chart `g` fits into the chart `G`. The inverse of `G` is then
a launch on this nest (`launch_valid`), which matches the model launch of the opening
(`launch_matches`). This is the corresponding statement of node 27.1 for a nest that does not depend
on `G`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N27_3Fin

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N24_3Fin
open IGBlueprint.Lib.N27_1Fin hiding argOf_diff argOf_arg argOf_im

/-- A nest that fits into the chart `G`. -/
structure Nst (G k₀ : ℂ → ℂ) (δ : ℝ) (g k : ℂ → ℂ) (δ' a D : ℝ) : Prop where
  h : CapChart G δ k₀
  h' : CapChart g δ' k
  ha : 0 < a
  hD : 0 < D
  hδ : D < δ
  hδ' : D < δ'
  fit : Fits G k₀ a D g k

section Nest

variable {G k₀ : ℂ → ℂ} {δ : ℝ} {g k : ℂ → ℂ} {δ' a D : ℝ} (n : Nst G k₀ δ g k δ' a D)
include n

theorem Nst.big {v : ℂ} (hv : v ∈ closure (kcap (a + 3) (3 * D / 4))) : v ∈ S0 δ := by
  have := n.ha; have := n.hD; have := n.hδ
  exact n.h.dom' (kcap_region (h := a + 3) (d := 3 * D / 4) (by linarith) (by linarith))
    (by linarith) (by linarith) hv

theorem Nst.outR : CapRegion (hat g k ((-(D / 2) : ℝ) : ℂ)).re (hat g k ((D / 2 : ℝ) : ℂ)).re
    (hat g k ∘ karc (a + 2) (D / 2)) (g '' kcap (a + 2) (D / 2)) := by
  have := n.ha; have := n.hD; have := n.hδ'
  exact n.h'.icap_region (by linarith) (by linarith) (by linarith)

theorem Nst.points_outer : points (inest g k a D).outer.inside = g '' kcap (a + 2) (D / 2) :=
  points_win n.outR.op

theorem Nst.valid : (inest g k a D).valid := n.h'.inest_valid n.ha n.hD n.hδ'

/-- Points of the closed outer cap. -/
theorem Nst.outer_closure {p : ℂ} (hp : p ∈ closure (points (inest g k a D).outer.inside)) :
    ∃ v ∈ closure (kcap (a + 3) (3 * D / 4)), v ∈ S0 δ ∧ p = hat G k₀ v := by
  have h1 := n.ha; have h2 := n.hD; have h3 := n.hδ'
  rw [n.points_outer, n.h'.closure_image (kcap_region (by linarith) (by linarith)) (by linarith)
    (by linarith)] at hp
  obtain ⟨v, hv, rfl⟩ := n.fit.1 hp
  exact ⟨v, hv.1, n.big hv.1, rfl⟩

/-- Points of the open outer cap. -/
theorem Nst.outer_points {p : ℂ} (hp : p ∈ points (inest g k a D).outer.inside) :
    ∃ v ∈ closure (kcap (a + 3) (3 * D / 4)), v ∈ H ∧ p = G v ∧ p = hat G k₀ v := by
  obtain ⟨v, hv, hv0, he⟩ := n.outer_closure (subset_closure hp)
  have h1 : 0 < p.im := by
    rw [n.points_outer] at hp
    obtain ⟨w, hw, rfl⟩ := hp
    exact n.h'.maps hw.1
  rw [he, n.h.im_pos hv0] at h1
  exact ⟨v, hv, h1, by rw [he, hat_up h1], he⟩

theorem Nst.back_eq {v : ℂ} (hv : v ∈ S0 δ) : back G k₀ δ (hat G k₀ v) = v := n.h.back_hat hv

/-- Real points of the outer cap. -/
theorem Nst.outer_flat {x : ℝ} (hx : x ∈ (inest g k a D).outer.flat) :
    ∃ t : ℝ, |t| < δ ∧ |t| < D ∧ (x : ℂ) = hat G k₀ (t : ℂ) := by
  have h1 := n.ha; have h2 := n.hD; have h3 := n.hδ
  have hxc : (x : ℂ) ∈ closure (points (inest g k a D).outer.inside) := by
    rw [n.points_outer, n.outR.bd]; exact Or.inr ⟨x, hx, rfl⟩
  obtain ⟨v, hv, hv0, he⟩ := n.outer_closure hxc
  have h4 : ¬ 0 < v.im := by
    rw [← n.h.im_pos hv0, ← he, Complex.ofReal_im]; exact lt_irrefl _
  rw [closure_kcap (by linarith) (by linarith)] at hv
  have h5 : v.im = 0 := le_antisymm (not_lt.1 h4) hv.1
  have h6 : v = (v.re : ℂ) := Complex.ext rfl (by simp [h5])
  have h7 : |v.re| ≤ 3 * D / 4 := by
    have h8 := hv.2
    rw [h5] at h8
    exact abs_le_of_sq_le_sq (by nlinarith) (by linarith)
  exact ⟨v.re, by linarith, by linarith, by rw [he, ← h6]⟩

theorem Nst.hat_real {t : ℝ} (ht : |t| < δ) : (hat G k₀ (t : ℂ)) = ((hat G k₀ t).re : ℂ) :=
  n.h.hat_real (abs_lt.1 ht)

theorem Nst.mid_sub : points (inest g k a D).middle.inside ⊆ points (inest g k a D).outer.inside := by
  have := n.valid.2.2.2.2.2.2.1
  exact fun z hz => by
    obtain ⟨z', hz', he⟩ := this ⟨z, hz, rfl⟩
    rwa [← OnePoint.coe_injective he]

theorem Nst.preconn : IsPreconnected (closure (points (inest g k a D).outer.inside)) := by
  rw [n.points_outer]; exact n.outR.conn.isPreconnected.closure

theorem Nst.zero_mem : (0 : ℂ) ∈ closure (points (inest g k a D).outer.inside) := by
  rw [n.points_outer, n.outR.bd]
  exact Or.inr ⟨0, ⟨n.outR.l0.le, n.outR.r0.le⟩, by simp⟩

/-- **The launch of a tip chart is valid on a nest that fits.** -/
theorem Nst.launch_valid {ℓ₃ : ℂ → ℂ} (d3 : DifferentiableOn ℂ ℓ₃ (S0 δ))
    (e3 : ∀ u ∈ S0 δ, Complex.exp (ℓ₃ u) = deriv (hat G k₀) u) {w : Word} (hw : w.ready) :
    (lch w G k₀ δ ℓ₃).valid (inest g k a D) := by
  have hc := n.h
  set N := inest g k a D with hN
  have hon : onSphere N.outer.inside = pt '' points N.outer.inside := rfl
  have hcl : closure (onSphere N.outer.inside) = pt '' closure (points N.outer.inside) := by
    rw [hon, n.points_outer, n.outR.closure_pt]
  have hemb : ∀ p : ℂ, (lch w G k₀ δ ℓ₃).embed (pt p) = pt (back G k₀ δ p) := fun p => rfl
  have hloc : localCoord (lch w G k₀ δ ℓ₃).embed = back G k₀ δ := rfl
  have hcb : ∀ p ∈ closure (points N.outer.inside), ContinuousAt (back G k₀ δ) p := fun p hp => by
    obtain ⟨v, -, h1, rfl⟩ := n.outer_closure hp
    exact hc.cont_back h1
  have hopen : IsOpen (points N.outer.inside) := isOpen_interior
  have hwall : ∀ x : ℝ, (lch w G k₀ δ ℓ₃).wall x = (back G k₀ δ x).re := fun x => rfl
  have hreal : ∀ {t : ℝ}, |t| < δ → (t : ℂ) ∈ S0 δ := fun ht => Or.inr (hc.real_mem (abs_lt.1 ht))
  refine ⟨hw, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · show pt (back G k₀ δ 0) = pt 0
    have h1 := hc.back_hat (zero_mem_S0 hc.pos)
    rw [hc.hat_zero] at h1; rw [h1]
  · rw [hcl]
    rintro _ ⟨p, hp, rfl⟩
    refine ContinuousAt.continuousWithinAt ?_
    show ContinuousAt (OnePoint.map (back G k₀ δ)) (pt p)
    rw [show pt p = ((p : ℂ) : OnePoint ℂ) from rfl, OnePoint.continuousAt_coe]
    exact OnePoint.continuous_coe.continuousAt.comp (hcb p hp)
  · rw [hcl]
    rintro _ ⟨p, hp, rfl⟩ _ ⟨p', hp', rfl⟩ he
    obtain ⟨v, -, h1, rfl⟩ := n.outer_closure hp
    obtain ⟨v', -, h1', rfl⟩ := n.outer_closure hp'
    rw [hemb, hemb, hc.back_hat h1, hc.back_hat h1'] at he
    rw [OnePoint.coe_injective he]
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨v, -, h1, -, rfl⟩ := n.outer_points hp
    rw [hemb, hc.back_hat (Or.inl h1)]
    exact ⟨v, h1, rfl⟩
  · rw [hcl]
    rintro ⟨_, ⟨p, -, rfl⟩, he⟩
    exact OnePoint.coe_ne_infty _ he
  · rw [hloc]
    intro p hp
    obtain ⟨v, -, h1, -, rfl⟩ := n.outer_points hp
    exact (hc.hasDeriv_back (Or.inl h1)).differentiableAt.differentiableWithinAt
  · intro p hp
    obtain ⟨v, -, h1, -, rfl⟩ := n.outer_points hp
    have h2 : v ∈ S0 δ := Or.inl h1
    have h3 : ContinuousAt ℓ₃ (back G k₀ δ (hat G k₀ v)) := by
      rw [hc.back_hat h2]; exact contAt_S0 d3 h2
    exact ((Complex.continuous_im.continuousAt.comp (h3.comp (hc.cont_back h2))).neg).continuousWithinAt
  · intro p hp
    obtain ⟨v, -, h1, -, rfl⟩ := n.outer_points hp
    have h2 : v ∈ S0 δ := Or.inl h1
    rw [hloc, (hc.hasDeriv_back h2).deriv]
    show ArgOf (-(ℓ₃ (back G k₀ δ (hat G k₀ v))).im) _
    rw [hc.back_hat h2]
    exact argOf_inv' (N27_1Fin.argOf_im (e3 _ h2))
  · intro x hx y hy hxy
    obtain ⟨t, h1, -, h2⟩ := n.outer_flat hx
    obtain ⟨t', h1', -, h2'⟩ := n.outer_flat hy
    rw [hwall, hwall, h2, h2', hc.back_hat (hreal h1), hc.back_hat (hreal h1'), Complex.ofReal_re,
      Complex.ofReal_re]
    by_contra h3
    have h4 := hc.hat_mono.monotoneOn (abs_lt.1 h1') (abs_lt.1 h1) (not_lt.1 h3)
    rw [← h2, ← h2', Complex.ofReal_re, Complex.ofReal_re] at h4
    exact absurd hxy (not_lt.2 h4)
  · intro x hx
    obtain ⟨t, h1, -, h2⟩ := n.outer_flat hx
    show pt (back G k₀ δ x) = pt ((back G k₀ δ x).re : ℂ)
    rw [h2, hc.back_hat (hreal h1), Complex.ofReal_re]

end Nest

/-- The derivative of the chart has argument zero on the base. -/
theorem im3_zero {G k₀ ℓ₃ : ℂ → ℂ} {δ : ℝ} (h : CapChart G δ k₀) (d3 : DifferentiableOn ℂ ℓ₃ (S0 δ))
    (e3 : ∀ u ∈ S0 δ, Complex.exp (ℓ₃ u) = deriv (hat G k₀) u) (n3 : (ℓ₃ 0).im = 0) {x : ℝ}
    (hx : x ∈ Ioo (-δ) δ) : (ℓ₃ x).im = 0 := by
  have hδ := h.pos
  have hmem : ∀ t ∈ Ioo (-δ) δ, (t : ℂ) ∈ S0 δ := fun t ht => Or.inr (h.real_mem ht)
  refine lift_unique (X := ℝ) (S := Ioo (-δ) δ) (a := fun t : ℝ => (ℓ₃ t).im) (b := fun _ => 0)
    (w := fun t : ℝ => deriv (hat G k₀) t) isPreconnected_Ioo
    (Complex.continuous_im.comp_continuousOn (d3.continuousOn.comp
      Complex.continuous_ofReal.continuousOn hmem)) continuousOn_const
    (fun t ht => N27_1Fin.argOf_im (e3 t (hmem t ht))) (fun t ht => ?_) (x₀ := 0) ⟨by linarith, hδ⟩ ?_ x hx
  · obtain ⟨a, ha, h1⟩ := h.hat_deriv ht
    rw [h1.deriv]; exact argOf_zero_of_pos ha
  · show (ℓ₃ ((0 : ℝ) : ℂ)).im = 0
    rw [Complex.ofReal_zero]; exact n3

/-- **The launch matches the model launch.** -/
theorem Nst.launch_matches {G k₀ : ℂ → ℂ} {δ : ℝ} {g k : ℂ → ℂ} {δ' a D : ℝ}
    (n : Nst G k₀ δ g k δ' a D) {ℓ₃ : ℂ → ℂ} (d3 : DifferentiableOn ℂ ℓ₃ (S0 δ))
    (e3 : ∀ u ∈ S0 δ, Complex.exp (ℓ₃ u) = deriv (hat G k₀) u) (n3 : (ℓ₃ 0).im = 0)
    {o : Opening} {w : Word} (hw : Clear w D) {c : ℝ} (ho : Clear o.word c)
    (hc : ∀ z ∈ ball (0 : ℂ) D, ‖k₀ z‖ < c) (q : ℝ) :
    o.model.matchesOn (inest g k a D) q (lch w G k₀ δ ℓ₃) := by
  intro x hx
  obtain ⟨y, h1, hyD, h2⟩ := n.outer_flat (Ioo_subset_Icc_self hx)
  have hyb : (y : ℂ) ∈ S0 δ := Or.inr (n.h.real_mem (abs_lt.1 h1))
  have hyDb : (y : ℂ) ∈ ball (0 : ℂ) D := by
    rwa [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
  have hxc : |x| < c := by
    have := hc y hyDb
    rwa [← n.h.hat_ball (n.h.real_mem (abs_lt.1 h1)), ← h2, Complex.norm_real, Real.norm_eq_abs] at this
  have hA : o.model.wall x = x := rfl
  have hB : (lch w G k₀ δ ℓ₃).wall x = y := by
    show (back G k₀ δ x).re = y
    rw [h2, n.h.back_hat hyb, Complex.ofReal_re]
  have h0 : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨by linarith [n.h.pos], n.h.pos⟩
  have e0 : (hat G k₀ ((0 : ℝ) : ℂ)).re = 0 := by rw [Complex.ofReal_zero, n.h.hat_zero]; rfl
  have ex : (hat G k₀ (y : ℂ)).re = x := by rw [← h2, Complex.ofReal_re]
  have hneg : x < 0 ↔ y < 0 := by
    have := n.h.hat_mono.lt_iff_lt (abs_lt.1 h1) h0
    simp only [e0, ex] at this
    exact this
  have hz : x = 0 ↔ y = 0 := by
    have := n.h.hat_mono.injOn.eq_iff (abs_lt.1 h1) h0
    simp only [e0, ex] at this
    exact this
  rw [hA, hB]
  refine ⟨?_, ⟨0, tendsto_const_nhds, ?_⟩, fun _ => ?_⟩
  · show x ∈ o.word.marks ↔ y ∈ w.marks
    rw [ho.marks hxc, hw.marks hyD, hz]
  · have h3 : ContinuousAt (back G k₀ δ) x := by rw [h2]; exact n.h.cont_back hyb
    have h4 : ContinuousAt ℓ₃ (back G k₀ δ x) := by
      rw [h2, n.h.back_hat hyb]; exact contAt_S0 d3 hyb
    have h5 : ContinuousAt (fun p => -(ℓ₃ (back G k₀ δ p)).im) x :=
      (Complex.continuous_im.continuousAt.comp (h4.comp h3)).neg
    have h6 : -(ℓ₃ (back G k₀ δ x)).im = 0 := by
      rw [h2, n.h.back_hat hyb, im3_zero n.h d3 e3 n3 (abs_lt.1 h1), neg_zero]
    have h7 := h5.tendsto
    simp only [h6] at h7
    exact h7.mono_left nhdsWithin_le_nhds
  · show o.word.heights q x = w.heights q y
    rw [ho.heights q hxc, hw.heights q hyD]
    simp only [hneg]

end IGBlueprint.Lib.N27_3Fin
