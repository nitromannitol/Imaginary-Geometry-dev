import IGBlueprint.Lib.N27_3FinLaunch
import IGBlueprint.Lib.N27_5FinTerm
import IGBlueprint.Lib.N27_5FinTipA

/-!
# Node 27.6: a chart at the tip with a smaller region as a launch

The lemmas of `N27_1FinLaunch` and `N27_1FinMatch` for an arbitrary tip chart `G` (`N27_3Fin.Tip`) and a chart `G₂` of a
region in its half-plane: `launch_valid`, `launch_matches`, `sameBranch_back`. The proofs are those of node 27.1; the wall
of 27.1 plays no role in them.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N27_6Fin

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N24_3Fin IGBlueprint.Lib.N27_3Fin
open IGBlueprint.Lib.N27_1Fin hiding outer_closure outer_points outer_flat launch_valid launch_matches mid_sub_outer
  preconn_outer zero_mem_outer sameBranch_back argOf_diff argOf_arg argOf_im

section Launch

variable {K : Set ℂ} {o : Opening} {G k₀ : ℂ → ℂ} {δ : ℝ} (C : Tip K o G k₀ δ)
  {ℓ₁ ℓ₂ ℓ₃ : ℂ → ℂ} (L : Logs o G k₀ δ ℓ₁ ℓ₂ ℓ₃) {G₂ k₂ : ℂ → ℂ} {δ₂ : ℝ} (h₂ : CapChart G₂ δ₂ k₂)
  (hm : MapsTo k₂ (ball 0 δ₂) (ball 0 δ)) {a d : ℝ} (ha : 0 < a) (hd : 0 < d) (hdδ : d < δ₂)

include C h₂ hm ha hd hdδ

/-- Points of the closed outer cap. -/
theorem outer_closure {p : ℂ} (hp : p ∈ closure (points (inest (G ∘ G₂) (k₀ ∘ k₂) a d).outer.inside)) :
    ∃ v ∈ closure (kcap (a + 2) (d / 2)), v ∈ S0 δ₂ ∧ hat G₂ k₂ v ∈ S0 δ ∧ p = hat G k₀ (hat G₂ k₂ v) := by
  have hc := C.chart.comp h₂ hm
  have hr := kcap_region (h := a + 2) (d := d / 2) (by linarith) (by linarith)
  have hri := hc.icap_region (a := a + 2) (d := d / 2) (by linarith) (by linarith) (by linarith)
  have h1 : points (inest (G ∘ G₂) (k₀ ∘ k₂) a d).outer.inside = (G ∘ G₂) '' kcap (a + 2) (d / 2) :=
    points_win hri.op
  rw [h1, hc.closure_image hr (by linarith) (by linarith)] at hp
  obtain ⟨v, hv, rfl⟩ := hp
  have hv' : v ∈ S0 δ₂ := hc.dom' hr (by linarith) (by linarith) hv
  exact ⟨v, hv, hv', C.chart.hat_mem h₂ hm hv', C.chart.hat_comp h₂ hm hv'⟩

/-- Points of the open outer cap. -/
theorem outer_points {p : ℂ} (hp : p ∈ points (inest (G ∘ G₂) (k₀ ∘ k₂) a d).outer.inside) :
    ∃ v ∈ kcap (a + 2) (d / 2), G₂ v ∈ H ∧ p = hat G k₀ (G₂ v) := by
  have hc := C.chart.comp h₂ hm
  have hri := hc.icap_region (a := a + 2) (d := d / 2) (by linarith) (by linarith) (by linarith)
  have h1 : points (inest (G ∘ G₂) (k₀ ∘ k₂) a d).outer.inside = (G ∘ G₂) '' kcap (a + 2) (d / 2) :=
    points_win hri.op
  rw [h1] at hp
  obtain ⟨v, hv, rfl⟩ := hp
  have : G₂ v ∈ H := h₂.maps hv.1
  exact ⟨v, hv, this, by rw [hat_up this]; rfl⟩

/-- Real points of the outer cap. -/
theorem outer_flat {x : ℝ} (hx : x ∈ (inest (G ∘ G₂) (k₀ ∘ k₂) a d).outer.flat) :
    ∃ t ∈ Icc (-(d / 2)) (d / 2), x = (hat (G ∘ G₂) (k₀ ∘ k₂) (t : ℂ)).re ∧
      (hat G₂ k₂ t).re ∈ Ioo (-δ) δ ∧ (x : ℂ) = hat G k₀ ((hat G₂ k₂ t).re : ℂ) := by
  have hc := C.chart.comp h₂ hm
  have hsub : Icc (-(d / 2)) (d / 2) ⊆ Ioo (-δ₂) δ₂ := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hcont : ContinuousOn (fun t : ℝ => (hat (G ∘ G₂) (k₀ ∘ k₂) (t : ℂ)).re) (Icc (-(d / 2)) (d / 2)) :=
    fun t ht => (Complex.continuous_re.continuousAt.comp (((hc.analyticAt
      (Or.inr (hc.real_mem (hsub ht)))).continuousAt.comp Complex.continuous_ofReal.continuousAt))).continuousWithinAt
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc (by linarith) hcont hx
  have ht' := hsub ht
  have h1 : (t : ℂ) ∈ S0 δ₂ := Or.inr (hc.real_mem ht')
  have h2 := C.chart.hat_comp h₂ hm h1
  have h3 := h₂.hat_real ht'
  have h4 : hat G₂ k₂ t ∈ ball (0 : ℂ) δ := by
    rw [h₂.hat_ball (hc.real_mem ht')]; exact hm (hc.real_mem ht')
  refine ⟨t, ht, he.symm, ?_, ?_⟩
  · rw [h3, mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs] at h4
    exact abs_lt.1 h4
  · rw [← h3, ← h2, hc.hat_real ht', ← he]

include L

/-- **The corridor launch is valid.** -/
theorem launch_valid {w : Word} (hw : w.ready) :
    (lch w G k₀ δ ℓ₃).valid (inest (G ∘ G₂) (k₀ ∘ k₂) a d) := by
  have hc := C.chart.comp h₂ hm
  set N := inest (G ∘ G₂) (k₀ ∘ k₂) a d with hN
  have hri := hc.icap_region (a := a + 2) (d := d / 2) (by linarith) (by linarith) (by linarith)
  have hon : onSphere N.outer.inside = pt '' points N.outer.inside := rfl
  have hcl : closure (onSphere N.outer.inside) = pt '' closure (points N.outer.inside) := by
    have h1 : points N.outer.inside = (G ∘ G₂) '' kcap (a + 2) (d / 2) := points_win hri.op
    rw [hon, h1, hri.closure_pt]
  have hemb : ∀ p : ℂ, (lch w G k₀ δ ℓ₃).embed (pt p) = pt (back G k₀ δ p) := fun p => rfl
  have hloc : localCoord (lch w G k₀ δ ℓ₃).embed = back G k₀ δ := rfl
  have hcb : ∀ p ∈ closure (points N.outer.inside), ContinuousAt (back G k₀ δ) p := fun p hp => by
    obtain ⟨v, -, -, h1, rfl⟩ := outer_closure C h₂ hm ha hd hdδ hp
    exact C.chart.cont_back h1
  have hopen : IsOpen (points N.outer.inside) := isOpen_interior
  have hwall : ∀ x : ℝ, (lch w G k₀ δ ℓ₃).wall x = (back G k₀ δ x).re := fun x => rfl
  refine ⟨hw, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · show pt (back G k₀ δ 0) = pt 0
    have h1 := C.chart.back_hat (zero_mem_S0 C.chart.pos)
    rw [C.chart.hat_zero] at h1; rw [h1]
  · rw [hcl]
    rintro _ ⟨p, hp, rfl⟩
    refine ContinuousAt.continuousWithinAt ?_
    show ContinuousAt (OnePoint.map (back G k₀ δ)) (pt p)
    rw [show pt p = ((p : ℂ) : OnePoint ℂ) from rfl, OnePoint.continuousAt_coe]
    exact OnePoint.continuous_coe.continuousAt.comp (hcb p hp)
  · rw [hcl]
    rintro _ ⟨p, hp, rfl⟩ _ ⟨p', hp', rfl⟩ he
    obtain ⟨v, -, -, h1, rfl⟩ := outer_closure C h₂ hm ha hd hdδ hp
    obtain ⟨v', -, -, h1', rfl⟩ := outer_closure C h₂ hm ha hd hdδ hp'
    rw [hemb, hemb, C.chart.back_hat h1, C.chart.back_hat h1'] at he
    rw [OnePoint.coe_injective he]
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨v, -, h1, rfl⟩ := outer_points C h₂ hm ha hd hdδ hp
    rw [hemb, C.chart.back_hat (Or.inl h1)]
    exact ⟨G₂ v, h1, rfl⟩
  · rw [hcl]
    rintro ⟨_, ⟨p, -, rfl⟩, he⟩
    exact OnePoint.coe_ne_infty _ he
  · rw [hloc]
    intro p hp
    obtain ⟨v, -, h1, rfl⟩ := outer_points C h₂ hm ha hd hdδ hp
    exact (C.chart.hasDeriv_back (Or.inl h1)).differentiableAt.differentiableWithinAt
  · intro p hp
    obtain ⟨v, -, h1, rfl⟩ := outer_points C h₂ hm ha hd hdδ hp
    have h2 : (G₂ v) ∈ S0 δ := Or.inl h1
    have h3 : ContinuousAt ℓ₃ (back G k₀ δ (hat G k₀ (G₂ v))) := by
      rw [C.chart.back_hat h2]; exact contAt_S0 L.d3 h2
    exact ((Complex.continuous_im.continuousAt.comp (h3.comp (C.chart.cont_back h2))).neg).continuousWithinAt
  · intro p hp
    obtain ⟨v, -, h1, rfl⟩ := outer_points C h₂ hm ha hd hdδ hp
    have h2 : (G₂ v) ∈ S0 δ := Or.inl h1
    rw [hloc, (C.chart.hasDeriv_back h2).deriv]
    show ArgOf (-(ℓ₃ (back G k₀ δ (hat G k₀ (G₂ v)))).im) _
    rw [C.chart.back_hat h2]
    exact argOf_inv' (N27_1Fin.argOf_im (L.e3 _ h2))
  · intro x hx y hy hxy
    obtain ⟨t, -, -, h1, h2⟩ := outer_flat C h₂ hm ha hd hdδ hx
    obtain ⟨t', -, -, h1', h2'⟩ := outer_flat C h₂ hm ha hd hdδ hy
    rw [hwall, hwall, h2, h2', C.chart.back_hat (Or.inr (C.chart.real_mem h1)),
      C.chart.back_hat (Or.inr (C.chart.real_mem h1')), Complex.ofReal_re, Complex.ofReal_re]
    by_contra h3
    have h4 := C.chart.hat_mono.monotoneOn h1' h1 (not_lt.1 h3)
    rw [← h2, ← h2', Complex.ofReal_re, Complex.ofReal_re] at h4
    exact absurd hxy (not_lt.2 h4)
  · intro x hx
    obtain ⟨t, -, -, h1, h2⟩ := outer_flat C h₂ hm ha hd hdδ hx
    show pt (back G k₀ δ x) = pt ((back G k₀ δ x).re : ℂ)
    rw [h2, C.chart.back_hat (Or.inr (C.chart.real_mem h1)), Complex.ofReal_re]

end Launch

section Match

variable {K : Set ℂ} {o : Opening} {G k₀ : ℂ → ℂ} {δ : ℝ} (C : Tip K o G k₀ δ)
  {ℓ₁ ℓ₂ ℓ₃ : ℂ → ℂ} (L : Logs o G k₀ δ ℓ₁ ℓ₂ ℓ₃) {G₂ k₂ : ℂ → ℂ} {δ₂ : ℝ} (h₂ : CapChart G₂ δ₂ k₂)
  {r' : ℝ} (hr' : r' ≤ δ) (hm : MapsTo k₂ (ball 0 δ₂) (ball 0 r')) {a d : ℝ} (ha : 0 < a) (hd : 0 < d)
  (hdδ : d < δ₂)

include C L h₂ hr' hm ha hd hdδ

/-- **The corridor launch matches the model launch.** -/
theorem launch_matches {w : Word} (hw : Clear w r') {c : ℝ} (ho : Clear o.word c)
    (hc : ∀ z ∈ ball (0 : ℂ) δ₂, ‖k₀ (k₂ z)‖ < c) (q : ℝ) :
    o.model.matchesOn (inest (G ∘ G₂) (k₀ ∘ k₂) a d) q (lch w G k₀ δ ℓ₃) := by
  have hm' : MapsTo k₂ (ball 0 δ₂) (ball 0 δ) := hm.mono_right (ball_subset_ball hr')
  intro x hx
  obtain ⟨t, ht, -, h1, h2⟩ := outer_flat C h₂ hm' ha hd hdδ (Ioo_subset_Icc_self hx)
  have ht' : t ∈ Ioo (-δ₂) δ₂ := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have htb : (t : ℂ) ∈ ball (0 : ℂ) δ₂ := h₂.real_mem ht'
  set y : ℝ := (hat G₂ k₂ t).re with hy
  have hyk : (y : ℂ) = k₂ t := by rw [hy, ← h₂.hat_real ht', h₂.hat_ball htb]
  have hyr : |y| < r' := by
    have := mem_ball_zero_iff.1 (hm htb)
    rwa [← hyk, Complex.norm_real, Real.norm_eq_abs] at this
  have hyb : (y : ℂ) ∈ S0 δ := Or.inr (C.chart.real_mem h1)
  have hxc : |x| < c := by
    have := hc t htb
    rw [← hyk, ← C.chart.hat_ball (C.chart.real_mem h1), ← h2, Complex.norm_real, Real.norm_eq_abs] at this
    exact this
  have hA : o.model.wall x = x := rfl
  have hB : (lch w G k₀ δ ℓ₃).wall x = y := by
    show (back G k₀ δ x).re = y
    rw [h2, C.chart.back_hat hyb, Complex.ofReal_re]
  have h0 : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨by linarith [C.chart.pos], C.chart.pos⟩
  have e0 : (hat G k₀ ((0 : ℝ) : ℂ)).re = 0 := by rw [Complex.ofReal_zero, C.chart.hat_zero]; rfl
  have ex : (hat G k₀ (y : ℂ)).re = x := by rw [← h2, Complex.ofReal_re]
  have hneg : x < 0 ↔ y < 0 := by
    have := C.chart.hat_mono.lt_iff_lt h1 h0
    simp only [e0, ex] at this
    exact this
  have hz : x = 0 ↔ y = 0 := by
    have := C.chart.hat_mono.injOn.eq_iff h1 h0
    simp only [e0, ex] at this
    exact this
  rw [hA, hB]
  refine ⟨?_, ⟨0, tendsto_const_nhds, ?_⟩, fun _ => ?_⟩
  · show x ∈ o.word.marks ↔ y ∈ w.marks
    rw [ho.marks hxc, hw.marks hyr, hz]
  · have h3 : ContinuousAt (back G k₀ δ) x := by rw [h2]; exact C.chart.cont_back hyb
    have h4 : ContinuousAt ℓ₃ (back G k₀ δ x) := by
      rw [h2, C.chart.back_hat hyb]; exact contAt_S0 L.d3 hyb
    have h5 : ContinuousAt (fun p => -(ℓ₃ (back G k₀ δ p)).im) x :=
      (Complex.continuous_im.continuousAt.comp (h4.comp h3)).neg
    have h6 : -(ℓ₃ (back G k₀ δ x)).im = 0 := by
      rw [h2, C.chart.back_hat hyb, im3_zero C.chart L.d3 L.e3 L.n3 h1, neg_zero]
    have h7 := h5.tendsto
    simp only [h6] at h7
    exact h7.mono_left nhdsWithin_le_nhds
  · show o.word.heights q x = w.heights q y
    rw [ho.heights q hxc, hw.heights q hyr]
    simp only [hneg]

omit L in
theorem mid_sub_outer : points (inest (G ∘ G₂) (k₀ ∘ k₂) a d).middle.inside ⊆
    points (inest (G ∘ G₂) (k₀ ∘ k₂) a d).outer.inside := by
  have hm' : MapsTo k₂ (ball 0 δ₂) (ball 0 δ) := hm.mono_right (ball_subset_ball hr')
  have hv := (C.chart.comp h₂ hm').inest_valid (a := a) (d := d) ha hd hdδ
  have := hv.2.2.2.2.2.2.1
  exact fun z hz => by
    obtain ⟨z', hz', he⟩ := this ⟨z, hz, rfl⟩
    rwa [← OnePoint.coe_injective he]

omit L in
theorem preconn_outer : IsPreconnected (closure (points (inest (G ∘ G₂) (k₀ ∘ k₂) a d).outer.inside)) := by
  have hm' : MapsTo k₂ (ball 0 δ₂) (ball 0 δ) := hm.mono_right (ball_subset_ball hr')
  have hri := (C.chart.comp h₂ hm').icap_region (a := a + 2) (d := d / 2) (by linarith) (by linarith) (by linarith)
  have h1 : points (inest (G ∘ G₂) (k₀ ∘ k₂) a d).outer.inside = (G ∘ G₂) '' kcap (a + 2) (d / 2) :=
    points_win hri.op
  rw [h1]; exact hri.conn.isPreconnected.closure

omit L in
theorem zero_mem_outer : (0 : ℂ) ∈ closure (points (inest (G ∘ G₂) (k₀ ∘ k₂) a d).outer.inside) := by
  have hm' : MapsTo k₂ (ball 0 δ₂) (ball 0 δ) := hm.mono_right (ball_subset_ball hr')
  have hri := (C.chart.comp h₂ hm').icap_region (a := a + 2) (d := d / 2) (by linarith) (by linarith) (by linarith)
  have h1 : points (inest (G ∘ G₂) (k₀ ∘ k₂) a d).outer.inside = (G ∘ G₂) '' kcap (a + 2) (d / 2) :=
    points_win hri.op
  rw [h1, hri.bd]
  exact Or.inr ⟨0, ⟨hri.l0.le, hri.r0.le⟩, by simp⟩

/-- The branches of the frozen window term are the logarithms of the corridor. -/
theorem sameBranch_back {ℓ : ℂ → ℂ} (hℓ : DifferentiableOn ℂ ℓ (S0 δ)) {g : ℂ → ℂ}
    (he : ∀ u ∈ S0 δ, Complex.exp (ℓ u) = g (hat G k₀ u)) {α : ℝ} (h0 : (ℓ 0).im = α) {u : ℂ}
    (hu : u ∈ H) (hp : G u ∈ points (inest (G ∘ G₂) (k₀ ∘ k₂) a d).outer.inside) :
    Opening.sameBranch (inest (G ∘ G₂) (k₀ ∘ k₂) a d) g α (G u) = (ℓ u).im := by
  have hm' : MapsTo k₂ (ball 0 δ₂) (ball 0 δ) := hm.mono_right (ball_subset_ball hr')
  have hz := zero_mem_S0 C.chart.pos
  have hb0 : back G k₀ δ 0 = 0 := by
    have := C.chart.back_hat hz; rwa [C.chart.hat_zero] at this
  set Z := closure (points (inest (G ∘ G₂) (k₀ ∘ k₂) a d).outer.inside) with hZ
  have hc : ContinuousOn (fun p => (ℓ (back G k₀ δ p)).im) Z := fun p hp => by
    obtain ⟨v, -, -, h1, rfl⟩ := outer_closure C h₂ hm' ha hd hdδ hp
    have h3 : ContinuousAt ℓ (back G k₀ δ (hat G k₀ (hat G₂ k₂ v))) := by
      rw [C.chart.back_hat h1]; exact contAt_S0 hℓ h1
    exact (Complex.continuous_im.continuousAt.comp (h3.comp (C.chart.cont_back h1))).continuousWithinAt
  have hg : ∀ p ∈ Z, ArgOf (ℓ (back G k₀ δ p)).im (g p) := fun p hp => by
    obtain ⟨v, -, -, h1, rfl⟩ := outer_closure C h₂ hm' ha hd hdδ hp
    rw [C.chart.back_hat h1]; exact N27_1Fin.argOf_im (he _ h1)
  have h := Classical.epsilon_spec (p := fun l' : ℂ → ℝ =>
    ContinuousOn l' Z ∧ l' 0 = α ∧ ∀ z ∈ Z, ArgOf (l' z) (g z))
    ⟨_, hc, by rw [hb0]; exact h0, hg⟩
  have h1 := lift_unique (preconn_outer C h₂ hr' hm ha hd hdδ) h.1 hc h.2.2 hg
    (zero_mem_outer C h₂ hr' hm ha hd hdδ) (by rw [h.2.1, hb0]; exact h0.symm) (G u) (subset_closure hp)
  refine h1.trans ?_
  have h2 := C.chart.back_hat (z := u) (Or.inl hu)
  rw [hat_up hu] at h2
  rw [h2]

end Match

end IGBlueprint.Lib.N27_6Fin
