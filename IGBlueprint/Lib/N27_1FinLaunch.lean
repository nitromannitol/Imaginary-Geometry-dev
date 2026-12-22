import IGBlueprint.Lib.N27_1FinWall
import IGBlueprint.InteriorTests

/-!
# Node 27.1: the corridor as a launch

The inverse of the corridor map gives a second launch on the image caps. `launch_valid` checks the
frozen conditions, `launch_matches` the matching with the model launch of the opening.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N27_1Fin

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N24_3Fin

/-! ### The inverse of an extended chart -/

section Inverse

variable {g k : ℂ → ℂ} {δ : ℝ} (h : CapChart g δ k)
include h

theorem CapChart.im_pos {z : ℂ} (hz : z ∈ S0 δ) : (0 < (hat g k z).im ↔ 0 < z.im) := by
  constructor
  · intro h1
    by_contra h2
    rcases hz with h3 | h3
    · exact h2 h3
    have h3' : z ∈ ball ((0 : ℝ) : ℂ) δ := by rwa [ball_zero_cast]
    rw [h.hat_ball h3] at h1
    rcases lt_or_eq_of_le (not_lt.1 h2) with h4 | h4
    · exact absurd h1 (not_lt.2 (h.flat.down z h3' h4).le)
    · rw [h.flat.real z h3' h4] at h1; exact lt_irrefl _ h1
  · intro h1; rw [hat_up h1]; exact h.maps h1

theorem CapChart.injS0 : InjOn (hat g k) (S0 δ) := by
  intro z hz w hw he
  by_cases h1 : 0 < z.im
  · have h2 : 0 < w.im := by rw [← h.im_pos hw, ← he, h.im_pos hz]; exact h1
    rw [hat_up h1, hat_up h2] at he
    exact h.inj h1 h2 he
  · have h2 : ¬ 0 < w.im := by rw [← h.im_pos hw, ← he, h.im_pos hz]; exact h1
    have h3 : z ∈ ball (0 : ℂ) δ := hz.resolve_left h1
    have h4 : w ∈ ball (0 : ℂ) δ := hw.resolve_left h2
    rw [h.hat_ball h3, h.hat_ball h4] at he
    exact h.flat.inj (by rwa [ball_zero_cast]) (by rwa [ball_zero_cast]) he

theorem CapChart.diffS0 : DifferentiableOn ℂ (hat g k) (S0 δ) := fun _ hz =>
  (h.analyticAt hz).differentiableAt.differentiableWithinAt

end Inverse

/-- The inverse of the extended chart. -/
def back (g k : ℂ → ℂ) (δ : ℝ) : ℂ → ℂ := Function.invFunOn (hat g k) (S0 δ)

section Back

variable {g k : ℂ → ℂ} {δ : ℝ} (h : CapChart g δ k)
include h

theorem CapChart.back_hat {z : ℂ} (hz : z ∈ S0 δ) : back g k δ (hat g k z) = z :=
  h.injS0.leftInvOn_invFunOn hz

theorem CapChart.hasDeriv_back {z : ℂ} (hz : z ∈ S0 δ) :
    HasDerivAt (back g k δ) (deriv (hat g k) z)⁻¹ (hat g k z) := by
  have h1 := QuantumZipper.CA.hasDerivAt_univalentOPH_symm (isOpen_S0 δ) h.diffS0 h.injS0
    (mem_image_of_mem _ hz)
  have h2 : (QuantumZipper.CA.univalentOPH (isOpen_S0 δ) h.diffS0 h.injS0).symm (hat g k z) = z :=
    QuantumZipper.CA.univalentOPH_symm_apply_apply (isOpen_S0 δ) h.diffS0 h.injS0 hz
  rw [h2] at h1
  have ho : IsOpen (hat g k '' S0 δ) :=
    (QuantumZipper.CA.univalentOPH (isOpen_S0 δ) h.diffS0 h.injS0).open_target
  refine h1.congr_of_eventuallyEq (eventuallyEq_of_mem (ho.mem_nhds (mem_image_of_mem _ hz)) ?_)
  rintro _ ⟨w, hw, rfl⟩
  rw [h.back_hat hw]
  exact (QuantumZipper.CA.univalentOPH_symm_apply_apply (isOpen_S0 δ) h.diffS0 h.injS0 hw).symm

theorem CapChart.cont_back {z : ℂ} (hz : z ∈ S0 δ) : ContinuousAt (back g k δ) (hat g k z) :=
  (h.hasDeriv_back hz).continuousAt

/-- Composition of two charts. -/
theorem CapChart.comp {g₂ k₂ : ℂ → ℂ} {δ₂ : ℝ} (h₂ : CapChart g₂ δ₂ k₂)
    (hm : MapsTo k₂ (ball 0 δ₂) (ball 0 δ)) : CapChart (g ∘ g₂) δ₂ (k ∘ k₂) := by
  refine ⟨h₂.pos, h.diff.comp h₂.diff h₂.maps, h.inj.comp h₂.inj h₂.maps, h.maps.comp h₂.maps,
    h.flat.comp h₂.flat (by rwa [ball_zero_cast, ball_zero_cast]), ?_, fun z hz => ?_⟩
  · show k (k₂ 0) = 0; rw [h₂.zero, h.zero]
  · show g (g₂ z) = k (k₂ z)
    rw [← h₂.eq hz]
    exact h.eq ⟨h₂.maps hz.1, by rw [h₂.eq hz]; exact hm hz.2⟩

theorem CapChart.hat_mem {g₂ k₂ : ℂ → ℂ} {δ₂ : ℝ} (h₂ : CapChart g₂ δ₂ k₂)
    (hm : MapsTo k₂ (ball 0 δ₂) (ball 0 δ)) {z : ℂ} (hz : z ∈ S0 δ₂) : hat g₂ k₂ z ∈ S0 δ := by
  by_cases h1 : 0 < z.im
  · left; rw [hat_up h1]; exact h₂.maps h1
  · right; rw [h₂.hat_ball (hz.resolve_left h1)]; exact hm (hz.resolve_left h1)

theorem CapChart.hat_comp {g₂ k₂ : ℂ → ℂ} {δ₂ : ℝ} (h₂ : CapChart g₂ δ₂ k₂)
    (hm : MapsTo k₂ (ball 0 δ₂) (ball 0 δ)) {z : ℂ} (hz : z ∈ S0 δ₂) :
    hat (g ∘ g₂) (k ∘ k₂) z = hat g k (hat g₂ k₂ z) := by
  by_cases h1 : 0 < z.im
  · rw [hat_up h1, hat_up h1, hat_up (h₂.maps h1)]; rfl
  · have h2 := hz.resolve_left h1
    rw [(h.comp h₂ hm).hat_ball h2, h₂.hat_ball h2, h.hat_ball (hm h2)]; rfl

end Back

/-- The corridor launch. -/
def lch (w : Word) (g k : ℂ → ℂ) (δ : ℝ) (ℓ₃ : ℂ → ℂ) : Launch :=
  ⟨w, OnePoint.map (back g k δ), fun p => -(ℓ₃ (back g k δ p)).im⟩

theorem argOf_inv' {a : ℝ} {z : ℂ} (hz : ArgOf a z) : ArgOf (-a) z⁻¹ := by
  refine ⟨inv_ne_zero hz.1, ?_⟩
  have : cis (-a) = (cis a)⁻¹ := by
    unfold cis; rw [← Complex.exp_neg]; push_cast; ring_nf
  rw [this, norm_inv, Complex.ofReal_inv, ← mul_inv, ← hz.2]

section Launch

variable {K : Set ℂ} {o : Opening} {s : ℝ} {G k₀ Q : ℂ → ℂ} {δ : ℝ} (C : Corr K o s G k₀ Q δ)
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
    exact argOf_inv' (argOf_im (L.e3 _ h2))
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

end IGBlueprint.Lib.N27_1Fin
