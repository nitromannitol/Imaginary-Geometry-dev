import IGBlueprint.Lib.N27_1FinCapB

/-!
# Node 27.1: conformal images of caps
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N27_1Fin

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N24_3Fin

local notation "I" => unitInterval

theorem ball_zero_cast (δ : ℝ) : Metric.ball ((0 : ℝ) : ℂ) δ = Metric.ball (0 : ℂ) δ := by
  rw [Complex.ofReal_zero]

section Chart

variable {g k : ℂ → ℂ} {δ : ℝ} (h : CapChart g δ k)
include h

theorem CapChart.real_mem {x : ℝ} (hx : x ∈ Ioo (-δ) δ) : (x : ℂ) ∈ Metric.ball (0 : ℂ) δ := by
  rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact abs_lt.2 hx

theorem CapChart.hat_real {x : ℝ} (hx : x ∈ Ioo (-δ) δ) :
    hat g k x = ((hat g k x).re : ℂ) := by
  have h1 := h.real_mem hx
  refine Complex.ext rfl ?_
  rw [h.hat_ball h1, h.flat.real x (by rw [ball_zero_cast]; exact h1) (Complex.ofReal_im x)]
  simp

/-- The boundary values are strictly increasing. -/
theorem CapChart.hat_mono : StrictMonoOn (fun x : ℝ => (hat g k x).re) (Ioo (-δ) δ) := by
  have hd : ∀ x ∈ Ioo (-δ) δ, HasDerivAt (fun x : ℝ => (hat g k x).re) (deriv k x).re x := by
    intro x hx
    have h1 := h.real_mem hx
    have h2 : DifferentiableAt ℂ k x :=
      h.flat.diff.differentiableAt (by rw [ball_zero_cast]; exact Metric.isOpen_ball.mem_nhds h1)
    have h3 : HasDerivAt (hat g k) (deriv k x) x := h2.hasDerivAt.congr_of_eventuallyEq
      (eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds h1) fun w hw => h.hat_ball hw)
    exact h3.real_of_complex
  refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    fun x hx => ?_
  rw [interior_Ioo] at hx
  rw [(hd x hx).deriv]
  exact (h.flat.pos x (by rw [ball_zero_cast]; exact h.real_mem hx)).2

theorem CapChart.hat_zero : hat g k 0 = 0 := by
  rw [h.hat_ball (Metric.mem_ball_self h.pos), h.zero]

theorem CapChart.hat_deriv {x : ℝ} (hx : x ∈ Ioo (-δ) δ) :
    ∃ a : ℝ, 0 < a ∧ HasDerivAt (hat g k) (a : ℂ) x := by
  have h1 := h.real_mem hx
  have h2 : DifferentiableAt ℂ k x :=
    h.flat.diff.differentiableAt (by rw [ball_zero_cast]; exact Metric.isOpen_ball.mem_nhds h1)
  have h3 : HasDerivAt (hat g k) (deriv k x) x := h2.hasDerivAt.congr_of_eventuallyEq
    (eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds h1) fun w hw => h.hat_ball hw)
  have h4 := h.flat.pos x (by rw [ball_zero_cast]; exact h1)
  refine ⟨(deriv k x).re, h4.2, ?_⟩
  rwa [show (((deriv k x).re : ℝ) : ℂ) = deriv k x from Complex.ext rfl (by simpa using h4.1.symm)]

section Image

variable {S : Set ℂ} {l r : ℝ} {γ : ℝ → ℂ} (hR : CapRegion l r γ S) (hl : -δ < l) (hr : r < δ)
include hR hl hr

theorem CapChart.dom {z : ℂ} (hz : z ∈ closure S) :
    0 < z.im ∨ (z.im = 0 ∧ z ∈ Metric.ball (0 : ℂ) δ) := by
  have hreal : ∀ x ∈ Icc l r, ((x : ℂ).im = 0 ∧ (x : ℂ) ∈ Metric.ball (0 : ℂ) δ) := fun x hx =>
    ⟨Complex.ofReal_im x, h.real_mem ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩
  have hlr : l ≤ r := (hR.l0.trans hR.r0).le
  rw [hR.bd] at hz
  rcases hz with (hz | ⟨t, ht, rfl⟩) | ⟨x, hx, rfl⟩
  · exact Or.inl (hR.up hz)
  · rcases eq_or_lt_of_le ht.1 with h0 | h0
    · rw [← h0, hR.arc.zero]; exact Or.inr (hreal l ⟨le_rfl, hlr⟩)
    · rcases eq_or_lt_of_le ht.2 with h1 | h1
      · rw [h1, hR.arc.one]; exact Or.inr (hreal r ⟨hlr, le_rfl⟩)
      · exact Or.inl (hR.arc.up t ⟨h0, h1⟩)
  · exact Or.inr (hreal x hx)

theorem CapChart.dom' {z : ℂ} (hz : z ∈ closure S) : 0 < z.im ∨ z ∈ Metric.ball (0 : ℂ) δ :=
  (h.dom hR hl hr hz).imp id fun h => h.2

theorem CapChart.contOn : ContinuousOn (hat g k) (closure S) := fun z hz =>
  (h.analyticAt (h.dom' hR hl hr hz)).continuousAt.continuousWithinAt

theorem CapChart.injC : InjOn (hat g k) (closure S) := h.hat_injOn fun _ hz => h.dom hR hl hr hz

theorem CapChart.image_eq : g '' S = hat g k '' S :=
  image_congr fun _ hz => (hat_up (hR.up hz)).symm

theorem CapChart.closure_image : closure (g '' S) = hat g k '' closure S := by
  rw [h.image_eq hR hl hr]
  refine Subset.antisymm (closure_minimal (image_mono subset_closure)
    (hR.cpt.image_of_continuousOn (h.contOn hR hl hr)).isClosed) ?_
  exact (h.contOn hR hl hr).image_closure

theorem CapChart.arc_mem {t : ℝ} (ht : t ∈ I) : γ t ∈ closure S := by
  rw [hR.bd]; exact Or.inl (Or.inr ⟨t, ht, rfl⟩)

theorem CapChart.image : CapRegion (hat g k l).re (hat g k r).re (hat g k ∘ γ) (g '' S) := by
  have hlr : l < r := hR.l0.trans hR.r0
  have hlI : l ∈ Ioo (-δ) δ := ⟨hl, hlr.trans hr⟩
  have hrI : r ∈ Ioo (-δ) δ := ⟨hl.trans hlr, hr⟩
  have h0I : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨by linarith [h.pos], h.pos⟩
  have hz0 : (hat g k ((0 : ℝ) : ℂ)).re = 0 := by rw [Complex.ofReal_zero, h.hat_zero]; rfl
  have hIcc : Icc l r ⊆ Ioo (-δ) δ := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hder : ∀ (t x : ℝ), t ∈ I → γ t = x → x ∈ Ioo (-δ) δ → (derivWithin γ I t).im ≠ 0 →
      (derivWithin (hat g k ∘ γ) I t).im ≠ 0 := by
    intro t x ht hx hxI hne
    obtain ⟨a, ha, hd⟩ := h.hat_deriv hxI
    have h1 : HasDerivWithinAt γ (derivWithin γ I t) I t :=
      ((hR.arc.smooth t ht).differentiableWithinAt (by simp)).hasDerivWithinAt
    rw [← hx] at hd
    have h2 := (hd.comp_hasDerivWithinAt t h1).derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)
    rw [h2, Complex.im_ofReal_mul]
    exact mul_ne_zero ha.ne' hne
  refine ⟨⟨fun t ht => ?_, ?_, ?_, ?_, fun t ht => ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 := (h.analyticAt (h.dom' hR hl hr (h.arc_mem hR hl hr ht)))
    exact ((h1.contDiffAt (n := ((⊤ : ℕ∞) : WithTop ℕ∞))).restrict_scalars ℝ).comp_contDiffWithinAt t
      (hR.arc.smooth t ht)
  · exact (h.injC hR hl hr).comp hR.arc.inj fun t ht => h.arc_mem hR hl hr ht
  · show hat g k (γ 0) = _
    rw [hR.arc.zero]; exact h.hat_real hlI
  · show hat g k (γ 1) = _
    rw [hR.arc.one]; exact h.hat_real hrI
  · show 0 < (hat g k (γ t)).im
    have h1 := hR.arc.up t ht
    rw [hat_up h1]; exact h.maps h1
  · exact hder 0 l ⟨le_rfl, zero_le_one⟩ hR.arc.zero hlI hR.arc.d0
  · exact hder 1 r ⟨zero_le_one, le_rfl⟩ hR.arc.one hrI hR.arc.d1
  · rw [← hz0]; exact h.hat_mono hlI h0I hR.l0
  · rw [← hz0]; exact h.hat_mono h0I hrI hR.r0
  · exact (QuantumZipper.CA.univalentOPH hR.op (h.diff.mono hR.up) (h.inj.mono hR.up)).open_target
  · exact hR.conn.image _ (h.diff.continuousOn.mono hR.up)
  · rintro _ ⟨z, hz, rfl⟩; exact h.maps (hR.up hz)
  · rw [h.closure_image hR hl hr]
    exact hR.cpt.image_of_continuousOn (h.contOn hR hl hr)
  · rw [h.closure_image hR hl hr, hR.bd, image_union, image_union, ← h.image_eq hR hl hr,
      ← image_comp, ← image_comp]
    congr 1
    -- the base
    ext w
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨(hat g k x).re, ⟨?_, ?_⟩, (h.hat_real (hIcc hx)).symm⟩
      · exact h.hat_mono.monotoneOn hlI (hIcc hx) hx.1
      · exact h.hat_mono.monotoneOn (hIcc hx) hrI hx.2
    · rintro ⟨y, hy, rfl⟩
      have hc : ContinuousOn (fun x : ℝ => (hat g k x).re) (Icc l r) := fun x hx =>
        ((Complex.continuous_re.continuousAt.comp
          (h.analyticAt (Or.inr (h.real_mem (hIcc hx)))).continuousAt).comp
            Complex.continuous_ofReal.continuousAt).continuousWithinAt
      obtain ⟨x, hx, hxy⟩ := intermediate_value_Icc hlr.le hc hy
      refine ⟨x, hx, ?_⟩
      show hat g k x = (y : ℂ)
      rw [h.hat_real (hIcc hx), ← hxy]
  · rw [h.image_eq hR hl hr, image_comp, Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ ⟨w, ⟨t, ht, rfl⟩, he⟩
    have := h.injC hR hl hr (h.arc_mem hR hl hr ht) (subset_closure hz) he
    exact Set.disjoint_left.1 hR.off hz ⟨t, ht, this⟩

end Image

theorem CapChart.image_within {S S' : Set ℂ} {l r l' r' : ℝ} {γ γ' : ℝ → ℂ}
    (hR : CapRegion l r γ S) (hR' : CapRegion l' r' γ' S') (hl' : -δ < l') (hr' : r' < δ)
    (hll : l' < l) (hrr : r < r') (hs : closure S ⊆ S' ∪ Complex.ofReal '' Ioo l' r') :
    (capW (hat g k l).re (hat g k r).re (hat g k ∘ γ) (g '' S)).within
      (capW (hat g k l').re (hat g k r').re (hat g k ∘ γ') (g '' S')) := by
  have hl : -δ < l := hl'.trans hll
  have hr : r < δ := hrr.trans hr'
  have i1 : l' ∈ Ioo (-δ) δ := ⟨hl', by linarith [hR'.l0, hR'.r0]⟩
  have i2 : r' ∈ Ioo (-δ) δ := ⟨by linarith [hR'.l0, hR'.r0], hr'⟩
  have i3 : l ∈ Ioo (-δ) δ := ⟨hl, by linarith [hR.l0, hR.r0]⟩
  have i4 : r ∈ Ioo (-δ) δ := ⟨by linarith [hR.l0, hR.r0], hr⟩
  refine capW_within (h.image hR hl hr) (h.image hR' hl' hr') (h.hat_mono i1 i3 hll)
    (h.hat_mono i4 i2 hrr) ?_
  rw [h.closure_image hR hl hr]
  rintro _ ⟨z, hz, rfl⟩
  rcases hs hz with h1 | ⟨x, hx, rfl⟩
  · left; rw [h.image_eq hR' hl' hr']; exact mem_image_of_mem _ h1
  · have i5 : x ∈ Ioo (-δ) δ := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    exact Or.inr ⟨(hat g k x).re, ⟨h.hat_mono i1 i5 hx.1, h.hat_mono i5 i2 hx.2⟩,
      (h.hat_real i5).symm⟩

/-- The image cap of a circle cap. -/
def icap (g k : ℂ → ℂ) (a d : ℝ) : Cap :=
  capW (hat g k ((-d : ℝ) : ℂ)).re (hat g k (d : ℂ)).re (hat g k ∘ karc a d) (g '' kcap a d)

/-- The nest of three image caps. -/
def inest (g k : ℂ → ℂ) (a d : ℝ) : Nest :=
  ⟨icap g k a (d / 4), icap g k (a + 1) (d / 3), icap g k (a + 2) (d / 2)⟩

theorem CapChart.icap_region {a d : ℝ} (ha : 0 < a) (hd : 0 < d) (hdδ : d < δ) :
    CapRegion (hat g k ((-d : ℝ) : ℂ)).re (hat g k (d : ℂ)).re (hat g k ∘ karc a d) (g '' kcap a d) :=
  h.image (kcap_region ha hd) (by linarith) hdδ

theorem CapChart.icap_within {a a' d d' : ℝ} (ha : 0 < a) (haa : a ≤ a') (hd : 0 < d) (hdd : d < d')
    (hd' : d' < δ) : (icap g k a d).within (icap g k a' d') :=
  h.image_within (kcap_region ha hd) (kcap_region (ha.trans_le haa) (hd.trans hdd)) (by linarith) hd'
    (by linarith) hdd (kcap_mono ha haa hd hdd)

theorem CapChart.inest_valid {a d : ℝ} (ha : 0 < a) (hd : 0 < d) (hdδ : d < δ) :
    (inest g k a d).valid :=
  ⟨capW_valid (h.icap_region ha (by linarith) (by linarith)),
    capW_valid (h.icap_region (by linarith) (by linarith) (by linarith)),
    capW_valid (h.icap_region (by linarith) (by linarith) (by linarith)),
    h.icap_within ha (by linarith) (by linarith) (by linarith) (by linarith),
    h.icap_within (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)⟩

end Chart

end IGBlueprint.Lib.N27_1Fin
