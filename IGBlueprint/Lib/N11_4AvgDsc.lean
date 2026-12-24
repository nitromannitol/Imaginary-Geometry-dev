import IGBlueprint.Lib.N11_4RgaCls
import IGBlueprint.Lib.N11_4RgaGat

/-!
# Node 11.4, the arrival gates: a disc chart about any point of the line

`Dsc L`: as `N11_4Rga.Dsk`, but `L 0` is any point of the line. `Dsc.of_dsk`: the chart `β + l L`. `rgate L ρ a` is the gate
of the half annulus with the negative end OUTSIDE, so that the half disc is the omitted cap. `rclear`: it is a gate of a chord.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric

namespace IGBlueprint.Lib.N11_4Avg

open Lib.N11_4 Lib.N11_4FrG Lib.N11_4Rga

structure Dsc (L : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ L (ball 0 1)
  inj : InjOn L (ball 0 1)
  up : ∀ w ∈ ball (0 : ℂ) 1, 0 < (L w).im ↔ 0 < w.im
  low : ∀ w ∈ ball (0 : ℂ) 1, 0 ≤ w.im → 0 ≤ (L w).im

variable {L : ℂ → ℂ} {ρ a r δ : ℝ} {d : ChordData}

theorem Dsc.of_dsk (h : Dsk L) {t : ℝ} (ht : 0 < t) (β : ℝ) : Dsc fun w => (β : ℂ) + (t : ℂ) * L w where
  diff := (h.diff.const_mul _).const_add _
  inj := fun v hv w hw e => h.inj hv hw (mul_left_cancel₀ (ofReal_ne_zero.2 ht.ne') (add_left_cancel e))
  up := fun w hw => by
    rw [add_im, ofReal_im, zero_add, im_ofReal_mul, ← h.up w hw]; exact mul_pos_iff_of_pos_left ht
  low := fun w hw hi => by
    rw [add_im, ofReal_im, zero_add, im_ofReal_mul]; exact mul_nonneg ht.le (h.low w hw hi)

theorem Dsc.lin (h : Dsc L) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) (hi : w.im = 0) : (L w).im = 0 :=
  le_antisymm (not_lt.1 fun k => ((h.up w hw).1 k).ne' hi) (h.low w hw hi.ge)

theorem Dsc.sinj (h : Dsc L) {v w : ℂ} (hv : ‖v‖ < 1) (hw : ‖w‖ < 1) (e : lsph L v = lsph L w) : v = w :=
  h.inj (mem_ball_zero_iff.2 hv) (mem_ball_zero_iff.2 hw) (OnePoint.coe_injective e)

theorem Dsc.sopen (h : Dsc L) {A : Set ℂ} (hA : IsOpen A) (h1 : A ⊆ ball 0 1) : IsOpen (lsph L '' A) := by
  have : lsph L '' A = pt '' (L '' A) := by rw [image_image]; rfl
  rw [this]
  exact OnePoint.isOpenEmbedding_coe.isOpenMap _ (QuantumZipper.CA.isOpen_image_of_injOn isOpen_ball h.diff h.inj hA h1)

theorem Dsc.scont (h : Dsc L) : ContinuousOn (lsph L) (ball 0 1) :=
  OnePoint.continuous_coe.comp_continuousOn h.diff.continuousOn

theorem Dsc.shalf (h : Dsc L) {w : ℂ} (hw : ‖w‖ < 1) : lsph L w ∈ half ↔ 0 < w.im := by
  rw [← h.up w (mem_ball_zero_iff.2 hw)]
  refine ⟨fun ⟨z, hz, e⟩ => ?_, fun h => mem_image_of_mem pt h⟩
  rw [← (OnePoint.coe_injective e : z = L w)]
  exact hz

theorem Dsc.scl (h : Dsc L) {w : ℂ} (hw : ‖w‖ < 1) (hi : 0 ≤ w.im) : lsph L w ∈ closure half :=
  N6_1.pt_mem_closure_half' (h.low w (mem_ball_zero_iff.2 hw) hi)

/-- The clause `clearW` of the gate `lgate L ρ a`. -/
theorem Dsc.clear (h : Dsc L) (hρ : 0 < ρ) (h1 : ρ < 1) (ha : 0 < a) (ha1 : a ≤ 1)
    (hout : ρ * Real.exp (4 * Real.pi * a) < 1) (hd : d.good) (h0 : pt 0 ∉ lsph L '' ball 0 1)
    (hm : ∀ w : ℂ, 0 ≤ w.im → ρ * Real.exp (-(4 * Real.pi * a)) < ‖w‖ → ‖w‖ < 1 → ∀ x : ℝ, L w = x → x ∉ d.w.marks) (hδ : min δ 1 ≤ a)
    (hδ' : δ ≤ ‖deriv (localCoord d.f) (L (ρ * I))‖ * (‖deriv L (ρ * I)‖ * (ρ * Real.pi)) / ‖localCoord d.f (L (ρ * I))‖) :
    clearW (lgate L ρ a) d δ := by
  have hn : ∀ z ∈ withRails, ‖semiPt 0 ρ 1 a z‖ < 1 := fun z hz => (norm_gpt_mem hρ ha hz).2.trans hout
  have hcs : Continuous (semiPt 0 ρ 1 a) := by
    unfold semiPt
    fun_prop
  have hinj : InjOn (lgate L ρ a) withRails := fun z hz w hw e =>
    injOn_semiGate (p := 0) (Or.inl rfl) hρ ha hz hw (congrArg pt (h.sinj (hn z hz) (hn w hw) e))
  have hrw : rect ⊆ withRails := fun z hz => ⟨hz.1, hz.2.1.le, hz.2.2.le⟩
  have hUr : ∀ z ∈ {z : ℂ | |z.re| < 4 * a ∧ z.im ∈ Ioo 0 1}, N11_4.stretch a z ∈ rect := by
    intro z hz
    refine ⟨?_, hz.2⟩
    show |z.re / a| < 4
    rw [abs_div, abs_of_pos ha, div_lt_iff₀ ha]
    exact hz.1
  set E : ℂ → ℂ := fun z => ((0 : ℝ) : ℂ) + ((1 * ρ : ℝ) : ℂ) * Complex.exp (((1 * Real.pi : ℝ) : ℂ) * z) with hE
  have e : (value ∘ lgate L ρ a ∘ N11_4.stretch a) = L ∘ E := funext fun z => congrArg L (semiPt_stretch ha z)
  refine ⟨?_, hinj, ?_, ?_, a, ⟨hδ, ha1⟩, ?_, ?_⟩
  · exact h.scont.comp hcs.continuousOn fun z hz => mem_ball_zero_iff.2 (hn z hz)
  · exact fun z hz => (h.shalf (hn z (hrw hz))).2 (im_gpt_pos hρ hz)
  · intro z hz
    have hb := mem_ball_zero_iff.2 (hn z hz.1)
    have h2 := h.lin hb (im_gpt_rail hz)
    set x := (L (semiPt 0 ρ 1 a z)).re with hx
    have e : L (semiPt 0 ρ 1 a z) = (x : ℂ) := Complex.ext rfl (by rw [h2, ofReal_im])
    have hx0 : x ≠ 0 := by
      intro h3
      rw [h3, ofReal_zero] at e
      exact h0 ⟨_, hb, congrArg pt e⟩
    have e' : lgate L ρ a z = realPt x := congrArg pt e
    obtain ⟨s, hs⟩ : ∃ s : Side, x ∈ s.ray := by
      rcases lt_or_gt_of_ne hx0 with h | h
      · refine ⟨Side.left, ?_⟩
        show 0 < (-1 : ℝ) * x
        linarith
      · refine ⟨Side.right, ?_⟩
        show 0 < (1 : ℝ) * x
        linarith
    exact ⟨s, x, hs, e', hm _ (im_gpt_nonneg hρ hz.1) (norm_gpt_mem hρ ha hz.1).1 (hn z hz.1) x e⟩
  · rw [e]
    intro z hz
    have h2 : ‖E z‖ < 1 := (congrArg norm (semiPt_stretch ha z)).symm.trans_lt (hn _ (hrw (hUr z hz)))
    exact ((h.diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 h2))).comp z (by fun_prop)).differentiableWithinAt
  · have hw := mem_ball_I hρ h1
    have ew : E rCenter = ρ * I := semi_center
    have d1 : HasDerivAt E (((1 * ρ : ℝ) : ℂ) * (Complex.exp (((1 * Real.pi : ℝ) : ℂ) * rCenter) * (((1 * Real.pi : ℝ) : ℂ) * 1))) rCenter :=
      ((((hasDerivAt_id rCenter).const_mul _).cexp).const_mul _).const_add _
    have n1 : ‖((1 * ρ : ℝ) : ℂ) * (Complex.exp (((1 * Real.pi : ℝ) : ℂ) * rCenter) * (((1 * Real.pi : ℝ) : ℂ) * 1))‖ = ρ * Real.pi := by
      have e0 : ((1 * Real.pi : ℝ) : ℂ) * rCenter = (Real.pi / 2 : ℂ) * I := by rw [rCenter]; push_cast; ring
      rw [e0, exp_pi_div_two_mul_I]
      simp [abs_of_pos hρ, abs_of_pos Real.pi_pos]
    have d2 : HasDerivAt L (deriv L (ρ * I)) (E rCenter) := by
      rw [ew]; exact (h.diff.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
    have hLi : 0 < (L (ρ * I)).im := (h.up _ hw).2 (by simpa using hρ)
    have d3 : HasDerivAt (localCoord d.f) (deriv (localCoord d.f) (L (ρ * I))) (L (E rCenter)) := by
      rw [ew]
      exact ((good_conf hd).1.differentiableAt ((isOpen_lt continuous_const continuous_im).mem_nhds hLi)).hasDerivAt
    have hF : (value ∘ d.f ∘ lgate L ρ a ∘ N11_4.stretch a) = localCoord d.f ∘ (L ∘ E) := by rw [← e]; rfl
    show δ ≤ ‖deriv (value ∘ d.f ∘ lgate L ρ a ∘ N11_4.stretch a) rCenter‖ / ‖(value ∘ d.f ∘ lgate L ρ a ∘ N11_4.stretch a) rCenter‖
    rw [hF, (d3.comp rCenter (d2.comp rCenter d1)).deriv, norm_mul, norm_mul, n1]
    show δ ≤ _ / ‖localCoord d.f (L (E rCenter))‖
    rw [ew]
    exact hδ'

/-! ### The reversed gate -/

theorem flip_im (z : ℂ) : (I - z).im = 1 - z.im := by simp
theorem flip_re (z : ℂ) : (I - z).re = -z.re := by simp

theorem flip_rails {z : ℂ} : I - z ∈ withRails ↔ z ∈ withRails := by
  show |(I - z).re| < 4 ∧ (I - z).im ∈ Icc (0 : ℝ) 1 ↔ |z.re| < 4 ∧ z.im ∈ Icc (0 : ℝ) 1
  rw [flip_re, flip_im, abs_neg]
  exact and_congr_right fun _ => ⟨fun h => ⟨by linarith [h.2], by linarith [h.1]⟩, fun h => ⟨by linarith [h.2], by linarith [h.1]⟩⟩

theorem flip_rect {z : ℂ} : I - z ∈ rect ↔ z ∈ rect := by
  show |(I - z).re| < 4 ∧ (I - z).im ∈ Ioo (0 : ℝ) 1 ↔ |z.re| < 4 ∧ z.im ∈ Ioo (0 : ℝ) 1
  rw [flip_re, flip_im, abs_neg]
  exact and_congr_right fun _ => ⟨fun h => ⟨by linarith [h.2], by linarith [h.1]⟩, fun h => ⟨by linarith [h.2], by linarith [h.1]⟩⟩

theorem flip_center : I - rCenter = rCenter := by rw [rCenter]; ring

theorem flip_image {g : Gate} {A : Set ℂ} (hA : ∀ z, I - z ∈ A ↔ z ∈ A) : (fun z => g (I - z)) '' A = g '' A := by
  ext p
  constructor
  · rintro ⟨z, hz, rfl⟩; exact ⟨I - z, (hA z).2 hz, rfl⟩
  · rintro ⟨z, hz, rfl⟩; exact ⟨I - z, (hA z).2 hz, by simp⟩

theorem clear_flip {g : Gate} (h : clearW g d δ) : clearW (fun z => g (I - z)) d δ := by
  obtain ⟨h1, h2, h3, h4, a, ha, h5, h6⟩ := h
  have hc : Continuous fun z : ℂ => I - z := by fun_prop
  have es : ∀ z, I - N11_4.stretch a z = N11_4.stretch a (I - z) := fun z => by
    refine Complex.ext ?_ ?_
    · rw [flip_re]; show -(z.re / a) = (I - z).re / a; rw [flip_re, neg_div]
    · rw [flip_im]; show 1 - z.im = (I - z).im; rw [flip_im]
  refine ⟨h1.comp hc.continuousOn fun z hz => flip_rails.2 hz, fun z hz w hw e => ?_, fun z hz => h3 (flip_rect.2 hz),
    fun z hz => h4 _ ⟨flip_rails.2 hz.1, fun k => hz.2 (flip_rect.1 k)⟩, a, ha, ?_, ?_⟩
  · have := h2 (flip_rails.2 hz) (flip_rails.2 hw) e
    simpa using this
  · have e : (value ∘ (fun z => g (I - z)) ∘ N11_4.stretch a) = (value ∘ g ∘ N11_4.stretch a) ∘ fun z => I - z :=
      funext fun z => congrArg (fun u => value (g u)) (es z)
    rw [e]
    refine h5.comp (by fun_prop) fun z hz => ?_
    have hz1 : |z.re| < 4 * a ∧ z.im ∈ Ioo (0 : ℝ) 1 := hz
    refine ⟨by rw [flip_re, abs_neg]; exact hz1.1, ?_, ?_⟩ <;> rw [flip_im] <;> linarith [hz1.2.1, hz1.2.2]
  · have e : (value ∘ d.f ∘ (fun z => g (I - z)) ∘ N11_4.stretch a) = fun z => (value ∘ d.f ∘ g ∘ N11_4.stretch a) (I - z) :=
      funext fun z => congrArg (fun u => value (d.f (g u))) (es z)
    show δ ≤ ‖deriv (value ∘ d.f ∘ (fun z => g (I - z)) ∘ N11_4.stretch a) rCenter‖ /
      ‖(value ∘ d.f ∘ (fun z => g (I - z)) ∘ N11_4.stretch a) rCenter‖
    rw [e, deriv_comp_const_sub, norm_neg]
    show δ ≤ ‖deriv (value ∘ d.f ∘ g ∘ N11_4.stretch a) (I - rCenter)‖ / ‖(value ∘ d.f ∘ g ∘ N11_4.stretch a) (I - rCenter)‖
    rw [flip_center]
    exact h6

/-- The gate whose omitted cap is the half disc. -/
def rgate (L : ℂ → ℂ) (ρ a : ℝ) : Gate := fun z => lgate L ρ a (I - z)

/-- The coordinate in the disc of a point of the gate. -/
theorem rgate_eq (hρ : 0 < ρ) (z : ℂ) : ∃ w : ℂ, rgate L ρ a z = lsph L w ∧ ‖w‖ = ρ * Real.exp (-(Real.pi * (a * z.re))) ∧
    (z ∈ withRails → 0 ≤ w.im) ∧ (z ∈ rect → 0 < w.im) := by
  refine ⟨semiPt 0 ρ 1 a (I - z), rfl, ?_, fun hz => im_gpt_nonneg hρ (flip_rails.2 hz), fun hz => im_gpt_pos hρ (flip_rect.2 hz)⟩
  rw [norm_gpt hρ, flip_re]
  congr 2
  ring

theorem rgate_center : rgate L ρ a rCenter = lsph L (ρ * I) := by
  show lsph L (semiPt 0 ρ 1 a (I - rCenter)) = _
  rw [flip_center, semi_center']

end IGBlueprint.Lib.N11_4Avg
