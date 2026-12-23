import IGBlueprint.Lib.N53_3FinBaA

/-!
# Node 53.3: the winding of a chart, seen from one boundary point (the theorem)

`windq`: let `Y` be a path from the boundary value at `y` to the far right which avoids the image of the chart and the boundary value at `x`. Then the argument of
the secant from `x` to `y`, transported from far up, is the argument of `Y t - E x` at the start, transported from the far end.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N53_3Fin.Ba

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2FinLaw (isOpen_H convex_H)

/-- The chart is near `I z` far up. -/
def Far (E : ℂ → ℂ) (θ : ℂ → ℝ) : Prop :=
  ∃ C Y : ℝ, 0 < Y ∧ ∀ z : ℂ, Y ≤ z.im → ‖E z - Complex.I * z‖ ≤ C ∧ ‖deriv E z - Complex.I‖ ≤ 1 / 2 ∧ |θ z - π / 2| < π / 2

variable {E : ℂ → ℂ} {x₀ x y : ℝ} {θ : ℂ → ℝ}

theorem argOf_negI : ArgOf (-(π / 2)) (-Complex.I) := by
  refine ⟨by simp, ?_⟩
  unfold cis
  rw [norm_neg, Complex.norm_I]; push_cast
  rw [show -((π:ℂ) / 2) * Complex.I = -(π / 2 * Complex.I) by ring, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]; simp

/-- The secants from far above a real point to this point have the direction of `I`. -/
theorem Adm.up (h : Adm E θ x₀ x) (hfar : Far E θ) {S : ℂ × ℂ → ℝ} (hS : Sc2 E θ x₀ x S) :
    ∃ Y : ℝ, 0 < Y ∧ ∀ y ≥ Y, |S ((x:ℂ) + y * Complex.I, x) - π / 2| < π / 2 := by
  obtain ⟨C, Y, hY, hf⟩ := hfar
  set e : ℂ → ℂ := fun z => E z - Complex.I * z with he
  have hv : ContinuousOn (fun s : ℝ => (x:ℂ) + s * Complex.I) (Icc 0 Y) := by fun_prop
  have hvm : ∀ s : ℝ, 0 ≤ s → (x:ℂ) + s * Complex.I ∈ Hx x := fun s hs => by
    rcases hs.eq_or_lt with rfl | hs
    · left; simp
    · right; show 0 < ((x:ℂ) + s * Complex.I).im; simpa using hs
  have hec : ContinuousOn e (Hx x) := h.cy.sub (by fun_prop)
  obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn (hec.comp hv fun s hs => hvm s hs.1)
  have hCC : 0 ≤ C := (norm_nonneg _).trans (hf ((Y:ℂ) * Complex.I) (by simp)).1
  have hCC₁ : 0 ≤ C₁ := (norm_nonneg _).trans (hC₁ 0 ⟨le_rfl, hY.le⟩)
  refine ⟨Y + 2 * (C + C₁) + 1, by positivity, fun y hy => ?_⟩
  set z : ℂ := (x:ℂ) + y * Complex.I with hz
  have hzi : z.im = y := by simp [hz]
  have hzY : Y ≤ z.im := by rw [hzi]; linarith
  have hzH : z ∈ H := by show 0 < z.im; linarith
  have hed : ∀ w : ℂ, Y ≤ w.im → DifferentiableAt ℂ e w := fun w hw =>
    (h.diff.differentiableAt (isOpen_H.mem_nhds (show 0 < w.im by linarith))).sub (by fun_prop)
  have hed' : ∀ w : ℂ, Y ≤ w.im → ‖deriv e w‖ ≤ 1 / 2 := fun w hw => by
    have : deriv e w = deriv E w - Complex.I := by
      have h1 := (h.diff.differentiableAt (isOpen_H.mem_nhds (show 0 < w.im by linarith))).hasDerivAt.sub ((hasDerivAt_id w).const_mul Complex.I)
      rw [mul_one] at h1; exact h1.deriv
    rw [this]; exact (hf w hw).2.1
  have hq : ∀ s ∈ Icc (0:ℝ) y, ‖dslope E z ((x:ℂ) + s * Complex.I) - Complex.I‖ ≤ 1 / 2 := fun s hs => by
    set w : ℂ := (x:ℂ) + s * Complex.I with hw
    have hwi : w.im = s := by simp [hw]
    by_cases hwz : w = z
    · rw [hwz, dslope_same]; exact (hf z hzY).2.1
    have h1 : dslope E z w - Complex.I = (e w - e z) / (w - z) := by
      have h2 : w - z ≠ 0 := sub_ne_zero.2 hwz
      rw [dslope_of_ne _ hwz, slope_def_field, he]
      field_simp; ring
    rw [h1, norm_div, div_le_iff₀ (norm_pos_iff.2 (sub_ne_zero.2 hwz))]
    rcases le_or_gt s Y with h3 | h3
    · have h4 : ‖w - z‖ = y - s := by
        have : w - z = ((s - y : ℝ) : ℂ) * Complex.I := by rw [hw, hz]; push_cast; ring
        rw [this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]; ring
      have h5 : ‖e w‖ ≤ C₁ := hC₁ s ⟨hs.1, h3⟩
      have h6 : ‖e z‖ ≤ C := (hf z hzY).1
      rw [h4]
      linarith [norm_sub_le (e w) (e z)]
    · have hconv : Convex ℝ {v : ℂ | Y ≤ v.im} := convex_halfSpace_im_ge Y
      exact hconv.norm_image_sub_le_of_norm_deriv_le (fun v hv => hed v hv) (fun v hv => hed' v hv) hzY (show Y ≤ w.im by rw [hwi]; exact h3.le)
  have hmaps : MapsTo (fun s : ℝ => (z, (x:ℂ) + s * Complex.I)) (Icc 0 y) (Hx x₀ ×ˢ Hx x) := fun s hs => ⟨Or.inr hzH, hvm s hs.1⟩
  have hac : ContinuousOn (fun s : ℝ => S (z, (x:ℂ) + s * Complex.I) + -(π / 2)) (Icc 0 y) :=
    (hS.cont.comp (by fun_prop) hmaps).add continuousOn_const
  have hy0 : 0 ≤ y := by linarith
  have := (stay (v := fun s : ℝ => dslope E z ((x:ℂ) + s * Complex.I) * -Complex.I) isPreconnected_Icc hac
    (fun s hs => N4_1.argOf_mul' (hS.arg z (Or.inr hzH) _ (hvm s hs.1)) argOf_negI) (fun s hs => ?_) (x₀ := y) ⟨hy0, le_rfl⟩ ?_ 0 ⟨le_rfl, hy0⟩).1
  · simpa [sub_eq_add_neg] using this
  · have h1 := hq s hs
    have h2 : (dslope E z ((x:ℂ) + s * Complex.I) * -Complex.I).re = 1 + (dslope E z ((x:ℂ) + s * Complex.I) - Complex.I).im := by
      simp
    have h3 := (abs_le.1 ((Complex.abs_im_le_norm _).trans h1)).1
    rw [h2]; linarith
  · show |S (z, z) + -(π / 2)| < π / 2
    rw [hS.diag z hzH]; exact (hf z hzY).2.2

/-- **The winding of the boundary, from one point.** -/
theorem windq (h : Adm E θ x y) (hfar' : Far E θ) {X : ℝ → ℂ} {α : ℝ → ℝ} (hXc : ContinuousOn X (Ici 0)) (hXq : ∀ t, 0 ≤ t → X t ≠ E x)
    (hXE : ∀ t, 0 ≤ t → ∀ z ∈ H, X t ≠ E z) (htop : Tendsto (fun t => (X t).re) atTop atTop) (e' : E y = X 0)
    (hαc : ContinuousOn α (Ici 0)) (hαa : ∀ t, 0 ≤ t → ArgOf (α t) (X t - E x)) (hαn : ∀ᶠ t in atTop, α t = (X t - E x).arg)
    {S : ℂ × ℂ → ℝ} (hS : Sc2 E θ x y S) : Nn S y x = α 0 := by
  obtain ⟨C, Y, hY, hf⟩ := hfar'
  have hEc : ContinuousOn E (Hx x) := h.cx
  have hXE' : ∀ t ∈ Ici (0:ℝ), ∀ z ∈ Hx x, X t - E z ≠ 0 := by
    rintro t ht z (rfl | hz)
    · exact sub_ne_zero.2 (hXq t ht)
    · exact sub_ne_zero.2 (hXE t ht z hz)
  have hfar : ∀ z : ℂ, Y ≤ z.im → (E z).re ≤ C - z.im := fun z hz => by
    have h1 := (Complex.abs_re_le_norm _).trans (hf z hz).1
    have h2 : (E z - Complex.I * z).re = (E z).re + z.im := by simp
    rw [h2] at h1; linarith [(abs_le.1 h1).2]
  -- the lift of the secants from the curve to the chart
  obtain ⟨b, hb, hb0, hba⟩ := N5_3LiftBase.exists_arg_lift_convex ((convex_Hx x).prod (convex_Ici (0:ℝ)))
    (f := fun p : ℂ × ℝ => X p.2 - E p.1) (((hXc.comp continuous_snd.continuousOn fun p hp => hp.2)).sub
      (hEc.comp continuous_fst.continuousOn fun p hp => hp.1)) (fun p hp => hXE' p.2 hp.2 p.1 hp.1) (z₀ := ((x:ℂ), (0:ℝ)))
      ⟨mem_insert _ _, self_mem_Ici⟩ (a₀ := α 0) (hαa 0 le_rfl)
  have hb1 : ∀ t ∈ Ici (0:ℝ), b ((x:ℂ), t) = α t := fun t ht => by
    have hc : ContinuousOn (fun t => b ((x:ℂ), t) - α t) (Ici (0:ℝ)) :=
      (hb.comp (by fun_prop) fun t ht => ⟨mem_insert _ _, ht⟩).sub hαc
    have h1 := N29_1.connected_turn_constant isPreconnected_Ici hc (fun t ht => N27_1Fin.argOf_diff (w := X t - E x)
      (hba ((x:ℂ), t) ⟨mem_insert _ _, ht⟩) (hαa t ht)) ht self_mem_Ici
    have h2 : b ((x:ℂ), t) - α t = b ((x:ℂ), 0) - α 0 := h1
    rw [hb0] at h2; linarith
  -- a late time
  have hray : ∀ y : ℝ, 0 ≤ y → (x:ℂ) + y * Complex.I ∈ Hx x := fun s hs => by
    rcases hs.eq_or_lt with rfl | hs
    · left; simp
    · right; show 0 < ((x:ℂ) + s * Complex.I).im; simpa using hs
  obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 Y) (f := fun y : ℝ => E ((x:ℂ) + y * Complex.I))
    (hEc.comp (by fun_prop) fun s hs => hray s hs.1)
  have hsup : ∀ y : ℝ, 0 ≤ y → (E ((x:ℂ) + y * Complex.I)).re ≤ max C C₁ := fun y hy => by
    rcases le_or_gt y Y with h1 | h1
    · exact ((Complex.re_le_norm _).trans (hC₁ y ⟨hy, h1⟩)).trans (le_max_right _ _)
    · have h2 := hfar ((x:ℂ) + y * Complex.I) (by simpa using h1.le)
      have h3 : ((x:ℂ) + y * Complex.I).im = y := by simp
      rw [h3] at h2
      exact (by linarith : _ ≤ C).trans (le_max_left _ _)
  obtain ⟨T₁, hT₁, hT₁n, hT₁r⟩ : ∃ T₁, 0 < T₁ ∧ α T₁ = (X T₁ - E x).arg ∧ max C C₁ < (X T₁).re :=
    ((eventually_gt_atTop (0:ℝ)).and (hαn.and (htop.eventually_gt_atTop _))).exists
  have hTT₁ : T₁ ∈ Ici (0:ℝ) := hT₁.le
  have hb2 : ∀ y : ℝ, 0 ≤ y → |b ((x:ℂ) + y * Complex.I, T₁)| < π / 2 := fun y hy => by
    refine (stay (v := fun y : ℝ => X T₁ - E ((x:ℂ) + y * Complex.I)) (isPreconnected_Ici (a := (0:ℝ)))
      (hb.comp (f := fun y : ℝ => ((x:ℂ) + y * Complex.I, T₁)) (by fun_prop) fun y hy => ⟨hray y hy, hTT₁⟩)
      (fun y hy => hba _ ⟨hray y hy, hTT₁⟩) (fun y hy => ?_) (x₀ := 0) self_mem_Ici ?_ y hy).1
    · rw [Complex.sub_re]; linarith [hsup y hy]
    · have e0 : ((x:ℂ) + ((0:ℝ):ℂ) * Complex.I, T₁) = ((x:ℂ), T₁) := by simp
      show |b ((x:ℂ) + ((0:ℝ):ℂ) * Complex.I, T₁)| < _
      rw [e0, hb1 T₁ hTT₁, hT₁n]
      refine Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl ?_)
      have := hsup 0 le_rfl
      simp only [Complex.ofReal_zero, zero_mul, add_zero] at this
      rw [Complex.sub_re]; linarith
  -- far up
  obtain ⟨C₂, hC₂⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 T₁) (f := X) (hXc.mono fun t ht => ht.1)
  set Y₁ := max Y (C + C₂ + 1) with hY₁
  have hY₁0 : 0 < Y₁ := hY.trans_le (le_max_left _ _)
  have hb3 : ∀ z : ℂ, Y₁ ≤ z.im → |b (z, (0:ℝ))| < π / 2 := fun z hz => by
    have hconv : Convex ℝ ({w : ℂ | Y₁ ≤ w.im} ×ˢ Icc 0 T₁) := (convex_halfSpace_im_ge Y₁).prod (convex_Icc _ _)
    have hsubs : {w : ℂ | Y₁ ≤ w.im} ×ˢ Icc 0 T₁ ⊆ Hx x ×ˢ Ici (0:ℝ) := fun p hp =>
      ⟨Or.inr (show 0 < p.1.im from hY₁0.trans_le hp.1), hp.2.1⟩
    refine (stay (v := fun p : ℂ × ℝ => X p.2 - E p.1) hconv.isPreconnected (hb.mono hsubs) (fun p hp => hba p (hsubs hp))
      (fun p hp => ?_) (x₀ := ((x:ℂ) + (Y₁:ℂ) * Complex.I, T₁)) ⟨by simp, hT₁.le, le_rfl⟩ (hb2 Y₁ hY₁0.le) (z, (0:ℝ)) ⟨hz, le_rfl, hT₁.le⟩).1
    have h1 := hfar p.1 ((le_max_left _ _).trans hp.1)
    have h2 := (abs_le.1 ((Complex.abs_re_le_norm _).trans (hC₂ p.2 hp.2))).1
    have h3 : C + C₂ + 1 ≤ p.1.im := (le_max_right _ _).trans hp.1
    rw [Complex.sub_re]; linarith
  -- comparison with the lift in the half-plane
  obtain ⟨Y₂, hY₂, hup⟩ := h.up ⟨C, Y, hY, hf⟩ hS
  set s := max Y₁ Y₂ with hs
  have hs0 : 0 < s := hY₁0.trans_le (le_max_left _ _)
  set z₀ : ℂ := (y:ℂ) + s * Complex.I with hz₀
  have hz₀i : z₀.im = s := by simp [hz₀]
  have hz₀H : z₀ ∈ H := by show 0 < z₀.im; rw [hz₀i]; exact hs0
  have hc : ContinuousOn (fun z => b (z, (0:ℝ)) - Nn S y z) (Hx x) :=
    (hb.comp (f := fun z : ℂ => (z, (0:ℝ))) (by fun_prop) fun z hz => ⟨hz, self_mem_Ici⟩).sub (hS.nn_cont h)
  have h1 := N29_1.connected_turn_constant (convex_Hx x).isPreconnected hc (fun z hz => N27_1Fin.argOf_diff (w := X 0 - E z)
      (hba (z, (0:ℝ)) ⟨hz, self_mem_Ici⟩) (e' ▸ hS.nn_arg h hz)) (mem_insert _ _) (Or.inr hz₀H)
  have h2 : b (z₀, (0:ℝ)) = Nn S y z₀ := by
    refine argOf_same (hba (z₀, (0:ℝ)) ⟨Or.inr hz₀H, self_mem_Ici⟩) (w := X 0 - E z₀) (e' ▸ hS.nn_arg h (Or.inr hz₀H)) ?_
    have h3 := abs_lt.1 (hb3 z₀ (by rw [hz₀i]; exact le_max_left _ _))
    have h4 := abs_lt.1 (hup s (le_max_right _ _))
    have h5 : dn y z₀ = -(π / 2) := by
      have : z₀ - y = (s:ℂ) * Complex.I := by rw [hz₀]; ring
      rw [dn, this, Complex.arg_real_mul _ hs0, Complex.arg_I]; ring
    rw [Nn, h5, abs_lt]
    constructor <;> linarith [Real.pi_pos]
  have h3 : b ((x:ℂ), (0:ℝ)) - Nn S y x = b (z₀, (0:ℝ)) - Nn S y z₀ := h1
  rw [h2, hb0] at h3; linarith

end IGBlueprint.Lib.N53_3Fin.Ba
