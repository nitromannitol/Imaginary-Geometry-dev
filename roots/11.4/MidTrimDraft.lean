import IGBlueprint.Lib.N11_4TrimRoot
import IGBlueprint.Lib.N11_4MiddleCut
import IGBlueprint.Lib.N14_1RecordRead
import IGBlueprint.Lib.N10_9MsFin

/- DRAFT, NEVER COMPILED.  Stopped on 23 December 2026, 23:05 UTC, by order of ig-general: the new join of
11.4 does not use `MidTrimMeasurable`.  It is kept outside `IGBlueprint/Lib` for that reason.  To compile it, the
`N11_4*` modules of team/c6 7d48ff6da8cf are needed. -/
/-! Node 11.4: the trimmed record is a Borel function of the record (`midTrimMeasurable`).

Each cut set of a flank is a compact set of the plane scaled by a factor which is continuous in the
height (`Moving`).  So the first visit of the cut set is jointly Borel in the curve and the height,
and so is the cut.  No condition on the flanks is used. -/

set_option autoImplicit false

namespace IGBlueprint.Lib.N11_4

open MeasureTheory Set
open scoped unitInterval
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4Rdm2

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

/-- A compact set of the plane, scaled by a factor which moves with the height. -/
def Moving (Z : ℝ → Set Sph) : Prop :=
  ∃ (K : Set ℂ) (g : ℝ → ℝ), IsCompact K ∧ Continuous g ∧
    ∀ D, Z D = (fun z : ℂ => pt ((Real.exp (g D) : ℂ) * z)) '' K

theorem Moving.isClosed {Z : ℝ → Set Sph} (h : Moving Z) (D : ℝ) : IsClosed (Z D) := by
  obtain ⟨K, g, hK, -, he⟩ := h
  rw [he]
  exact (hK.image (OnePoint.continuous_coe.comp (continuous_const.mul continuous_id))).isClosed

theorem Moving.measurable_firstTime {Z : ℝ → Set Sph} (h : Moving Z) :
    Measurable fun p : Curve × ℝ => p.1.firstTime (Z p.2) := by
  refine measurable_of_Iic fun a => ?_
  have hZ := h.isClosed
  obtain ⟨K, g, hK, hg, he⟩ := h
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let S := {z : RawCurve × ℝ | ∃ t : I, (t : ℝ) ≤ a ∧ z.1 t ∈ Z z.2}
  let C := {q : (RawCurve × ℝ) × (I × K) |
    (q.2.1 : ℝ) ≤ a ∧ q.1.1 q.2.1 = pt ((Real.exp (g q.1.2) : ℂ) * (q.2.2 : ℂ))}
  have hC : IsClosed C := by
    refine (isClosed_le (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))
      continuous_const).inter ?_
    refine isClosed_eq (continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk
      (continuous_fst.comp continuous_snd))) ?_
    exact OnePoint.continuous_coe.comp ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      (hg.comp (continuous_snd.comp continuous_fst)))).mul
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))
  have hS : IsClosed S := by
    have h := isClosedMap_fst_of_compactSpace C hC
    convert h using 1
    ext z
    constructor
    · rintro ⟨t, ht, hm⟩
      rw [he] at hm
      obtain ⟨w, hw, hwe⟩ := hm
      exact ⟨(z, (t, ⟨w, hw⟩)), ⟨ht, hwe.symm⟩, rfl⟩
    · rintro ⟨⟨z', t, w⟩, ⟨ht, hm⟩, rfl⟩
      exact ⟨t, ht, by rw [he]; exact ⟨w, w.2, hm.symm⟩⟩
  have hrep : Measurable (fun p : Curve × ℝ => (p.1.rep, p.2)) :=
    (CurveRepMeasurable.measurable_rep.comp measurable_fst).prodMk measurable_snd
  have e : (fun p : Curve × ℝ => p.1.firstTime (Z p.2)) ⁻¹' Iic a =
      {_p : Curve × ℝ | 1 ≤ a} ∪ (fun p : Curve × ℝ => (p.1.rep, p.2)) ⁻¹' S := by
    ext p
    exact N37_3.firstTime_le_iff (hZ p.2) p.1 a
  rw [e]
  exact (MeasurableSet.const _).union (hrep hS.measurableSet)

theorem moving_gate {A : ArcLabel} (hB : A.B.valid) (e : End) {g : ℝ → ℝ} (hg : Continuous g) :
    Moving fun D => A.gate e (g D) := by
  have hsub : {z ∈ EndBox.frame | z.re = 0} ⊆ EndBox.frame := fun _ hz => hz.1
  have hc : IsCompact {z ∈ EndBox.frame | z.re = 0} :=
    isCompact_frame.inter_right (isClosed_eq Complex.continuous_re continuous_const)
  have hv : IsCompact A.B.v := hc.image_of_continuousOn (hB.1.mono hsub)
  have hr : A.B.v ⊆ range (OnePoint.some : ℂ → Sph) := by
    intro p hp
    obtain ⟨w, -, hw⟩ := hB.2.2 (image_mono hsub hp)
    exact ⟨w, hw⟩
  have hK : IsCompact ((OnePoint.some : ℂ → Sph) ⁻¹' A.B.v) := by
    refine OnePoint.isOpenEmbedding_coe.isEmbedding.isCompact_iff.2 ?_
    rw [image_preimage_eq_of_subset hr]
    exact hv
  refine ⟨_, fun D => e.sign * g D, hK, continuous_const.mul hg, fun D => ?_⟩
  show dilation (Real.exp (e.sign * g D)) '' A.B.v = _
  conv_lhs => rw [← image_preimage_eq_of_subset hr]
  rw [image_image]
  rfl

theorem moving_level (e : End) {g : ℝ → ℝ} (hg : Continuous g) :
    Moving fun D => extendedLevel e (g D) := by
  refine ⟨Metric.sphere (0 : ℂ) 1, fun D => e.sign * g D, isCompact_sphere _ _,
    continuous_const.mul hg, fun D => ?_⟩
  show atLevel (e.sign * g D) = _
  generalize e.sign * g D = h
  have h0 : (Real.exp h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_ne_zero h)
  have hn : ‖(Real.exp h : ℂ)‖ = Real.exp h := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos h).le]
  ext p
  constructor
  · rintro ⟨hh, hl⟩
    have hp : p ≠ pole := fun c => hh (Or.inl c)
    have hp0 : p ≠ pt 0 := fun c => hl (Or.inl c)
    obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.mp hp
    have hz : z ≠ 0 := fun c => hp0 (congrArg OnePoint.some c)
    have hlv : Real.log ‖z‖ = h :=
      le_antisymm (not_lt.mp fun c => hh (Or.inr ⟨hp0, c⟩)) (not_lt.mp fun c => hl (Or.inr ⟨hp, c⟩))
    have hz' : ‖z‖ = Real.exp h := by rw [← hlv, Real.exp_log (norm_pos_iff.2 hz)]
    refine ⟨z / (Real.exp h : ℂ), ?_, ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_div, hn, hz', div_self (Real.exp_ne_zero h)]
    · show pt ((Real.exp h : ℂ) * (z / (Real.exp h : ℂ))) = pt z
      rw [mul_div_cancel₀ _ h0]
  · rintro ⟨w, hw, rfl⟩
    have hz : ‖(Real.exp h : ℂ) * w‖ = Real.exp h := by
      rw [norm_mul, hn, mem_sphere_zero_iff_norm.1 hw, mul_one]
    have hp : pt ((Real.exp h : ℂ) * w) ≠ pole := OnePoint.coe_ne_infty _
    have hp0 : pt ((Real.exp h : ℂ) * w) ≠ pt 0 := by
      intro c
      have c' : (Real.exp h : ℂ) * w = 0 := OnePoint.coe_injective c
      rw [c', norm_zero] at hz
      exact (Real.exp_pos h).ne hz
    have hlv : level (pt ((Real.exp h : ℂ) * w)) = h := by
      show Real.log ‖(Real.exp h : ℂ) * w‖ = h
      rw [hz, Real.log_exp]
    exact ⟨fun c => c.elim hp fun c => (lt_irrefl h) (hlv ▸ c.2),
      fun c => c.elim hp0 fun c => (lt_irrefl h) (hlv ▸ c.2)⟩

theorem moving_cutOf {J : Junction} (hJ : J.OK) (κ : Shape) (t : Side) :
    Moving fun D => cutOf J κ t D := by
  have key : ∀ P, J.flank κ t = some P → P.X.B.valid := by
    intro P hP
    cases κ with
    | redraw =>
      simp only [Junction.flank] at hP
      split at hP
      · rename_i h
        cases hP
        exact (hJ.valid.2.1 J.h t h).1
      · cases hP
    | walk s =>
      simp only [Junction.flank] at hP
      split at hP
      · cases hP
      · cases hP
        exact (hJ.valid.1 J.i).1
    | free => simp [Junction.flank] at hP
  cases hf : J.flank κ t with
  | none =>
    simp only [cutOf, hf]
    exact moving_level J.e (g := fun D => J.deep D) (continuous_id.add continuous_const)
  | some P =>
    simp only [cutOf, hf]
    exact moving_gate (key P hf) J.e (g := fun D => D + P.off) (continuous_id.add continuous_const)

/-- `Curve.cutTo` at a set which moves with a height, read with `aft`. -/
noncomputable def movingCut (e : End) (Z : ℝ → Set Sph) (p : Curve × ℝ) : Curve :=
  (N10_9Fin.aft ((e.outward p.1).rev,
    (e.outward p.1).rev.part 0 ((e.outward p.1).rev.firstTime (Z p.2)))).rev

theorem movingCut_eq (e : End) (Z : ℝ → Set Sph) (c : Curve) (D : ℝ) :
    movingCut e Z (c, D) = c.cutTo e (Z D) := by
  have hpre : ((e.outward c).rev.through (Z D)).Prefix (e.outward c).rev :=
    ⟨_, ⟨N2_9.firstTime_nonneg _ _, N2_9.firstTime_le_one _ _⟩, rfl⟩
  change _ = ((e.outward c).rev.after ((e.outward c).rev.through (Z D))).rev
  rw [N10_9Fin.after_eq hpre]
  rfl

theorem measurable_movingCut (e : End) {Z : ℝ → Set Sph} (hZ : Moving Z) :
    Measurable (movingCut e Z) := by
  have ha : Measurable fun p : Curve × ℝ => (e.outward p.1).rev := by
    have hr := N17_2Rev.continuous_rev.measurable
    cases e
    · exact hr.comp measurable_fst
    · exact (hr.comp hr).comp measurable_fst
  have hT : Measurable fun p : Curve × ℝ => (e.outward p.1).rev.firstTime (Z p.2) :=
    hZ.measurable_firstTime.comp (ha.prodMk measurable_snd)
  have hP : Measurable fun p : Curve × ℝ =>
      (e.outward p.1).rev.part 0 ((e.outward p.1).rev.firstTime (Z p.2)) :=
    CurveMeas.measurable_part.comp (ha.prodMk (measurable_const.prodMk hT))
  exact N17_2Rev.continuous_rev.measurable.comp (N10_9Fin.measurable_aft.comp (ha.prodMk hP))

theorem midTrimMeasurable : MidTrimMeasurable := by
  intro J₀ J₁ hE κ _ _ r₀ r₁ _ _ ρ _ N₀ B₀
  let F := fun (z : (ℝ × ℝ) × Key) (t : Side) (e : End) =>
    movingCut e (fun D => if e = J₀.e then cutOf J₀ κ t D else cutOf J₁ κ t D)
      (z.2.1 t, if e = J₀.e then z.1.1 else z.1.2)
  have hc : ∀ t, Measurable fun z : (ℝ × ℝ) × Key => z.2.1 t := fun t =>
    (measurable_pi_apply t).comp (measurable_fst.comp measurable_snd)
  have hF : ∀ t e, Measurable fun z => F z t e := by
    intro t e
    by_cases h : e = J₀.e
    · simp only [F, if_pos h]
      exact (measurable_movingCut e (moving_cutOf hE.ok₀ κ t)).comp
        ((hc t).prodMk (measurable_fst.comp measurable_fst))
    · simp only [F, if_neg h]
      exact (measurable_movingCut e (moving_cutOf hE.ok₁ κ t)).comp
        ((hc t).prodMk (measurable_snd.comp measurable_fst))
  refine ⟨fun z => (z.1, (fun t => (z.2.1 t).between (F z t .bottom).finish (F z t .top).finish,
    z.2.2)), ?_, ?_⟩
  · refine measurable_fst.prodMk (Measurable.prodMk (measurable_pi_lambda _ fun t => ?_)
      (measurable_snd.comp measurable_snd))
    exact N14_1.measurable_between_points.comp ((hc t).prodMk
      ((N17_2Ends.continuous_finish.measurable.comp (hF t .bottom)).prodMk
        (N17_2Ends.continuous_finish.measurable.comp (hF t .top))))
  · intro x _
    refine Prod.ext rfl (Prod.ext (funext fun t => ?_) rfl)
    have key : ∀ e, F (x.record J₀ κ) t e = (x.c t).cutTo e
        (if e = J₀.e then cutOf J₀ κ t x.D₀ else cutOf J₁ κ t x.D₁) := by
      intro e
      by_cases h : e = J₀.e
      · simp only [F, if_pos h]
        exact movingCut_eq e _ _ _
      · simp only [F, if_neg h]
        exact movingCut_eq e _ _ _
    show _ = (x.c t).between (F (x.record J₀ κ) t .bottom).finish (F (x.record J₀ κ) t .top).finish
    rw [key, key]
    rfl

end IGBlueprint.Lib.N11_4
