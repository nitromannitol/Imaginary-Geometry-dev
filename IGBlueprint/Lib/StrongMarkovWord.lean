import IGBlueprint.Lib.StrongMarkovGood
import InteractingSLE.Spec.Supplement.GW2BjImg
import InteractingSLE.Spec.Sec7.SideHeightGeom

/-!
# The reworded word at a prefix stop is read off the cut

For an ordered word with infinite lifetime, almost every stage has its force points at the
geometric images of their seeds under the driver (Leo's `vL_eq_neg_rightImg_frozenDrive`,
`vR_eq_rightImg_frozenDrive`), read measurably on rational times by `imgStateRead`
(`wordM`, `ae_wordM`). The image state at time `t` depends on the driver on `[0, t]` only, and the
driver on `[0, t]` is read off the segment (`driver_eq_of_segment`), so the reworded word at a
positive time is a function of the segment (`reword_eq_segWord`). This discharges the hypothesis
`hΛ` of `restart_chordal` for every such word (`restart_word`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.StrongMarkov

open IGBlueprint

/-- The state of a stage at time `t`: driver and force points. -/
def imgSt (w : Word) (a : Stage) (t : ℝ≥0) : ℝ × (Fin w.left.length → ℝ) × (Fin w.right.length → ℝ) :=
  (a.W t, fun i => a.toDrive.left w i t, fun j => a.toDrive.right w j t)

/-- Stages whose state at rational times is the image state of the driver. -/
def wordM (w : Word) : Set Stage :=
  {a | ∀ q : ℚ, imgSt w a (q : ℝ).toNNReal =
    InteractingSLE.Theorem14.GW2Bh.imgStateRead w.xL w.xR (q : ℝ).toNNReal a.W}

theorem measurable_W : Measurable fun a : Stage => a.W :=
  measurable_pi_iff.2 fun t => (N2_3.measurable_drive_W_at t).comp N2_3.measurable_toDrive

theorem measurable_imgSt (w : Word) (t : ℝ≥0) : Measurable fun a => imgSt w a t := by
  refine ((N2_3.measurable_drive_W_at t).comp N2_3.measurable_toDrive).prodMk
    ((measurable_pi_iff.2 fun i => ?_).prodMk (measurable_pi_iff.2 fun j => ?_))
  · exact (N2_3.measurable_drive_V_at .left i.val t).comp N2_3.measurable_toDrive
  · exact (N2_3.measurable_drive_V_at .right j.val t).comp N2_3.measurable_toDrive

theorem measurableSet_wordM (w : Word) : MeasurableSet (wordM w) := by
  refine measurableSet_setOf.2 (Measurable.forall fun q => measurableSet_setOf.1 ?_)
  exact measurableSet_eq_fun (measurable_imgSt w _)
    ((InteractingSLE.Theorem14.GW2Bh.measurable_imgStateRead _ _ _).comp measurable_W)

theorem continuous_imgSt (w : Word) {a : Stage} (ha : a ∈ ContStage) :
    Continuous fun s : ℝ => imgSt w a s.toNNReal := by
  refine (ha.1.comp continuous_real_toNNReal).prodMk
    ((continuous_pi fun i => ?_).prodMk (continuous_pi fun j => ?_))
  · exact (ha.2 .left i.val).comp continuous_real_toNNReal
  · exact (ha.2 .right j.val).comp continuous_real_toNNReal

/-- **The state at time `t` is a function of the driver on `[0, t]`**, for stages in `wordM`. -/
theorem imgSt_eq_of_driver (w : Word) {a a' : Stage} (ha : a ∈ ContStage) (ha' : a' ∈ ContStage)
    (hm : a ∈ wordM w) (hm' : a' ∈ wordM w) {t : ℝ≥0}
    (h : ∀ u : ℝ≥0, u ≤ t → a.W u = a'.W u) : imgSt w a t = imgSt w a' t := by
  have hq : ∀ q : ℚ, (q : ℝ) ≤ t →
      imgSt w a (q : ℝ).toNNReal = imgSt w a' (q : ℝ).toNNReal := by
    intro q hqt
    rw [hm q, hm' q]
    refine InteractingSLE.Theorem14.GW2Bh.imgStateRead_congr _ _ _ fun u hu => h u ?_
    refine hu.trans ?_
    rw [Real.toNNReal_le_iff_le_coe]
    exact hqt
  obtain ⟨u, -, hu, hlim⟩ := Real.exists_seq_rat_strictMono_tendsto (t : ℝ)
  have h1 := ((continuous_imgSt w ha).tendsto (t : ℝ)).comp hlim
  have h2 := ((continuous_imgSt w ha').tendsto (t : ℝ)).comp hlim
  have e : (fun n => imgSt w a ((u n : ℚ) : ℝ).toNNReal) =
      fun n => imgSt w a' ((u n : ℚ) : ℝ).toNNReal := funext fun n => hq (u n) (hu n).le
  have h1' : Tendsto (fun n => imgSt w a ((u n : ℚ) : ℝ).toNNReal) atTop
      (𝓝 (imgSt w a (t : ℝ).toNNReal)) := h1
  have h2' : Tendsto (fun n => imgSt w a' ((u n : ℚ) : ℝ).toNNReal) atTop
      (𝓝 (imgSt w a' (t : ℝ).toNNReal)) := h2
  rw [e] at h1'
  have := tendsto_nhds_unique h1' h2'
  simpa using this

theorem reword_eq_of_imgSt (w : Word) {a a' : Stage} {t : ℝ≥0} (h : imgSt w a t = imgSt w a' t) :
    a.reword w t = a'.reword w t := by
  simp only [imgSt, Prod.mk.injEq] at h
  obtain ⟨hW, hL, hR⟩ := h
  have hL' : ∀ i, a.toDrive.left w i t = a'.toDrive.left w i t := fun i => congrFun hL i
  have hR' : ∀ j, a.toDrive.right w j t = a'.toDrive.right w j t := fun j => congrFun hR j
  simp only [Stage.reword, hW, hL', hR']

/-- The word read off a segment: the reworded word of a chosen good stage with that segment. -/
def segWord (w : Word) (y : Curve) : Word :=
  if h : ∃ p : Stage × ℝ≥0, p.1 ∈ GoodSt ∧ p.1 ∈ wordM w ∧ 0 < p.2 ∧ p.1.segment p.2 = y then
    h.choose.1.reword w h.choose.2 else w

/-- **The reworded word at a positive time is read off the segment.** -/
theorem reword_eq_segWord (w : Word) {a : Stage} (ha : a ∈ GoodSt) (hm : a ∈ wordM w) {t : ℝ≥0}
    (ht : 0 < t) : a.reword w t = segWord w (a.segment t) := by
  have h : ∃ p : Stage × ℝ≥0, p.1 ∈ GoodSt ∧ p.1 ∈ wordM w ∧ 0 < p.2 ∧
      p.1.segment p.2 = a.segment t := ⟨(a, t), ha, hm, ht, rfl⟩
  obtain ⟨hb, hbm, hs, hbs⟩ := h.choose_spec
  unfold segWord
  rw [dif_pos h]
  obtain ⟨e, hdr⟩ := driver_eq_of_segment hb ha hs ht hbs
  rw [e] at hdr ⊢
  refine (reword_eq_of_imgSt w (imgSt_eq_of_driver w hb.2.2.1 ha.2.2.1 hbm hm fun u hu => ?_)).symm
  have := hdr (x := (u : ℝ)) ⟨u.coe_nonneg, hu⟩
  simpa [Drive.realDriver] using this

/-- **Almost every stage is in `wordM`**, for an ordered word with infinite lifetime. -/
theorem ae_wordM {K : ℝ} (hK : 0 < K) {w : Word} (hw : w.ordered)
    (hL : -2 < ∑ i, min (w.ρL i) 0) (hR : -2 < ∑ i, min (w.ρR i) 0) :
    ∀ᵐ a ∂stageLaw K w, a ∈ wordM w := by
  have hS : IsStageLaw K w (stageLaw K w) :=
    Classical.epsilon_spec (StageLaw.exists_isStageLaw hK hw)
  obtain ⟨e, X, hrun, -, hlaw⟩ := hS
  obtain ⟨hXm, ⟨F, B, hEv⟩, hfrz⟩ := id hrun
  have hlife := N15_2.life_eq_top_of_neg hL hR hrun
  rw [← hlaw, ae_map_iff (p := fun a : Stage => a ∈ wordM w) hXm.aemeasurable
    (measurableSet_wordM w)]
  filter_upwards [hfrz, hlife, hEv.2.2.2.2.2] with ω h1 h2 hp
  intro q
  set t : ℝ≥0 := (q : ℝ).toNNReal
  have hζ : ENNReal.ofReal (t : ℝ) < (Drive.life ∘ Stage.toDrive ∘ X) ω := by
    show ENNReal.ofReal (t : ℝ) < (X ω).life
    rw [h2]
    exact ENNReal.ofReal_lt_top
  have hWc : ContinuousOn (X ω).W (Iic t) := h1.1.1.continuousOn
  rw [InteractingSLE.Theorem14.GW2Bh.imgStateRead_eq _ _ hWc]
  unfold imgSt InteractingSLE.Theorem14.GW2Sdg.imgState
  refine Prod.ext rfl (Prod.ext (funext fun i => ?_) (funext fun j => ?_))
  · exact InteractingSLE.Sec7.SideHeight.vL_eq_neg_rightImg_frozenDrive hp hζ le_rfl i
  · exact InteractingSLE.Sec7.SideHeight.vR_eq_rightImg_frozenDrive hp hζ le_rfl j

/-- **The restart property of a chordal law at a prefix stop, for every ordered word with
infinite lifetime**: the restarted law is the chordal law of the word read off the cut. -/
theorem restart_word {K : ℝ} (hK : 0 < K) {w : Word} (hw : w.ordered)
    (hL : -2 < ∑ i, min (w.ρL i) 0) (hR' : -2 < ∑ i, min (w.ρR i) 0)
    {S : PrefixStop} (hS : S.Valid) {R : Curve → SphereMap → Measure Curve → Prop}
    (hR : ∀ᵐ a ∂stageLaw K w, a.path ∈ S.live →
      R (S.cut a.path) (segChart (S.cut a.path)) (chordal K (segWord w (S.cut a.path))))
    (hR0 : R c0 id (chordal K w)) :
    IGBlueprint.Conditional ((chordal K w).restrict S.live) S.cut S.tail
      (fun c ν => ∃ U f ν', IsComp (half \ c.trace) U ∧ ChordChart f U c.finish pole ∧
        R c f ν' ∧ HasLawOn ν' (fun d => d.map f) ν) := by
  have hgood := ae_goodSt hK hw hL hR'
  by_cases hc0 : c0 ∈ S.hits
  · exact restart_c0 hK hw hS hgood hc0 hR0
  · refine restart_live hK hw hS hgood hc0 (Λ := fun y => chordal K (segWord w y)) ?_ hR
    filter_upwards [hgood, ae_wordM hK hw hL hR'] with a ha hm hp
    have hpos : 0 < (hitE S a).toNNReal :=
      ENNReal.toNNReal_pos (hitE_ne_zero hS hc0 ha) (hitE_lt_top hS ha hp).ne
    show chordal K (a.reword w (hitE S a).toNNReal) = chordal K (segWord w (S.cut a.path))
    rw [reword_eq_segWord w ha hm hpos, segment_hitE hS ha hp]

end IGBlueprint.Lib.StrongMarkov
