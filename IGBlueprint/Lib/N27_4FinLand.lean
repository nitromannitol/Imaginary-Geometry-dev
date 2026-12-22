import IGBlueprint.Lib.N27_4FinRecover
import IGBlueprint.Lib.N4_6BoundaryFamily
import IGBlueprint.Lib.N4_6TipClass
import IGBlueprint.Lib.ExtWangWuLevelEqui
import IGBlueprint.Lib.N5_3FinField

/-!
# Node 27.4: the future of a landing in its own coordinate

For the word with one weight at the origin the restarted word at a landing is the same word
(`reword_one`). Hence a property that is full for the coupled pair holds for the futures at all
landings (`landing_full`). With the scale invariance the restricted reading of every future, in
every scale, avoids the null sets of the law on the cap (`landing_read`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.N27_4Fin

open IGBlueprint InteractingSLE IGBlueprint.Lib.N4_6 IGBlueprint.Lib.N4_6TipClass
open IGBlueprint.Lib.N4_6RestartFamily IGBlueprint.Lib.N4_6LandingStop
open IGBlueprint.Lib.N4_6BoundaryFamily IGBlueprint.Lib.ExtWangWuLevel IGBlueprint.Lib.N61_1

theorem reword_one {a : Stage} {k m : ℝ} {s : Side} {B : ℝ≥0 → ℝ} (hg : a.generated)
    (hp : IsIntegratedSLEPath k (Word.one s 0 m).xL (Word.one s 0 m).xR (Word.one s 0 m).ρL
      (Word.one s 0 m).ρR a.W (fun i => a.toDrive.left (Word.one s 0 m) i)
      (fun j => a.toDrive.right (Word.one s 0 m) j) B a.life) {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < a.life) (hr : NewRecord a s t) :
    a.reword (Word.one s 0 m) t = Word.one s 0 m := by
  cases s
  · have hx : (a.η t).re < 0 := by simpa [Side.ray, Side.sign] using hr.2.1
    have h := (left_collision_iff hg hp ht hr ⟨0, by simp [Word.one, Side.select]⟩).2
      (by show (a.η t).re ≤ (0 : ℝ); exact hx.le)
    have h' : a.V .left 0 t = a.W t := h
    simp [Stage.reword, Word.one, Side.select, Drive.left, h', Word.ρL]
  · have hx : 0 < (a.η t).re := by simpa [Side.ray, Side.sign] using hr.2.1
    have h := (right_collision_iff hg hp ht hr ⟨0, by simp [Word.one, Side.select]⟩).2
      (by show (0 : ℝ) ≤ (a.η t).re; exact hx.le)
    have h' : a.V .right 0 t = a.W t := h
    simp [Stage.reword, Word.one, Side.select, Drive.right, h', Word.ρR]

/-- **A full property holds for the futures of all landings.** -/
theorem landing_full {k m : ℝ} (hk : 0 < k) (hm : -2 < m) (s : Side) {E : Set (Curve × HField)}
    (hE : MeasurableSet E) (hf : ∀ᵐ x ∂paired k (Word.one s 0 m), x ∈ E) :
    ∀ᵐ p ∂coupled k (Word.one s 0 m), ∀ t : ℝ≥0, p.1.landingEnd (Word.one s 0 m) s m t →
      (p.1.liftedFuture t, p.1.active k p.2 t) ∈ E := by
  set w := Word.one s 0 m with hw
  have hwo : w.ordered := (ready_one s hm).1
  have hR : RestartHyp k w (fun a t => a.landingEnd w s m t) (fun u => u = w) := by
    refine restartHyp_of_family hk hwo
      (fun i : ℚ × ℕ => fun a => landingStopN a (i.1 : ℝ).toNNReal i.2) ?_ ?_
    · intro Ω _ P _ 𝓕 W VL VR B ζ h hC hX i
      exact isStoppingTime_landingStopN hk hwo hC hX _ _
    · intro a B hg hW hp t ht
      obtain ⟨h0, h1, i, hi⟩ := exists_landing_stop_index hg ht
      exact ⟨h0, h1, i, hi, reword_one hg hp h1 ht.2.1⟩
  filter_upwards [ae_restart_of_hyp hk hwo hR hE fun u hu => hu ▸ ⟨hwo, hf⟩] with p hp t ht
  exact (hp t ht).2

/-- The reading of a pair on the half-disc of radius `2 a`, in the scale `a`. -/
def capRead (a : ℝ) (p : Curve × HField) : Curve × Fld (hCap 2) :=
  ((p.1.map (dilation a⁻¹)).through (outerCircle 1),
    restrictField (hCap 2) (pullAdd hWin (fun z => (a : ℂ) * z) (fun _ => 0) p.2))

theorem wdil_one (s : Side) (m c : ℝ) : wdil c (Word.one s 0 m) = Word.one s 0 m := by
  cases s <;> simp [wdil, Word.one, Side.select]

theorem capRead_law {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) (hd : ∀ c, wdil c w = w)
    {a : ℝ} (ha : 0 < a) :
    AEMeasurable (capRead a) (paired k w) ∧ (paired k w).map (capRead a) = localReference k w := by
  have hai : 0 < a⁻¹ := inv_pos.2 ha
  have hN := N5_2Fin.nst_valid (one_pos : (0 : ℝ) < 1) one_lt_two (by norm_num : (2 : ℝ) < 3)
  have hrm : Measurable (restrictField (hCap 2) : HField → Fld (hCap 2)) :=
    N2_3R.measurable_restrictField (N24_1Fin.hCap_le_hWin _)
  have hT : AEMeasurable (fun x : Curve × HField => x.1.through (outerCircle 1)) (paired k w) := by
    refine (N37_3.MC k w (N5_2Fin.nst 1 2 3) hN).congr ?_
    filter_upwards [N37_3.ae_paired_geom hk hw] with x hx
    exact through_outer hx.1 hx.2 one_pos
  have hR : AEMeasurable (fun x : Curve × HField =>
      (x.1.through (outerCircle 1), restrictField (hCap 2) x.2)) (paired k w) :=
    hT.prodMk (hrm.comp measurable_snd).aemeasurable
  have hD : AEMeasurable (fun p : Curve × HField => (p.1.map (dilation a⁻¹),
      InteractingSLE.Sec7.Lemma725RefFull.dilField hai p.2)) (paired k w) := by
    refine AEMeasurable.prodMk ?_
      ((InteractingSLE.Sec7.Lemma725RefFull.measurable_dilField hai).comp measurable_snd).aemeasurable
    exact ((measurable_cmap (continuous_dilation hai.ne')).comp measurable_fst).aemeasurable
  have hlaw : (paired k w).map (fun p : Curve × HField => (p.1.map (dilation a⁻¹),
      InteractingSLE.Sec7.Lemma725RefFull.dilField hai p.2)) = paired k w :=
    (paired_dil hk hw hai).trans (congrArg (paired k) (hd _))
  have he : capRead a = (fun x : Curve × HField =>
      (x.1.through (outerCircle 1), restrictField (hCap 2) x.2)) ∘
      fun p : Curve × HField => (p.1.map (dilation a⁻¹),
        InteractingSLE.Sec7.Lemma725RefFull.dilField hai p.2) := by
    funext p
    simp only [capRead, Function.comp_apply]
    rw [N5_3Fin.dilField_pull ha hai]
  rw [he]
  have hR' := hR
  rw [← hlaw] at hR'
  refine ⟨hR'.comp_aemeasurable hD, ?_⟩
  rw [← AEMeasurable.map_map_of_aemeasurable hR' hD, hlaw]
  rfl

/-- **The readings of the futures of all landings, in all rational scales, avoid the null sets
of the law on the cap.** -/
theorem landing_read {k m : ℝ} (hk : 0 < k) (hv : -2 < m) (s : Side) {S : Set (Curve × Fld (hCap 2))}
    (h0 : localReference k (Word.one s 0 m) S = 0) {a : ℝ} (ha : 0 < a) :
    (∀ᵐ x ∂paired k (Word.one s 0 m), capRead a x ∉ S) ∧
    ∀ᵐ p ∂coupled k (Word.one s 0 m), ∀ t : ℝ≥0, p.1.landingEnd (Word.one s 0 m) s m t →
      capRead a (p.1.liftedFuture t, p.1.active k p.2 t) ∉ S := by
  obtain ⟨hm, hl⟩ := capRead_law hk (ready_one s hv).1 (wdil_one s m) ha
  have h1 : ∀ᵐ x ∂paired k (Word.one s 0 m), capRead a x ∉ S := by
    rw [← hl] at h0
    exact ae_of_ae_map hm (measure_eq_zero_iff_ae_notMem.1 h0)
  refine ⟨h1, ?_⟩
  obtain ⟨E, hEs, hEm, hE0⟩ := exists_measurable_superset_of_null (ae_iff.1 h1)
  filter_upwards [landing_full hk hv s hEm.compl
    (measure_eq_zero_iff_ae_notMem.1 hE0)] with p hp t ht hc
  exact hp t ht (hEs (not_not.2 hc))

end IGBlueprint.Lib.N27_4Fin
