import IGBlueprint.Lib.N8_4MergeLaw
import IGBlueprint.Lib.N8_1_FireValue
import IGBlueprint.Lib.N8_1_WalkValue

/-! 8.4: the value of a finite pass does not see whether force points of equal position are
listed separately on the side that is not walked. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology InteractingSLE
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N8_4
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_1StageAlign

theorem exists_reps {w'' w : Word} (h : Merged w'' w) {s : Side}
    (hs : w''.atSide s = w.atSide s) :
    ∃ (repL : Fin w.left.length → Fin w''.left.length)
      (repR : Fin w.right.length → Fin w''.right.length),
      (∀ j, w''.xL (repL j) = w.xL j) ∧ (∀ j, w''.xR (repR j) = w.xR j) ∧
      (s = Side.left → ∀ j, (repL j).val = j.val) ∧
      (s = Side.right → ∀ j, (repR j).val = j.val) := by
  cases s
  · have hl : w''.left = w.left := hs
    have hlen : w''.left.length = w.left.length := congrArg List.length hl
    refine ⟨fun j => j.cast hlen.symm, fun j => (h.repR j).choose, fun j => ?_,
      fun j => (h.repR j).choose_spec, fun _ _ => rfl, nofun⟩
    unfold Word.xL
    simp only [List.get_eq_getElem, Fin.val_cast, hl]
  · have hr : w''.right = w.right := hs
    have hlen : w''.right.length = w.right.length := congrArg List.length hr
    refine ⟨fun j => (h.repL j).choose, fun j => j.cast hlen.symm,
      fun j => (h.repL j).choose_spec, fun j => ?_, nofun, fun _ _ => rfl⟩
    unfold Word.xR
    simp only [List.get_eq_getElem, Fin.val_cast, hr]

theorem reword_side {w'' w : Word} {s : Side} (hs : w''.atSide s = w.atSide s)
    (repL : Fin w.left.length → Fin w''.left.length)
    (repR : Fin w.right.length → Fin w''.right.length)
    (hL : s = Side.left → ∀ j, (repL j).val = j.val)
    (hR : s = Side.right → ∀ j, (repR j).val = j.val) (a : Stage) (t : ℝ≥0) :
    (a.reword w'' t).atSide s = ((mergeStage repL repR a).reword w t).atSide s := by
  cases s
  · have hl : w''.left = w.left := hs
    change (a.reword w'' t).left = ((mergeStage repL repR a).reword w t).left
    refine List.ext_getElem (by rw [length_reword_left, length_reword_left, hl])
      fun i h1 h2 => ?_
    have hi : i < w.left.length := by simpa only [length_reword_left] using h2
    have hi'' : i < w''.left.length := by simpa only [length_reword_left] using h1
    have hrep : repL ⟨i, hi⟩ = ⟨i, hi''⟩ := Fin.ext (hL rfl ⟨i, hi⟩)
    unfold Stage.reword
    refine (List.getElem_ofFn _).trans (Eq.trans ?_ (List.getElem_ofFn _).symm)
    have h3 := merge_left (repL := repL) (repR := repR) a ⟨i, hi⟩
    rw [hrep] at h3
    have h4 : w''.ρL ⟨i, hi''⟩ = w.ρL ⟨i, hi⟩ := by
      unfold Word.ρL
      simp only [List.get_eq_getElem, hl]
    exact Prod.ext (congrArg (· - a.W t) (congrFun h3 t).symm) h4
  · have hr : w''.right = w.right := hs
    change (a.reword w'' t).right = ((mergeStage repL repR a).reword w t).right
    refine List.ext_getElem (by rw [length_reword_right, length_reword_right, hr])
      fun i h1 h2 => ?_
    have hi : i < w.right.length := by simpa only [length_reword_right] using h2
    have hi'' : i < w''.right.length := by simpa only [length_reword_right] using h1
    have hrep : repR ⟨i, hi⟩ = ⟨i, hi''⟩ := Fin.ext (hR rfl ⟨i, hi⟩)
    unfold Stage.reword
    refine (List.getElem_ofFn _).trans (Eq.trans ?_ (List.getElem_ofFn _).symm)
    have h3 := merge_right (repL := repL) (repR := repR) a ⟨i, hi⟩
    rw [hrep] at h3
    have h4 : w''.ρR ⟨i, hi''⟩ = w.ρR ⟨i, hi⟩ := by
      unfold Word.ρR
      simp only [List.get_eq_getElem, hr]
    exact Prod.ext (congrArg (· - a.W t) (congrFun h3 t).symm) h4

set_option maxHeartbeats 1000000 in
attribute [local irreducible] sampleStage N42_1WordReads.rewordC N62_4.activeCode
  N42_1RootCode.root stageLaw passValue in
/-- **The pass value ignores merging** of equal marks on the side that is not walked. -/
theorem passValue_merged {k : ℝ} (hk : ordinary k) (s : Side) {f : CodedCursor → ℝ}
    (hf : Measurable f) {C : ℝ} (hC : 0 ≤ C) (hb : ∀ p, |f p| ≤ C)
    (hinv : ∀ (p : CodedCursor) (u : Word), Merged p.2.1 u → p.2.1.atSide s = u.atSide s →
      f p = f (p.1, u, p.2.2)) :
    ∀ (N : ℕ) (p : CodedCursor) (u : Word), Merged p.2.1 u → p.2.1.atSide s = u.atSide s →
      PassWordOK k s p.2.1 → passValue k s N f p = passValue k s N f (p.1, u, p.2.2) := by
  have hk0 : 0 < k := hk.1
  intro N
  have hdone : ∀ (M : ℕ) (q : CodedCursor), q.2.2.1 = true → passValue k s M f q = f q :=
    fun M => (PassValueMeas hk s M hf hC hb).2.2.2.1
  induction N with
  | zero =>
    intro p u hm hs _
    rw [(PassValueMeas hk s 0 hf hC hb).2.2.2.2, (PassValueMeas hk s 0 hf hC hb).2.2.2.2]
    exact hinv p u hm hs
  | succ N ih =>
    intro p u hm hs hw
    by_cases hd : p.2.2.1 = true
    · rw [hdone _ p hd, hdone _ (p.1, u, p.2.2) hd]
      exact hinv p u hm hs
    have hd' : p.2.2.1 = false := by simpa using hd
    have hwu : PassWordOK k s u := hm.passWordOK hw
    by_cases hr : p.2.1.ready
    swap
    · have hru : ¬u.ready := fun h => hr (hm.ready_iff.2 h)
      rw [WalkValue hk hw hd' hr N hf hC hb,
        WalkValue (p := (p.1, u, p.2.2)) hk hwu hd' hru N hf hC hb]
      have hsites : p.2.1.sites s = u.sites s := by
        unfold Word.sites
        rw [hs]
      by_cases he : p.2.1.sites s ∩ s.ray = ∅
      · have he' : u.sites s ∩ s.ray = ∅ := hsites ▸ he
        have h1 : afterWalk k s p = (p.1, p.2.1, true,
            p.2.2.2.join (N42_1RecordOperations.mapCurve p.1 (alongRay s))) := if_pos he
        have h2 : afterWalk k s (p.1, u, p.2.2) = (p.1, u, true,
            p.2.2.2.join (N42_1RecordOperations.mapCurve p.1 (alongRay s))) := if_pos he'
        rw [h1, h2, hdone _ _ rfl, hdone _ _ rfl]
        exact hinv (p.1, p.2.1, true,
          p.2.2.2.join (N42_1RecordOperations.mapCurve p.1 (alongRay s))) u hm hs
      · have he' : ¬u.sites s ∩ s.ray = ∅ := hsites ▸ he
        have hx : connectX s p.2.1 = connectX s u := by
          unfold connectX
          rw [hsites]
        have h1 : afterWalk k s p = afterWalk k s (p.1, u, p.2.2) := by
          unfold afterWalk
          rw [if_neg he, if_neg (show ¬(u.sites s ∩ s.ray = ∅) from he')]
          dsimp only
          rw [hx, hm.root_eq]
        rw [h1]
    have hru : u.ready := hm.ready_iff.1 hr
    obtain ⟨repL, repR, hxL, hxR, hsL, hsR⟩ := exists_reps hm hs
    obtain ⟨e, X, hXm, hlaw'', hYm, hlaw⟩ := merge_stageLaw hk0 hm repL repR hxL hxR
    have hG : ∀ q : CodedCursor, Measurable fun a => passValue k s N f (afterFire q a) :=
      fun q => (PassValueMeas hk s N hf hC hb).2.1.comp (CursorMoves k s q).1
    have hfire : ∀ᵐ ω ∂e.law, FireOK k s p.2.1 (X ω) := by
      apply ae_of_ae_map (p := FireOK k s p.2.1) hXm.aemeasurable
      rw [← hlaw'']
      exact (FireLaw hk hw hr).2
    rw [FireValue hk hw hd' hr N hf hC hb,
      FireValue (p := (p.1, u, p.2.2)) hk hwu hd' hru N hf hC hb]
    dsimp only
    rw [hlaw'', hlaw, integral_map hXm.aemeasurable (hG p).aestronglyMeasurable,
      integral_map hYm (hG _).aestronglyMeasurable]
    refine integral_congr_ae ?_
    filter_upwards [hfire] with ω hω
    set a := X ω with ha
    by_cases hl : a.life = ⊤
    · have h1 : afterFire p a = (p.1, p.2.1, true,
          p.2.2.2.join (N42_1RecordOperations.mapCurve p.1
            (Curve.ofRaw (PathMeasurable.raw a)))) := if_pos hl
      have h2 : afterFire (p.1, u, p.2.2) (mergeStage repL repR a) = (p.1, u, true,
          p.2.2.2.join (N42_1RecordOperations.mapCurve p.1
            (Curve.ofRaw (PathMeasurable.raw a)))) := if_pos hl
      rw [h1, h2, hdone _ _ rfl, hdone _ _ rfl]
      exact hinv (p.1, p.2.1, true, p.2.2.2.join (N42_1RecordOperations.mapCurve p.1
        (Curve.ofRaw (PathMeasurable.raw a)))) u hm hs
    · set t := a.life.toNNReal with ht
      have htl : (t : ℝ≥0∞) = a.life := ENNReal.coe_toNNReal hl
      obtain ⟨-, -, -, -, -, -, hend, -, hfr⟩ := hω
      obtain ⟨hwf, -, -, hVL, hVR⟩ := hend t htl
      have hm' : Merged (a.reword p.2.1 t) ((mergeStage repL repR a).reword u t) := by
        refine merged_reword hm repL repR hxL hxR a t (fun i j hij => ?_) (fun i j hij => ?_)
          hwf.1
        · rw [hVL i, hVL j, hij]
        · rw [hVR i, hVR j, hij]
      have h1 : afterFire p a = (N42_1RecordOperations.compCode
            (p.1, N42_1StageChartCode.chartCode a t), a.reword p.2.1 t, false,
          p.2.2.2.join (N42_1RecordOperations.mapCurve p.1
            (Curve.ofRaw (PathMeasurable.raw a)))) := by
        unfold afterFire
        rw [if_neg hl, N42_1WordReads.rewordC_eq hfr]
      have h2 : afterFire (p.1, u, p.2.2) (mergeStage repL repR a) =
          (N42_1RecordOperations.compCode (p.1, N42_1StageChartCode.chartCode a t),
            (mergeStage repL repR a).reword u t, false,
          p.2.2.2.join (N42_1RecordOperations.mapCurve p.1
            (Curve.ofRaw (PathMeasurable.raw a)))) := by
        unfold afterFire
        rw [if_neg (show ¬(mergeStage repL repR a).life = ⊤ from hl),
          N42_1WordReads.rewordC_eq (merge_frozen hfr)]
        rfl
      rw [h1, h2]
      exact ih (N42_1RecordOperations.compCode (p.1, N42_1StageChartCode.chartCode a t),
          a.reword p.2.1 t, false, p.2.2.2.join (N42_1RecordOperations.mapCurve p.1
            (Curve.ofRaw (PathMeasurable.raw a))))
        ((mergeStage repL repR a).reword u t) hm'
        (reword_side hs repL repR hsL hsR a t) hwf

end IGBlueprint.Lib.N8_4
