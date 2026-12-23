import IGBlueprint.Lib.N72_7FinFckSol

/-!
# Node 72.7, the foot: `ReadStep`

`fill w B`: the stage `B` with the marks of the word `w`; they are the images of their seeds under the driver (`jr`). `fill_cut`: a stopped strand is recovered from
its driver and its trace. With `solver` this gives **`readStep`**.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Fot.Fck

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N72_7Fin.Fot.Tu IGBlueprint.Lib.N2_3
open IGBlueprint.Lib.N42_1Fin (Reg Cont StrandOK cutStage)
open IGBlueprint.RootData (stopped)
open InteractingSLE.Sec2.Assembly (dyad enc)
open InteractingSLE.Theorem14.GW2Bh (rightImgRead measurable_rightImgRead_joint)
open InteractingSLE.MartChar.RealFlow

/-- The image of the mark `i` on the side `s` under the driver `W` at the time `t`. -/
def jr (w : Word) (W : ℝ≥0 → ℝ) (s : Side) (i : ℕ) (t : ℝ≥0) : ℝ :=
  if i < (w.atSide s).length then
    s.select (-rightImgRead t (-((w.atSide .left).getD i (0, 0)).1) fun u => -W u) (rightImgRead t ((w.atSide .right).getD i (0, 0)).1 W)
  else 0

/-- The same, continuous for every driver. -/
def jc (w : Word) (W : ℝ≥0 → ℝ) (s : Side) (i : ℕ) : ℝ≥0 → ℝ := regC (enc (jr w W s i))

theorem imgNeg {W : ℝ≥0 → ℝ} (hW : Continuous W) (t : ℝ≥0) (x : ℝ) :
    rightImgRead t x (fun u => -W u) = rightImg (fun r : ℝ => -W r.toNNReal) x t := N62_8Fin.imgRead_eq hW.neg t x

theorem cont_jr (w : Word) {W : ℝ≥0 → ℝ} (hW : Continuous W) (s : Side) (i : ℕ) : Continuous (jr w W s i) := by
  have hr : Continuous fun u : ℝ => W u.toNNReal := hW.comp continuous_real_toNNReal
  unfold jr
  split_ifs
  · cases s
    · show Continuous fun t => -rightImgRead t _ fun u => -W u
      simp only [imgNeg hW]
      exact ((continuousOn_rightImg hr.neg _).comp_continuous NNReal.continuous_coe fun t => t.coe_nonneg).neg
    · show Continuous fun t => rightImgRead t _ W
      simp only [N62_8Fin.imgRead_eq hW]
      exact (continuousOn_rightImg hr _).comp_continuous NNReal.continuous_coe fun t => t.coe_nonneg
  · exact continuous_const

theorem jc_eq (w : Word) {W : ℝ≥0 → ℝ} (hW : Continuous W) (s : Side) (i : ℕ) : jc w W s i = jr w W s i := regC_enc (cont_jr w hW s i)

/-- The image up to a time depends on the driver up to this time only. -/
theorem jc_congr (w : Word) {W W' : ℝ≥0 → ℝ} (hW : Continuous W) (hW' : Continuous W') (s : Side) (i : ℕ) {t : ℝ≥0} (h : ∀ u ≤ t, W u = W' u) :
    jc w W s i t = jc w W' s i t := by
  rw [jc_eq w hW, jc_eq w hW']
  have hr : Continuous fun u : ℝ => W' u.toNNReal := hW'.comp continuous_real_toNNReal
  have h1 : ∀ r ∈ Icc (0 : ℝ) t, W r.toNNReal = W' r.toNNReal := fun r hr => h _ (Real.toNNReal_le_iff_le_coe.2 hr.2)
  unfold jr
  split_ifs
  · cases s
    · show -rightImgRead t _ (fun u => -W u) = -rightImgRead t _ fun u => -W' u
      rw [imgNeg hW, imgNeg hW']
      exact congrArg Neg.neg (InteractingSLE.Sec7.Lemma71B.rightImg_congr hr.neg t.coe_nonneg (fun r hr' => congrArg Neg.neg (h1 r hr')) _)
    · show rightImgRead t _ W = rightImgRead t _ W'
      rw [N62_8Fin.imgRead_eq hW, N62_8Fin.imgRead_eq hW']
      exact InteractingSLE.Sec7.Lemma71B.rightImg_congr hr t.coe_nonneg h1 _
  · rfl

/-- **The force points of a regular stage are the images.** -/
theorem force_eq {w : Word} {a : Stage} (h : Reg w a) (hl : 0 < a.life) (s : Side) (i : ℕ) {t : ℝ≥0} (ht : (t : ℝ≥0∞) ≤ a.life) :
    a.V s i t = jc w a.W s i t := by
  have hc := h.fr.1
  have h1 : ∀ u : ℝ≥0, (u : ℝ≥0∞) < a.life → a.V s i u = jc w a.W s i u := by
    intro u hu
    rw [jc_eq w hc]
    unfold jr
    split_ifs with hi
    · cases s
      · show _ = -rightImgRead u _ fun u => -a.W u
        rw [imgNeg hc, N62_8Fin.getD_left ⟨i, hi⟩]
        exact N42_1Fin.left_img hc h.tr hu ⟨i, hi⟩
      · show _ = rightImgRead u _ a.W
        rw [N62_8Fin.imgRead_eq hc, N62_8Fin.getD_right ⟨i, hi⟩]
        exact N42_1Fin.right_img hc h.zero h.tr hu ⟨i, hi⟩
    · rw [h.fr.2.2.1 s i (not_lt.1 hi)]
  rcases (bot_le : (0 : ℝ≥0) ≤ t).eq_or_lt with h0 | h0
  · exact h1 t (by rw [← h0]; exact hl)
  · exact N42_1Fin.eq_upto (h.fr.2.1 s i) (continuous_regC _) h1 h0 ht

/-- The stage `B` with the marks of `w`. -/
def fill (w : Word) (B : Stage) : Stage := ⟨⟨B.W, fun s i t => jc w B.W s i (min t B.life.toNNReal), B.life⟩, B.η⟩

theorem cont_fill (w : Word) {B : Stage} (h : Cont B) : Cont (fill w B) :=
  ⟨⟨h.1.1, fun _ _ => (continuous_regC _).comp (continuous_id.min continuous_const)⟩, h.2⟩

/-- **A stopped strand from its driver and its trace.** -/
theorem fill_cut {w : Word} {a : Stage} (h : Reg w a) (hl : 0 < a.life) {T : ℝ≥0} (hT : (T : ℝ≥0∞) ≤ a.life) :
    fill w (stopped (bare a) T) = cutStage a T := by
  have hV : ∀ s i t, jc w (fun u => a.W (min T u)) s i (min t T) = a.V s i (min T t) := fun s i t => by
    rw [min_comm T t, force_eq h hl s i ((ENNReal.coe_le_coe.2 (min_le_right t T)).trans hT)]
    exact jc_congr w (h.fr.1.comp (continuous_const.min continuous_id)) h.fr.1 s i fun u hu =>
      congrArg a.W (min_eq_right (hu.trans (min_le_right _ _)))
  have e : cutStage a (T : ℝ≥0∞) = stopped a T := by
    unfold N42_1Fin.cutStage
    rw [ite_eq_right ENNReal.coe_ne_top, ENNReal.toNNReal_coe]
  rw [e]
  have e2 : (fun s i t => jc w (fun u => a.W (min T u)) s i (min t T)) = fun s i => a.V s i ∘ min T := funext fun s => funext fun i => funext fun t => hV s i t
  show (⟨⟨fun u => a.W (min T u), fun s i t => jc w (fun u => a.W (min T u)) s i (min t (((T : ℝ≥0) : ℝ≥0∞)).toNNReal), T⟩, a.η ∘ min T⟩ : Stage) = _
  rw [ENNReal.toNNReal_coe, e2]
  rfl

/-! ### Measurability -/

theorem measurable_jc {α : Type*} [MeasurableSpace α] {w : α → Word} (hw : Measurable w) {W : α → ℝ≥0 → ℝ} (hW : ∀ t, Measurable fun a => W a t)
    (s : Side) (i : ℕ) : Measurable fun a => enc (jr (w a) (W a) s i) := by
  have hl : Measurable fun a => ((w a).left.length, (w a).right.length) := N42_1WordReads.measurable_lengths.comp hw
  refine measurable_enc_comp fun t => ?_
  cases s
  · exact Measurable.ite (measurableSet_lt measurable_const hl.fst) ((measurable_rightImgRead_joint t).comp
      (((N42_1WordReads.measurable_getD .left i).comp hw).fst.neg.prodMk (measurable_pi_iff.2 fun u => (hW u).neg))).neg measurable_const
  · exact Measurable.ite (measurableSet_lt measurable_const hl.snd) ((measurable_rightImgRead_joint t).comp
      (((N42_1WordReads.measurable_getD .right i).comp hw).fst.prodMk (measurable_pi_iff.2 hW))) measurable_const

theorem measurable_fill {α : Type*} [MeasurableSpace α] {w : α → Word} (hw : Measurable w) {B : α → Stage} (hB : Measurable B) (hc : ∀ a, Cont (B a)) :
    Measurable fun a => fill (w a) (B a) := by
  have hl : Measurable fun a => (B a).life := PathMeasurable.measurable_life.comp hB
  have hW : ∀ t, Measurable fun a => (B a).W t := fun t => (N37_3Stage.measurable_W_at t).comp hB
  refine N42_1Fin.measurable_stage (fun a => cont_fill _ (hc a)) hW (fun s i t => ?_) (fun t => ?_) hl
  swap
  · show Measurable fun a => (B a).η t
    exact (PathMeasurable.measurable_eta_at t).comp hB
  exact measurable_reg (measurable_jc hw hW s i) (measurable_const.min hl.ennreal_toNNReal)

/-- **The record of the old strand is a Borel function of the record of the new one.** -/
theorem readStep : ReadStep := by
  intro k _
  obtain ⟨S, F, hS, hF, hc, h⟩ := solver
  let x : ((ℝ × ℝ) × Word) × Stage → Dat := fun r => (r.1.1, r.2.life.toNNReal, ec r.2.η)
  have hx : Measurable x := measurable_fst.fst.prodMk ((PathMeasurable.measurable_life.comp measurable_snd).ennreal_toNNReal.prodMk
    (measurable_ec fun n k => (PathMeasurable.measurable_eta_at _).comp measurable_snd))
  refine ⟨fun r => fill r.1.2 (F (x r)), measurable_fill measurable_fst.snd (hF.comp hx) fun _ => hc _, ?_⟩
  intro e κ w v' a a' T T' he hκ ha ha' hT hT' hm
  obtain ⟨σ, h1, -⟩ := mt_of_mat he hκ ha.reg hT hm
  have hη : (cutStage a' T').η = fun t => a'.η (min t T') := funext fun t => by rw [N42_1Fin.cutStage_eta, N42_1Fin.cutT_coe]
  have h2 : pth (ec (cutStage a' T').η) = fun t => a'.η (min t T') := by
    rw [hη]; exact pth_ec (ha'.reg.cont.comp (continuous_id.min continuous_const))
  have h3 : Mt e κ T' (pth (ec (cutStage a' T').η)) (stopped (bare a) T) σ := h1.congr fun t ht => by rw [h2]; show a'.η (min t T') = _; rw [min_eq_left ht]
  show fill w (F ((e, κ), (cutStage a' T').life.toNNReal, ec (cutStage a' T').η)) = _
  rw [N42_1Fin.cutStage_life hT', ENNReal.toNNReal_coe, (h e κ T' _).2 _ _ h3]
  exact fill_cut ha.reg ha.pos hT

end IGBlueprint.Lib.N72_7Fin.Fot.Fck
