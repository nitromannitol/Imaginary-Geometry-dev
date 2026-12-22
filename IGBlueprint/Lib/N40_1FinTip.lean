import IGBlueprint.Lib.N40_1FinPath
import IGBlueprint.Lib.N40_1FinUnz
import IGBlueprint.Lib.N42_1FinSkel
import IGBlueprint.Lib.N8_2FinLip
import IGBlueprint.Lib.N4_6TipClass

/-!
# Node 40.1: the word at an interior tip

Words as marks and labels; the marks of the restarted word; at an interior tip they are all non-zero.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N40_1Fin

open IGBlueprint IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N30_2Rec
open InteractingSLE.MartChar.RealFlow (rightImg)

/-- The word with marks `x` and labels `ρ`. -/
def wo (ρ : Side → List ℝ) (x : Mks) : Word := ⟨mk1 (ρ .left) (x .left), mk1 (ρ .right) (x .right)⟩

/-- The positions of a word. -/
def ps (w : Word) : Mks := fun s i => ((w.atSide s).getD i (0, 0)).1

/-- The labels of a word. -/
def lb (w : Word) : Side → List ℝ := fun s => (w.atSide s).map Prod.snd

theorem mk1_eq (l : List (ℝ × ℝ)) : mk1 (l.map Prod.snd) (fun i => (l.getD i (0, 0)).1) = l := by
  refine List.ext_getElem (by simp [mk1]) fun i h1 h2 => ?_
  simp [mk1]

theorem wo_eq (w : Word) : wo (lb w) (ps w) = w := by
  cases w with
  | mk l r => exact congrArg₂ Word.mk (mk1_eq l) (mk1_eq r)

theorem mk1_congr {ρ : List ℝ} {x y : ℕ → ℝ} (h : ∀ i < ρ.length, x i = y i) : mk1 ρ x = mk1 ρ y := by
  unfold mk1
  congr 1
  funext i
  rw [h i i.2]

theorem lb_wo (ρ : Side → List ℝ) (x : Mks) : lb (wo ρ x) = ρ := by
  have h : ∀ (r : List ℝ) (y : ℕ → ℝ), (mk1 r y).map Prod.snd = r := fun r y => by
    refine List.ext_getElem (by simp [mk1]) fun i h1 h2 => ?_
    simp [mk1]
  funext s
  cases s
  · exact h _ _
  · exact h _ _

theorem measurable_ps : Measurable ps := by
  refine measurable_pi_iff.2 fun s => measurable_pi_iff.2 fun i => ?_
  have h : Measurable fun w : Word => w.atSide s := by
    cases s
    · exact measurable_fst.comp measurable_wordPair
    · exact measurable_snd.comp measurable_wordPair
  exact measurable_fst.comp (measurable_getD h i)

theorem ps_out (w : Word) (s : Side) {i : ℕ} (hi : (w.atSide s).length ≤ i) : ps w s i = 0 := by
  unfold ps
  rw [List.getD_eq_default _ _ hi]

/-- The labels after a turn. -/
def sh (δ : ℝ) (ρ : Side → List ℝ) : Side → List ℝ
  | .left => -δ :: ρ .left
  | .right => δ :: ρ .right

theorem lb_wd (δ : ℝ) (ρ : Side → List ℝ) (x : Mks) : lb (wd δ ρ x) = sh δ ρ := by
  have h := lb_wo ρ x
  funext s
  cases s
  · exact congrArg (List.cons (-δ)) (congrFun h .left)
  · exact congrArg (List.cons δ) (congrFun h .right)

theorem lb_reword (a : Stage) (w : Word) (t : ℝ≥0) : lb (a.reword w t) = lb w := by
  funext s
  cases s
  · refine List.ext_getElem (by simp [lb, Word.atSide, Side.select, Stage.reword]) fun i h1 h2 => ?_
    simp [lb, Word.atSide, Side.select, Stage.reword, Word.ρL]
  · refine List.ext_getElem (by simp [lb, Word.atSide, Side.select, Stage.reword]) fun i h1 h2 => ?_
    simp [lb, Word.atSide, Side.select, Stage.reword, Word.ρR]

theorem wo_reword (a : Stage) (δ : ℝ) (ρ : Side → List ℝ) (x : Mks) (t : ℝ≥0) :
    wo (sh δ ρ) (ps (a.reword (wd δ ρ x) t)) = a.reword (wd δ ρ x) t := by
  have h := wo_eq (a.reword (wd δ ρ x) t)
  rwa [lb_reword, lb_wd] at h

theorem ps_left (a : Stage) (w : Word) (t : ℝ≥0) (i : Fin w.left.length) :
    ps (a.reword w t) .left i = a.toDrive.left w i t - a.W t := by
  simp [ps, Word.atSide, Side.select, Stage.reword]

theorem ps_right (a : Stage) (w : Word) (t : ℝ≥0) (i : Fin w.right.length) :
    ps (a.reword w t) .right i = a.toDrive.right w i t - a.W t := by
  simp [ps, Word.atSide, Side.select, Stage.reword]

theorem length_left (a : Stage) (w : Word) (t : ℝ≥0) :
    ((a.reword w t).atSide .left).length = w.left.length := by
  simp [Word.atSide, Side.select, Stage.reword]

theorem length_right (a : Stage) (w : Word) (t : ℝ≥0) :
    ((a.reword w t).atSide .right).length = w.right.length := by
  simp [Word.atSide, Side.select, Stage.reword]

/-! ### The driver of a regular strand -/

variable {w : Word} {a : Stage}

theorem _root_.IGBlueprint.Lib.N42_1Fin.Reg.drv (h : Reg w a) : Continuous a.toDrive.realDriver :=
  h.fr.1.comp continuous_real_toNNReal

theorem _root_.IGBlueprint.Lib.N42_1Fin.Reg.drv0 (h : Reg w a) : a.toDrive.realDriver 0 = 0 := by
  unfold Drive.realDriver
  rw [Real.toNNReal_zero]
  exact h.zero

theorem drv_coe (a : Stage) (t : ℝ≥0) : a.toDrive.realDriver t = a.W t := by
  unfold Drive.realDriver
  rw [Real.toNNReal_coe]

theorem rightImg_congr {W W' : ℝ → ℝ} (hW : Continuous W) (hW' : Continuous W') {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ s ∈ Icc 0 t, W s = W' s) (x : ℝ) : rightImg W x t = rightImg W' x t := by
  have h1 := N8_2Fin.rightImg_near hW hW' ht le_rfl (fun s hs => by rw [h s hs, sub_self, abs_zero]) x x
  rw [sub_self, abs_zero, add_zero] at h1
  exact sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm h1 (abs_nonneg _)))

open InteractingSLE InteractingSLE.Restart.FlowStopIdentLL in
/-- At an interior tip no mark collides with the driver. -/
theorem no_collision (h : Reg w a) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < a.life) (him : 0 < (a.η t).im) :
    (∀ i, a.toDrive.left w i t ≠ a.W t) ∧ ∀ j, a.toDrive.right w j t ≠ a.W t := by
  obtain ⟨T, hT, hTL⟩ := exists_real_btwn_of_lt ht
  set U := frozenDrive a.W T with hU
  have hUc : Continuous U := continuous_frozenDrive_of_lt h.fr.1.continuousOn hTL
  have hU0 : U 0 = 0 := by
    rw [hU, show frozenDrive a.W T 0 = a.W 0 from frozenDrive_zero (t.coe_nonneg.trans hT.le), h.zero]
  have hUW : ∀ s ∈ Icc (0 : ℝ) t, U s = a.toDrive.realDriver s := fun s hs =>
    frozenDrive_eq ⟨hs.1, hs.2.trans hT.le⟩
  have hUt : U t = a.W t := by rw [hUW t ⟨t.coe_nonneg, le_rfl⟩, drv_coe]
  have hη : IsLoewnerTraceLT U T (fun s => a.η s.toNNReal) := h.gen.1.isLoewnerTraceLT hTL
  have hη' := Theorem14.SB.Vo.isLoewnerTraceLT_reflect hη
  have hB := hη.hasBdryLimits hUc hU0 t.coe_nonneg hT
  have htip : extendFrom QuantumZipper.H (QuantumZipper.fwdMapInv U t) 0 = a.η t := by
    simpa only [Real.toNNReal_coe] using hη.extendFrom_zero hUc hU0 t.coe_nonneg hT
  have hB' := hη'.hasBdryLimits hUc.neg (by simp [hU0]) t.coe_nonneg hT
  have htip' : extendFrom QuantumZipper.H (QuantumZipper.fwdMapInv (-U) t) 0 = LP.reflectC (a.η t) := by
    simpa only [Real.toNNReal_coe] using hη'.extendFrom_zero hUc.neg (by simp [hU0]) t.coe_nonneg hT
  constructor
  · intro i hi
    have h1 : rightImg (-U) (-w.xL i) t = (-U) t := by
      have h2 := left_img h.fr.1 h.tr ht i
      rw [hi, ← rightImg_congr (W := -U) hUc.neg (W' := fun s => -a.toDrive.realDriver s) h.drv.neg t.coe_nonneg
        (fun s hs => congrArg Neg.neg (hUW s hs)) (-w.xL i)] at h2
      show _ = -(U t)
      rw [hUt, h2, neg_neg]
    have hh := (real_tip_of_rightImg_eq hUc.neg (by simp [hU0]) t.coe_nonneg hB' htip' h1).1
    have h3 : (a.η t).im = 0 := by
      simpa [LP.reflectC, Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im] using hh
    exact him.ne' h3
  · intro j hj
    have h1 : rightImg U (w.xR j) t = U t := by
      rw [rightImg_congr hUc h.drv t.coe_nonneg hUW, ← right_img h.fr.1 h.zero h.tr ht j, hj, hUt]
    exact him.ne' (real_tip_of_rightImg_eq hUc hU0 t.coe_nonneg hB htip h1).1

/-- **The marks at an interior tip**: ordered and non-zero. -/
theorem marks_tip {δ : ℝ} {ρ : Side → List ℝ} {x : Mks} (h : Reg (wd δ ρ x) a)
    (ho : (wd δ ρ x).ordered) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < a.life) (him : 0 < (a.η t).im) (δ' : ℝ) :
    (wd δ' (sh δ ρ) (ps (a.reword (wd δ ρ x) t))).ordered ∧
      ∀ s, ∀ i : Fin (sh δ ρ s).length, ps (a.reword (wd δ ρ x) t) s i ≠ 0 := by
  have ht0 : 0 < t := by
    refine pos_iff_ne_zero.2 fun h0 => him.ne' ?_
    rw [h0, h.gen.1.1]; simp
  obtain ⟨W, -, -, -, -, -, -, h1⟩ := h.alive ht0 ht.le
  obtain ⟨hL, hR⟩ := no_collision h ht him
  constructor
  · have h2 : (turnW 1 (a.reword (wd δ ρ x) t) 0).ordered := turnW_ordered (h1 ho) 0
    have h3 : (wd δ' (sh δ ρ) (ps (a.reword (wd δ ρ x) t))).ordered ↔
        (turnW 1 (a.reword (wd δ ρ x) t) 0).ordered := by
      have h4 : chi 1 / lam 1 ≠ 0 := by
        refine div_ne_zero ?_ (lam_pos one_pos).ne'
        unfold chi QuantumZipper.chiC
        rw [Real.sqrt_one]; norm_num
      have e : wd δ' (sh δ ρ) (ps (a.reword (wd δ ρ x) t)) =
          turnW 1 (a.reword (wd δ ρ x) t) (δ' / (chi 1 / lam 1)) := by
        rw [← congrArg (fun v => turnW 1 v (δ' / (chi 1 / lam 1))) (wo_reword a δ ρ x t)]
        unfold turnW wd wo
        rw [mul_div_assoc, div_mul_cancel₀ _ h4]
      rw [e]
      exact iff_of_true (turnW_ordered (h1 ho) _) h2
    exact h3.2 h2
  · intro s i
    have hl := congrArg List.length (congrFun (lb_wd δ ρ x) s)
    cases s
    · have hi : (i : ℕ) < (wd δ ρ x).left.length := by
        have : (lb (wd δ ρ x) .left).length = (wd δ ρ x).left.length := by simp [lb, Word.atSide, Side.select]
        rw [← this, hl]; exact i.2
      rw [ps_left a _ t ⟨i, hi⟩]
      exact sub_ne_zero.2 (hL _)
    · have hi : (i : ℕ) < (wd δ ρ x).right.length := by
        have : (lb (wd δ ρ x) .right).length = (wd δ ρ x).right.length := by simp [lb, Word.atSide, Side.select]
        rw [← this, hl]; exact i.2
      rw [ps_right a _ t ⟨i, hi⟩]
      exact sub_ne_zero.2 (hR _)

end IGBlueprint.Lib.N40_1Fin
