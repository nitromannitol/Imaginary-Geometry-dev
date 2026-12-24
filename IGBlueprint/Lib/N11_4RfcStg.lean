import IGBlueprint.Lib.N78_KmeVal
import IGBlueprint.Lib.N42_1FinNull
import IGBlueprint.Lib.N42_1FinSS1
import IGBlueprint.Lib.N11_1RepOne
import IGBlueprint.Lib.N11_1RepReadTst

/-! # Node 11.4, `FacFull`: a Borel set of codes of fine stages

`Nice w c`: the code `c` is the code of a fine stage of the word `w` which lies in the Borel set `N2_8Transfer.G8`. The pairs `(w, c)` are a Borel set
(`meas_nice`). Every fine stage in `G8` has a nice code (`nice_cod`). The record at the time `T` and the variance of a test off it are Borel
functions of the code and of `T` (`cutC`, `covC`). -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Rfc
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N78_Kme
open IGBlueprint.Lib.N42_1Fin (Reg reg_iff regular_of)
open IGBlueprint.Lib.N30_2Rec (entry)
open IGBlueprint.Lib.N11_1FinDefs (Fine)
open IGBlueprint.Lib.N11_1FinCur (cutE)
open IGBlueprint.Lib.N11_1Rep (Qe)
open IGBlueprint.Lib.N2_8Transfer (G8)
open InteractingSLE.MartChar.RealFlow

/-- The code of a fine stage of the word in the Borel set `G8`. -/
def Nice (w : Word) (c : Cod) : Prop := w.ordered ∧ (Reg w (dcd c) ∧ 0 < (dcd c).life) ∧ dcd c ∈ G8

theorem meas_all {α ι : Type*} [MeasurableSpace α] [Countable ι] {p : ι → α → Prop} (h : ∀ i, MeasurableSet {a | p i a}) :
    MeasurableSet {a | ∀ i, p i a} := by
  rw [ofPred_forall]; exact MeasurableSet.iInter h

theorem code_cont (c : Cod) : N42_1Fin.Cont (dcd c) := ⟨⟨cont_W c, cont_V c⟩, cont_eta c⟩

theorem forall_dense {A B : ℝ≥0 → ℝ} (hA : Continuous A) (hB : Continuous B) : (∀ t, A t = B t) ↔ ∀ q, A (rat q) = B (rat q) :=
  ⟨fun h _ => h _, fun h t => congrFun (rat_dense.equalizer hA hB (funext h)) t⟩

theorem after_iff {A : ℝ≥0 → ℝ} (hA : Continuous A) (T : ℝ≥0∞) :
    (∀ t : ℝ≥0, T ≤ t → A t = A T.toNNReal) ↔ ∀ q, A (rat q) = A (clip T (rat q)) := by
  have h : (∀ t : ℝ≥0, T ≤ t → A t = A T.toNNReal) ↔ ∀ t, A t = A (clip T t) := by
    refine forall_congr' fun t => ⟨fun h => ?_, fun h ht => ?_⟩
    · rcases le_total (t : ℝ≥0∞) T with h1 | h1
      · rw [clip_of_le h1]
      · rw [h h1]; unfold clip; rw [min_eq_right h1]
    · rw [h]; unfold clip; rw [min_eq_right ht]
  rw [h]
  have hc : Continuous (clip T) := N42_1Fin.continuous_cutT T
  exact forall_dense hA (hA.comp hc)

theorem img_cont {W : ℝ → ℝ} (hW : Continuous W) (x : ℝ) : Continuous fun t : ℝ≥0 => rightImg W x t :=
  (continuousOn_rightImg hW x).comp_continuous NNReal.continuous_coe fun t => t.2

theorem nice_iff (w : Word) (c : Cod) : Nice w c ↔ w.ordered ∧ dcd c ∈ N4_6Gen.Gen ∧ dcd c ∈ G8 ∧
    (∀ s i, (w.atSide s).length ≤ i → ∀ q, (dcd c).V s i (rat q) = 0) ∧
    (∀ q, (dcd c).W (rat q) = (dcd c).W (clip (dcd c).life (rat q))) ∧
    (∀ s i, ∀ q, (dcd c).V s i (rat q) = (dcd c).V s i (clip (dcd c).life (rat q))) ∧
    (∀ i, ∀ q, (rat q : ℝ≥0∞) < (dcd c).life → i < w.left.length →
        (dcd c).V .left i (rat q) = -rightImg (fun r : ℝ => -(dcd c).W r.toNNReal) (-(entry w.left i).1) (rat q)) ∧
    (∀ i, ∀ q, (rat q : ℝ≥0∞) < (dcd c).life → i < w.right.length →
        (dcd c).V .right i (rat q) = rightImg (fun r : ℝ => (dcd c).W r.toNNReal) (entry w.right i).1 (rat q)) ∧
    N2_8Transfer.InjCond (dcd c) ∧ 0 < (dcd c).life := by
  have cW : Continuous fun r : ℝ => (dcd c).W r.toNNReal := drv_cont c
  have e1 : (∀ s i, (w.atSide s).length ≤ i → ∀ t, (dcd c).V s i t = 0) ↔
      ∀ s i, (w.atSide s).length ≤ i → ∀ q, (dcd c).V s i (rat q) = 0 :=
    forall_congr' fun s => forall_congr' fun i => imp_congr_right fun _ => forall_dense (cont_V c s i) continuous_const
  have e4 : (∀ i, ∀ t : ℝ≥0, (t : ℝ≥0∞) < (dcd c).life → i < w.left.length →
        (dcd c).V .left i t = -rightImg (fun r : ℝ => -(dcd c).W r.toNNReal) (-(entry w.left i).1) t) ↔
      ∀ i, ∀ q, (rat q : ℝ≥0∞) < (dcd c).life → i < w.left.length →
        (dcd c).V .left i (rat q) = -rightImg (fun r : ℝ => -(dcd c).W r.toNNReal) (-(entry w.left i).1) (rat q) := by
    refine forall_congr' fun i => ?_
    refine forall_rat (C := {t : ℝ≥0 | i < w.left.length → (dcd c).V .left i t = -rightImg (fun r : ℝ => -(dcd c).W r.toNNReal) (-(entry w.left i).1) t}) ?_
    by_cases hi : i < w.left.length
    · simp only [hi, true_imp_iff]
      exact isClosed_eq (cont_V c .left i) (img_cont cW.neg _).neg
    · simp [hi]
  have e5 : (∀ i, ∀ t : ℝ≥0, (t : ℝ≥0∞) < (dcd c).life → i < w.right.length →
        (dcd c).V .right i t = rightImg (fun r : ℝ => (dcd c).W r.toNNReal) (entry w.right i).1 t) ↔
      ∀ i, ∀ q, (rat q : ℝ≥0∞) < (dcd c).life → i < w.right.length →
        (dcd c).V .right i (rat q) = rightImg (fun r : ℝ => (dcd c).W r.toNNReal) (entry w.right i).1 (rat q) := by
    refine forall_congr' fun i => ?_
    refine forall_rat (C := {t : ℝ≥0 | i < w.right.length → (dcd c).V .right i t = rightImg (fun r : ℝ => (dcd c).W r.toNNReal) (entry w.right i).1 t}) ?_
    by_cases hi : i < w.right.length
    · simp only [hi, true_imp_iff]
      exact isClosed_eq (cont_V c .right i) (img_cont cW _)
    · simp [hi]
  have e2 := after_iff (cont_W c) (dcd c).life
  have e3 : (∀ s i, ∀ t : ℝ≥0, (dcd c).life ≤ t → (dcd c).V s i t = (dcd c).V s i (dcd c).life.toNNReal) ↔ _ :=
    forall_congr' fun s => forall_congr' fun i => after_iff (cont_V c s i) (dcd c).life
  rw [← e1, ← e2, ← e3, ← e4, ← e5]
  constructor
  · rintro ⟨ho, h1, h2⟩
    have hg : dcd c ∈ N4_6Gen.Gen := N4_6Gen.mem_gen_of_regular (regular_of h1.1 h1.2)
    exact ⟨ho, hg, h2, (reg_iff ho hg).1 h1⟩
  · rintro ⟨ho, hg, h2, h1⟩
    exact ⟨ho, (reg_iff ho hg).2 h1, h2⟩

/-- **The nice codes are a Borel set.** -/
theorem meas_nice : MeasurableSet {p : Word × Cod | Nice p.1 p.2} := by
  have := countable_side
  have mc : Measurable fun p : Word × Cod => dcd p.2 := meas_dcd.comp measurable_snd
  have mV : ∀ s i t, Measurable fun p : Word × Cod => (dcd p.2).V s i t := fun s i t => (meas_V s i t).comp measurable_snd
  have mW : ∀ t, Measurable fun p : Word × Cod => (dcd p.2).W t := fun t => (meas_W t).comp measurable_snd
  have ml : Measurable fun p : Word × Cod => (dcd p.2).life := meas_life.comp measurable_snd
  have hr : ∀ (sg : ℝ) {x : Word × Cod → ℝ}, Measurable x → ∀ q, Measurable fun p : Word × Cod =>
      rightImg (fun r : ℝ => sg * (dcd p.2).W r.toNNReal) (x p) (rat q) := fun sg x hx q =>
    InteractingSLE.Theorem14.GW2Nv.measurable_rightImg_at (W := fun t (p : Word × Cod) => sg * (dcd p.2).W t)
      (fun t => (mW t).const_mul sg) (fun p => (cont_W p.2).const_mul sg) hx measurable_const
  have he : ∀ (s : Side) (i : ℕ), Measurable fun p : Word × Cod => (entry (p.1.atSide s) i).1 := fun s i =>
    measurable_fst.comp (N42_1Fin.measurable_getD (N42_1Fin.measurable_atSide measurable_fst s) i)
  have hl : ∀ s, Measurable fun p : Word × Cod => (p.1.atSide s).length := fun s => (meas_len s).comp measurable_fst
  simp only [nice_iff]
  refine (N42_1Fin.measurableSet_ordered measurable_fst).inter ((mc N4_6Gen.measurableSet_gen).inter
    ((mc N2_8Transfer.measurableSet_G8).inter (MeasurableSet.inter ?_ (MeasurableSet.inter ?_ (MeasurableSet.inter ?_ (MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)))))))
  · refine meas_all fun s => meas_all fun i => ?_
    exact (measurableSet_le (hl s) measurable_const).imp (meas_all fun q => measurableSet_eq_fun (mV s i _) measurable_const)
  · exact meas_all fun q => measurableSet_eq_fun (mW _) ((meas_at_clip cont_W meas_W _).comp measurable_snd)
  · refine meas_all fun s => meas_all fun i => meas_all fun q => ?_
    exact measurableSet_eq_fun (mV s i _) ((meas_at_clip (fun c => cont_V c s i) (meas_V s i) _).comp measurable_snd)
  · refine meas_all fun i => meas_all fun q => (measurableSet_lt measurable_const ml).imp
      ((measurableSet_lt measurable_const (hl .left)).imp (measurableSet_eq_fun (mV _ _ _) ?_))
    have h1 := hr (-1) (he .left i).neg q
    simp only [neg_one_mul] at h1
    exact h1.neg
  · refine meas_all fun i => meas_all fun q => (measurableSet_lt measurable_const ml).imp
      ((measurableSet_lt measurable_const (hl .right)).imp (measurableSet_eq_fun (mV _ _ _) ?_))
    have h1 := hr 1 (he .right i) q
    simp only [one_mul] at h1
    exact h1
  · exact (measurableSet_setOfPred.2 (N2_8Transfer.measurable_injCond.comp mc)).inter (measurableSet_lt measurable_const ml)

theorem Nice.fine {w : Word} {c : Cod} (h : Nice w c) : Fine w (dcd c) := by
  obtain ⟨-, ⟨h1, h2⟩, h3⟩ := h
  have hr := regular_of h1 h2
  exact ⟨⟨h1.fr, h1.gen, h1.zero, hr.2.2.2.1, hr.2.2.2.2, h1.tr⟩, ⟨N4_6Gen.mem_gen_of_regular hr, h2⟩, N2_8Transfer.simpleStage_of_mem h3⟩

/-- **A fine stage in the Borel set has a nice code.** -/
theorem nice_cod {w : Word} {a : Stage} (ho : w.ordered) (h : Fine w a) (h8 : a ∈ G8) : Nice w (cod a) ∧ dcd (cod a) = a := by
  have hη := N2_5.continuous_eta_of_generated h.traced.generated
  have e : dcd (cod a) = a := dcd_cod h.traced.frozen.1 h.traced.frozen.2.1 hη
  refine ⟨?_, e⟩
  unfold Nice
  rw [e]
  exact ⟨ho, ⟨⟨h.traced.frozen, h.traced.generated, h.traced.zero, h.traced.transports,
    N2_8Transfer.injOn_of_injCond hη h8.2.2.2.2.2.2⟩, h.reg.pos⟩, h8⟩

/-! ### The record and the variance -/

/-- The stage of a code, cut at the time `T`. -/
def cutG (p : Cod × ℝ≥0∞) : Stage := N42_1Fin.cutStage (dcd p.1) (min p.2 (dcd p.1).life)

/-- The record at the time `T`. -/
def cutC (p : Cod × ℝ≥0∞) : Curve := Curve.ofRaw (PathMeasurable.raw (cutG p))

theorem meas_time : Measurable fun p : Cod × ℝ≥0∞ => min p.2 (dcd p.1).life := measurable_snd.min (meas_life.comp measurable_fst)

theorem meas_cutC : Measurable cutC :=
  PathMeasurable.measurable_path'.comp (N42_1Fin.measurable_cutStage (meas_dcd.comp measurable_fst) (fun p => code_cont p.1) meas_time
    fun _ => min_le_right _ _)

theorem cutC_eq {w : Word} {c : Cod} (h : Nice w c) {T : ℝ≥0∞} (hT : T ≤ (dcd c).life) : cutC (c, T) = cutE (dcd c) T := by
  have hg := h.fine.traced.generated
  unfold cutC cutG
  simp only [min_eq_left hT]
  unfold N42_1Fin.cutStage cutE
  split_ifs with hs
  · exact (PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hg)).symm
  · lift T to ℝ≥0 using hs
    rw [ENNReal.toNNReal_coe]
    rw [← PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated (N37_3Kl.generated_stopped hg (cont_W c) hT))]
    exact N4_1Cut.path_congr rfl rfl

/-- The variance of a test off the record. -/
def covC (φ : HTest) (p : Cod × ℝ≥0∞) : ℝ :=
  ⨅ j : ℕ, N42_1Fin.recCov φ (N42_1Fin.core (dcd p.1) (min (min p.2 (j : ℝ≥0∞)) (dcd p.1).life))

theorem meas_covC (φ : HTest) : Measurable (covC φ) := by
  refine Measurable.iInf fun j => (N42_1Fin.measurable_recCov φ).comp ?_
  exact N42_1Fin.measurable_core (meas_dcd.comp measurable_fst) (fun p => code_cont p.1)
    ((measurable_snd.min measurable_const).min (meas_life.comp measurable_fst)) fun _ => min_le_right _ _

theorem covC_eq {w : Word} {c : Cod} (h : Nice w c) {T : ℝ≥0∞} (hT : T ≤ (dcd c).life) (φ : HTest) : covC φ (c, T) = Qe (dcd c) T φ := by
  unfold covC Qe
  refine iInf_congr fun j => ?_
  have h1 : min T (j : ℝ≥0∞) ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.natCast_ne_top j) (min_le_right _ _)
  have h2 : min T (j : ℝ≥0∞) ≤ (dcd c).life := (min_le_left _ _).trans hT
  simp only [min_eq_left h2]
  rw [N42_1Fin.recCov_core (regular_of h.2.1.1 h.2.1.2) h2, ← N42_1Fin.offAt_eq _ h1]
  rfl

end IGBlueprint.Lib.N11_4Rfc
