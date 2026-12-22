import IGBlueprint.Lib.N42_1FinVisit
import IGBlueprint.Lib.N42_1FinCore
import IGBlueprint.Lib.N42_1FinMWord
import IGBlueprint.Lib.N4_6Gen
import InteractingSLE.Spec.Supplement.GW2NvMeas
import QuantumZipper.Proofs.Thm18.G4CMeasCoan

/-!
# Node 42.1: the good strands form a null-measurable set

`nullMeasurableSet_strand`: for measurable families of words and stages on a standard Borel space, the
event that the word is ordered and the stage is `StrandOK` is null-measurable: every condition is
universal over a time.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N42_1Fin

open IGBlueprint IGBlueprint.Lib.N30_2Rec InteractingSLE.MartChar.RealFlow

variable {Ω : Type} [MeasurableSpace Ω] {V : Ω → Word} {X : Ω → Stage}

/-- Universal quantification over a time. -/
theorem null_forall [StandardBorelSpace Ω] (P : Measure Ω) [SFinite P] {p : Ω → ℝ≥0 → Prop}
    (hp : MeasurableSet {q : Ω × ℝ≥0 | p q.1 q.2}) : NullMeasurableSet {ω | ∀ t, p ω t} P := by
  let := upgradeStandardBorel Ω
  exact QuantumZipper.Thm18Asm.G4Core.nullMeasurableSet_forall hp P

theorem meas_W (hX : Measurable X) (t : ℝ≥0) : Measurable fun ω => (X ω).W t :=
  ((N2_3.measurable_drive_W_at t).comp N2_3.measurable_toDrive).comp hX

theorem meas_V (hX : Measurable X) (s : Side) (i : ℕ) (t : ℝ≥0) : Measurable fun ω => (X ω).V s i t :=
  ((N2_3.measurable_drive_V_at s i t).comp N2_3.measurable_toDrive).comp hX

theorem meas_eta (hX : Measurable X) (t : ℝ≥0) : Measurable fun ω => (X ω).η t :=
  (PathMeasurable.measurable_eta_at t).comp hX

theorem meas_life (hX : Measurable X) : Measurable fun ω => (X ω).life :=
  PathMeasurable.measurable_life.comp hX

section Joint

variable (hX : Measurable X) (hc : ∀ ω, Cont (X ω)) {T : Ω → ℝ≥0} (hT : Measurable T)

include hX hc hT

theorem meas_W_at : Measurable fun ω => (X ω).W (T ω) :=
  (measurable_uncurry_of_continuous_of_measurable (u := fun t ω => (X ω).W t) (fun ω => (hc ω).1.1)
    (meas_W hX)).comp (hT.prodMk measurable_id)

theorem meas_V_at (s : Side) (i : ℕ) : Measurable fun ω => (X ω).V s i (T ω) :=
  (measurable_uncurry_of_continuous_of_measurable (u := fun t ω => (X ω).V s i t)
    (fun ω => (hc ω).1.2 s i) (meas_V hX s i)).comp (hT.prodMk measurable_id)

theorem meas_eta_at : Measurable fun ω => (X ω).η (T ω) :=
  (measurable_uncurry_of_continuous_of_measurable (u := fun t ω => (X ω).η t) (fun ω => (hc ω).2)
    (meas_eta hX)).comp (hT.prodMk measurable_id)

/-- The word carried by a stage at a time is measurable. -/
theorem measurable_reword (hV : Measurable V) : Measurable fun ω => (X ω).reword (V ω) (T ω) := by
  have key : ∀ (s : Side) (l : Ω → Marks), Measurable l → Measurable fun ω =>
      List.ofFn fun i : Fin (l ω).length => ((X ω).V s i.val (T ω) - (X ω).W (T ω), ((l ω).get i).2) := by
    intro s l hl
    refine measurable_list_of fun j => ?_
    have e : (fun ω => (List.ofFn fun i : Fin (l ω).length =>
        ((X ω).V s i.val (T ω) - (X ω).W (T ω), ((l ω).get i).2))[j]?) = fun ω =>
        if j < (l ω).length then some ((X ω).V s j (T ω) - (X ω).W (T ω), (entry (l ω) j).2) else none := by
      funext ω
      rw [List.getElem?_ofFn]
      by_cases h : j < (l ω).length
      · rw [dite_eq_left h, ite_eq_left h]
        unfold entry
        rw [List.getElem?_eq_getElem h]
        rfl
      · rw [dite_eq_right h, ite_eq_right h]
    rw [e]
    exact Measurable.ite (measurableSet_lt measurable_const (measurable_length.comp hl))
      (measurable_some₁ (((meas_V_at hX hc hT s j).sub (meas_W_at hX hc hT)).prodMk
        (measurable_snd.comp (measurable_getD hl j)))) measurable_const
  exact measurable_word (key .left _ (measurable_atSide hV .left)) (key .right _ (measurable_atSide hV .right))

end Joint

/-- The conditions behind `Reg` for a stage in the generating carrier. -/
theorem reg_iff {w : Word} (hw : w.ordered) {a : Stage} (ha : a ∈ N4_6Gen.Gen) :
    (Reg w a ∧ 0 < a.life) ↔ (∀ s i, (w.atSide s).length ≤ i → ∀ t, a.V s i t = 0) ∧
      (∀ t : ℝ≥0, a.life ≤ t → a.W t = a.W a.life.toNNReal) ∧
      (∀ s i, ∀ t : ℝ≥0, a.life ≤ t → a.V s i t = a.V s i a.life.toNNReal) ∧
      (∀ i, ∀ t : ℝ≥0, (t : ℝ≥0∞) < a.life → i < w.left.length →
        a.V .left i t = -rightImg (fun r : ℝ => -a.W r.toNNReal) (-(entry w.left i).1) t) ∧
      (∀ i, ∀ t : ℝ≥0, (t : ℝ≥0∞) < a.life → i < w.right.length →
        a.V .right i t = rightImg (fun r : ℝ => a.W r.toNNReal) (entry w.right i).1 t) ∧
      N2_8Transfer.InjCond a ∧ 0 < a.life := by
  have hW : Continuous a.W := ha.1.1.1
  have h0 : a.W 0 = 0 := ha.1.2.1
  have hη : Continuous a.η := ha.1.1.2.2
  have heL : ∀ i : Fin w.left.length, (entry w.left i).1 = w.xL i := fun i => by
    unfold entry; rw [List.getElem?_eq_getElem i.2]; rfl
  have heR : ∀ i : Fin w.right.length, (entry w.right i).1 = w.xR i := fun i => by
    unfold entry; rw [List.getElem?_eq_getElem i.2]; rfl
  constructor
  · rintro ⟨h, hl⟩
    refine ⟨fun s i hi t => ?_, fun t ht => (h.fr.2.2.2 t ht).1, fun s i t ht => (h.fr.2.2.2 t ht).2 s i,
      fun i t ht hi => ?_, fun i t ht hi => ?_, N2_8Transfer.injCond_of_injOn hη h.inj, hl⟩
    · rw [h.fr.2.2.1 s i hi]
    · rw [heL ⟨i, hi⟩]
      exact left_img hW h.tr ht ⟨i, hi⟩
    · rw [heR ⟨i, hi⟩]
      exact right_img hW h0 h.tr ht ⟨i, hi⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    refine ⟨⟨⟨hW, ha.1.1.2.1, fun s i hi => funext (h1 s i hi), fun t ht => ⟨h2 t ht, fun s i => h3 s i t ht⟩⟩,
      N4_6Gen.generated_of_mem ha, h0, fun t ht => ?_, N2_8Transfer.injOn_of_injCond hη h6⟩, h7⟩
    have hstop : Continuous (a.toDrive.stopW t) := hW.comp (continuous_const.min continuous_id)
    have hzero : a.toDrive.stopW t 0 = 0 := by simp [Drive.stopW, h0]
    have hag : ∀ r : ℝ≥0, r ≤ t → EqOn (fun s : ℝ => a.toDrive.stopW t s.toNNReal)
        (fun s : ℝ => a.W s.toNNReal) (Icc 0 (r : ℝ)) := fun r hr s hs => by
      show a.W (min t s.toNNReal) = a.W s.toNNReal
      rw [min_eq_right (Real.toNNReal_le_iff_le_coe.2 (hs.2.trans (NNReal.coe_le_coe.2 hr)))]
    have hcW := hW.comp continuous_real_toNNReal
    refine ⟨fun i => ⟨fun r => -rightImg (fun s : ℝ => -a.toDrive.stopW t s.toNNReal) (-w.xL i) r,
      InteractingSLE.Certify2426.isLeftForceImage_iff.2 ⟨hstop, hzero, hw.2.1 i, fun _ => rfl⟩,
      fun r hr => ?_⟩, fun j => ⟨fun r => rightImg (fun s : ℝ => a.toDrive.stopW t s.toNNReal) (w.xR j) r,
      InteractingSLE.Certify2426.isRightForceImage_iff.2 ⟨hstop, hzero, hw.2.2.2 j, fun _ => rfl⟩,
      fun r hr => ?_⟩⟩
    · show a.V .left i r = _
      rw [h4 i r ((ENNReal.coe_le_coe.2 hr.2).trans_lt ht) i.2, heL]
      congr 1
      exact (InteractingSLE.Sec7.Lemma71B.rightImg_congr hcW.neg r.coe_nonneg
        (fun s hs => congrArg Neg.neg (hag r hr.2 hs)) _).symm
    · show a.V .right j r = _
      rw [h5 j r ((ENNReal.coe_le_coe.2 hr.2).trans_lt ht) j.2, heR]
      exact (InteractingSLE.Sec7.Lemma71B.rightImg_congr hcW r.coe_nonneg (hag r hr.2) _).symm

theorem regular_of {v : Word} {a : Stage} (h : Reg v a) (hl : 0 < a.life) : N2_3.Regular v a := by
  have h1 := h.tr 0 (by simpa using hl)
  refine ⟨h.fr, h.gen, h.zero, fun i => ?_, fun i => ?_⟩
  · obtain ⟨x, hx, he⟩ := h1.1 i
    rw [he ⟨le_rfl, le_rfl⟩]
    exact InteractingSLE.Certify2426.IsLeftForceImage.apply_zero hx
  · obtain ⟨x, hx, he⟩ := h1.2 i
    rw [he ⟨le_rfl, le_rfl⟩]
    exact InteractingSLE.Certify2426.IsRightForceImage.apply_zero hx

/-- A version of a family of stages with continuous paths everywhere. -/
def contVer (X : Ω → Stage) (ω : Ω) : Stage := if X ω ∈ N4_6Gen.Gen then X ω else normS (X ω)

omit [MeasurableSpace Ω] in
theorem contVer_cont (X : Ω → Stage) (ω : Ω) : Cont (contVer X ω) := by
  unfold contVer
  split_ifs with h
  · exact ⟨⟨h.1.1.1, h.1.1.2.1⟩, h.1.1.2.2⟩
  · exact cont_normS _

theorem measurable_contVer (hX : Measurable X) : Measurable (contVer X) :=
  Measurable.ite (hX N4_6Gen.measurableSet_gen) hX (measurable_normS.comp hX)

/-- **The good strands are null-measurable.** -/
theorem nullMeasurableSet_strand [StandardBorelSpace Ω] (P : Measure Ω) [SFinite P] (k : ℝ)
    (hV : Measurable V) (hX : Measurable X) :
    NullMeasurableSet {ω | (V ω).ordered ∧ StrandOK k (V ω) (X ω)} P := by
  set Y := contVer X with hY
  have hYm : Measurable Y := measurable_contVer hX
  have hYc : ∀ ω, Cont (Y ω) := contVer_cont X
  have hlen : ∀ s : Side, Measurable fun ω => ((V ω).atSide s).length := fun s =>
    measurable_length.comp (measurable_atSide hV s)
  have hent : ∀ (s : Side) (i : ℕ), Measurable fun ω => (entry ((V ω).atSide s) i).1 := fun s i =>
    measurable_fst.comp (measurable_getD (measurable_atSide hV s) i)
  have hYf : Measurable fun q : Ω × ℝ≥0 => Y q.1 := hYm.comp measurable_fst
  have hcf : ∀ q : Ω × ℝ≥0, Cont (Y q.1) := fun q => hYc q.1
  have hVf : Measurable fun q : Ω × ℝ≥0 => V q.1 := hV.comp measurable_fst
  have hlf : Measurable fun q : Ω × ℝ≥0 => (Y q.1).life := meas_life hYf
  have hLf : Measurable fun q : Ω × ℝ≥0 => (Y q.1).life.toNNReal := ENNReal.measurable_toNNReal.comp hlf
  have hcoe : Measurable fun q : Ω × ℝ≥0 => (q.2 : ℝ≥0∞) := measurable_coe_nnreal_ennreal.comp measurable_snd
  have hge : MeasurableSet {q : Ω × ℝ≥0 | (Y q.1).life ≤ (q.2 : ℝ≥0∞)} := measurableSet_le hlf hcoe
  have hlt : MeasurableSet {q : Ω × ℝ≥0 | (q.2 : ℝ≥0∞) < (Y q.1).life} := measurableSet_lt hcoe hlf
  -- the conditions
  have c0 : NullMeasurableSet {ω | (V ω).ordered ∧ X ω ∈ N4_6Gen.Gen} P :=
    ((measurableSet_ordered hV).inter (hX N4_6Gen.measurableSet_gen)).nullMeasurableSet
  have hside : ∀ {p : Side → Ω → Prop}, (∀ s, NullMeasurableSet {ω | p s ω} P) →
      NullMeasurableSet {ω | ∀ s, p s ω} P := fun {p} h => by
    convert (h .left).inter (h .right) using 1
    ext ω
    exact ⟨fun h => ⟨h _, h _⟩, fun h s => by cases s; exacts [h.1, h.2]⟩
  have hnat : ∀ {p : ℕ → Ω → Prop}, (∀ i, NullMeasurableSet {ω | p i ω} P) →
      NullMeasurableSet {ω | ∀ i, p i ω} P := fun {p} h => by
    simp only [ofPred_forall]
    exact NullMeasurableSet.iInter h
  have c1 : NullMeasurableSet {ω | ∀ s i, ((V ω).atSide s).length ≤ i → ∀ t, (Y ω).V s i t = 0} P := by
    refine hside fun s => hnat fun i => ?_
    have h1 : NullMeasurableSet {ω | ∀ t, (Y ω).V s i t = 0} P :=
      null_forall P (p := fun ω t => (Y ω).V s i t = 0)
        (measurableSet_eq_fun (meas_V_at hYf hcf measurable_snd s i) measurable_const)
    exact ((measurableSet_le (hlen s) measurable_const).nullMeasurableSet.compl.union h1).congr
      (Eventually.of_forall fun ω => propext (by
        show (¬ _ ∨ _) ↔ (_ → _)
        exact imp_iff_not_or.symm))
  have c2 : NullMeasurableSet {ω | ∀ t : ℝ≥0, (Y ω).life ≤ t → (Y ω).W t = (Y ω).W (Y ω).life.toNNReal} P :=
    null_forall P (p := fun ω t => (Y ω).life ≤ t → (Y ω).W t = (Y ω).W (Y ω).life.toNNReal)
      (hge.imp (measurableSet_eq_fun (meas_W_at hYf hcf measurable_snd) (meas_W_at hYf hcf hLf)))
  have c3 : NullMeasurableSet {ω | ∀ s i, ∀ t : ℝ≥0, (Y ω).life ≤ t →
      (Y ω).V s i t = (Y ω).V s i (Y ω).life.toNNReal} P := by
    refine hside fun s => hnat fun i => ?_
    exact null_forall P (p := fun ω t => (Y ω).life ≤ t → (Y ω).V s i t = (Y ω).V s i (Y ω).life.toNNReal)
      (hge.imp (measurableSet_eq_fun (meas_V_at hYf hcf measurable_snd s i) (meas_V_at hYf hcf hLf s i)))
  have hr : ∀ (sg : ℝ) {x : Ω × ℝ≥0 → ℝ}, Measurable x → Measurable fun q : Ω × ℝ≥0 =>
      rightImg (fun r : ℝ => sg * (Y q.1).W r.toNNReal) (x q) q.2 := fun sg x hx =>
    InteractingSLE.Theorem14.GW2Nv.measurable_rightImg_at (W := fun t (q : Ω × ℝ≥0) => sg * (Y q.1).W t)
      (fun t => (meas_W hYf t).const_mul sg) (fun q => (hcf q).1.1.const_mul sg |>.comp continuous_id) hx
      measurable_snd
  have c4 : NullMeasurableSet {ω | ∀ i, ∀ t : ℝ≥0, (t : ℝ≥0∞) < (Y ω).life → i < (V ω).left.length →
        (Y ω).V .left i t = -rightImg (fun r : ℝ => -(Y ω).W r.toNNReal) (-(entry (V ω).left i).1) t} P := by
    refine hnat fun i => ?_
    refine null_forall P (p := fun ω t => (t : ℝ≥0∞) < (Y ω).life → i < (V ω).left.length →
        (Y ω).V .left i t = -rightImg (fun r : ℝ => -(Y ω).W r.toNNReal) (-(entry (V ω).left i).1) t)
      (hlt.imp (MeasurableSet.imp (measurableSet_lt measurable_const ((hlen .left).comp measurable_fst))
        (measurableSet_eq_fun (meas_V_at hYf hcf measurable_snd .left i) ?_)))
    have h1 := hr (-1) ((hent .left i).comp measurable_fst).neg
    simp only [neg_one_mul] at h1
    exact h1.neg
  have c5 : NullMeasurableSet {ω | ∀ i, ∀ t : ℝ≥0, (t : ℝ≥0∞) < (Y ω).life → i < (V ω).right.length →
        (Y ω).V .right i t = rightImg (fun r : ℝ => (Y ω).W r.toNNReal) (entry (V ω).right i).1 t} P := by
    refine hnat fun i => ?_
    refine null_forall P (p := fun ω t => (t : ℝ≥0∞) < (Y ω).life → i < (V ω).right.length →
        (Y ω).V .right i t = rightImg (fun r : ℝ => (Y ω).W r.toNNReal) (entry (V ω).right i).1 t)
      (hlt.imp (MeasurableSet.imp (measurableSet_lt measurable_const ((hlen .right).comp measurable_fst))
        (measurableSet_eq_fun (meas_V_at hYf hcf measurable_snd .right i) ?_)))
    have h1 := hr 1 ((hent .right i).comp measurable_fst)
    simp only [one_mul] at h1
    exact h1
  have c6 : NullMeasurableSet {ω | N2_8Transfer.InjCond (Y ω) ∧ 0 < (Y ω).life} P :=
    ((measurableSet_setOfPred.2 (N2_8Transfer.measurable_injCond.comp hYm)).inter
      (measurableSet_lt measurable_const (meas_life hYm))).nullMeasurableSet
  have hη : Measurable fun q : Ω × ℝ≥0 => (Y q.1).η q.2 := meas_eta_at hYf hcf measurable_snd
  have hre : Measurable fun q : Ω × ℝ≥0 => ((Y q.1).η q.2).re := Complex.measurable_re.comp hη
  have c7 : NullMeasurableSet {ω | ∀ s : Side, ∀ t : ℝ≥0, 0 < t → (t : ℝ≥0∞) ≤ (Y ω).life →
      ((Y ω).η t).im = 0 → 0 < s.sign * ((Y ω).η t).re →
        ((Y ω).η t).re ∉ (V ω).sites s ∧ (V ω).cum s |((Y ω).η t).re| < avoid k} P := by
    refine hside fun s => ?_
    refine null_forall P (p := fun ω t => 0 < t → (t : ℝ≥0∞) ≤ (Y ω).life →
      ((Y ω).η t).im = 0 → 0 < s.sign * ((Y ω).η t).re →
        ((Y ω).η t).re ∉ (V ω).sites s ∧ (V ω).cum s |((Y ω).η t).re| < avoid k)
      ((measurableSet_lt measurable_const measurable_snd).imp ((measurableSet_le hcoe hlf).imp
        ((measurableSet_eq_fun (Complex.measurable_im.comp hη) measurable_const).imp
          ((measurableSet_lt measurable_const (hre.const_mul _)).imp
            ((measurableSet_sites hVf s hre).compl.inter
              (measurableSet_lt (measurable_cum hVf s hre.abs) measurable_const))))))
  convert c0.inter (c1.inter (c2.inter (c3.inter (c4.inter (c5.inter (c6.inter c7)))))) using 1
  ext ω
  simp only [mem_inter_iff, mem_ofPred_eq]
  have hgen : (V ω).ordered → StrandOK k (V ω) (X ω) → X ω ∈ N4_6Gen.Gen := fun ho h =>
    N4_6Gen.mem_gen_of_regular (w := V ω) (regular_of h.reg h.pos)
  have hvis : ∀ {a : Stage}, (∀ t : ℝ≥0, 0 < t → (t : ℝ≥0∞) ≤ a.life → ∀ s : Side, ∀ x ∈ s.ray,
      a.η t = (x : ℂ) → x ∉ (V ω).sites s ∧ (V ω).cum s |x| < avoid k) ↔
      ∀ s : Side, ∀ t : ℝ≥0, 0 < t → (t : ℝ≥0∞) ≤ a.life → (a.η t).im = 0 → 0 < s.sign * (a.η t).re →
        (a.η t).re ∉ (V ω).sites s ∧ (V ω).cum s |(a.η t).re| < avoid k := fun {a} =>
    ⟨fun h s t h1 h2 h3 h4 => h t h1 h2 s _ h4 (Complex.ext (by simp) (by simp [h3])),
      fun h t h1 h2 s x hx he => by
        have h3 := h s t h1 h2 (by rw [he]; simp) (by rw [he]; exact hx)
        rw [he, Complex.ofReal_re] at h3
        exact h3⟩
  constructor
  · rintro ⟨ho, h⟩
    have hg := hgen ho h
    have hXY : Y ω = X ω := ite_eq_left hg
    rw [hXY]
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := (reg_iff ho hg).1 ⟨h.reg, h.pos⟩
    exact ⟨⟨ho, hg⟩, h1, h2, h3, h4, h5, ⟨h6, h7⟩, hvis.1 h.visit⟩
  · rintro ⟨⟨ho, hg⟩, h1, h2, h3, h4, h5, ⟨h6, h7⟩, h8⟩
    have hXY : Y ω = X ω := ite_eq_left hg
    rw [hXY] at h1 h2 h3 h4 h5 h6 h7 h8
    obtain ⟨h9, h10⟩ := (reg_iff ho hg).2 ⟨h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨ho, h9, h10, hvis.2 h8⟩

end IGBlueprint.Lib.N42_1Fin
