import IGBlueprint.Lib.N11_4RgdCor
import IGBlueprint.Lib.N7_3FinFitM
import IGBlueprint.Lib.N42_1StageCurve
import LQGMetric.Prob.PolishContinuousMap

/-! # Node 11.4, the core lemma: stages in a standard Borel space

`dec`: a Borel map from a standard Borel space onto a set of stages which holds all good ones. `meas_wordM`: whether a stage belongs to a word is a
Borel condition on both. `exists_zipB`: the chart after the time `t` is a Borel function of the code and `t`. -/

set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Rgd
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.StrongMarkov
open InteractingSLE.MartChar.RealFlow (rightImg)
open InteractingSLE.Theorem14.GW2Bh (imgStateRead rightImgRead rightImgRead_eq)
open QuantumZipper (fwdMapInv)
open IGBlueprint.Lib.N3_2 (BankDomain BankMap fillChart fill_at fill_cont)
open IGBlueprint.Lib.N8_1Fin (bk evals_embedding)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

/-! ### The code -/

local instance {E : Type} [TopologicalSpace E] : MeasurableSpace C(ℝ, E) := borel _
local instance {E : Type} [TopologicalSpace E] : BorelSpace C(ℝ, E) := ⟨rfl⟩
local instance : PolishSpace C(ℝ, ℝ) := LQGMetric.polishSpace_continuousMap _ _
local instance : PolishSpace C(ℝ, ℂ) := LQGMetric.polishSpace_continuousMap _ _

/-- The code of a stage: the driver, the force points, the path. -/
def Code : Type := C(ℝ, ℝ) × ((ℕ → C(ℝ, ℝ)) × (ℕ → C(ℝ, ℝ))) × C(ℝ, ℂ)

instance : MeasurableSpace Code := inferInstanceAs (MeasurableSpace (C(ℝ, ℝ) × ((ℕ → C(ℝ, ℝ)) × (ℕ → C(ℝ, ℝ))) × C(ℝ, ℂ)))
instance : StandardBorelSpace Code := inferInstanceAs (StandardBorelSpace (C(ℝ, ℝ) × ((ℕ → C(ℝ, ℝ)) × (ℕ → C(ℝ, ℝ))) × C(ℝ, ℂ)))

def dec (c : Code) : Stage where
  W := fun t => c.1 t
  V := fun s i t => (s.select (c.2.1.1 i) (c.2.1.2 i)) t
  life := ⊤
  η := fun t => c.2.2 t

theorem cont_dec (c : Code) : N42_1Fin.Cont (dec c) :=
  ⟨⟨c.1.continuous.comp NNReal.continuous_coe, fun s i => (s.select (c.2.1.1 i) (c.2.1.2 i)).continuous.comp NNReal.continuous_coe⟩,
    c.2.2.continuous.comp NNReal.continuous_coe⟩

theorem meas_eval {E : Type} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] (t : ℝ) : Measurable fun f : C(ℝ, E) => f t :=
  (continuous_eval_const (F := C(ℝ, E)) t).measurable

theorem meas_dec : Measurable dec := by
  have m1 : Measurable fun c : Code => c.1 := measurable_fst
  have m2 : Measurable fun c : Code => c.2.1.1 := measurable_fst.comp (measurable_fst.comp measurable_snd)
  have m3 : Measurable fun c : Code => c.2.1.2 := measurable_snd.comp (measurable_fst.comp measurable_snd)
  have m4 : Measurable fun c : Code => c.2.2 := measurable_snd.comp measurable_snd
  have hW : Measurable fun c => (dec c).W := measurable_pi_iff.2 fun t => (meas_eval _).comp m1
  have hV : Measurable fun c => (dec c).V := measurable_pi_iff.2 fun s => measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun t => by
    cases s
    · exact (meas_eval _).comp ((measurable_pi_apply i).comp m2)
    · exact (meas_eval _).comp ((measurable_pi_apply i).comp m3)
  have e1 : Measurable fun c : Code => decide (Continuous (dec c).W ∧ ∀ s i, Continuous ((dec c).V s i)) := by
    have : (fun c : Code => decide (Continuous (dec c).W ∧ ∀ s i, Continuous ((dec c).V s i))) = fun _ => true :=
      funext fun c => decide_eq_true (cont_dec c).1
    rw [this]; exact measurable_const
  have e2 : Measurable fun c : Code => decide (Continuous (dec c).η) := by
    have : (fun c : Code => decide (Continuous (dec c).η)) = fun _ => true := funext fun c => decide_eq_true (cont_dec c).2
    rw [this]; exact measurable_const
  have hD : Measurable fun c => (dec c).toDrive := measurable_comap_iff.2 (hW.prodMk (hV.prodMk (measurable_const.prodMk e1)))
  exact measurable_comap_iff.2 (hD.prodMk ((measurable_pi_iff.2 fun t => (meas_eval _).comp m4).prodMk e2))

/-- Every good stage has a code. -/
theorem exists_dec {a : Stage} (ha : a ∈ GoodSt) : ∃ c, dec c = a := by
  obtain ⟨hg, hl, hc, -⟩ := ha
  have hη := N2_5.continuous_eta_of_generated hg
  refine ⟨(⟨fun r => a.W r.toNNReal, hc.1.comp continuous_real_toNNReal⟩,
    (fun i => ⟨fun r => a.V .left i r.toNNReal, (hc.2 _ _).comp continuous_real_toNNReal⟩,
      fun i => ⟨fun r => a.V .right i r.toNNReal, (hc.2 _ _).comp continuous_real_toNNReal⟩),
    ⟨fun r => a.η r.toNNReal, hη.comp continuous_real_toNNReal⟩), ?_⟩
  obtain ⟨⟨W, V, l⟩, η⟩ := a
  obtain rfl : l = ⊤ := hl
  unfold dec
  congr 1
  · congr 1
    · funext t; exact congrArg W (Real.toNNReal_coe (r := t))
    · funext s i t
      cases s <;> exact congrArg (V _ i) (Real.toNNReal_coe (r := t))
  · funext t; exact congrArg η (Real.toNNReal_coe (r := t))

theorem goodSt_eq : GoodSt = goodM := Subset.antisymm (fun _ h => mem_goodM h) goodM_sub

theorem meas_goodSt : MeasurableSet GoodSt := goodSt_eq ▸ measurableSet_goodM

/-! ### The stages of a word -/

theorem read_r {a : Stage} (hW : Continuous a.W) (t : ℝ≥0) (x : ℝ) : rightImgRead t x a.W = rightImg (fun r : ℝ => a.W r.toNNReal) x t := by
  rw [rightImgRead_eq x hW.continuousOn]
  refine InteractingSLE.Sec7.Lemma71B.rightImg_congr (hW.comp continuous_real_toNNReal) t.coe_nonneg (fun r hr => ?_) x
  simp [InteractingSLE.frozenDrive, min_eq_left hr.2]

theorem read_l {a : Stage} (hW : Continuous a.W) (t : ℝ≥0) (x : ℝ) :
    rightImgRead t x (fun u => -a.W u) = rightImg (fun r : ℝ => -a.W r.toNNReal) x t := by
  rw [rightImgRead_eq x (show ContinuousOn (fun u => -a.W u) (Iic t) from hW.neg.continuousOn)]
  refine InteractingSLE.Sec7.Lemma71B.rightImg_congr (hW.neg.comp continuous_real_toNNReal) t.coe_nonneg (fun r hr => ?_) x
  simp [InteractingSLE.frozenDrive, min_eq_left hr.2]

theorem wordM_iff {a : Stage} (hW : Continuous a.W) (w : Word) : a ∈ wordM w ↔ ∀ q : ℚ,
    (∀ i : ℕ, i < w.left.length → a.V .left i (q : ℝ).toNNReal =
      -rightImg (fun r : ℝ => -a.W r.toNNReal) (-(w.left.getD i (0, 0)).1) (q : ℝ).toNNReal) ∧
    ∀ i : ℕ, i < w.right.length → a.V .right i (q : ℝ).toNNReal =
      rightImg (fun r : ℝ => a.W r.toNNReal) (w.right.getD i (0, 0)).1 (q : ℝ).toNNReal := by
  refine forall_congr' fun q => ?_
  set t := (q : ℝ).toNNReal
  unfold imgSt imgStateRead
  simp only [Prod.mk.injEq, true_and, funext_iff, read_r hW, read_l hW]
  refine and_congr ⟨fun h i hi => ?_, fun h i => ?_⟩ ⟨fun h i hi => ?_, fun h i => ?_⟩
  · have := h ⟨i, hi⟩
    rw [List.getD_eq_getElem _ _ hi]; exact this
  · have := h i i.2
    rw [List.getD_eq_getElem _ _ i.2] at this; exact this
  · have := h ⟨i, hi⟩
    rw [List.getD_eq_getElem _ _ hi]; exact this
  · have := h i i.2
    rw [List.getD_eq_getElem _ _ i.2] at this; exact this

section
variable {P : Type} [MeasurableSpace P] {X : P → Stage} {v : P → Word} {T : P → ℝ≥0}

/-- **Whether a stage belongs to a word is a Borel condition on both.** -/
theorem meas_wordM (hX : Measurable X) (hc : ∀ p, N42_1Fin.Cont (X p)) (hv : Measurable v) : MeasurableSet {p | X p ∈ wordM (v p)} := by
  have hW := N42_1Fin.meas_W hX
  have hl : Measurable fun p => (v p).left := N7_3Fin.measurable_left.comp hv
  have hr : Measurable fun p => (v p).right := N7_3Fin.measurable_right.comp hv
  have e : {p | X p ∈ wordM (v p)} = ⋂ q : ℚ, (⋂ i : ℕ, ({p | i < (v p).left.length}ᶜ ∪ {p | (X p).V .left i (q : ℝ).toNNReal =
      -rightImg (fun r : ℝ => -(X p).W r.toNNReal) (-((v p).left.getD i (0, 0)).1) (q : ℝ).toNNReal})) ∩
      ⋂ i : ℕ, ({p | i < (v p).right.length}ᶜ ∪ {p | (X p).V .right i (q : ℝ).toNNReal =
      rightImg (fun r : ℝ => (X p).W r.toNNReal) ((v p).right.getD i (0, 0)).1 (q : ℝ).toNNReal}) := by
    ext p
    simp only [mem_ofPred_eq, wordM_iff (hc p).1.1, mem_iInter, mem_inter_iff, mem_union, mem_compl_iff, imp_iff_not_or]
  rw [e]
  refine MeasurableSet.iInter fun q => (MeasurableSet.iInter fun i => ?_).inter (MeasurableSet.iInter fun i => ?_)
  · refine (measurableSet_lt measurable_const (N7_3Fin.measurable_len hl)).compl.union (measurableSet_eq_fun (N42_1Fin.meas_V hX _ _ _) ?_)
    exact (InteractingSLE.Theorem14.GW2Nv.measurable_rightImg_at (W := fun (t : ℝ≥0) p => -(X p).W t) (fun t => (hW t).neg)
      (fun p => (hc p).1.1.neg) (measurable_fst.comp (N7_3Fin.measurable_get hl i)).neg measurable_const).neg
  · refine (measurableSet_lt measurable_const (N7_3Fin.measurable_len hr)).compl.union (measurableSet_eq_fun (N42_1Fin.meas_V hX _ _ _) ?_)
    exact InteractingSLE.Theorem14.GW2Nv.measurable_rightImg_at (W := fun (t : ℝ≥0) p => (X p).W t) hW
      (fun p => (hc p).1.1) (measurable_fst.comp (N7_3Fin.measurable_get hr i)) measurable_const

end

/-! ### The chart after a time -/

/-- The codes of good stages, with a positive time. -/
def goodC : Set (Code × ℝ≥0) := {x | dec x.1 ∈ GoodSt ∧ 0 < x.2}

theorem meas_goodC : MeasurableSet goodC :=
  ((meas_dec.comp measurable_fst) meas_goodSt).inter (measurable_snd measurableSet_Ioi)

theorem meas_zip_at {p : Sph} (hp : p ∈ closure half) : Measurable fun x : goodC => (dec x.1.1).zipChart x.1.2 p := by
  obtain ⟨z, hz, hl⟩ := N7_3Fin.exists_approx hp
  have m : Measurable fun x : goodC => dec x.1.1 := meas_dec.comp (measurable_fst.comp measurable_subtype_coe)
  have cl := fun x : goodC => N42_1ClosedChart.zipChart_closed x.2.1.1 x.2.1.2.2.1.1 x.2.1.2.2.2 x.2.2 (by
    rw [x.2.1.2.1]; exact le_top)
  have h1 : ∀ n, Measurable fun x : goodC => pt (fwdMapInv (fun s : ℝ => (dec x.1.1).W s.toNNReal) x.1.2 (z n)) := fun n =>
    PathMeasurable.measurable_pt.comp (N4_6HistoryInverse.measurable_inv_at_time (W := fun x : goodC => (dec x.1.1).W)
      (T := fun x : goodC => x.1.2) (N42_1Fin.meas_W m) (fun x => x.2.1.2.2.1.1) (fun x => x.2.1.2.2.2)
      (measurable_snd.comp measurable_subtype_coe) (hz n))
  refine measurable_of_tendsto_metrizable h1 (tendsto_pi_nhds.2 fun x => ?_)
  refine (((cl x).1 p hp).tendsto.comp (tendsto_nhdsWithin_iff.2
    ⟨hl, Eventually.of_forall fun n => subset_closure ⟨z n, hz n, rfl⟩⟩)).congr fun n => ?_
  exact (cl x).2.2.1 (z n) (hz n)

/-- **The chart after the time `t` is a Borel function of the code and `t`.** -/
theorem exists_zipB : ∃ Z : Code × ℝ≥0 → BankMap, Measurable Z ∧ ∀ x ∈ goodC, Z x = bk ((dec x.1).zipChart x.2) := by
  have : Nonempty BankMap := ⟨bk id⟩
  refine N7_3Fin.exists_ext_on meas_goodC (f := fun x => bk ((dec x.1).zipChart x.2)) ?_
  exact evals_embedding.measurable_invFun.comp (Measurable.of_eval fun n => meas_zip_at (Subtype.coe_prop _))

end IGBlueprint.Lib.N11_4Rgd
