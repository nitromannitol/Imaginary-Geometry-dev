import IGBlueprint.Lib.N4_6Gen
import IGBlueprint.Lib.N42_1WordReads

/-! A Borel test for the exact generated stage with all frozen,
correctly initialized indexed force coordinates. The word size is
allowed to vary. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1RegularWord

open N4_6 N4_6Gen N42_1WordReads

def initialized (w : Word) (a : Stage) : Prop :=
  ∀ s : Side,∀ i : ℕ,i<(w.atSide s).length→
    a.V s i 0=((w.atSide s).getD i (0,0)).1

def padded (w : Word) (a : Stage) : Prop :=
  ∀ s : Side,∀ i n : ℕ,(w.atSide s).length ≤ i →a.V s i (tq n)=0

def frozenRead (a : Stage) : Prop :=
  a.life=⊤ ∨ ∀ n : ℕ,
    a.W (tq n)=a.W (min (tq n) a.life.toNNReal) ∧
    ∀ s : Side,∀ i : ℕ,a.V s i (tq n)=a.V s i (min (tq n) a.life.toNNReal)

def regularCode (w : Word) (a : Stage) : Prop :=
  a∈Gen ∧ initialized w a ∧ padded w a ∧ frozenRead a

theorem measurableSet_regularCode : MeasurableSet {p : Word×Stage | regularCode p.1 p.2} := by
  let P := Word×Stage
  letI : Countable Side := Function.Injective.countable
    (f:=fun s : Side=>match s with | .left=>false | .right=>true)
    (by intro s t h;cases s <;> cases t <;> simp_all)
  have hLen (s : Side) : Measurable fun p : P=>(p.1.atSide s).length := by
    cases s
    · exact measurable_lengths.fst.comp measurable_fst
    · exact measurable_lengths.snd.comp measurable_fst
  have hV (s : Side) (i : ℕ) (t : ℝ≥0) : Measurable fun p : P=>p.2.V s i t :=
    (N2_3.measurable_drive_V_at s i t).comp (N2_3.measurable_toDrive.comp measurable_snd)
  have hW (t : ℝ≥0) : Measurable fun p : P=>p.2.W t :=
    (N4_1Stage.measurable_W_at t).comp measurable_snd
  have hLife : Measurable fun p : P=>p.2.life := PathMeasurable.measurable_life.comp measurable_snd
  have hInit : MeasurableSet {p : P | initialized p.1 p.2} := by
    simp only [initialized,imp_iff_not_or,setOf_forall,setOf_or]
    exact MeasurableSet.iInter fun s=>MeasurableSet.iInter fun i=>
      (measurableSet_lt measurable_const (hLen s)).compl.union
      (measurableSet_eq_fun (hV s i 0) ((measurable_getD s i).fst.comp measurable_fst))
  have hPad : MeasurableSet {p : P | padded p.1 p.2} := by
    simp only [padded,imp_iff_not_or,setOf_forall,setOf_or]
    exact MeasurableSet.iInter fun s=>MeasurableSet.iInter fun i=>MeasurableSet.iInter fun n=>
      (measurableSet_le (hLen s) measurable_const).compl.union (measurableSet_eq_fun (hV s i (tq n)) measurable_const)
  -- Variable-time readers use the continuous code. The carrier Gen
  -- makes its W,V values identical to the actual ones.
  let F : Set P := {p | p.2.life=⊤ ∨ ∀ n : ℕ,
    p.2.W (tq n)=StageLaw.reg p.2.W (min (tq n) p.2.life.toNNReal) ∧
      ∀ s : Side,∀ i : ℕ,p.2.V s i (tq n)=StageLaw.reg (p.2.V s i) (min (tq n) p.2.life.toNNReal)}
  have hF : MeasurableSet F := by
    simp only [F,setOf_or,setOf_forall,setOf_and]
    apply (hLife (measurableSet_singleton ⊤)).union
    apply MeasurableSet.iInter
    intro n
    let C : P→Stage×ℝ≥0 := fun p=>(p.2,min (tq n) p.2.life.toNNReal)
    have hC : Measurable C := measurable_snd.prodMk
      (measurable_const.min (ENNReal.measurable_toNNReal.comp hLife))
    exact (measurableSet_eq_fun (hW (tq n)) (measurable_Wtime.comp hC)).inter
      (MeasurableSet.iInter fun s=>MeasurableSet.iInter fun i=>
        measurableSet_eq_fun (hV s i (tq n)) ((measurable_Vtime s i).comp hC))
  have hEq : {p : P | regularCode p.1 p.2} =
      (({p : P | p.2∈Gen} ∩ {p : P | initialized p.1 p.2}) ∩ {p : P | padded p.1 p.2}) ∩ F := by
    ext p
    simp only [regularCode,F,frozenRead,mem_inter_iff,mem_setOf_eq]
    constructor
    · rintro ⟨hg,hi,hp,hf⟩
      have hv (s : Side) (i : ℕ) := StageLaw.reg_eq (hg.1.1.2.1 s i)
      exact ⟨⟨⟨hg,hi⟩,hp⟩,by simpa only [StageLaw.reg_eq hg.1.1.1,hv] using hf⟩
    · rintro ⟨⟨⟨hg,hi⟩,hp⟩,hf⟩
      have hv (s : Side) (i : ℕ) := StageLaw.reg_eq (hg.1.1.2.1 s i)
      exact ⟨hg,hi,hp,by simpa only [StageLaw.reg_eq hg.1.1.1,hv] using hf⟩
  rw [hEq]
  exact (((measurable_snd measurableSet_gen).inter hInit).inter hPad).inter hF

/-- Decode the exact regular stage from the countable test. -/
theorem regular_of_code {w : Word} {a : Stage} (h : regularCode w a) : N2_3.Regular w a := by
  obtain ⟨hg,hi,hp,hf⟩ := h
  have hW := hg.1.1.1
  have hV := hg.1.1.2.1
  refine ⟨⟨hW,hV,?_,?_⟩,generated_of_mem hg,hg.1.2.1,?_,?_⟩
  · intro s i hle
    exact eq_of_dense (hV s i) continuous_const (fun n=>hp s i n hle)
  · intro t ht
    have hfin : a.life≠⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top ht
    have htest := hf.resolve_left hfin
    have hWe : a.W=fun t=>a.W (min t a.life.toNNReal) :=
      eq_of_dense hW (hW.comp (continuous_id.min continuous_const)) (fun n=>(htest n).1)
    have hVe (s : Side) (i : ℕ) : a.V s i=fun t=>a.V s i (min t a.life.toNNReal) :=
      eq_of_dense (hV s i) ((hV s i).comp (continuous_id.min continuous_const)) (fun n=>(htest n).2 s i)
    have ht' : a.life.toNNReal≤t := by
      rw [←ENNReal.coe_le_coe,ENNReal.coe_toNNReal hfin]
      exact ht
    refine ⟨?_,fun s i=>?_⟩
    · have he := congrFun hWe t
      simpa [min_eq_right ht'] using he
    · have he := congrFun (hVe s i) t
      simpa [min_eq_right ht'] using he
  · intro i
    exact (hi .left i i.isLt).trans (by simp [Word.xL,Word.atSide,Side.select,List.getD_eq_getElem?_getD,i.isLt])
  · intro j
    exact (hi .right j j.isLt).trans (by simp [Word.xR,Word.atSide,Side.select,List.getD_eq_getElem?_getD,j.isLt])

theorem code_of_regular {w : Word} {a : Stage} (h : N2_3.Regular w a) : regularCode w a := by
  refine ⟨mem_gen_of_regular h,?_,?_,?_⟩
  · intro s i hi
    cases s
    · have he := h.2.2.2.1 ⟨i,hi⟩
      simpa [Drive.left,Word.xL,Word.atSide,Side.select,List.getD_eq_getElem?_getD,hi] using he
    · have he := h.2.2.2.2 ⟨i,hi⟩
      simpa [Drive.right,Word.xR,Word.atSide,Side.select,List.getD_eq_getElem?_getD,hi] using he
  · intro s i n hle
    rw [h.1.2.2.1 s i hle]
  · by_cases htop : a.life=⊤
    · exact Or.inl htop
    · apply Or.inr
      intro n
      by_cases hfreeze : a.life≤(tq n:ℝ≥0∞)
      · have hle : a.life.toNNReal≤tq n := by rw [←ENNReal.coe_le_coe,ENNReal.coe_toNNReal htop];exact hfreeze
        rw [min_eq_right hle]
        exact h.1.2.2.2 _ hfreeze
      · have hle : tq n≤a.life.toNNReal := by
          rw [←ENNReal.coe_le_coe,ENNReal.coe_toNNReal htop]
          exact (lt_of_not_ge hfreeze).le
        rw [min_eq_left hle]
        exact ⟨rfl,fun _ _=>rfl⟩

end IGBlueprint.Lib.N42_1RegularWord

#print axioms IGBlueprint.Lib.N42_1RegularWord.measurableSet_regularCode
#print axioms IGBlueprint.Lib.N42_1RegularWord.regular_of_code
#print axioms IGBlueprint.Lib.N42_1RegularWord.code_of_regular
