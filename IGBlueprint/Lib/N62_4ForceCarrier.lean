import IGBlueprint.Lib.N62_4NormReads
import IGBlueprint.Lib.N4_6Gen
import IGBlueprint.Lib.N42_1WordReads
import InteractingSLE.Spec.Sec7.PocketTraversalCoords

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N62_4
open N4_1 N4_6Gen N4_6 N42_1WordReads
open InteractingSLE InteractingSLE.MartChar.RealFlow

/-- The geometric force read for a padded vertex. -/
def forceRead (s : Side) (x : ℝ) (a : Stage) (t : ℝ≥0) : ℝ :=
  s.select (recordLeft x a.W t) (recordRight x a.W t)

theorem forceRead_continuous {a : Stage} (ha : a∈Gen) (s : Side) (x : ℝ) :
    Continuous (forceRead s x a) := by
  cases s
  · exact recordLeft_continuous ha.1.1.1 x
  · exact recordRight_continuous ha.1.1.1 x

/-- The total geometric force observation uses the continuous
regularization of the original driver, which agrees on the carrier. -/
def forceReadCode (s : Side) (x : ℝ) (a : Stage) (t : ℝ≥0) : ℝ :=
  s.select (recordLeft x (StageLaw.reg a.W) t) (recordRight x (StageLaw.reg a.W) t)

theorem forceReadCode_eq {a : Stage} (ha : a∈Gen) (s : Side) (x : ℝ) (t : ℝ≥0) :
    forceReadCode s x a t=forceRead s x a t := by
  simp only [forceReadCode,forceRead,StageLaw.reg_eq ha.1.1.1]

theorem measurable_forceReadCode (s : Side) (t : ℝ≥0) :
    Measurable fun p : ℝ × Stage => forceReadCode s p.1 p.2 t := by
  let P := ℝ × Stage
  let W (u : ℝ≥0) (p : P) := StageLaw.reg p.2.W u
  have hW (u : ℝ≥0) : Measurable (W u) :=
    (measurable_Wtime.comp (measurable_snd.prodMk (measurable_const (a:=u))))
  have hWc (p : P) : Continuous (W · p) := StageLaw.continuous_reg p.2.W
  let F := Filtration.const ℝ≥0 (inferInstance : MeasurableSpace P) le_rfl
  cases s
  · exact (Sec7.PocketTraversal.measurable_rightImg_realPath_of_measurable (𝓕:=F)
      (fun u=>(hW u).neg) (fun p=>(hWc p).neg) measurable_fst.neg t).neg
  · exact Sec7.PocketTraversal.measurable_rightImg_realPath_of_measurable (𝓕:=F)
      hW hWc measurable_fst t

/-- The countable measurable geometric force record on the continuous
generator, required only on infinite-life samples. -/
def forceCarrier : Set (Word × Stage) :=
  {p | p.2∈Gen ∧ (p.2.life=⊤ → ∀ s : Side,∀ i q : ℕ,i<(p.1.atSide s).length →
    p.2.V s i (tq q)=forceReadCode s ((p.1.atSide s).getD i (0,0)).1 p.2 (tq q))}

theorem measurableSet_forceCarrier : MeasurableSet forceCarrier := by
  classical
  let P := Word × Stage
  letI : Countable Side := Function.Injective.countable
    (f := fun s : Side=>match s with | .left=>false | .right=>true)
    (by intro s t h; cases s <;> cases t <;> simp_all)
  let R : Set P := {p | p.2.life=⊤ → ∀ s : Side,∀ i q : ℕ,i<(p.1.atSide s).length →
    p.2.V s i (tq q)=forceReadCode s ((p.1.atSide s).getD i (0,0)).1 p.2 (tq q)}
  have hR : MeasurableSet R := by
    have he : R= {p : P | p.2.life≠⊤} ∪ ⋂ s : Side,⋂ i : ℕ,⋂ q : ℕ,
      {p : P | ¬i<(p.1.atSide s).length ∨ p.2.V s i (tq q)=
        forceReadCode s ((p.1.atSide s).getD i (0,0)).1 p.2 (tq q)} := by
      ext p
      simp [R,imp_iff_not_or]
    rw [he]
    refine ((PathMeasurable.measurable_life.comp measurable_snd) (measurableSet_singleton ⊤)).compl.union ?_
    apply MeasurableSet.iInter
    intro s
    apply MeasurableSet.iInter
    intro i
    apply MeasurableSet.iInter
    intro q
    have hlen : Measurable fun p : P=>(p.1.atSide s).length := by
      cases s
      · exact measurable_lengths.fst.comp measurable_fst
      · exact measurable_lengths.snd.comp measurable_fst
    let read : P→ℝ × Stage := fun p=>(((p.1.atSide s).getD i (0,0)).1,p.2)
    have hread : Measurable read :=
      ((measurable_getD s i).fst.comp (measurable_fst : Measurable (Prod.fst : P→Word))).prodMk measurable_snd
    let Q : ℝ × Stage→ℝ := fun p=>forceReadCode s p.1 p.2 (tq q)
    have hQ : Measurable Q := measurable_forceReadCode s (tq q)
    let A : P→ℝ := fun p=>p.2.V s i (tq q)
    have hA : Measurable A := (N2_3.measurable_drive_V_at s i (tq q)).comp
      (N2_3.measurable_toDrive.comp measurable_snd)
    change MeasurableSet {p : P | ¬i<(p.1.atSide s).length ∨ A p=(Q∘read) p}
    exact (measurableSet_lt measurable_const hlen).compl.union
      (measurableSet_eq_fun hA (hQ.comp hread))
  exact (measurable_snd measurableSet_gen).inter hR

/-- On the infinite-life carrier all actual force coordinates equal their
geometric readings at every capacity clock. -/
theorem forceCarrier_reads {w : Word} {a : Stage} (h : (w,a)∈forceCarrier) (htop : a.life=⊤)
    (s : Side) (i : ℕ) (hi : i<(w.atSide s).length) :
    a.V s i=forceRead s ((w.atSide s).getD i (0,0)).1 a := by
  exact eq_of_dense (h.1.1.1.2.1 s i) (forceRead_continuous h.1 s _) (fun q=>(h.2 htop s i q hi).trans (forceReadCode_eq h.1 s _ _))

/-- The actual coupled law is carried by the geometric force test. -/
theorem ae_forceCarrier {k : ℝ} {w : Word} (hk : 0<k) (hw : w.ordered) :
    ∀ᵐ z ∂coupled k w,(w,z.1)∈forceCarrier := by
  obtain ⟨e,X,h,⟨-,⟨F,B,hC⟩,hfg⟩,hm,hmap⟩ := N4_1.coupled_spec hk hw
  rw [←hmap,ae_map_iff hm (measurableSet_forceCarrier.preimage (measurable_const.prodMk measurable_fst))]
  filter_upwards [hfg,hC.2.1.1.2.2.2.2] with ω hf hp
  have hreg : N2_3.Regular w (X ω) := ⟨hf.1,hf.2,hp.1,hp.2.1,hp.2.2.1⟩
  refine ⟨mem_gen_of_regular hreg,fun htop s i q hi=>?_⟩
  have hread := force_record_reads hp (t:=tq q) (by change (tq q:ℝ≥0∞)<(X ω).life; rw [show (X ω).life=⊤ from htop]; exact ENNReal.coe_lt_top)
  rw [forceReadCode_eq (mem_gen_of_regular hreg)]
  cases s
  · have hi' : i<w.left.length := hi
    simpa [forceRead,Side.select,Word.atSide,Drive.left,Word.xL,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi'] using hread.1 ⟨i,hi'⟩
  · have hi' : i<w.right.length := hi
    simpa [forceRead,Side.select,Word.atSide,Drive.right,Word.xR,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi'] using hread.2 ⟨i,hi'⟩

end IGBlueprint.Lib.N62_4
