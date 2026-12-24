import IGBlueprint.Lib.N11_4SqeFam
import IGBlueprint.Lib.N11_4ShkCnd
import IGBlueprint.Lib.N11_4ScwAsm
import IGBlueprint.Lib.N11_4RfcExc

/-! # Node 11.4, `LawStep`: the strokes off the gates are a Borel set

`SQ Φ g`: the pairs of the curves of a state and a path which satisfies `Cnd` and misses the active gates (written with dense sequences, so that it is
Borel for every value of the curves). `sq_iff`: at a state it says what it should. `arrOf`: the section is an antichain as `Arr` asks. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N11_4Sqe
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sdm
open IGBlueprint.Lib.N11_4Scw
open IGBlueprint.Lib.N11_4Shk (Cnd Cvs meas_cnd cnd_unique)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

local notation "I" => unitInterval

variable {A : Scheme} {Φ : Strand A} {Dm : ℝ} {z : Pt} {N₀ : ℕ} {B₀ : ℝ} {N : ℕ} {B δ H : ℝ} {g : Fin 3 → Key × Key → ℂ → Sph}
  {E : Fin 3 → Pt → Comparison 1}

/-- The curves of a state. -/
def cvs (z : Pt) : Cvs := ((z.x, z.y), (z.u, z.m))

theorem keyC_cvs (z : Pt) : keyC Φ (cvs z) = key Φ z := rfl

/-- A dense sequence in the rectangle. -/
def rD : ℕ → rect := haveI : Nonempty rect := ⟨⟨rCenter, rCenter_rect⟩⟩; denseSeq rect

theorem rD_dense : DenseRange rD := haveI : Nonempty rect := ⟨⟨rCenter, rCenter_rect⟩⟩; denseRange_denseSeq _

theorem compact_long : IsCompact long := by
  have e : long = Icc (-4 : ℝ) 4 ×ℂ Icc (0 : ℝ) 1 := by
    ext p
    exact and_congr_left fun _ => abs_le
  rw [e]
  exact isCompact_Icc.reProdIm isCompact_Icc

variable (Φ) in
/-- The gate `j` is active, told by the curves. -/
def OnC (j : Fin 3) (c : Cvs) : Prop := j = 0 → Boxed Φ.i Φ.a Φ.u ∧ c.2.2 = Curve.const c.2.1.1.finish

variable (Φ g) in
/-- The path misses the gate `j`, if it is active. -/
def OffC (j : Fin 3) : Set (Cvs × Curve) :=
  {q | OnC Φ j q.1 → ∃ n : ℕ, ∀ a b : ℕ, 1 / ((n : ℝ) + 1) ≤ dist (q.2.rep (denseSeq I a)) (g j (keyC Φ q.1) (rD b))}

theorem meas_onC (j : Fin 3) : MeasurableSet {q : Cvs × Curve | OnC Φ j q.1} := by
  by_cases hj : j = 0
  · have e : {q : Cvs × Curve | OnC Φ j q.1} = {q | Boxed Φ.i Φ.a Φ.u ∧ q.1.2.2 = Curve.const q.1.2.1.1.finish} := by
      ext q; exact ⟨fun h => h hj, fun h _ => h⟩
    rw [e]
    refine (MeasurableSet.const _).inter ?_
    exact measurableSet_eq_fun measurable_fst.snd.snd (CurveMeas.measurable_const_curve.comp (N1_1.measurable_finish.comp measurable_fst.snd.fst.fst))
  · have e : {q : Cvs × Curve | OnC Φ j q.1} = univ := eq_univ_of_forall fun q h => absurd h hj
    rw [e]; exact MeasurableSet.univ

theorem meas_offC (mg : ∀ j, Measurable fun p : (Key × Key) × ℂ => g j p.1 p.2) (j : Fin 3) : MeasurableSet (OffC Φ g j) := by
  have hr : Measurable Curve.rep := CurveRepMeasurable.measurable_rep
  have e : OffC Φ g j = {q : Cvs × Curve | OnC Φ j q.1}ᶜ ∪ ⋃ n : ℕ, ⋂ a : ℕ, ⋂ b : ℕ,
      {q | 1 / ((n : ℝ) + 1) ≤ dist (q.2.rep (denseSeq I a)) (g j (keyC Φ q.1) (rD b))} := by
    ext q
    simp only [OffC, mem_ofPred_eq, mem_union, mem_compl_iff, mem_iUnion, mem_iInter]
    exact imp_iff_not_or
  rw [e]
  refine (meas_onC j).compl.union (MeasurableSet.iUnion fun n => MeasurableSet.iInter fun a => MeasurableSet.iInter fun b => ?_)
  refine measurableSet_le measurable_const (Measurable.dist ?_ ?_)
  · exact (continuous_eval_const (F := RawCurve) (denseSeq I a)).measurable.comp (hr.comp measurable_snd)
  · exact (mg j).comp (((meas_keyC Φ).comp measurable_fst).prodMk measurable_const)

variable (Φ g) in
/-- **The strokes off the gates.** -/
def SQ : Set (Cvs × Curve) := {q | Cnd Φ q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2 q.2} ∩ ⋂ j, OffC Φ g j

variable (Φ g) in
/-- The strokes off the gates at `c`. -/
def Qc (c : Cvs) : Set Curve := {σ | (c, σ) ∈ SQ Φ g}

theorem meas_sq (T : N11_4Sch.Site Φ Dm) (mg : ∀ j, Measurable fun p : (Key × Key) × ℂ => g j p.1 p.2) : MeasurableSet (SQ Φ g) :=
  (meas_cnd T).inter (MeasurableSet.iInter fun j => meas_offC mg j)

theorem anti_qc (c : Cvs) : Anti (Qc Φ g c) := by
  rintro x ⟨hx, -⟩ y ⟨hy, -⟩ ⟨t, ht, e⟩
  have h1 : y.part 0 1 = y := N1_1.part_zero_one y
  have h2 : t = 1 := by
    refine cnd_unique (Φ := Φ) (x := c.1.1) (y := c.1.2) (u := c.2.1) (m := c.2.2) (c := y) ht ⟨zero_le_one, le_rfl⟩ ?_ ?_
    · rw [e]; exact hx
    · rw [h1]; exact hy
  rw [← e, h2, h1]

/-- At a ready state the active gates are the gates which are active for the curves. -/
theorem onC_iff (hg : Gates Φ N₀ B₀ δ H g) (hz : Rdy Φ N₀ B₀ z) (j : Fin 3) : OnC Φ j (cvs z) ↔ Act j z := by
  refine ⟨fun h hj => ?_, fun h hj => ?_⟩
  · by_contra hf
    exact hg.moved z hz hf (h hj).1 (h hj).2
  · obtain ⟨h1, h2, -⟩ := hz.1.fresh (h hj)
    exact ⟨h1, h2⟩

/-- **The strokes off the gates at a ready state.** -/
theorem mem_qc (hg : Gates Φ N₀ B₀ δ H g) (hz : Rdy Φ N₀ B₀ z) (σ : Curve) :
    σ ∈ Qc Φ g (cvs z) ↔ Cnd Φ z.x z.y z.u z.m σ ∧ ∀ j, Act j z → Disjoint σ.trace (g j (key Φ z) '' long) := by
  refine and_congr Iff.rfl ?_
  rw [mem_iInter]
  refine forall_congr' fun j => ?_
  show (OnC Φ j (cvs z) → _) ↔ _
  rw [onC_iff hg hz j]
  refine forall_congr' fun hj => ?_
  exact (N11_4Rfc.miss_iff compact_long rect_sub_long long_rect (hg.fit z hz j hj).cuts.cont rD_dense σ).symm

/-- They are as the comparisons ask. -/
theorem arr_qc (T : N11_4Sch.Site Φ Dm) (hg : Gates Φ N₀ B₀ δ H g) (c : N11_4Scw.Chain Φ N₀ B₀ N B δ g E) (hz : Rdy Φ N₀ B₀ z) {j : Fin 3} (hj : Act j z) :
    Arr (E j z) (Qc Φ g (cvs z)) where
  meas := measurable_prodMk_left (meas_sq T hg.meas)
  anti := anti_qc _
  simple := fun σ hσ => hσ.1.simple
  off := fun σ hσ => by
    refine disjoint_iUnion_right.2 fun i => ?_
    have e : (E j z).before.place 0 '' withRails = g j (key Φ z) '' withRails := ((c.shut z hz j hj).place false).image_eq
    rw [Subsingleton.elim i 0, e]
    exact (((mem_qc hg hz σ).1 hσ).2 j hj).mono_right (image_mono withRails_sub_long)

end IGBlueprint.Lib.N11_4Sqe
