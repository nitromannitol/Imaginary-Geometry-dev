import IGBlueprint.Lib.N11_4RdlDefs
import IGBlueprint.Lib.S2_N11_4WalkRoot
import IGBlueprint.Lib.N12_1FinWk

/-! # Node 11.4, `LivePart`: the Borel set of the records

`meas_live`: the live walks are a Borel set (the redrawn law is a kernel on the usable shields, 7.4). `exists_V`: if a walk of the test
with the record of a live walk is live, the records of the live walks and those of the others are disjoint analytic sets, so a Borel set
separates them (Lusin). -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Rdl
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4ProtectedStroke IGBlueprint.Lib.N11_4Rdd2

/-- A condition on `x ∈ S` which is seen in `f x` is a Borel condition on `f x`. -/
theorem exists_sep {X Y : Type} [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y]
    {f : X → Y} (hf : Measurable f) {E S : Set X} (mE : MeasurableSet E) (mS : MeasurableSet S)
    (h : ∀ x ∈ S, ∀ x' ∈ E, f x = f x' → x ∈ E) :
    ∃ V : Set Y, MeasurableSet V ∧ (∀ x ∈ E, f x ∈ V) ∧ ∀ x ∈ S, f x ∈ V → x ∈ E := by
  letI := upgradeStandardBorel Y
  have a1 : AnalyticSet (f '' E) := mE.analyticSet_image hf
  have a2 : AnalyticSet (f '' (S \ E)) := (mS.diff mE).analyticSet_image hf
  obtain ⟨U, h1, h2, mU⟩ := a1.measurablySeparable a2 (by
    rw [disjoint_left]
    rintro _ ⟨x', hx', rfl⟩ ⟨x, hx, e⟩
    exact hx.2 (h x hx.1 x' hx' e))
  refine ⟨U, mU, fun x hx => h1 ⟨x, hx, rfl⟩, fun x hx hU => ?_⟩
  by_contra hn
  exact disjoint_left.1 h2 ⟨x, ⟨hx, hn⟩, rfl⟩ hU

variable {A : Scheme} {p : Profile} {k L D : ℝ}

theorem meas_live (hk : ordinary k) (hp : p.valid) (hA : ∀ e, (A e).valid p e L) (C : Copy A) :
    MeasurableSet (live C p k L D) := by
  obtain ⟨R, hR⟩ := N7_4Fin.rdk_two hk hp
  have mT : MeasurableSet (C.mTest L D true false) := measurableSet_mTest hA C true false
  have e : live C p k L D = C.wTest p L D ∩ {w | R (shields w) (C.mTest L D true false) = 0}ᶜ := by
    ext w
    refine and_congr_right fun hw => ?_
    obtain ⟨M, hM⟩ := N12_1Fin.usable_gp hw.1.1
    rw [hR.eq _ (N7_4Fin.gp_d2 hM)]
    rfl
  rw [e]
  exact (measurableSet_wTest hA C).inter
    (measurableSet_eq_fun ((R.measurable_coe mT).comp N9_4Fin.measurable_shields) measurable_const).compl

theorem exists_V (hk : ordinary k) (hp : p.valid) (hA : ∀ e, (A e).valid p e L) (C : Copy A)
    (h : liveS C p k L D ⊆ live C p k L D) :
    ∃ V : Set Walks, MeasurableSet V ∧ ∀ w ∈ C.wTest p L D, (w ∈ live C p k L D ↔ (recEnds C p L D w).1 ∈ V) := by
  have mf : Measurable fun w : Walks => (readRec (C.wCut p L D) w).1 :=
    measurable_fst.comp (measurable_readRec _ (wCut_closed hA C))
  have ef : ∀ w ∈ C.wTest p L D, (recEnds C p L D w).1 = (readRec (C.wCut p L D) w).1 :=
    fun w hw => congrArg Prod.fst (recEnds_read hw)
  obtain ⟨V, mV, h1, h2⟩ := exists_sep mf (meas_live (D := D) hk hp hA C) (measurableSet_wTest (D := D) hA C)
    fun w hw w' hw' e => h ⟨hw, w', hw', by rw [ef w' hw'.1, ef w hw]; exact e.symm⟩
  exact ⟨V, mV, fun w hw => ⟨fun hl => by rw [ef w hw]; exact h1 w hl, fun hV => h2 w hw (by rw [← ef w hw]; exact hV)⟩⟩

end IGBlueprint.Lib.N11_4Rdl
