import IGBlueprint.S25Germ
import IGBlueprint.Lib.N42_1ListCode
import IGBlueprint.Lib.N21_3Char

/-! The ordinary auxiliary experiment is on a proper disk. In that
case the all-disclosure report keeps the absolute stopped ray at
every positive request. This follows from the frozen Request.origin
definition and permits the actual individual record to be recovered
in every union-germ reading. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical

namespace IGBlueprint.Lib.N27_5ProperRecords

theorem proper_report_absolute {U : Window} (hU : U≠⊤) {n : ℕ}
    (z : Fin n→ℂ) (γ : Fin n→Ray) (l : RequestList n) :
    Request.report U z γ l .all =
      l.map (fun r=>(r.label,r.atCut,true,
        if r.atCut=.seed then default else r.atCut.sample (γ r.label))) := by
  have h0 (a : Ray) : a.addIndex 0=a := by
    funext j
    cases a j
    simp [Ray.addIndex,PlaneRay.addIndex]
  simp [Request.report,Request.origin,hU,Request.shows,h0]

theorem proper_entry_absolute {U : Window} (hU : U≠⊤) {n m : ℕ} [NeZero n]
    (z : Fin n→ℂ) (γ : Fin n→Ray) (s : Schedule n m) (i : Fin m) :
    (Schedule.record U z γ s .all).getD i default =
      ((s i).label,(s i).atCut,true,
        if (s i).atCut=.seed then default else (s i).atCut.sample (γ (s i).label)) := by
  rw [Schedule.record,proper_report_absolute hU,List.map_ofFn]
  simp [List.getD_eq_getElem?_getD,i.2]

/-- Any individual absolutely marked read which factors through the
actual all-disclosure report belongs to the completed union germ. -/
theorem readSigma_le_union_germ {Ω X Y : Type} [MeasurableSpace Ω]
    [MeasurableSpace X] [MeasurableSpace Y] (b : Background) (P : Measure Ω)
    (h : Ω→Fld b.U) (Z : Ω→Y) (A : Ω→Window) (R : Ω→X)
    (hR : Recovers P Z R) : readSigma P R≤germ b P h Z A := by
  obtain ⟨-,f,hf,he⟩ := hR
  unfold germ
  refine le_iInf fun n=>?_
  rw [←N21_1Pair.disk_readSigma_congr (U:=f ∘ Z) (V:=R) he]
  exact N21_3.readSigma_mono P (N21_3.observed_comp_le (hf.comp measurable_fst))

/-- In particular, the actual positive entry, with its label and
absolute stopped ray, is available in every completed grid read. -/
theorem entry_readSigma_le_union_germ {Ω : Type} [MeasurableSpace Ω]
    (b : Background) (hU : b.U≠⊤) (P : Measure Ω) {n m : ℕ} [NeZero n]
    (z : Fin n→ℂ) (γ : Ω→Fin n→Ray) (s : Ω→Schedule n m) (h : Ω→Fld b.U)
    (A : Ω→Window)
    (hZ : AEMeasurable (fun x=>Schedule.record b.U z (γ x) (s x) .all) P)
    (i : Fin m) :
    readSigma P (fun x=>((s x i).label,(s x i).atCut,true,
      if (s x i).atCut=.seed then default else (s x i).atCut.sample (γ x (s x i).label)))≤
    germ b P h (fun x=>Schedule.record b.U z (γ x) (s x) .all) A := by
  apply readSigma_le_union_germ
  exact ⟨hZ,fun l=>l.getD i default,N42_1ListCode.measurable_getD default i,
    ae_of_all _ fun x=>proper_entry_absolute hU z (γ x) (s x) i⟩

end IGBlueprint.Lib.N27_5ProperRecords

#print axioms IGBlueprint.Lib.N27_5ProperRecords.proper_report_absolute
#print axioms IGBlueprint.Lib.N27_5ProperRecords.proper_entry_absolute
#print axioms IGBlueprint.Lib.N27_5ProperRecords.entry_readSigma_le_union_germ
