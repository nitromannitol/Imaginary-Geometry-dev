import IGBlueprint.Lib.N78_BdsAsm
import IGBlueprint.Lib.N78_BdsFin
import IGBlueprint.Lib.N78_BdsLog

/-!
# 78.1: `boundary_steps` from its four parts

`stepped_of_parts`: one pair of lines. `boundary_steps_of`: the words of `Receivers.lean`, from `AuxReads`, `TailReads`, `TimesOnce`, `MidSeen`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Bds

open IGBlueprint IGBlueprint.E3 N78_Dec

theorem off_of {e : Exp} {m : Curve × Curve} (h : Fine e m) : Off m :=
  ⟨fun j _ ht => h.ne_pole j ht, fun j _ ht => h.ne_zero j ⟨ht.1, ht.2.le⟩⟩

theorem stepped_of_parts {p : PairParameters} {e : Exp} {x : DirectedPair} {γ : Ray × Ray} (hB : Base e x γ)
    (h1 : ∀ (j : Bool) (y : ℝ), Datum.edge e (two e x γ) y ∈ (aux e x γ j).trace \ {(aux e x γ j).finish} → Good e (two e x γ) y)
    (h2 : ∀ (j : Bool) (y : ℝ), Datum.edge e (two e x γ) y ∈ ((pr x j).part (arrive e x γ j) 1).trace \ {(aux e x γ j).finish} →
      Good e (two e x γ) y) (h3 : Once (two e x γ))
    (h4 : ∀ j, ∃ y ∈ Datum.receiverSet e (two e x γ) j, Datum.edge e (two e x γ) y =
      (Datum.lineOf (two e x γ) j).run (Datum.midTime e j)) : Stepped p e (two e x γ) := by
  have hF : Fine e (two e x γ) := fine_of_base (q := (x, γ)) hB
  exact stepped_of (off_of hF) (logs_of hF h4) h3 (side_reads hB h1 h2)

/-- **`boundary_steps`** from its four parts. -/
theorem boundary_steps_of (hA : AuxReads) (hT : TailReads) (hO : TimesOnce) (hM : MidSeen) (p : PairParameters) (P : Measure DirectedPair)
    (hp : p.good) (hP : OrderedResampling p P) (J : Measure DirectedPair) (hJ : J = P) (e : Exp) (S : Source p J e) :
    ∀ᵐ ω ∂ S.μ, Base e (S.X ω) (S.Γ ω) →
      Stepped p e (line e (S.X ω) (S.Γ ω) false, line e (S.X ω) (S.Γ ω) true) := by
  subst hJ
  filter_upwards [hA p J hp hP e S, hO p J hp hP e S] with ω h1 h3 hB
  exact stepped_of_parts hB (h1 hB) (hT e _ _ hB) (h3 hB) (hM e _ _ hB)

end IGBlueprint.Lib.N78_Bds
