import IGBlueprint.Lib.N72_7FinFsiMis
import IGBlueprint.Lib.N72_5FinRst
import IGBlueprint.Lib.N72_5FinDefs

/-!
# Node 72.7, `Flo.Cut`: the missing contact as a test of the walks

`Kfd.Mt k`: the test "the last turn of the program, started at the tip, does not touch an open set of the line on which its reading is at least `avoid k`".
`mt_full`: almost surely every program passes it. So the bands of `N72_5Fin.pic_ae` may be taken with this fact.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Kfd

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N47_2Fin (inv_path tip_permits permits_mono fit_mono)
open IGBlueprint.Lib.N72_5Fin (WalkTests Full)
open IGBlueprint.Lib.N72_7Fin.Fot.Mis (Big run_miss)

/-- The missing contact of one turn started at the tip of `C`. -/
def Mss (k : ℝ) (b : Steps) (i : BoundaryTurn) (C : Outward) : Prop :=
  C.state.done = false → ∀ J : Set ℝ, IsOpen J → Big k b i.θ J → ∀ x : ℝ, x ≠ 0 →
    realPt x ∈ (Outward.result k (C.stepMean k) [i] C.state.h).state.past.trace → C.state.chart (realPt x) ∉ realPt '' J

/-- **The test.** -/
def Mt (k : ℝ) : WalkTests := fun b u => {h | ∀ (u' : BoundaryPlan) (i : BoundaryTurn), u = u' ++ [i] → u'.valid → Mss k b i (Outward.result k b u' h)}

theorem mss_ae {k : ℝ} (hk : flowing k) {b : Steps} {u : BoundaryPlan} {i : BoundaryTurn} (hb : b.valid) (hu : u.valid) (hv : (u ++ [i]).valid)
    (ha : b.permits k (u ++ [i])) : ∀ᵐ h ∂b.law, Mss k b i (Outward.result k b u h) := by
  have := prob_law hk hb
  have hau : b.permits k u := fun j hj => ha j (List.mem_append_left _ hj)
  have hvi : BoundaryPlan.valid [i] := ⟨by simp, fun j hj => hv.2.1 j (List.mem_append_right _ hj), fun j hj j' hj' =>
    hv.2.2 j (List.mem_append_right _ hj) j' (List.mem_append_right _ hj')⟩
  obtain ⟨T, m1, m2, e, Φ, γ, h0⟩ := inv_all hk hb hu hau (bound b u)
  have hI := h0.congr ((ae_path hk hb hu hau).mono fun h e => (result_eq hk hu.2.2 e).symm)
  have hS : ∀ᵐ h ∂b.law, St k b (u ++ [i]) (Outward.result k b u h) := by
    filter_upwards [ae_path hk hb hv ha] with h a1
    obtain ⟨n, hn⟩ := N47_2Fin.result_append (k := k) (b := b) (u := u) (v := [i]) h
    rw [← hn]; exact a1.st n
  have hG : ∀ᵐ h ∂b.law, (Outward.result k b u h).state.done = false → ((Outward.result k b u h).stepMean k).permits k [i] := by
    filter_upwards [hS] with h a1 hd j hj
    exact tip_permits hk.1 (a1.live hd).1 ha j (List.mem_append_right _ hj)
  filter_upwards [hS, inv_path hk hvi hI hG] with h a1 a2 hd J hJ hB x hx hm
  exact run_miss hk hb hJ hB (fit_mono (a1.live hd).1 fun j hj => List.mem_append_right _ hj) (a2 hd) _ x hx hm

/-- **Almost surely every program passes the test.** -/
theorem mt_full {k : ℝ} (hk : flowing k) : Full k (Mt k) := by
  intro b u hb hu ha
  by_cases h : ∃ (u' : BoundaryPlan) (i : BoundaryTurn), u = u' ++ [i] ∧ u'.valid
  · obtain ⟨u', i, rfl, hu'⟩ := h
    filter_upwards [mss_ae hk hb hu' hu ha] with g hg u'' i' e _
    obtain ⟨e1, e2⟩ := List.append_inj' e rfl
    obtain rfl := e1
    obtain rfl : i = i' := by simpa using e2
    exact hg
  · exact Eventually.of_forall fun g u' i e hu' => (h ⟨u', i, e, hu'⟩).elim

end IGBlueprint.Lib.N72_7Fin.Kfd
