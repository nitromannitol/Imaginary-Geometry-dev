import IGBlueprint.Lib.PrintedP16LimitStatements
import IGBlueprint.Lib.PrintedP16Exhaust
import IGBlueprint.Lib.PrintedP16Pull
import IGBlueprint.Lib.PrintedIV1_1UniqueLaw
import IGBlueprint.Lib.PrintedIV1_1UniqueSame
import IGBlueprint.Lib.N22_1FinCode
import IGBlueprint.Lib.N26_3FinStop

/-!
# The counterflow line up to the windows, with lifts that continue one another

At the exit from each window of an exhaustion, one number of turns makes the field given the
stopped line Gaussian.  The numbers of turns at two exits agree.  The line stopped at the earlier
exit is the image of the line stopped at the later one, so the earlier number serves in the later
coupling too, and in one coupling the lift is the same at all stops.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV.Limit

open IGBlueprint.PrintedIV.Exhaust IGBlueprint.PrintedIV.CounterExhaust
open IGBlueprint.Lib.N22_1 (liftRay)
open IGBlueprint.Lib.N22_1Fin (Adm)

variable {D : Window} {p : Seed} {m : ℂ → ℝ} {W : ℕ → Window} {K : Measure (MaxPair D)}

/-- The pair of the line up to the exit from the window `i` and the field. -/
def piece (i : ℕ) (x : MaxPair D) : ExitPair D := (x.1 i, x.2)

theorem measurable_piece' (i : ℕ) : Measurable (piece (D := D) i) := measurable_piece i

/-- The lift of the line at the exit from the window `i`, with the number of turns `N`. -/
def lifted (W : ℕ → Window) (N : ℕ → ExitPair D → ℤ) (i : ℕ) (x : MaxPair D) : PlaneRay :=
  liftRay ((x.1 i).noLift ((x.1 i).exitTime (W i))) (N i (piece i x))

/-- For a line stopped at the exit from a window, the exit from a smaller one is a stop. -/
theorem exit_stop {V O : Window} {J : Measure (ExitPair D)} [IsFiniteMeasure J]
    (h0 : (0 : ℂ) ∈ points V) (hVO : points V ⊆ points O) (hJ : ∀ᵐ x ∂J, Adm p O x.1) :
    RecordStop (J.map Prod.fst) PlaneRay.past fun e => e.exitTime V := by
  have h1 : ∀ᵐ x ∂J, x.1 ∈ IGBlueprint.Lib.N22_1Fin.Good := hJ.mono fun _ hx => hx.good
  refine IGBlueprint.Lib.N26_3Fin.recordStop_exit h0 ?_
  exact IGBlueprint.Lib.N22_1Fin.ae_map_fst h1 (hJ.mono fun _ hx =>
    ⟨IGBlueprint.Lib.N26_3Fin.starts_of_adm hx, hx.leaves_sub h0 hVO⟩)

theorem piece_adm (hK : PrintedMaximal p m W K) (i : ℕ) :
    ∀ᵐ x ∂K.map (piece i), Adm p (W i) x.1 := (hK.2.2 i).2.1

theorem piece_prob (hK : PrintedMaximal p m W K) (i : ℕ) :
    IsProbabilityMeasure (K.map (piece i)) := (hK.2.2 i).1.1

/-- At each exit a number of turns exists. -/
theorem exists_turns (hp : p.good) (hD : properData D m) (hW : Exhausts D W)
    (hK : PrintedMaximal p m W K) (i : ℕ) :
    ∃ N : ExitPair D → ℤ, LiftAt p m (K.map (piece i)) (fun e => e.exitTime (W i)) N := by
  have := hK.1
  have := piece_prob hK i
  exact lift_law p hp D m hD (W i) (hW.1 i).1 (K.map (piece i)) (hK.2.2 i) _
    (exit_stop (hW.1 i).1.1 subset_rfl (piece_adm hK i)) (ae_of_all _ fun _ => le_rfl)

theorem piece_restrict_aemeasurable (hK : PrintedMaximal p m W K) (j : ℕ) :
    AEMeasurable (exitRestrict (W j)) (K.map (piece (D := D) (j + 1))) :=
  IGBlueprint.Lib.N22_1Fin.aemeasurable_exitRestrict
    ((piece_adm hK (j + 1)).mono fun _ hx => hx.good) (W j)

/-- The coupling at an exit is the image of the coupling at the next one. -/
theorem map_piece_restrict (hK : PrintedMaximal p m W K) (j : ℕ) :
    (K.map (piece (j + 1))).map (exitRestrict (W j)) = K.map (piece (D := D) j) := by
  rw [(piece_restrict_aemeasurable hK j).map_map_of_aemeasurable
    (measurable_piece' (j + 1)).aemeasurable]
  refine Measure.map_congr ?_
  filter_upwards [hK.2.1] with x hc
  exact Prod.ext (hc j).2 rfl

/-- **The lifts at two exits in a row continue one another.** -/
theorem lifted_absolute (hp : p.good) (hD : properData D m) (hW : Exhausts D W)
    (hK : PrintedMaximal p m W K) {N : ℕ → ExitPair D → ℤ}
    (hN : ∀ i, LiftAt p m (K.map (piece i)) (fun e => e.exitTime (W i)) (N i)) (j : ℕ) :
    ∀ᵐ x ∂K, lifted W N j x = (lifted W N (j + 1) x).absolute ((x.1 j).exitTime (W j)) := by
  have := hK.1
  have := piece_prob hK (j + 1)
  have hA := piece_adm hK (j + 1)
  have h0 : (0 : ℂ) ∈ points (W j) := (hW.1 j).1.1
  have hsub : points (W j) ⊆ points (W (j + 1)) :=
    IGBlueprint.Lib.N22_1Fin.exhausts_mono hW (Nat.le_succ j)
  have h1 : LiftAt p m (K.map (piece (j + 1))) (fun e => e.exitTime (W j))
      (fun x => N j (exitRestrict (W j) x)) := by
    refine liftAt_pull p m (W j) h0 _ (piece_restrict_aemeasurable hK j)
      (hA.mono fun _ hx => ⟨hx.continuous_η, hx.tendsto⟩) (N j) ?_
    rw [map_piece_restrict hK j]
    exact hN j
  have h2 := Same.lift_same_of_law lift_law p hp D m hD (W (j + 1)) (hW.1 (j + 1)).1
    (K.map (piece (j + 1))) (hK.2.2 (j + 1)) (fun e => e.exitTime (W j))
    (exit_stop h0 hsub hA)
    (hA.mono fun _ hx => hx.le_exit h0 hsub) _ _ h1 (hN (j + 1))
  filter_upwards [ae_of_ae_map (measurable_piece' (j + 1)).aemeasurable h2, hK.2.1,
    maximal_adm hK] with x hx hc ha
  obtain ⟨e1, e2, -⟩ := read_earlier hW hc ha (i := j) (n := j + 1) (Nat.le_succ j)
  have hr : exitRestrict (W j) (piece (j + 1) x) = piece j x := Prod.ext (hc j).2 rfl
  have h3 : (x.1 (j + 1)).noLift ((x.1 j).exitTime (W j)) =
      (x.1 j).noLift ((x.1 j).exitTime (W j)) :=
    (noLift_absolute (x.1 (j + 1)) le_rfl).symm.trans
      (congrArg (fun a => PlaneRay.noLift a ((x.1 j).exitTime (W j))) e1.symm)
  have h4 : liftRay ((x.1 (j + 1)).noLift ((x.1 (j + 1)).exitTime (W j)))
        (N j (exitRestrict (W j) (piece (j + 1) x))) =
      (lifted W N (j + 1) x).absolute ((x.1 (j + 1)).exitTime (W j)) := hx
  rw [hr, ← e2, h3] at h4
  exact h4

/-- The law of the field given the line at the exit from the window `j`, read in the coupling of
the whole line. -/
theorem lifted_green [IsFiniteMeasure K] {N : ℕ → ExitPair D → ℤ} {j : ℕ}
    {M : ExitPair D → Fld D}
    (hF : AEMeasurable (fun y : ExitPair D => (y.1.exitTime (W j),
      liftRay (y.1.noLift (y.1.exitTime (W j))) (N j y))) (K.map (piece j)))
    (hG : GreenGiven (K.map (piece j)) (readSigma (K.map (piece j)) fun y : ExitPair D =>
        (y.1.exitTime (W j), liftRay (y.1.noLift (y.1.exitTime (W j))) (N j y)))
      Prod.snd M (fun y => points D \ y.1.trace (y.1.exitTime (W j)))) :
    GreenGiven K (readSigma K fun x => ((x.1 j).exitTime (W j), lifted W N j x)) Prod.snd
      (fun x => M (piece j x)) (fun x => points D \ (x.1 j).trace ((x.1 j).exitTime (W j))) := by
  have h0 := greenGiven_pull_ae (P := K) (ψ := piece j) (measurable_piece' j).aemeasurable hF
    measurable_snd hG
  exact h0

/-- The clauses at the exit from the window `j`, read in the coupling of the whole line. -/
theorem lifted_clauses (hD : properData D m) (hW : Exhausts D W) (hK : PrintedMaximal p m W K)
    {N : ℕ → ExitPair D → ℤ}
    (hN : ∀ i, LiftAt p m (K.map (piece i)) (fun e => e.exitTime (W i)) (N i)) (j : ℕ) :
    AEMeasurable (fun x => ((x.1 j).exitTime (W j), lifted W N j x)) K ∧
    ∃ M : MaxPair D → Fld D,
      (∀ᵐ x ∂K, (lifted W N j x).grounded p m ((x.1 j).exitTime (W j)) (M x) ∧
        CurveValues (lifted W N j x) p ((x.1 j).exitTime (W j)) (M x)) ∧
      GreenGiven K (readSigma K fun x => ((x.1 j).exitTime (W j), lifted W N j x)) Prod.snd M
        (fun x => points D \ (lifted W N j x).trace ((x.1 j).exitTime (W j))) := by
  have := hK.1
  obtain ⟨hF, M, hgr, hG⟩ := hN j
  have hpm := (measurable_piece' (D := D) j)
  refine ⟨hF.comp_measurable hpm, fun x => M (piece j x), ?_, ?_⟩
  · filter_upwards [ae_of_ae_map hpm.aemeasurable hgr, maximal_adm hK] with x h1 h2
    have h1' : (lifted W N j x).grounded p m ((x.1 j).exitTime (W j)) (M (piece j x)) := h1
    refine ⟨h1', ?_⟩
    have hg : (lifted W N j x).geometricTo ((x.1 j).exitTime (W j)) :=
      IGBlueprint.Lib.N22_1.liftRay_geometric
        (IGBlueprint.Lib.N26_1.geometricTo_noLift (h2 j).2.1.1) _
    have htr : (lifted W N j x).trace ((x.1 j).exitTime (W j)) ⊆ points D := by
      unfold lifted
      rw [trace_stop]
      exact (trace_sub_closure (h2 j) (hW.1 j).1.1 le_rfl).trans (hW.1 j).1.2.2.2
    exact curve_values_of_grounded p _ _ hg hD.1 htr m hD.2.2.2.2 _ h1'
  · have h2 : (fun x : MaxPair D =>
          points D \ (lifted W N j x).trace ((x.1 j).exitTime (W j))) =
        fun x => points D \ (x.1 j).trace ((x.1 j).exitTime (W j)) :=
      funext fun x => congrArg (fun T => points D \ T) (trace_stop _ _ _)
    rw [h2]
    exact lifted_green (W := W) (N := N) (j := j) (M := M) hF hG

/-- **Lifts of the counterflow line which continue one another exist.** -/
theorem counter_lift : CounterLiftStmt := by
  intro κ α β hκ ha U m z hG hU hc hm hz W hW J hJ
  have hp : (Seed.counter κ α β).good := counter_good hκ ha
  have hD : properData (around U z) (fun w => -m (w + z)) := properData_seen hG hU hc hm hz
  obtain ⟨-, -, hmax⟩ := hJ
  rw [counterSeen_eq] at hmax
  have hem : Measurable (seenEquiv U z) := (seenEquiv U z).measurable
  have hJp : IsProbabilityMeasure J :=
    (Measure.isProbabilityMeasure_map_iff hem.aemeasurable).1 hmax.1
  choose N hN using exists_turns hp hD hW hmax
  refine ⟨fun j x => lifted W N j (seenEquiv U z x), fun j => ?_⟩
  obtain ⟨hF, M, hgr, hGG⟩ := lifted_clauses hD hW hmax hN j
  have hgr' := ae_of_ae_map hem.aemeasurable hgr
  have hGG' := green_back J _ M _ hGG
  refine ⟨?_, hF.comp_measurable hem, fun x => M (seenEquiv U z x), hgr', hGG'⟩
  filter_upwards [ae_of_ae_map hem.aemeasurable (lifted_absolute hp hD hW hmax hN j)] with x hx
  exact ⟨⟨N j (piece j (seenEquiv U z x)), rfl⟩, hx⟩

end IGBlueprint.PrintedIV.Limit
