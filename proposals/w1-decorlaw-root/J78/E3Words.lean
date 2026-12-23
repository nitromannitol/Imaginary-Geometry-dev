import J78.BlockQ2
import IGBlueprint.Lib.N1_1Join
import IGBlueprint.RayFamilies
import IGBlueprint.Lib.N11_1FinFinA
import IGBlueprint.Lib.N15_1Simple
import IGBlueprint.Lib.N78_1FinGeo
import IGBlueprint.Lib.N78_1FinRot
import IGBlueprint.Lib.N78_1FinWrd
import IGBlueprint.Lib.N78_TrlFin

/-! `experiments` of node 78.1 (lem:annobserver, IG.tex 35486-35720), parts E3-E6: the auxiliaries, the trial map, the open
statements and, without further gaps, `ExperimentsEndWell` (tasks/81.2/Root81_2.lean, ebb5942ff60c). By w1 over BlockQ2
(board2/x2/BlockQ2.lean, 9d92dccf5652).

Auxiliaries. Given both paths, the complement is a chain of lenses between neighbouring lines of the two colours. In the chart
`H` of a lens the residual field is the field with two constant boundary values, and the auxiliary of a colour is the flow ray
of that field from the seed, at the angle of its own colour (`RaySample`, `maximal`). Nothing is chosen path by path. They are
sampled independently given the paths, which is the law of two rays of the one residual field only because `Base` asks the two
lens types to differ (two distinct components). With both seeds in one lens the product would be false: the field on two
disjoint disks is correlated. E6 loses nothing, both lens types touch the region of 0.

Trial. `trialMap` is a definition: the observation joins each auxiliary to the tail of its path; the cut is at capacity
`u - cutLevel u D o`, a level read from the observation `o` alone (the stub of that capacity lies in a disk so small against
the region that the modulus exceeds `D`); a failed trial has modulus 0. The level must not look at the paths: "the first
level with a deep stub" would ask the longer stub to fail, which conditions the moving path beyond the stub of the cut and
makes the coupling clause false (IG.tex 35522: capacity cuts, or stopping cuts with the observation held). So the full law,
the success bit, deeper cuts and `EndsBeforePole` are consequences (proved below), not pieces.

E1 and E2. The assembly uses of them only the block Q words for a cut: `marked`, `separated`, `stubMark`, `crossing`,
`logCrossing` and the append identity (`cutProp`, `crossProp`). They are the tools for `Observed.cuts`. The crossing pieces
may touch the stub and each other (lem:singlestub: the CLOSED exterior; `AnnularCut.ordered` asks B in `closure I.strip`):
they do for small `d` (the second line bounces off the first) and for 8/3 < kappa < 4 (a line returns to its own stub). So no
statement here asks a crossing to avoid the stub or the other crossing.

Open pieces and suppliers.
* `geometry_ae`, `retained_measurable`: 77.2 (on main) and `OrderedResampling`. s1 (tasks/77.5/PairRoot).
* `ends_ae`: from `SingleTips`, `geometry_ae` and Lib/N78_Ends (proof of s1, tasks/78.1/EndsAe-s1.lean; not imported
  here: N78_Ends brings S77OrderedData, which repeats names of BlockQ2).
* H(u) = `SingleTips P u`: every piece takes it; the retained levels are `u + s`, `u + t`, the cuts are at `u - k`. Nothing
  here needs single tips at `u = 0`; that is supplied after 77.1, when `n78_1_at` at `u = 0` is `n78_1` by `zero_add`.
* `source_exists` (E3a): the flow rays exist and the lens data is measurable in the paths. 4.x, 22.x, 24.x.
  A member: the paths and two independent fields, each ray a measurable function of paths and field (24.x).
* `trial_measurable` (E3m): the trial is measurable in the source. The cut is unique: the map is normalised, the driver is
  the tip on the lift at which the first crossing lands in the lifted receiver (no normalisation to one turn: the offsets
  are read from the two lines, the winding of a crossing is not), the force is the last contact `O`. 43.5, 77.x.
* `observed_exists` (E4): the jumps, receivers and offsets as one measurable function of the outer paths; local observation
  for either held path; matched receivers. 26.2, 26.6, 29.5-29.8, 30.1, 37.3. A member of `δ`: the disk angles of the ends
  of the receiver arc on their lifts, the jumps of the outer datum read from the two lines, the offsets of the two lifts.
  `Observed.good` is `DecorGood`, which is what the cuts may use of `δ`; `Base` asks a free receiver arc so that it can hold.
  `Observed.cuts`: s1's E1 (Lib/N78_StubHull) gives the cut, s1's E2 (Lib/N78_CrossPath.crossing_of_lifts) the crossing from
  the two lifts; the lifts and their order are lem:singlestub and IG.tex 35760-35785.
* `rules` (E5): the two rules and the held-path kernels. 27.1, 27.3-27.5, 28.3, 4.1, 4.5, 4.6.
* `positive` (E6): positive success on every set of data. 27.1, 2.2, 2.3, 77.4, 77.5.

Ranges of kappa. kappa <= 2 and 2 < kappa <= 8/3: the lines are simple. 8/3 < kappa < 4: a whole line may touch itself; only
its lift in a lens or in the strip is simple. Nothing here asks a full path, a crossing piece in the plane or an observed path
to be simple; of the observed path only that the pole is met once (`Base`). A tip is visited twice with probability 0 at a
fixed capacity only: the cut asks `singleTip` at countably many.
Degenerate cases. No lens at a seed, no landing, no stub inside the region: the trial fails (modulus 0, `test = false`). Tip
on an old bank: excluded by `singleTip`. No lens: `auxLaw` is a Dirac mass, so the source still exists. Equal lens types: no
success. All open statements about samples are almost sure; `geometry_ae` too. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

/-! ### The list of experiments -/


namespace Exp


end Exp


/-! ### Auxiliaries -/
















/-! ### The simple end of an auxiliary -/








/-! ### The auxiliary of the trial

`OuterTrial.success` asks a simple curve from the seed of the observation to the receiver path. The ray need not be simple
near the seed, and the seed of the observation must not depend on the ray (`OuterTrial.gaussianAfter` conditions on the
observation). So the trial takes a curve made of segments with rational vertices from the seed, joined to the simple end
of the ray. -/




















/-! ### The observation -/




instance : CoeFun Decor (fun _ => Marking) := ⟨Decor.dec⟩



/-! ### The cut -/


instance : Nonempty AnnularCut :=
  ⟨⟨⟨(default, default), fun _ => (0, 0), [], fun _ => 0, fun _ => 0, fun _ => (0, 0)⟩, default, 0, 0, 0, 0⟩⟩








/-! ### The trial -/





/-! ### The source of one experiment -/


attribute [instance] Source.ms Source.sb Source.ne Source.fin

variable {p : PairParameters} {J : Measure DirectedPair} {e : Exp}




/-! ### The words of 81.2 (copied from tasks/81.2/Root81_2.lean) -/





/-! ### Open pieces -/




/-- E3a. The experiment can be sampled. A member: the paths and one uniform variable, the two rays a measurable
function of them with the laws `auxLaw` (the flow rays of 24.x in the two lens charts, independent). -/
theorem source_exists (p : PairParameters) (P J : Measure DirectedPair) (hp : p.good)
    (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (hJ : J = P) (e : Exp) : Nonempty (Source p J e) := by
  sorry


/-! ### The coupling clause of the two crossings (lem:annobserver (2)) -/






/-- The two events read on the law of the trial are null measurable. Proved from `trial_measurable` in
`board2/manw8/EndsBeforePole.lean` 71fe5d48d2c2 (`success_nullMeasurable`, `ends_nullMeasurable`), to be joined over the
real modules. -/
theorem trial_events (p : PairParameters) (P J : Measure DirectedPair) (hp : p.good)
    (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (hJ : J = P) (e : Exp) (S : Source p J e)
    (δ : Decor) (hδ : Observed p P u δ) (D : ℝ) :
    NullMeasurableSet {x : OuterTrial | x.success} (S.R δ u D) ∧
      NullMeasurableSet {x : OuterTrial | x.observation.paths.1.firstTime
          {(x.crossing.1.map (x.data.logPoint ∘ value)).finish} <
        x.observation.paths.1.firstTime {pole}} (onSuccess (S.R δ u D)) := by
  sorry

/-- E4. -/
theorem observed_exists (p : PairParameters) (P : Measure DirectedPair) (hp : p.good)
    (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) : ∃ δ, Observed p P u δ := by
  sorry

/-- E5. -/
theorem rules (p : PairParameters) (P J : Measure DirectedPair) (hp : p.good)
    (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (hJ : J = P) (δ : Decor) (hδ : Observed p P u δ)
    (e : Exp) (S : Source p J e) (D : ℝ) :
    let M := normalize (onSuccess (S.R δ u D))
    Conditional M (fun x => x.data) OuterTrial.crossing (fun I => I.twoRules p) ∧
    Conditional M (fun x => (x.data, x.full.1)) (fun x => x.crossing.2)
      (fun z N => ∃ A : Curve, logCrossing z.1 false z.2 A ∧ z.1.crossingKernel p A true N) ∧
    Conditional M (fun x => (x.data, x.full.2)) (fun x => x.crossing.1)
      (fun z N => ∃ A : Curve, logCrossing z.1 true z.2 A ∧ z.1.crossingKernel p A false N) := by
  sorry

/-- E6. Every set of retained data of positive mass is reached with success by some experiment. -/
theorem positive (p : PairParameters) (P : Measure DirectedPair) (hp : p.good)
    (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) :
    ∃ N : ℕ, ∀ s t : ℚ, s ≤ -(N : ℚ) → t ≤ -(N : ℚ) →
      ∀ B : Set (Curve × Curve × ℤ), MeasurableSet B →
        0 < (P.restrict {x | singleEnds x.1 (u + s) (u + t)}).map (fun x => retainedPair x.1 (u + s) (u + t)) B →
        ∃ e : Exp, ∀ S : Source p (P.restrict {x | singleEnds x.1 (u + s) (u + t)}) e,
          0 < S.μ {ω | Base e (S.X ω) (S.Γ ω) ∧ retainedPair (S.X ω).1 (u + s) (u + t) ∈ B} := by
  sorry

/-! ### Glue (proved) -/




/-! ### The trial map (proved) -/

section TrialFacts
variable (δ : Decor) (u D : ℝ) (x : DirectedPair) (γ : Ray × Ray)





end TrialFacts

/-! ### The node -/



#print axioms ends_ae
#print axioms n78_1_at
end IGBlueprint.E3

#print axioms IGBlueprint.E3.experimentsEndWell_of_pieces
#print axioms IGBlueprint.E3.trial_success_spec
#print axioms IGBlueprint.E3.Source.ofPairs
