import DepthLocalJ
import IGBlueprint.Lib.N78_1FinHdt
import IGBlueprint.Lib.N78_KerFin
import IGBlueprint.Lib.N78_1FinGeo
import IGBlueprint.S81EndsData
import IGBlueprint.S78AnnulusData
import IGBlueprint.S79GaussianData
import IGBlueprint.S80ClockData
import IGBlueprint.S80EntranceData
import IGBlueprint.S77OrderedData
import IGBlueprint.S77SupportData
import IGBlueprint.Lib.N1_1Join
import IGBlueprint.RayFamilies
import IGBlueprint.Lib.N11_1FinFinA
import IGBlueprint.Lib.N15_1Simple
import Mathlib.Probability.Kernel.Representation

section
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






/-! ### The coupling clause of the two crossings (lem:annobserver (2)) -/










/-! ### Glue (proved) -/




/-! ### The trial map (proved) -/

section TrialFacts
variable (δ : Decor) (u D : ℝ) (x : DirectedPair) (γ : Ray × Ray)





end TrialFacts

/-! ### The node -/



end IGBlueprint.E3
end

section
/-! Root of E5 (`IGBlueprint.E3.rules`) of node 78.1: three open pieces and, without further gaps, the statement of `rules`.

Over `PiecesE3` f9dd88be669d: the trial's field is sampled by `δ.field` from the source's uniform number, so `Observed`
no longer forces success to have mass 0 (tasks/78.1/MEMBER-Observed.md, paper). No statement here changed in text.
By w1.

* `held_rules` (deep): given the cut and ONE crossing, the other crossing has the law of `crossingKernel`. This is the end
  of the proof of lem:annobserver (IG.tex, "This proves both normalized conditional laws") with sec:twoannular:
  independent chordal flow lines in the chambers, the terminal chamber, the ordering and the first match. 27.1, 27.3-27.5,
  28.3, 4.1, 4.5, 4.6.
* `held_determines` (elementary): each crossing is a measurable function `h` of the cut and its full path (the lift of the
  cut piece which starts at the mark); the FIRST path is in turn a function `g` of the cut and its crossing (stub, crossing,
  tail of the outer line); the cut and the two crossings are a crossing. On success these are `OuterTrial.success`.
* `inner_independent`: the second path is NOT a function of the cut and its crossing: before the mark `O` it has chords
  inside the filled stub `K`. lem:singlestub: given the first path they are independent chords whose law depends only on the
  retained segment; lem:annobserver: "no successful observation enters an enclosed disk of K, so its independent q
  coordinate integrates to one". So holding the whole second path says no more about the first crossing.

The first clause of `rules` (the two rules given the data) is disintegration of `held_rules`: nothing is needed about
uniqueness of `crossingKernel`. The other two clauses are `held_rules` with the condition replaced, by `held_determines`
for the first path and by `inner_independent` for the second.
Statements are for the success law `M`; if success has mass 0 then `M = 0` and the pieces are empty. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

variable (p : PairParameters) (P J : Measure DirectedPair)





/-! ### Measure theory (proved) -/

section Glue

variable {Ω Z A B : Type} [MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace A] [MeasurableSpace B]





end Glue

/-! ### The statement of `rules` -/



end IGBlueprint.E3
end

section
/-! Root of E4 (`IGBlueprint.E3.observed_exists`) of node 78.1 in two open pieces. By w1.

* `decor_law` (w1): the decoration `δ` of the outer datum: measurable, `DecorGood` and matched on `Base`, and the local
  observation. A member: receiver ends = disk angles of the ends of the receiver arc on the side of the line's colour,
  jumps of the outer datum read from the two lines, offsets fixed by the heights; `δ.field` = the field sampler (the GFF of
  the cut region with the boundary values of the two paths, a measurable function of the cut, the paths and one number). 26.2, 26.6, 29.5-29.8, 30.1, 37.3.
* `cuts` (s1): for EVERY such `δ` the cuts. E1, E2, lem:singlestub. Only `DecorGood` is used: adding a multiple of `r` to
  the jumps and a turn to the offsets keeps the heights, and the cut follows by moving the driver a turn. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

variable (p : PairParameters) (P : Measure DirectedPair)






end IGBlueprint.E3
end

section
/-! Root of `stub_split` (the geometry under `inner_law_at`, node 78.1). By w1.

Three open pieces, at the cut of depth `n` (time `u - n`):
* `stubOuter_aemeasurable`: the retained segment and the second path from the access on are a measurable datum;
* `stub_lenses` (geometry of lem:singlestub, IG.tex l.34576): the complement of the first path falls into lenses; those
  enclosed by the filled stub carry the chords, the others the outer part;
* `depth_local` (lem:annobserver, l.35486): the trial at depth `n` does not see the enclosed chords.
Proved on them: `single_stub` (lem:singlestub, the independence, from the lenses of `OrderedResampling`) and
`stub_split`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

variable (p : PairParameters) (P J : Measure DirectedPair)








/-! ### The independence (proved) -/





end IGBlueprint.E3
end

section
/-! Root of `inner_independent` (E5c of node 78.1): one open piece, in the direction in which the Markov property
delivers it, and the reversal without further gaps. By w1.

`inner_law_at` is proved from `split_given` and `stub_split` (E5Stub.lean, which has the open geometric pieces).

* `inner_law` (deep): given the cut and BOTH crossings, the law of the full second path does not depend on the first
  crossing. lem:singlestub: given the first path, the chords of the second one inside the filled stub are independent and
  their law depends only on the retained segment; lem:annobserver: "no successful observation enters an enclosed disk of
  K". Conditional independence is symmetric, which gives the statement of `inner_independent`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

variable (p : PairParameters) (P J : Measure DirectedPair)

/-- Kernels found separately on countably many events of the condition glue to one. -/
theorem given_glue {Ω X Y Z : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (M : Measure Ω) (F : Ω → X) (G : Ω → Y) (g : X → Z) (hF : Measurable F) (hG : Measurable G) (hg : Measurable g)
    (S : ℕ → Set Z) (hS : ∀ n, MeasurableSet (S n)) (hd : Pairwise (Function.onFun Disjoint S))
    (hc : ∀ᵐ x ∂ M, ∃ n, g (F x) ∈ S n) (κ : ℕ → Kernel Z Y) [∀ n, IsMarkovKernel (κ n)]
    (h : ∀ n, Given (M.restrict ((fun x => g (F x)) ⁻¹' S n)) F G (fun z => κ n (g z))) :
    ∃ K : Kernel Z Y, IsMarkovKernel K ∧ Given M F G (fun z => K (g z)) := by
  classical
  have hex : ∀ z : Z, ∃ n : ℕ, z ∈ S n ∨ ∀ m, z ∉ S m := fun z => by
    by_cases hz : ∃ n, z ∈ S n
    · exact hz.imp fun n hn => Or.inl hn
    · exact ⟨0, Or.inr (not_exists.1 hz)⟩
  have hN : Measurable fun z => Nat.find (hex z) := by
    refine measurable_find hex fun n => ?_
    have e : {z : Z | z ∈ S n ∨ ∀ m, z ∉ S m} = S n ∪ ⋂ m, (S m)ᶜ := by
      ext z; simp
    rw [e]
    exact (hS n).union (MeasurableSet.iInter fun m => (hS m).compl)
  have hNS : ∀ z n, z ∈ S n → Nat.find (hex z) = n := by
    intro z n hz
    rcases Nat.find_spec (hex z) with h1 | h1
    · by_contra hne
      exact Set.disjoint_left.1 (hd hne) h1 hz
    · exact absurd hz (h1 n)
  have hκm : Measurable fun q : ℕ × Z => κ q.1 q.2 :=
    measurable_from_prod_countable_right fun n => (κ n).measurable
  let K : Kernel Z Y := ⟨fun z => κ (Nat.find (hex z)) z, hκm.comp (hN.prodMk measurable_id)⟩
  have hK : IsMarkovKernel K :=
    ⟨fun z => show IsProbabilityMeasure (κ (Nat.find (hex z)) z) from inferInstance⟩
  refine ⟨K, hK, hF.aemeasurable, hG.aemeasurable, (K.measurable.comp hg).aemeasurable,
    Filter.Eventually.of_forall fun x => hK.isProbabilityMeasure _, fun A B hA hB => ?_⟩
  have hgF : Measurable fun x => g (F x) := hg.comp hF
  set ν : ℕ → Measure Ω := fun n => M.restrict ((fun x => g (F x)) ⁻¹' S n) with hν
  have hM : M = Measure.sum ν := by
    have hU : M.restrict (⋃ n, (fun x => g (F x)) ⁻¹' S n) = M :=
      Measure.restrict_eq_self_of_ae_mem (hc.mono fun x hx => mem_iUnion.2 hx)
    conv_lhs => rw [← hU]
    exact Measure.restrict_iUnion (fun i j hij => (hd hij).preimage _) fun n => hgF (hS n)
  have hE : MeasurableSet {x | F x ∈ A ∧ G x ∈ B} := (hF hA).inter (hG hB)
  have h1 : ∀ n, ν n {x | F x ∈ A ∧ G x ∈ B} = ∫⁻ x in F ⁻¹' A, K (g (F x)) B ∂ν n := by
    intro n
    refine ((h n).2.2.2.2 A B hA hB).trans (lintegral_congr_ae (ae_restrict_of_ae ?_))
    refine (ae_restrict_mem (hgF (hS n))).mono fun x hx => ?_
    show κ n (g (F x)) B = κ (Nat.find (hex (g (F x)))) (g (F x)) B
    rw [hNS _ n hx]
  calc M {x | F x ∈ A ∧ G x ∈ B}
      = Measure.sum ν {x | F x ∈ A ∧ G x ∈ B} := by rw [← hM]
    _ = ∑' n, ν n {x | F x ∈ A ∧ G x ∈ B} := Measure.sum_apply _ hE
    _ = ∑' n, ∫⁻ x in F ⁻¹' A, K (g (F x)) B ∂ν n := tsum_congr h1
    _ = ∫⁻ x, K (g (F x)) B ∂ Measure.sum fun n => (ν n).restrict (F ⁻¹' A) :=
        (lintegral_sum_measure _ _).symm
    _ = ∫⁻ x in F ⁻¹' A, K (g (F x)) B ∂ M := by rw [← Measure.restrict_sum _ (hF hA), ← hM]

/-- On success the retained time of the cut is one of the times `-n`. -/
theorem data_time_ae (δ : Decor) (u : ℝ) (e : Exp) (S : Source p J e) (D : ℝ) (hT : AEMeasurable (S.trial δ u D) S.μ) :
    ∀ᵐ x ∂normalize (onSuccess (S.R δ u D)), ∃ n : ℕ, x.data.time = u - (n : ℝ) := by
  classical
  have hd : Measurable fun x : OuterTrial => x.data :=
    (measurable_fst.comp measurable_snd).comp (comap_measurable _)
  have ht : Measurable fun I : AnnularCut => I.time :=
    (measurable_fst.comp (measurable_snd.comp measurable_snd)).comp (comap_measurable _)
  have htest : Measurable fun x : OuterTrial => x.test :=
    (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
      (measurable_snd.comp (measurable_snd.comp measurable_snd))))).comp (comap_measurable _)
  have hm : MeasurableSet {x : OuterTrial | ∃ n : ℕ, x.data.time = u - (n : ℝ)} := by
    have e : {x : OuterTrial | ∃ n : ℕ, x.data.time = u - (n : ℝ)} = ⋃ n : ℕ, {x | x.data.time = u - (n : ℝ)} := by
      ext x; simp
    rw [e]
    exact MeasurableSet.iUnion fun n => measurableSet_eq_fun (ht.comp hd) measurable_const
  refine Measure.ae_smul_measure ?_ _
  unfold onSuccess Source.R
  rw [ae_restrict_iff' (s := {x : OuterTrial | x.test = true}) (htest (measurableSet_singleton true))]
  have hm' : MeasurableSet {x : OuterTrial | x.test = true → ∃ n : ℕ, x.data.time = u - (n : ℝ)} :=
    MeasurableSet.imp (htest (measurableSet_singleton true)) hm
  change ∀ᵐ x ∂ S.μ.map (S.trial δ u D), x.test = true → ∃ n : ℕ, x.data.time = u - (n : ℝ)
  rw [ae_map_iff hT hm']
  refine Filter.Eventually.of_forall fun ω => ?_
  unfold Source.trial trialMap
  split
  · rename_i h
    intro _
    obtain ⟨-, ⟨-, -, ⟨I, hI⟩, -, -⟩, -⟩ := h.2
    exact ⟨_, (Classical.epsilon_spec ⟨I, hI⟩ : cutProp _ _ _ _).2.2.1⟩
  · intro hb
    exact absurd hb (by simp [badTrial])

/-- The measure theory of `inner_law_at`: `G` (the second path) sees `F` only through `K`, the event `V` and the
variable `Z` see the sample only through `F`; then given them `G` still has the law `K`. -/
theorem split_given {Ω X Y Z W : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] (μ : Measure Ω) (P : Measure X) [SFinite P] (X₀ : Ω → X) (hX : AEMeasurable X₀ μ)
    (Z₀ : Ω → Z) (V : Set Ω) (F : X → Y) (hF : Measurable F) (G : X → W) (hG : Measurable G) (β : Kernel Y Z)
    (K : Kernel Y W) (hci : Given P F G (fun y => K y))
    (hloc : ∀ (A : Set X) (C : Set Z), MeasurableSet A → MeasurableSet C →
      μ (V ∩ Z₀ ⁻¹' C ∩ X₀ ⁻¹' A) = ∫⁻ x in A, β (F x) C ∂ P)
    (A : Set Z) (B : Set W) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ∫⁻ ω in V ∩ Z₀ ⁻¹' A, K (F (X₀ ω)) B ∂μ = μ (V ∩ Z₀ ⁻¹' A ∩ {ω | G (X₀ ω) ∈ B}) := by
  have hβ : Measurable fun x => β (F x) A := (β.measurable_coe hA).comp hF
  have hK : Measurable fun x => K (F x) B := (K.measurable_coe hB).comp hF
  set R := V ∩ Z₀ ⁻¹' A with hR
  have hXR : AEMeasurable X₀ (μ.restrict R) := hX.restrict
  have key (g : X → ℝ≥0∞) (hg : Measurable g) : ∫⁻ ω in R, g (X₀ ω) ∂μ = ∫⁻ x, β (F x) A * g x ∂ P := by
    have e : (μ.restrict R).map X₀ = P.withDensity fun x => β (F x) A := by
      ext C hC
      rw [Measure.map_apply_of_aemeasurable hXR hC,
        Measure.restrict_apply₀ (hXR.nullMeasurableSet_preimage hC), withDensity_apply _ hC, ← hloc C A hC hA,
        inter_comm]
    rw [← lintegral_map' hg.aemeasurable hXR, e, lintegral_withDensity_eq_lintegral_mul _ hβ hg]
    rfl
  have hGB : MeasurableSet (G ⁻¹' B) := hG hB
  have hind : Measurable ((G ⁻¹' B).indicator (1 : X → ℝ≥0∞)) := measurable_one.indicator hGB
  have right : μ (R ∩ {ω | G (X₀ ω) ∈ B}) = ∫⁻ x, β (F x) A * (G ⁻¹' B).indicator 1 x ∂ P := by
    rw [← key _ hind, ← lintegral_map' hind.aemeasurable hXR, lintegral_indicator_one hGB,
      Measure.map_apply_of_aemeasurable hXR hGB,
      Measure.restrict_apply₀ (hXR.nullMeasurableSet_preimage hGB), inter_comm]
    rfl
  have e : (P.restrict (G ⁻¹' B)).map F = (P.withDensity fun x => K (F x) B).map F := by
    ext C hC
    rw [Measure.map_apply hF hC, Measure.map_apply hF hC, Measure.restrict_apply (hF hC),
      withDensity_apply _ (hF hC)]
    exact hci.2.2.2.2 C B hC hB
  have h := congrArg (fun m : Measure Y => ∫⁻ y, β y A ∂m) e
  rw [lintegral_map (β.measurable_coe hA) hF, lintegral_map (β.measurable_coe hA) hF,
    lintegral_withDensity_eq_lintegral_mul _ hK hβ, ← lintegral_indicator hGB] at h
  rw [key _ hK, right]
  calc ∫⁻ x, β (F x) A * K (F x) B ∂ P = ∫⁻ x, ((fun x => K (F x) B) * fun x => β (F x) A) x ∂ P :=
        lintegral_congr fun x => mul_comm _ _
    _ = ∫⁻ x, (G ⁻¹' B).indicator (fun x => β (F x) A) x ∂ P := h.symm
    _ = ∫⁻ x, β (F x) A * (G ⁻¹' B).indicator 1 x ∂ P := by
        refine lintegral_congr fun x => ?_
        by_cases hx : x ∈ G ⁻¹' B <;> simp [hx]

/-- The deep part, at one fixed depth `n` of the cut: from `stub_split`. -/
theorem inner_law_at_of_good (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (hJ : J = P) (δ : Decor)
    (hδm : ∀ e, Measurable (δ e)) (hδf : Measurable δ.field) (hg : GoodOn p P δ) (e : Exp) (S : Source p J e) (D : ℝ) (n : ℕ) :
    ∃ κ : Kernel (AnnularCut × Curve) Curve, IsMarkovKernel κ ∧
      Given ((normalize (onSuccess (S.R δ u D))).restrict {x | x.data.time = u - (n : ℝ)}) (fun x => (x.data, x.crossing.1, x.crossing.2)) (fun x => x.full.2)
        (fun z => κ (z.1, z.2.2)) := by
  have : IsProbabilityMeasure P := hP.1
  obtain ⟨Y, _, φ, ψ, K, β, hφ, hψ, hK, hci, hloc, hext⟩ := stub_split_of_good p P J hp hP u hu hJ δ hδm hδf hg e S D n
  have hd : Measurable fun x : OuterTrial => x.data :=
    (measurable_fst.comp measurable_snd).comp (comap_measurable _)
  have hc : Measurable fun x : OuterTrial => x.crossing :=
    (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))).comp (comap_measurable _)
  have hf : Measurable fun x : OuterTrial => x.full :=
    (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp
      (measurable_snd.comp measurable_snd)))).comp (comap_measurable _)
  have ht : Measurable fun I : AnnularCut => I.time :=
    (measurable_fst.comp (measurable_snd.comp measurable_snd)).comp (comap_measurable _)
  have htest : Measurable fun x : OuterTrial => x.test :=
    (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
      (measurable_snd.comp (measurable_snd.comp measurable_snd))))).comp (comap_measurable _)
  set Zf : OuterTrial → AnnularCut × Curve × Curve := fun x => (x.data, x.crossing.1, x.crossing.2) with hZf
  have hZ : Measurable Zf := hd.prodMk (hc.fst.prodMk hc.snd)
  set V0 : Set OuterTrial := {x | x.test = true ∧ x.data.time = u - (n : ℝ)} with hV0
  have htm : MeasurableSet {x : OuterTrial | x.data.time = u - (n : ℝ)} :=
    measurableSet_eq_fun (ht.comp hd) measurable_const
  have htestm : MeasurableSet {x : OuterTrial | x.test = true} := htest (measurableSet_singleton true)
  have hV0m : MeasurableSet V0 := htestm.inter htm
  have hT : AEMeasurable (S.trial δ u D) S.μ :=
    trial_measurable p P J hp hP u hu hJ e S δ hδm hδf D
  set T := hT.mk _ with hTdef
  have hTm : Measurable T := hT.measurable_mk
  have hTe : ∀ᵐ ω ∂ S.μ, S.trial δ u D ω = T ω := hT.ae_eq_mk
  set F : DirectedPair → Curve × Y := fun x => (x.1, φ x) with hF
  have hFm : Measurable F := measurable_fst.prodMk hφ
  set K2 : Kernel (Curve × Y) Curve := K.comap Prod.snd measurable_snd with hK2
  have hKm : Measurable fun z : AnnularCut × Curve × Curve => (K.comap ψ hψ) (z.1, z.2.2) :=
    (K.comap ψ hψ).measurable.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have hlocT (A : Set DirectedPair) (C : Set (AnnularCut × Curve × Curve)) (hA : MeasurableSet A)
      (hC : MeasurableSet C) :
      S.μ (T ⁻¹' V0 ∩ (Zf ∘ T) ⁻¹' C ∩ S.X ⁻¹' A) = ∫⁻ x in A, β (F x) C ∂ P := by
    refine (measure_congr ?_).trans (hloc A C hA hC)
    filter_upwards [hTe] with ω hω
    refine propext ?_
    show ((T ω ∈ V0 ∧ Zf (T ω) ∈ C) ∧ S.X ω ∈ A) ↔ _
    rw [← hω]
    exact and_assoc
  have hN : (S.R δ u D).restrict V0 = (S.μ.restrict (T ⁻¹' V0)).map T := by
    rw [← Measure.restrict_map hTm hV0m]
    unfold Source.R
    rw [Measure.map_congr hT.ae_eq_mk]
  have eq (A : Set (AnnularCut × Curve × Curve)) (B : Set Curve) (hA : MeasurableSet A) (hB : MeasurableSet B) :
      ∫⁻ x in Zf ⁻¹' A, (K.comap ψ hψ) (x.data, x.crossing.2) B ∂(S.R δ u D).restrict V0
        = (S.R δ u D).restrict V0 {x | Zf x ∈ A ∧ x.full.2 ∈ B} := by
    have hm2 : MeasurableSet {x : OuterTrial | Zf x ∈ A ∧ x.full.2 ∈ B} := (hZ hA).inter (hf.snd hB)
    have hker : Measurable fun x : OuterTrial => (K.comap ψ hψ) (x.data, x.crossing.2) B :=
      ((K.comap ψ hψ).measurable_coe hB).comp (hd.prodMk hc.snd)
    have hR : T ⁻¹' (Zf ⁻¹' A) ∩ T ⁻¹' V0 = T ⁻¹' V0 ∩ (Zf ∘ T) ⁻¹' A := by
      rw [inter_comm]; rfl
    rw [hN, setLIntegral_map (hZ hA) hker hTm, Measure.map_apply hTm hm2,
      Measure.restrict_restrict (hTm (hZ hA)), Measure.restrict_apply (hTm hm2), hR]
    have h := split_given S.μ P S.X S.hX (Zf ∘ T) (T ⁻¹' V0) F hFm Prod.snd measurable_snd β K2
      (show Given P F Prod.snd (fun y => K2 y) from
        ⟨hFm.aemeasurable, measurable_snd.aemeasurable, K2.measurable.aemeasurable,
          Eventually.of_forall fun y => (inferInstance : IsProbabilityMeasure (K y.2)), hci.2.2.2.2⟩)
      hlocT A B hA hB
    have hXP : ∀ᵐ ω ∂ S.μ, (T ω ∈ V0 → φ (S.X ω) = ψ ((T ω).data, (T ω).crossing.2)) ∧ (T ω).full = S.X ω := by
      filter_upwards [hTe, hext] with ω hω hx
      rw [← hω]
      exact ⟨fun hv => hx hv.1 hv.2, trial_full _ _ _ _ _ _⟩
    have left : ∫⁻ ω in T ⁻¹' V0 ∩ (Zf ∘ T) ⁻¹' A, (K.comap ψ hψ) ((T ω).data, (T ω).crossing.2) B ∂ S.μ
        = ∫⁻ ω in T ⁻¹' V0 ∩ (Zf ∘ T) ⁻¹' A, K2 (F (S.X ω)) B ∂ S.μ := by
      refine lintegral_congr_ae ?_
      refine (ae_restrict_iff' ((hTm hV0m).inter (hTm (hZ hA)))).2 ?_
      filter_upwards [hXP] with ω hω hmem
      show K (ψ ((T ω).data, (T ω).crossing.2)) B = K (φ (S.X ω)) B
      rw [hω.1 hmem.1]
    have right : S.μ (T ⁻¹' {x | Zf x ∈ A ∧ x.full.2 ∈ B} ∩ T ⁻¹' V0)
        = S.μ (T ⁻¹' V0 ∩ (Zf ∘ T) ⁻¹' A ∩ {ω | Prod.snd (S.X ω) ∈ B}) := by
      refine measure_congr ?_
      filter_upwards [hXP] with ω hω
      refine propext ?_
      show ((Zf (T ω) ∈ A ∧ (T ω).full.2 ∈ B) ∧ T ω ∈ V0) ↔ ((T ω ∈ V0 ∧ Zf (T ω) ∈ A) ∧ (S.X ω).2 ∈ B)
      rw [hω.2]
      tauto
    rw [left, right]
    exact h
  have hGivenN : Given ((S.R δ u D).restrict V0) Zf (fun x => x.full.2)
      (fun z => (K.comap ψ hψ) (z.1, z.2.2)) :=
    ⟨hZ.aemeasurable, hf.snd.aemeasurable, hKm.aemeasurable,
      Eventually.of_forall fun z => (inferInstance : IsProbabilityMeasure (K (ψ (z.1, z.2.2)))),
      fun A B hA hB => (eq A B hA hB).symm⟩
  have hsmul (c : ℝ≥0∞) : Given (c • (S.R δ u D).restrict V0) Zf (fun x => x.full.2)
      (fun z => (K.comap ψ hψ) (z.1, z.2.2)) := by
    refine ⟨hZ.aemeasurable, hf.snd.aemeasurable, hKm.aemeasurable,
      Eventually.of_forall fun z => (inferInstance : IsProbabilityMeasure (K (ψ (z.1, z.2.2)))),
      fun A B hA hB => ?_⟩
    rw [Measure.restrict_smul, lintegral_smul_measure, Measure.smul_apply, hGivenN.2.2.2.2 A B hA hB]
  have hM : (normalize (onSuccess (S.R δ u D))).restrict {x | x.data.time = u - (n : ℝ)}
      = ((onSuccess (S.R δ u D)) univ)⁻¹ • (S.R δ u D).restrict V0 := by
    unfold normalize onSuccess
    rw [Measure.restrict_smul, Measure.restrict_restrict htm, inter_comm]
    rfl
  refine ⟨K.comap ψ hψ, inferInstance, ?_⟩
  rw [hM]
  exact hsmul _

/-- `inner_law_at_of_good` with `Observed`, as E5 calls it. -/
theorem inner_law_at (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (hJ : J = P) (δ : Decor)
    (hδ : Observed p P u δ) (e : Exp) (S : Source p J e) (D : ℝ) (n : ℕ) :
    ∃ κ : Kernel (AnnularCut × Curve) Curve, IsMarkovKernel κ ∧
      Given ((normalize (onSuccess (S.R δ u D))).restrict {x | x.data.time = u - (n : ℝ)}) (fun x => (x.data, x.crossing.1, x.crossing.2)) (fun x => x.full.2)
        (fun z => κ (z.1, z.2.2)) :=
  inner_law_at_of_good p P J hp hP u hu hJ δ hδ.measurable hδ.field_measurable hδ.good e S D n

theorem inner_law_of_good (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (hJ : J = P) (δ : Decor)
    (hδm : ∀ e, Measurable (δ e)) (hδf : Measurable δ.field) (hg : GoodOn p P δ) (e : Exp) (S : Source p J e) (D : ℝ) :
    ∃ κ : Kernel (AnnularCut × Curve) Curve, IsMarkovKernel κ ∧
      Given (normalize (onSuccess (S.R δ u D))) (fun x => (x.data, x.crossing.1, x.crossing.2)) (fun x => x.full.2)
        (fun z => κ (z.1, z.2.2)) := by
  have hd : Measurable fun x : OuterTrial => x.data :=
    (measurable_fst.comp measurable_snd).comp (comap_measurable _)
  have hc : Measurable fun x : OuterTrial => x.crossing :=
    (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))).comp (comap_measurable _)
  have hf : Measurable fun x : OuterTrial => x.full :=
    (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp
      (measurable_snd.comp measurable_snd)))).comp (comap_measurable _)
  have ht : Measurable fun I : AnnularCut => I.time :=
    (measurable_fst.comp (measurable_snd.comp measurable_snd)).comp (comap_measurable _)
  choose κ hκ h using fun n => inner_law_at_of_good p P J hp hP u hu hJ δ hδm hδf hg e S D n
  exact given_glue _ (fun x : OuterTrial => (x.data, x.crossing.1, x.crossing.2)) (fun x => x.full.2)
    (fun z => (z.1, z.2.2)) (hd.prodMk (hc.fst.prodMk hc.snd)) hf.snd
    (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
    (fun n => {w : AnnularCut × Curve | w.1.time = u - (n : ℝ)})
    (fun n => measurableSet_eq_fun (ht.comp measurable_fst) measurable_const)
    (fun i j hij => Set.disjoint_left.2 fun w hi hj => hij (by
      have := hi.symm.trans hj
      exact_mod_cast sub_right_injective this))
    (data_time_ae p J δ u e S D
      (trial_measurable p P J hp hP u hu hJ e S δ hδm hδf D)) κ h

/-- `inner_law_of_good` with `Observed`, as E5 calls it. -/
theorem inner_law (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (hJ : J = P) (δ : Decor)
    (hδ : Observed p P u δ) (e : Exp) (S : Source p J e) (D : ℝ) :
    ∃ κ : Kernel (AnnularCut × Curve) Curve, IsMarkovKernel κ ∧
      Given (normalize (onSuccess (S.R δ u D))) (fun x => (x.data, x.crossing.1, x.crossing.2)) (fun x => x.full.2)
        (fun z => κ (z.1, z.2.2)) :=
  inner_law_of_good p P J hp hP u hu hJ δ hδ.measurable hδ.field_measurable hδ.good e S D

/-- Symmetry of conditional independence: `f` does not see `a` given `(d, b)`, and `b` is a function of `(d, f)`, so the
law of `a` given `(d, b)` is also its law given `(d, f)`. -/
theorem swap_given {Ω D : Type} [MeasurableSpace Ω] [MeasurableSpace D] (M : Measure Ω) [IsFiniteMeasure M]
    (d : Ω → D) (a b f : Ω → Curve) (hd : Measurable d) (ha : Measurable a) (hb : Measurable b) (hf : Measurable f)
    (κ : Kernel (D × Curve) Curve) [IsMarkovKernel κ]
    (hκ : Given M (fun x => (d x, a x, b x)) f (fun z => κ (z.1, z.2.2)))
    (h : D × Curve → Curve) (hh : Measurable h) (hae : ∀ᵐ x ∂ M, h (d x, f x) = b x)
    (K : D × Curve → Measure Curve) (hK : Given M (fun x => (d x, b x)) a K) :
    Given M (fun x => (d x, f x)) a (fun z => K (z.1, h z)) := by
  obtain ⟨-, -, hKm, hKp, hKr⟩ := hK
  have hZ : Measurable fun x => (d x, b x) := hd.prodMk hb
  have hT : Measurable fun x => (d x, f x) := hd.prodMk hf
  have hF : Measurable fun x => (d x, a x, b x) := hd.prodMk (ha.prodMk hb)
  obtain ⟨L, hL, hKL⟩ := exists_markov (M.map fun x => (d x, b x)) K hKm hKp
  have hφ : Measurable fun z : D × Curve => (z.1, h z) := measurable_fst.prodMk hh
  have hmap : (M.map fun x => (d x, f x)).map (fun z => (z.1, h z)) = M.map fun x => (d x, b x) := by
    rw [Measure.map_map hφ hT]
    refine Measure.map_congr ?_
    filter_upwards [hae] with x hx
    simp [hx]
  have hπ : Measurable fun u : D × Curve × Curve => (u.1, u.2.2) :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  set κ' := κ.comap (fun u : D × Curve × Curve => (u.1, u.2.2)) hπ with hκ'
  have h1 : M.map (fun x => ((d x, a x, b x), f x)) = (M.map fun x => (d x, a x, b x)) ⊗ₘ κ' := by
    refine Measure.ext_prod fun {U V} hU hV => ?_
    rw [Measure.map_apply (hF.prodMk hf) (hU.prod hV), Measure.compProd_apply_prod hU hV,
      setLIntegral_map hU (κ'.measurable_coe hV) hF]
    exact hκ.2.2.2.2 U V hU hV
  have h2 : M.map (fun x => ((d x, b x), a x)) = (M.map fun x => (d x, b x)) ⊗ₘ L := by
    refine Measure.ext_prod fun {U V} hU hV => ?_
    rw [Measure.map_apply (hZ.prodMk ha) (hU.prod hV), Measure.compProd_apply_prod hU hV]
    refine (hKr U V hU hV).trans ?_
    rw [setLIntegral_map hU (L.measurable_coe hV) hZ]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [ae_of_ae_map hZ.aemeasurable hKL] with x hx
    rw [hx]
  refine ⟨hT.aemeasurable, ha.aemeasurable, ?_, ?_, fun A B hA hB => ?_⟩
  · rw [← hmap] at hKm
    exact hKm.comp_measurable hφ
  · rw [← hmap] at hKp
    exact ae_of_ae_map hφ.aemeasurable hKp
  set g : D × Curve → ℝ≥0∞ := fun z => κ z {y | (z.1, y) ∈ A} with hg
  have hA' : MeasurableSet {q : (D × Curve) × Curve | (q.1.1, q.2) ∈ A} :=
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd) hA
  have hgm : Measurable g := Kernel.measurable_kernel_prodMk_left hA'
  have left : M {x | (d x, f x) ∈ A ∧ a x ∈ B} = ∫⁻ x, L (d x, b x) B * g (d x, b x) ∂ M := by
    set W := {w : (D × Curve × Curve) × Curve | (w.1.1, w.2) ∈ A ∧ w.1.2.1 ∈ B} with hW
    have hWm : MeasurableSet W :=
      (((measurable_fst.comp measurable_fst).prodMk measurable_snd) hA).inter
        ((measurable_fst.comp (measurable_snd.comp measurable_fst)) hB)
    have e1 : M {x | (d x, f x) ∈ A ∧ a x ∈ B} = ∫⁻ x, B.indicator (fun _ => g (d x, b x)) (a x) ∂ M := by
      have e0 : M {x | (d x, f x) ∈ A ∧ a x ∈ B} = (M.map fun x => ((d x, a x, b x), f x)) W :=
        (Measure.map_apply (hF.prodMk hf) hWm).symm
      rw [e0, h1, Measure.compProd_apply hWm, lintegral_map (Kernel.measurable_kernel_prodMk_left hWm) hF]
      refine lintegral_congr fun x => ?_
      by_cases hx : a x ∈ B
      · rw [indicator_of_mem hx]
        show κ (d x, b x) _ = κ (d x, b x) _
        congr 1
        ext y; simp [hW, hx]
      · rw [indicator_of_notMem hx]
        have : Prod.mk (d x, a x, b x) ⁻¹' W = ∅ := by
          ext y; simp [hW, hx]
        rw [this, measure_empty]
    have hG : Measurable fun q : (D × Curve) × Curve => B.indicator (fun _ => g q.1) q.2 := by
      have : (fun q : (D × Curve) × Curve => B.indicator (fun _ => g q.1) q.2)
          = (Prod.snd ⁻¹' B).indicator (fun q => g q.1) := by
        funext q; by_cases hq : q.2 ∈ B <;> simp [hq]
      rw [this]
      exact (hgm.comp measurable_fst).indicator (measurable_snd hB)
    rw [e1, ← lintegral_map hG (hZ.prodMk ha), h2, Measure.lintegral_compProd hG,
      ← lintegral_map (f := fun z => L z B * g z) ((L.measurable_coe hB).mul hgm) hZ]
    refine lintegral_congr fun z => ?_
    show ∫⁻ y, B.indicator (fun _ => g z) y ∂ L z = L z B * g z
    rw [lintegral_indicator_const hB, mul_comm]
  have right : ∫⁻ x in (fun x => (d x, f x)) ⁻¹' A, K (d x, h (d x, f x)) B ∂ M
      = ∫⁻ x, L (d x, b x) B * g (d x, b x) ∂ M := by
    have hAm : MeasurableSet ((fun x => (d x, f x)) ⁻¹' A) := hT hA
    have e1 : ∫⁻ x in (fun x => (d x, f x)) ⁻¹' A, K (d x, h (d x, f x)) B ∂ M
        = ∫⁻ x in (fun x => (d x, f x)) ⁻¹' A, L (d x, b x) B ∂ M := by
      refine lintegral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [hae, ae_of_ae_map hZ.aemeasurable hKL] with x hx hk
      rw [hx, hk]
    set G := fun w : (D × Curve × Curve) × Curve =>
      A.indicator (fun _ => L (w.1.1, w.1.2.2) B) (w.1.1, w.2) with hGd
    have hA'' : MeasurableSet {w : (D × Curve × Curve) × Curve | (w.1.1, w.2) ∈ A} :=
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd) hA
    have hLm : Measurable fun w : (D × Curve × Curve) × Curve => L (w.1.1, w.1.2.2) B :=
      (L.measurable_coe hB).comp (hπ.comp measurable_fst)
    have hG : Measurable G := by
      have : G = {w : (D × Curve × Curve) × Curve | (w.1.1, w.2) ∈ A}.indicator (fun w => L (w.1.1, w.1.2.2) B) := by
        funext w; by_cases hw : (w.1.1, w.2) ∈ A <;> simp [hGd, hw]
      rw [this]
      exact hLm.indicator hA''
    have e2 : ∫⁻ x in (fun x => (d x, f x)) ⁻¹' A, L (d x, b x) B ∂ M
        = ∫⁻ x, G ((d x, a x, b x), f x) ∂ M := by
      rw [← lintegral_indicator hAm]
      refine lintegral_congr fun x => ?_
      by_cases hx : (d x, f x) ∈ A
      · have hx' : x ∈ (fun x => (d x, f x)) ⁻¹' A := hx
        rw [indicator_of_mem hx']
        simp [hGd, hx]
      · have hx' : x ∉ (fun x => (d x, f x)) ⁻¹' A := hx
        rw [indicator_of_notMem hx']
        simp [hGd, hx]
    have hH : Measurable fun z : D × Curve => L z B * g z := (L.measurable_coe hB).mul hgm
    rw [e1, e2, ← lintegral_map hG (hF.prodMk hf), h1, Measure.lintegral_compProd hG,
      lintegral_map (Measurable.lintegral_kernel_prod_right' (κ := κ') hG) hF]
    refine lintegral_congr fun x => ?_
    show ∫⁻ y, {y | (d x, y) ∈ A}.indicator (fun _ => L (d x, b x) B) y ∂κ (d x, b x) = _
    exact lintegral_indicator_const (measurable_prodMk_left hA) _
  exact left.trans right.symm

/-- The statement of `inner_independent`. -/
theorem inner_independent_of_good (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (hJ : J = P) (δ : Decor)
    (hδm : ∀ e, Measurable (δ e)) (hδf : Measurable δ.field) (hg : GoodOn p P δ) (e : Exp) (S : Source p J e) (D : ℝ) (h : AnnularCut × Curve → Curve) (hh : Measurable h)
    (hae : ∀ᵐ x ∂normalize (onSuccess (S.R δ u D)), h (x.data, x.full.2) = x.crossing.2)
    (K : AnnularCut × Curve → Measure Curve)
    (hK : Given (normalize (onSuccess (S.R δ u D))) (fun x => (x.data, x.crossing.2)) (fun x => x.crossing.1) K) :
    Given (normalize (onSuccess (S.R δ u D))) (fun x => (x.data, x.full.2)) (fun x => x.crossing.1)
      (fun z => K (z.1, h z)) := by
  have hfin : IsFiniteMeasure (onSuccess (S.R δ u D)) := by
    unfold onSuccess Source.R; infer_instance
  have hM : IsFiniteMeasure (normalize (onSuccess (S.R δ u D))) := by
    unfold normalize
    by_cases h0 : onSuccess (S.R δ u D) = 0
    · rw [h0, smul_zero]; infer_instance
    · exact Measure.smul_finite _ (ENNReal.inv_ne_top.2 (Measure.measure_univ_ne_zero.2 h0))
  have hT : Measurable fun T : OuterTrial =>
      (T.observation, T.data, T.auxiliary, T.crossing, T.full, T.field, T.test) := comap_measurable _
  have hdata : Measurable fun x : OuterTrial => x.data := measurable_fst.comp (measurable_snd.comp hT)
  have hcr : Measurable fun x : OuterTrial => x.crossing :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp hT)))
  have hfull : Measurable fun x : OuterTrial => x.full :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp hT))))
  obtain ⟨κ, hκm, hκ⟩ := inner_law_of_good p P J hp hP u hu hJ δ hδm hδf hg e S D
  exact swap_given _ (fun x : OuterTrial => x.data) (fun x => x.crossing.1) (fun x => x.crossing.2)
    (fun x => x.full.2) hdata (measurable_fst.comp hcr) (measurable_snd.comp hcr) (measurable_snd.comp hfull)
    κ hκ h hh hae K hK

/-- `inner_independent_of_good` with `Observed`, as E5 calls it. -/
theorem inner_of_pieces (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (hJ : J = P) (δ : Decor)
    (hδ : Observed p P u δ) (e : Exp) (S : Source p J e) (D : ℝ) (h : AnnularCut × Curve → Curve) (hh : Measurable h)
    (hae : ∀ᵐ x ∂normalize (onSuccess (S.R δ u D)), h (x.data, x.full.2) = x.crossing.2)
    (K : AnnularCut × Curve → Measure Curve)
    (hK : Given (normalize (onSuccess (S.R δ u D))) (fun x => (x.data, x.crossing.2)) (fun x => x.crossing.1) K) :
    Given (normalize (onSuccess (S.R δ u D))) (fun x => (x.data, x.full.2)) (fun x => x.crossing.1)
      (fun z => K (z.1, h z)) :=
  inner_independent_of_good p P J hp hP u hu hJ δ hδ.measurable hδ.field_measurable hδ.good e S D h hh hae K hK

end IGBlueprint.E3
end

section
/-! Root of `Domination` (lem:annobserver, IG.tex 35486) with the coupling clause, in two open pieces. By w1.

`DominationC` is `Domination` of board2/w15/DL/Root.lean word for word with `FlowClause` added. The two pieces:

* `moving_law`: "Given these data and one of the full paths the following rule gives the conditional law of the other"
  (second assertion). A member: `ρ` = the law of (cut data, held path, held crossing) in the local observation, `κ` = the
  moving crossing drawn chamber by chamber from the fields of `(I.word p _ A D)`, a success = the tests. Also the two
  bookkeeping facts it needs: the trial apart from its field is a measurable function of paths and rays, and the crossing
  is one of the cut and the full paths.
* `chamber_glue`: the Gaussian Markov property of the flow lines in the chambers. A member: `lam` = the field of the cut
  region given both crossings (independent GFFs in the complementary components, flow line boundary values), `N` = the GFF of
  the region cut by the held path only (`N j`: held path `j`). Drawing the moving crossing and then `lam` gives `N`.

From these, `domination_of_pieces`: the field sampler of the decoration is a sampler of `lam`, and the success law of
(held datum, field) is below the law with the Gaussian conditional law. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

variable (p : PairParameters) (P : Measure DirectedPair)







/-! ### The two pieces -/







/-! ### Measurability -/














/-! ### The clause from the moving law -/



/-! ### `DominationC` -/



end IGBlueprint.E3
end

section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

variable (p : PairParameters) (P : Measure DirectedPair)

/-- lem:singlestub: given the cut and the held crossing, the rest of the held path does not see the moving crossing. -/
theorem held_free (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (δ : Decor)
    (hm : ∀ e, Measurable (δ e)) (hf : Measurable δ.field) (hg : GoodOn p P δ) (J : Measure DirectedPair)
    (hJ : J = P) (e : Exp) (S : Source p J e) (D : ℝ) (hA : AEMeasurable (S.trial δ u D) S.μ) (j : Bool) :
    ∃ h : AnnularCut × Curve → Curve, Measurable h ∧
      (∀ᵐ x ∂onSuccess (S.R δ u D), h (x.data, pr x.full j) = pr x.crossing j) ∧
      ∀ K : AnnularCut × Curve → Measure Curve,
        Given (onSuccess (S.R δ u D)) (fun x => (x.data, pr x.crossing j)) (fun x => pr x.crossing (!j)) K →
        Given (onSuccess (S.R δ u D)) (fun x => (x.data, pr x.full j)) (fun x => pr x.crossing (!j))
          (fun z => K (z.1, h z)) := by
  -- The coordinates of a trial are measurable.
  have hT : Measurable fun T : OuterTrial =>
      (T.observation, T.data, T.auxiliary, T.crossing, T.full, T.field, T.test) := comap_measurable _
  have hdata : Measurable fun x : OuterTrial => x.data := measurable_fst.comp (measurable_snd.comp hT)
  have hcr : Measurable fun x : OuterTrial => x.crossing :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp hT)))
  have hfull : Measurable fun x : OuterTrial => x.full :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp hT))))
  -- A conditional law stays a conditional law when the measure is multiplied by a constant.
  have transfer : ∀ (μ : Measure OuterTrial) (c : ℝ≥0∞) (F : OuterTrial → AnnularCut × Curve)
      (G : OuterTrial → Curve) (K : AnnularCut × Curve → Measure Curve),
      Given μ F G K → Given (c • μ) F G K := by
    intro μ c F G K ⟨hF, hG, hK, hP, hE⟩
    refine ⟨hF.smul_measure c, hG.smul_measure c, ?_, ?_, ?_⟩
    · rw [Measure.map_smul c hF]; exact hK.smul_measure c
    · rw [Measure.map_smul c hF]; exact Measure.ae_smul_measure hP c
    · intro A B hA hB
      simp only [Measure.smul_apply, hE A B hA hB, Measure.restrict_smul, lintegral_smul_measure]
  -- If two observations determine each other almost surely, a conditional law given one of them is,
  -- read through the map, a conditional law given the other.
  have determ : ∀ (μ : Measure OuterTrial) (F F' : OuterTrial → AnnularCut × Curve) (G : OuterTrial → Curve)
      (φ ψ : AnnularCut × Curve → AnnularCut × Curve), Measurable F → Measurable F' → Measurable φ →
      Measurable ψ → (∀ᵐ ω ∂μ, φ (F' ω) = F ω) → (∀ᵐ ω ∂μ, ψ (F ω) = F' ω) →
      ∀ K : AnnularCut × Curve → Measure Curve, Given μ F G K → Given μ F' G (fun z => K (φ z)) := by
    intro μ F F' G φ ψ hF hF' hφ hψ hφF hψF K ⟨_, hG, hK, hP, hE⟩
    have hmap : μ.map F = (μ.map F').map φ := by
      rw [Measure.map_map hφ hF']
      exact Measure.map_congr (hφF.mono fun ω h => h.symm)
    refine ⟨hF'.aemeasurable, hG, ?_, ?_, ?_⟩
    · rw [hmap] at hK; exact hK.comp_measurable hφ
    · rw [hmap] at hP; exact ae_of_ae_map hφ.aemeasurable hP
    · intro A B hA hB
      have hA' : MeasurableSet (ψ ⁻¹' A) := hψ hA
      have e1 : {ω | F' ω ∈ A ∧ G ω ∈ B} =ᵐ[μ] {ω | F ω ∈ ψ ⁻¹' A ∧ G ω ∈ B} := by
        filter_upwards [hψF] with ω hω
        apply propext
        show (F' ω ∈ A ∧ G ω ∈ B) ↔ (ψ (F ω) ∈ A ∧ G ω ∈ B)
        rw [hω]
      have e2 : F' ⁻¹' A =ᵐ[μ] F ⁻¹' (ψ ⁻¹' A) := by
        filter_upwards [hψF] with ω hω
        apply propext
        show F' ω ∈ A ↔ ψ (F ω) ∈ A
        rw [hω]
      rw [measure_congr e1, hE _ B hA' hB, Measure.restrict_congr_set e2.symm]
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae hφF] with ω hω
      show _ = K (φ (F' ω)) B
      rw [hω]
  -- The success law and its normalization are multiples of each other.
  have key : ∀ μ : Measure OuterTrial, IsFiniteMeasure μ → μ = μ univ • normalize μ := by
    intro μ hμ
    by_cases h0 : μ = 0
    · subst h0; simp
    · unfold normalize
      rw [smul_smul, ENNReal.mul_inv_cancel (Measure.measure_univ_ne_zero.2 h0) (measure_ne_top _ _), one_smul]
  have hfin : IsFiniteMeasure (onSuccess (S.R δ u D)) := by
    unfold onSuccess Source.R; infer_instance
  have hM0M := key _ hfin
  have hMM : normalize (onSuccess (S.R δ u D)) =
      (onSuccess (S.R δ u D) univ)⁻¹ • onSuccess (S.R δ u D) := rfl
  obtain ⟨-, hH, g, hgm, hgae⟩ := held_determines_of_meas p P J hp hP u hu hJ δ hm hf e S D
  obtain ⟨h, hhm, hhae, -⟩ := hH j
  have hhae0 : ∀ᵐ x ∂onSuccess (S.R δ u D), h (x.data, pr x.full j) = pr x.crossing j := by
    rw [hM0M]; exact Measure.ae_smul_measure hhae _
  refine ⟨h, hhm, hhae0, fun K hK => ?_⟩
  have hKM : Given (normalize (onSuccess (S.R δ u D))) (fun x => (x.data, pr x.crossing j))
      (fun x => pr x.crossing (!j)) K := by
    rw [hMM]; exact transfer _ _ _ _ _ hK
  rw [hM0M]
  refine transfer _ _ _ _ _ ?_
  cases j
  · -- The held path is the first one: it and its crossing determine each other.
    have hF : Measurable fun x : OuterTrial => (x.data, pr x.crossing false) :=
      hdata.prodMk (measurable_fst.comp hcr)
    have hF' : Measurable fun x : OuterTrial => (x.data, pr x.full false) :=
      hdata.prodMk (measurable_fst.comp hfull)
    have hφF : ∀ᵐ x ∂normalize (onSuccess (S.R δ u D)),
        (fun z : AnnularCut × Curve => (z.1, h z)) (x.data, pr x.full false) = (x.data, pr x.crossing false) :=
      hhae.mono fun x hx => Prod.ext rfl hx
    have hψF : ∀ᵐ x ∂normalize (onSuccess (S.R δ u D)),
        (fun z : AnnularCut × Curve => (z.1, g z)) (x.data, pr x.crossing false) = (x.data, pr x.full false) :=
      hgae.mono fun x hx => Prod.ext rfl hx
    exact determ _ _ _ _ (fun z => (z.1, h z)) (fun z => (z.1, g z)) hF hF'
      (measurable_fst.prodMk hhm) (measurable_fst.prodMk hgm) hφF hψF K hKM
  · -- The held path is the second one: the chords inside the filled stub.
    exact inner_independent_of_good p P J hp hP u hu hJ δ hm hf hg e S D h hhm hhae K hKM

end IGBlueprint.E3
end

#print axioms IGBlueprint.E3.held_free
