import IGBlueprint.S81Ends
import IGBlueprint.S78Annulus
import IGBlueprint.S79Gaussian
import IGBlueprint.S80Clock
import IGBlueprint.S80Entrance
import IGBlueprint.S77Ordered
import IGBlueprint.S77Support
import IGBlueprint.Lib.N1_1Join
import IGBlueprint.RayFamilies
import IGBlueprint.Lib.N11_1FinFinA
import IGBlueprint.Lib.N15_1Simple
import IGBlueprint.Lib.N62_7FinCrv
import IGBlueprint.Lib.N42_1JoinGeometry
import IGBlueprint.Lib.N74_1Jordan
import IGBlueprint.Lib.N74_1Cross
import IGBlueprint.Lib.N29_5Jordan
import IGBlueprint.Lib.N78_1NearWall
import IGBlueprint.Lib.N78_1Transport
import IGBlueprint.Lib.N78_1GapWall
import IGBlueprint.Lib.N34_4PocketRoom
import IGBlueprint.S77OrderedData
import IGBlueprint.Lib.N77_1FinHeld
import IGBlueprint.Lib.N40_4FinPrt
import IGBlueprint.Lib.N77_0Dil
import IGBlueprint.Lib.N29_2D
import IGBlueprint.Lib.N30_2AroundBase
import IGBlueprint.Lib.N30_2FinComp
import IGBlueprint.Lib.N27_1Law
import IGBlueprint.Lib.N27_1Data
import IGBlueprint.Lib.N6_4FinCorr
import IGBlueprint.Lib.N7_4BayesRestrict
import IGBlueprint.Lib.N29_7Branches
import IGBlueprint.Lib.N29_7FinScale
import IGBlueprint.Lib.N29_5Crosses
import IGBlueprint.Lib.N29_5PinOrder
import IGBlueprint.Lib.N29_1V
import IGBlueprint.Lib.N29_2AngleNormalize
import IGBlueprint.Lib.N15_1Cover
import IGBlueprint.Lib.N27_5BankRay
import IGBlueprint.S76LimitData
import IGBlueprint.S29ConesData
import IGBlueprint.S29BanksData
import IGBlueprint.S30AccessData
import IGBlueprint.S60ShoreData
import IGBlueprint.Lib.CurvePartClock
import IGBlueprint.Lib.N31_6
import IGBlueprint.Lib.N14_1RecordLimit
import IGBlueprint.Lib.N4_6Lifted
import IGBlueprint.Lib.N37_3
import IGBlueprint.Lib.N15_1Back
import IGBlueprint.Lib.N4_3Rep
import IGBlueprint.Lib.N1_2Restart
import IGBlueprint.Lib.N17_2Window
import IGBlueprint.Lib.N77_4StubLift
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N4_5B
import IGBlueprint.Lib.CurveMeasCore
import IGBlueprint.Lib.CurveRepMeasurable
import IGBlueprint.Lib.N37_3MC
import IGBlueprint.Lib.N15_3Good
import IGBlueprint.Lib.N15_5LeftFree
import IGBlueprint.Lib.N19_2Geo
import IGBlueprint.Lib.N1_1RestartJoin
import IGBlueprint.Lib.N7_4RootMarks
import IGBlueprint.Lib.N27_4RefPair
import IGBlueprint.Lib.N27_4PosCutActual
import IGBlueprint.Lib.HydroBdry
import IGBlueprint.Lib.ArcNonconstancy
import IGBlueprint.Lib.SphereRiemann
import IGBlueprint.Lib.N27_1PrefixState
import IGBlueprint.Lib.KoebeAreaBound
import IGBlueprint.Lib.N6_3OpeningSegment
import IGBlueprint.Lib.SphereTopology
import IGBlueprint.Lib.N77_5Stubs
import IGBlueprint.Lib.N77_3FinFirst
import IGBlueprint.HalfRays
import IGBlueprint.Lib.N25_6FinRay
import IGBlueprint.Lib.N9_5FinField
import IGBlueprint.Lib.N28_2FinFam
import IGBlueprint.Lib.N22_1FinCode
import IGBlueprint.Lib.N22_1Fin
import IGBlueprint.Lib.N22_1FinExistsExit
import IGBlueprint.Lib.N22_1FinExist
import IGBlueprint.Lib.N22_1FinRay
import IGBlueprint.Lib.N25_2GffLaw
import IGBlueprint.Lib.N26_1FinMain
import IGBlueprint.Lib.N29_5FinPart
import IGBlueprint.Lib.N29_5FinLens
import IGBlueprint.Lib.N29_5FinCross
import IGBlueprint.Lib.N29_5FinDisk
import IGBlueprint.Lib.N29_5FinTurn
import IGBlueprint.Lib.N29_1Capacity
import IGBlueprint.Lib.N30_1RawClock
import IGBlueprint.Lib.N74_1Ray
import IGBlueprint.Lib.N34_3_StripChart
import IGBlueprint.Lib.N36_2FinWidDck
import IGBlueprint.Lib.N29_5FinExp
import IGBlueprint.Lib.N29_8NameDefs
import IGBlueprint.Lib.N29_5Projection
import IGBlueprint.Lib.N5_2
import IGBlueprint.Lib.N9_8D
import IGBlueprint.Lib.N6_6
import QuantumZipper.Proofs.Complex.BasicsUnivalent
import IGBlueprint.Lib.N29_1RationalTransfer
import IGBlueprint.Lib.N29_1SideEvent
import IGBlueprint.Lib.N1_1Cond
import IGBlueprint.Lib.N78_McpCel
import IGBlueprint.Lib.N78_1FinGeo
import IGBlueprint.Lib.N78_1FinPsa
import IGBlueprint.Lib.N78_TrlFin
import IGBlueprint.Lib.N77_0FinPair
import IGBlueprint.Lib.N77_5Tips


/-! ### from BaseOfPlace.lean -/
section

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

theorem given_of_standardBorel {Ω Z X : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [Nonempty Ω] [MeasurableSpace Z] [MeasurableSpace X] (μ : Measure Ω) [IsFiniteMeasure μ]
    (T : Ω → X) (hT : Measurable T) (G : X → Z) (hG : AEMeasurable G (μ.map T)) :
    ∃ L : Z → Measure X, Given (μ.map T) G id L := by
  set G' := hG.mk G with hG'
  have hm : Measurable G' := hG.measurable_mk
  have hae : G =ᵐ[μ.map T] G' := hG.ae_eq_mk
  set κ := condDistrib (id : Ω → Ω) (G' ∘ T) μ with hκ
  have hmap : (μ.map T).map G = μ.map (G' ∘ T) := by
    rw [Measure.map_congr hae, Measure.map_map hm hT]
  have hL : Measurable fun z => (κ z).map T :=
    (Measure.measurable_map T hT).comp κ.measurable
  refine ⟨fun z => (κ z).map T, hG, aemeasurable_id, hL.aemeasurable,
    Eventually.of_forall fun z => (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).2 inferInstance, ?_⟩
  intro A B hA hB
  set A' := G' ⁻¹' A with hA'
  have hA'm : MeasurableSet A' := hm hA
  have e1 : (G ⁻¹' A : Set X) =ᵐ[μ.map T] (A' : Set X) := by
    filter_upwards [hae] with x hx
    show (G x ∈ A) = (G' x ∈ A)
    rw [hx]
  have e2 : (μ.map T) {ω | G ω ∈ A ∧ id ω ∈ B} = (μ.map T) (A' ∩ B) :=
    measure_congr (e1.inter (ae_eq_refl B))
  have hk : Measurable fun x => (κ (G' x)).map T B :=
    (Measure.measurable_coe hB).comp (hL.comp hm)
  have e3 : ∫⁻ ω in G ⁻¹' A, (κ (G ω)).map T B ∂(μ.map T)
      = ∫⁻ ω in A', (κ (G' ω)).map T B ∂(μ.map T) := by
    rw [Measure.restrict_congr_set e1]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hae] with x hx
    rw [hx]
  rw [e2, e3, setLIntegral_map hA'm hk hT, Measure.map_apply hT (hA'm.inter hB)]
  have hd : (μ.map (G' ∘ T)) ⊗ₘ κ = μ.map (fun a => ((G' ∘ T) a, a)) :=
    compProd_map_condDistrib (hm.comp hT).aemeasurable aemeasurable_id
  have h1 := congrArg (fun m : Measure (Z × Ω) => m (A ×ˢ (T ⁻¹' B))) hd
  rw [Measure.compProd_apply_prod hA (hT hB), setLIntegral_map hA
    (Kernel.measurable_coe _ (hT hB)) (hm.comp hT)] at h1
  have h2 : (μ.map (fun a => ((G' ∘ T) a, a))) (A ×ˢ (T ⁻¹' B))
      = μ ((G' ∘ T) ⁻¹' A ∩ T ⁻¹' B) :=
    Measure.map_apply ((hm.comp hT).prodMk measurable_id) (hA.prod (hT hB))
  refine (show μ ((G' ∘ T) ⁻¹' A ∩ T ⁻¹' B) = _ from (h1.trans h2).symm).trans ?_
  refine lintegral_congr fun ω => ?_
  exact (Measure.map_apply hT hB).symm

theorem ae_exists_pos {X Z : Type} [MeasurableSpace X] [MeasurableSpace Z]
    (R : ℕ → Measure X) (G : X → Z) (L : ℕ → Z → Measure X) (ν : Measure Z)
    (hL : ∀ n, Given (R n) G id (L n)) (hν : ∀ n, (R n).map G = ν) (C : Set X)
    (hC : MeasurableSet C)
    (hpos : ∀ B : Set Z, MeasurableSet B → 0 < ν B → ∃ n, 0 < R n {x | x ∈ C ∧ G x ∈ B}) :
    ∀ᵐ z ∂ν, ∃ n, 0 < L n z C := by
  have hk (n : ℕ) : AEMeasurable (fun z => L n z C) ν := by
    have h := (hL n).2.2.1
    rw [hν n] at h
    exact (Measure.measurable_coe hC).comp_aemeasurable h
  set f := fun n => (hk n).mk _ with hf
  have hfm (n : ℕ) : Measurable (f n) := (hk n).measurable_mk
  have hfe : ∀ᵐ z ∂ν, ∀ n, L n z C = f n z := ae_all_iff.2 fun n => (hk n).ae_eq_mk
  set B := ⋂ n, f n ⁻¹' {0} with hB
  have hBm : MeasurableSet B :=
    MeasurableSet.iInter fun n => hfm n (measurableSet_singleton 0)
  have hB0 : ν B = 0 := by
    by_contra h
    obtain ⟨n, hn⟩ := hpos B hBm (pos_iff_ne_zero.2 h)
    have h1 := (hL n).2.2.2.2 B C hBm hC
    have e : {x | x ∈ C ∧ G x ∈ B} = {ω | G ω ∈ B ∧ id ω ∈ C} := by
      ext x
      exact and_comm
    have hG : AEMeasurable G (R n) := (hL n).1
    have h2 : ∫⁻ ω in G ⁻¹' B, L n (G ω) C ∂(R n) = 0 := by
      have hz : ∀ᵐ z ∂(R n).map G, z ∈ B → L n z C = 0 := by
        rw [hν n]
        filter_upwards [hfe] with z hz hzB
        rw [hz n]
        exact mem_iInter.1 hzB n
      have h3 := ae_of_ae_map hG hz
      have h4 : NullMeasurableSet (G ⁻¹' B) (R n) := hG.nullMeasurableSet_preimage hBm
      refine lintegral_eq_zero_of_ae_eq_zero ?_
      refine (ae_restrict_iff'₀ h4).2 ?_
      filter_upwards [h3] with x hx hxB
      exact hx hxB
    rw [e, h1, h2] at hn
    exact lt_irrefl _ hn
  have hBae : ∀ᵐ z ∂ν, z ∉ B := measure_eq_zero_iff_ae_notMem.1 hB0
  filter_upwards [hBae, hfe] with z hz he
  by_contra! h
  refine hz (mem_iInter.2 fun n => ?_)
  show f n z = 0
  rw [← he n]
  exact nonpos_iff_eq_zero.1 (h n)

/-! ### The trial map (proved) -/

section TrialFacts
variable (δ : Decor) (u D : ℝ) (x : DirectedPair) (γ : Ray × Ray)

theorem trial_full (v : ℝ) : (trialMap e δ u D x γ v).full = x := by
  unfold trialMap; split_ifs <;> rfl

theorem trial_observation (v : ℝ) : (trialMap e δ u D x γ v).observation = obs e δ x γ := by
  unfold trialMap; split_ifs <;> rfl

theorem trial_test (v : ℝ) : (trialMap e δ u D x γ v).test = true ↔ Succeeds e δ u D x γ := by
  unfold trialMap; split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false Bool.false_ne_true h

/-- What a successful trial is, given a good observation. -/
theorem trial_success_spec (v : ℝ) (hM : (obs e δ x γ).good) (h : Succeeds e δ u D x γ) :
    (trialMap e δ u D x γ v).success ∧ D < (trialMap e δ u D x γ v).data.modulus ∧
      (trialMap e δ u D x γ v).observation.paths.1.firstTime
          {((trialMap e δ u D x γ v).crossing.1.map
            ((trialMap e δ u D x γ v).data.logPoint ∘ value)).finish} <
        (trialMap e δ u D x γ v).observation.paths.1.firstTime {pole} := by
  set k := cutLevel u D (obs e δ x γ) with hk
  have hT : trialMap e δ u D x γ v = goodTrial e δ (cut (obs e δ x γ) x (u - (k : ℝ))) x γ v := by
    unfold trialMap; rw [dif_pos h]
  have hdeep : DeepCut u D (obs e δ x γ) x k := h.2
  obtain ⟨-, ⟨hs, hfin, hex, hon, hne⟩, hD⟩ := hdeep
  set I := cut (obs e δ x γ) x (u - (k : ℝ)) with hI
  obtain ⟨hIo, hIs, hIt, hmk, hsep, hstub, hB₀⟩ : cutProp (obs e δ x γ) x (u - (k : ℝ)) I :=
    Classical.epsilon_spec hex
  have hB : crossProp I x (Classical.epsilon (crossProp I x)) := Classical.epsilon_spec hB₀
  obtain ⟨hc, -, -, hl1, hl2, happ⟩ := hB
  have hbase := h.1
  obtain ⟨-, -, -, -, -, -, hj, -⟩ := hbase
  rw [hT]
  refine ⟨?_, hD, ?_⟩
  · refine ⟨hIo.symm, hmk, hsep, hstub, ?_, ?_, hc, hl1, hl2, ?_, ?_⟩
    · show I.stub = orderedPrefix x.1 I.time ∧ singleTip x.1 I.time
      rw [hIt]; exact ⟨hIs, hs⟩
    · show I.stub.finish ∉ x.2.trace
      rw [hIs]; exact hfin
    · intro j
      obtain ⟨-, -, -, h1, h2, h3, h6, h4, h5, -⟩ := hj j
      have key := auxTrial_spec h1 h2 h3 h6 h4 h5
      cases j <;> exact key
    · rw [hIo] at happ
      exact happ
  · show (line e x γ false).firstTime
        {((Classical.epsilon (crossProp I x)).1.map (I.logPoint ∘ value)).finish} <
      (line e x γ false).firstTime {pole}
    have hfinish : ((Classical.epsilon (crossProp I x)).1.map (I.logPoint ∘ value)).finish =
        x.1.run (x.1.firstTime (frontier (obs e δ x γ).region)) := by
      rw [hl1.1, hIo]
      exact IGBlueprint.Lib.N1_1J.part_finish _ _ _
    rw [hfinish]
    obtain ⟨-, -, -, -, -, -, -, -, -, hfinL, hpole, -⟩ := hj false
    obtain ⟨u, hu, hue⟩ := hon
    have hu1 : u < 1 := by
      refine lt_of_le_of_ne hu.2 fun h1 => hne ?_
      rw [← hue, h1]
      exact hfinL
    have hfirst : (line e x γ false).firstTime {pole} = 1 := by
      have hset : {t ∈ unitInterval | (line e x γ false).run t ∈ ({pole} : Set Sph)} = {1} := hpole
      unfold Curve.firstTime
      rw [hset, insert_eq_of_mem (mem_singleton _), csInf_singleton]
    rw [hfirst]
    refine lt_of_le_of_lt (csInf_le ⟨0, ?_⟩ (mem_insert_of_mem _ ⟨hu, hue⟩)) hu1
    rintro v (rfl | hv)
    · exact zero_le_one
    · exact hv.1.1

end TrialFacts

/-! ### The node -/

end IGBlueprint.E3
end

section
/-! `base_of_place` (node 78.1): an index placed at good times, with rays doing what the routes promise, gets receiver
arcs which make `Base` true. First a planar lemma (three arms from one point, two of which make up, near the point,
everything removed, the third in one component of the rest), then the choice of the arcs on the joined lines. -/

set_option autoImplicit false
noncomputable section

section Planar

open Set Filter Topology Metric Bornology

namespace IGBlueprint.Tripod

open LQGMetric.JordanMap (IsJordanCurve)

lemma exp_inj {x y : ℝ} (h : Complex.exp ((x : ℂ) * Complex.I) = Complex.exp ((y : ℂ) * Complex.I))
    (h1 : |x - y| < 2 * Real.pi) : x = y := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have h2 : x = y + (n : ℝ) * (2 * Real.pi) := by
    have := congrArg Complex.im hn
    simpa using this
  have hpi := Real.pi_pos
  have h3 : |(n : ℝ)| < 1 := by
    rw [h2, add_sub_cancel_left, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at h1
    by_contra hc
    exact absurd h1 (not_lt.2 (le_mul_of_one_le_left (by positivity) (not_lt.1 hc)))
  have h4 : n = 0 := by
    have : |n| < 1 := by exact_mod_cast h3
    exact Int.abs_lt_one_iff.1 this
  rw [h2, h4]
  simp

/-- An arc of the circle of radius one half from `x` to `y` which misses `w`. -/
lemma circle_arc {x y w : ℂ} (hx : ‖x‖ = 1 / 2) (hy : ‖y‖ = 1 / 2) (hw : ‖w‖ = 1 / 2) (hxy : x ≠ y)
    (hxw : x ≠ w) (hyw : y ≠ w) :
    ∃ c : ℝ → ℂ, Continuous c ∧ InjOn c (Icc 0 1) ∧ c 0 = x ∧ c 1 = y ∧ (∀ s, ‖c s‖ = 1 / 2) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, c s ≠ w := by
  have hpi := Real.pi_pos
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  set c0 : ℝ → ℂ := fun θ => (1 / 2 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) with hc0
  have polar : ∀ z : ℂ, ‖z‖ = 1 / 2 → c0 z.arg = z := by
    intro z hz
    have := Complex.norm_mul_exp_arg_mul_I z
    rw [hz] at this
    simpa [hc0] using this
  have per : ∀ (θ : ℝ) (k : ℤ), c0 (θ + k • (2 * Real.pi)) = c0 θ := by
    intro θ k
    simp only [hc0]
    congr 1
    rw [Complex.exp_eq_exp_iff_exists_int]
    refine ⟨k, ?_⟩
    simp only [zsmul_eq_mul]
    push_cast
    ring
  have inj : ∀ θ θ' : ℝ, c0 θ = c0 θ' → |θ - θ'| < 2 * Real.pi → θ = θ' := by
    intro θ θ' h h1
    exact exp_inj (mul_left_cancel₀ (by norm_num : (1 / 2 : ℂ) ≠ 0) h) h1
  set δ := toIocMod h2pi 0 (y.arg - x.arg) with hδ
  set ε := toIocMod h2pi 0 (w.arg - x.arg) with hε
  have hδm : δ ∈ Ioc (0 : ℝ) (2 * Real.pi) := by
    have := toIocMod_mem_Ioc h2pi 0 (y.arg - x.arg)
    rwa [zero_add] at this
  have hεm : ε ∈ Ioc (0 : ℝ) (2 * Real.pi) := by
    have := toIocMod_mem_Ioc h2pi 0 (w.arg - x.arg)
    rwa [zero_add] at this
  have atd : ∀ z : ℂ, ‖z‖ = 1 / 2 → c0 (x.arg + toIocMod h2pi 0 (z.arg - x.arg)) = z := by
    intro z hz
    have e : x.arg + toIocMod h2pi 0 (z.arg - x.arg) =
        z.arg + (-(toIocDiv h2pi 0 (z.arg - x.arg))) • (2 * Real.pi) := by
      rw [← self_sub_toIocDiv_zsmul h2pi 0 (z.arg - x.arg), neg_zsmul]
      ring
    rw [e, per, polar z hz]
  have hyd : c0 (x.arg + δ) = y := atd y hy
  have hwe : c0 (x.arg + ε) = w := atd w hw
  have hδ2 : δ < 2 * Real.pi := by
    refine lt_of_le_of_ne hδm.2 fun h => hxy ?_
    have := per x.arg 1
    rw [one_zsmul, ← h, hyd, polar x hx] at this
    exact this.symm
  have hε2 : ε < 2 * Real.pi := by
    refine lt_of_le_of_ne hεm.2 fun h => hxw ?_
    have := per x.arg 1
    rw [one_zsmul, ← h, hwe, polar x hx] at this
    exact this.symm
  have hde : δ ≠ ε := fun h => hyw (by rw [← hyd, h, hwe])
  obtain ⟨Δ, hΔ0, hΔ2, hΔy, hΔw⟩ : ∃ Δ : ℝ, Δ ≠ 0 ∧ |Δ| < 2 * Real.pi ∧ c0 (x.arg + Δ) = y ∧
      ∀ s ∈ Icc (0 : ℝ) 1, |s * Δ - ε| < 2 * Real.pi ∧ s * Δ ≠ ε := by
    rcases lt_or_gt_of_ne hde with h | h
    · refine ⟨δ, hδm.1.ne', by rwa [abs_of_pos hδm.1], hyd, fun s hs => ?_⟩
      have h1 : s * δ ≤ δ := mul_le_of_le_one_left hδm.1.le hs.2
      have h0 : 0 ≤ s * δ := mul_nonneg hs.1 hδm.1.le
      exact ⟨abs_lt.2 ⟨by linarith, by linarith [hεm.1]⟩, by linarith⟩
    · refine ⟨δ - 2 * Real.pi, by linarith, ?_, ?_, fun s hs => ?_⟩
      · rw [abs_of_neg (by linarith)]
        linarith [hδm.1]
      · have := per (x.arg + δ) (-1)
        rw [neg_one_zsmul] at this
        rw [show x.arg + (δ - 2 * Real.pi) = x.arg + δ + -(2 * Real.pi) by ring, this, hyd]
      · have h1 : δ - 2 * Real.pi ≤ s * (δ - 2 * Real.pi) := by
          have := mul_le_mul_of_nonpos_right hs.2 (show δ - 2 * Real.pi ≤ 0 by linarith)
          simpa using this
        have h0 : s * (δ - 2 * Real.pi) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs.1 (by linarith)
        exact ⟨abs_lt.2 ⟨by linarith [hδm.1], by linarith [hεm.1]⟩, by linarith [hεm.1]⟩
  have hcont : Continuous fun s : ℝ => c0 (x.arg + s * Δ) := by
    simp only [hc0]
    fun_prop
  refine ⟨fun s => c0 (x.arg + s * Δ), hcont, ?_, ?_, ?_, fun s => ?_, fun s hs h => ?_⟩
  · intro s hs t ht h
    have h1 : |x.arg + s * Δ - (x.arg + t * Δ)| < 2 * Real.pi := by
      rw [show x.arg + s * Δ - (x.arg + t * Δ) = (s - t) * Δ by ring, abs_mul]
      have : |s - t| ≤ 1 := abs_le.2 ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩
      exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) this) hΔ2
    have := inj _ _ h h1
    exact mul_right_cancel₀ hΔ0 (by linarith)
  · simpa using polar x hx
  · simpa using hΔy
  · show ‖c0 (x.arg + s * Δ)‖ = 1 / 2
    simp only [hc0]
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I]
    norm_num
  · have h1 := (hΔw s hs)
    have h2 := inj _ _ (h.trans hwe.symm) (by
      rw [show x.arg + s * Δ - (x.arg + ε) = s * Δ - ε by ring]
      exact h1.1)
    exact h1.2 (by linarith)

/-- The centred form: three arms from `0` to the circle of radius one half. -/
theorem side (a b d : ℝ → ℂ) (ha : ContinuousOn a (Icc 0 1)) (hb : ContinuousOn b (Icc 0 1))
    (hd : ContinuousOn d (Icc 0 1)) (hai : InjOn a (Icc 0 1)) (hdi : InjOn d (Icc 0 1))
    (a0 : a 0 = 0) (b0 : b 0 = 0) (d0 : d 0 = 0)
    (a1 : ‖a 1‖ = 1 / 2) (b1 : ‖b 1‖ = 1 / 2) (d1 : ‖d 1‖ = 1 / 2)
    (ain : ∀ t ∈ Ico (0 : ℝ) 1, ‖a t‖ < 1 / 2) (bin : ∀ t ∈ Ico (0 : ℝ) 1, ‖b t‖ < 1 / 2)
    (din : ∀ t ∈ Ico (0 : ℝ) 1, ‖d t‖ < 1 / 2)
    (hab : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, a s = b t → s = 0 ∧ t = 0)
    (had : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, a s = d t → s = 0 ∧ t = 0)
    (hbd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, b s = d t → s = 0 ∧ t = 0)
    (Ω : Set ℂ) (p : ℂ) (hopen : IsOpen (connectedComponentIn Ω p))
    (ρ : ℝ) (hρ : 0 < ρ)
    (hnear : ∀ z, ‖z‖ < ρ → z ∉ a '' Icc 0 1 → z ∉ b '' Icc 0 1 → z ∈ Ω)
    (hdU : ∀ t ∈ Ioc (0 : ℝ) 1, d t ∈ connectedComponentIn Ω p) :
    ∀ᶠ t in 𝓝[Icc 0 1] (0 : ℝ), a t ∈ closure (connectedComponentIn Ω p) := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have ne1 : (1 : ℝ) ≠ 0 := one_ne_zero
  have h1ab : a 1 ≠ b 1 := fun h => ne1 (hab 1 h11 1 h11 h).1
  have h1ad : a 1 ≠ d 1 := fun h => ne1 (had 1 h11 1 h11 h).1
  have h1db : d 1 ≠ b 1 := fun h => ne1 (hbd 1 h11 1 h11 h.symm).1
  obtain ⟨c, hcc, hci, c0', c1', cn, cw⟩ := circle_arc a1 d1 b1 h1ad h1ab h1db
  set u : ℝ → ℂ := fun t => if t ≤ 1 / 3 then a (3 * t) else if t ≤ 2 / 3 then c (3 * t - 1)
    else d (3 - 3 * t) with hu
  have u1 : ∀ t ∈ Icc (0 : ℝ) (1 / 3), u t = a (3 * t) := fun t ht => by
    simp only [hu, if_pos ht.2]
  have u2 : ∀ t ∈ Icc (1 / 3 : ℝ) (2 / 3), u t = c (3 * t - 1) := fun t ht => by
    rcases ht.1.eq_or_lt with h | h
    · rw [u1 t ⟨by linarith, h ▸ le_rfl⟩, ← h]
      norm_num [c0']
    · simp only [hu, if_neg (not_le.2 h), if_pos ht.2]
  have u3 : ∀ t ∈ Icc (2 / 3 : ℝ) 1, u t = d (3 - 3 * t) := fun t ht => by
    rcases ht.1.eq_or_lt with h | h
    · rw [u2 t ⟨by linarith, h ▸ le_rfl⟩, ← h]
      norm_num [c1']
    · simp only [hu, if_neg (not_le.2 (show (1 : ℝ) / 3 < t by linarith)), if_neg (not_le.2 h)]
  have m1 : MapsTo (fun t : ℝ => 3 * t) (Icc 0 (1 / 3)) (Icc 0 1) := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have m3 : MapsTo (fun t : ℝ => 3 - 3 * t) (Icc (2 / 3) 1) (Icc 0 1) := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have s1 : ContinuousOn u (Icc 0 (1 / 3)) :=
    (ha.comp (continuous_const.mul continuous_id).continuousOn m1).congr u1
  have s2 : ContinuousOn u (Icc (1 / 3) (2 / 3)) :=
    (hcc.comp ((continuous_const.mul continuous_id).sub continuous_const)).continuousOn.congr u2
  have s3 : ContinuousOn u (Icc (2 / 3) 1) :=
    (hd.comp (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn m3).congr u3
  have hucont : ContinuousOn u (Icc 0 1) := by
    have h := (s1.union_of_isClosed s2 isClosed_Icc isClosed_Icc).union_of_isClosed s3
      (isClosed_Icc.union isClosed_Icc) isClosed_Icc
    rwa [Icc_union_Icc_eq_Icc (by norm_num) (by norm_num),
      Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)] at h
  have cases3 : ∀ t ∈ Ico (0 : ℝ) 1,
      (t ∈ Icc 0 (1 / 3) ∧ u t = a (3 * t)) ∨ (t ∈ Ioc (1 / 3) (2 / 3) ∧ u t = c (3 * t - 1)) ∨
        (t ∈ Ioo (2 / 3) 1 ∧ u t = d (3 - 3 * t)) := by
    intro t ht
    rcases le_or_gt t (1 / 3) with h | h
    · exact Or.inl ⟨⟨ht.1, h⟩, u1 t ⟨ht.1, h⟩⟩
    rcases le_or_gt t (2 / 3) with h' | h'
    · exact Or.inr (Or.inl ⟨⟨h, h'⟩, u2 t ⟨h.le, h'⟩⟩)
    · exact Or.inr (Or.inr ⟨⟨h', ht.2⟩, u3 t ⟨h'.le, ht.2.le⟩⟩)
  have m2 : ∀ t ∈ Ioc (1 / 3 : ℝ) (2 / 3), 3 * t - 1 ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have m3' : ∀ t ∈ Ioo (2 / 3 : ℝ) 1, 3 - 3 * t ∈ Ico (0 : ℝ) 1 ∧ 3 - 3 * t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨⟨by linarith [ht.2], by linarith [ht.1]⟩, ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩
  have ac : ∀ s ∈ Icc (0 : ℝ) (1 / 3), ∀ t ∈ Ioc (1 / 3 : ℝ) (2 / 3), a (3 * s) ≠ c (3 * t - 1) := by
    intro s hs t ht h
    have hs' := m1 hs
    have h3 : 3 * s = 1 := by
      rcases hs'.2.eq_or_lt with h3 | h3
      · exact h3
      · have := ain _ ⟨hs'.1, h3⟩
        rw [h, cn] at this
        exact absurd this (lt_irrefl _)
    rw [h3, ← c0'] at h
    have := hci h01 (m2 t ht) h
    linarith [ht.1]
  have ad : ∀ s ∈ Icc (0 : ℝ) (1 / 3), ∀ t ∈ Ioo (2 / 3 : ℝ) 1, a (3 * s) ≠ d (3 - 3 * t) := by
    intro s hs t ht h
    have := (had _ (m1 hs) _ (m3' t ht).2 h).2
    linarith [ht.2]
  have cd : ∀ s ∈ Ioc (1 / 3 : ℝ) (2 / 3), ∀ t ∈ Ioo (2 / 3 : ℝ) 1, c (3 * s - 1) ≠ d (3 - 3 * t) := by
    intro s _ t ht h
    have := din _ (m3' t ht).1
    rw [← h, cn] at this
    exact lt_irrefl _ this
  have huinj : InjOn u (Ico 0 1) := by
    intro s hs t ht h
    rcases cases3 s hs with ⟨is, es⟩ | ⟨is, es⟩ | ⟨is, es⟩ <;>
      rcases cases3 t ht with ⟨it, et⟩ | ⟨it, et⟩ | ⟨it, et⟩ <;> rw [es, et] at h
    · have := hai (m1 is) (m1 it) h
      linarith
    · exact absurd h (ac s is t it)
    · exact absurd h (ad s is t it)
    · exact absurd h.symm (ac t it s is)
    · have := hci (m2 s is) (m2 t it) h
      linarith
    · exact absurd h (cd s is t it)
    · exact absurd h.symm (ad t it s is)
    · exact absurd h.symm (cd t it s is)
    · have := hdi (m3' s is).2 (m3' t it).2 h
      linarith
  have hu01 : u 0 = u 1 := by
    rw [u1 0 ⟨le_rfl, by norm_num⟩, u3 1 ⟨by norm_num, le_rfl⟩]
    norm_num [a0, d0]
  set J : Set ℂ := u '' Icc 0 1 with hJ
  have hJJ : IsJordanCurve J := IGBlueprint.Lib.N74_1Jordan.jordan_of_loop hucont huinj hu01
  have hJc : IsClosed J := (isCompact_Icc.image_of_continuousOn hucont).isClosed
  have aJ : ∀ s ∈ Icc (0 : ℝ) 1, a s ∈ J := fun s hs => by
    have h : s / 3 ∈ Icc (0 : ℝ) (1 / 3) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    refine ⟨s / 3, ⟨h.1, by linarith [h.2]⟩, ?_⟩
    rw [u1 _ h]
    congr 1
    ring
  have dJ : ∀ s ∈ Icc (0 : ℝ) 1, d s ∈ J := fun s hs => by
    have h : 1 - s / 3 ∈ Icc (2 / 3 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    refine ⟨1 - s / 3, ⟨by linarith [h.1], h.2⟩, ?_⟩
    rw [u3 _ h]
    congr 1
    ring
  have Jof : ∀ z ∈ J, (∃ s ∈ Icc (0 : ℝ) 1, z = a s) ∨ (∃ s ∈ Icc (0 : ℝ) 1, z = c s) ∨
      (∃ s ∈ Icc (0 : ℝ) 1, z = d s) := by
    rintro z ⟨t, ht, rfl⟩
    rcases le_or_gt t (1 / 3) with h | h
    · exact Or.inl ⟨_, m1 ⟨ht.1, h⟩, u1 t ⟨ht.1, h⟩⟩
    rcases le_or_gt t (2 / 3) with h' | h'
    · exact Or.inr (Or.inl ⟨_, m2 t ⟨h, h'⟩, u2 t ⟨h.le, h'⟩⟩)
    · exact Or.inr (Or.inr ⟨_, m3 ⟨h'.le, ht.2⟩, u3 t ⟨h'.le, ht.2⟩⟩)
  have le_half : ∀ (e : ℝ → ℂ), ‖e 1‖ = 1 / 2 → (∀ t ∈ Ico (0 : ℝ) 1, ‖e t‖ < 1 / 2) →
      ∀ s ∈ Icc (0 : ℝ) 1, ‖e s‖ ≤ 1 / 2 := by
    intro e h1 hin s hs
    rcases hs.2.eq_or_lt with h | h
    · rw [h, h1]
    · exact (hin s ⟨hs.1, h⟩).le
  have Jball : J ⊆ closedBall 0 (1 / 2) := by
    intro z hz
    rw [mem_closedBall_zero_iff]
    rcases Jof z hz with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
    · exact le_half a a1 ain s hs
    · exact (cn s).le
    · exact le_half d d1 din s hs
  have bJ : ∀ t ∈ Ioc (0 : ℝ) 1, b t ∉ J := by
    intro t ht h
    have htI : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht
    rcases Jof _ h with ⟨s, hs, e⟩ | ⟨s, hs, e⟩ | ⟨s, hs, e⟩
    · exact ht.1.ne' (hab s hs t htI e.symm).2
    · rcases ht.2.eq_or_lt with h1 | h1
      · rw [h1] at e
        exact cw s hs e.symm
      · have := bin t ⟨ht.1.le, h1⟩
        rw [e, cn] at this
        exact lt_irrefl _ this
    · exact ht.1.ne' (hbd t htI s hs e).1
  obtain ⟨x₁, hx₁, x₀, hx₀, hbd1, hub, hdisj, hcov, hfr, -⟩ :=
    InteractingSLE.Foundations.Jordan.jordan_curve_components_complex hJJ
  set W := connectedComponentIn Jᶜ x₁ with hW
  set E := connectedComponentIn Jᶜ x₀ with hE
  have hWo : IsOpen W := hJc.isOpen_compl.connectedComponentIn
  have hEo : IsOpen E := hJc.isOpen_compl.connectedComponentIn
  have hWJ : W ⊆ Jᶜ := connectedComponentIn_subset _ _
  have hWc : IsConnected W := isConnected_connectedComponentIn_iff.2 hx₁
  have hWcl : W ⊆ closedBall 0 (1 / 2) := by
    have hout : IsPreconnected (closedBall (0 : ℂ) (1 / 2))ᶜ :=
      IGBlueprint.Lib.N74_1Cross.isPreconnected_compl_closedBall 0 (by norm_num)
    have hsub : (closedBall (0 : ℂ) (1 / 2))ᶜ ⊆ Jᶜ := compl_subset_compl.2 Jball
    rcases hout.subset_or_subset hWo hEo hdisj (hcov ▸ hsub) with h | h
    · refine absurd (hbd1.subset h) fun hb' => ?_
      have : IsBounded (univ : Set ℂ) := by
        rw [← union_compl_self (closedBall (0 : ℂ) (1 / 2))]
        exact isBounded_closedBall.union hb'
      exact NormedSpace.unbounded_univ ℝ ℂ this
    · intro z hz
      by_contra hn
      exact hdisj.le_bot ⟨hz, h hn⟩
  have hWb : W ⊆ ball 0 (1 / 2) := by
    have := interior_maximal hWcl hWo
    rwa [interior_closedBall _ (by norm_num : (1 / 2 : ℝ) ≠ 0)] at this
  have hbE : ∀ t ∈ Ioc (0 : ℝ) 1, b t ∈ E := by
    have hpre : IsPreconnected (b '' Ioc 0 1) := isPreconnected_Ioc.image _ (hb.mono Ioc_subset_Icc_self)
    have hsub : b '' Ioc 0 1 ⊆ Jᶜ := by
      rintro z ⟨t, ht, rfl⟩
      exact bJ t ht
    rcases hpre.subset_or_subset hWo hEo hdisj (hcov ▸ hsub) with h | h
    · have := hWb (h (mem_image_of_mem b (right_mem_Ioc.2 zero_lt_one)))
      rw [mem_ball_zero_iff, b1] at this
      exact absurd this (lt_irrefl _)
    · exact fun t ht => h (mem_image_of_mem b ht)
  have h0J : (0 : ℂ) ∈ J := a0 ▸ aJ 0 h01
  obtain ⟨-, hloc⟩ := IGBlueprint.Lib.N29_5.jordan_domain hJJ hWo hWc
    (hWb.trans (ball_subset_ball (by norm_num))) hfr
  obtain ⟨M, hM, S, hS, hWS, hSW⟩ := hloc 0 h0J (ball 0 ρ) (ball_mem_nhds 0 hρ)
  have hSΩ : S ⊆ Ω := by
    intro z hz
    obtain ⟨hzW, hzρ⟩ := hSW hz
    refine hnear z (mem_ball_zero_iff.1 hzρ) ?_ ?_
    · rintro ⟨s, hs, rfl⟩
      exact hWJ hzW (aJ s hs)
    · rintro ⟨t, ht, rfl⟩
      rcases ht.1.eq_or_lt with h | h
      · rw [← h, b0] at hzW
        exact hWJ hzW h0J
      · exact hdisj.le_bot ⟨hzW, hbE t ⟨h, ht.2⟩⟩
  have hintM : (0 : ℂ) ∈ interior M := mem_interior_iff_mem_nhds.2 hM
  have near0 : ∀ (e : ℝ → ℂ), ContinuousOn e (Icc 0 1) → e 0 = 0 →
      ∀ᶠ t in 𝓝[Icc 0 1] (0 : ℝ), e t ∈ interior M := by
    intro e he e0
    have h := (he 0 h01).tendsto
    rw [e0] at h
    exact h.eventually (isOpen_interior.mem_nhds hintM)
  have frW : ∀ z ∈ J, z ∈ closure W := fun z hz => frontier_subset_closure (hfr.symm ▸ hz)
  have hSU : S ⊆ connectedComponentIn Ω p := by
    have h1 : ∀ᶠ t in 𝓝[Ioc 0 1] (0 : ℝ), d t ∈ interior M :=
      (near0 d hd d0).filter_mono (nhdsWithin_mono _ Ioc_subset_Icc_self)
    have : (𝓝[Ioc 0 1] (0 : ℝ)).NeBot := by
      rw [nhdsWithin_Ioc_eq_nhdsGT zero_lt_one]
      infer_instance
    obtain ⟨t, htM, ht⟩ := (h1.and self_mem_nhdsWithin).exists
    obtain ⟨z, ⟨hzU, hzM⟩, hzW⟩ := mem_closure_iff.1 (frW _ (dJ t (Ioc_subset_Icc_self ht))) _
      (hopen.inter isOpen_interior) ⟨hdU t ht, htM⟩
    have hzS : z ∈ S := hWS ⟨hzW, interior_subset hzM⟩
    rw [connectedComponentIn_eq hzU]
    exact hS.subset_connectedComponentIn hzS hSΩ
  filter_upwards [near0 a ha a0, self_mem_nhdsWithin] with t htM ht
  have h1 : a t ∈ closure (interior M ∩ W) := isOpen_interior.inter_closure ⟨htM, frW _ (aJ t ht)⟩
  exact closure_mono (fun z hz => hSU (hWS ⟨hz.2, interior_subset hz.1⟩)) h1

end IGBlueprint.Tripod

end Planar

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

/-! ### From the root of `opening`, word for word -/

/-- Open rational time intervals on the two paths: at any times in them the point is visited once, and no piece before
such a time meets a piece from such a time on, of the same path or of the other one. -/
def goodTimes (x : DirectedPair) (I : Bool → ℚ × ℚ) : Prop :=
  (∀ j, (0 : ℝ) < (I j).1 ∧ ((I j).1 : ℝ) < (I j).2 ∧ ((I j).2 : ℝ) < 1) ∧
  ∀ a : Bool → ℝ, (∀ j, a j ∈ Ioo ((I j).1 : ℝ) (I j).2) → ∀ j : Bool,
    (pr x j).times ((pr x j).run (a j)) = {a j} ∧
    ∀ i : Bool, Disjoint ((pr x j).run '' Ico 0 (a j)) ((pr x i).run '' Icc (a i) 1)

/-- The index `e` sits at the good times `I`: two different lenses, two disjoint disks, and in each chart a route from the
seed to a good point of the own line, inside the disk. The receiver arcs of `e` are not used. -/
def place (e : Exp) (x : DirectedPair) (I : Bool → ℚ × ℚ) : Prop :=
  e.side false ≠ e.side true ∧
  Disjoint (points (win (Metric.ball (e.seed false) (e.radius false))))
    (points (win (Metric.ball (e.seed true) (e.radius true)))) ∧
  ∀ j : Bool, (∃ l, lensProp e x j l) ∧ (∃ u ∈ H, (lensOf e x j).liftMap u = e.logSeed j) ∧
    e.seed j ≠ 0 ∧ e.seed j ∈ points (win (Metric.ball (e.seed j) (e.radius j))) ∧
    ∃ y : ℝ, (if e.side j ≠ j then 0 < y else y < 0) ∧
      (∃ a ∈ Ioo ((I j).1 : ℝ) (I j).2, pt ((lensOf e x j).project (y : ℂ)) = (pr x j).run a) ∧
      ∃ c : ℝ → ℂ, Continuous c ∧ c 0 = chartSeed e x j ∧ c 1 = (y : ℂ) ∧ (∀ t ∈ Ico (0 : ℝ) 1, c t ∈ H) ∧
        ∀ t ∈ unitInterval, (lensOf e x j).project (c t) ∈ Metric.ball (e.seed j) (e.radius j)

/-- One ray does what the route promises. -/
def rayGood (e : Exp) (x : DirectedPair) (I : Bool → ℚ × ℚ) (j : Bool) (γ : Ray) : Prop :=
  ∃ y : ℝ, landsAt e x j γ y ∧
    (∃ a ∈ Ioo ((I j).1 : ℝ) (I j).2, pt ((lensOf e x j).project (y : ℂ)) = (pr x j).run a) ∧
    (auxPath e x j γ).finish = pt ((lensOf e x j).project (y : ℂ)) ∧
    (∃ σ ∈ Ioo (0:ℝ) 1, InjOn (auxPath e x j γ).run (Icc σ 1) ∧
      Disjoint ((auxPath e x j γ).run '' Ico 0 σ) ((auxPath e x j γ).run '' Icc σ 1)) ∧ (auxPath e x j γ).start = pt (e.seed j) ∧
    (auxPath e x j γ).openTrace ⊆ onSphere (win (Metric.ball (e.seed j) (e.radius j))) ∧
    Disjoint ((auxPath e x j γ).trace \ {(auxPath e x j γ).finish}) (x.1.trace ∪ x.2.trace) ∧
    (lensOf e x j).project (y : ℂ) ∈ Metric.ball (e.seed j) (e.radius j) ∧
    ∀ y' : ℝ, landsAt e x j γ y' →
      (Passage.ray hWin (chartSeed e x j) γ 1 0).terminalIndex y' (if 0 < y' then 0 else 1)

/-- The same experiment with other receiver arcs. The auxiliaries and their law do not change. -/
def Exp.withArc (e : Exp) (A : Bool → ℚ × ℚ) : Exp := (e.1, e.2.1, e.2.2.1, e.2.2.2.1, A)

/-! ### Helpers -/

namespace Base78

open IGBlueprint.Lib IGBlueprint.Lib.N62_7Fin IGBlueprint.Lib.N1_1J

lemma pt_value {p : Sph} (h : p ≠ pole) : pt (value p) = p := by
  obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 h
  rfl

lemma value_inj {p q : Sph} (hp : p ≠ pole) (hq : q ≠ pole) (h : value p = value q) : p = q := by
  rw [← pt_value hp, ← pt_value hq, h]

lemma continuousOn_value {f : ℝ → Sph} (hf : Continuous f) {s : Set ℝ} (h : ∀ t ∈ s, f t ≠ pole) :
    ContinuousOn (fun t => value (f t)) s := by
  intro t ht
  have h1 : ContinuousAt value (f t) := by
    obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 (h t ht)
    rw [← hz]
    exact OnePoint.continuousAt_coe.2 continuousAt_id
  exact h1.comp_continuousWithinAt hf.continuousAt.continuousWithinAt

lemma run_cont (c : Curve) : Continuous c.run := IGBlueprint.Lib.N17_2Window.continuous_run c

lemma isClosed_trace (c : Curve) : IsClosed c.trace := (isCompact_Icc.image (run_cont c)).isClosed

/-- Three arms from one point, the first two making up what is removed near the point, the third in one component of the
rest: the first arm is, near the point, in the closure of that component. -/
theorem side' (c0 c1 c2 : ℝ → ℂ) (h0 : ContinuousOn c0 (Icc 0 1)) (h1 : ContinuousOn c1 (Icc 0 1))
    (h2 : ContinuousOn c2 (Icc 0 1)) (i0 : InjOn c0 (Icc 0 1)) (i1 : InjOn c1 (Icc 0 1))
    (i2 : InjOn c2 (Icc 0 1)) (z0 : ℂ) (e0 : c0 0 = z0) (e1 : c1 0 = z0) (e2 : c2 0 = z0)
    (h01 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, c0 s = c1 t → s = 0 ∧ t = 0)
    (h02 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, c0 s = c2 t → s = 0 ∧ t = 0)
    (h12 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, c1 s = c2 t → s = 0 ∧ t = 0)
    (Ω : Set ℂ) (p : ℂ) (hΩ : IsOpen Ω) (hpΩ : p ∈ Ω) (ρ : ℝ) (hρ : 0 < ρ)
    (hnear : ∀ z, dist z z0 < ρ → z ∉ c0 '' Icc 0 1 → z ∉ c1 '' Icc 0 1 → z ∈ Ω)
    (hc2 : ∀ t ∈ Ioc (0 : ℝ) 1, c2 t ∈ connectedComponentIn Ω p) :
    ∃ η : ℝ, 0 < η ∧ ∀ s ∈ Icc (0 : ℝ) η, c0 s ∈ closure (connectedComponentIn Ω p) := by
  have h01' : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hne : ∀ c : ℝ → ℂ, InjOn c (Icc 0 1) → c 0 = z0 → 0 < ‖c 1 - z0‖ := by
    intro c hc h
    rw [norm_pos_iff, sub_ne_zero, ← h]
    exact fun he => one_ne_zero (hc h11 h01' he)
  obtain ⟨r, hr0, hrρ, hr_0, hr_1, hr_2⟩ :
      ∃ r : ℝ, 0 < r ∧ r ≤ ρ ∧ r < ‖c0 1 - z0‖ ∧ r < ‖c1 1 - z0‖ ∧ r < ‖c2 1 - z0‖ := by
    have p0 := hne c0 i0 e0
    have p1 := hne c1 i1 e1
    have p2 := hne c2 i2 e2
    refine ⟨min ρ (min (‖c0 1 - z0‖ / 2) (min (‖c1 1 - z0‖ / 2) (‖c2 1 - z0‖ / 2))),
      lt_min hρ (lt_min (by positivity) (lt_min (by positivity) (by positivity))), min_le_left _ _, ?_, ?_, ?_⟩
    · exact lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by linarith)
    · exact lt_of_le_of_lt ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) (by linarith)
    · exact lt_of_le_of_lt ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))) (by linarith)
  have hit : ∀ c : ℝ → ℂ, ContinuousOn c (Icc 0 1) → c 0 = z0 → r < ‖c 1 - z0‖ →
      ∃ T ∈ Ioc (0 : ℝ) 1, ‖c T - z0‖ = r ∧ ∀ t ∈ Ico (0 : ℝ) T, ‖c t - z0‖ < r := by
    intro c hc hc0 hc1
    set f : ℝ → ℝ := fun t => ‖c t - z0‖ with hf
    have hfc : ContinuousOn f (Icc 0 1) := (hc.sub continuousOn_const).norm
    set S := Icc (0 : ℝ) 1 ∩ f ⁻¹' Ici r with hS
    have hSc : IsCompact S :=
      isCompact_Icc.of_isClosed_subset (hfc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)
        inter_subset_left
    obtain ⟨T, hTS, hTl⟩ := hSc.exists_isLeast ⟨1, h11, hc1.le⟩
    have hf0 : f 0 = 0 := by simp [hf, hc0]
    have hlt : ∀ t ∈ Ico (0 : ℝ) T, f t < r := by
      intro t ht
      by_contra hn
      exact absurd (hTl ⟨⟨ht.1, ht.2.le.trans hTS.1.2⟩, not_lt.1 hn⟩) (not_le.2 ht.2)
    have hT0 : 0 < T := by
      refine lt_of_le_of_ne hTS.1.1 fun h => ?_
      have : r ≤ f 0 := h ▸ hTS.2
      linarith
    refine ⟨T, ⟨hT0, hTS.1.2⟩, ?_, hlt⟩
    have : r ∈ f '' Icc 0 T :=
      intermediate_value_Icc hT0.le (hfc.mono (Icc_subset_Icc_right hTS.1.2)) ⟨hf0.le.trans hr0.le, hTS.2⟩
    obtain ⟨t, ht, hft⟩ := this
    have hTt : T ≤ t := hTl ⟨⟨ht.1, ht.2.trans hTS.1.2⟩, hft.ge⟩
    rw [le_antisymm ht.2 hTt] at hft
    exact hft
  obtain ⟨T0, hT0, hn0, hin0⟩ := hit c0 h0 e0 hr_0
  obtain ⟨T1, hT1, hn1, hin1⟩ := hit c1 h1 e1 hr_1
  obtain ⟨T2, hT2, hn2, hin2⟩ := hit c2 h2 e2 hr_2
  have h2r : ((2 * r : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : (0 : ℝ) < 2 * r).ne'
  set g : ℂ ≃ₜ ℂ := (Homeomorph.addRight (-z0)).trans (Homeomorph.mulLeft₀ _ (inv_ne_zero h2r)) with hg
  have gap : ∀ z, g z = (((2 * r : ℝ) : ℂ))⁻¹ * (z - z0) := by
    intro z
    rw [sub_eq_add_neg]
    rfl
  have gn : ∀ z, ‖g z‖ = ‖z - z0‖ / (2 * r) := by
    intro z
    rw [gap, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    ring
  have gz0 : g z0 = 0 := by rw [gap, sub_self, mul_zero]
  have maps : ∀ T ∈ Ioc (0 : ℝ) 1, MapsTo (fun s => T * s) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) := by
    intro T hT s hs
    exact ⟨mul_nonneg hT.1.le hs.1, (mul_le_of_le_one_right hT.1.le hs.2).trans hT.2⟩
  have acont : ∀ (c : ℝ → ℂ) (T : ℝ), ContinuousOn c (Icc 0 1) → T ∈ Ioc (0 : ℝ) 1 →
      ContinuousOn (fun s => g (c (T * s))) (Icc 0 1) := by
    intro c T hc hT
    exact g.continuous.comp_continuousOn (hc.comp (continuous_const.mul continuous_id).continuousOn (maps T hT))
  have ainj : ∀ (c : ℝ → ℂ) (T : ℝ), InjOn c (Icc 0 1) → T ∈ Ioc (0 : ℝ) 1 →
      InjOn (fun s => g (c (T * s))) (Icc 0 1) := by
    intro c T hc hT s hs t ht h
    exact mul_left_cancel₀ hT.1.ne' (hc (maps T hT hs) (maps T hT ht) (g.injective h))
  have a1 : ∀ (c : ℝ → ℂ) (T : ℝ), ‖c T - z0‖ = r → ‖g (c (T * 1))‖ = 1 / 2 := by
    intro c T h
    rw [mul_one, gn, h]
    field_simp
  have ain : ∀ (c : ℝ → ℂ) (T : ℝ), T ∈ Ioc (0 : ℝ) 1 → (∀ t ∈ Ico (0 : ℝ) T, ‖c t - z0‖ < r) →
      ∀ t ∈ Ico (0 : ℝ) 1, ‖g (c (T * t))‖ < 1 / 2 := by
    intro c T hT h t ht
    rw [gn, div_lt_iff₀ (by positivity)]
    have := h (T * t) ⟨mul_nonneg hT.1.le ht.1, mul_lt_of_lt_one_right hT.1 ht.2⟩
    linarith
  have pair : ∀ (c c' : ℝ → ℂ) (T T' : ℝ), T ∈ Ioc (0 : ℝ) 1 → T' ∈ Ioc (0 : ℝ) 1 →
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, c s = c' t → s = 0 ∧ t = 0) →
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, g (c (T * s)) = g (c' (T' * t)) → s = 0 ∧ t = 0 := by
    intro c c' T T' hT hT' h s hs t ht he
    obtain ⟨u, v⟩ := h _ (maps T hT hs) _ (maps T' hT' ht) (g.injective he)
    exact ⟨(mul_eq_zero.1 u).resolve_left hT.1.ne', (mul_eq_zero.1 v).resolve_left hT'.1.ne'⟩
  -- the parts of the first two arms beyond the circle stay away from the point
  have far : ∀ (c : ℝ → ℂ) (T : ℝ), ContinuousOn c (Icc 0 1) → InjOn c (Icc 0 1) → c 0 = z0 →
      T ∈ Ioc (0 : ℝ) 1 → ∃ ε > 0, ∀ z, dist z z0 < ε → z ∉ c '' Icc T 1 := by
    intro c T hc hci hc0 hT
    have hcl : IsClosed (c '' Icc T 1) :=
      (isCompact_Icc.image_of_continuousOn (hc.mono (Icc_subset_Icc_left hT.1.le))).isClosed
    have hz : z0 ∈ (c '' Icc T 1)ᶜ := by
      rintro ⟨t, ht, h⟩
      have htI : t ∈ Icc (0 : ℝ) 1 := ⟨hT.1.le.trans ht.1, ht.2⟩
      have : t = 0 := hci htI h01' (h.trans hc0.symm)
      linarith [ht.1, hT.1]
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl z0 hz
    exact ⟨ε, hε, fun z h => hb (Metric.mem_ball.2 h)⟩
  obtain ⟨ε0, hε0, far0⟩ := far c0 T0 h0 i0 e0 hT0
  obtain ⟨ε1, hε1, far1⟩ := far c1 T1 h1 i1 e1 hT1
  have himg : g '' connectedComponentIn Ω p = connectedComponentIn (g '' Ω) (g p) :=
    g.image_connectedComponentIn hpΩ
  have hopen : IsOpen (connectedComponentIn (g '' Ω) (g p)) :=
    himg ▸ g.isOpenMap _ hΩ.connectedComponentIn
  set ρ' := min ε0 (min ε1 r) / (2 * r) with hρ'
  have hρ'0 : 0 < ρ' := div_pos (lt_min hε0 (lt_min hε1 hr0)) (by positivity)
  have key := IGBlueprint.Tripod.side (fun s => g (c0 (T0 * s))) (fun s => g (c1 (T1 * s)))
    (fun s => g (c2 (T2 * s))) (acont c0 T0 h0 hT0) (acont c1 T1 h1 hT1) (acont c2 T2 h2 hT2)
    (ainj c0 T0 i0 hT0) (ainj c2 T2 i2 hT2)
    (by simp only [mul_zero, e0, gz0]) (by simp only [mul_zero, e1, gz0]) (by simp only [mul_zero, e2, gz0])
    (a1 c0 T0 hn0) (a1 c1 T1 hn1) (a1 c2 T2 hn2)
    (ain c0 T0 hT0 hin0) (ain c1 T1 hT1 hin1) (ain c2 T2 hT2 hin2)
    (pair c0 c1 T0 T1 hT0 hT1 h01) (pair c0 c2 T0 T2 hT0 hT2 h02) (pair c1 c2 T1 T2 hT1 hT2 h12)
    (g '' Ω) (g p) hopen ρ' hρ'0
    (by
      intro z hz hza hzb
      set w := g.symm z with hw
      have hgw : g w = z := g.apply_symm_apply z
      have hd : dist w z0 < min ε0 (min ε1 r) := by
        rw [← hgw, gn, hρ', div_lt_div_iff_of_pos_right (by positivity)] at hz
        rwa [dist_eq_norm]
      have hnot : ∀ (c : ℝ → ℂ) (T ε : ℝ), T ∈ Ioc (0 : ℝ) 1 → (∀ z, dist z z0 < ε → z ∉ c '' Icc T 1) →
          dist w z0 < ε → z ∉ (fun s => g (c (T * s))) '' Icc 0 1 → w ∉ c '' Icc 0 1 := by
        rintro c T ε hT hfar hdw hzc ⟨t, ht, htw⟩
        rcases le_or_gt t T with h | h
        · refine hzc ⟨t / T, ⟨div_nonneg ht.1 hT.1.le, (div_le_one hT.1).2 h⟩, ?_⟩
          show g (c (T * (t / T))) = z
          rw [mul_div_cancel₀ _ hT.1.ne', htw, hgw]
        · exact hfar w hdw ⟨t, ⟨h.le, ht.2⟩, htw⟩
      refine ⟨w, hnear w (hd.trans_le (((min_le_right _ _).trans (min_le_right _ _)).trans hrρ))
        (hnot c0 T0 ε0 hT0 far0 (hd.trans_le (min_le_left _ _)) hza)
        (hnot c1 T1 ε1 hT1 far1 (hd.trans_le ((min_le_right _ _).trans (min_le_left _ _))) hzb), hgw⟩)
    (by
      intro t ht
      rw [← himg]
      refine mem_image_of_mem g (hc2 _ ⟨mul_pos hT2.1 ht.1, ?_⟩)
      exact (mul_le_of_le_one_right hT2.1.le ht.2).trans hT2.2)
  rw [← himg, ← g.image_closure] at key
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 key
  have hm : 0 < min (ε / 2) 1 := lt_min (by positivity) one_pos
  refine ⟨T0 * min (ε / 2) 1, mul_pos hT0.1 hm, fun s hs => ?_⟩
  have ht : s / T0 ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hs.1 hT0.1.le, (div_le_iff₀' hT0.1).2 (hs.2.trans
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hT0.1.le))⟩
  have htε : s / T0 < ε := by
    have : s / T0 ≤ ε / 2 :=
      (div_le_iff₀' hT0.1).2 (hs.2.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hT0.1.le))
    linarith
  have := hball ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; exact htε, ht⟩
  have h' : g (c0 (T0 * (s / T0))) ∈ g '' closure (connectedComponentIn Ω p) := this
  rw [mul_div_cancel₀ _ hT0.1.ne'] at h'
  exact (g.injective.mem_set_image).1 h'

end Base78

/-! ### The statement -/

open Base78 IGBlueprint.Lib IGBlueprint.Lib.N62_7Fin IGBlueprint.Lib.N1_1J

theorem base_of_place (e : Exp) (x : DirectedPair) (I : Bool → ℚ × ℚ) (h1 : x.1 ∈ properCurves)
    (h2 : x.2 ∈ properCurves) (ho : orderedLifts (liftA x) (liftB x) x) (hI : goodTimes x I) (hpl : place e x I)
    (γ : Ray × Ray) (hγ : ∀ j : Bool, rayGood e x I j (rayOf γ j)) :
    ∃ A : Bool → ℚ × ℚ, Base (e.withArc A) x γ := by
  unfold rayGood at hγ
  choose y hl ha hfin hs hst hot hdis hyb hgz using hγ
  choose σ hσ hσi hσd using hs
  choose a haI hpa using ha
  have hfa : ∀ j, (aux e x γ j).finish = (pr x j).run (a j) := fun j => (hfin j).trans (hpa j)
  have hse : ∀ j, simpleFrom (aux e x γ j) (σ j) := fun j => ⟨hσ j, hσi j, hσd j⟩
  -- a time of the end is met by no other time
  have hsimple : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (aux e x γ j).run t = (aux e x γ j).run 1 → t = 1 :=
    fun j t ht h => (hse j).inj t ht 1 ⟨(hσ j).2.le, le_rfl⟩ h
  have hstart : ∀ j, (aux e x γ j).run 0 = pt (e.seed j) := hst
  have hfin1 : ∀ j, (aux e x γ j).run 1 = (pr x j).run (a j) := hfa
  have hprop : ∀ j, pr x j ∈ properCurves := by
    intro j
    cases j
    exacts [h1, h2]
  have ha0 : ∀ j, 0 < a j := fun j => (hI.1 j).1.trans (haI j).1
  have ha1 : ∀ j, a j < 1 := fun j => (haI j).2.trans (hI.1 j).2.2
  have haU : ∀ j, a j ∈ Icc (0 : ℝ) 1 := fun j => ⟨(ha0 j).le, (ha1 j).le⟩
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  -- the paths visit the pole at time one only
  have hpole : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (pr x j).run t = pole → t = 1 := by
    intro j t ht h
    obtain ⟨hs0, -, hd⟩ := hprop j
    by_contra hn
    rcases ht.1.eq_or_lt with h0 | h0
    · rw [← h0] at h
      exact OnePoint.coe_ne_infty 0 (hs0.symm.trans h)
    · exact disjoint_left.1 hd (mem_image_of_mem _ ⟨h0, lt_of_le_of_ne ht.2 hn⟩) (Or.inr h)
  have hne_pole : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, t < 1 → (pr x j).run t ≠ pole :=
    fun j t ht h1 h => h1.ne (hpole j t ht h)
  -- good times are visited once
  have honce : ∀ j, ∀ b ∈ Ioo ((I j).1 : ℝ) (I j).2, ∀ t ∈ Icc (0 : ℝ) 1,
      (pr x j).run t = (pr x j).run b → t = b := by
    intro j b hb t ht h
    have hv : ∀ i, Function.update a j b i ∈ Ioo ((I i).1 : ℝ) (I i).2 := by
      intro i
      by_cases hij : i = j
      · subst hij
        rwa [Function.update_self]
      · rw [Function.update_of_ne hij]
        exact haI i
    have h2 := (hI.2 _ hv j).1
    rw [Function.update_self] at h2
    have : t ∈ (pr x j).times ((pr x j).run b) := ⟨ht, h⟩
    rw [h2] at this
    exact this
  have hD : ∀ j i : Bool, ∀ b ∈ Ioo ((I j).1 : ℝ) (I j).2, ∀ c ∈ Ioo ((I i).1 : ℝ) (I i).2, (i = j → b = c) →
      Disjoint ((pr x j).run '' Ico 0 b) ((pr x i).run '' Icc c 1) := by
    intro j i b hb c hc hbc
    set v := Function.update (Function.update a i c) j b with hv
    have hvj : v j = b := Function.update_self ..
    have hvi : v i = c := by
      by_cases hij : i = j
      · rw [hij, hvj]
        exact hbc hij
      · rw [hv, Function.update_of_ne hij, Function.update_self]
    have hvm : ∀ k, v k ∈ Ioo ((I k).1 : ℝ) (I k).2 := by
      intro k
      by_cases hkj : k = j
      · rw [hkj, hvj]
        exact hb
      by_cases hki : k = i
      · rw [hki, hvi]
        exact hc
      rw [hv, Function.update_of_ne hkj, Function.update_of_ne hki]
      exact haI k
    have := (hI.2 v hvm j).2 i
    rwa [hvj, hvi] at this
  have hpaths : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (pr x j).run t ∈ x.1.trace ∪ x.2.trace := by
    intro j t ht
    cases j
    exacts [Or.inl (mem_image_of_mem _ ht), Or.inr (mem_image_of_mem _ ht)]
  have hoff : ∀ j, ∀ z ∈ (aux e x γ j).trace, z ∈ x.1.trace ∪ x.2.trace → z = (aux e x γ j).finish := by
    intro j z hz hp
    by_contra hn
    exact disjoint_left.1 (hdis j) ⟨hz, hn⟩ hp
  have hin : ∀ j, ∀ z ∈ (aux e x γ j).trace, z ≠ (aux e x γ j).finish →
      z ∈ onSphere (win (Metric.ball (e.seed j) (e.radius j))) := by
    rintro j z ⟨t, ht, rfl⟩ hn
    rcases ht.1.eq_or_lt with h0 | h0
    · rw [← h0, hstart]
      exact mem_image_of_mem pt (hpl.2.2 j).2.2.2.1
    rcases ht.2.eq_or_lt with h1' | h1'
    · exact absurd (by rw [h1']; rfl) hn
    exact hot j (mem_image_of_mem _ ⟨h0, h1'⟩)
  have haux_pole : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (aux e x γ j).run t ≠ pole := by
    intro j t ht h
    rcases ht.2.eq_or_lt with h1' | h1'
    · rw [h1', hfin1] at h
      exact hne_pole j _ (haU j) (ha1 j) h
    have hz : (aux e x γ j).run t ≠ (aux e x γ j).finish := fun hc =>
      h1'.ne (hsimple j t ht hc)
    obtain ⟨w, -, hw⟩ := hin j _ (mem_image_of_mem _ ht) hz
    exact OnePoint.coe_ne_infty w (hw.trans h)
  -- the meeting points of the two colours are apart
  have hfin_ne : ∀ j, (pr x j).run (a j) ∉ (pr x (!j)).run '' Icc (a (!j)) 1 := by
    intro j
    obtain ⟨b, hab, hb⟩ := exists_between (haI j).2
    have hd := hD j (!j) b ⟨(haI j).1.trans hab, hb⟩ (a (!j)) (haI _) (fun h => by cases j <;> cases h)
    exact disjoint_left.1 hd (mem_image_of_mem _ ⟨(ha0 j).le, hab⟩)
  have hauxd : ∀ j, Disjoint (aux e x γ j).trace (aux e x γ (!j)).trace := by
    intro j
    rw [disjoint_left]
    intro z hz hz'
    by_cases hp : z ∈ x.1.trace ∪ x.2.trace
    · have u := hoff j z hz hp
      have v := hoff (!j) z hz' hp
      refine hfin_ne j ⟨a (!j), ⟨le_rfl, (ha1 _).le⟩, ?_⟩
      rw [← hfa, ← hfa, ← u, ← v]
    · have u := hin j z hz (fun h => hp (by rw [h, hfa]; exact hpaths j _ (haU j)))
      have v := hin (!j) z hz' (fun h => hp (by rw [h, hfa]; exact hpaths _ _ (haU _)))
      obtain ⟨w, hw, rfl⟩ := u
      obtain ⟨w', hw', hww⟩ := v
      rw [OnePoint.coe_injective hww] at hw'
      cases j
      · exact disjoint_left.1 hpl.2.1 hw hw'
      · exact disjoint_left.1 hpl.2.1 hw' hw
  have harrive : ∀ j, arrive e x γ j = a j := by
    intro j
    have : {t | t ∈ unitInterval ∧ (pr x j).run t ∈ ({(aux e x γ j).finish} : Set Sph)} = {a j} := by
      ext t
      constructor
      · rintro ⟨ht, h⟩
        rw [mem_singleton_iff, hfa] at h
        exact honce j _ (haI j) t ht h
      · rintro rfl
        exact ⟨haU j, (hfa j).symm⟩
    unfold arrive Curve.firstTime
    rw [this, csInf_pair]
    exact min_eq_right (ha1 j).le
  -- the observed lines
  set f : Bool → ℝ → Sph := fun j s => (pr x j).run (a j + (1 - a j) * s) with hf
  set T : Bool → Curve := fun j => (pr x j).part (a j) 1 with hT
  have hfc : ∀ j, Continuous (f j) := fun j =>
    (run_cont _).comp (continuous_const.add (continuous_const.mul continuous_id))
  have hjoin : ∀ j, (aux e x γ j).finish = (T j).start := by
    intro j
    rw [hfa, hT]
    exact (part_start _ _ _).symm
  set F : Bool → ℝ → Sph := fun j => joinF (aux e x γ j) (T j) with hF
  have hFc : ∀ j, Continuous (F j) := fun j => continuous_joinF (hjoin j)
  have hline : ∀ j, line e x γ j = Curve.ofFun (F j) := by
    intro j
    unfold line
    rw [harrive]
    rfl
  have hψ : ∀ j, ∃ ψ, Clocked (f j) ψ := fun j => exists_clocked (hfc j).continuousOn
  choose ψ hψ using hψ
  have hφ : ∀ j, ∃ φ, Clocked (F j) φ := fun j => exists_clocked (hFc j).continuousOn
  choose φ hφ using hφ
  have hTrun : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, (T j).run (ψ j s) = f j s := fun j s hs => (hψ j).run s hs
  have hrun : ∀ j, ∀ u ∈ Icc (0 : ℝ) 1, (line e x γ j).run (φ j u) = F j u := by
    intro j u hu
    rw [hline]
    exact (hφ j).run u hu
  have hF1 : ∀ j u, u ≤ 1 / 2 → F j u = (aux e x γ j).run (2 * u) := fun j u hu => if_pos hu
  have hF2 : ∀ j u, 1 / 2 < u → F j u = (T j).run (2 * u - 1) := fun j u hu => if_neg (not_le.2 hu)
  have htr : ∀ j, (line e x γ j).trace = (aux e x γ j).trace ∪ (pr x j).run '' Icc (a j) 1 := by
    intro j
    unfold line
    rw [harrive, IGBlueprint.Lib.N42_1JoinGeometry.trace_join (hjoin j),
      IGBlueprint.Lib.N15_1.trace_part _ (ha0 j).le (ha1 j).le le_rfl]
  have hfmem : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, a j + (1 - a j) * s ∈ Icc (0 : ℝ) 1 := by
    intro j s hs
    have h1' := ha1 j
    have h0' := ha0 j
    constructor
    · nlinarith [hs.1]
    · nlinarith [hs.2]
  have hψs : ∀ j, ∀ r ∈ Icc (0 : ℝ) 1, ∃ s ∈ Icc (0 : ℝ) 1, ψ j s = r := fun j r hr => (hψ j).surj hr
  -- the region
  set K : Set Sph := (line e x γ false).trace ∪ (line e x γ true).trace with hK
  set U : Set Sph := connectedComponentIn Kᶜ (pt 0) with hU
  have hKj : ∀ j z, z ∈ K ↔ z ∈ (line e x γ j).trace ∨ z ∈ (line e x γ (!j)).trace := by
    intro j z
    cases j
    · exact Iff.rfl
    · exact Or.comm
  have hKc : IsClosed K := (isClosed_trace _).union (isClosed_trace _)
  have hbefore : ∀ j, (pr x j).run '' Ico 0 (a j) ⊆ Kᶜ := by
    rintro j z ⟨b, hb, rfl⟩ hz
    have hbU : b ∈ Icc (0 : ℝ) 1 := ⟨hb.1, hb.2.le.trans (ha1 j).le⟩
    have hz' : (pr x j).run b ∈ (pr x j).run '' Ico 0 (a j) := mem_image_of_mem _ hb
    have nown : (pr x j).run b ∉ (pr x j).run '' Icc (a j) 1 :=
      disjoint_left.1 (hD j j _ (haI j) _ (haI j) fun _ => rfl) hz'
    have noth : (pr x j).run b ∉ (pr x (!j)).run '' Icc (a (!j)) 1 :=
      disjoint_left.1 (hD j (!j) _ (haI j) _ (haI _) (fun h => by cases j <;> cases h)) hz'
    rcases (hKj j _).1 hz with h | h
    · rw [htr] at h
      rcases h with h | h
      · have e1 := hoff j _ h (hpaths j b hbU)
        rw [hfa] at e1
        exact hb.2.ne (honce j _ (haI j) b hbU e1)
      · exact nown h
    · rw [htr] at h
      rcases h with h | h
      · have e1 := hoff (!j) _ h (hpaths j b hbU)
        rw [hfa] at e1
        exact noth ⟨a (!j), ⟨le_rfl, (ha1 _).le⟩, e1.symm⟩
      · exact noth h
  have hstart0 : ∀ j, (pr x j).run 0 = pt 0 := fun j => (hprop j).1
  have hbeforeU : ∀ j, (pr x j).run '' Ico 0 (a j) ⊆ U := by
    intro j
    exact (isPreconnected_Ico.image _ (run_cont _).continuousOn).subset_connectedComponentIn
      ⟨0, ⟨le_rfl, ha0 j⟩, hstart0 j⟩ (hbefore j)
  have hfinish : ∀ j, (line e x γ j).finish = pole := by
    intro j
    rw [hline, (hφ j).finish, hF2 j 1 (by norm_num), show (2 : ℝ) * 1 - 1 = 1 by norm_num]
    exact (part_finish _ _ _).trans (hprop j).2.1
  have htimes_pole : ∀ j, (line e x γ j).times pole = {1} := by
    intro j
    ext t
    constructor
    · rintro ⟨ht, h⟩
      obtain ⟨u, hu, rfl⟩ := (hφ j).surj ht
      rw [hrun j u hu] at h
      rcases le_or_gt u (1 / 2) with hu2 | hu2
      · rw [hF1 j u hu2] at h
        exact absurd h (haux_pole j _ ⟨by linarith [hu.1], by linarith⟩)
      · rw [hF2 j u hu2] at h
        obtain ⟨s, hs', hsu⟩ := hψs j (2 * u - 1) ⟨by linarith, by linarith [hu.2]⟩
        rw [← hsu, hTrun j s hs'] at h
        have h1' := hpole j _ (hfmem j s hs') h
        have hs1 : s = 1 := by
          have : (1 - a j) * (s - 1) = 0 := by linear_combination h1'
          rcases mul_eq_zero.1 this with h | h
          · linarith [ha1 j]
          · linarith
        rw [hs1, (hψ j).toClk.one] at hsu
        have : u = 1 := by linarith
        rw [this, (hφ j).toClk.one]
        rfl
    · rintro rfl
      exact ⟨h11, hfinish j⟩
  -- the receiver arcs
  have harc : ∀ j, ∃ q : ℚ × ℚ,
      (aux e x γ j).finish ∈ (line e x γ j).run '' Ioo (q.1 : ℝ) q.2 ∧
      Icc (q.1 : ℝ) q.2 ⊆ Ioo 0 1 ∧
      Disjoint ((line e x γ j).run '' Ioo (q.1 : ℝ) q.2) (line e x γ (!j)).trace ∧
      (∀ τ ∈ Ioo (q.1 : ℝ) q.2, (line e x γ j).times ((line e x γ j).run τ) = {τ}) ∧
      (line e x γ j).run '' Ioo (q.1 : ℝ) q.2 ⊆ frontier U ∧
      (line e x γ j).run '' Icc 0 (q.2 : ℝ) ⊆ onSphere (win (Metric.ball (e.seed j) (e.radius j))) := by
    intro j
    set b := a j with hb
    have hbI : b ∈ Ioo ((I j).1 : ℝ) (I j).2 := haI j
    have hbI1 := hbI.1
    have hbI2 := hbI.2
    have hI1 := (hI.1 j).1
    have hI2 := (hI.1 j).2.2
    set δ := ((I j).2 - b) / 2 with hδ
    set δ' := (b - (I j).1) / 2 with hδ'
    have hδ0 : 0 < δ := by rw [hδ]; linarith
    have hδ'0 : 0 < δ' := by rw [hδ']; linarith
    have hb1 : b < 1 := ha1 j
    have hb0 : 0 < b := ha0 j
    set κ : ℝ := 1 - σ j with hκ
    have hσ0 : 0 < σ j := (hσ j).1
    have hκ0 : 0 < κ := by rw [hκ]; linarith [(hσ j).2]
    have hκ1 : κ < 1 := by rw [hκ]; linarith
    set c0 : ℝ → ℂ := fun s => value ((aux e x γ j).run (1 - κ * s)) with hc0
    set c1 : ℝ → ℂ := fun s => value ((pr x j).run (b + δ * s)) with hc1
    set c2 : ℝ → ℂ := fun s => value ((pr x j).run (b - δ' * s)) with hc2
    have m0' : ∀ s ∈ Icc (0 : ℝ) 1, 1 - κ * s ∈ Icc (σ j) 1 := by
      intro s hs
      have u : κ * s ≤ κ := mul_le_of_le_one_right hκ0.le hs.2
      have v : 0 ≤ κ * s := mul_nonneg hκ0.le hs.1
      exact ⟨by rw [hκ] at u ⊢; linarith, by linarith⟩
    have m0 : ∀ s ∈ Icc (0 : ℝ) 1, 1 - κ * s ∈ Icc (0 : ℝ) 1 := fun s hs =>
      ⟨hσ0.le.trans (m0' s hs).1, (m0' s hs).2⟩
    have m1 : ∀ s ∈ Icc (0 : ℝ) 1, b + δ * s ∈ Ioo ((I j).1 : ℝ) (I j).2 := by
      intro s hs
      have u : δ * s ≤ δ := mul_le_of_le_one_right hδ0.le hs.2
      have v : 0 ≤ δ * s := mul_nonneg hδ0.le hs.1
      exact ⟨by linarith, by rw [hδ] at u ⊢; linarith⟩
    have m2 : ∀ s ∈ Icc (0 : ℝ) 1, b - δ' * s ∈ Ioo ((I j).1 : ℝ) (I j).2 := by
      intro s hs
      have u : δ' * s ≤ δ' := mul_le_of_le_one_right hδ'0.le hs.2
      have v : 0 ≤ δ' * s := mul_nonneg hδ'0.le hs.1
      exact ⟨by rw [hδ'] at u ⊢; linarith, by linarith⟩
    have mU : ∀ t ∈ Ioo ((I j).1 : ℝ) (I j).2, t ∈ Icc (0 : ℝ) 1 ∧ t < 1 := fun t ht =>
      ⟨⟨(hI1.trans ht.1).le, (ht.2.trans hI2).le⟩, ht.2.trans hI2⟩
    have n0 : ∀ s ∈ Icc (0 : ℝ) 1, (aux e x γ j).run (1 - κ * s) ≠ pole := fun s hs => haux_pole j _ (m0 s hs)
    have n1 : ∀ s ∈ Icc (0 : ℝ) 1, (pr x j).run (b + δ * s) ≠ pole := fun s hs =>
      hne_pole j _ (mU _ (m1 s hs)).1 (mU _ (m1 s hs)).2
    have n2 : ∀ s ∈ Icc (0 : ℝ) 1, (pr x j).run (b - δ' * s) ≠ pole := fun s hs =>
      hne_pole j _ (mU _ (m2 s hs)).1 (mU _ (m2 s hs)).2
    have nb : (pr x j).run b ≠ pole := hne_pole j _ (haU j) hb1
    set z0 := value ((pr x j).run b) with hz0
    have pz0 : pt z0 = (pr x j).run b := pt_value nb
    have cc0 : ContinuousOn c0 (Icc 0 1) :=
      continuousOn_value ((run_cont _).comp (continuous_const.sub (continuous_const.mul continuous_id))) n0
    have cc1 : ContinuousOn c1 (Icc 0 1) :=
      continuousOn_value ((run_cont _).comp (continuous_const.add (continuous_const.mul continuous_id))) n1
    have cc2 : ContinuousOn c2 (Icc 0 1) :=
      continuousOn_value ((run_cont _).comp (continuous_const.sub (continuous_const.mul continuous_id))) n2
    have i0 : InjOn c0 (Icc 0 1) := by
      intro s hs t ht h
      have := (hse j).inj _ (m0 s hs) _ (m0' t ht) (value_inj (n0 s hs) (n0 t ht) h)
      exact mul_left_cancel₀ hκ0.ne' (by linarith)
    have i1 : InjOn c1 (Icc 0 1) := by
      intro s hs t ht h
      have := honce j _ (m1 t ht) _ (mU _ (m1 s hs)).1 (value_inj (n1 s hs) (n1 t ht) h)
      exact mul_left_cancel₀ hδ0.ne' (by linarith)
    have i2 : InjOn c2 (Icc 0 1) := by
      intro s hs t ht h
      have := honce j _ (m2 t ht) _ (mU _ (m2 s hs)).1 (value_inj (n2 s hs) (n2 t ht) h)
      exact mul_left_cancel₀ hδ'0.ne' (by linarith)
    have e0 : c0 0 = z0 := by
      show value ((aux e x γ j).run (1 - κ * 0)) = z0
      rw [mul_zero, sub_zero, hfin1]
    have e1 : c1 0 = z0 := by
      show value ((pr x j).run (b + δ * 0)) = z0
      rw [mul_zero, add_zero]
    have e2 : c2 0 = z0 := by
      show value ((pr x j).run (b - δ' * 0)) = z0
      rw [mul_zero, sub_zero]
    -- the auxiliary meets its path only at its end
    have haux_path : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo ((I j).1 : ℝ) (I j).2,
        (aux e x γ j).run (1 - κ * s) = (pr x j).run t → s = 0 ∧ t = b := by
      intro s hs t ht h
      have h3 := hoff j ((aux e x γ j).run (1 - κ * s)) (mem_image_of_mem _ (m0 s hs))
        (h ▸ hpaths j _ (mU t ht).1)
      have h4 := hsimple j _ (m0 s hs) h3
      refine ⟨(mul_eq_zero.1 (show κ * s = 0 by linarith)).resolve_left hκ0.ne', ?_⟩
      rw [h3, hfa] at h
      exact honce j b hbI t (mU t ht).1 h.symm
    have p01 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, c0 s = c1 t → s = 0 ∧ t = 0 := by
      intro s hs t ht h
      obtain ⟨u, v⟩ := haux_path s hs _ (m1 t ht) (value_inj (n0 s hs) (n1 t ht) h)
      exact ⟨u, (mul_eq_zero.1 (show δ * t = 0 by linarith)).resolve_left hδ0.ne'⟩
    have p02 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, c0 s = c2 t → s = 0 ∧ t = 0 := by
      intro s hs t ht h
      obtain ⟨u, v⟩ := haux_path s hs _ (m2 t ht) (value_inj (n0 s hs) (n2 t ht) h)
      exact ⟨u, (mul_eq_zero.1 (show δ' * t = 0 by linarith)).resolve_left hδ'0.ne'⟩
    have p12 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, c1 s = c2 t → s = 0 ∧ t = 0 := by
      intro s hs t ht h
      have := honce j _ (m1 s hs) _ (mU _ (m2 t ht)).1 (value_inj (n1 s hs) (n2 t ht) h).symm
      have u : 0 ≤ δ * s := mul_nonneg hδ0.le hs.1
      have v : 0 ≤ δ' * t := mul_nonneg hδ'0.le ht.1
      exact ⟨(mul_eq_zero.1 (show δ * s = 0 by linarith)).resolve_left hδ0.ne',
        (mul_eq_zero.1 (show δ' * t = 0 by linarith)).resolve_left hδ'0.ne'⟩
    -- the finite complement of the two lines
    set Ω : Set ℂ := pt ⁻¹' Kᶜ with hΩ
    have hΩo : IsOpen Ω := hKc.isOpen_compl.preimage OnePoint.continuous_coe
    have pc2 : ∀ t ∈ Icc (0 : ℝ) 1, pt (c2 t) = (pr x j).run (b - δ' * t) := fun t ht => pt_value (n2 t ht)
    have c2U : ∀ t ∈ Ioc (0 : ℝ) 1, pt (c2 t) ∈ U := by
      intro t ht
      have htI := Ioc_subset_Icc_self ht
      rw [pc2 t htI]
      refine hbeforeU j (mem_image_of_mem _ ⟨(mU _ (m2 t htI)).1.1, ?_⟩)
      rw [← hb]
      linarith [mul_pos hδ'0 ht.1]
    have c2Ω : ∀ t ∈ Ioc (0 : ℝ) 1, c2 t ∈ Ω := fun t ht =>
      show pt (c2 t) ∈ Kᶜ from connectedComponentIn_subset _ _ (c2U t ht)
    have h1m : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨one_pos, le_rfl⟩
    set p := c2 1 with hp
    have c2comp : ∀ t ∈ Ioc (0 : ℝ) 1, c2 t ∈ connectedComponentIn Ω p := by
      intro t ht
      refine (isPreconnected_Ioc.image c2 (cc2.mono Ioc_subset_Icc_self)).subset_connectedComponentIn
        (mem_image_of_mem c2 h1m) ?_ (mem_image_of_mem c2 ht)
      rintro z ⟨s, hs, rfl⟩
      exact c2Ω s hs
    have compU : ∀ z ∈ closure (connectedComponentIn Ω p), pt z ∈ closure U := by
      intro z hz
      have hsub : pt '' connectedComponentIn Ω p ⊆ U := by
        have h3 : pt '' connectedComponentIn Ω p ⊆ connectedComponentIn Kᶜ (pt p) := by
          refine (isPreconnected_connectedComponentIn.image pt
            OnePoint.continuous_coe.continuousOn).subset_connectedComponentIn
            (mem_image_of_mem pt (mem_connectedComponentIn (c2Ω 1 h1m))) ?_
          rintro w ⟨v, hv, rfl⟩
          exact (connectedComponentIn_subset _ _ hv : v ∈ Ω)
        rwa [← connectedComponentIn_eq (c2U 1 h1m)] at h3
      exact closure_mono hsub (image_closure_subset_closure_image OnePoint.continuous_coe
        (mem_image_of_mem pt hz))
    -- away from the two first arms nothing of the lines is near the point
    set K' : Set Sph := (line e x γ (!j)).trace ∪ (pr x j).run '' Icc (b + δ) 1 ∪
      (aux e x γ j).run '' Icc 0 (σ j) with hK'
    have hK'c : IsClosed K' := ((isClosed_trace _).union (isCompact_Icc.image (run_cont _)).isClosed).union
      (isCompact_Icc.image (run_cont _)).isClosed
    have hbδ : b + δ ∈ Ioo ((I j).1 : ℝ) (I j).2 := by
      have := m1 1 h11
      rwa [mul_one] at this
    have hother : (pr x j).run b ∉ (line e x γ (!j)).trace := by
      intro h
      rw [htr] at h
      rcases h with h | h
      · have e3 := hoff (!j) _ h (hpaths j b (haU j))
        rw [hfa] at e3
        exact hfin_ne j ⟨a (!j), ⟨le_rfl, (ha1 _).le⟩, e3.symm⟩
      · exact hfin_ne j h
    have hz0K' : pt z0 ∉ K' := by
      rw [pz0]
      rintro ((h | ⟨t, ht, h⟩) | ⟨t, ht, h⟩)
      · exact hother h
      · have htU : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
        have := honce j b hbI t htU h
        linarith [ht.1]
      · have htU : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans (hσ j).2.le⟩
        have := hsimple j t htU (h.trans (hfin1 j).symm)
        linarith [ht.2, (hσ j).2]
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 (hK'c.isOpen_compl.preimage OnePoint.continuous_coe) z0 hz0K'
    have hnear : ∀ z, dist z z0 < ρ → z ∉ c0 '' Icc 0 1 → z ∉ c1 '' Icc 0 1 → z ∈ Ω := by
      intro z hz hz0' hz1' hzK
      have hz' : pt z ∉ K' := hball (Metric.mem_ball.2 hz)
      rcases (hKj j _).1 hzK with h | h
      · rw [htr] at h
        rcases h with ⟨t, ht, h⟩ | ⟨t, ht, h⟩
        · rcases le_or_gt t (σ j) with h' | h'
          · exact hz' (Or.inr ⟨t, ⟨ht.1, h'⟩, h⟩)
          refine hz0' ⟨(1 - t) / κ, ⟨div_nonneg (by linarith [ht.2]) hκ0.le,
            (div_le_one hκ0).2 (by rw [hκ]; linarith)⟩, ?_⟩
          show value ((aux e x γ j).run (1 - κ * ((1 - t) / κ))) = z
          rw [mul_div_cancel₀ _ hκ0.ne', sub_sub_cancel, h]
          rfl
        · rcases le_or_gt t (b + δ) with h' | h'
          · have htb : b ≤ t := ht.1
            refine hz1' ⟨(t - b) / δ, ⟨div_nonneg (by linarith) hδ0.le, (div_le_one hδ0).2 (by linarith)⟩, ?_⟩
            show value ((pr x j).run (b + δ * ((t - b) / δ))) = z
            rw [mul_div_cancel₀ _ hδ0.ne', add_sub_cancel, h]
            rfl
          · exact hz' (Or.inl (Or.inr ⟨t, ⟨h'.le, ht.2⟩, h⟩))
      · exact hz' (Or.inl (Or.inl h))
    have hpΩ : p ∈ Ω := c2Ω 1 h1m
    obtain ⟨η0, hη0, near0⟩ := side' c0 c1 c2 cc0 cc1 cc2 i0 i1 i2 z0 e0 e1 e2 p01 p02 p12 Ω p hΩo hpΩ ρ hρ
      hnear c2comp
    obtain ⟨η1, hη1, near1⟩ := side' c1 c0 c2 cc1 cc0 cc2 i1 i0 i2 z0 e1 e0 e2
      (fun s hs t ht h => (p01 t ht s hs h.symm).symm) p12 p02 Ω p hΩo hpΩ ρ hρ
      (fun z hz u v => hnear z hz v u) c2comp
    -- the window of the clock of the join
    have h1b : 0 < 1 - b := by linarith
    set s1 := min (η1 * δ / (1 - b)) (min (δ / (1 - b)) (1 / 2)) with hs1
    have hs10 : 0 < s1 := lt_min (by positivity) (lt_min (by positivity) (by norm_num))
    have hs1h : s1 ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
    have hs1U : s1 ∈ Icc (0 : ℝ) 1 := ⟨hs10.le, hs1h.trans (by norm_num)⟩
    have hs1a : (1 - b) * s1 ≤ η1 * δ := (le_div_iff₀' h1b).1 (min_le_left _ _)
    have hs1b : (1 - b) * s1 ≤ δ := (le_div_iff₀' h1b).1 ((min_le_right _ _).trans (min_le_left _ _))
    have hψ0 : ψ j 0 = 0 := (hψ j).toClk.zero
    have hψ1 : ψ j s1 ∈ Icc (0 : ℝ) 1 := (hψ j).maps hs1U
    have hf0 : f j 0 = (pr x j).run b := by
      show (pr x j).run (a j + (1 - a j) * 0) = _
      rw [mul_zero, add_zero]
    have hfs : ∀ s, f j s = (pr x j).run (b + (1 - b) * s) := fun s => rfl
    have hfb : ∀ s ∈ Icc (0 : ℝ) 1, f j s = (pr x j).run b → s = 0 := by
      intro s hs h
      have := honce j b hbI _ (hfmem j s hs) h
      exact (mul_eq_zero.1 (show (1 - b) * s = 0 by rw [hb] at this ⊢; linarith)).resolve_left h1b.ne'
    have hψpos : 0 < ψ j s1 := by
      refine lt_of_le_of_ne hψ1.1 fun h => hs10.ne' (hfb s1 hs1U ?_)
      rw [← hTrun j s1 hs1U, ← h, ← hψ0, hTrun j 0 h01, hf0]
    set um := max (max (1 / 4) (σ j / 2)) (1 / 2 - η0 * κ / 2) with hum
    set up := 1 / 2 + ψ j s1 / 2 with hup
    have um4 : 1 / 4 ≤ um := (le_max_left _ _).trans (le_max_left _ _)
    have umσ : σ j / 2 ≤ um := (le_max_right _ _).trans (le_max_left _ _)
    have umη : 1 / 2 - η0 * κ / 2 ≤ um := le_max_right _ _
    have um2 : um < 1 / 2 := max_lt (max_lt (by norm_num) (by linarith [(hσ j).2]))
      (by linarith [mul_pos hη0 hκ0])
    have up2 : 1 / 2 < up := by rw [hup]; linarith
    have up1 : up ≤ 1 := by rw [hup]; linarith [hψ1.2]
    have umU : um ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have upU : up ∈ Icc (0 : ℝ) 1 := ⟨by linarith, up1⟩
    have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have JU : ∀ u ∈ Icc um up, u ∈ Icc (0 : ℝ) 1 := fun u hu => ⟨umU.1.trans hu.1, hu.2.trans up1⟩
    -- beyond the junction
    have beyond : ∀ u ∈ Icc um up, 1 / 2 < u → ∃ s ∈ Icc (0 : ℝ) s1, ψ j s = 2 * u - 1 ∧ 0 < s ∧
        F j u = (pr x j).run (b + (1 - b) * s) ∧ b + (1 - b) * s ∈ Ioo ((I j).1 : ℝ) (I j).2 := by
      intro u hu hu2
      have h3 : 2 * u - 1 ∈ Icc (ψ j 0) (ψ j s1) := by
        rw [hψ0]
        have := hu.2
        rw [hup] at this
        exact ⟨by linarith, by linarith⟩
      obtain ⟨s, hs, hsu⟩ := intermediate_value_Icc hs10.le
        ((hψ j).toClk.cont.mono (Icc_subset_Icc_right hs1U.2)) h3
      have hsU : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans hs1U.2⟩
      have hs0 : 0 < s := by
        refine lt_of_le_of_ne hs.1 fun h => ?_
        rw [← h, hψ0] at hsu
        linarith
      refine ⟨s, hs, hsu, hs0, ?_, ?_⟩
      · rw [hF2 j u hu2, ← hsu, hTrun j s hsU, hfs]
      · have u1 : (1 - b) * s ≤ δ := (mul_le_mul_of_nonneg_left hs.2 h1b.le).trans hs1b
        have u0 : 0 ≤ (1 - b) * s := mul_nonneg h1b.le hs.1
        exact ⟨by linarith, by rw [hδ] at u1; linarith⟩
    -- the clock of the join is injective on the window
    have inj : ∀ u ∈ Icc um up, ∀ u' ∈ Icc (0 : ℝ) 1, F j u' = F j u → u' = u := by
      intro u hu u' hu' h
      have past : 1 / 2 < u' → ∃ s ∈ Icc (0 : ℝ) 1, ψ j s = 2 * u' - 1 ∧ F j u' = f j s := by
        intro h2'
        obtain ⟨s, hs, hsu⟩ := hψs j (2 * u' - 1) ⟨by linarith, by linarith [hu'.2]⟩
        exact ⟨s, hs, hsu, by rw [hF2 j u' h2', ← hsu, hTrun j s hs]⟩
      rcases le_or_gt u (1 / 2) with hu2 | hu2
      · have h2u : 2 * u ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hu.1], by linarith⟩
        rcases le_or_gt u' (1 / 2) with hv | hv
        · rw [hF1 j u hu2, hF1 j u' hv] at h
          have := (hse j).inj (2 * u') ⟨by linarith [hu'.1], by linarith⟩ (2 * u)
            ⟨by linarith [hu.1], h2u.2⟩ h
          linarith
        · obtain ⟨s, hs, hsu, e3⟩ := past hv
          rw [e3, hF1 j u hu2, hfs] at h
          have h3 := hoff j ((aux e x γ j).run (2 * u)) (mem_image_of_mem _ h2u)
            (h ▸ hpaths j _ (hfmem j s hs))
          rw [h3, hfa, ← hb, ← hfs] at h
          have hs0 := hfb s hs h
          rw [hs0, hψ0] at hsu
          linarith
      · obtain ⟨s, hs, hsu, hs0, e3, hI3⟩ := beyond u hu hu2
        have hsU : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans hs1U.2⟩
        rcases le_or_gt u' (1 / 2) with hv | hv
        · have h2u : 2 * u' ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hu'.1], by linarith⟩
          rw [e3, hF1 j u' hv] at h
          have h3 := hoff j ((aux e x γ j).run (2 * u')) (mem_image_of_mem _ h2u)
            (h ▸ hpaths j _ (mU _ hI3).1)
          rw [h3, hfa, ← hb] at h
          have := honce j _ hI3 b (haU j) h
          have : (1 - b) * s = 0 := by linarith
          exact absurd ((mul_eq_zero.1 this).resolve_left h1b.ne') hs0.ne'
        · obtain ⟨s', hs', hsu', e4⟩ := past hv
          rw [e4, e3, hfs] at h
          have := honce j _ hI3 _ (hfmem j s' hs') h
          have hss : s' = s := mul_left_cancel₀ h1b.ne' (by rw [← hb] at this; linarith)
          rw [hss, hsu] at hsu'
          linarith
    have hcl : ∀ u ∈ Icc um up, F j u ∈ closure U := by
      intro u hu
      rcases le_or_gt u (1 / 2) with hu2 | hu2
      · have hw : (1 - 2 * u) / κ ∈ Icc (0 : ℝ) η0 :=
          ⟨div_nonneg (by linarith) hκ0.le, (div_le_iff₀ hκ0).2 (by linarith [hu.1])⟩
        have h3 := compU _ (near0 _ hw)
        have h4 : pt (c0 ((1 - 2 * u) / κ)) = F j u := by
          rw [hF1 j u hu2]
          show pt (value ((aux e x γ j).run (1 - κ * ((1 - 2 * u) / κ)))) = _
          rw [mul_div_cancel₀ _ hκ0.ne', sub_sub_cancel]
          exact pt_value (haux_pole j _ ⟨by linarith [hu.1], by linarith⟩)
        rwa [h4] at h3
      · obtain ⟨s, hs, -, -, e3, hI3⟩ := beyond u hu hu2
        have hw : (1 - b) * s / δ ∈ Icc (0 : ℝ) η1 :=
          ⟨div_nonneg (mul_nonneg h1b.le hs.1) hδ0.le,
            (div_le_iff₀ hδ0).2 ((mul_le_mul_of_nonneg_left hs.2 h1b.le).trans hs1a)⟩
        have h3 := compU _ (near1 _ hw)
        have h4 : pt (c1 ((1 - b) * s / δ)) = F j u := by
          rw [e3]
          show pt (value ((pr x j).run (b + δ * ((1 - b) * s / δ)))) = _
          rw [mul_div_cancel₀ _ hδ0.ne']
          exact pt_value (hne_pole j _ (mU _ hI3).1 (mU _ hI3).2)
        rwa [h4] at h3
    -- near the junction the line is still in the disk of the seed
    set W : Set Sph := onSphere (win (Metric.ball (e.seed j) (e.radius j))) with hW
    have hWo : IsOpen W := OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_interior
    have hfinW : (aux e x γ j).finish ∈ W := by
      rw [show (aux e x γ j).finish = pt ((lensOf e x j).project (y j : ℂ)) from hfin j]
      refine mem_image_of_mem pt ?_
      show _ ∈ interior (Metric.ball (e.seed j) (e.radius j))
      rw [Metric.isOpen_ball.interior_eq]
      exact hyb j
    have hhalfr : (line e x γ j).run (φ j (1 / 2)) = (aux e x γ j).finish := by
      rw [hrun j _ hhalf, hF1 j _ le_rfl, show (2 : ℝ) * (1 / 2) = 1 by norm_num]
      rfl
    have hnb : (fun u => (line e x γ j).run (φ j u)) ⁻¹' W ∈ 𝓝[Icc (0 : ℝ) 1] (1 / 2) :=
      (((run_cont _).comp_continuousOn (hφ j).toClk.cont) (1 / 2) hhalf).preimage_mem_nhdsWithin
        (hWo.mem_nhds (by show (line e x γ j).run (φ j (1 / 2)) ∈ W; rw [hhalfr]; exact hfinW))
    obtain ⟨η, hη, hηW⟩ := Metric.mem_nhdsWithin_iff.1 hnb
    set u1 := min up (1 / 2 + η / 2) with hu1
    have u1half : 1 / 2 < u1 := lt_min up2 (by linarith)
    have u1up : u1 ≤ up := min_le_left _ _
    have u1U : u1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, u1up.trans up1⟩
    have JqU : u1 ∈ Icc um up := ⟨(um2.trans u1half).le, u1up⟩
    -- the rational arc
    have hφc := (hφ j).toClk.cont
    have hφm := (hφ j).toClk.mono
    set θ := φ j (1 / 2) with hθ
    have JmU : um ∈ Icc um up := ⟨le_rfl, (um2.trans up2).le⟩
    have JpU : up ∈ Icc um up := ⟨(um2.trans up2).le, le_rfl⟩
    have lt1 : φ j um < θ := by
      refine lt_of_le_of_ne (hφm umU hhalf um2.le) fun h => um2.ne' ?_
      refine inj um JmU _ hhalf ?_
      rw [← hrun j _ hhalf, ← hrun j _ umU, ← hθ, ← h]
    have lt2 : θ < φ j u1 := by
      refine lt_of_le_of_ne (hφm hhalf u1U u1half.le) fun h => u1half.ne ?_
      refine inj u1 JqU _ hhalf ?_
      rw [← hrun j _ hhalf, ← hrun j _ u1U, ← hθ, h]
    have hθrun : (line e x γ j).run θ = (aux e x γ j).finish := by
      rw [hθ, hrun j _ hhalf, hF1 j _ le_rfl, show (2 : ℝ) * (1 / 2) = 1 by norm_num]
      rfl
    set O : Set ℝ := Ioo (φ j um) (φ j u1) ∩ (line e x γ j).run ⁻¹' (line e x γ (!j)).traceᶜ with hO
    have hOo : IsOpen O := isOpen_Ioo.inter ((isClosed_trace _).isOpen_compl.preimage (run_cont _))
    have hθO : θ ∈ O := by
      refine ⟨⟨lt1, lt2⟩, ?_⟩
      show (line e x γ j).run θ ∉ _
      rw [hθrun, hfa, ← hb]
      exact hother
    obtain ⟨ε, hε, hεO⟩ := Metric.isOpen_iff.1 hOo θ hθO
    obtain ⟨q1, q1a, q1b⟩ := exists_rat_btwn (show θ - ε < θ by linarith)
    obtain ⟨q2, q2a, q2b⟩ := exists_rat_btwn (show θ < θ + ε by linarith)
    have qO : Icc (q1 : ℝ) q2 ⊆ O := by
      intro τ hτ
      refine hεO ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    have pre : ∀ τ ∈ O, ∃ u ∈ Icc um up, φ j u = τ := by
      intro τ hτ
      obtain ⟨u, hu, h⟩ := intermediate_value_Icc (um2.trans u1half).le
        (hφc.mono (fun u hu => JU u ⟨hu.1, hu.2.trans u1up⟩)) (Ioo_subset_Icc_self hτ.1)
      exact ⟨u, ⟨hu.1, hu.2.trans u1up⟩, h⟩
    refine ⟨(q1, q2), ⟨θ, ⟨q1b, q2a⟩, hθrun⟩, ?_, ?_, ?_, ?_, ?_⟩
    · intro τ hτ
      have h3 := (qO hτ).1
      exact ⟨((hφ j).maps umU).1.trans_lt h3.1, h3.2.trans_le ((hφ j).maps u1U).2⟩
    · rw [disjoint_left]
      rintro z ⟨τ, hτ, rfl⟩
      exact (qO (Ioo_subset_Icc_self hτ)).2
    · intro τ hτ
      have hτO := qO (Ioo_subset_Icc_self hτ)
      obtain ⟨u, hu, rfl⟩ := pre τ hτO
      ext t
      constructor
      · rintro ⟨ht, h⟩
        obtain ⟨u', hu', rfl⟩ := (hφ j).surj ht
        rw [hrun j u' hu', hrun j u (JU u hu)] at h
        rw [inj u hu u' hu' h]
        rfl
      · intro h
        rw [mem_singleton_iff] at h
        subst h
        exact ⟨(hφ j).maps (JU u hu), rfl⟩
    · rintro z ⟨τ, hτ, rfl⟩
      have hτO := qO (Ioo_subset_Icc_self hτ)
      have hmemK : (line e x γ j).run τ ∈ K := by
        refine (hKj j _).2 (Or.inl (mem_image_of_mem _ ?_))
        exact ⟨(((hφ j).maps umU).1.trans_lt hτO.1.1).le, (hτO.1.2.trans_le ((hφ j).maps u1U).2).le⟩
      obtain ⟨u, hu, rfl⟩ := pre τ hτO
      refine ⟨?_, fun h => ?_⟩
      · rw [hrun j u (JU u hu)]
        exact hcl u hu
      · exact connectedComponentIn_subset _ _ (interior_subset h : _ ∈ U) hmemK
    · rintro z ⟨τ, hτ, rfl⟩
      have hq2 := qO (show (q2 : ℝ) ∈ Icc (q1 : ℝ) q2 from ⟨by linarith, le_rfl⟩)
      have hτ1 : τ ∈ Icc (0 : ℝ) 1 := ⟨hτ.1, hτ.2.trans (hq2.1.2.le.trans ((hφ j).maps u1U).2)⟩
      obtain ⟨u, hu, rfl⟩ := (hφ j).surj hτ1
      have huu : u < u1 := by
        by_contra h
        exact absurd (hφm u1U hu (not_lt.1 h)) (not_le.2 (hτ.2.trans_lt hq2.1.2))
      rcases le_or_gt u (1 / 2) with hu2 | hu2
      · rw [hrun j u hu, hF1 j u hu2]
        have h2u : 2 * u ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hu.1], by linarith⟩
        by_cases hz : (aux e x γ j).run (2 * u) = (aux e x γ j).finish
        · rw [hz]; exact hfinW
        · exact hin j _ (mem_image_of_mem _ h2u) hz
      · refine hηW ⟨?_, hu⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have := huu.trans_le (min_le_right up (1 / 2 + η / 2))
        exact ⟨by linarith, by linarith⟩
  choose A hAmem hAsub hAdis hAtimes hAfr hAini using harc
  refine ⟨A, ?_⟩
  have key : x.1 ∈ properCurves ∧ x.2 ∈ properCurves ∧ orderedLifts (liftA x) (liftB x) x ∧
      e.side false ≠ e.side true ∧
      Disjoint (aux e x γ false).trace (aux e x γ true).trace ∧
      Disjoint (points (win (Metric.ball (e.seed false) (e.radius false))))
        (points (win (Metric.ball (e.seed true) (e.radius true)))) ∧
      ∀ j : Bool, (∃ l, lensProp e x j l) ∧ (∃ u ∈ H, (lensOf e x j).liftMap u = e.logSeed j) ∧
        (∃ y, landsAt e x j (rayOf γ j) y ∧ (aux e x γ j).finish = pt ((lensOf e x j).project (y : ℂ))) ∧
        simpleEnd (aux e x γ j) ∧ (aux e x γ j).start = pt (e.seed j) ∧
        (aux e x γ j).openTrace ⊆ onSphere (win (Metric.ball (e.seed j) (e.radius j))) ∧
        e.seed j ∈ points (win (Metric.ball (e.seed j) (e.radius j))) ∧
        (aux e x γ j).finish ∈ (pr x j).trace ∧
        Disjoint ((aux e x γ j).trace \ {(aux e x γ j).finish}) (x.1.trace ∪ x.2.trace) ∧
        (line e x γ j).finish = pole ∧ (line e x γ j).times pole = {1} ∧
        (pr x j).run '' Ico 0 (arrive e x γ j) ⊆ U ∧
        (aux e x γ j).finish ∈ (line e x γ j).run '' Ioo ((A j).1 : ℝ) (A j).2 ∧
        (∀ τ ∈ unitInterval, (pr x j).run τ ∈ (line e x γ j).run '' Ioo ((A j).1 : ℝ) (A j).2 → ∀ i : Bool,
          ((pr x j).part τ 1).trace ∩ (aux e x γ i).trace ⊆ {(aux e x γ i).finish}) ∧
        Icc ((A j).1 : ℝ) ((A j).2 : ℝ) ⊆ Ioo 0 1 ∧
        Disjoint ((line e x γ j).run '' Ioo ((A j).1 : ℝ) (A j).2) (line e x γ (!j)).trace ∧
        (∀ τ ∈ Ioo ((A j).1 : ℝ) (A j).2, (line e x γ j).times ((line e x γ j).run τ) = {τ}) ∧
        (line e x γ j).run '' Ioo ((A j).1 : ℝ) (A j).2 ⊆ frontier U ∧
        (line e x γ j).run '' Icc 0 ((A j).2 : ℝ) ⊆ onSphere (win (Metric.ball (e.seed j) (e.radius j))) := by
    refine ⟨h1, h2, ho, hpl.1, hauxd false, hpl.2.1, fun j => ?_⟩
    refine ⟨(hpl.2.2 j).1, (hpl.2.2 j).2.1, ⟨y j, hl j, hfin j⟩, ⟨σ j, hse j⟩, hst j, hot j, (hpl.2.2 j).2.2.2.1,
      ?_, hdis j, hfinish j, htimes_pole j, ?_, hAmem j, ?_, hAsub j, hAdis j, hAtimes j, hAfr j, hAini j⟩
    · rw [hfa]
      exact mem_image_of_mem _ (haU j)
    · rw [harrive]
      exact hbeforeU j
    · intro τ hτ _ i z ⟨hz, hzi⟩
      refine hoff i z hzi ?_
      have hsub : ((pr x j).part τ 1).trace ⊆ (pr x j).trace := by
        rw [IGBlueprint.Lib.N15_1.trace_part _ hτ.1 hτ.2 le_rfl]
        exact image_mono (Icc_subset_Icc_left hτ.1)
      have h3 := hsub hz
      cases j
      exacts [Or.inl h3, Or.inr h3]
  obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := key
  exact ⟨k1, k2, k3, k4, k5, k6, k7, fun j y h => hgz j y h⟩


end IGBlueprint.E3
end

end
end
end

/-! ### from RayNear.lean -/
section
/-! `ray_support` with the seed next to its line (78.1, lem:openingmoves). Written by c5; definitions as in
PiecesRaySupport.lean. The chart seed `u` is taken three of its heights away from the vertex and near its own
line; then no route has to be followed: one wall trial at `i` (node 27.1, proved) carried to `u` suffices.
* `placeNear_place`: proved (so `base_of_place` applies unchanged).
* `wall_near`: PROVED, `Lib/N78_1NearWall` (the wall trial of 27.1 read on the ray's limit path).
* `transport_near`: PROVED, `Lib/N78_1Transport`: dilation, and equivalence of the ray's law in a half disk on which the boundary
  values agree.
* `near_good`: PROVED (res-w2, board2/w2/P_nearGood_u.lean), deterministic: the lens chart.
* `place_near`: to replace w1's `place_of_times` (same planar topology, the seed chosen near the line). -/


set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.E3
namespace Exp

end Exp

/-! ### Auxiliaries -/

/-! ### The pieces -/
/-- The chart seed sits next to its own line: its distance to the vertex is at least three heights, the real
points within one height of its foot lie on the own line at the good times, and the half disk of radius `5/2`
heights about the foot stays in the disk of the seed. -/
def placeNear (e : Exp) (x : DirectedPair) (I : Bool → ℚ × ℚ) : Prop :=
  e.side false ≠ e.side true ∧
  Disjoint (points (win (Metric.ball (e.seed false) (e.radius false))))
    (points (win (Metric.ball (e.seed true) (e.radius true)))) ∧
  ∀ j : Bool, (∃ l, lensProp e x j l) ∧ (∃ u ∈ H, (lensOf e x j).liftMap u = e.logSeed j) ∧
    e.seed j ≠ 0 ∧ e.seed j ∈ points (win (Metric.ball (e.seed j) (e.radius j))) ∧
    let u := chartSeed e x j
    3 * u.im < |u.re| ∧ (if e.side j ≠ j then 0 < u.re else u.re < 0) ∧
    (∀ y : ℝ, |y - u.re| < u.im → ∃ a ∈ Ioo ((I j).1 : ℝ) (I j).2,
      pt ((lensOf e x j).project (y : ℂ)) = (pr x j).run a) ∧
    ∀ z : ℂ, ‖z - (u.re : ℂ)‖ ≤ 5 / 2 * u.im → 0 ≤ z.im →
      (lensOf e x j).project z ∈ Metric.ball (e.seed j) (e.radius j)

theorem placeNear_place (e : Exp) (x : DirectedPair) (I : Bool → ℚ × ℚ) (h : placeNear e x I) : place e x I := by
  refine ⟨h.1, h.2.1, fun j => ?_⟩
  obtain ⟨hl, hex, h0, hm, hfar, hside, hown, hball⟩ := h.2.2 j
  have hu : chartSeed e x j ∈ H := (Classical.epsilon_spec (p := fun u => u ∈ H ∧
    (lensOf e x j).liftMap u = e.logSeed j) hex).1
  have him : 0 < (chartSeed e x j).im := hu
  refine ⟨hl, hex, h0, hm, (chartSeed e x j).re, hside, hown _ (by simpa using him), ?_⟩
  set u := chartSeed e x j with hud
  refine ⟨fun t => (u.re : ℂ) + ((1 - t) * u.im : ℝ) * Complex.I, by fun_prop, ?_, by simp, ?_, ?_⟩
  · simp [Complex.re_add_im]
  · intro t ht
    change 0 < ((u.re : ℂ) + (((1 - t) * u.im : ℝ) : ℂ) * Complex.I).im
    simpa using mul_pos (sub_pos.2 ht.2) him
  · intro t ht
    have h1 : 0 ≤ (1 - t) * u.im := mul_nonneg (sub_nonneg.2 ht.2) him.le
    refine hball _ ?_ (by simpa using h1)
    rw [add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg h1]
    nlinarith [ht.1, ht.2]

/-- The ray from `u` lands within one height of the foot of `u`, stays in the half disk of radius `5/2` heights
until then, and after some time it is simple and does not return. -/
def nearRay (u : ℂ) (γ : Ray) : Prop :=
  ∃ y : ℝ, |y - u.re| < u.im ∧ Ray.lands hWin u γ (realPt y) ∧
    let α := Ray.limitPath hWin u γ
    α.start = pt u ∧ α.finish = pt (y : ℂ) ∧
      α.openTrace ⊆ pt '' (H ∩ Metric.ball (u.re : ℂ) (5 / 2 * u.im)) ∧
      ∃ σ ∈ Ioo (0:ℝ) 1, InjOn α.run (Icc σ 1) ∧ Disjoint (α.run '' Ico 0 σ) (α.run '' Icc σ 1)

/-- The law of one flow ray from `u` in the half plane with mean `m`. -/
def oneRay (q : ℝ) (u : ℂ) (m : ℂ → ℝ) : Measure Ray :=
  (maximal (Seed.flow q 0 0) (around hWin u) (fun w => m (w + u))).map Prod.fst

theorem wall_near (q : ℝ) (hq : q ∈ Ioo (0:ℝ) 4) (c : ℝ) (hc : c = lam q ∨ c = -lam q) :
    0 < maximal (Seed.flow q 0 0) (around hWin Complex.I) (fun _ => c)
      {x | nearRay Complex.I x.1 ∧
        IGBlueprint.Lib.N78_1.LandIdx Complex.I x.1 (if c = lam q then 1 else 0)} :=
  IGBlueprint.Lib.N78_1.wall_near_gap q hq c hc

theorem transport_near (q : ℝ) (hq : q ∈ Ioo (0:ℝ) 4) (L R c : ℝ) (u : ℂ) (hu : u ∈ H) (hu1 : u.im = 1)
    (hfar : 3 * u.im < |u.re|) (hR : 0 < u.re → R = c) (hL : u.re < 0 → L = c) (j : ℤ)
    (h : 0 < maximal (Seed.flow q 0 0) (around hWin Complex.I) (fun _ => c)
      {x | nearRay Complex.I x.1 ∧ IGBlueprint.Lib.N78_1.LandIdx Complex.I x.1 j}) :
    0 < oneRay q u (lensMean L R) {γ | nearRay u γ ∧ IGBlueprint.Lib.N78_1.LandIdx u γ j} :=
  IGBlueprint.Lib.N78_1.transport_near_gap q hq L R c u hu1 hfar hR hL j h

local notation "PL" => IGBlueprint.Lib.N29_1.ProperLine
local notation "Bel" => IGBlueprint.Lib.N29_5Fin.Below
local notation "upS" => IGBlueprint.Lib.N29_1.upSet
local notation "dnS" => IGBlueprint.Lib.N29_1.downSet
local notation "cexp" => Complex.exp

/-! ### Deck translates of the two sides of a line -/

private theorem up_deck {f : ℝ → ℂ} : upS (deck 1 ∘ f) = deck 1 '' upS f := by
  have e : deck 1 ∘ f = fun t => f t + ((fullTurn : ℝ) : ℂ) * Complex.I := by
    funext t; simp [deck]
  have e' : deck 1 = ⇑(IGBlueprint.Lib.N29_1.vshift fullTurn) := by
    funext z; simp [deck, IGBlueprint.Lib.N29_1.vshift_apply]
  rw [e, IGBlueprint.Lib.N29_1.upSet_translate, ← e']

private theorem down_eq {f : ℝ → ℂ} (hf : PL f) : dnS f = (range f ∪ upS f)ᶜ := by
  obtain ⟨-, -, hdis, hcov, -⟩ := hf.sides
  ext z
  constructor
  · rintro h (hr | hu)
    · have : z ∈ (range f)ᶜ := by rw [← hcov]; exact Or.inr h
      exact this hr
    · exact Set.disjoint_left.1 hdis hu h
  · intro h
    have : z ∈ upS f ∪ dnS f := by
      rw [hcov]; exact fun hr => h (Or.inl hr)
    exact this.resolve_left fun hu => h (Or.inr hu)

private theorem down_deck {f : ℝ → ℂ} (hf : PL f) : dnS (deck 1 ∘ f) = deck 1 '' dnS f := by
  have e' : deck 1 = ⇑(IGBlueprint.Lib.N29_1.vshift fullTurn) := by
    funext z; simp [deck, IGBlueprint.Lib.N29_1.vshift_apply]
  rw [down_eq (IGBlueprint.Lib.N29_2.properLine_deck hf 1), down_eq hf, up_deck, range_comp,
    ← image_union, e', Homeomorph.image_compl]

private theorem deck_add (m n : ℤ) (z : ℂ) : deck m (deck n z) = deck (m + n) z := by
  simp [deck]; ring

private theorem deck_zero' (z : ℂ) : deck 0 z = z := by simp [deck]

private theorem exp_deck (k : ℤ) (z : ℂ) : cexp (deck k z) = cexp z := by
  refine Complex.exp_eq_exp_iff_exists_int.2 ⟨k, ?_⟩
  simp only [deck, fullTurn]; push_cast; ring

private theorem exists_deck {w z : ℂ} (h : cexp w = cexp z) : ∃ k : ℤ, w = deck k z := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  refine ⟨n, ?_⟩
  rw [hn]; simp only [deck, fullTurn]; push_cast; ring

/-! ### The gap between two neighbouring lines meets no translate of itself or of the lines -/

section Gap

variable {a c : ℝ → ℂ} (ha : PL a) (hC : PL c) (hac : Bel a c) (hcd : Bel c (deck 1 ∘ a))
  (hde : Bel (deck 1 ∘ a) (deck 1 ∘ c))
include ha hac hcd

private theorem up_step {z : ℂ} (hz : z ∈ upS a) : deck 1 z ∈ upS (deck 1 ∘ a) ∧ deck 1 z ∈ upS a := by
  have h : deck 1 z ∈ upS (deck 1 ∘ a) := by rw [up_deck]; exact mem_image_of_mem _ hz
  exact ⟨h, hac.2 (hcd.2 h)⟩

private theorem up_iter {z : ℂ} (hz : z ∈ upS a) (m : ℕ) : deck m z ∈ upS a := by
  induction m with
  | zero => simpa [deck_zero'] using hz
  | succ m ih =>
    have := (up_step ha hac hcd ih).2
    rwa [deck_add, add_comm, ← Nat.cast_one (R := ℤ), ← Nat.cast_add] at this

private theorem gap_exp {w w' : ℂ} (hw : w ∈ upS a ∩ dnS c) (hw' : w' ∈ upS a ∩ dnS c)
    (h : cexp w = cexp w') : w = w' := by
  have key : ∀ (w w' : ℂ), w ∈ upS a ∩ dnS c → w' ∈ upS a ∩ dnS c → ∀ m : ℕ, w = deck (m + 1 : ℕ) w' → False := by
    intro w w' hw hw' m e
    have h1 : w ∈ dnS (deck 1 ∘ a) := hcd.1 hw.2
    rw [down_deck ha] at h1
    obtain ⟨v, hv, hvw⟩ := h1
    have h2 : v = deck m w' := by
      have h3 : deck (-1) (deck 1 v) = deck (-1) (deck (m + 1 : ℕ) w') := by rw [hvw, e]
      rw [deck_add, deck_add] at h3
      have e1 : (-1 : ℤ) + 1 = 0 := by norm_num
      have e2 : (-1 : ℤ) + ((m + 1 : ℕ) : ℤ) = m := by push_cast; ring
      rwa [e1, e2, deck_zero'] at h3
    obtain ⟨-, -, hdis, -⟩ := ha.sides
    exact Set.disjoint_left.1 hdis (up_iter ha hac hcd hw'.1 m) (h2 ▸ hv)
  obtain ⟨k, hk⟩ := exists_deck h
  rcases lt_trichotomy k 0 with h0 | h0 | h0
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, -k = (m + 1 : ℕ) := ⟨(-k - 1).toNat, by omega⟩
    refine (key w' w hw' hw m ?_).elim
    rw [← hm, hk, deck_add, neg_add_cancel, deck_zero']
  · rw [hk, h0, deck_zero']
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, k = (m + 1 : ℕ) := ⟨(k - 1).toNat, by omega⟩
    exact (key w w' hw hw' m (hm ▸ hk)).elim

include hC hde

private theorem gap_off {w : ℂ} (hw : w ∈ upS a ∩ dnS c) (k : ℤ) (t : ℝ) :
    w ≠ deck k (a t) ∧ w ≠ deck k (c t) := by
  obtain ⟨hUa, hDa, hdisa, hcova, -⟩ := ha.sides
  obtain ⟨hUc, hDc, hdisc, hcovc, -⟩ := hC.sides
  have hra : ∀ z ∈ upS a, z ∉ range a := fun z hz => by
    have : z ∈ (range a)ᶜ := by rw [← hcova]; exact Or.inl hz
    exact this
  have hrc : ∀ z, z ∈ upS c ∨ z ∈ dnS c → z ∉ range c := fun z hz => by
    have : z ∈ (range c)ᶜ := by rw [← hcovc]; exact hz
    exact this
  rcases lt_trichotomy k 0 with h0 | h0 | h0
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, -k = (m + 1 : ℕ) := ⟨(-k - 1).toNat, by omega⟩
    have hback : ∀ z, w = deck k z → z = deck 1 (deck m w) := by
      intro z e
      have e1 : (1 : ℤ) + m = -k := by rw [hm]; push_cast; ring
      rw [deck_add, e1, e, deck_add, neg_add_cancel, deck_zero']
    have h1 := up_step ha hac hcd (up_iter ha hac hcd hw.1 m)
    refine ⟨fun e => ?_, fun e => ?_⟩
    · have := hback _ e
      exact hra _ (this ▸ h1.2) ⟨t, rfl⟩
    · have := hback _ e
      exact hrc _ (Or.inl (this ▸ hcd.2 h1.1)) ⟨t, rfl⟩
  · subst h0
    rw [deck_zero', deck_zero']
    exact ⟨fun e => hra w hw.1 ⟨t, e.symm⟩, fun e => hrc w (Or.inr hw.2) ⟨t, e.symm⟩⟩
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = (m + 1 : ℕ) := ⟨(k - 1).toNat, by omega⟩
    refine ⟨fun e => ?_, fun e => ?_⟩
    · have h1 : w ∈ dnS (deck 1 ∘ a) := hcd.1 hw.2
      rw [down_deck ha] at h1
      obtain ⟨v, hv, hvw⟩ := h1
      have h2 : v = deck m (a t) := by
        have h3 : deck (-1) (deck 1 v) = deck (-1) (deck (m + 1 : ℕ) (a t)) := by rw [hvw, e]
        rw [deck_add, deck_add] at h3
        have e1 : (-1 : ℤ) + 1 = 0 := by norm_num
        have e2 : (-1 : ℤ) + ((m + 1 : ℕ) : ℤ) = m := by push_cast; ring
        rwa [e1, e2, deck_zero'] at h3
      have hcl : ∀ n : ℕ, deck n (a t) ∈ closure (upS a) := by
        intro n
        have hm' : MapsTo (deck n) (upS a) (upS a) := fun z hz => up_iter ha hac hcd hz n
        have hco : Continuous (deck n) := by unfold deck; fun_prop
        exact hm'.closure hco (ha.subset_closure_sides ⟨t, rfl⟩).1
      exact Set.disjoint_left.1 (hdisa.closure_left hDa) (hcl m) (h2 ▸ hv)
    · have step : ∀ z ∈ dnS c, deck (-1) z ∈ dnS c := by
        intro z hz
        have h1 : z ∈ dnS (deck 1 ∘ c) := (hcd.1.trans hde.1) hz
        rw [down_deck hC] at h1
        obtain ⟨v, hv, rfl⟩ := h1
        rw [deck_add, neg_add_cancel, deck_zero']
        exact hv
      have iter : ∀ n : ℕ, deck (-n) w ∈ dnS c := by
        intro n
        induction n with
        | zero => simpa [deck_zero'] using hw.2
        | succ n ih =>
          have := step _ ih
          rw [deck_add] at this
          have e1 : (-1 : ℤ) + -(n : ℤ) = -((n + 1 : ℕ) : ℤ) := by push_cast; ring
          rwa [e1] at this
      have h1 := iter (m + 1)
      rw [e, deck_add, neg_add_cancel, deck_zero'] at h1
      exact hrc _ (Or.inr h1) ⟨t, rfl⟩

end Gap

/-! ### The chart of a lens -/

private theorem closure_H : closure H = {z : ℂ | 0 ≤ z.im} := Complex.closure_setOf_lt_im 0

/-- The chart of a lens between the walls `a` and `c`: interior in the gap, the two half lines on the walls,
continuity up to the walls, injectivity inside. -/
theorem lens_walls {l : Lens} {a c : Passage} (ha : PL a.pos) (hC : PL c.pos) (hac : Bel a.pos c.pos)
    (hl : l.incident a c) :
    (∀ z ∈ H, l.liftMap z ∈ upS a.pos ∩ dnS c.pos) ∧
    (∀ y : ℝ, 0 < y → ∃ t, l.liftMap y = a.pos t) ∧ (∀ y : ℝ, y < 0 → ∃ t, l.liftMap y = c.pos t) ∧
    ContinuousOn l.liftMap {z : ℂ | 0 ≤ z.im ∧ z ≠ 0} ∧ InjOn l.liftMap H := by
  obtain ⟨hu, hmaps, hcont, hbij, -⟩ := hl.1
  have hH : ∀ z ∈ H, l.chart (pt z) = packed (l.liftMap z) ∧ l.liftMap z ∈ points l.dom := by
    intro z hz
    obtain ⟨w, hw, e⟩ := hmaps (show pt z ∈ half from ⟨z, hz, rfl⟩)
    have h1 : l.liftMap z = w := by
      show unpack (l.chart (pt z)) = w
      rw [← e, IGBlueprint.Lib.N29_5.unpack_packed]
    rw [h1]; exact ⟨e.symm, hw⟩
  have hgap : ∀ w ∈ points l.dom, w ∈ a.gapRegion c := by
    intro w hw
    obtain ⟨z, -, hz⟩ := hl.2.1
    rw [hz] at hw
    exact connectedComponentIn_subset _ _ hw
  obtain ⟨s₀, s₁, t₀, t₁, hcell, hen, hex, -⟩ := IGBlueprint.Lib.N40_4Fin.cell_of_incident ha hC hac hl
  have hs0I : s₀ ∈ Icc (0 : ℝ) 1 := ⟨hcell.s0, hcell.slt.le.trans hcell.s1⟩
  have hs1I : s₁ ∈ Icc (0 : ℝ) 1 := ⟨hcell.s0.trans hcell.slt.le, hcell.s1⟩
  have ht0I : t₀ ∈ Icc (0 : ℝ) 1 := ⟨hcell.t0, hcell.tlt.le.trans hcell.t1⟩
  have ht1I : t₁ ∈ Icc (0 : ℝ) 1 := ⟨hcell.t0.trans hcell.tlt.le, hcell.t1⟩
  have wall : ∀ (w : Passage) (hw : PL w.pos) (r₀ r₁ : ℝ), r₀ ∈ Icc (0 : ℝ) 1 → r₁ ∈ Icc (0 : ℝ) 1 → r₀ < r₁ →
      ∀ v ∈ (w.packedLine.between (pt (IGBlueprint.Lib.N29_5Fin.lineArc w.pos r₀))
        (pt (IGBlueprint.Lib.N29_5Fin.lineArc w.pos r₁))).openTrace, ∃ t, v = packed (w.pos t) := by
    intro w hw r₀ r₁ h0 h1 h01 v hv
    rw [(IGBlueprint.Lib.N29_5Fin.between_eq hw h0 h1 h01).2] at hv
    obtain ⟨_, ⟨r, hr, rfl⟩, rfl⟩ := hv
    have hr' : r ∈ Ioo (0 : ℝ) 1 := ⟨h0.1.trans_lt hr.1, hr.2.trans_le h1.2⟩
    rw [IGBlueprint.Lib.N29_5Fin.lineArc_mid hr']
    exact ⟨_, rfl⟩
  have hR : ∀ y : ℝ, 0 < y → ∃ t, l.chart (pt (y : ℂ)) = packed (a.pos t) := by
    intro y hy
    have h1 : l.chart (pt (y : ℂ)) ∈ bank l.chart Side.right :=
      ⟨pt (y : ℂ), ⟨y, show 0 < Side.sign Side.right * y by simpa [Side.sign] using hy, rfl⟩, rfl⟩
    rw [← hl.2.2.2.2.1, hen, hex] at h1
    exact wall a ha s₀ s₁ hs0I hs1I hcell.slt _ h1
  have hL : ∀ y : ℝ, y < 0 → ∃ t, l.chart (pt (y : ℂ)) = packed (c.pos t) := by
    intro y hy
    have h1 : l.chart (pt (y : ℂ)) ∈ bank l.chart Side.left :=
      ⟨pt (y : ℂ), ⟨y, show 0 < Side.sign Side.left * y by simp only [Side.sign]; linarith, rfl⟩, rfl⟩
    rw [← hl.2.2.2.2.2, hen, hex, hcell.opening, hcell.closing] at h1
    exact wall c hC t₀ t₁ ht0I ht1I hcell.tlt _ h1
  have lift_of : ∀ (z v : ℂ), l.chart (pt z) = packed v → l.liftMap z = v := fun z v h => by
    show unpack (l.chart (pt z)) = v
    rw [h, IGBlueprint.Lib.N29_5.unpack_packed]
  have hpk : ∀ z ∈ {z : ℂ | 0 ≤ z.im ∧ z ≠ 0}, l.chart (pt z) = packed (l.liftMap z) := by
    rintro z ⟨h0, hne⟩
    rcases h0.lt_or_eq with h | h
    · exact (hH z h).1
    · have e : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [← h])
      have hre : z.re ≠ 0 := fun hr => hne (by rw [e, hr, Complex.ofReal_zero])
      rcases lt_or_gt_of_ne hre with hr | hr
      · obtain ⟨t, ht⟩ := hL _ hr
        rw [← e] at ht
        rw [lift_of _ _ ht]; exact ht
      · obtain ⟨t, ht⟩ := hR _ hr
        rw [← e] at ht
        rw [lift_of _ _ ht]; exact ht
  refine ⟨fun z hz => hgap _ (hH z hz).2, fun y hy => ?_, fun y hy => ?_, ?_, ?_⟩
  · obtain ⟨t, ht⟩ := hR y hy; exact ⟨t, lift_of _ _ ht⟩
  · obtain ⟨t, ht⟩ := hL y hy; exact ⟨t, lift_of _ _ ht⟩
  · have hmt : MapsTo (fun z : ℂ => (pt z : Sph)) {z : ℂ | 0 ≤ z.im ∧ z ≠ 0} (closure half) := by
      intro z hz
      have h1 : z ∈ closure H := by rw [closure_H]; exact hz.1
      exact image_closure_subset_closure_image OnePoint.continuous_coe (mem_image_of_mem _ h1)
    have hg : ContinuousOn (fun z : ℂ => l.chart (pt z)) {z : ℂ | 0 ≤ z.im ∧ z ≠ 0} :=
      hcont.comp OnePoint.continuous_coe.continuousOn hmt
    have hv : ContinuousOn (fun z : ℂ => value (l.chart (pt z))) {z : ℂ | 0 ≤ z.im ∧ z ≠ 0} := by
      intro z hz
      have h1 : ContinuousAt value (l.chart (pt z)) := by
        rw [hpk z hz, IGBlueprint.Lib.N29_5.packed_eq]
        exact (OnePoint.isOpenEmbedding_coe.continuousAt_iff).1 continuousAt_id
      exact ContinuousAt.comp_continuousWithinAt (f := fun w : ℂ => l.chart (pt w)) h1 (hg z hz)
    have hinv : ContinuousOn IGBlueprint.Lib.N29_5.diaInv IGBlueprint.Lib.N29_5.diamond := by
      have h1 : ContinuousOn (fun w : ℂ => IGBlueprint.Lib.N29_5.unsq w.re) IGBlueprint.Lib.N29_5.diamond :=
        IGBlueprint.Lib.N29_5.continuousOn_unsq.comp Complex.continuous_re.continuousOn
          fun w hw => abs_lt.1 (IGBlueprint.Lib.N29_5.diamond_re hw)
      have h2 : ContinuousOn (fun w : ℂ => w.im / (1 - |w.re|)) IGBlueprint.Lib.N29_5.diamond :=
        Complex.continuous_im.continuousOn.div
          (continuousOn_const.sub Complex.continuous_re.abs.continuousOn)
          fun w hw => (sub_pos.2 (IGBlueprint.Lib.N29_5.diamond_re hw)).ne'
      have h3 : ContinuousOn (fun w : ℂ => IGBlueprint.Lib.N29_5.unsq (w.im / (1 - |w.re|)))
          IGBlueprint.Lib.N29_5.diamond :=
        IGBlueprint.Lib.N29_5.continuousOn_unsq.comp h2
          fun w hw => abs_lt.1 (IGBlueprint.Lib.N29_5.diamond_ratio hw)
      have h4 : ContinuousOn (fun w : ℂ => (IGBlueprint.Lib.N29_5.unsq w.re : ℂ) +
          (IGBlueprint.Lib.N29_5.unsq (w.im / (1 - |w.re|)) : ℂ) * Complex.I) IGBlueprint.Lib.N29_5.diamond :=
        (Complex.continuous_ofReal.comp_continuousOn h1).add
          ((Complex.continuous_ofReal.comp_continuousOn h3).mul continuousOn_const)
      refine h4.congr fun w _ => ?_
      apply Complex.ext <;> simp [IGBlueprint.Lib.N29_5.diaInv]
    have hval : ∀ z ∈ {z : ℂ | 0 ≤ z.im ∧ z ≠ 0},
        value (l.chart (pt z)) = IGBlueprint.Lib.N29_5.dia (l.liftMap z) := fun z hz => by
      rw [hpk z hz, IGBlueprint.Lib.N29_5.packed_eq]; rfl
    refine (hinv.comp hv fun z hz => ?_).congr fun z hz => ?_
    · show value (l.chart (pt z)) ∈ _
      rw [hval z hz]; exact IGBlueprint.Lib.N29_5.dia_mem _
    · show _ = IGBlueprint.Lib.N29_5.diaInv (value (l.chart (pt z)))
      rw [hval z hz, IGBlueprint.Lib.N29_5.diaInv_dia]
  · intro z hz w hw h
    have h1 : l.chart (pt z) = l.chart (pt w) := by rw [(hH z hz).1, (hH w hw).1, h]
    have h2 := hbij.injOn (subset_closure (show pt z ∈ half from ⟨z, hz, rfl⟩))
      (subset_closure (show pt w ∈ half from ⟨w, hw, rfl⟩)) h1
    exact OnePoint.coe_injective h2

/-! ### The times of a lifted line -/

private theorem lift_times {a : Passage} {X : Curve} (h : a.lifts X) :
    (∀ t, ∃ s ∈ Icc (0 : ℝ) 1, X.run s = pt (cexp (a.pos t))) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, X.run s = pt 0 ∨ X.run s = pole ∨ ∃ t, X.run s = pt (cexp (a.pos t))) := by
  have e : X = Curve.ofFun (IGBlueprint.Lib.N77_0.proj a.pos) := by
    rw [← h.2, IGBlueprint.Lib.N77_0.map_expPacked h.1]
  obtain ⟨ψ, hψ⟩ := IGBlueprint.Lib.N62_7Fin.exists_clocked (IGBlueprint.Lib.N77_0.continuousOn_proj h.1)
  have hrun : ∀ u ∈ Icc (0 : ℝ) 1, X.run (ψ u) = IGBlueprint.Lib.N77_0.proj a.pos u := fun u hu => by
    rw [e]; exact hψ.run u hu
  refine ⟨fun t => ?_, fun s hs => ?_⟩
  · have hu := Ioo_subset_Icc_self (IGBlueprint.Lib.N29_5.logistic_mem t)
    refine ⟨_, hψ.maps hu, ?_⟩
    rw [hrun _ hu, IGBlueprint.Lib.N77_0.proj_mem _ (IGBlueprint.Lib.N29_5.logistic_mem t),
      IGBlueprint.Lib.N29_5.logit_logistic]
  · obtain ⟨u, hu, rfl⟩ := hψ.surj hs
    rw [hrun u hu]
    rcases IGBlueprint.Lib.N29_5Fin.Icc_cases hu with rfl | rfl | hu'
    · exact Or.inl (IGBlueprint.Lib.N77_0.proj_zero _)
    · exact Or.inr (Or.inl (IGBlueprint.Lib.N77_0.proj_one _))
    · exact Or.inr (Or.inr ⟨_, IGBlueprint.Lib.N77_0.proj_mem _ hu'⟩)

/-! ### The lens chart of an experiment -/

/-- Everything the chart of the lens of the colour `j` does, up to its own line. -/
theorem chart_facts {x : DirectedPair} (hord : orderedLifts (liftA x) (liftB x) x) (e : Exp) (j : Bool)
    (hl : ∃ l, lensProp e x j l) (hex : ∃ u ∈ H, (lensOf e x j).liftMap u = e.logSeed j)
    (hseed : e.seed j ≠ 0) :
    (chartSeed e x j ∈ H ∧ (lensOf e x j).project (chartSeed e x j) = e.seed j) ∧
    ContinuousOn (lensOf e x j).project {z : ℂ | 0 ≤ z.im ∧ z ≠ 0} ∧
    InjOn (lensOf e x j).project H ∧
    (∀ z ∈ H, pt ((lensOf e x j).project z) ∉ x.1.trace ∪ x.2.trace) ∧
    (∀ y : ℝ, (if e.side j ≠ j then 0 < y else y < 0) →
      ∃ s ∈ Icc (0 : ℝ) 1, (pr x j).run s = pt ((lensOf e x j).project (y : ℂ))) ∧
    (∀ y : ℝ, y ≠ 0 → ∀ z ∈ H, (lensOf e x j).project z ≠ (lensOf e x j).project (y : ℂ)) := by
  have hspec : lensProp e x j (lensOf e x j) := Classical.epsilon_spec hl
  have hcs : chartSeed e x j ∈ H ∧ (lensOf e x j).liftMap (chartSeed e x j) = e.logSeed j :=
    Classical.epsilon_spec (p := fun u => u ∈ H ∧ (lensOf e x j).liftMap u = e.logSeed j) hex
  set l := lensOf e x j with hld
  obtain ⟨hA, hB, hi⟩ := hord
  have e0 : ∀ a : Passage, a.translate 0 = a := fun a => by
    have h : ∀ t, deck 0 (a.pos t) = a.pos t := fun t => by simp [deck]
    cases a
    simp only [Passage.translate, Function.comp_def, h]
  have h0 := hi 0
  have h1 := hi 1
  dsimp only at h0 h1
  rw [e0, e0, zero_add] at h0
  set A := liftA x with hAd
  set B := liftB x with hBd
  have lAB : Bel A.pos B.pos := ⟨h0.1.1, h0.1.2.1⟩
  have lBC : Bel B.pos (deck 1 ∘ A.pos) := ⟨h0.2.1.1, h0.2.1.2.1⟩
  have lCD : Bel (deck 1 ∘ A.pos) (deck 1 ∘ B.pos) := ⟨h1.1.1, h1.1.2.1⟩
  have hPA : PL A.pos := IGBlueprint.Lib.N29_5.properLine_of_line hA.1
  have hPB : PL B.pos := IGBlueprint.Lib.N29_5.properLine_of_line hB.1
  have hPC : PL (A.translate 1).pos := IGBlueprint.Lib.N29_2.properLine_deck hPA 1
  have lDE : Bel (deck 1 ∘ B.pos) (deck 1 ∘ (A.translate 1).pos) :=
    ⟨by rw [down_deck hPB, down_deck hPC]; exact image_mono lBC.1,
      by rw [up_deck, up_deck]; exact image_mono lBC.2⟩
  have LA := lift_times hA
  have LB := lift_times hB
  -- the walls, whichever side
  obtain ⟨a, c, ha, hC, hac, hcd, hde, hinc, hAB, hown⟩ :
      ∃ a c : Passage, PL a.pos ∧ PL c.pos ∧ Bel a.pos c.pos ∧ Bel c.pos (deck 1 ∘ a.pos) ∧
        Bel (deck 1 ∘ a.pos) (deck 1 ∘ c.pos) ∧ l.incident a c ∧
        (∀ w, (∀ (k : ℤ) (t : ℝ), w ≠ deck k (a.pos t) ∧ w ≠ deck k (c.pos t)) →
          ∀ t, cexp w ≠ cexp (A.pos t) ∧ cexp w ≠ cexp (B.pos t)) ∧
        (∀ y : ℝ, (if e.side j ≠ j then 0 < y else y < 0) → ∀ (w : ℂ),
          (0 < y → ∃ t, w = a.pos t) → (y < 0 → ∃ t, w = c.pos t) →
          ∃ s ∈ Icc (0 : ℝ) 1, (pr x j).run s = pt (cexp w)) := by
    have off : ∀ (w z : ℂ), (∀ k : ℤ, w ≠ deck k z) → cexp w ≠ cexp z := fun w z h he => by
      obtain ⟨k, hk⟩ := exists_deck he
      exact h k hk
    have hspec1 := hspec.1
    cases hs : e.side j
    · rw [hs, if_neg Bool.false_ne_true] at hspec1
      refine ⟨B, A.translate 1, hPB, hPC, lBC, lCD, lDE, hspec1, fun w h t => ?_, fun y hy w hp hn => ?_⟩
      · refine ⟨off _ _ fun k hk => (h (k - 1) t).2 ?_, off _ _ fun k => (h k t).1⟩
        show w = deck (k - 1) (deck 1 (A.pos t))
        rw [deck_add, sub_add_cancel]; exact hk
      · cases j
        · rw [if_neg (by decide)] at hy
          obtain ⟨t, rfl⟩ := hn hy
          obtain ⟨s, hs', h⟩ := LA.1 t
          refine ⟨s, hs', ?_⟩
          show x.1.run s = pt (cexp (deck 1 (A.pos t)))
          rw [exp_deck]; exact h
        · rw [if_pos (by decide)] at hy
          obtain ⟨t, rfl⟩ := hp hy
          exact LB.1 t
    · rw [hs, if_pos rfl] at hspec1
      refine ⟨A, B, hPA, hPB, lAB, lBC, lCD, hspec1,
        fun w h t => ⟨off _ _ fun k => (h k t).1, off _ _ fun k => (h k t).2⟩, fun y hy w hp hn => ?_⟩
      cases j
      · rw [if_pos (by decide)] at hy
        obtain ⟨t, rfl⟩ := hp hy
        exact LA.1 t
      · rw [if_neg (by decide)] at hy
        obtain ⟨t, rfl⟩ := hn hy
        exact LB.1 t
  obtain ⟨W1, W2, W3, W4, W5⟩ := lens_walls ha hC hac hinc
  have hproj : ∀ z, l.project z = cexp (l.liftMap z) := fun _ => rfl
  have hoff : ∀ z ∈ H, ∀ (k : ℤ) (t : ℝ), l.liftMap z ≠ deck k (a.pos t) ∧ l.liftMap z ≠ deck k (c.pos t) :=
    fun z hz => gap_off ha hC hac hcd hde (W1 z hz)
  refine ⟨⟨hcs.1, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · have h : e.logSeed j = deck (e.2.2.2.1 j) (Complex.log (e.seed j)) := by
      unfold Exp.logSeed deck
      push_cast
      ring
    rw [hproj, hcs.2, h, exp_deck, Complex.exp_log hseed]
  · exact Complex.continuous_exp.comp_continuousOn W4
  · intro z hz w hw h
    rw [hproj, hproj] at h
    exact W5 hz hw (gap_exp ha hac hcd (W1 z hz) (W1 w hw) h)
  · intro z hz
    have hne := hAB _ (hoff z hz)
    have key : ∀ (X : Curve) (w : ℝ → ℂ), (∀ s ∈ Icc (0 : ℝ) 1, X.run s = pt 0 ∨ X.run s = pole ∨
        ∃ t, X.run s = pt (cexp (w t))) → (∀ t, cexp (l.liftMap z) ≠ cexp (w t)) →
        pt (l.project z) ∉ X.trace := by
      rintro X w hX hw ⟨s, hs, h⟩
      rcases hX s hs with h' | h' | ⟨t, h'⟩
      · rw [h'] at h
        exact Complex.exp_ne_zero _ (OnePoint.coe_injective h).symm
      · rw [h'] at h
        exact OnePoint.infty_ne_coe _ h
      · rw [h'] at h
        exact hw t (OnePoint.coe_injective h).symm
    rintro (h | h)
    · exact key x.1 A.pos LA.2 (fun t => (hne t).1) h
    · exact key x.2 B.pos LB.2 (fun t => (hne t).2) h
  · intro y hy
    exact hown y hy _ (W2 y) (W3 y)
  · intro y hy z hz h
    rw [hproj, hproj] at h
    obtain ⟨k, hk⟩ := exists_deck h
    rcases lt_or_gt_of_ne hy with hy | hy
    · obtain ⟨t, ht⟩ := W3 y hy
      exact (hoff z hz k t).2 (by rw [hk, ht])
    · obtain ⟨t, ht⟩ := W2 y hy
      exact (hoff z hz k t).1 (by rw [hk, ht])

/-- A thin tube about a route to the own line stays in the disk, and its feet are visited at the good times. -/
theorem tube_facts {x : DirectedPair} (hord : orderedLifts (liftA x) (liftB x) x) (e : Exp)
    (I : Bool → ℚ × ℚ) (hI : goodTimes x I) (j : Bool) (hl : ∃ l, lensProp e x j l)
    (hex : ∃ u ∈ H, (lensOf e x j).liftMap u = e.logSeed j) (hseed : e.seed j ≠ 0) (y : ℝ) (c : ℝ → ℂ)
    (hy : if e.side j ≠ j then 0 < y else y < 0)
    (hown : ∃ a ∈ Ioo ((I j).1 : ℝ) (I j).2, pt ((lensOf e x j).project (y : ℂ)) = (pr x j).run a)
    (hc : Continuous c) (h1 : c 1 = (y : ℂ)) (hH : ∀ t ∈ Ico (0 : ℝ) 1, c t ∈ H)
    (hball : ∀ t ∈ unitInterval, (lensOf e x j).project (c t) ∈ Metric.ball (e.seed j) (e.radius j)) :
    ∃ δ > 0, (∀ z : ℂ, 0 ≤ z.im → (∃ t ∈ unitInterval, dist z (c t) < δ) →
        z ≠ 0 ∧ (lensOf e x j).project z ∈ Metric.ball (e.seed j) (e.radius j)) ∧
      ∀ y' : ℝ, |y' - y| < δ → (if e.side j ≠ j then 0 < y' else y' < 0) ∧
        ∃ a ∈ Ioo ((I j).1 : ℝ) (I j).2, pt ((lensOf e x j).project (y' : ℂ)) = (pr x j).run a := by
  obtain ⟨-, hcont, -, -, hline, -⟩ := chart_facts hord e j hl hex hseed
  set l := lensOf e x j with hld
  have hy0 : y ≠ 0 := by
    split at hy
    · exact hy.ne'
    · exact hy.ne
  set W : Set ℂ := {z : ℂ | 0 ≤ z.im ∧ z ≠ 0} with hW
  obtain ⟨O, hO, hOW⟩ := continuousOn_iff'.1 hcont (Metric.ball (e.seed j) (e.radius j)) Metric.isOpen_ball
  have hK : IsCompact (c '' unitInterval) := isCompact_Icc.image hc
  have hKW : c '' unitInterval ⊆ O ∩ {0}ᶜ := by
    rintro _ ⟨t, ht, rfl⟩
    have hw : c t ∈ W := by
      rcases ht.2.lt_or_eq with h | h
      · have h' : 0 < (c t).im := hH t ⟨ht.1, h⟩
        exact ⟨h'.le, fun h0 => by rw [h0] at h'; simp at h'⟩
      · rw [h, h1]
        exact ⟨by simp, by exact_mod_cast hy0⟩
    have h2 : c t ∈ l.project ⁻¹' Metric.ball (e.seed j) (e.radius j) ∩ W := ⟨hball t ht, hw⟩
    rw [hOW] at h2
    exact ⟨h2.1, hw.2⟩
  obtain ⟨δ₁, hδ₁, hsub⟩ := hK.exists_thickening_subset_open (hO.inter isOpen_compl_singleton) hKW
  -- times near the foot
  obtain ⟨a, haI, ha⟩ := hown
  set m : Bool → ℝ := fun k => if k = j then a else (((I k).1 : ℝ) + ((I k).2 : ℝ)) / 2 with hm
  have hmI : ∀ k, m k ∈ Ioo ((I k).1 : ℝ) (I k).2 := fun k => by
    by_cases hk : k = j
    · simp only [hm, if_pos hk]; rw [hk]; exact haI
    · simp only [hm, if_neg hk]
      have := (hI.1 k).2.1
      constructor <;> linarith
  have htimes := (hI.2 m hmI j).1
  have hmj : m j = a := by simp [hm]
  rw [hmj] at htimes
  set K := (pr x j).run '' (unitInterval \ Ioo ((I j).1 : ℝ) (I j).2) with hKd
  have hKc : IsClosed K := ((isCompact_Icc.diff isOpen_Ioo).image_of_continuousOn
    ((IGBlueprint.Lib.N1_2.continuousOn_run _).mono sdiff_subset)).isClosed
  have hzK : l.project (y : ℂ) ∈ (fun w : ℂ => (pt w : Sph)) ⁻¹' Kᶜ := by
    rintro ⟨s, hs, hsz⟩
    have h2 : s ∈ (pr x j).times ((pr x j).run a) := ⟨hs.1, hsz.trans ha⟩
    rw [htimes, mem_singleton_iff] at h2
    exact hs.2 (h2 ▸ haI)
  obtain ⟨ε, hε, hεb⟩ := Metric.isOpen_iff.1 (hKc.isOpen_compl.preimage OnePoint.continuous_coe) _ hzK
  have hyW : ∀ᶠ y' : ℝ in 𝓝 y, (y' : ℂ) ∈ W := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hy0] with y' hy'
    exact ⟨by simp, by exact_mod_cast hy'⟩
  have hca : ∀ᶠ y' : ℝ in 𝓝 y, dist (l.project (y' : ℂ)) (l.project (y : ℂ)) < ε := by
    have h2 : Tendsto (fun y' : ℝ => (y' : ℂ)) (𝓝 y) (𝓝[W] (y : ℂ)) :=
      tendsto_nhdsWithin_iff.2 ⟨Complex.continuous_ofReal.tendsto _, hyW⟩
    have h3 := (hcont (y : ℂ) ⟨by simp, by exact_mod_cast hy0⟩).tendsto.comp h2
    exact Metric.tendsto_nhds.1 h3 ε hε
  obtain ⟨δ₂, hδ₂, hδ₂b⟩ := Metric.eventually_nhds_iff.1 hca
  refine ⟨min δ₁ (min δ₂ |y|), lt_min hδ₁ (lt_min hδ₂ (abs_pos.2 hy0)), fun z hz ht => ?_, fun y' hy' => ?_⟩
  · obtain ⟨t, ht, hd⟩ := ht
    have h2 : z ∈ O ∩ {0}ᶜ := hsub (Metric.mem_thickening_iff.2
      ⟨c t, mem_image_of_mem _ ht, hd.trans_le (min_le_left _ _)⟩)
    have h3 : z ∈ O ∩ W := ⟨h2.1, hz, h2.2⟩
    rw [← hOW] at h3
    exact ⟨h2.2, h3.1⟩
  · have h2 : |y' - y| < |y| := hy'.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hs : if e.side j ≠ j then 0 < y' else y' < 0 := by
      rw [abs_lt] at h2
      split at hy
      · rename_i h
        rw [if_pos h]; rw [abs_of_pos hy] at h2; linarith [h2.1]
      · rename_i h
        rw [if_neg h]; rw [abs_of_neg hy] at h2; linarith [h2.2]
    refine ⟨hs, ?_⟩
    obtain ⟨s, hs01, hsr⟩ := hline y' hs
    have h3 : dist (l.project (y' : ℂ)) (l.project (y : ℂ)) < ε := by
      refine hδ₂b ?_
      rw [Real.dist_eq]
      exact hy'.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    refine ⟨s, ?_, hsr.symm⟩
    by_contra hcon
    exact hεb h3 ⟨s, ⟨hs01, hcon⟩, hsr⟩

variable (p : PairParameters) (P : Measure DirectedPair)

theorem near_good (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) :
    ∀ᵐ x ∂P, ∀ (e : Exp) (I : Bool → ℚ × ℚ), goodTimes x I → placeNear e x I → ∀ (j : Bool) (γ : Ray),
      nearRay (chartSeed e x j) γ →
      IGBlueprint.Lib.N78_1.LandIdx (chartSeed e x j) γ (if e.side j ≠ j then 0 else 1) →
      rayGood e x I j γ := by
  filter_upwards [IGBlueprint.Lib.N77_1Fin.lifts_ordered p P hP] with x hord e I _ hpl j γ hγ hli
  change orderedLifts (liftA x) (liftB x) x at hord
  obtain ⟨hl, hex, h0, -, hfar, hside, hown, hball⟩ := hpl.2.2 j
  obtain ⟨⟨hu, hΦu⟩, hcont, hinj, hoff, -, hsep⟩ := chart_facts hord e j hl hex h0
  obtain ⟨y, hyu, hlands, hstart, hfin, hopen, σ, hσ, hsimp, hdisj⟩ := hγ
  set u := chartSeed e x j with hud
  have huim : 0 < u.im := hu
  have hsign : if e.side j ≠ j then 0 < y else y < 0 := by
    rw [abs_lt] at hyu
    split at hside
    · rename_i h
      rw [if_pos h]; rw [abs_of_pos hside] at hfar; linarith [hyu.1]
    · rename_i h
      rw [if_neg h]; rw [abs_of_neg hside] at hfar; linarith [hyu.2]
  have hy0 : y ≠ 0 := by
    split at hsign
    · exact hsign.ne'
    · exact hsign.ne
  set l := lensOf e x j with hld
  set Φ := l.project with hΦ
  set α := Ray.limitPath hWin u γ with hα
  set v : ℝ → ℂ := fun s => value (α.run s) with hv
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hv0 : α.run 0 = pt u := hstart
  have hv1 : α.run 1 = pt (y : ℂ) := hfin
  have hmid : ∀ s ∈ Ioo (0 : ℝ) 1, ∃ z ∈ H ∩ Metric.ball (u.re : ℂ) (5 / 2 * u.im), α.run s = pt z := by
    intro s hs
    obtain ⟨z, hz, h⟩ := hopen (mem_image_of_mem _ hs)
    exact ⟨z, hz, h.symm⟩
  -- every point before the end is inside the half disk
  have hin : ∀ s ∈ Ico (0 : ℝ) 1, α.run s = pt (v s) ∧ v s ∈ H ∧ Φ (v s) ∈ Metric.ball (e.seed j) (e.radius j) ∨
      s = 0 ∧ α.run s = pt (v s) ∧ v s = u := by
    intro s hs
    rcases hs.1.eq_or_lt with h | h
    · refine Or.inr ⟨h.symm, ?_, ?_⟩
      · have : v s = u := by simp only [hv, ← h, hv0]; rfl
        rw [this, ← h]; exact hv0
      · simp only [hv, ← h, hv0]; rfl
    · obtain ⟨z, ⟨hz, hzb⟩, hr⟩ := hmid s ⟨h, hs.2⟩
      have hvz : v s = z := by simp only [hv, hr]; rfl
      refine Or.inl ⟨by rw [hvz]; exact hr, by rw [hvz]; exact hz, ?_⟩
      rw [hvz]
      refine hball z ?_ (show 0 < z.im from hz).le
      rw [Metric.mem_ball, dist_eq_norm] at hzb
      exact hzb.le
  have hvH : ∀ s ∈ Ico (0 : ℝ) 1, α.run s = pt (v s) ∧ v s ∈ H := by
    intro s hs
    rcases hin s hs with h | ⟨-, h, h'⟩
    · exact ⟨h.1, h.2.1⟩
    · exact ⟨h, h' ▸ hu⟩
  have hv1' : v 1 = (y : ℂ) := by simp only [hv, hv1]; rfl
  have hrv : ∀ s ∈ Icc (0 : ℝ) 1, α.run s = pt (v s) ∧ v s ∈ {z : ℂ | 0 ≤ z.im ∧ z ≠ 0} := by
    intro s hs
    rcases hs.2.lt_or_eq with h | h
    · obtain ⟨h1, h2⟩ := hvH s ⟨hs.1, h⟩
      have h3 : 0 < (v s).im := h2
      exact ⟨h1, h3.le, fun h4 => by rw [h4] at h3; simp at h3⟩
    · rw [h, hv1']
      exact ⟨hv1, by simp, by exact_mod_cast hy0⟩
  set F : ℝ → Sph := atInfinity Φ ∘ α.run with hF
  have hFv : ∀ s ∈ Icc (0 : ℝ) 1, F s = pt (Φ (v s)) := by
    intro s hs
    show atInfinity Φ (α.run s) = _
    rw [(hrv s hs).1]; rfl
  have hvc : ContinuousOn v (Icc 0 1) := by
    intro s hs
    have h1 : ContinuousAt value (α.run s) := by
      rw [(hrv s hs).1]
      exact (OnePoint.isOpenEmbedding_coe.continuousAt_iff).1 continuousAt_id
    exact h1.comp_continuousWithinAt (IGBlueprint.Lib.N1_2.continuousOn_run α s hs)
  have hFc : ContinuousOn F (Icc 0 1) :=
    (OnePoint.continuous_coe.comp_continuousOn (hcont.comp hvc fun s hs => (hrv s hs).2)).congr hFv
  obtain ⟨φ, hφ⟩ := IGBlueprint.Lib.N62_7Fin.exists_clocked hFc
  have hrun : ∀ s ∈ Icc (0 : ℝ) 1, (auxPath e x j γ).run (φ s) = F s := hφ.run
  have hφ0 : φ 0 = 0 := hφ.toClk.zero
  have hφ1 : φ 1 = 1 := hφ.toClk.one
  have hfinish : (auxPath e x j γ).finish = pt (Φ (y : ℂ)) := by
    show (auxPath e x j γ).run 1 = _
    have h := hrun 1 h11
    rw [hφ1] at h
    rw [h, hFv 1 h11, hv1']
  -- the point of the own line is not the image of an inside point
  have hne1 : ∀ s ∈ Ico (0 : ℝ) 1, F s ≠ F 1 := by
    intro s hs h
    rw [hFv s (Ico_subset_Icc_self hs), hFv 1 h11, hv1'] at h
    exact hsep y hy0 _ (hvH s hs).2 (OnePoint.coe_injective h)
  have hFin : ∀ s ∈ Ico (0 : ℝ) 1, ∀ t ∈ Ico (0 : ℝ) 1, F s = F t → α.run s = α.run t := by
    intro s hs t ht h
    rw [hFv s (Ico_subset_Icc_self hs), hFv t (Ico_subset_Icc_self ht)] at h
    rw [(hvH s hs).1, (hvH t ht).1, hinj (hvH s hs).2 (hvH t ht).2 (OnePoint.coe_injective h)]
  have hσI : σ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hσ
  have hsub1 : Icc σ 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hσ.1.le le_rfl
  have hFinj : InjOn F (Icc σ 1) := by
    intro s hs t ht h
    rcases hs.2.lt_or_eq with hs1 | hs1
    · rcases ht.2.lt_or_eq with ht1 | ht1
      · exact hsimp hs ht (hFin s ⟨(hsub1 hs).1, hs1⟩ t ⟨(hsub1 ht).1, ht1⟩ h)
      · exact absurd (ht1 ▸ h) (hne1 s ⟨(hsub1 hs).1, hs1⟩)
    · rcases ht.2.lt_or_eq with ht1 | ht1
      · exact absurd (hs1 ▸ h.symm) (hne1 t ⟨(hsub1 ht).1, ht1⟩)
      · rw [hs1, ht1]
  have hFdis : ∀ s ∈ Ico 0 σ, ∀ t ∈ Icc σ 1, F s ≠ F t := by
    intro s hs t ht h
    have hs1 : s ∈ Ico (0 : ℝ) 1 := ⟨hs.1, hs.2.trans hσ.2⟩
    rcases ht.2.lt_or_eq with ht1 | ht1
    · exact Set.disjoint_left.1 hdisj (mem_image_of_mem _ hs)
        ⟨t, ht, (hFin s hs1 t ⟨(hsub1 ht).1, ht1⟩ h).symm⟩
    · exact hne1 s hs1 (ht1 ▸ h)
  have hσ1 : σ ∈ Icc σ 1 := ⟨le_rfl, hσ.2.le⟩
  have h1σ : (1 : ℝ) ∈ Icc σ 1 := ⟨hσ.2.le, le_rfl⟩
  have h0σ : (0 : ℝ) ∈ Ico 0 σ := ⟨le_rfl, hσ.1⟩
  have hφσ : φ σ ∈ Ioo (0 : ℝ) 1 := by
    have h := hφ.maps hσI
    refine ⟨lt_of_le_of_ne h.1 fun h' => ?_, lt_of_le_of_ne h.2 fun h' => ?_⟩
    · have h2 := hrun σ hσI
      rw [← h', ← hφ0, hrun 0 h01] at h2
      exact hFdis 0 h0σ σ hσ1 h2
    · have h2 := hrun σ hσI
      rw [h', ← hφ1, hrun 1 h11] at h2
      exact hσ.2.ne (hFinj hσ1 h1σ h2.symm)
  have hback : ∀ r ∈ Icc (φ σ) 1, ∃ s ∈ Icc σ 1, φ s = r := by
    intro r hr
    obtain ⟨s, hs, rfl⟩ := hφ.surj (show r ∈ Icc (0 : ℝ) 1 from ⟨hφσ.1.le.trans hr.1, hr.2⟩)
    rcases le_or_gt σ s with h | h
    · exact ⟨s, ⟨h, hs.2⟩, rfl⟩
    · exact ⟨σ, hσ1, le_antisymm hr.1 (hφ.mono hs hσI h.le)⟩
  have hfore : ∀ r ∈ Ico 0 (φ σ), ∃ s ∈ Ico 0 σ, φ s = r := by
    intro r hr
    obtain ⟨s, hs, rfl⟩ := hφ.surj (show r ∈ Icc (0 : ℝ) 1 from ⟨hr.1, (hr.2.trans hφσ.2).le⟩)
    refine ⟨s, ⟨hs.1, not_le.1 fun h => ?_⟩, rfl⟩
    exact absurd (hφ.mono hσI hs h) (not_le.2 hr.2)
  refine ⟨y, ⟨hsign, hlands⟩, hown y hyu, hfinish, ⟨φ σ, hφσ, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr r' hr' h
    obtain ⟨s, hs, rfl⟩ := hback r hr
    obtain ⟨t, ht, rfl⟩ := hback r' hr'
    rw [hrun s (hsub1 hs), hrun t (hsub1 ht)] at h
    rw [hFinj hs ht h]
  · rw [Set.disjoint_left]
    rintro _ ⟨r, hr, rfl⟩ ⟨r', hr', h⟩
    obtain ⟨s, hs, rfl⟩ := hfore r hr
    obtain ⟨t, ht, rfl⟩ := hback r' hr'
    rw [hrun t (hsub1 ht), hrun s ⟨hs.1, hs.2.le.trans hσ.2.le⟩] at h
    exact hFdis s hs t ht h.symm
  · show (auxPath e x j γ).run 0 = _
    have h := hrun 0 h01
    rw [hφ0] at h
    have : v 0 = u := by simp only [hv, hv0]; rfl
    rw [h, hFv 0 h01, this, hΦu]
  · rintro _ ⟨r, hr, rfl⟩
    obtain ⟨s, hs, rfl⟩ := hφ.surj (Ioo_subset_Icc_self hr)
    have hs0 : s ≠ 0 := fun h => by rw [h, hφ0] at hr; exact hr.1.ne' rfl
    have hs1 : s ≠ 1 := fun h => by rw [h, hφ1] at hr; exact hr.2.ne rfl
    have hs' : s ∈ Ico (0 : ℝ) 1 := ⟨hs.1, lt_of_le_of_ne hs.2 hs1⟩
    rcases hin s hs' with h | h
    · rw [hrun s hs, hFv s hs]
      refine mem_image_of_mem pt ?_
      show Φ (v s) ∈ interior (Metric.ball (e.seed j) (e.radius j))
      rw [Metric.isOpen_ball.interior_eq]
      exact h.2.2
    · exact absurd h.1 hs0
  · rw [Set.disjoint_left]
    rintro _ ⟨⟨r, hr, rfl⟩, hnf⟩ htr
    obtain ⟨s, hs, rfl⟩ := hφ.surj hr
    have hs1 : s ≠ 1 := fun h => hnf (by rw [h, hφ1]; rfl)
    have hs' : s ∈ Ico (0 : ℝ) 1 := ⟨hs.1, lt_of_le_of_ne hs.2 hs1⟩
    rw [hrun s hs, hFv s hs] at htr
    exact hoff _ (hvH s hs').2 htr
  · refine hball _ ?_ (by simp)
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    linarith [abs_nonneg (y - u.re)]
  · intro y' hy'
    have e' : (if e.side j ≠ j then (0:ℤ) else 1) = if 0 < y' then 0 else 1 := by
      have hs := hy'.1
      split at hs
      · rename_i h
        rw [if_pos h, if_pos hs]
      · rename_i h
        rw [if_neg h, if_neg (not_lt.2 hs.le)]
    rw [← e']
    exact hli y' hy'.2

#print axioms chart_facts
#print axioms tube_facts
#print axioms near_good

theorem flow_ray_prob (q : ℝ) (hq : q ∈ Ioo (0:ℝ) 4) (L R b : ℝ) (u : ℂ) (hu : u ∈ H) :
    IsProbabilityMeasure ((maximal (Seed.flow q 0 0) (around hWin u)
      (fun w => lensMean L R (w + u) + b)).map Prod.fst) := by
  have hk : flowing q := ⟨hq.1, hq.2⟩
  have hm : Harmonic (points hWin) (lensMean L R) := by
    intro z hz
    have h := (Lib.N7_4.harmonicOnNhd_arg_H z hz).const_smul (c := (L - R) / π)
    have h2 := (InnerProductSpace.harmonicAt_const (x := z) R).add h
    have e : lensMean L R = (fun _ => R) + ((L - R) / π) • fun w : ℂ => w.arg := by
      funext w
      simp [lensMean, div_mul_eq_mul_div, mul_div_assoc]
    rw [e]; exact h2
  have hc : IsConnected (points hWin) :=
    ⟨⟨Complex.I, by show 0 < Complex.I.im; simp⟩, (convex_halfSpace_im_gt 0).isPreconnected⟩
  have hU := Lib.N30_2Around.properData_around (U := hWin) (z := u) b Lib.N6_4Fin.greenian_hWin
    Lib.N27_1.hWin_ne_top hc hm hu
  have := Lib.N27_1.isProb_maximal Lib.N30_2Fin.h22 (Lib.N27_1.flow_good' hk) hU
  exact ⟨by rw [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ, measure_univ]⟩

/-- The merging value on the landing side, in all four cases. -/
theorem wall_vals (p : PairParameters) (h : chi p.q ≠ 0) (t j : Bool) :
    (t ≠ j → bankR p t + rayAngle p t j * chi p.q = -lam p.q) ∧
    (¬ t ≠ j → bankL p t + rayAngle p t j * chi p.q = lam p.q) := by
  cases t <;> cases j <;> simp [bankR, bankL, rayAngle] <;> field_simp <;> ring

theorem ray_support (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) :
    ∀ᵐ x ∂P, ∀ (e : Exp) (I : Bool → ℚ × ℚ), goodTimes x I → placeNear e x I →
      ∀ j : Bool, 0 < auxLaw p e x j {γ | rayGood e x I j γ} := by
  filter_upwards [near_good p P hp hP u hu] with x hx
  intro e I hg hpl j
  obtain ⟨hl, hex, -, -, hfar, hside, -, -⟩ := hpl.2.2 j
  have hu : chartSeed e x j ∈ H := (Classical.epsilon_spec (p := fun u => u ∈ H ∧
    (lensOf e x j).liftMap u = e.logSeed j) hex).1
  have hu1 : (chartSeed e x j).im = 1 := by
    have h1 := Classical.epsilon_spec (p := lensProp e x j) hl
    obtain ⟨hinc, ⟨u', hu'H, hu'1, hu'⟩, -⟩ := h1
    have hv : (lensOf e x j).valid := by
      split at hinc
      · exact hinc.1
      · exact hinc.1
    have h2 := (Classical.epsilon_spec (p := fun u => u ∈ H ∧ (lensOf e x j).liftMap u = e.logSeed j) hex).2
    have h3 : chartSeed e x j = u' :=
      IGBlueprint.Lib.N34_4.liftMap_injOn hv hu hu'H (h2.trans hu'.symm)
    rw [h3]; exact hu'1
  set b := rayAngle p (e.side j) j * (Seed.flow p.q 0 0).σ with hb
  set L := bankL p (e.side j) + b with hLdef
  set R := bankR p (e.side j) + b with hRdef
  have hmean : (fun w => lensMean (bankL p (e.side j)) (bankR p (e.side j)) (w + chartSeed e x j) + b) =
      fun w => lensMean L R (w + chartSeed e x j) := by
    funext w
    simp only [lensMean, hLdef, hRdef]
    ring
  have hchi : chi p.q ≠ 0 := by
    have h1 : 0 < Real.sqrt p.q := Real.sqrt_pos.2 hp.1.1
    have h2 : Real.sqrt p.q < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num; exact hp.1.2
    have h3 : 0 < 2 / Real.sqrt p.q - Real.sqrt p.q / 2 := by
      rw [sub_pos, div_lt_div_iff₀ (by norm_num) h1]; nlinarith
    exact h3.ne'
  have hσ : (Seed.flow p.q 0 0).σ = chi p.q := by
    rfl
  have hprob : IsProbabilityMeasure (flowRayLaw p e x j) := flow_ray_prob p.q hp.1 _ _ _ _ hu
  have haux : auxLaw p e x j = flowRayLaw p e x j := if_pos ⟨hl, hprob⟩
  have hflow : flowRayLaw p e x j = (maximal (Seed.flow p.q 0 0) (around hWin (chartSeed e x j))
      (fun w => lensMean L R (w + chartSeed e x j))).map Prod.fst := by
    rw [← hmean]; rfl
  set u := chartSeed e x j with hud
  have him : 0 < u.im := hu
  set c : ℝ := if e.side j ≠ j then -lam p.q else lam p.q with hcd
  have hwR : 0 < u.re → R = c := by
    intro h0
    have hs : e.side j ≠ j := by
      by_contra hc'
      rw [if_neg (not_not.2 hc')] at hside
      exact absurd h0 (not_lt.2 hside.le)
    rw [hcd, if_pos hs]; exact (wall_vals p hchi (e.side j) j).1 hs
  have hwL : u.re < 0 → L = c := by
    intro h0
    have hs : ¬ e.side j ≠ j := by
      intro hc'
      rw [if_pos hc'] at hside
      exact absurd h0 (not_lt.2 hside.le)
    rw [hcd, if_neg hs]; exact (wall_vals p hchi (e.side j) j).2 hs
  have hc : c = lam p.q ∨ c = -lam p.q := by
    rw [hcd]; split
    · exact Or.inr rfl
    · exact Or.inl rfl
  rw [haux, hflow]
  have hidx : (if c = lam p.q then (1:ℤ) else 0) = if e.side j ≠ j then 0 else 1 := by
    have h0 : lam p.q ≠ 0 := IGBlueprint.Lib.N78_1.lam_ne ⟨hp.1.1, hp.1.2⟩
    rw [hcd]
    by_cases hs : e.side j ≠ j
    · rw [if_pos hs, if_pos hs, if_neg fun h => h0 (by linarith)]
    · rw [if_neg hs, if_neg hs, if_pos rfl]
  have hwall := wall_near p.q hp.1 c hc
  rw [hidx] at hwall
  exact (transport_near p.q hp.1 L R c u hu hu1 hfar hwR hwL _ hwall).trans_le
    (measure_mono fun γ hγ => hx e I hg hpl j γ hγ.1 hγ.2)

end IGBlueprint.E3


end
end

/-! ### from PlaceOfTimes.lean -/
section
/-! Seeds next to their own lines at the good times (78.1). The words of 78.1 carry their own copies of
the definitions of `S77OrderedData` (identical text), so they cannot be imported together with the lemmas on lines used
here: the definitions are copied word for word from the root. -/


set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

/-! ### Two lenses of one pair of lines with a common point, seed at height one

`mem_openTrace_between` to `chart_eq`, `liftMap_diff` among them, are copied word for word from
`LensHeight.lean` (where they are private), and `same_chart` follows its `unique_height_one`; the cell
hypothesis there is replaced by `same_ends`, proved from the gap cell of `N40_4FinPrt`. -/

namespace IGBlueprint.LensSame

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_5 IGBlueprint.Lib.N29_7Fin

private lemma mem_openTrace_between {A : Curve} {x y z : Sph} (h : A.precedes x y)
    (hz : z ∈ (A.between x y).trace) (hx : z ≠ x) (hy : z ≠ y) :
    z ∈ (A.between x y).openTrace := by
  obtain ⟨u, hu, rfl⟩ := hz
  have h0 : (A.between x y).run 0 = x := by
    have h1 : (A.between x y).start = A.run (A.firstTime {x}) := Lib.N1_1J.part_start _ _ _
    exact h1.trans (N17_2Step.firstTime_spec h.1).2
  have h1 : (A.between x y).run 1 = y := by
    have h2 : (A.between x y).finish = A.run (A.firstTime {y}) := Lib.N1_1J.part_finish _ _ _
    exact h2.trans (N17_2Step.firstTime_spec h.2.1).2
  refine ⟨u, ⟨lt_of_le_of_ne hu.1 ?_, lt_of_le_of_ne hu.2 ?_⟩, rfl⟩
  · rintro rfl
    exact hx h0
  · rintro rfl
    exact hy h1

private lemma chart_image_half {l : Lens} (hl : l.valid) : l.chart '' half = l.room := by
  obtain ⟨hunif, hmaps, -, -, -⟩ := hl
  apply Subset.antisymm hmaps.image_subset
  rintro q ⟨w, hw, rfl⟩
  obtain ⟨z, hz, h⟩ := hunif.2.2.1.surjOn (show pt w ∈ onSphere l.dom from mem_image_of_mem _ hw)
  refine ⟨z, hz, ?_⟩
  obtain ⟨w', hw', h'⟩ := hmaps hz
  have h2 : unpack (l.chart z) = w := OnePoint.coe_injective h
  rw [← h', unpack_packed] at h2
  rw [← h', h2]

private lemma pt_zero_closure_half : pt 0 ∈ closure half := by
  simpa [realPt] using N9_8.realPt_mem_closure_half 0

private lemma pole_closure_half : pole ∈ closure half := by
  have h1 : Tendsto (fun n : ℕ => (((n : ℝ) + 1 : ℝ) : ℂ) * Complex.I) atTop (cocompact ℂ) := by
    rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    have : (fun n : ℕ => ‖(((n : ℝ) + 1 : ℝ) : ℂ) * Complex.I‖) = fun n : ℕ => (n : ℝ) + 1 := by
      funext n
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    rw [this]
    exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have h2 : Tendsto (fun n : ℕ => pt ((((n : ℝ) + 1 : ℝ) : ℂ) * Complex.I)) atTop (𝓝 pole) := by
    refine OnePoint.tendsto_coe_infty.comp ?_
    rwa [coclosedCompact_eq_cocompact]
  refine mem_closure_of_tendsto h2 (Eventually.of_forall fun n => mem_image_of_mem _ ?_)
  show 0 < ((((n : ℝ) + 1 : ℝ) : ℂ) * Complex.I).im
  simp
  positivity

private lemma pt_zero_not_half : pt 0 ∉ half := by
  rintro ⟨z, hz, h⟩
  have h1 : z = 0 := OnePoint.coe_injective h
  have h2 : 0 < z.im := hz
  rw [h1] at h2
  simp at h2

private lemma pole_not_half : pole ∉ half := OnePoint.infty_notMem_image_coe

private lemma liftMap_diff {l : Lens} (hl : l.valid) :
    DifferentiableOn ℂ l.liftMap H ∧ InjOn l.liftMap H ∧ MapsTo l.liftMap H (points l.dom) ∧
      SurjOn l.liftMap H (points l.dom) := by
  obtain ⟨⟨-, -, hb, -, hdf⟩, -, -, -, -⟩ := hl
  have hm : ∀ z ∈ H, pt z ∈ half := fun z hz => mem_image_of_mem _ hz
  refine ⟨fun z hz => ?_, ?_, ?_, ?_⟩
  · exact (hdf z (hm z hz) (OnePoint.coe_ne_infty _)).differentiableWithinAt
  · intro z hz w hw h
    have : (pt ∘ unpack ∘ l.chart) (pt z) = (pt ∘ unpack ∘ l.chart) (pt w) := congrArg pt h
    exact OnePoint.coe_injective (hb.injOn (hm z hz) (hm w hw) this)
  · intro z hz
    obtain ⟨u, hu, e⟩ := hb.mapsTo (hm z hz)
    exact (OnePoint.coe_injective e : u = l.liftMap z) ▸ hu
  · intro w hw
    obtain ⟨q, ⟨z, hz, rfl⟩, e⟩ := hb.surjOn (show pt w ∈ onSphere l.dom from mem_image_of_mem _ hw)
    exact ⟨z, hz, OnePoint.coe_injective e⟩

private lemma chart_eq {l j : Lens} (hl : l.valid) (hj : j.valid)
    (hdom : points l.dom = points j.dom) (h0 : l.entry = j.entry) (h1 : l.exit = j.exit)
    (hR : bank l.chart .right = bank j.chart .right)
    (hL : bank l.chart .left = bank j.chart .left)
    {wl wj : ℂ} (hwl : wl ∈ H) (hwj : wj ∈ H) (hnl : ‖wl‖ = 1) (hnj : ‖wj‖ = 1)
    (hw : l.liftMap wl = j.liftMap wj) : EqOn l.chart j.chart (closure half) := by
  have hroom : l.room = j.room := by
    change packed '' points l.dom = packed '' points j.dom
    rw [hdom]
  have hlb := hl.2.2.2.1
  have hjb := hj.2.2.2.1
  have hlc := hl.2.2.1
  have hjc := hj.2.2.1
  set G : SphereMap := InverseOn j.chart (closure half) ∘ l.chart with hG
  have hGs : ∀ q ∈ closure half, G q ∈ closure half ∧ j.chart (G q) = l.chart q := by
    intro q hq
    have h : l.chart q ∈ j.chart '' closure half := by
      rw [hjb.image_eq, ← hroom]
      exact hlb.mapsTo hq
    exact Classical.epsilon_spec (p := fun x => x ∈ closure half ∧ j.chart x = l.chart q) h
  have hGu : ∀ q ∈ closure half, ∀ t ∈ closure half, j.chart t = l.chart q → G q = t :=
    fun q hq t ht e => hjb.injOn (hGs q hq).1 ht ((hGs q hq).2.trans e.symm)
  have hGh : ∀ q ∈ half, G q ∈ half := by
    intro q hq
    have h : l.chart q ∈ j.chart '' half := by
      rw [chart_image_half hj, ← hroom, ← chart_image_half hl]
      exact mem_image_of_mem _ hq
    obtain ⟨t, ht, e⟩ := h
    rw [hGu q (subset_closure hq) t (subset_closure ht) e]
    exact ht
  have hGbij : BijOn G half half := by
    refine ⟨hGh, fun q hq t ht e => ?_, fun t ht => ?_⟩
    · have h : l.chart q = l.chart t := by
        rw [← (hGs q (subset_closure hq)).2, ← (hGs t (subset_closure ht)).2, e]
      exact hlb.injOn (subset_closure hq) (subset_closure ht) h
    · have h : j.chart t ∈ l.chart '' half := by
        rw [chart_image_half hl, hroom, ← chart_image_half hj]
        exact mem_image_of_mem _ ht
      obtain ⟨q, hq, e⟩ := h
      exact ⟨q, hq, hGu q (subset_closure hq) t (subset_closure ht) e.symm⟩
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hinv : ContinuousOn (InverseOn j.chart (closure half)) (j.chart '' closure half) := by
    have hu : ∀ y ∈ j.chart '' closure half,
        InverseOn j.chart (closure half) y ∈ closure half ∧
          j.chart (InverseOn j.chart (closure half) y) = y := fun y hy =>
      Classical.epsilon_spec (p := fun x => x ∈ closure half ∧ j.chart x = y) hy
    rw [continuousOn_iff_isClosed]
    intro t ht
    refine ⟨j.chart '' (t ∩ closure half),
      ((hK.inter_left ht).image_of_continuousOn (hjc.mono inter_subset_right)).isClosed, ?_⟩
    ext y
    constructor
    · rintro ⟨hy1, hy2⟩
      exact ⟨⟨_, ⟨hy1, (hu y hy2).1⟩, (hu y hy2).2⟩, hy2⟩
    · rintro ⟨⟨q, ⟨hqt, hq⟩, rfl⟩, hy2⟩
      refine ⟨?_, hy2⟩
      have e : InverseOn j.chart (closure half) (j.chart q) = q :=
        hjb.injOn (hu _ hy2).1 hq (hu _ hy2).2
      show InverseOn j.chart (closure half) (j.chart q) ∈ t
      rw [e]
      exact hqt
  have hGc : ContinuousOn G (closure half) := by
    refine hinv.comp hlc fun q hq => ?_
    rw [hjb.image_eq, ← hroom]
    exact hlb.mapsTo hq
  -- the map of the upper half plane
  set g : ℂ → ℂ := value ∘ G ∘ pt with hg
  have hm : ∀ z ∈ H, pt z ∈ half := fun z hz => mem_image_of_mem _ hz
  have hgH : ∀ z ∈ H, g z ∈ H ∧ G (pt z) = pt (g z) := by
    intro z hz
    obtain ⟨u, hu, e⟩ := hGh _ (hm z hz)
    have : g z = u := by
      change value (G (pt z)) = u
      rw [← e]
      rfl
    exact ⟨this ▸ hu, this ▸ e.symm⟩
  have hjg : ∀ z ∈ H, j.liftMap (g z) = l.liftMap z := by
    intro z hz
    change unpack (j.chart (pt (g z))) = unpack (l.chart (pt z))
    rw [← (hgH z hz).2, (hGs _ (subset_closure (hm z hz))).2]
  have hHo : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
  have hgc : ContinuousOn g H := by
    intro z hz
    have h1 : ContinuousAt G (pt z) := by
      have ho : IsOpen half := OnePoint.isOpenEmbedding_coe.isOpenMap _ hHo
      exact (hGc.mono subset_closure).continuousAt (ho.mem_nhds (hm z hz))
    have h2 : ContinuousAt (fun w => G (pt w)) z :=
      h1.comp (f := pt) OnePoint.continuous_coe.continuousAt
    have h3 : ContinuousAt value (G (pt z)) := by
      rw [(hgH z hz).2]
      refine OnePoint.isOpenEmbedding_coe.continuousAt_iff.1 ?_
      exact continuousAt_id
    exact (h3.comp (f := fun w => G (pt w)) h2).continuousWithinAt
  obtain ⟨hld, -, hlm, -⟩ := liftMap_diff hl
  obtain ⟨hjd, hji, -, -⟩ := liftMap_diff hj
  have hgd : ∀ z ∈ H, DifferentiableAt ℂ g z := by
    intro z hz
    have hgz := (hgH z hz).1
    have hder : deriv j.liftMap (g z) ≠ 0 :=
      QuantumZipper.CA.deriv_ne_zero_of_injOn hHo hjd hji hgz
    have hjs : HasStrictDerivAt j.liftMap (deriv j.liftMap (g z)) (g z) :=
      (hjd.analyticAt (hHo.mem_nhds hgz)).hasStrictDerivAt
    set k := hjs.localInverse j.liftMap _ (g z) hder with hk
    have hka : ∀ᶠ w in 𝓝 (g z), k (j.liftMap w) = w :=
      (hjs.hasStrictFDerivAt_equiv hder).eventually_left_inverse
    have hkd : HasStrictDerivAt k (deriv j.liftMap (g z))⁻¹ (j.liftMap (g z)) :=
      hjs.to_localInverse hder
    have hev : g =ᶠ[𝓝 z] k ∘ l.liftMap := by
      have hc : ContinuousAt g z := hgc.continuousAt (hHo.mem_nhds hz)
      filter_upwards [hc.eventually hka, hHo.mem_nhds hz] with w hw hwH
      change g w = k (l.liftMap w)
      rw [← hjg w hwH, hw]
    have hlz : DifferentiableAt ℂ l.liftMap z := hld.differentiableAt (hHo.mem_nhds hz)
    have hkz : DifferentiableAt ℂ k (l.liftMap z) := hjg z hz ▸ hkd.hasDerivAt.differentiableAt
    exact (hkz.comp z hlz).congr_of_eventuallyEq hev
  -- the marked points
  have hG1pos : ∀ t : ℝ, 0 < t → ∃ s : ℝ, 0 < s ∧ G (realPt t) = realPt s := by
    intro t ht
    have h : l.chart (realPt t) ∈ bank j.chart .right := by
      rw [← hR]
      exact ⟨_, ⟨t, show 0 < 1 * t by simpa using ht, rfl⟩, rfl⟩
    obtain ⟨_, ⟨s, hs, rfl⟩, e⟩ := h
    have hs' : 0 < 1 * s := hs
    exact ⟨s, by simpa using hs',
      hGu _ (N9_8.realPt_mem_closure_half t) _ (N9_8.realPt_mem_closure_half s) e⟩
  have hG1neg : ∀ t : ℝ, t < 0 → ∃ s : ℝ, s < 0 ∧ G (realPt t) = realPt s := by
    intro t ht
    have h : l.chart (realPt t) ∈ bank j.chart .left := by
      rw [← hL]
      exact ⟨_, ⟨t, show 0 < -1 * t by linarith, rfl⟩, rfl⟩
    obtain ⟨_, ⟨s, hs, rfl⟩, e⟩ := h
    have hs' : 0 < -1 * s := hs
    exact ⟨s, by linarith,
      hGu _ (N9_8.realPt_mem_closure_half t) _ (N9_8.realPt_mem_closure_half s) e⟩
  have hGzero : G (pt 0) = pt 0 :=
    hGu _ pt_zero_closure_half _ pt_zero_closure_half h0.symm
  have hGpole : G pole = pole := hGu _ pole_closure_half _ pole_closure_half h1.symm
  obtain ⟨a, ha, hGa⟩ := hG1pos 1 one_pos
  -- compare with the dilation
  have hdil : Extended (dilation a) half half := by
    have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    have hc : Continuous (dilation a) := by
      have : dilation a = (Homeomorph.mulLeft₀ (a : ℂ) haC).onePointCongr := by
        funext q
        induction q using OnePoint.rec <;> rfl
      rw [this]
      exact (Homeomorph.mulLeft₀ (a : ℂ) haC).onePointCongr.continuous
    have hmap : ∀ {b : ℝ}, 0 < b → MapsTo (dilation b) half half := by
      rintro b hb _ ⟨z, hz, rfl⟩
      refine ⟨(b : ℂ) * z, ?_, rfl⟩
      show 0 < ((b : ℂ) * z).im
      rw [Complex.im_ofReal_mul]
      exact mul_pos hb hz
    have hho : IsOpen half := OnePoint.isOpenEmbedding_coe.isOpenMap _ hHo
    have hconn : IsConnected half :=
      (show IsConnected H from
        ⟨⟨Complex.I, show 0 < Complex.I.im by simp⟩, (convex_halfSpace_im_gt 0).isPreconnected⟩).image pt
        OnePoint.continuous_coe.continuousOn
    have hreg : IsRegion half := ⟨hho, hconn⟩
    have hbij : BijOn (dilation a) half half := by
      refine ⟨hmap ha, ?_, ?_⟩
      · rintro _ ⟨z, -, rfl⟩ _ ⟨w, -, rfl⟩ h
        have h' : (a : ℂ) * z = (a : ℂ) * w := OnePoint.coe_injective h
        rw [mul_left_cancel₀ haC h']
      · rintro _ ⟨z, hz, rfl⟩
        refine ⟨pt ((a⁻¹ : ℝ) * z), ?_, ?_⟩
        · exact hmap (inv_pos.2 ha) (mem_image_of_mem _ hz)
        · show pt ((a : ℂ) * (((a⁻¹ : ℝ) : ℂ) * z)) = pt z
          rw [Complex.ofReal_inv, mul_inv_cancel_left₀ haC]
    refine ⟨⟨hreg, hreg, hbij, hc.continuousOn, fun z _ _ => ?_⟩, hc.continuousOn⟩
    have : localCoord (dilation a) = fun w => (a : ℂ) * w := rfl
    rw [this]
    exact differentiableAt_id.const_mul _
  have hGext : Extended G half half := by
    have hho : IsOpen half := OnePoint.isOpenEmbedding_coe.isOpenMap _ hHo
    have hreg : IsRegion half := hdil.1.1
    refine ⟨⟨hreg, hreg, hGbij, hGc.mono subset_closure, fun z hz _ => ?_⟩, hGc⟩
    have hzH : z ∈ H := by
      obtain ⟨u, hu, e⟩ := hz
      exact (OnePoint.coe_injective e : u = z) ▸ hu
    exact hgd z hzH
  have hdi : InjOn (dilation a) (closure half) := by
    have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    intro q _ t _ h
    induction q using OnePoint.rec <;> induction t using OnePoint.rec
    · rfl
    · exact absurd h.symm (OnePoint.coe_ne_infty _)
    · exact absurd h (OnePoint.coe_ne_infty _)
    · have h' := OnePoint.coe_injective h
      rw [mul_left_cancel₀ haC h']
  have hGdil : EqOn G (dilation a) (closure half) := by
    have hdr : ∀ t : ℝ, dilation a (realPt t) = realPt (a * t) := by
      intro t
      show pt ((a : ℂ) * (t : ℂ)) = pt ((a * t : ℝ) : ℂ)
      push_cast
      rfl
    refine N6_6.eqOn_of_signs (σ := 1) (T := pt '' ((fun t : ℝ => (t : ℂ)) '' Iic 0)) (by norm_num)
      hGext hdil hdi (fun u hu hp => pole_not_half (hp ▸ hu)) ?_ ?_ ?_ ?_ ?_ ?_
    · intro t ht
      obtain ⟨s, hs, e⟩ := hG1pos t (by simpa using ht)
      rw [e]
      rintro ⟨_, ⟨u, hu, rfl⟩, h⟩
      have h' : (u : ℂ) = (s : ℂ) := OnePoint.coe_injective h
      have : u = s := by exact_mod_cast h'
      exact absurd (show u ≤ 0 from hu) (not_le.2 (this ▸ hs))
    · intro t ht
      obtain ⟨s, hs, e⟩ := hG1neg t (by simpa using ht)
      rw [e]
      exact ⟨_, ⟨s, hs.le, rfl⟩, rfl⟩
    · intro t ht
      rw [hdr]
      rintro ⟨_, ⟨u, hu, rfl⟩, h⟩
      have h' : (u : ℂ) = ((a * t : ℝ) : ℂ) := OnePoint.coe_injective h
      have e : u = a * t := by exact_mod_cast h'
      have : 0 < a * t := mul_pos ha (by simpa using ht)
      exact absurd (show u ≤ 0 from hu) (not_le.2 (e ▸ this))
    · intro t ht
      rw [hdr]
      have : a * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha.le (by linarith)
      exact ⟨_, ⟨a * t, this, rfl⟩, rfl⟩
    · refine ⟨_, ⟨0, le_refl (0 : ℝ), rfl⟩, ?_⟩
      show pt ((0 : ℝ) : ℂ) = pt ((a : ℂ) * 0)
      simp
    · rw [hGa, hdr, mul_one]
  have ha1 : a = 1 := by
    have hz : g wl = wj := by
      apply hji (hgH wl hwl).1 hwj
      rw [hjg wl hwl, hw]
    have h : G (pt wl) = dilation a (pt wl) := hGdil (subset_closure (hm wl hwl))
    have h' : pt (g wl) = pt ((a : ℂ) * wl) := (hgH wl hwl).2.symm.trans h
    have h'' : wj = (a : ℂ) * wl := hz ▸ OnePoint.coe_injective h'
    have := congrArg (fun z : ℂ => ‖z‖) h''
    simp only [norm_mul, hnl, hnj, Complex.norm_real, mul_one] at this
    rw [Real.norm_of_nonneg ha.le] at this
    exact this.symm
  intro q hq
  have h := hGdil hq
  have e : dilation a q = q := by
    rw [ha1]
    induction q using OnePoint.rec
    · rfl
    · show pt (((1 : ℝ) : ℂ) * _) = pt _
      simp
  rw [← (hGs q hq).2, h, e]

section Ends

open IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_2
open IGBlueprint.Lib.N29_5Fin hiding exists_incident cell_of_incident Cell
open InteractingSLE.WangWu (jordanIn jordanOut)

variable {a c : Passage}

/-- A common point of the two walls in the closed room of an incident lens is its entry or its exit. -/
private lemma wall_point (ha : ProperLine a.pos) (hC : ProperLine c.pos) (hac : Below a.pos c.pos)
    {l : Lens} (hl : l.incident a c) {p : Sph} (hp : p ∈ closure l.room)
    (hpa : p ∈ a.packedLine.trace) (hpc : p ∈ c.packedLine.trace) : p = l.entry ∨ p = l.exit := by
  obtain ⟨s₀, s₁, t₀, t₁, h, hen, hex, hroom⟩ := IGBlueprint.Lib.N40_4Fin.cell_of_incident ha hC hac hl
  have hcl : closure l.room = pt '' closure (jordanIn (loop a.pos c.pos s₀ s₁ t₀ t₁)) := by
    rw [hroom, closure_pt_image (InteractingSLE.WangWu.isBounded_jordanIn (h.jordan ha hC))]
  obtain ⟨s, hs, rfl⟩ := packed_point ha hpa
  obtain ⟨t, ht, he⟩ := packed_point hC hpc
  have he : lineArc a.pos s = lineArc c.pos t := OnePoint.coe_injective he
  rw [hcl] at hp
  obtain ⟨w, hw, hwe⟩ := hp
  have hwe : w = lineArc a.pos s := OnePoint.coe_injective hwe
  rw [hwe] at hw
  have hsI := h.mem_times ha ha hC (Below.refl _) hac h.s0I h.s1I h.slt rfl rfl hs hw
  rw [hen, hex]
  rcases hsI.1.eq_or_lt with h1 | h1
  · exact Or.inl (by rw [← h1])
  rcases hsI.2.eq_or_lt with h2 | h2
  · exact Or.inr (by rw [h2])
  · exact absurd he (h.free s ⟨h1, h2⟩ t ht)

private lemma same_ends (ha : ProperLine a.pos) (hC : ProperLine c.pos) (hac : Below a.pos c.pos)
    {l j : Lens} (hl : l.incident a c) (hj : j.incident a c) (hdom : points l.dom = points j.dom) :
    l.entry = j.entry ∧ l.exit = j.exit ∧ bank l.chart .right = bank j.chart .right ∧
      bank l.chart .left = bank j.chart .left := by
  have hroom : l.room = j.room := by
    change packed '' points l.dom = packed '' points j.dom
    rw [hdom]
  have hkj : ∀ q ∈ closure half, j.chart q ∈ closure l.room := by
    intro q hq
    rw [hroom]
    exact hj.1.2.2.2.1.mapsTo hq
  have hne : l.entry ≠ l.exit := fun h => by
    have := hl.1.2.2.2.1.injOn pt_zero_closure_half pole_closure_half h
    exact OnePoint.coe_ne_infty _ this
  have hne' : j.entry ≠ j.exit := fun h => by
    have := hj.1.2.2.2.1.injOn pt_zero_closure_half pole_closure_half h
    exact OnePoint.coe_ne_infty _ this
  have hl' := hl
  have hj' := hj
  obtain ⟨-, -, hpa, -, hR, hL⟩ := hl'
  obtain ⟨-, -, qa, qc, qR, qL⟩ := hj'
  have hent : j.entry = l.entry ∨ j.entry = l.exit :=
    wall_point ha hC hac hl (hkj _ pt_zero_closure_half) qa.1 qc.1
  have hext : j.exit = l.entry ∨ j.exit = l.exit :=
    wall_point ha hC hac hl (hkj _ pole_closure_half) qa.2.1 qc.2.1
  have h01 : l.entry = j.entry ∧ l.exit = j.exit := by
    rcases hent with h1 | h1 <;> rcases hext with h2 | h2
    · exact absurd (h1.trans h2.symm) hne'
    · exact ⟨h1.symm, h2.symm⟩
    · rw [h1, h2] at qa
      have e : a.packedLine.firstTime {l.entry} = a.packedLine.firstTime {l.exit} :=
        le_antisymm hpa.2.2 qa.2.2
      have := congrArg a.packedLine.run e
      rw [(N17_2Step.firstTime_spec hpa.1).2, (N17_2Step.firstTime_spec hpa.2.1).2] at this
      exact absurd this hne
    · exact absurd (h1.trans h2.symm) hne'
  refine ⟨h01.1, h01.2, ?_, ?_⟩
  · rw [← hR, ← qR, h01.1, h01.2]
  · rw [← hL, ← qL, h01.1, h01.2]

end Ends

theorem same_chart {a c : Passage}
    (ha : IGBlueprint.Lib.N29_1.ProperLine a.pos) (hC : IGBlueprint.Lib.N29_1.ProperLine c.pos)
    (hac : IGBlueprint.Lib.N29_5Fin.Below a.pos c.pos)
    {l m : Lens} (hl : l.incident a c) (hm : m.incident a c) {L : ℂ}
    (hLl : L ∈ points l.dom) (hLm : L ∈ points m.dom)
    {u v : ℂ} (hu : u ∈ H) (hv : v ∈ H) (hu1 : u.im = 1) (hv1 : v.im = 1)
    (hlu : l.liftMap u = L) (hmv : m.liftMap v = L) :
    points l.dom = points m.dom ∧ EqOn l.chart m.chart (closure half) ∧
      EqOn l.liftMap m.liftMap (closure H) ∧ u = v := by
  have hdom : points l.dom = points m.dom := by
    obtain ⟨w1, -, h1⟩ := hl.2.1
    obtain ⟨w2, -, h2⟩ := hm.2.1
    rw [h1] at hLl
    rw [h2] at hLm
    rw [h1, h2, connectedComponentIn_eq hLl, connectedComponentIn_eq hLm]
  have hn : ∀ z ∈ H, 0 < ‖z‖ ∧ (((‖z‖⁻¹ : ℝ) : ℂ) * z) ∈ H ∧ ‖((‖z‖⁻¹ : ℝ) : ℂ) * z‖ = 1 ∧
      ((‖z‖ : ℝ) : ℂ) * (((‖z‖⁻¹ : ℝ) : ℂ) * z) = z := by
    intro z hz
    have hz' : 0 < z.im := hz
    have hz0 : z ≠ 0 := fun h => by rw [h] at hz'; simp at hz'
    have hr : 0 < ‖z‖ := norm_pos_iff.2 hz0
    refine ⟨hr, ?_, ?_, ?_⟩
    · show 0 < (((‖z‖⁻¹ : ℝ) : ℂ) * z).im
      rw [Complex.im_ofReal_mul]; positivity
    · rw [norm_mul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hr.ne']
    · rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hr.ne', Complex.ofReal_one, one_mul]
  obtain ⟨hr, hu', hun, hue⟩ := hn u hu
  obtain ⟨hs, hv', hvn, hve⟩ := hn v hv
  set r := ‖u‖ with hrd
  set s := ‖v‖ with hsd
  have hl' := incident_dil hr hl
  have hm' := incident_dil hs hm
  obtain ⟨e0, e1, eR, eL⟩ := same_ends ha hC hac hl' hm' hdom
  have hch : EqOn (dil l r).chart (dil m s).chart (closure half) := by
    refine chart_eq hl'.1 hm'.1 hdom e0 e1 eR eL hu' hv' hun hvn ?_
    rw [liftMap_dil, liftMap_dil, hue, hve, hlu, hmv]
  have hlift : ∀ z ∈ closure H, l.liftMap ((r : ℂ) * z) = m.liftMap ((s : ℂ) * z) := by
    intro z hz
    have h : pt z ∈ closure half :=
      image_closure_subset_closure_image OnePoint.continuous_coe (mem_image_of_mem _ hz)
    have e := congrArg unpack (hch h)
    rw [← liftMap_dil, ← liftMap_dil]
    exact e
  have hsz : (s : ℂ) * (((r⁻¹ : ℝ) : ℂ) * u) = v := by
    refine (liftMap_diff hm.1).2.1 ?_ hv ?_
    · show 0 < ((s : ℂ) * (((r⁻¹ : ℝ) : ℂ) * u)).im
      have : 0 < (((r⁻¹ : ℝ) : ℂ) * u).im := hu'
      rw [Complex.im_ofReal_mul]; positivity
    · rw [← hlift _ (subset_closure hu'), hue, hlu, hmv]
  have hrs : r = s := by
    have h := congrArg Complex.im hsz
    rw [Complex.im_ofReal_mul, Complex.im_ofReal_mul, hu1, hv1, mul_one] at h
    have h2 := congrArg (· * r) h
    simp only [one_mul] at h2
    rw [mul_assoc, inv_mul_cancel₀ hr.ne', mul_one] at h2
    exact h2.symm
  have hsurj : ∀ z : ℂ, z ∈ closure H → (((r⁻¹ : ℝ) : ℂ) * z) ∈ closure H ∧ (r : ℂ) * (((r⁻¹ : ℝ) : ℂ) * z) = z := by
    intro z hz
    refine ⟨mem_clH.2 ?_, ?_⟩
    · have := mem_clH.1 hz
      rw [Complex.im_ofReal_mul]; positivity
    · rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hr.ne', Complex.ofReal_one, one_mul]
  have hL : EqOn l.liftMap m.liftMap (closure H) := by
    intro z hz
    obtain ⟨hw, he⟩ := hsurj z hz
    have h := hlift _ hw
    rwa [← hrs, he] at h
  refine ⟨hdom, ?_, hL, ?_⟩
  · intro q hq
    have h1 : dilation r (dilation r⁻¹ q) = q := PocketExist.dilation_inv hr q
    have h2 := hch (PocketExist.mapsTo_dil_closure (inv_pos.2 hr) hq)
    change l.chart (dilation r (dilation r⁻¹ q)) = m.chart (dilation s (dilation r⁻¹ q)) at h2
    rwa [← hrs, h1] at h2
  · rw [← hsz, ← hrs, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hr.ne', Complex.ofReal_one, one_mul]

end IGBlueprint.LensSame

namespace IGBlueprint.E3

namespace Exp

end Exp

variable (p : PairParameters) (P : Measure DirectedPair)

/-! ### The route from a seed to the lower wall of its lens -/

local notation "PL" => IGBlueprint.Lib.N29_1.ProperLine
local notation "Bel" => IGBlueprint.Lib.N29_5Fin.Below
local notation "upS" => IGBlueprint.Lib.N29_1.upSet
local notation "dnS" => IGBlueprint.Lib.N29_1.downSet
local notation "cexp" => Complex.exp

private def rat2 (s : ℚ × ℚ) : ℂ := ((s.1 : ℝ) : ℂ) + ((s.2 : ℝ) : ℂ) * Complex.I

private theorem rat2_dense : DenseRange rat2 := by
  have h1 : DenseRange (Prod.map ((↑) : ℚ → ℝ) ((↑) : ℚ → ℝ)) :=
    Rat.denseRange_cast.prodMap Rat.denseRange_cast
  have h2 := (Complex.equivRealProdCLM.symm.surjective.denseRange).comp h1
    Complex.equivRealProdCLM.symm.continuous
  have e : rat2 = Complex.equivRealProdCLM.symm ∘ Prod.map ((↑) : ℚ → ℝ) ((↑) : ℚ → ℝ) := by
    funext s
    apply Complex.ext <;> simp [rat2]
  rw [e]; exact h2

private theorem route {a c : Passage} (ha : PL a.pos) (hC : PL c.pos) (hac : Bel a.pos c.pos)
    (hcd : Bel c.pos (deck 1 ∘ a.pos)) (t₀ : ℝ) (ht₀ : a.pos t₀ ∉ range c.pos) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (s : ℚ × ℚ) (q₀ : ℂ), cexp q₀ = rat2 s ∧ dist (cexp q₀) (cexp (a.pos t₀)) < δ ∧
      (∃ l : Lens, l.incident a c ∧ l.scaled ∧ q₀ ∈ points l.dom) ∧
      ∀ l : Lens, l.incident a c → q₀ ∈ points l.dom →
        (∃ u ∈ H, l.liftMap u = q₀) ∧ ∀ u ∈ H, l.liftMap u = q₀ →
          ∃ y : ℝ, 0 < y ∧
            (∃ t, l.project (y : ℂ) = cexp (a.pos t) ∧ dist (cexp (a.pos t)) (cexp (a.pos t₀)) < δ) ∧
            ∃ γ : ℝ → ℂ, Continuous γ ∧ γ 0 = u ∧ γ 1 = (y : ℂ) ∧ (∀ t ∈ Ico (0 : ℝ) 1, γ t ∈ H) ∧
              ∀ t ∈ unitInterval, dist (l.project (γ t)) (cexp (a.pos t₀)) < δ := by
  set p := a.pos t₀ with hp
  obtain ⟨hUa, hDa, hdisa, hcova, -⟩ := ha.sides
  obtain ⟨hUc, hDc, hdisc, hcovc, -⟩ := hC.sides
  have hpa : p ∈ range a.pos := ⟨t₀, rfl⟩
  have hpd : p ∈ dnS c.pos := by
    have h1 : p ∈ closure (dnS c.pos) := closure_mono hac.1 (ha.subset_closure_sides hpa).2
    have h2 : p ∈ upS c.pos ∪ dnS c.pos := by rw [hcovc]; exact ht₀
    rcases h2 with h2 | h2
    · exact absurd h1 (Set.disjoint_left.1 hC.disjoint_closure_down h2)
    · exact h2
  have hev : ∀ᶠ w in 𝓝 p, w ∈ dnS c.pos ∧ dist (cexp w) (cexp p) < δ :=
    Filter.Eventually.and (hDc.mem_nhds hpd) (Metric.tendsto_nhds.1 (Complex.continuous_exp.tendsto p) δ hδ)
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hOne : (Metric.ball p ρ ∩ upS a.pos).Nonempty := by
    obtain ⟨w, hw, hd⟩ := Metric.mem_closure_iff.1 (ha.subset_closure_sides hpa).1 ρ hρ
    exact ⟨w, by rwa [Metric.mem_ball, dist_comm], hw⟩
  obtain ⟨s, q₀, hq₀, hs⟩ := rat2_dense.exists_mem_open
    (Complex.isOpenMap_exp _ (Metric.isOpen_ball.inter hUa)) (hOne.image _)
  have hgap : q₀ ∈ a.gapRegion c := ⟨hq₀.2, (hball q₀ hq₀.1).1⟩
  refine ⟨s, q₀, hs, (hball q₀ hq₀.1).2, ?_, ?_⟩
  · obtain ⟨l, hl, hdom⟩ := IGBlueprint.Lib.N40_4Fin.exists_incident ha hC hac hcd hgap
    obtain ⟨κ, hκ, hsc⟩ := IGBlueprint.Lib.N29_7.exists_scale hl.1
    refine ⟨IGBlueprint.Lib.N29_7.rescaled l κ 0,
      IGBlueprint.Lib.N29_7.incident_rescaled hl hκ 0 (by simp), hsc 0, ?_⟩
    show q₀ ∈ points l.dom
    rw [hdom]; exact mem_connectedComponentIn hgap
  intro l hl hq
  obtain ⟨hu, hmaps, hcont, hbij, -⟩ := hl.1
  have hU : points l.dom = connectedComponentIn (a.gapRegion c) q₀ := by
    obtain ⟨z, -, hz⟩ := hl.2.1
    rw [hz] at hq ⊢
    exact connectedComponentIn_eq hq
  have hsurj : ∀ w ∈ points l.dom, ∃ v ∈ half, l.chart v = packed w := by
    intro w hw
    obtain ⟨v, hv, hvw⟩ := hu.2.2.1.surjOn (show pt w ∈ onSphere l.dom from ⟨w, hw, rfl⟩)
    obtain ⟨w', hw', e⟩ := hmaps hv
    have h1 : unpack (l.chart v) = w := OnePoint.coe_injective hvw
    rw [← e, IGBlueprint.Lib.N29_5.unpack_packed] at h1
    exact ⟨v, hv, by rw [← e, h1]⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨v, ⟨u, huH, rfl⟩, hv⟩ := hsurj q₀ hq
    refine ⟨u, huH, ?_⟩
    show unpack (l.chart (pt u)) = q₀
    rw [hv, IGBlueprint.Lib.N29_5.unpack_packed]
  intro u huH hlift
  have hu0 : l.chart (pt u) = packed q₀ := by
    obtain ⟨w, -, e⟩ := hmaps (show pt u ∈ half from ⟨u, huH, rfl⟩)
    have h1 : unpack (l.chart (pt u)) = q₀ := hlift
    rw [← e, IGBlueprint.Lib.N29_5.unpack_packed] at h1
    rw [← e, h1]
  -- the segment from the seed to the chosen point of the wall, up to its first contact
  set g : ℝ → ℂ := fun τ => q₀ + (τ : ℂ) * (p - q₀) with hg
  have hgc : Continuous g := by rw [hg]; fun_prop
  have hg0 : g 0 = q₀ := by simp [hg]
  have hg1 : g 1 = p := by simp [hg]
  have hgb : ∀ τ ∈ Icc (0 : ℝ) 1, g τ ∈ Metric.ball p ρ := by
    intro τ hτ
    have h1 : g τ - p = ((1 - τ : ℝ) : ℂ) * (q₀ - p) := by simp only [hg]; push_cast; ring
    have h2 : ‖q₀ - p‖ < ρ := by
      have := hq₀.1
      rwa [Metric.mem_ball, dist_eq_norm] at this
    rw [Metric.mem_ball, dist_eq_norm, h1, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith [hτ.2])]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (by linarith [hτ.1])) h2
  have hrc : IsClosed (range a.pos) := by
    have e : range a.pos = (upS a.pos ∪ dnS a.pos)ᶜ := by rw [hcova, compl_compl]
    rw [e]; exact (hUa.union hDa).isClosed_compl
  set T : Set ℝ := Icc 0 1 ∩ g ⁻¹' range a.pos with hT
  have hTc : IsClosed T := isClosed_Icc.inter (hrc.preimage hgc)
  have hTne : T.Nonempty := ⟨1, ⟨zero_le_one, le_rfl⟩, show g 1 ∈ range a.pos by rw [hg1]; exact hpa⟩
  have hTb : BddBelow T := ⟨0, fun τ h => h.1.1⟩
  set τs := sInf T with hτs
  have hmem : τs ∈ T := hTc.csInf_mem hTne hTb
  have hq₀a : q₀ ∉ range a.pos := by
    have h1 : q₀ ∈ (range a.pos)ᶜ := by rw [← hcova]; exact Or.inl hq₀.2
    exact h1
  have hτ0 : 0 < τs := by
    refine lt_of_le_of_ne hmem.1.1 fun h => hq₀a ?_
    have h1 : g τs ∈ range a.pos := hmem.2
    rwa [← h, hg0] at h1
  have hτ1 : τs ≤ 1 := hmem.1.2
  have hIco : ∀ τ ∈ Ico 0 τs, τ ∈ Icc (0 : ℝ) 1 := fun τ h => ⟨h.1, h.2.le.trans hτ1⟩
  have hoff : g '' Ico 0 τs ⊆ (range a.pos)ᶜ := by
    rintro _ ⟨τ, hτ, rfl⟩ h
    exact absurd (csInf_le hTb ⟨hIco τ hτ, h⟩) (not_le.2 hτ.2)
  have hpre : IsPreconnected (g '' Ico 0 τs) := isPreconnected_Ico.image _ hgc.continuousOn
  have h0m : q₀ ∈ g '' Ico 0 τs := ⟨0, ⟨le_rfl, hτ0⟩, hg0⟩
  have hup : g '' Ico 0 τs ⊆ upS a.pos :=
    hpre.subset_left_of_subset_union hUa hDa hdisa (by rw [hcova]; exact hoff) ⟨q₀, h0m, hq₀.2⟩
  have hsubU : g '' Ico 0 τs ⊆ points l.dom := by
    rw [hU]
    refine hpre.subset_connectedComponentIn h0m fun w hw => ⟨hup hw, ?_⟩
    obtain ⟨τ, hτ, rfl⟩ := hw
    exact (hball _ (hgb τ (hIco τ hτ))).1
  set p' := g τs with hp'
  have hp'a : p' ∈ range a.pos := hmem.2
  have hp'b := hgb τs hmem.1
  have hp'c : p' ∉ range c.pos := by
    intro h
    have h1 : p' ∈ (range c.pos)ᶜ := by rw [← hcovc]; exact Or.inr (hball _ hp'b).1
    exact h1 h
  have hpk : Continuous packed := by
    have h1 : Continuous IGBlueprint.Lib.N29_5Fin.pk := by
      have := IGBlueprint.Lib.N29_5.continuous_squeeze
      unfold IGBlueprint.Lib.N29_5Fin.pk
      fun_prop
    exact OnePoint.continuous_coe.comp h1
  have hpinj : Function.Injective packed := fun x y h => by
    rw [← IGBlueprint.Lib.N29_5.unpack_packed x, h, IGBlueprint.Lib.N29_5.unpack_packed]
  have hclo : ∀ τ ∈ Icc (0 : ℝ) τs, packed (g τ) ∈ closure l.room := by
    intro τ hτ
    have h1 : MapsTo (fun τ => packed (g τ)) (Ico 0 τs) l.room := fun σ hσ =>
      ⟨g σ, hsubU ⟨σ, hσ, rfl⟩, rfl⟩
    exact h1.closure (hpk.comp hgc) (by rw [closure_Ico hτ0.ne]; exact hτ)
  have : CompactSpace (closure half) := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
  have hec : Continuous (hbij.equiv l.chart) := hcont.mapsToRestrict hbij.mapsTo
  set E := hec.homeoOfEquivCompactToT2 with hE
  set σ : Icc (0 : ℝ) τs → closure half := fun τ => E.symm ⟨packed (g τ), hclo τ τ.2⟩ with hσ
  have hσc : Continuous σ := by
    refine E.symm.continuous.comp (Continuous.subtype_mk ?_ _)
    exact hpk.comp (hgc.comp continuous_subtype_val)
  have hσs : ∀ τ, l.chart (σ τ).1 = packed (g τ.1) := fun τ =>
    congrArg Subtype.val (E.apply_symm_apply ⟨packed (g τ), hclo τ τ.2⟩)
  have hin : ∀ τ : Icc (0 : ℝ) τs, τ.1 < τs → (σ τ).1 ∈ half := by
    intro τ hτ
    obtain ⟨v, hv, hvw⟩ := hsurj (g τ) (hsubU ⟨τ, ⟨τ.2.1, hτ⟩, rfl⟩)
    have h1 : (σ τ).1 = v := hbij.injOn (σ τ).2 (subset_closure hv) (by rw [hσs, hvw])
    rw [h1]; exact hv
  obtain ⟨s₀, s₁, t₀', t₁, hcell, hen, hex, -⟩ := IGBlueprint.Lib.N40_4Fin.cell_of_incident ha hC hac hl
  have ht0I : t₀' ∈ Icc (0 : ℝ) 1 := ⟨hcell.t0, hcell.tlt.le.trans hcell.t1⟩
  have ht1I : t₁ ∈ Icc (0 : ℝ) 1 := ⟨hcell.t0.trans hcell.tlt.le, hcell.t1⟩
  have hnot : packed p' ∉ pt '' (IGBlueprint.Lib.N29_5Fin.lineArc c.pos '' Icc 0 1) := by
    rintro ⟨w, ⟨r, hr, rfl⟩, h⟩
    have h' : IGBlueprint.Lib.N29_5Fin.lineArc c.pos r = IGBlueprint.Lib.N29_5Fin.pk p' :=
      OnePoint.coe_injective h
    have hd := IGBlueprint.Lib.N29_5Fin.pk_mem p'
    rw [← h'] at hd
    rcases IGBlueprint.Lib.N29_5Fin.Icc_cases hr with rfl | rfl | hr'
    · rw [IGBlueprint.Lib.N29_5Fin.lineArc_zero] at hd
      simp [IGBlueprint.Lib.N29_5Fin.Diam] at hd
    · rw [IGBlueprint.Lib.N29_5Fin.lineArc_one] at hd
      simp [IGBlueprint.Lib.N29_5Fin.Diam] at hd
    · rw [IGBlueprint.Lib.N29_5Fin.lineArc_mid hr'] at h
      exact hp'c ⟨_, hpinj (show packed _ = packed p' from h)⟩
  set τe : Icc (0 : ℝ) τs := ⟨τs, hτ0.le, le_rfl⟩ with hτe
  set v := (σ τe).1 with hv
  have hcv : l.chart v = packed p' := hσs τe
  have hvpole : v ≠ pole := by
    intro h
    refine hnot ⟨_, ⟨t₁, ht1I, rfl⟩, ?_⟩
    rw [← hcv, h, ← hcell.closing]
    exact hex.symm
  have hv0 : v ≠ pt 0 := by
    intro h
    refine hnot ⟨_, ⟨t₀', ht0I, rfl⟩, ?_⟩
    rw [← hcv, h, ← hcell.opening]
    exact hen.symm
  have hvhalf : v ∉ half := by
    intro h
    obtain ⟨w, hw, e⟩ := hmaps h
    rw [hcv] at e
    rw [hpinj e] at hw
    rw [hU] at hw
    have h1 : p' ∈ a.gapRegion c := connectedComponentIn_subset _ _ hw
    have h2 : p' ∈ (range a.pos)ᶜ := by rw [← hcova]; exact Or.inl h1.1
    exact h2 hp'a
  have hpt : ∀ z : Sph, z ≠ pole → pt (value z) = z := by
    intro z hz
    induction z using OnePoint.rec with
    | infty => exact absurd rfl hz
    | coe w => rfl
  set y₀ := value v with hy₀
  have hy₀v : pt y₀ = v := hpt v hvpole
  have hy₀c : y₀ ∈ closure H := by
    have h1 := OnePoint.isOpenEmbedding_coe.isEmbedding.closure_eq_preimage_closure_image (X := ℂ) H
    rw [h1]
    show pt y₀ ∈ closure half
    rw [hy₀v]; exact (σ τe).2
  have hy₀im : y₀.im = 0 := by
    have h1 : closure H ⊆ {z : ℂ | 0 ≤ z.im} :=
      closure_minimal (fun z (hz : 0 < z.im) => hz.le) (isClosed_le continuous_const Complex.continuous_im)
    refine le_antisymm (not_lt.1 fun h => hvhalf ?_) (h1 hy₀c)
    exact ⟨y₀, h, hy₀v⟩
  set y := y₀.re with hy
  have hyy : (y : ℂ) = y₀ := Complex.ext (by simp [hy]) (by simp [hy₀im])
  have hypos : 0 < y := by
    rcases lt_trichotomy y 0 with h | h | h
    · exfalso
      have h1 : l.chart v ∈ bank l.chart Side.left := by
        refine ⟨v, ⟨y, ?_, ?_⟩, rfl⟩
        · show 0 < Side.sign Side.left * y
          simp only [Side.sign]; linarith
        · show pt (y : ℂ) = v
          rw [hyy, hy₀v]
      rw [← hl.2.2.2.2.2, hen, hex, hcell.opening, hcell.closing,
        (IGBlueprint.Lib.N29_5Fin.between_eq hC ht0I ht1I hcell.tlt).2, hcv] at h1
      exact hnot (image_mono (image_mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc ht0I.1 ht1I.2))) h1)
    · exfalso
      apply hv0
      rw [← hy₀v, ← hyy, h]; simp
    · exact h
  have hne : ∀ τ : Icc (0 : ℝ) τs, (σ τ).1 ≠ pole := by
    intro τ
    rcases lt_or_eq_of_le τ.2.2 with h | h
    · obtain ⟨w, -, e⟩ := hin τ h
      rw [← e]; exact OnePoint.coe_ne_infty w
    · have e : τ = τe := Subtype.ext h
      rw [e]; exact hvpole
  have hproj : ∀ (z : ℂ) (τ : Icc (0 : ℝ) τs), pt z = (σ τ).1 → l.project z = cexp (g τ) := by
    intro z τ h
    show cexp (unpack (l.chart (pt z))) = cexp (g τ)
    rw [h, hσs, IGBlueprint.Lib.N29_5.unpack_packed]
  set γ : ℝ → ℂ := fun t => value (σ (projIcc 0 τs hτ0.le (t * τs))).1 with hγ
  have hγp : ∀ t, pt (γ t) = (σ (projIcc 0 τs hτ0.le (t * τs))).1 := fun t => hpt _ (hne _)
  have hγc : Continuous γ := by
    refine (OnePoint.isOpenEmbedding_coe.isEmbedding.continuous_iff).2 ?_
    have e : (fun z : ℂ => (pt z : Sph)) ∘ γ = fun t => (σ (projIcc 0 τs hτ0.le (t * τs))).1 :=
      funext hγp
    show Continuous ((fun z : ℂ => (pt z : Sph)) ∘ γ)
    rw [e]
    exact continuous_subtype_val.comp (hσc.comp (continuous_projIcc.comp (by fun_prop)))
  have hmul : ∀ t ∈ unitInterval, (projIcc 0 τs hτ0.le (t * τs)).1 = t * τs := by
    intro t ht
    rw [projIcc_of_mem hτ0.le ⟨mul_nonneg ht.1 hτ0.le, mul_le_of_le_one_left hτ0.le ht.2⟩]
  refine ⟨y, hypos, ?_, γ, hγc, ?_, ?_, ?_, ?_⟩
  · obtain ⟨t, ht⟩ := hp'a
    refine ⟨t, ?_, ?_⟩
    · rw [ht]
      exact hproj _ τe (by rw [hyy]; exact hy₀v)
    · rw [ht]; exact (hball _ hp'b).2
  · apply OnePoint.coe_injective
    show pt (γ 0) = pt u
    rw [hγp]
    refine hbij.injOn (σ _).2 (subset_closure ⟨u, huH, rfl⟩) ?_
    rw [hσs, hmul 0 ⟨le_rfl, zero_le_one⟩, zero_mul, hg0, hu0]
  · apply OnePoint.coe_injective
    show pt (γ 1) = pt (y : ℂ)
    have e : projIcc 0 τs hτ0.le (1 * τs) = τe :=
      Subtype.ext (by rw [hmul 1 ⟨zero_le_one, le_rfl⟩, one_mul])
    rw [hγp, e, hyy, hy₀v]
  · intro t ht
    have h1 : (projIcc 0 τs hτ0.le (t * τs)).1 < τs := by
      rw [hmul t ⟨ht.1, ht.2.le⟩]; exact mul_lt_of_lt_one_left hτ0 ht.2
    obtain ⟨w, hw, e⟩ := hin _ h1
    rw [← hγp] at e
    rw [← OnePoint.coe_injective e]; exact hw
  · intro t ht
    rw [hproj (γ t) _ (hγp t), hmul t ht]
    exact (hball _ (hgb _ ⟨mul_nonneg ht.1 hτ0.le,
      (mul_le_of_le_one_left hτ0.le ht.2).trans hτ1⟩)).2

/-! ### The chart of a lens -/

/-- The chart of a lens is open. -/
private theorem lens_open {l : Lens} {a c : Passage} (hl : l.incident a c) {G : Set ℂ} (hG : IsOpen G)
    (hGH : G ⊆ H) : IsOpen (l.liftMap '' G) := by
  obtain ⟨-, hmaps, hcont, hbij, -⟩ := hl.1
  have : CompactSpace (closure half) := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
  have hec : Continuous (hbij.equiv l.chart) := hcont.mapsToRestrict hbij.mapsTo
  set E := hec.homeoOfEquivCompactToT2 with hE
  set V : Set (closure half) := Subtype.val ⁻¹' (pt '' G) with hV
  have hVo : IsOpen V := (OnePoint.isOpenEmbedding_coe.isOpenMap G hG).preimage continuous_subtype_val
  obtain ⟨O, hO, hOV⟩ := isOpen_induced_iff.1 (E.isOpenMap V hVo)
  have hpk : Continuous packed := by
    have h1 : Continuous IGBlueprint.Lib.N29_5Fin.pk := by
      have := IGBlueprint.Lib.N29_5.continuous_squeeze
      unfold IGBlueprint.Lib.N29_5Fin.pk
      fun_prop
    exact OnePoint.continuous_coe.comp h1
  have hH : ∀ z ∈ H, l.chart (pt z) = packed (l.liftMap z) ∧ l.liftMap z ∈ points l.dom := by
    intro z hz
    obtain ⟨w, hw, e⟩ := hmaps (show pt z ∈ half from ⟨z, hz, rfl⟩)
    have h1 : l.liftMap z = w := by
      show unpack (l.chart (pt z)) = w
      rw [← e, IGBlueprint.Lib.N29_5.unpack_packed]
    rw [h1]; exact ⟨e.symm, hw⟩
  have key : l.liftMap '' G = points l.dom ∩ packed ⁻¹' O := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨(hH z (hGH hz)).2, ?_⟩
      set v : closure half := ⟨pt z, subset_closure ⟨z, hGH hz, rfl⟩⟩ with hv
      have h1 : E v ∈ E '' V := mem_image_of_mem _ (show pt z ∈ pt '' G from mem_image_of_mem _ hz)
      rw [← hOV] at h1
      show packed (l.liftMap z) ∈ O
      rw [← (hH z (hGH hz)).1]
      exact h1
    · rintro ⟨hw, hwO⟩
      have hr : packed w ∈ closure l.room := subset_closure ⟨w, hw, rfl⟩
      have h1 : (⟨packed w, hr⟩ : closure l.room) ∈ E '' V := by rw [← hOV]; exact hwO
      obtain ⟨v, ⟨z, hz, hzv⟩, hEv⟩ := h1
      refine ⟨z, hz, ?_⟩
      have h2 : l.chart (pt z) = packed w := by
        rw [hzv]; exact congrArg Subtype.val hEv
      show unpack (l.chart (pt z)) = w
      rw [h2, IGBlueprint.Lib.N29_5.unpack_packed]
  rw [key]
  exact l.dom.isOpen.inter (hO.preimage hpk)

/-- Two components of the same region that share a point of the second share all of it. -/
private theorem same_comp {F U V : Set ℂ} (hU : IsComp F U) (hV : IsComp F V) {v w : ℂ} (hv : v ∈ V)
    (hwV : w ∈ V) (hwU : w ∈ U) : v ∈ U := by
  obtain ⟨z₀, -, rfl⟩ := hV
  obtain ⟨z₁, -, rfl⟩ := hU
  rw [connectedComponentIn_eq hwU]
  rw [connectedComponentIn_eq hwV] at hv
  exact hv

/-! ### The times of a lifted line -/

private theorem lift_times_inner {a : Passage} {X : Curve} (h : a.lifts X) :
    (∀ t, ∃ s ∈ Icc (0 : ℝ) 1, X.run s = pt (cexp (a.pos t))) ∧
      (∀ s ∈ Ioo (0 : ℝ) 1, ∃ t, X.run s = pt (cexp (a.pos t))) := by
  have e : X = Curve.ofFun (IGBlueprint.Lib.N77_0.proj a.pos) := by
    rw [← h.2, IGBlueprint.Lib.N77_0.map_expPacked h.1]
  obtain ⟨ψ, hψ⟩ := IGBlueprint.Lib.N62_7Fin.exists_clocked (IGBlueprint.Lib.N77_0.continuousOn_proj h.1)
  have hrun : ∀ u ∈ Icc (0 : ℝ) 1, X.run (ψ u) = IGBlueprint.Lib.N77_0.proj a.pos u := fun u hu => by
    rw [e]; exact hψ.run u hu
  refine ⟨fun t => ?_, fun s hs => ?_⟩
  · have hu := Ioo_subset_Icc_self (IGBlueprint.Lib.N29_5.logistic_mem t)
    refine ⟨_, hψ.maps hu, ?_⟩
    rw [hrun _ hu, IGBlueprint.Lib.N77_0.proj_mem _ (IGBlueprint.Lib.N29_5.logistic_mem t),
      IGBlueprint.Lib.N29_5.logit_logistic]
  · obtain ⟨u, hu, hus⟩ := hψ.surj (Ioo_subset_Icc_self hs)
    have h0 : u ≠ 0 := by
      intro h0
      rw [h0, hψ.toClk.zero] at hus
      exact hs.1.ne hus
    have h1 : u ≠ 1 := by
      intro h1
      rw [h1, hψ.toClk.one] at hus
      exact hs.2.ne' hus
    have hu' : u ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hu.1 (Ne.symm h0), lt_of_le_of_ne hu.2 h1⟩
    exact ⟨_, by rw [← hus, hrun u hu, IGBlueprint.Lib.N77_0.proj_mem _ hu']⟩

/-- A point visited once, inside an open time interval: the nearby points of the curve are visited inside it. -/
private theorem near_time {X : Curve} {m l r : ℝ} (hm : m ∈ Ioo l r) {z : ℂ}
    (ht : X.times (X.run m) = {m}) (hz : X.run m = pt z) :
    ∃ δ > 0, ∀ w : ℂ, dist w z < δ → ∀ s ∈ Icc (0 : ℝ) 1, X.run s = pt w → s ∈ Ioo l r := by
  set K := X.run '' (unitInterval \ Ioo l r) with hK
  have hKc : IsClosed K := ((isCompact_Icc.diff isOpen_Ioo).image_of_continuousOn
    ((IGBlueprint.Lib.N1_2.continuousOn_run X).mono sdiff_subset)).isClosed
  have hzK : z ∈ (fun w : ℂ => (pt w : Sph)) ⁻¹' Kᶜ := by
    rintro ⟨s, hs, hsz⟩
    have h1 : s ∈ X.times (X.run m) := ⟨hs.1, hsz.trans hz.symm⟩
    rw [ht, mem_singleton_iff] at h1
    exact hs.2 (h1 ▸ hm)
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 (hKc.isOpen_compl.preimage OnePoint.continuous_coe) z hzK
  refine ⟨δ, hδ, fun w hw s hs hsw => ?_⟩
  by_contra hcon
  exact hb hw ⟨s, ⟨hs, hcon⟩, hsw⟩

theorem place_of_times (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) :
    ∀ᵐ x ∂P, ∀ I, goodTimes x I → ∃ e : Exp, placeNear e x I := by
  filter_upwards [IGBlueprint.Lib.N77_1Fin.lifts_ordered p P hP] with x hord I hI
  change orderedLifts (liftA x) (liftB x) x at hord
  obtain ⟨hA, hB, hi⟩ := hord
  have e0 : ∀ a : Passage, a.translate 0 = a := fun a => by
    have h : ∀ t, deck 0 (a.pos t) = a.pos t := fun t => by simp [deck]
    cases a
    simp only [Passage.translate, Function.comp_def, h]
  have h0 := hi 0
  have h1 := hi 1
  dsimp only at h0 h1
  rw [e0, e0, zero_add] at h0
  have lAB : Bel (liftA x).pos (liftB x).pos := ⟨h0.1.1, h0.1.2.1⟩
  have lBC : Bel (liftB x).pos (deck 1 ∘ (liftA x).pos) := ⟨h0.2.1.1, h0.2.1.2.1⟩
  have lCD : Bel (deck 1 ∘ (liftA x).pos) (deck 1 ∘ (liftB x).pos) := ⟨h1.1.1, h1.1.2.1⟩
  have hPA : PL (liftA x).pos := IGBlueprint.Lib.N29_5.properLine_of_line hA.1
  have hPB : PL (liftB x).pos := IGBlueprint.Lib.N29_5.properLine_of_line hB.1
  have hPC : PL ((liftA x).translate 1).pos := IGBlueprint.Lib.N29_2.properLine_deck hPA 1
  -- the good times
  set m : Bool → ℝ := fun j => (((I j).1 : ℝ) + ((I j).2 : ℝ)) / 2 with hm
  have hmI : ∀ j, m j ∈ Ioo ((I j).1 : ℝ) (I j).2 := fun j => by
    have := (hI.1 j).2.1
    constructor <;> simp only [hm] <;> linarith
  have hm01 : ∀ j, m j ∈ Ioo (0 : ℝ) 1 := fun j =>
    ⟨(hI.1 j).1.trans (hmI j).1, (hmI j).2.trans (hI.1 j).2.2⟩
  have hgt := hI.2 m hmI
  have hoff : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, (pr x (!j)).run s ≠ (pr x j).run (m j) := by
    intro j s hs heq
    rcases lt_or_ge s (m (!j)) with h | h
    · exact Set.disjoint_left.1 ((hgt (!j)).2 j) ⟨s, ⟨hs.1, h⟩, heq⟩
        ⟨m j, ⟨le_rfl, (hm01 j).2.le⟩, rfl⟩
    · set b := (m j + ((I j).2 : ℝ)) / 2 with hb
      have hb1 : m j < b := by have := (hmI j).2; simp only [hb]; linarith
      have hb2 : b < ((I j).2 : ℝ) := by have := (hmI j).2; simp only [hb]; linarith
      have hjj : (!j) ≠ j := by cases j <;> decide
      have h2 := (hI.2 (Function.update m j b) (fun k => by
        by_cases hk : k = j
        · subst hk; rw [Function.update_self]; exact ⟨(hmI k).1.trans hb1, hb2⟩
        · rw [Function.update_of_ne hk]; exact hmI k) j).2 (!j)
      rw [Function.update_self, Function.update_of_ne hjj] at h2
      exact Set.disjoint_left.1 h2 ⟨m j, ⟨(hm01 j).1.le, hb1⟩, rfl⟩ ⟨s, ⟨h, hs.2⟩, heq⟩
  have LA := lift_times_inner hA
  have LB := lift_times_inner hB
  obtain ⟨τA, hτA⟩ := LA.2 (m false) (hm01 false)
  obtain ⟨τB, hτB⟩ := LB.2 (m true) (hm01 true)
  set z : Bool → ℂ := fun j => bif j then cexp ((liftB x).pos τB) else cexp ((liftA x).pos τA) with hz
  have hrz : ∀ j, (pr x j).run (m j) = pt (z j) := by
    intro j; cases j
    · exact hτA
    · exact hτB
  have hpA : (liftA x).pos τA ∉ range (liftB x).pos := by
    rintro ⟨s, hs⟩
    obtain ⟨r, hr, h⟩ := LB.1 s
    refine hoff false r hr ?_
    show x.2.run r = x.1.run (m false)
    rw [h, hs]; exact hτA.symm
  have hpB : (liftB x).pos τB ∉ range ((liftA x).translate 1).pos := by
    rintro ⟨s, hs⟩
    obtain ⟨r, hr, h⟩ := LA.1 s
    refine hoff true r hr ?_
    show x.1.run r = x.2.run (m true)
    have h2 : cexp ((liftA x).pos s) = cexp ((liftB x).pos τB) := by
      rw [← hs]
      show _ = cexp (deck 1 ((liftA x).pos s))
      simp [deck, fullTurn, Complex.exp_add, Complex.exp_two_pi_mul_I]
    rw [h, h2]; exact hτB.symm
  have hzne : z false ≠ z true := by
    intro h
    refine hoff false (m true) (Ioo_subset_Icc_self (hm01 true)) ?_
    show (pr x true).run (m true) = (pr x false).run (m false)
    rw [hrz, hrz, h]
  have hnear : ∀ j, ∃ δ > 0, ∀ w : ℂ, dist w (z j) < δ → ∀ s ∈ Icc (0 : ℝ) 1, (pr x j).run s = pt w →
      s ∈ Ioo ((I j).1 : ℝ) (I j).2 := fun j => near_time (hmI j) (hgt j).1 (hrz j)
  choose ε hε hεp using hnear
  set δ := min (min (ε false) (ε true)) (dist (z false) (z true) / 4) with hδd
  have hδ : 0 < δ := lt_min (lt_min (hε _) (hε _)) (by have := dist_pos.2 hzne; positivity)
  have hδε : ∀ j, δ ≤ ε j := by
    intro j; cases j
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
  have hδz : δ ≤ dist (z false) (z true) / 4 := min_le_right _ _
  have hown : ∀ j (a : Passage), (∀ t, ∃ s ∈ Icc (0 : ℝ) 1, (pr x j).run s = pt (cexp (a.pos t))) →
      ∀ w : ℂ, (∃ t, w = cexp (a.pos t) ∧ dist (cexp (a.pos t)) (z j) < δ / 4) →
        ∃ s ∈ Ioo ((I j).1 : ℝ) (I j).2, pt w = (pr x j).run s := by
    rintro j a ha w ⟨t, rfl, ht⟩
    obtain ⟨s, hs, h⟩ := ha t
    exact ⟨s, hεp j _ (ht.trans_le (by linarith [hδε j])) s hs h, h.symm⟩
  have R : ∀ j : Bool, ∃ (s : ℚ × ℚ) (q : ℂ), cexp q = rat2 s ∧ dist (cexp q) (z j) < δ / 4 ∧
      (∃ l : Lens, (if (!j) = true then l.incident (liftA x) (liftB x)
          else l.incident (liftB x) ((liftA x).translate 1)) ∧ l.scaled ∧ q ∈ points l.dom) ∧
      ∀ l : Lens, (if (!j) = true then l.incident (liftA x) (liftB x)
          else l.incident (liftB x) ((liftA x).translate 1)) → q ∈ points l.dom →
        (∃ u ∈ H, l.liftMap u = q) ∧ ∀ u ∈ H, l.liftMap u = q →
          ∃ y : ℝ, 0 < y ∧
            (∃ a ∈ Ioo ((I j).1 : ℝ) (I j).2, pt (l.project (y : ℂ)) = (pr x j).run a) ∧
            ∃ γ : ℝ → ℂ, Continuous γ ∧ γ 0 = u ∧ γ 1 = (y : ℂ) ∧ (∀ t ∈ Ico (0 : ℝ) 1, γ t ∈ H) ∧
              ∀ t ∈ unitInterval, dist (l.project (γ t)) (z j) < δ / 4 := by
    intro j
    cases j
    · obtain ⟨s, q, h1, h2, h3, h4⟩ := route hPA hPB lAB lBC τA hpA (δ / 4) (by linarith)
      refine ⟨s, q, h1, h2, h3, fun l hl hq => ⟨(h4 l hl hq).1, fun u hu he => ?_⟩⟩
      obtain ⟨y, hy, hw, hc⟩ := (h4 l hl hq).2 u hu he
      exact ⟨y, hy, hown false (liftA x) LA.1 _ hw, hc⟩
    · obtain ⟨s, q, h1, h2, h3, h4⟩ := route hPB hPC lBC lCD τB hpB (δ / 4) (by linarith)
      refine ⟨s, q, h1, h2, h3, fun l hl hq => ⟨(h4 l hl hq).1, fun u hu he => ?_⟩⟩
      obtain ⟨y, hy, hw, hc⟩ := (h4 l hl hq).2 u hu he
      exact ⟨y, hy, hown true (liftB x) LB.1 _ hw, hc⟩
  choose s q hqs hqd hex hall using R
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show δ / 2 < 3 * δ / 4 by linarith)
  have hr0 : (0 : ℝ) < r := by linarith
  have hw : ∀ (e : Exp) (j : Bool),
      points (win (Metric.ball (e.seed j) (e.radius j))) = Metric.ball (e.seed j) (e.radius j) :=
    fun e j => Metric.isOpen_ball.interior_eq
  have hlog : ∀ (w v : ℂ), cexp w = v → ∃ n : ℤ, w = Complex.log v + (n : ℝ) * (fullTurn : ℝ) * Complex.I := by
    intro w v h
    have h' : cexp w = cexp (Complex.log v) := by
      rw [Complex.exp_log (by rw [← h]; exact Complex.exp_ne_zero _), h]
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h'
    refine ⟨n, ?_⟩
    rw [hn]
    simp only [fullTurn]
    push_cast
    ring
  choose n hn using fun j => hlog (q j) (rat2 (s j)) (hqs j)
  set e0 : Exp := (s, fun _ => r, fun j => !j, n, fun _ => (0, 0)) with he0
  have hq0 : ∀ j, e0.logSeed j = q j := fun j => (hn j).symm
  -- the seed moved next to its line
  have N : ∀ j : Bool, ∃ (s' : ℚ × ℚ) (n' : ℤ), dist (rat2 s') (z j) < δ / 2 ∧
      ∀ e : Exp, e.1 j = s' → e.2.1 j = r → e.2.2.1 j = (!j) → e.2.2.2.1 j = n' →
        (∃ l, lensProp e x j l) ∧ (∃ u ∈ H, (lensOf e x j).liftMap u = e.logSeed j) ∧
        e.seed j ≠ 0 ∧ e.seed j ∈ points (win (Metric.ball (e.seed j) (e.radius j))) ∧
        let u := chartSeed e x j
        3 * u.im < |u.re| ∧ (if e.side j ≠ j then 0 < u.re else u.re < 0) ∧
        (∀ y : ℝ, |y - u.re| < u.im → ∃ a ∈ Ioo ((I j).1 : ℝ) (I j).2,
          pt ((lensOf e x j).project (y : ℂ)) = (pr x j).run a) ∧
        ∀ z : ℂ, ‖z - (u.re : ℂ)‖ ≤ 5 / 2 * u.im → 0 ≤ z.im →
          (lensOf e x j).project z ∈ Metric.ball (e.seed j) (e.radius j) := by
    intro j
    obtain ⟨a, c, ha, hC, hac, hlift, hchar, hif⟩ : ∃ a c : Passage, PL a.pos ∧ PL c.pos ∧ Bel a.pos c.pos ∧
        a.lifts (pr x j) ∧ (∀ e : Exp, e.2.2.1 j = (!j) → ∀ l : Lens,
          lensProp e x j l ↔ l.incident a c ∧ (∃ u ∈ H, u.im = 1 ∧ l.liftMap u = e.logSeed j) ∧
            e.logSeed j ∈ points l.dom) ∧
        ∀ l : Lens, (if (!j) = true then l.incident (liftA x) (liftB x)
          else l.incident (liftB x) ((liftA x).translate 1)) = l.incident a c := by
      cases j
      · refine ⟨liftA x, liftB x, hPA, hPB, lAB, hA, fun e h l => ?_, fun l => rfl⟩
        have h' : e.side false = true := h
        simp only [lensProp, if_pos h']
      · refine ⟨liftB x, (liftA x).translate 1, hPB, hPC, lBC, hB, fun e h l => ?_, fun l => rfl⟩
        have h' : e.side true = false := h
        simp only [lensProp, h', if_neg Bool.false_ne_true]
    obtain ⟨l, hinc0, -, hqd'⟩ := hex j
    have hinc : l.incident a c := (hif l).mp hinc0
    have hA' := hall j l hinc0 hqd'
    obtain ⟨u₀, hu₀, hu₀q⟩ := hA'.1
    obtain ⟨y₀, hy₀, -, γ, -, -, hγ1, -, hγd⟩ := hA'.2 u₀ hu₀ hu₀q
    have hnear0 : dist (l.project (y₀ : ℂ)) (z j) < δ / 4 := by
      rw [← hγ1]; exact hγd 1 ⟨zero_le_one, le_rfl⟩
    obtain ⟨-, W2, -, W4, W5⟩ := lens_walls ha hC hac hinc
    set W : Set ℂ := {z : ℂ | 0 ≤ z.im ∧ z ≠ 0} with hW
    have hy₀W : (y₀ : ℂ) ∈ W := ⟨by simp, by exact_mod_cast hy₀.ne'⟩
    have hcont : ContinuousOn l.project W := Complex.continuous_exp.comp_continuousOn W4
    obtain ⟨δ₁, hδ₁, hc1⟩ := Metric.continuousWithinAt_iff.1 (hcont _ hy₀W) (δ / 8) (by linarith)
    set h := min δ₁ y₀ / 10 with hh
    have hh0 : 0 < h := by rw [hh]; exact div_pos (lt_min hδ₁ hy₀) (by norm_num)
    have hh1 : 10 * h ≤ δ₁ := by
      have := min_le_left δ₁ y₀
      rw [hh]; linarith
    have hh2 : 10 * h ≤ y₀ := by
      have := min_le_right δ₁ y₀
      rw [hh]; linarith
    have hclose : ∀ w : ℂ, 0 ≤ w.im → ‖w - (y₀ : ℂ)‖ ≤ 7 / 2 * h →
        dist (l.project w) (l.project (y₀ : ℂ)) < δ / 8 := by
      intro w hwi hwn
      have hw0 : w ≠ 0 := by
        intro h0
        rw [h0, zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy₀] at hwn
        linarith
      exact hc1 ⟨hwi, hw0⟩ (by rw [dist_eq_norm]; linarith)
    set G : Set ℂ := {u : ℂ | |u.re - y₀| < h ∧ h / 2 < u.im ∧ u.im < h} with hG
    have hGo : IsOpen G :=
      (isOpen_lt (Complex.continuous_re.sub continuous_const).abs continuous_const).inter
        ((isOpen_lt continuous_const Complex.continuous_im).inter
          (isOpen_lt Complex.continuous_im continuous_const))
    have hGH : G ⊆ H := fun u hu => show 0 < u.im by linarith [hu.2.1]
    have hGne : G.Nonempty := by
      refine ⟨⟨y₀, 3 * h / 4⟩, ?_, ?_, ?_⟩
      · simpa using hh0
      · show h / 2 < 3 * h / 4
        linarith
      · show 3 * h / 4 < h
        linarith
    obtain ⟨s', _, ⟨u, hu, rfl⟩, hs'⟩ := rat2_dense.exists_mem_open
      (Complex.isOpenMap_exp _ (lens_open hinc hGo hGH)) ((hGne.image _).image _)
    obtain ⟨n', hn'⟩ := hlog _ _ hs'
    have huG := hu
    obtain ⟨hure, hu1, hu2⟩ := huG
    have huH : u ∈ H := hGH hu
    have huim : 0 < u.im := huH
    have hΦu : l.project u = rat2 s' := hs'
    have huy : ‖u - (y₀ : ℂ)‖ ≤ 7 / 2 * h := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
      rw [abs_of_pos huim]
      linarith
    have hΦuy := hclose u huim.le huy
    have hsz : dist (rat2 s') (z j) < δ / 2 := by
      have h1 := dist_triangle (l.project u) (l.project (y₀ : ℂ)) (z j)
      rw [hΦu] at h1 hΦuy
      linarith
    refine ⟨s', n', hsz, fun e h1 h2 h3 h4 => ?_⟩
    have hseed : e.seed j = rat2 s' := by simp only [Exp.seed, h1, rat2]
    have hrad : e.radius j = (r : ℝ) := by simp only [Exp.radius, h2]
    have hls : e.logSeed j = l.liftMap u := by
      rw [hn']; simp only [Exp.logSeed, hseed, h4]
    have humem : l.liftMap u ∈ points l.dom := by
      obtain ⟨-, hmaps, -⟩ := hinc.1
      obtain ⟨w, hwm, ew⟩ := hmaps (show pt u ∈ half from ⟨u, huH, rfl⟩)
      have : l.liftMap u = w := by
        show unpack (l.chart (pt u)) = w
        rw [← ew, IGBlueprint.Lib.N29_5.unpack_packed]
      rw [this]; exact hwm
    have hul : l.liftMap u = e.logSeed j := hls.symm
    have hLl : e.logSeed j ∈ points l.dom := hls ▸ humem
    obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = u.im := ⟨_, rfl⟩
    have hκ0 : 0 < κ := hκ ▸ huim
    obtain ⟨v, hv⟩ : ∃ v : ℂ, v = ((κ⁻¹ : ℝ) : ℂ) * u := ⟨_, rfl⟩
    have hκv : (κ : ℂ) * v = u := by
      rw [hv, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hκ0.ne', Complex.ofReal_one, one_mul]
    have hvim : v.im = 1 := by
      rw [hv, Complex.im_ofReal_mul, ← hκ]
      exact inv_mul_cancel₀ hκ0.ne'
    have hvre : κ * v.re = u.re := by
      have := congrArg Complex.re hκv
      rwa [Complex.re_ofReal_mul] at this
    have hvH : v ∈ H := show 0 < v.im by rw [hvim]; exact one_pos
    set m := IGBlueprint.Lib.N29_7Fin.dil l κ with hm
    have hmi : m.incident a c := IGBlueprint.Lib.N29_7Fin.incident_dil hκ0 hinc
    have hmv : m.liftMap v = e.logSeed j := by
      rw [hm, IGBlueprint.Lib.N29_7Fin.liftMap_dil, hκv, hul]
    have hlp : ∃ l', lensProp e x j l' := ⟨m, (hchar e h3 m).2 ⟨hmi, ⟨v, hvH, hvim, hmv⟩, hLl⟩⟩
    obtain ⟨hni, ⟨v', hv'H, hv'im, hv'⟩, hnd⟩ := (hchar e h3 _).1
      (show lensProp e x j (lensOf e x j) from Classical.epsilon_spec hlp)
    obtain ⟨-, -, hEq, hvv⟩ := IGBlueprint.LensSame.same_chart ha hC hac hni hmi hnd hLl hv'H hvH hv'im
      hvim hv' hmv
    have hv'v : (lensOf e x j).liftMap v = e.logSeed j := hvv ▸ hv'
    have hproj : ∀ z : ℂ, 0 ≤ z.im → (lensOf e x j).project z = l.project ((κ : ℂ) * z) := by
      intro z hz
      show cexp ((lensOf e x j).liftMap z) = cexp (l.liftMap ((κ : ℂ) * z))
      have hzc : z ∈ closure H := by
        have e1 : H = {w : ℂ | 0 < w.im} := rfl
        rw [e1, Complex.closure_setOf_lt_im]
        exact hz
      rw [hEq hzc, hm, IGBlueprint.Lib.N29_7Fin.liftMap_dil]
    have hcs : ∃ w ∈ H, (lensOf e x j).liftMap w = e.logSeed j := ⟨v, hvH, hv'v⟩
    have hcs' : chartSeed e x j ∈ H ∧ (lensOf e x j).liftMap (chartSeed e x j) = e.logSeed j :=
      Classical.epsilon_spec (p := fun w => w ∈ H ∧ (lensOf e x j).liftMap w = e.logSeed j) hcs
    have hcu : chartSeed e x j = v := by
      obtain ⟨-, -, -, -, W5'⟩ := lens_walls ha hC hac hni
      exact W5' hcs'.1 hvH (hcs'.2.trans hv'v.symm)
    have hside : e.side j ≠ j := by
      show e.2.2.1 j ≠ j
      rw [h3]; cases j <;> decide
    have hure' := abs_lt.1 hure
    have hupos : 0 < u.re := by linarith [hure'.1]
    have F : 3 * u.im < |u.re| ∧ (if e.side j ≠ j then 0 < u.re else u.re < 0) ∧
        (∀ y : ℝ, |y - u.re| < u.im → ∃ a ∈ Ioo ((I j).1 : ℝ) (I j).2,
          pt (l.project (y : ℂ)) = (pr x j).run a) ∧
        ∀ z : ℂ, ‖z - (u.re : ℂ)‖ ≤ 5 / 2 * u.im → 0 ≤ z.im →
          l.project z ∈ Metric.ball (e.seed j) (e.radius j) := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [abs_of_pos hupos]; linarith [hure'.1]
      · rw [ite_eq_left hside]; exact hupos
      · intro y hy
        have hy' := abs_lt.1 hy
        have hyy : ‖(y : ℂ) - (y₀ : ℂ)‖ ≤ 7 / 2 * h := by
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
          constructor <;> linarith [hy'.1, hy'.2, hure'.1, hure'.2]
        have hypos : 0 < y := by linarith [hy'.1, hure'.1]
        have h5 := hclose (y : ℂ) (by simp) hyy
        obtain ⟨t, ht⟩ := W2 y hypos
        have h6 : l.project (y : ℂ) = cexp (a.pos t) := by
          show cexp (l.liftMap (y : ℂ)) = _
          rw [ht]
        obtain ⟨σ, hσ, hrun⟩ := (lift_times_inner hlift).1 t
        have h7 : dist (cexp (a.pos t)) (z j) < ε j := by
          rw [← h6]
          have := dist_triangle (l.project (y : ℂ)) (l.project (y₀ : ℂ)) (z j)
          linarith [hδε j]
        exact ⟨σ, hεp j _ h7 σ hσ hrun, by rw [h6, hrun]⟩
      · intro v hv hvi
        have hvy : ‖v - (y₀ : ℂ)‖ ≤ 7 / 2 * h := by
          have h5 := norm_sub_le_norm_sub_add_norm_sub v (u.re : ℂ) (y₀ : ℂ)
          have h6 : ‖(u.re : ℂ) - (y₀ : ℂ)‖ ≤ h := by
            rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
            exact hure.le
          linarith
        have h5 := hclose v hvi hvy
        rw [Metric.mem_ball, hseed, hrad, ← hΦu]
        have := dist_triangle_right (l.project v) (l.project u) (l.project (y₀ : ℂ))
        linarith
    obtain ⟨F1, F2, F3, F4⟩ := F
    refine ⟨hlp, hcs, ?_, ?_, ?_⟩
    · rw [hseed, ← hs']; exact Complex.exp_ne_zero _
    · rw [hw, hrad]; exact Metric.mem_ball_self hr0
    dsimp only
    rw [hcu]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hvim, mul_one]
      rw [← hvre, abs_mul, abs_of_pos hκ0, ← hκ, mul_comm] at F1
      exact lt_of_mul_lt_mul_left F1 hκ0.le
    · rw [ite_eq_left hside] at F2 ⊢
      rw [← hvre] at F2
      exact pos_of_mul_pos_right F2 hκ0.le
    · intro y hy
      rw [hvim] at hy
      have h1 : |κ * y - u.re| < u.im := by
        rw [← hvre, ← mul_sub, abs_mul, abs_of_pos hκ0, ← hκ]
        exact (mul_lt_mul_of_pos_left hy hκ0).trans_eq (mul_one κ)
      obtain ⟨σ, hσ, e1⟩ := F3 _ h1
      refine ⟨σ, hσ, ?_⟩
      rw [hproj (y : ℂ) (by simp), ← Complex.ofReal_mul]
      exact e1
    · intro z hz hzi
      rw [hvim, mul_one] at hz
      rw [hproj z hzi]
      refine F4 _ ?_ ?_
      · have e1 : (κ : ℂ) * z - (u.re : ℂ) = (κ : ℂ) * (z - (v.re : ℂ)) := by
          rw [← hvre]; push_cast; ring
        rw [e1, norm_mul, Complex.norm_real, Real.norm_of_nonneg hκ0.le, ← hκ, mul_comm (5 / 2 : ℝ)]
        exact mul_le_mul_of_nonneg_left hz hκ0.le
      · rw [Complex.im_ofReal_mul]; exact mul_nonneg hκ0.le hzi
  choose s' n' hsz N using N
  set e : Exp := (s', fun _ => r, fun j => !j, n', fun _ => (0, 0)) with he
  have hseed : ∀ j, e.seed j = rat2 (s' j) := fun _ => rfl
  have hrad : ∀ j, e.radius j = (r : ℝ) := fun _ => rfl
  refine ⟨e, show (!false) ≠ (!true) by decide, ?_, fun j => N j e rfl rfl rfl rfl⟩
  rw [hw, hw, hseed, hseed, hrad, hrad]
  refine Metric.ball_disjoint_ball ?_
  have h1 := dist_triangle4 (z false) (rat2 (s' false)) (rat2 (s' true)) (z true)
  have h2 := dist_comm (z false) (rat2 (s' false))
  linarith [hsz false, hsz true]

#print axioms place_of_times

end IGBlueprint.E3

end
end

/-! ### from OrderedAe.lean -/
section
/-! `ordered_ae` of the root of `opening` (node 78.1), proved over the data modules themselves. The words of 78.1 carry
their own copies of the definitions of `S77OrderedData` (identical text), so the two cannot be imported together:
`liftA`, `liftB` and the statement below are written word for word as in the words and the root. The proof is the
ordering of the held lifts from node 77.1. -/


set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

variable (p : PairParameters) (P : Measure DirectedPair)

theorem ordered_ae (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) :
    ∀ᵐ x ∂P, orderedLifts (liftA x) (liftB x) x :=
  IGBlueprint.Lib.N77_1Fin.lifts_ordered p P hP

#print axioms ordered_ae

end IGBlueprint.E3

end
end

/-! ### from rb/BlockQ2.lean -/
section

section File_S77OrderedData

set_option autoImplicit false
noncomputable section Nc_S77OrderedData

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
namespace PairParameters

end PairParameters

instance : Nonempty Passage := ⟨⟨∅, 0, 0, 0⟩⟩

end IGBlueprint

end Nc_S77OrderedData
end File_S77OrderedData

section File_S77SupportData

set_option autoImplicit false
noncomputable section Nc_S77SupportData

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
end IGBlueprint

end Nc_S77SupportData
end File_S77SupportData

section File_S78AnnulusData


set_option autoImplicit false
noncomputable section Nc_S78AnnulusData

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

/-! ig-max, 23 December 2026: new records (question ig-78-records), `receive` as one lift, `ordered`, `matched`. NOT COMPILED BY ME.
Every field of a record is a real or complex number, an integer, a bit, a curve, a field, or a finite list of pairs of reals, and every field is
observed. What the fields determine (`diskChart`, `map`, `rightBank`, ...) is a definition with the old name. -/

instance : MeasurableSpace OuterObservation := observed fun M : OuterObservation =>
  (M.paths,M.receiverEnds,M.jumps,M.offsets,M.seeds,M.spots)

namespace OuterObservation

end OuterObservation

instance : MeasurableSpace AnnularCut := observed fun I : AnnularCut =>
  (I.outer,I.stub,I.time,I.modulus,I.driver,I.force)

namespace AnnularCut

end AnnularCut

instance : MeasurableSpace OuterTrial := observed fun T : OuterTrial =>
  (T.observation,T.data,T.auxiliary,T.crossing,T.full,T.field,T.test)

end IGBlueprint

end Nc_S78AnnulusData
end File_S78AnnulusData

section File_S78Annulus

set_option autoImplicit false
noncomputable section Nc_S78Annulus

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

end IGBlueprint

end Nc_S78Annulus
end File_S78Annulus

section File_S79GaussianData


set_option autoImplicit false
noncomputable section Nc_S79GaussianData

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
namespace AnnularCut

/-! ### 1. The two graphs -/

instance : Nonempty Steps := ⟨⟨fun _ => 0, ∅⟩⟩

/-! ### 2. Added clause of 79.1 -/

end AnnularCut

end IGBlueprint

end Nc_S79GaussianData
end File_S79GaussianData

section File_S79Gaussian

set_option autoImplicit false
noncomputable section Nc_S79Gaussian

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

end IGBlueprint

end Nc_S79Gaussian
end File_S79Gaussian

section File_S80ClockData

set_option autoImplicit false
noncomputable section Nc_S80ClockData

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
end IGBlueprint

end Nc_S80ClockData
end File_S80ClockData

section File_S80Clock

set_option autoImplicit false
noncomputable section Nc_S80Clock

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
end IGBlueprint

end Nc_S80Clock
end File_S80Clock

section File_S80EntranceData

set_option autoImplicit false
noncomputable section Nc_S80EntranceData

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
end IGBlueprint

end Nc_S80EntranceData
end File_S80EntranceData

section File_S80Entrance

set_option autoImplicit false
noncomputable section Nc_S80Entrance

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
end IGBlueprint

end Nc_S80Entrance
end File_S80Entrance

section File_S81EndsData

set_option autoImplicit false
noncomputable section Nc_S81EndsData

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
end IGBlueprint

end Nc_S81EndsData
end File_S81EndsData

section File_S81Ends

set_option autoImplicit false
noncomputable section Nc_S81Ends

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
end IGBlueprint

end Nc_S81Ends
end File_S81Ends

end

/-! ### from rb/Words.lean -/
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

Trial. `trialMap` is a definition: the observation joins each auxiliary to the tail of its path; the cut is at the first
capacity `-k` whose stub lies in the region and whose modulus exceeds `D`; a failed trial has modulus 0. E4 says that every
such stub inside the region is good, so the capacity chosen is read from the stub and the observation alone (a stopping cut of
the prefix with the observation held, IG.tex 35522; no look into the future of the paths). So the full law, the success bit,
deeper cuts and `EndsBeforePole` are consequences (proved below), not pieces.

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

/-! ### The cut -/

/-! ### The trial -/

/-! ### The source of one experiment -/

variable {p : PairParameters} {J : Measure DirectedPair} {e : Exp}

/-! ### The words of 81.2 (copied from tasks/81.2/Root81_2.lean) -/

/-! ### Open pieces -/

/-! ### Glue (proved) -/

/-! ### The trial map (proved) -/

section TrialFacts
variable (δ : Decor) (u D : ℝ) (x : DirectedPair) (γ : Ray × Ray)

end TrialFacts

/-! ### The node -/

end IGBlueprint.E3

#print axioms IGBlueprint.E3.trial_success_spec
#print axioms IGBlueprint.E3.Source.ofPairs

end
end

/-! ### from rb/Opening.lean -/
section
/-! Root of `opening` (E6c of node 78.1, lem:openingmoves): five open pieces and, without further gaps, the statement. By
w1. The split follows the member of `Base` in tasks/78.1/MEMBER-Base.md: times on the two paths at which an auxiliary can
be attached; the two lenses, seeds and disks there; the support of one flow ray; the success conditions from these.

* `ordered_ae`: the two lifts are ordered. From `OrderedResampling` (disintegration). Writer.
* `good_times_pos`: paths only. Over every set of retained data of positive mass, a set of pairs of positive mass has
  good times. The paper's way (middle resampled given the stubs): the pair support of 77.5 (over 77.4; group L) gives
  positive probability to disjoint ribbons for the middle of the first line and the exterior part of the second, where the
  laws are equivalent to the references, whose lines are simple; on that event good times exist (one deterministic lemma).
  N is that of 77.5 (the two filled stubs are disjoint for s, t <= -N). No range of kappa is special.
* `place_of_times`: at good times the lens between the two colours above, and the one below, exist (Jordan domains,
  Caratheodory), and rational seeds, disks, log branches with a route to the own line. Planar topology.
* `ray_support`: the flow ray of the own angle follows a route and merges with the own line: 24.x, lem:openingmoves. Deep.
  It contains that `flowRayLaw` is a probability (same fact as `aux_kernel`).
* `base_of_place`: deterministic: the two observed lines, their region and a small arc at each attachment. -/


set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

/-! ### The pieces -/
variable (p : PairParameters) (P : Measure DirectedPair)

end IGBlueprint.E3

end
end

/-! ### from rb/Window.lean -/
section
/-! The deterministic part of `good_times_pos` (E6c of node 78.1), by w1: `goodTimes_of_window` (no ribbon words) and
`goodTimes_of_ribbons`, whose hypotheses are the clauses of the 77.4 ribbon event that are used.

`(lo j, hi j)` are times on the two paths, `U j` sets holding the points of these windows and nothing else of either path.
If the two windows are simple and the parts before and after them do not meet across, good times exist.

In the application (pair support of 77.5 over 77.4) the window of the first path is its middle between the two stubs, that
of the second one its exterior part from the LAST visit of the entry to the first visit of the exit, and `U j` are the two
disjoint ribbons. `hsides` and `hout` need that the pocket parts of the second path lie in the two filled stubs: this is
not a consequence of the confinement of the exterior part (tasks/77.4/POCKETS.md), it is part of the event there. -/


set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

theorem goodTimes_of_window (x : DirectedPair) (lo hi : Bool → ℝ) (U : Bool → Set Sph)
    (h0 : ∀ j, 0 ≤ lo j ∧ lo j < hi j ∧ hi j ≤ 1) (hU : Disjoint (U false) (U true))
    (hin : ∀ j, MapsTo (pr x j).run (Ioo (lo j) (hi j)) (U j))
    (hout : ∀ i j, ∀ t ∈ Icc (0 : ℝ) 1, t ∉ Ioo (lo i) (hi i) → (pr x i).run t ∉ U j)
    (hinj : ∀ j, InjOn (pr x j).run (Ioo (lo j) (hi j)))
    (hsides : ∀ i j, Disjoint ((pr x i).run '' Icc 0 (lo i)) ((pr x j).run '' Icc (hi j) 1)) :
    ∃ I, goodTimes x I := by
  have hq : ∀ j, ∃ q : ℚ × ℚ, lo j < q.1 ∧ (q.1 : ℝ) < q.2 ∧ (q.2 : ℝ) < hi j := by
    intro j
    obtain ⟨a, ha, ha'⟩ := exists_rat_btwn (h0 j).2.1
    obtain ⟨b, hb, hb'⟩ := exists_rat_btwn ha'
    exact ⟨(a, b), ha, hb, hb'⟩
  choose I hI using hq
  refine ⟨I, fun j => ⟨(h0 j).1.trans_lt (hI j).1, (hI j).2.1, (hI j).2.2.trans_le (h0 j).2.2⟩,
    fun a ha j => ?_⟩
  have haw : ∀ j, a j ∈ Ioo (lo j) (hi j) := fun j =>
    ⟨(hI j).1.trans (ha j).1, (ha j).2.trans (hI j).2.2⟩
  have ha01 : ∀ j, a j ∈ Icc (0 : ℝ) 1 := fun j =>
    ⟨(h0 j).1.trans (haw j).1.le, (haw j).2.le.trans (h0 j).2.2⟩
  refine ⟨?_, fun i => ?_⟩
  · ext t
    constructor
    · rintro ⟨ht, he⟩
      by_cases h : t ∈ Ioo (lo j) (hi j)
      · exact hinj j h (haw j) he
      · exact absurd (he ▸ hin j (haw j)) (hout j j t ht h)
    · rintro rfl
      exact ⟨ha01 j, rfl⟩
  · rw [Set.disjoint_left]
    rintro p ⟨t, ht, rfl⟩ ⟨u, hu, hue⟩
    have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.le.trans (ha01 j).2⟩
    have hu01 : u ∈ Icc (0 : ℝ) 1 := ⟨(ha01 i).1.trans hu.1, hu.2⟩
    have hUd : ∀ k l : Bool, k ≠ l → Disjoint (U k) (U l) := by
      intro k l hkl
      cases k <;> cases l
      exacts [absurd rfl hkl, hU, hU.symm, absurd rfl hkl]
    by_cases hT : t ∈ Ioo (lo j) (hi j)
    · by_cases hS : u ∈ Ioo (lo i) (hi i)
      · by_cases hij : i = j
        · subst hij
          have := hinj i hS hT hue
          exact absurd (this ▸ hu.1) (not_le.2 ht.2)
        · exact Set.disjoint_left.1 (hUd j i (Ne.symm hij)) (hin j hT) (hue ▸ hin i hS)
      · exact hout i j u hu01 hS (hue ▸ hin j hT)
    · by_cases hS : u ∈ Ioo (lo i) (hi i)
      · exact hout j i t ht01 hT (hue ▸ hin i hS)
      · have htl : t ≤ lo j := by
          by_contra h
          exact hT ⟨not_le.1 h, ht.2.trans (haw j).2⟩
        have huh : hi i ≤ u := by
          by_contra h
          exact hS ⟨(haw i).1.trans_le hu.1, not_le.1 h⟩
        exact Set.disjoint_left.1 (hsides j i) ⟨t, ⟨ht.1, htl⟩, rfl⟩ ⟨u, ⟨huh, hu.2⟩, hue⟩

#print axioms goodTimes_of_window

/-! ### From the ribbon event to the windows -/

def innerFill (A : Curve) : Region := (connectedComponentIn A.traceᶜ pole)ᶜ
def outerFill (D : Curve) : Region := (connectedComponentIn D.traceᶜ (pt 0))ᶜ
def lastTime (c : Curve) (x : Sph) : ℝ := sSup (c.times x)
def outerPart (c : Curve) (x y : Sph) : Curve := c.part (lastTime c x) (c.firstTime {y})

lemma isClosed_fill (K : Set Sph) (hK : IsClosed K) (z : Sph) : IsClosed (connectedComponentIn Kᶜ z)ᶜ := by
  have : LocallyConnectedSpace Sph := inferInstance
  exact hK.isOpen_compl.connectedComponentIn.isClosed_compl

/-- A connected set off `K` with a limit point outside the fill of `K` misses the fill. -/
lemma disjoint_fill {K S : Set Sph} (hK : IsClosed K) {z q : Sph} (hS : IsPreconnected S) (hSK : Disjoint S K)
    (hq : q ∈ closure S) (hqf : q ∈ connectedComponentIn Kᶜ z) :
    Disjoint S (connectedComponentIn Kᶜ z)ᶜ := by
  rw [Set.disjoint_left]
  intro w hw hwf
  have hsub : S ⊆ (connectedComponentIn Kᶜ z)ᶜ := by
    intro v hv hvz
    have h1 := hS.subset_connectedComponentIn hv hSK.subset_compl_right hw
    rw [connectedComponentIn_eq hvz] at hwf
    exact hwf h1
  exact closure_minimal hsub (isClosed_fill K hK z) hq hqf

lemma not_mem_fill_of_mem {K : Set Sph} {z q : Sph} (h : q ∈ K) : q ∈ (connectedComponentIn Kᶜ z)ᶜ :=
  fun hq => connectedComponentIn_subset _ _ hq h

/-- A curve with a simple part: its run is injective on the window, and the inner points are in the open trace. -/
lemma window_of_simple_part {c : Curve} {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hs : (c.part a b).Simple) :
    InjOn c.run (Icc a b) ∧ c.run '' Ioo a b ⊆ (c.part a b).openTrace := by
  set F : ℝ → Sph := fun s => c.run (a + (b - a) * s) with hFd
  have hpart : c.part a b = Curve.ofFun F := rfl
  have hF : ContinuousOn F unitInterval := ((Lib.N1_2.continuousOn_run c).comp (by fun_prop : Continuous
    fun s : ℝ => a + (b - a) * s).continuousOn fun s hs' => ⟨by nlinarith [hs'.1], by nlinarith [hs'.2]⟩)
  have h01 : c.run a ≠ c.run b := by
    intro h
    have := hs (x₁ := 0) ⟨le_rfl, zero_le_one⟩ (x₂ := 1) ⟨zero_le_one, le_rfl⟩
      (by
        change (c.part a b).start = (c.part a b).finish
        rw [Lib.N31_6.start_part, Lib.N31_6.finish_part, h])
    exact zero_ne_one this
  have hF01 : F 0 = c.run a ∧ F 1 = c.run b := by
    constructor <;> simp [hFd]
  have hRF : ∀ u : unitInterval, Lib.N5_2.rawOf F u = F u := Lib.N1_2.ofFun_spec hF
  have hL : 0 < Curve.clock (Lib.N5_2.rawOf F) 1 := by
    refine Lib.N15_1.clock_pos_of fun h => h01 ?_
    have h0 := hRF 0
    have h1 := hRF 1
    rw [h] at h0
    have := h0.symm.trans h1
    rwa [show ((0 : unitInterval) : ℝ) = 0 from rfl, show ((1 : unitInterval) : ℝ) = 1 from rfl,
      hF01.1, hF01.2] at this
  have hLc : 0 < Lib.N1_1.Lc c := by
    rcases (Lib.N1_1.Lc_nonneg c).lt_or_eq with h | h
    · exact h
    exfalso
    have hcon : ∀ t ∈ unitInterval, c.run t = c.rep 0 := by
      intro t ht
      rw [Lib.N1_2.run_eq_rep c ⟨t, ht⟩]
      exact Lib.CurveRepMeasurable.const_of_cs (Lib.CurveRepMeasurable.rep_mem c) h.symm _
    exact h01 ((hcon a ⟨ha, by linarith⟩).trans (hcon b ⟨by linarith, hb⟩).symm)
  have hrun : ∀ u : unitInterval, (c.part a b).run (Lib.N4_3Rep.Phi (Lib.N5_2.rawOf F) u) = F u := by
    intro u
    rw [hpart]
    exact Lib.N5_2.run_Phi hF hL u
  have hFinj : ∀ u v : unitInterval, u ≤ v → F u = F v → u = v := by
    intro u v huv h
    have hP := hs (Lib.N4_3Rep.Phi (Lib.N5_2.rawOf F) u).2 (Lib.N4_3Rep.Phi (Lib.N5_2.rawOf F) v).2
      (by rw [hrun, hrun, h])
    have hconst : ∀ t : unitInterval, u ≤ t → t ≤ v → F t = F u := by
      intro t h1 h2
      have := Lib.N1_1.const_of_Phi_eq hL huv (Subtype.ext hP) (t := t) ⟨h1, h2⟩
      rwa [hRF, hRF] at this
    by_contra hne
    have huv' : (u : ℝ) < v := lt_of_le_of_ne huv (fun e => hne (Subtype.ext e))
    have hmem : ∀ w : unitInterval, a + (b - a) * (w : ℝ) ∈ unitInterval := fun w =>
      ⟨by nlinarith [w.2.1], by nlinarith [w.2.2]⟩
    obtain ⟨t, h1, h2, h3⟩ := Lib.N1_1.rep_ne_on_interval c hLc (a := ⟨_, hmem u⟩) (b := ⟨_, hmem v⟩)
      (show a + (b - a) * (u : ℝ) < a + (b - a) * (v : ℝ) by nlinarith)
    apply h3
    have h1' : a + (b - a) * (u : ℝ) ≤ t := h1
    have h2' : (t : ℝ) ≤ a + (b - a) * (v : ℝ) := h2
    have hba : (0 : ℝ) < b - a := sub_pos.2 hab
    set w : ℝ := ((t : ℝ) - a) / (b - a) with hw
    have htw : a + (b - a) * w = t := by rw [hw]; field_simp; ring
    have huw : (u : ℝ) ≤ w := by rw [hw, le_div_iff₀ hba]; nlinarith
    have hwv : w ≤ v := by rw [hw, div_le_iff₀ hba]; nlinarith
    have := hconst ⟨w, u.2.1.trans huw, hwv.trans v.2.2⟩ huw hwv
    simp only [hFd] at this
    rw [htw] at this
    rw [← Lib.N1_2.run_eq_rep c t, ← Lib.N1_2.run_eq_rep c ⟨_, hmem u⟩]
    exact this
  have hFI : InjOn F unitInterval := by
    intro u hu v hv h
    rcases le_total u v with huv | huv
    · exact congrArg Subtype.val (hFinj ⟨u, hu⟩ ⟨v, hv⟩ huv h)
    · exact congrArg Subtype.val (hFinj ⟨v, hv⟩ ⟨u, hu⟩ huv h.symm).symm
  have hba : (0 : ℝ) < b - a := sub_pos.2 hab
  have hinv : ∀ t ∈ Icc a b, (t - a) / (b - a) ∈ unitInterval ∧ F ((t - a) / (b - a)) = c.run t := by
    intro t ht
    refine ⟨⟨div_nonneg (by linarith [ht.1]) hba.le, (div_le_one hba).2 (by linarith [ht.2])⟩, ?_⟩
    simp only [hFd]
    congr 1
    field_simp
    ring
  constructor
  · intro s hs' t ht h
    have := hFI (hinv s hs').1 (hinv t ht).1 (by rw [(hinv s hs').2, (hinv t ht).2, h])
    have := (div_left_inj' hba.ne').1 this
    linarith
  · rintro _ ⟨t, ht, rfl⟩
    obtain ⟨hu, hue⟩ := hinv t (Ioo_subset_Icc_self ht)
    set u : unitInterval := ⟨_, hu⟩ with hud
    have hu0 : (0 : ℝ) < (u : ℝ) := div_pos (by linarith [ht.1]) hba
    have hu1 : (u : ℝ) < 1 := (div_lt_one hba).2 (by linarith [ht.2])
    set τ := Lib.N4_3Rep.Phi (Lib.N5_2.rawOf F) u with hτ
    have hτe : (c.part a b).run τ = c.run t := (hrun u).trans hue
    refine ⟨τ, ⟨lt_of_le_of_ne τ.2.1 ?_, lt_of_le_of_ne τ.2.2 ?_⟩, hτe⟩
    · intro h
      have h' : (c.part a b).run τ = F 0 := by
        rw [← h]
        have := hrun 0
        rwa [Lib.N4_3Rep.Phi_zero _ hL] at this
      have := hFI hu (show (0 : ℝ) ∈ unitInterval from ⟨le_rfl, zero_le_one⟩)
        (show F u = F 0 from (hrun u).symm.trans h')
      exact hu0.ne' this
    · intro h
      have h' : (c.part a b).run τ = F 1 := by
        rw [h]
        have := hrun 1
        rwa [Lib.N4_3Rep.Phi_one _ hL] at this
      have := hFI hu (show (1 : ℝ) ∈ unitInterval from ⟨zero_le_one, le_rfl⟩)
        (show F u = F 1 from (hrun u).symm.trans h')
      exact hu1.ne this

/-- A point visited once: it is the first time. -/
lemma firstTime_of_visits {c : Curve} {p : Sph} (h : c.visits p = 1) {t : ℝ} (ht : t ∈ unitInterval)
    (he : c.run t = p) : c.firstTime {p} = t := by
  obtain ⟨r, hr⟩ := Set.encard_eq_one.1 h
  have htr : t = r := by
    have : t ∈ c.times p := ⟨ht, he⟩
    rwa [hr] at this
  have hset : {s ∈ unitInterval | c.run s ∈ ({p} : Set Sph)} = c.times p := rfl
  unfold Curve.firstTime
  rw [hset, hr, ← htr, csInf_insert (bddBelow_singleton) (singleton_nonempty _), csInf_singleton]
  exact min_eq_right ht.2

/-- The first stub: a prefix up to a point visited once. -/
lemma stub_first {x A : Curve} (hA : A.Prefix x) (hv : x.visits A.finish = 1) :
    x.firstTime {A.finish} ∈ unitInterval ∧ x.run (x.firstTime {A.finish}) = A.finish ∧
      x.run '' Icc 0 (x.firstTime {A.finish}) = A.trace := by
  obtain ⟨τ, hτ, hτe⟩ := hA
  have hfin : x.run τ = A.finish := by rw [← hτe, Lib.N31_6.finish_part]
  rw [firstTime_of_visits hv hτ hfin]
  refine ⟨hτ, hfin, ?_⟩
  rw [← hτe, Lib.N15_1.trace_part x le_rfl hτ.1 hτ.2]

/-- The last stub, read on the reversed path. -/
lemma stub_last {x D : Curve} (hD : D.rev.Prefix x.rev) (hv : x.visits D.start = 1) :
    x.firstTime {D.start} ∈ unitInterval ∧ x.run (x.firstTime {D.start}) = D.start ∧
      x.run '' Icc (x.firstTime {D.start}) 1 ⊆ D.trace := by
  obtain ⟨τ, hτ, hτe⟩ := hD
  set y := x.rev with hy
  have hstart : y.run τ = D.start := by
    have h1 : D.rev.finish = D.start := by
      change (D.part 1 0).finish = D.run 0
      rw [Lib.N31_6.finish_part]
    rw [← h1, ← hτe, Lib.N31_6.finish_part]
  have htr : y.run '' Icc 0 τ = D.trace := by
    rw [← Lib.N15_1.trace_part y le_rfl hτ.1 hτ.2, hτe, Lib.N14_1.trace_rev_eq]
  set p := Lib.N17_2Rev.revRaw y.rep with hp
  have hxp : Curve.ofRaw p = x := by
    rw [hp, ← Lib.N17_2Rev.rev_eq, hy, Lib.N14_1.rev_rev_curve]
  have hnc : ¬ x.trace.Subsingleton := by
    intro h
    have hsub : unitInterval ⊆ x.times D.start := by
      intro t ht
      obtain ⟨r, hr⟩ := Set.encard_eq_one.1 hv
      have hr' : r ∈ x.times D.start := by rw [hr]; rfl
      exact ⟨ht, (h ⟨t, ht, rfl⟩ ⟨r, hr'.1, rfl⟩).trans hr'.2⟩
    obtain ⟨r, hr⟩ := Set.encard_eq_one.1 hv
    have h0 := hsub (show (0 : ℝ) ∈ unitInterval from ⟨le_rfl, zero_le_one⟩)
    have h1 := hsub (show (1 : ℝ) ∈ unitInterval from ⟨zero_le_one, le_rfl⟩)
    rw [hr] at h0 h1
    exact zero_ne_one (h0.trans h1.symm : (0 : ℝ) = 1)
  have hL : 0 < Curve.clock p 1 := Lib.N4_6Lifted.clock_pos_of_nonsingleton (hxp ▸ hnc)
  have hrun : ∀ u : unitInterval, x.run (Lib.N4_3Rep.Phi p u) = y.run (1 - (u : ℝ)) := by
    intro u
    have h1 : x.run (Lib.N4_3Rep.Phi p u) = p u := by
      rw [← hxp, Lib.N1_2.run_eq_rep]
      exact Lib.N1_1.rep_ofRaw_Phi hL u
    rw [h1, hp, Lib.N17_2Rev.revRaw_apply]
    exact (Lib.N1_2.run_eq_rep y (unitInterval.symm u)).symm
  set u : unitInterval := unitInterval.symm ⟨τ, hτ⟩ with hu
  have huv : (u : ℝ) = 1 - τ := rfl
  have hr : x.run (Lib.N4_3Rep.Phi p u) = D.start := by
    rw [hrun, huv, sub_sub_cancel, hstart]
  rw [firstTime_of_visits hv (Lib.N4_3Rep.Phi p u).2 hr]
  refine ⟨(Lib.N4_3Rep.Phi p u).2, hr, ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  have hsur : (⟨s, (Lib.N4_3Rep.Phi p u).2.1.trans hs.1, hs.2⟩ : unitInterval) ∈
      Lib.N4_3Rep.Phi p '' Icc u 1 := by
    refine intermediate_value_Icc unitInterval.le_one' (Lib.N4_3Rep.Phi_continuous p).continuousOn ⟨hs.1, ?_⟩
    rw [Lib.N4_3Rep.Phi_one p hL]
    exact unitInterval.le_one'
  obtain ⟨v, hv', hve⟩ := hsur
  have hsv : (Lib.N4_3Rep.Phi p v : ℝ) = s := congrArg Subtype.val hve
  rw [← hsv, hrun, ← htr]
  refine ⟨_, ⟨by linarith [v.2.2], ?_⟩, rfl⟩
  have : (u : ℝ) ≤ v := hv'.1
  linarith

lemma part_eq_ofRaw (c : Curve) (a b : ℝ) : ∃ g : RawCurve, c.part a b = Curve.ofRaw g ∧
    ∀ u : unitInterval, g u = c.run (a + (b - a) * u) := by
  have h : Continuous (fun s : unitInterval => c.run (a + (b - a) * s)) :=
    (Lib.N17_2Window.continuous_run c).comp (by fun_prop)
  exact ⟨⟨_, h⟩, Lib.N1_2.ofFun_eq_ofRaw fun _ => rfl, fun _ => rfl⟩

lemma finish_part' (c : Curve) (a b : ℝ) : (c.part a b).finish = c.run b := by
  obtain ⟨g, hg, hv⟩ := part_eq_ofRaw c a b
  rw [hg, Lib.N4_3Rep.finish_ofRaw, hv]
  simp

lemma start_part' (c : Curve) (a b : ℝ) : (c.part a b).start = c.run a := by
  obtain ⟨g, hg, hv⟩ := part_eq_ofRaw c a b
  rw [hg, Lib.N4_3Rep.start_ofRaw, hv]
  simp

/-! ### Passages: the form of the event that the pair support reaches -/

/-- The deterministic step. Each path `j` leaves `K` after `lo`, enters `L` at `hi`, is injective there off `K` and `L`, lies there in
`W j ∪ K ∪ L`, and has left `K` for good before it first meets `L` (the times `a < b`). -/
theorem goodTimes_of_passage (x : DirectedPair) (K L : Set Sph) (W : Bool → Set Sph) (hKL : Disjoint K L)
    (hW : Disjoint (W false) (W true))
    (h : ∀ j, ∃ lo a b hi : ℝ, 0 ≤ lo ∧ lo ≤ a ∧ a < b ∧ b ≤ hi ∧ hi ≤ 1 ∧
      (pr x j).run '' Icc 0 lo ⊆ K ∧ (pr x j).run '' Icc hi 1 ⊆ L ∧ (∀ s ∈ Icc lo hi, ∀ t ∈ Icc lo hi, (pr x j).run s = (pr x j).run t → (pr x j).run s ∉ K →
        (pr x j).run s ∉ L → s = t) ∧
      (pr x j).run '' Ioo lo hi ⊆ W j ∪ K ∪ L ∧ Disjoint ((pr x j).run '' Icc a hi) K ∧
      Disjoint ((pr x j).run '' Icc lo b) L) :
    ∃ I, goodTimes x I := by
  choose lo a b hi h0 hla hab hbh h1 hK hL hinj hin haK hbL using h
  have hUK : ∀ j, ∀ u ∈ Ioo (a j) (b j), (pr x j).run u ∉ K := fun j u hu =>
    Set.disjoint_left.1 (haK j) ⟨u, ⟨hu.1.le, hu.2.le.trans (hbh j)⟩, rfl⟩
  have hUL : ∀ j, ∀ u ∈ Ioo (a j) (b j), (pr x j).run u ∉ L := fun j u hu =>
    Set.disjoint_left.1 (hbL j) ⟨u, ⟨(hla j).trans hu.1.le, hu.2.le⟩, rfl⟩
  have hsub : ∀ j, Ioo (a j) (b j) ⊆ Ioo (lo j) (hi j) := fun j => Ioo_subset_Ioo (hla j) (hbh j)
  have hUW : ∀ j, ∀ u ∈ Ioo (a j) (b j), (pr x j).run u ∈ W j := fun j u hu => by
    rcases hin j ⟨u, hsub j hu, rfl⟩ with (h | h) | h
    exacts [h, absurd h (hUK j u hu), absurd h (hUL j u hu)]
  have hWd : ∀ i j : Bool, i ≠ j → ∀ y ∈ W i, y ∉ W j := by
    intro i j hij y hi' hj'
    cases i <;> cases j
    exacts [hij rfl, Set.disjoint_left.1 hW hi' hj', Set.disjoint_left.1 hW hj' hi', hij rfl]
  refine goodTimes_of_window x a b (fun j => (pr x j).run '' Ioo (a j) (b j))
    (fun j => ⟨(h0 j).trans (hla j), hab j, (hbh j).trans (h1 j)⟩) ?_ (fun j => mapsTo_image _ _)
    (fun i j t ht hti => ?_)
    (fun j s hs t ht he => hinj j s ⟨(hla j).trans hs.1.le, hs.2.le.trans (hbh j)⟩ t
      ⟨(hla j).trans ht.1.le, ht.2.le.trans (hbh j)⟩ he (hUK j s hs) (hUL j s hs))
    (fun i j => ?_)
  · exact Set.disjoint_left.2 fun y ⟨u, hu, hue⟩ ⟨v, hv, hve⟩ =>
      hWd false true (by decide) y (hue ▸ hUW false u hu) (hve ▸ hUW true v hv)
  · rintro ⟨u, hu, hue⟩
    have hyK : (pr x i).run t ∉ K := hue ▸ hUK j u hu
    have hyL : (pr x i).run t ∉ L := hue ▸ hUL j u hu
    have htlo : lo i < t := not_le.1 fun h => hyK (hK i ⟨t, ⟨ht.1, h⟩, rfl⟩)
    have hthi : t < hi i := not_le.1 fun h => hyL (hL i ⟨t, ⟨h, ht.2⟩, rfl⟩)
    by_cases hij : i = j
    · subst hij
      have := hinj i u ⟨(hsub i hu).1.le, (hsub i hu).2.le⟩ t ⟨htlo.le, hthi.le⟩ hue (hUK i u hu) (hUL i u hu)
      exact hti (this ▸ hu)
    · rcases hin i ⟨t, ⟨htlo, hthi⟩, rfl⟩ with (h | h) | h
      exacts [hWd i j hij _ h (hue ▸ hUW j u hu), hyK h, hyL h]
  · rw [Set.disjoint_left]
    rintro y ⟨t, ht, rfl⟩ ⟨u, hu, hue⟩
    have hu1 : u ∈ Icc (0 : ℝ) 1 := ⟨(h0 j).trans ((hla j).trans ((hab j).le.trans hu.1)), hu.2⟩
    by_cases htlo : t ≤ lo i
    · have hyK : (pr x i).run t ∈ K := hK i ⟨t, ⟨ht.1, htlo⟩, rfl⟩
      by_cases huhi : hi j ≤ u
      · exact Set.disjoint_left.1 hKL hyK (hue ▸ hL j ⟨u, ⟨huhi, hu1.2⟩, rfl⟩)
      · exact Set.disjoint_left.1 (haK j)
          ⟨u, ⟨(hab j).le.trans hu.1, (not_le.1 huhi).le⟩, rfl⟩ (hue ▸ hyK)
    have htlo' : lo i < t := not_le.1 htlo
    have hyL : (pr x i).run t ∉ L :=
      Set.disjoint_left.1 (hbL i) ⟨t, ⟨htlo'.le, ht.2.trans (hab i).le⟩, rfl⟩
    by_cases huhi : hi j ≤ u
    · exact hyL (hue ▸ hL j ⟨u, ⟨huhi, hu1.2⟩, rfl⟩)
    have huhi' : u < hi j := not_le.1 huhi
    have hthi : t < hi i := ht.2.trans_lt ((hab i).trans_le (hbh i))
    have hulo : lo j < u := (hla j).trans_lt ((hab j).trans_le hu.1)
    have hyK : (pr x i).run t ∉ K :=
      hue ▸ Set.disjoint_left.1 (haK j) ⟨u, ⟨(hab j).le.trans hu.1, huhi'.le⟩, rfl⟩
    by_cases hij : i = j
    · subst hij
      have := hinj i t ⟨htlo'.le, hthi.le⟩ u ⟨hulo.le, huhi'.le⟩ hue.symm hyK hyL
      exact absurd (this ▸ hu.1) (not_le.2 (ht.2.trans_lt (hab i)))
    have h1' : (pr x i).run t ∈ W i := by
      rcases hin i ⟨t, ⟨htlo', hthi⟩, rfl⟩ with (h | h) | h
      exacts [h, absurd h hyK, absurd h hyL]
    have h2' : (pr x i).run t ∈ W j := by
      rcases hin j ⟨u, ⟨hulo, huhi'⟩, hue⟩ with (h | h) | h
      exacts [h, absurd h hyK, absurd h hyL]
    exact hWd i j hij _ h1' h2'

/-- The event of one pair of paths that the supplier has to reach. `A, D` are the retained stubs of the first path, `B, C`
the two ribbons of `ribbonPair`. First path: its middle is simple and in `B.outer` (reference `B.reference p.q .bare`).
Second path: its exterior part (from the LAST visit of the entry) is confined, so in `C.outer` or on the stubs, and is injective
off the two fills (it need not be simple: from two sides it may meet one point of a stub);
its pockets lie in the two fills (the cell `V` of 77.4, tasks/77.4/POCKETS.md); and the exterior part has left the inner
fill for good before it first meets the outer fill. -/
def ribbonEvent (x : DirectedPair) : Prop :=
  ∃ (A D : Curve) (B C : Ribbon),
    Disjoint (innerFill A) (outerFill D) ∧
    (A.Prefix x.1 ∧ D.rev.Prefix x.1.rev ∧ x.1.visits A.finish = 1 ∧ x.1.visits D.start = 1) ∧
    (B.entry = A.finish ∧ B.exit = D.start) ∧
    (Disjoint B.outer C.outer ∧ Disjoint (B.outer ∪ C.outer) (A.trace ∪ D.trace)) ∧
    ((x.1.between B.entry B.exit).Simple ∧ (x.1.between B.entry B.exit).openTrace ⊆ B.outer) ∧
    ((∀ s ∈ Icc (lastTime x.2 C.entry) (x.2.firstTime {C.exit}),
        ∀ t ∈ Icc (lastTime x.2 C.entry) (x.2.firstTime {C.exit}),
          x.2.run s = x.2.run t → x.2.run s ∉ innerFill A → x.2.run s ∉ outerFill D → s = t) ∧
      (outerPart x.2 C.entry C.exit).openTrace ⊆ C.outer ∪ A.trace ∪ D.trace ∧
      (outerPart x.2 C.entry C.exit).start = C.entry ∧ (outerPart x.2 C.entry C.exit).finish = C.exit) ∧
    ((x.2.part 0 (lastTime x.2 C.entry)).trace ⊆ innerFill A ∧
      (x.2.part (x.2.firstTime {C.exit}) 1).trace ⊆ outerFill D) ∧
    ∃ a b : ℝ, lastTime x.2 C.entry ≤ a ∧ a < b ∧ b ≤ x.2.firstTime {C.exit} ∧
      Disjoint (x.2.run '' Icc a (x.2.firstTime {C.exit})) (innerFill A) ∧
      Disjoint (x.2.run '' Icc (lastTime x.2 C.entry) b) (outerFill D)

theorem goodTimes_of_ribbonEvent (x : DirectedPair) (h : ribbonEvent x) : ∃ I, goodTimes x I := by
  obtain ⟨A, D, B, C, hdis, ⟨hA, hD, hvA, hvD⟩, ⟨hBe, hBx⟩, ⟨hBC, hR⟩, ⟨hMs, hM⟩,
    ⟨hNi, hN, hNs, hNf⟩, ⟨hp1, hp2⟩, a, b, hla, hab, hbh, haK, hbL⟩ := h
  have hAc : IsClosed A.trace := (Lib.N37_3.isCompact_trace A).isClosed
  have hDc : IsClosed D.trace := (Lib.N37_3.isCompact_trace D).isClosed
  obtain ⟨ht1, he1, htrA⟩ := stub_first hA hvA
  obtain ⟨ht2, he2, htrD⟩ := stub_last hD hvD
  set t1 := x.1.firstTime {A.finish} with ht1d
  set t2 := x.1.firstTime {D.start} with ht2d
  have hbet : x.1.between B.entry B.exit = x.1.part t1 t2 := by
    rw [Curve.between, hBe, hBx]
  set lo := lastTime x.2 C.entry with hlod
  set hi := x.2.firstTime {C.exit} with hhid
  have hout : outerPart x.2 C.entry C.exit = x.2.part lo hi := rfl
  have hlo : lo ∈ unitInterval :=
    ⟨Real.sSup_nonneg fun t ht => ht.1.1, Real.sSup_le (fun t ht => ht.1.2) zero_le_one⟩
  have hhi : hi ∈ unitInterval := by
    have hmem : ∀ t ∈ insert (1 : ℝ) {s ∈ unitInterval | x.2.run s ∈ ({C.exit} : Set Sph)},
        t ∈ unitInterval := by
      rintro t (rfl | ht)
      exacts [⟨zero_le_one, le_rfl⟩, ht.1]
    exact ⟨le_csInf (insert_nonempty _ _) fun t ht => (hmem t ht).1,
      csInf_le ⟨0, fun t ht => (hmem t ht).1⟩ (mem_insert _ _)⟩
  have hlohi : lo < hi := hla.trans_lt (hab.trans_le hbh)
  have htr1 : x.2.run '' Icc 0 lo ⊆ innerFill A := by
    rwa [← Lib.N15_1.trace_part x.2 le_rfl hlo.1 hlo.2]
  have htr2 : x.2.run '' Icc hi 1 ⊆ outerFill D := by
    rwa [← Lib.N15_1.trace_part x.2 hhi.1 hhi.2 le_rfl]
  have hAK : A.trace ⊆ innerFill A := fun q hq => not_mem_fill_of_mem hq
  have hDL : D.trace ⊆ outerFill D := fun q hq => not_mem_fill_of_mem hq
  have hAfin : A.finish ∈ innerFill A := hAK ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  have hDst : D.start ∈ outerFill D := hDL ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have ht12 : t1 < t2 := by
    by_contra h
    have : x.1.run t2 ∈ A.trace := htrA ▸ ⟨t2, ⟨ht2.1, not_lt.1 h⟩, rfl⟩
    rw [he2] at this
    exact Set.disjoint_left.1 hdis (hAK this) hDst
  have hw1 := window_of_simple_part ht1.1 ht12 ht2.2 (hbet ▸ hMs)
  have hS1 : x.1.run '' Ioo t1 t2 ⊆ B.outer := hw1.2.trans (hbet ▸ hM)
  have hS2 : x.2.run '' Ioo lo hi ⊆ C.outer ∪ innerFill A ∪ outerFill D := by
    have hE : C.entry ∈ innerFill A := by
      rw [← hNs, hout, start_part']
      exact htr1 ⟨lo, ⟨hlo.1, le_rfl⟩, rfl⟩
    have hX : C.exit ∈ outerFill D := by
      rw [← hNf, hout, finish_part']
      exact htr2 ⟨hi, ⟨le_rfl, hhi.2⟩, rfl⟩
    intro y hy
    have hy' : y ∈ (x.2.part lo hi).trace := by
      rw [Lib.N15_1.trace_part x.2 hlo.1 hlohi.le hhi.2]
      exact image_mono Ioo_subset_Icc_self hy
    obtain ⟨v, hv, rfl⟩ := hy'
    by_cases h0 : v = 0
    · have : (x.2.part lo hi).run v = C.entry := by rw [h0, ← hNs]; rfl
      exact Or.inl (Or.inr (this ▸ hE))
    by_cases h1 : v = 1
    · have : (x.2.part lo hi).run v = C.exit := by rw [h1, ← hNf]; rfl
      exact Or.inr (this ▸ hX)
    have : (x.2.part lo hi).run v ∈ (outerPart x.2 C.entry C.exit).openTrace :=
      hout ▸ ⟨v, ⟨lt_of_le_of_ne hv.1 (Ne.symm h0), lt_of_le_of_ne hv.2 h1⟩, rfl⟩
    rcases hN this with (h | h) | h
    exacts [Or.inl (Or.inl h), Or.inl (Or.inr (hAK h)), Or.inr (hDL h)]
  -- the middle of the first path misses the two fills
  have hsub : Icc t1 t2 ⊆ unitInterval := Icc_subset_Icc ht1.1 ht2.2
  have hcont := (Lib.N1_2.continuousOn_run x.1).mono hsub
  have hS : IsPreconnected (x.1.run '' Ioo t1 t2) :=
    isPreconnected_Ioo.image _ (hcont.mono Ioo_subset_Icc_self)
  have hcl : ∀ t ∈ Icc t1 t2, x.1.run t ∈ closure (x.1.run '' Ioo t1 t2) := by
    intro t ht
    rw [← closure_Ioo ht12.ne] at ht hcont
    exact hcont.image_closure ⟨t, ht, rfl⟩
  have hSR : Disjoint (x.1.run '' Ioo t1 t2) (A.trace ∪ D.trace) :=
    hR.mono_left (hS1.trans subset_union_left)
  have hfK : Disjoint (x.1.run '' Ioo t1 t2) (innerFill A) := by
    refine disjoint_fill hAc hS (hSR.mono_right subset_union_left) (hcl t2 ⟨ht12.le, le_rfl⟩) ?_
    by_contra h
    exact Set.disjoint_left.1 hdis (show x.1.run t2 ∈ innerFill A from h) (he2 ▸ hDst)
  have hfL : Disjoint (x.1.run '' Ioo t1 t2) (outerFill D) := by
    refine disjoint_fill hDc hS (hSR.mono_right subset_union_right) (hcl t1 ⟨le_rfl, ht12.le⟩) ?_
    by_contra h
    exact Set.disjoint_left.1 hdis (he1 ▸ hAfin) (show x.1.run t1 ∈ outerFill D from h)
  have hin1 : x.1.run '' Icc 0 t1 ⊆ innerFill A := htrA ▸ hAK
  have hin2 : x.1.run '' Icc t2 1 ⊆ outerFill D := htrD.trans hDL
  refine goodTimes_of_passage x (innerFill A) (outerFill D) (fun j => if j then C.outer else B.outer) hdis hBC
    fun j => ?_
  cases j
  · have h13 : t1 < t1 + (t2 - t1) / 3 := by linarith
    have h23 : t1 + 2 * (t2 - t1) / 3 < t2 := by linarith
    refine ⟨t1, t1 + (t2 - t1) / 3, t1 + 2 * (t2 - t1) / 3, t2, ht1.1, h13.le, by linarith, h23.le, ht2.2,
      hin1, hin2, fun s hs t ht he _ _ => hw1.1 hs ht he, hS1.trans (subset_union_left.trans subset_union_left), ?_, ?_⟩
    · rw [Set.disjoint_left]
      rintro _ ⟨t, ht, rfl⟩ hK
      rcases ht.2.lt_or_eq with h | h
      · exact Set.disjoint_left.1 hfK ⟨t, ⟨h13.trans_le ht.1, h⟩, rfl⟩ hK
      · exact Set.disjoint_left.1 hdis hK (h ▸ he2 ▸ hDst)
    · rw [Set.disjoint_left]
      rintro _ ⟨t, ht, rfl⟩ hL
      rcases ht.1.lt_or_eq with h | h
      · exact Set.disjoint_left.1 hfL ⟨t, ⟨h, ht.2.trans_lt h23⟩, rfl⟩ hL
      · exact Set.disjoint_left.1 hdis (h ▸ he1 ▸ hAfin) hL
  · exact ⟨lo, a, b, hi, hlo.1, hla, hab, hbh, hhi.2, htr1, htr2, hNi, hS2, haK, hbL⟩

/-- **The named hypothesis behind `good_times_pos`**: the retained data of positive mass are reached by the ribbon event.
Supplier: the pair support of 77.5 for the law of the two paths given the retained stubs (tasks/77.5, group L), with the
cell `V` of 77.4 for the pockets; positivity of the cell at a realised path is `near_second_stubs`
(Lib/N77_4First.lean l.261, branch ig-q-774); simplicity is that of the two references. -/
def RibbonSupply (p : PairParameters) (P : Measure DirectedPair) (u : ℝ) : Prop :=
  ∃ N : ℕ, ∀ s t : ℚ, s ≤ -(N : ℚ) → t ≤ -(N : ℚ) →
    ∀ B : Set (Curve × Curve × ℤ), MeasurableSet B →
      0 < (P.restrict {x | singleEnds x.1 (u + s) (u + t)}).map (fun x => retainedPair x.1 (u + s) (u + t)) B →
      0 < P.restrict {x | singleEnds x.1 (u + s) (u + t)}
        ((fun x => retainedPair x.1 (u + s) (u + t)) ⁻¹' B ∩ {x | ribbonEvent x})

/-- `good_times_pos` from the supply. -/
theorem good_times_of_supply (p : PairParameters) (P : Measure DirectedPair) (u : ℝ) (h : RibbonSupply p P u) :
    ∃ N : ℕ, ∀ s t : ℚ, s ≤ -(N : ℚ) → t ≤ -(N : ℚ) →
      ∀ B : Set (Curve × Curve × ℤ), MeasurableSet B →
        0 < (P.restrict {x | singleEnds x.1 (u + s) (u + t)}).map (fun x => retainedPair x.1 (u + s) (u + t)) B →
        0 < P.restrict {x | singleEnds x.1 (u + s) (u + t)}
          ((fun x => retainedPair x.1 (u + s) (u + t)) ⁻¹' B ∩ {x | ∃ I, goodTimes x I}) := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N, fun s t hs ht B hB hpos => (hN s t hs ht B hB hpos).trans_le (measure_mono ?_)⟩
  exact inter_subset_inter_right _ fun x hx => goodTimes_of_ribbonEvent x hx

#print axioms goodTimes_of_passage
#print axioms good_times_of_supply

end IGBlueprint.E3


end
end

/-! ### from rb/Lift.lean -/
section
/-!
# Injectivity of the two paths read from their logarithmic lifts

The paths need not be simple. `inj_window`: a window of a lifted path which stays in one disk missing `0` and `∞` is
injective. `inj_gap`: of two ordered lifts, the second path is injective off the trace of the first one.
-/


set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3
open IGBlueprint IGBlueprint.Lib

/-- A curve which lifts to a log line runs along it under a monotone clock. -/
lemma lift_run {c : Passage} {A : Curve} (h : c.lifts A) : ∃ ψ : ℝ → ℝ,
    (∀ τ ∈ Ioo (0 : ℝ) 1, ∃ u ∈ Ioo (0 : ℝ) 1, ψ u = τ) ∧ MonotoneOn ψ (Icc 0 1) ∧
    MapsTo ψ (Ioo 0 1) (Ioo 0 1) ∧
    (∀ u ∈ Ioo (0 : ℝ) 1, A.run (ψ u) = pt (Complex.exp (c.pos (N29_5.logit u)))) ∧
    A.run 0 = pt 0 ∧ A.run 1 = pole := by
  have e : A = Curve.ofFun (N77_4.proj c.pos) := h.2.symm.trans (N77_4.map_expPacked h.1)
  obtain ⟨ψ, hψ, hinj, hrun⟩ := N77_4.run_proj h.1 e
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h0 : ψ 0 = 0 := by
    obtain ⟨u, hu, hue⟩ := hψ.surj i0
    exact le_antisymm ((hψ.mono i0 hu hu.1).trans hue.le) (hψ.maps i0).1
  have h1 : ψ 1 = 1 := by
    obtain ⟨u, hu, hue⟩ := hψ.surj i1
    exact le_antisymm (hψ.maps i1).2 (hue.symm.le.trans (hψ.mono hu i1 hu.2))
  refine ⟨ψ, fun τ hτ => ?_, hψ.mono, fun u hu => ?_, fun u hu => ?_, ?_, ?_⟩
  · obtain ⟨u, hu, hue⟩ := hψ.surj (Ioo_subset_Icc_self hτ)
    refine ⟨u, ⟨lt_of_le_of_ne hu.1 ?_, lt_of_le_of_ne hu.2 ?_⟩, hue⟩
    · rintro rfl
      rw [h0] at hue
      exact hτ.1.ne hue
    · rintro rfl
      rw [h1] at hue
      exact hτ.2.ne' hue
  · have hm := hψ.maps (Ioo_subset_Icc_self hu)
    refine ⟨lt_of_le_of_ne hm.1 fun hc => ?_, lt_of_le_of_ne hm.2 fun hc => ?_⟩
    · exact hu.1.ne' (hinj (Ioo_subset_Icc_self hu) i0 (by rw [h0, ← hc]))
    · exact hu.2.ne (hinj (Ioo_subset_Icc_self hu) i1 (by rw [h1, hc]))
  · rw [hrun u (Ioo_subset_Icc_self hu), N77_4.proj_mem c.pos hu]
  · have := hrun 0 i0
    rwa [h0, N77_4.proj_zero] at this
  · have := hrun 1 i1
    rwa [h1, N77_4.proj_one] at this

/-- A path in a disk which misses `0` and `∞` and returns to the same point has the same logarithm there. -/
lemma exp_loop {f : SphereMap} {V : Region} (hf : IsUniformization f half V) (h0 : pt 0 ∉ V) (h1 : pole ∉ V)
    (z : ℝ → ℂ) {a b : ℝ} (hab : a ≤ b) (hz : ContinuousOn z (Icc a b))
    (hV : ∀ v ∈ Icc a b, pt (Complex.exp (z v)) ∈ V) (he : Complex.exp (z a) = Complex.exp (z b)) :
    z a = z b := by
  obtain ⟨-, -, hbij, -, hd⟩ := hf
  set g : ℂ → ℂ := fun w => value (f (pt w)) with hg
  have hH : IsOpen QuantumZipper.H := QuantumZipper.isOpen_H
  have hconv : Convex ℝ QuantumZipper.H := convex_halfSpace_gt (f := fun z : ℂ => z.im) Complex.imLm.isLinear 0
  have hI : Complex.I ∈ QuantumZipper.H := show 0 < Complex.I.im by simp
  have h2I : 2 * Complex.I ∈ QuantumZipper.H := show 0 < (2 * Complex.I).im by simp
  have hhalf : ∀ w ∈ QuantumZipper.H, pt w ∈ half := fun w hw => ⟨w, hw, rfl⟩
  have hfg : ∀ w ∈ QuantumZipper.H, f (pt w) = pt (g w) := by
    intro w hw
    have hne : f (pt w) ≠ pole := fun h => h1 (h ▸ hbij.mapsTo (hhalf w hw))
    obtain ⟨y, hy⟩ := OnePoint.ne_infty_iff_exists.1 hne
    show _ = pt (value (f (pt w)))
    rw [← hy]
    rfl
  have hg0 : ∀ w ∈ QuantumZipper.H, g w ≠ 0 := by
    intro w hw h
    exact h0 (h ▸ hfg w hw ▸ hbij.mapsTo (hhalf w hw))
  have hdiff : DifferentiableOn ℂ g QuantumZipper.H := fun w hw =>
    (hd w (hhalf w hw) fun h => h1 (h ▸ hbij.mapsTo (hhalf w hw))).differentiableWithinAt
  have hginj : InjOn g QuantumZipper.H := by
    intro w hw w' hw' h
    refine OnePoint.coe_injective (hbij.injOn (hhalf w hw) (hhalf w' hw') ?_)
    exact (hfg w hw).trans ((congrArg pt h).trans (hfg w' hw').symm)
  have hopen : ∀ s ⊆ QuantumZipper.H, IsOpen s → IsOpen (g '' s) := by
    rcases (hdiff.analyticOnNhd hH).is_constant_or_isOpen hconv.isPreconnected with ⟨c, hc⟩ | h
    · have h := hginj hI h2I ((hc _ hI).trans (hc _ h2I).symm)
      have := congrArg Complex.im h
      norm_num at this
    · exact h
  have hinv : ContinuousOn (Function.invFunOn g QuantumZipper.H) (g '' QuantumZipper.H) := by
    rw [continuousOn_iff']
    intro s hs
    refine ⟨g '' (s ∩ QuantumZipper.H), hopen _ inter_subset_right (hs.inter hH), ?_⟩
    ext y
    constructor
    · rintro ⟨hys, w, hw, rfl⟩
      rw [mem_preimage, hginj.leftInvOn_invFunOn hw] at hys
      exact ⟨⟨w, ⟨hys, hw⟩, rfl⟩, w, hw, rfl⟩
    · rintro ⟨⟨w, ⟨hws, hw⟩, rfl⟩, -⟩
      exact ⟨by rw [mem_preimage, hginj.leftInvOn_invFunOn hw]; exact hws, w, hw, rfl⟩
  have hyW : ∀ v ∈ Icc a b, Complex.exp (z v) ∈ g '' QuantumZipper.H := by
    intro v hv
    obtain ⟨p, ⟨w, hw, rfl⟩, hp⟩ := hbij.surjOn (hV v hv)
    refine ⟨w, hw, OnePoint.coe_injective ?_⟩
    exact (hfg w hw).symm.trans hp
  haveI : ContractibleSpace QuantumZipper.H := hconv.contractibleSpace ⟨_, hI⟩
  haveI : LocallyPathConnectedSpace QuantumZipper.H := hH.locallyPathConnectedSpace
  set G : C(QuantumZipper.H, {z : ℂ // z ≠ 0}) := ⟨fun w => ⟨g w.1, hg0 w.1 w.2⟩,
    (hdiff.continuousOn.comp_continuous continuous_subtype_val Subtype.prop).subtype_mk _⟩ with hG
  obtain ⟨F, ⟨-, hF⟩, -⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts G ⟨_, hI⟩
    (Complex.log (g Complex.I)) (Subtype.ext (Complex.exp_log (hg0 _ hI)))
  have hFe : ∀ w : QuantumZipper.H, Complex.exp (F w) = g w.1 := fun w =>
    congrArg Subtype.val (congrFun hF w)
  have hwH : ∀ v : Icc a b, Function.invFunOn g QuantumZipper.H (Complex.exp (z v)) ∈ QuantumZipper.H := fun v =>
    Function.invFunOn_mem (hyW v v.2)
  set L : Icc a b → ℂ := fun v => F ⟨_, hwH v⟩ with hL
  have hzc : Continuous fun v : Icc a b => z v := hz.restrict
  have hLc : Continuous L :=
    F.continuous.comp ((hinv.comp_continuous (Complex.continuous_exp.comp hzc) fun v => hyW v v.2).subtype_mk _)
  have hLe : ∀ v : Icc a b, Complex.exp (L v) = Complex.exp (z v) := fun v =>
    (hFe _).trans (Function.invFunOn_eq (hyW v v.2))
  set a' : Icc a b := ⟨a, le_rfl, hab⟩ with ha'
  set b' : Icc a b := ⟨b, hab, le_rfl⟩ with hb'
  set k : ℂ := z a - L a' with hk
  have hk1 : Complex.exp k = 1 := by
    rw [hk, Complex.exp_sub, hLe a']
    exact div_self (Complex.exp_ne_zero _)
  haveI : PreconnectedSpace (Icc a b) := Subtype.preconnectedSpace isPreconnected_Icc
  have heq := Complex.isCoveringMap_exp.eq_of_comp_eq (g₁ := fun v => L v + k) (g₂ := fun v : Icc a b => z v)
    (hLc.add continuous_const) hzc
    (by
      funext v
      refine Subtype.ext ?_
      show Complex.exp (L v + k) = Complex.exp (z v)
      rw [Complex.exp_add, hk1, mul_one, hLe])
    a' (by show L a' + (z a - L a') = z a; ring)
  have hLab : L b' = L a' := by
    refine congrArg F (Subtype.ext ?_)
    exact congrArg (Function.invFunOn g QuantumZipper.H) he.symm
  have hb := congrFun heq b'
  change L b' + (z a - L a') = z b at hb
  rw [hLab] at hb
  rw [← hb]
  ring

/-- A window of a lifted path which stays in one disk missing `0` and `∞` is injective. -/
lemma inj_window {A : Curve} {a : Passage} (h : a.lifts A) {f : SphereMap} {V : Region}
    (hf : IsUniformization f half V) (h0 : pt 0 ∉ V) (h1 : pole ∉ V) {t1 t2 : ℝ} (ht1 : 0 ≤ t1) (ht2 : t2 ≤ 1)
    (hV : ∀ t ∈ Ioo t1 t2, A.run t ∈ V) : InjOn A.run (Ioo t1 t2) := by
  obtain ⟨ψ, hsur, hmono, hmaps, hrun, -, -⟩ := lift_run h
  have key : ∀ s ∈ Ioo t1 t2, ∀ t ∈ Ioo t1 t2, s < t → A.run s ≠ A.run t := by
    intro s hs t ht hst he
    obtain ⟨us, hus, hse⟩ := hsur s ⟨ht1.trans_lt hs.1, hs.2.trans_le ht2⟩
    obtain ⟨ut, hut, hte⟩ := hsur t ⟨ht1.trans_lt ht.1, ht.2.trans_le ht2⟩
    have huu : us < ut := by
      by_contra hc
      have := hmono (Ioo_subset_Icc_self hut) (Ioo_subset_Icc_self hus) (not_lt.1 hc)
      rw [hse, hte] at this
      exact absurd hst (not_lt.2 this)
    have hsub : Icc us ut ⊆ Ioo (0 : ℝ) 1 := Icc_subset_Ioo hus.1 hut.2
    set z : ℝ → ℂ := fun v => a.pos (N29_5.logit v) with hz
    have hzc : ContinuousOn z (Icc us ut) :=
      h.1.2.1.comp_continuousOn (N29_5.continuousOn_logit.mono hsub)
    have hzV : ∀ v ∈ Icc us ut, pt (Complex.exp (z v)) ∈ V := by
      intro v hv
      rw [← hrun v (hsub hv)]
      have h1' := hmono (Ioo_subset_Icc_self hus) (Ioo_subset_Icc_self (hsub hv)) hv.1
      have h2' := hmono (Ioo_subset_Icc_self (hsub hv)) (Ioo_subset_Icc_self hut) hv.2
      rw [hse] at h1'
      rw [hte] at h2'
      exact hV _ ⟨hs.1.trans_le h1', h2'.trans_lt ht.2⟩
    have hexp : Complex.exp (z us) = Complex.exp (z ut) := by
      refine OnePoint.coe_injective ?_
      show pt (Complex.exp (z us)) = pt (Complex.exp (z ut))
      rw [← hrun us hus, ← hrun ut hut, hse, hte, he]
    have := h.1.2.2.1 (exp_loop hf h0 h1 z huu.le hzc hzV hexp)
    have := congrArg N29_5.logistic this
    rw [N29_5.logistic_logit hus, N29_5.logistic_logit hut] at this
    exact huu.ne this
  intro s hs t ht he
  rcases lt_trichotomy s t with h' | h' | h'
  · exact absurd he (key s hs t ht h')
  · exact h'
  · exact absurd he.symm (key t ht s hs h')

/-- A point of the closure of a side of a closed line which is not on the line is on that side. -/
lemma side_of_closure {K S : Set ℂ} (hK : IsClosed K) {l : Filter ℝ}
    (hS : S = {z | ∀ᶠ y : ℝ in l, z ∈ connectedComponentIn Kᶜ (y * Complex.I)}) {w : ℂ} (hw : w ∈ closure S)
    (hwK : w ∉ K) : w ∈ S := by
  have hU : IsOpen (connectedComponentIn Kᶜ w) := hK.isOpen_compl.connectedComponentIn
  obtain ⟨v, hvU, hvS⟩ := mem_closure_iff.1 hw _ hU (mem_connectedComponentIn hwK)
  rw [hS] at hvS ⊢
  filter_upwards [hvS] with y hy
  have e1 := connectedComponentIn_eq hy
  have e2 := connectedComponentIn_eq hvU
  rw [e1, ← e2]
  exact mem_connectedComponentIn hwK

lemma translate_zero (p : Passage) : p.translate 0 = p := by
  have h : deck 0 ∘ p.pos = p.pos := by
    funext x
    simp [deck]
  unfold Passage.translate
  rw [h]

/-- Of two ordered lifts the second path is injective off the trace of the first one. -/
lemma inj_gap {a b : Passage} {A B : Curve} (h : orderedLifts a b (A, B)) {s t : ℝ} (hs : s ∈ unitInterval)
    (ht : t ∈ unitInterval) (he : B.run s = B.run t) (hA : B.run s ∉ A.trace) : s = t := by
  obtain ⟨ha, hb, hi⟩ := h
  have h0 := hi 0
  simp only [translate_zero, zero_add] at h0
  obtain ⟨⟨-, -, -, hab⟩, ⟨-, -, hbc, -⟩, -, -, hlog⟩ := h0
  have hbij := hlog.2.2.2.1
  obtain ⟨ψa, -, -, hamaps, harun, ha0, ha1⟩ := lift_run ha
  obtain ⟨ψb, hbsur, -, -, hbrun, hb0, hb1⟩ := lift_run hb
  have hin : ∀ r ∈ unitInterval, B.run r = B.run s → r ∈ Ioo (0 : ℝ) 1 := by
    intro r hr hrs
    refine ⟨lt_of_le_of_ne hr.1 ?_, lt_of_le_of_ne hr.2 ?_⟩
    · rintro rfl
      exact hA ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [ha0, ← hb0, hrs]⟩
    · rintro rfl
      exact hA ⟨1, ⟨zero_le_one, le_rfl⟩, by rw [ha1, ← hb1, hrs]⟩
  obtain ⟨us, hus, hse⟩ := hbsur s (hin s hs rfl)
  obtain ⟨ut, hut, hte⟩ := hbsur t (hin t ht he.symm)
  set c := a.translate 1 with hc
  have hcpos : range c.pos = deck 1 '' range a.pos := by
    rw [← range_comp]
    rfl
  have haclosed : IsClosed (range a.pos) := by
    have hp : IsProperMap a.pos := by
      refine isProperMap_iff_tendsto_cocompact.2 ⟨ha.1.2.1, ?_⟩
      rw [cocompact_eq_atBot_atTop, tendsto_sup, ← Metric.cobounded_eq_cocompact,
        ← tendsto_norm_atTop_iff_cobounded, ← tendsto_norm_atTop_iff_cobounded]
      constructor
      · exact tendsto_atTop_mono (fun x => Complex.abs_re_le_norm _)
          (tendsto_abs_atBot_atTop.comp ha.1.2.2.2.1)
      · exact tendsto_atTop_mono (fun x => Complex.abs_re_le_norm _)
          (tendsto_abs_atTop_atTop.comp ha.1.2.2.2.2)
    exact hp.isClosedMap.isClosed_range
  have hcclosed : IsClosed (range c.pos) := by
    rw [hcpos]
    exact (Homeomorph.addRight ((fullTurn : ℂ) * ((1 : ℤ) : ℂ) * Complex.I)).isClosedMap _ haclosed
  have hdeck : ∀ x, Complex.exp (deck 1 x) = Complex.exp x := by
    intro x
    have : Complex.exp ((fullTurn : ℂ) * ((1 : ℤ) : ℂ) * Complex.I) = 1 := by
      rw [show ((fullTurn : ℂ) * ((1 : ℤ) : ℂ) * Complex.I) = 2 * π * Complex.I by
        unfold fullTurn; push_cast; ring]
      exact Complex.exp_two_pi_mul_I
    unfold deck
    rw [Complex.exp_add, this, mul_one]
  have hgap : ∀ u ∈ Ioo (0 : ℝ) 1, B.run (ψb u) = B.run s → b.pos (N29_5.logit u) ∈ a.gapRegion c := by
    intro u hu hus'
    set w := b.pos (N29_5.logit u) with hw
    have hoff : ∀ r, Complex.exp (a.pos r) ≠ Complex.exp w := by
      intro r hr
      set v := N29_5.logistic r with hv
      have hvI : v ∈ Ioo (0 : ℝ) 1 := N29_5.logistic_mem r
      refine hA ⟨ψa v, Ioo_subset_Icc_self (hamaps hvI), ?_⟩
      rw [harun v hvI, hv, N29_5.logit_logistic, hr, hw, ← hbrun u hu, hus']
    have hwa : w ∉ range a.pos := by
      rintro ⟨r, hr⟩
      exact hoff r (by rw [hr])
    have hwc : w ∉ range c.pos := by
      rw [hcpos]
      rintro ⟨_, ⟨r, rfl⟩, hr⟩
      exact hoff r (by rw [← hr, hdeck])
    exact ⟨side_of_closure haclosed rfl (hab ⟨_, rfl⟩) hwa,
      side_of_closure hcclosed rfl (hbc ⟨_, rfl⟩) hwc⟩
  have hs' : B.run (ψb us) = B.run s := by rw [hse]
  have ht' : B.run (ψb ut) = B.run s := by rw [hte, he]
  have hexp : Complex.exp (b.pos (N29_5.logit us)) = Complex.exp (b.pos (N29_5.logit ut)) := by
    refine OnePoint.coe_injective ?_
    show pt (Complex.exp (b.pos (N29_5.logit us))) = pt (Complex.exp (b.pos (N29_5.logit ut)))
    rw [← hbrun us hus, ← hbrun ut hut, hs', ht']
  have := hb.1.2.2.1 (hbij.injOn (hgap us hus hs') (hgap ut hut ht') hexp)
  have := congrArg N29_5.logistic this
  rw [N29_5.logistic_logit hus, N29_5.logistic_logit hut] at this
  rw [← hse, ← hte, this]

#print axioms inj_window
#print axioms inj_gap

end IGBlueprint.E3

end
end

/-! ### from rb/Ribbon.lean -/
section
/-!
# `ribbon_supply` (node 78.1), root

`ribbon_supply_of_parts` gives `RibbonSupply p P u` from seven named parts. Sections:

* the words of 77.5 (`keepsStubs`, `ribbonPair`, `pairSupport`), which the 78.1 files do not import;
* the parts, each a `def ... : Prop`;
* what is proved here: a path close to the model of the second ribbon leaves the inner fill for good before it meets
  the outer one; under one conditional law of the pair the ribbon event has positive probability; the retained data
  are then integrated back.
-/


set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

attribute [-instance] IGBlueprint.curveTopology

namespace IGBlueprint.E3
open IGBlueprint IGBlueprint.Lib

/-! ## The words of 77.5 -/

def sectorFull (B : Ribbon) (R : Region) : Prop :=
  IsOpen B.inner ∧ B.endFlanks ⊆ R ∧ ∃ ε > 0,
    (∀ᶠ t in 𝓝[>] (0 : ℝ), connectedComponentIn (sBall B.entry ε \ R) (B.model.run t) ⊆ B.inner) ∧
    (∀ᶠ t in 𝓝[<] (1 : ℝ), connectedComponentIn (sBall B.exit ε \ R) (B.model.run t) ⊆ B.inner)

def flankFull (B : Ribbon) (R : Region) : Prop :=
  ∀ u ∈ closure half \ half, B.chart u ∈ B.endFlanks → ∃ δ > 0, ∀ᶠ x in 𝓝[half] u,
    connectedComponentIn (sBall (B.chart u) δ \ R) (B.chart x) ⊆ B.outer

def ribbonFull (B : Ribbon) (R : Region) : Prop := endsFull B ∧ sectorFull B R ∧ flankFull B R

def keepsStubs (A D : Curve) (j : ℤ) (x : DirectedPair) : Prop :=
  A.Prefix x.1 ∧ D.rev.Prefix x.1.rev ∧ x.1.visits A.finish = 1 ∧ x.1.visits D.start = 1 ∧
    A.finish ∉ x.2.trace ∧ D.start ∉ x.2.trace ∧
    middleTurns x.1 (x.1.firstTime {A.finish}) (x.1.firstTime {D.start}) = j ∧
    orderedLifts (heldLift x.1) (relativeLift (heldLift x.1) x.2) x

def pocketPart (c : Curve) (x y : Sph) : Curve × Curve :=
  (c.part 0 (lastTime c x), c.part (c.firstTime {y}) 1)

def inStubRibbons (B C : Ribbon) (x : DirectedPair) : Prop :=
  B.confined (x.1.between B.entry B.exit) ∧ C.confined (outerPart x.2 C.entry C.exit)

def ribbonPair (B C : Ribbon) (A D : Curve) (j : ℤ) : Prop :=
  let R := A.trace ∪ D.trace
  B.valid ∧ C.valid ∧ ribbonFull B R ∧ ribbonFull C R ∧
    Disjoint B.outer C.outer ∧ Disjoint (B.outer ∪ C.outer) R ∧
    B.entry = A.finish ∧ B.exit = D.start ∧
    ∃ E F : Curve, E.trace ⊆ innerFill A ∧ F.trace ⊆ outerFill D ∧ E.finish = C.entry ∧ F.start = C.exit ∧
      keepsStubs A D j ((A.join B.model).join D, (E.join C.model).join F)

def pairSupport (P : Measure DirectedPair) (A D : Curve) (j : ℤ) (p : PairParameters) : Prop :=
  Conditional P Prod.snd Prod.fst (fun Y M => ∀ X, keepsStubs A D j (X,Y) → supportAt M X) ∧
  Conditional P Prod.fst Prod.snd (fun X M => ∀ Y, keepsStubs A D j (X,Y) → supportAt M Y) ∧
  ∃ Z : Sph → Sph → Measure (Curve × Curve), (∀ a b, IsFiniteMeasure (Z a b)) ∧
    ∀ B C, ribbonPair B C A D j → Positive P {x | inStubRibbons B C x} →
      Equivalent ((P.restrict {x | inStubRibbons B C x}).map fun x =>
          (x.1.between B.entry B.exit, outerPart x.2 C.entry C.exit, pocketPart x.2 C.entry C.exit))
        ((B.reference p.q .bare).prod ((C.reference p.q p.word).prod (Z C.entry C.exit)))

/-! ## The parts -/

/-- Part 4 (77.4: a ribbon pair from the deformation, and the positivity of its cell with the pockets). -/
def CellPositive (p : PairParameters) : Prop :=
  ∀ μ : Measure DirectedPair, IsProbabilityMeasure μ → ∀ (A D : Curve) (j : ℤ),
    Disjoint (innerFill A) (outerFill D) → (∀ᵐ x ∂μ, keepsStubs A D j x) → pairSupport μ A D j p →
    ∃ B C : Ribbon, ribbonPair B C A D j ∧
      Positive μ {x | inStubRibbons B C x ∧
        (x.2.part 0 (lastTime x.2 C.entry)).trace ⊆ innerFill A ∧
        (x.2.part (x.2.firstTime {C.exit}) 1).trace ⊆ outerFill D}

/-- Part 5: the two reference chords of a ribbon with open inner region are finite measures on confined chords; the
bare one stays off the boundary. -/
def RefPaths (p : PairParameters) : Prop :=
  ∀ B : Ribbon, B.valid → IsOpen B.inner →
    IsFiniteMeasure (B.reference p.q .bare) ∧ IsFiniteMeasure (B.reference p.q p.word) ∧
    (∀ᵐ m ∂B.reference p.q .bare, B.confined m ∧ m.openTrace ⊆ B.outer) ∧
    (∀ᵐ m ∂B.reference p.q p.word, B.confined m)

/-- Part 6: the model of a full ribbon is in the support of its reference chord. -/
def RefSupport (p : PairParameters) : Prop :=
  ∀ (C : Ribbon) (R : Region), C.valid → ribbonFull C R → supportAt (C.reference p.q p.word) C.model

/-- Part 7 (77.4, `measurable_record`). -/
def RecordMeasurable : Prop :=
  ∀ a b c d : Sph, Measurable fun x : DirectedPair => (x.1.between a b, outerPart x.2 c d, pocketPart x.2 c d)

/-! ## Proved here -/

lemma meas_in {K : Set Sph} (hK : IsClosed K) : MeasurableSet {c : Curve | c.trace ⊆ K} :=
  (Lib.N17_2Chart.isClosed_traceIn hK).measurableSet

/-- A part of a curve on whose times the path is injective is simple. -/
lemma simple_part_inj {c : Curve} {a b : ℝ} (hab : a < b) (hc : InjOn c.run (Icc a b)) : (c.part a b).Simple := by
  obtain ⟨g, hg, hgu⟩ := part_eq_ofRaw c a b
  rw [hg]
  refine Lib.N4_5B.simple_ofRaw fun u v huv => ?_
  have hmem : ∀ w : unitInterval, a + (b - a) * (w : ℝ) ∈ Icc a b := fun w => by
    obtain ⟨w0, w1⟩ := w.2
    constructor <;> nlinarith
  rw [hgu, hgu] at huv
  have h := hc (hmem u) (hmem v) huv
  exact Subtype.ext (mul_left_cancel₀ (sub_pos.2 hab).ne' (add_left_cancel h))

lemma firstTime_mem (c : Curve) (A : Set Sph) : c.firstTime A ∈ unitInterval := by
  have hmem : ∀ t ∈ insert (1 : ℝ) {s ∈ unitInterval | c.run s ∈ A}, t ∈ unitInterval := by
    rintro t (rfl | ht)
    exacts [⟨zero_le_one, le_rfl⟩, ht.1]
  exact ⟨le_csInf (insert_nonempty _ _) fun t ht => (hmem t ht).1,
    csInf_le ⟨0, fun t ht => (hmem t ht).1⟩ (mem_insert _ _)⟩

/-- A part of `c` which is close to the model of `C`, and ends at the exit, leaves `K` for good before it meets `L`. -/
lemma order_of_near (C : Ribbon) (K L : Set Sph) (hK : IsClosed K) (hL : IsClosed L) (hKL : Disjoint K L)
    (hv : C.valid) (hen : C.entry ∈ K) (hex : C.exit ∈ L) (hSK : Disjoint C.model.openTrace K)
    (hSL : Disjoint C.model.openTrace L) :
    ∃ δ > 0, ∀ (c : Curve) (lo hi : ℝ), lo < hi → (c.part lo hi).finish = C.exit →
      C.model.fd (c.part lo hi) < δ →
      ∃ a b : ℝ, lo ≤ a ∧ a < b ∧ b ≤ hi ∧ Disjoint (c.run '' Icc a hi) K ∧ Disjoint (c.run '' Icc lo b) L := by
  letI : MetricSpace Sph := Lib.CurveBorel.sphMetric
  obtain ⟨-, -, -, -, -, hstart, hfinish, -⟩ := hv
  set r : RawCurve := C.model.rep with hr
  have hrun : ∀ u : unitInterval, C.model.run u = r u := fun u => Lib.N17_2Chart.run_coe _ u
  set half' : unitInterval := ⟨1/2, by norm_num, by norm_num⟩ with hhalf
  have hH1 : IsCompact (r '' Iic half') := (isClosed_Iic.isCompact).image r.continuous
  have hH2 : IsCompact (r '' Ici half') := (isClosed_Ici.isCompact).image r.continuous
  have h1 : r '' Iic half' ⊆ Lᶜ := by
    rintro _ ⟨u, hu, rfl⟩ hyL
    have hu2 : (u : ℝ) ≤ 1/2 := hu
    rcases u.2.1.eq_or_lt with h0 | h0
    · have : r u = C.entry := by
        rw [← hrun u, ← h0]; exact hstart
      exact Set.disjoint_left.1 hKL hen (this ▸ hyL)
    · exact Set.disjoint_left.1 hSL ⟨u, ⟨h0, by linarith⟩, hrun u⟩ hyL
  have h2 : r '' Ici half' ⊆ Kᶜ := by
    rintro _ ⟨u, hu, rfl⟩ hyK
    have hu2 : (1/2 : ℝ) ≤ u := hu
    rcases u.2.2.eq_or_lt with h0 | h0
    · have : r u = C.exit := by
        rw [← hrun u, h0]; exact hfinish
      exact Set.disjoint_left.1 hKL (this ▸ hyK) hex
    · exact Set.disjoint_left.1 hSK ⟨u, ⟨by linarith, h0⟩, hrun u⟩ hyK
  obtain ⟨δ1, hδ1, hs1⟩ := hH1.exists_thickening_subset_open hL.isOpen_compl h1
  obtain ⟨δ2, hδ2, hs2⟩ := hH2.exists_thickening_subset_open hK.isOpen_compl h2
  refine ⟨min δ1 δ2, lt_min hδ1 hδ2, fun c lo hi hlh hfin hfd => ?_⟩
  obtain ⟨g, hg, hgv⟩ := part_eq_ofRaw c lo hi
  have hmod : C.model = Curve.ofRaw r := (Lib.N17_2Chart.ofRaw_rep _).symm
  rw [hmod, hg, Lib.CurveBorel.fd_ofRaw] at hfd
  obtain ⟨e, he⟩ := Lib.CurveBorel.exists_mc_lt hfd
  have hclose : ∀ u, dist (g (e u)) (r u) < min δ1 δ2 := fun u => by
    rw [dist_comm]
    exact (Lib.CurveBorel.dist_le_sdist _ _).trans_lt ((Lib.CurveBorel.le_mc r g e u).trans_lt he)
  set τ : unitInterval := e half' with hτ
  have hbefore : ∀ v : unitInterval, v ≤ τ → g v ∉ L := by
    intro v hvτ
    have hu : e.symm v ≤ half' := by
      rw [← e.symm_apply_apply half']
      exact e.symm.monotone hvτ
    refine hs1 (Metric.mem_thickening_iff.2 ⟨r (e.symm v), ⟨_, hu, rfl⟩, ?_⟩)
    have := hclose (e.symm v)
    rw [e.apply_symm_apply] at this
    exact this.trans_le (min_le_left _ _)
  have hafter : ∀ v : unitInterval, τ ≤ v → g v ∉ K := by
    intro v hvτ
    have hu : half' ≤ e.symm v := by
      rw [← e.symm_apply_apply half']
      exact e.symm.monotone hvτ
    refine hs2 (Metric.mem_thickening_iff.2 ⟨r (e.symm v), ⟨_, hu, rfl⟩, ?_⟩)
    have := hclose (e.symm v)
    rw [e.apply_symm_apply] at this
    exact this.trans_le (min_le_right _ _)
  have hτ1 : (τ : ℝ) < 1 := by
    have h : half' < (1 : unitInterval) := by
      change (1/2 : ℝ) < 1
      norm_num
    have h' : e half' < e 1 := e.strictMono h
    exact lt_of_lt_of_le (show (τ : ℝ) < (e 1 : ℝ) from h') (e 1).2.2
  -- a little after `τ` the path is still off `L`
  obtain ⟨η, hη, hηL⟩ : ∃ η > 0, ∀ v : unitInterval, τ ≤ v → (v : ℝ) ≤ τ + η → g v ∉ L := by
    have hopen : IsOpen (g ⁻¹' Lᶜ) := hL.isOpen_compl.preimage g.continuous
    obtain ⟨η, hη, hb⟩ := Metric.isOpen_iff.1 hopen τ (hbefore τ le_rfl)
    refine ⟨η / 2, half_pos hη, fun v h1 h2 => hb ?_⟩
    have h1' : (τ : ℝ) ≤ v := h1
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (by linarith)]
    linarith
  set t' : ℝ := min 1 (τ + η) with ht'
  have hτt : (τ : ℝ) < t' := lt_min hτ1 (by linarith)
  have hd : 0 < hi - lo := sub_pos.2 hlh
  set a : ℝ := lo + (hi - lo) * τ with ha
  set b : ℝ := lo + (hi - lo) * t' with hb
  have hback : ∀ x ∈ Icc lo hi, ∃ v : unitInterval, c.run x = g v ∧ lo + (hi - lo) * v = x := by
    intro x hx
    have hv : (x - lo) / (hi - lo) ∈ unitInterval :=
      ⟨div_nonneg (sub_nonneg.2 hx.1) hd.le, (div_le_one hd).2 (by linarith [hx.2])⟩
    have hx' : lo + (hi - lo) * ((x - lo) / (hi - lo)) = x := by
      field_simp
      ring
    exact ⟨⟨_, hv⟩, by rw [hgv]; exact (congrArg c.run hx').symm, hx'⟩
  have hτ0 : (0 : ℝ) ≤ τ := τ.2.1
  refine ⟨a, b, le_add_of_nonneg_right (mul_nonneg hd.le hτ0), ?_, ?_, ?_, ?_⟩
  · linarith [mul_lt_mul_of_pos_left hτt hd]
  · have : (hi - lo) * t' ≤ (hi - lo) * 1 := mul_le_mul_of_nonneg_left (min_le_left _ _) hd.le
    linarith
  · rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ hxK
    have hax : lo ≤ x := le_trans (le_add_of_nonneg_right (mul_nonneg hd.le hτ0)) hx.1
    obtain ⟨v, hcv, hvx⟩ := hback x ⟨hax, hx.2⟩
    have hle : (hi - lo) * τ ≤ (hi - lo) * v := by linarith [hx.1]
    exact hafter v (show (τ : ℝ) ≤ v from le_of_mul_le_mul_left hle hd) (hcv ▸ hxK)
  · rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ hxL
    have hbhi : b ≤ hi := by
      have : (hi - lo) * t' ≤ (hi - lo) * 1 := mul_le_mul_of_nonneg_left (min_le_left _ _) hd.le
      linarith
    obtain ⟨v, hcv, hvx⟩ := hback x ⟨hx.1, hx.2.trans hbhi⟩
    have hle : (hi - lo) * v ≤ (hi - lo) * t' := by linarith [hx.2]
    have hvt : (v : ℝ) ≤ t' := le_of_mul_le_mul_left hle hd
    rcases le_total v τ with h | h
    · exact hbefore v h (hcv ▸ hxL)
    · exact hηL v h (hvt.trans (min_le_right _ _)) (hcv ▸ hxL)

/-- The measurable conull part of a set which holds almost everywhere. -/
lemma conull_part {α : Type*} [MeasurableSpace α] (μ : Measure α) (G : Set α) (h : ∀ᵐ a ∂μ, a ∈ G) :
    ∃ M : Set α, MeasurableSet M ∧ M ⊆ G ∧ μ Mᶜ = 0 := by
  refine ⟨(toMeasurable μ Gᶜ)ᶜ, (measurableSet_toMeasurable _ _).compl, ?_, ?_⟩
  · intro a ha
    by_contra hc
    exact ha (subset_toMeasurable _ _ hc)
  · rw [compl_compl, measure_toMeasurable]
    exact h

/-- One law of the pair with the two stubs retained: the ribbon event has positive probability. -/
lemma reached (p : PairParameters) (h4 : CellPositive p) (h5 : RefPaths p) (h6 : RefSupport p)
    (h7 : RecordMeasurable) (μ : Measure DirectedPair) [IsProbabilityMeasure μ] (A D : Curve) (j : ℤ)
    (hdis : Disjoint (innerFill A) (outerFill D)) (hk : ∀ᵐ x ∂μ, keepsStubs A D j x)
    (hps : pairSupport μ A D j p) : 0 < μ {x | ribbonEvent x} := by
  obtain ⟨B, C, hr, hpos⟩ := h4 μ inferInstance A D j hdis hk hps
  have hr0 := hr
  obtain ⟨hBv, hCv, hBf, hCf, hBC, hR, hBe, hBx, E, F, hE, hF, hEf, hFs, -⟩ := hr
  obtain ⟨W, hWm, hWs, hW0⟩ := hpos
  have hT : Positive μ {x | inStubRibbons B C x} := ⟨W, hWm, fun x hx => (hWs hx).1, hW0⟩
  obtain ⟨-, -, Z, hZ, hEq⟩ := hps
  have heq := hEq B C hr0 hT
  set T : Set DirectedPair := {x | inStubRibbons B C x} with hTd
  set Φ : DirectedPair → Curve × Curve × (Curve × Curve) := fun x =>
    (x.1.between B.entry B.exit, outerPart x.2 C.entry C.exit, pocketPart x.2 C.entry C.exit) with hΦ
  have hΦm : Measurable Φ := h7 _ _ _ _
  set K := innerFill A with hKd
  set L := outerFill D with hLd
  have hAc : IsClosed A.trace := (Lib.N37_3.isCompact_trace A).isClosed
  have hDc : IsClosed D.trace := (Lib.N37_3.isCompact_trace D).isClosed
  have hKc : IsClosed K := isClosed_fill _ hAc _
  have hLc : IsClosed L := isClosed_fill _ hDc _
  obtain ⟨hβf, -, hβae, -⟩ := h5 B hBv hBf.1.1
  obtain ⟨-, hγf, -, hγae⟩ := h5 C hCv hCf.1.1
  haveI := hβf
  haveI := hγf
  haveI := hZ C.entry C.exit
  set β := B.reference p.q .bare with hβ
  set γ := C.reference p.q p.word with hγ
  set ζ := Z C.entry C.exit with hζ
  -- the model of `C` misses the two fills
  have hCR : Disjoint C.outer (A.trace ∪ D.trace) := hR.mono_left subset_union_right
  have hentry : C.entry ∈ K := by
    rw [← hEf]; exact hE ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  have hexit : C.exit ∈ L := by
    rw [← hFs]; exact hF ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have hCv' := hCv
  obtain ⟨-, hio, -, -, -, hms, hmf, hmo⟩ := hCv'
  have hS : IsPreconnected C.model.openTrace :=
    isPreconnected_Ioo.image _ (Lib.N17_2Window.continuous_run _).continuousOn
  have hSR : Disjoint C.model.openTrace (A.trace ∪ D.trace) := hCR.mono_left (hmo.trans hio)
  have hcl : ∀ t ∈ Icc (0 : ℝ) 1, C.model.run t ∈ closure C.model.openTrace := by
    intro t ht
    rw [← closure_Ioo (zero_ne_one : (0 : ℝ) ≠ 1)] at ht
    exact (Lib.N17_2Window.continuous_run C.model).continuousOn.image_closure ⟨t, ht, rfl⟩
  have hSK : Disjoint C.model.openTrace K := by
    refine disjoint_fill hAc hS (hSR.mono_right subset_union_left) (hcl 1 ⟨zero_le_one, le_rfl⟩) ?_
    by_contra h
    exact Set.disjoint_left.1 hdis (show C.model.run 1 ∈ K from h) (hmf ▸ hexit : C.model.finish ∈ L)
  have hSL : Disjoint C.model.openTrace L := by
    refine disjoint_fill hDc hS (hSR.mono_right subset_union_right) (hcl 0 ⟨le_rfl, zero_le_one⟩) ?_
    by_contra h
    exact Set.disjoint_left.1 hdis (hms ▸ hentry : C.model.start ∈ K) (show C.model.run 0 ∈ L from h)
  obtain ⟨δ, hδ, horder⟩ := order_of_near C K L hKc hLc hdis hCv hentry hexit hSK hSL
  -- the cell in the three coordinates
  set Qπ : Set (Curve × Curve) := {z | z.1.trace ⊆ K ∧ z.2.trace ⊆ L} with hQ
  have hQm : MeasurableSet Qπ :=
    ((meas_in hKc).preimage measurable_fst).inter ((meas_in hLc).preimage measurable_snd)
  have hνQ : (μ.restrict T).map Φ (univ ×ˢ (univ ×ˢ Qπ)) ≠ 0 := by
    rw [Measure.map_apply hΦm (MeasurableSet.univ.prod (MeasurableSet.univ.prod hQm))]
    have hsub : W ⊆ Φ ⁻¹' (univ ×ˢ (univ ×ˢ Qπ)) := fun x hx =>
      ⟨mem_univ _, mem_univ _, (hWs hx).2⟩
    have hWT : W ⊆ T := fun x hx => (hWs hx).1
    have : (μ.restrict T) W = μ W := by
      rw [Measure.restrict_apply hWm, inter_eq_left.2 hWT]
    exact (lt_of_lt_of_le (this ▸ hW0) (measure_mono hsub)).ne'
  have hπQ : (β.prod (γ.prod ζ)) (univ ×ˢ (univ ×ˢ Qπ)) ≠ 0 := fun h => hνQ (heq.1 h)
  rw [Measure.prod_prod, Measure.prod_prod] at hπQ
  have hβ0 : β univ ≠ 0 := left_ne_zero_of_mul hπQ
  have hζ0 : ζ Qπ ≠ 0 := right_ne_zero_of_mul (right_ne_zero_of_mul hπQ)
  -- the two chords
  obtain ⟨M, hMm, hMs, hM0⟩ := conull_part β {m | B.confined m ∧ m.openTrace ⊆ B.outer} hβae
  have hβM : β M ≠ 0 := by
    have := measure_inter_conull (μ := β) (s := univ) hM0
    rw [univ_inter] at this
    rw [this]; exact hβ0
  obtain ⟨N1, hN1m, hN1s, hN10⟩ := conull_part γ {m | C.confined m} hγae
  obtain ⟨N0, hN0m, hN0s, hN00⟩ := h6 C _ hCv hCf δ hδ
  have hγN : γ (N0 ∩ N1) ≠ 0 := by
    rw [measure_inter_conull hN10]; exact hN00.ne'
  have hπG : (β.prod (γ.prod ζ)) (M ×ˢ ((N0 ∩ N1) ×ˢ Qπ)) ≠ 0 := by
    rw [Measure.prod_prod, Measure.prod_prod]
    exact mul_ne_zero hβM (mul_ne_zero hγN hζ0)
  have hνG : (μ.restrict T).map Φ (M ×ˢ ((N0 ∩ N1) ×ˢ Qπ)) ≠ 0 := fun h => hπG (heq.2 h)
  have hGm : MeasurableSet (M ×ˢ ((N0 ∩ N1) ×ˢ Qπ)) := hMm.prod ((hN0m.inter hN1m).prod hQm)
  rw [Measure.map_apply hΦm hGm, Measure.restrict_apply (hΦm hGm)] at hνG
  set S := Φ ⁻¹' (M ×ˢ ((N0 ∩ N1) ×ˢ Qπ)) ∩ T with hSd
  have hkeep0 : μ {x | keepsStubs A D j x}ᶜ = 0 := hk
  rw [← measure_inter_conull hkeep0] at hνG
  refine lt_of_lt_of_le (pos_iff_ne_zero.2 hνG) (measure_mono ?_)
  rintro x ⟨⟨hx, -⟩, hkx⟩
  obtain ⟨hxM, ⟨hxN0, hxN1⟩, hxQ⟩ := hx
  obtain ⟨hmc, hmO⟩ := hMs hxM
  have hnc := hN1s hxN1
  have hnd : C.model.fd (outerPart x.2 C.entry C.exit) < δ := hN0s hxN0
  obtain ⟨hns, hnf, hno⟩ := hnc
  change (x.2.part 0 (lastTime x.2 C.entry)).trace ⊆ K ∧ (x.2.part (x.2.firstTime {C.exit}) 1).trace ⊆ L at hxQ
  set lo := lastTime x.2 C.entry with hlod
  set hi := x.2.firstTime {C.exit} with hhid
  have hlo : lo ∈ unitInterval :=
    ⟨Real.sSup_nonneg fun t ht => ht.1.1, Real.sSup_le (fun t ht => ht.1.2) zero_le_one⟩
  have hhi : hi ∈ unitInterval := by
    have hmem : ∀ t ∈ insert (1 : ℝ) {s ∈ unitInterval | x.2.run s ∈ ({C.exit} : Set Sph)},
        t ∈ unitInterval := by
      rintro t (rfl | ht)
      exacts [⟨zero_le_one, le_rfl⟩, ht.1]
    exact ⟨le_csInf (insert_nonempty _ _) fun t ht => (hmem t ht).1,
      csInf_le ⟨0, fun t ht => (hmem t ht).1⟩ (mem_insert _ _)⟩
  have hout : outerPart x.2 C.entry C.exit = x.2.part lo hi := rfl
  have hrunhi : x.2.run hi = C.exit := by
    rw [← finish_part' x.2 lo hi, ← hout]; exact hnf
  have hlohi : lo < hi := by
    by_contra h
    have : x.2.run hi ∈ (x.2.part 0 lo).trace := by
      rw [Lib.N15_1.trace_part x.2 le_rfl hlo.1 hlo.2]
      exact ⟨hi, ⟨hhi.1, not_lt.1 h⟩, rfl⟩
    have hK' : C.exit ∈ K := hrunhi ▸ hxQ.1 this
    exact Set.disjoint_left.1 hdis hK' hexit
  obtain ⟨a, b, hla, hab, hbh, haK, hbL⟩ := horder x.2 lo hi hlohi (hout ▸ hnf) (hout ▸ hnd)
  have hCend : C.endFlanks ⊆ A.trace ∪ D.trace := hCf.2.1.2.1
  have hopen : (outerPart x.2 C.entry C.exit).openTrace ⊆ C.outer ∪ A.trace ∪ D.trace := by
    refine hno.trans (union_subset ?_ ?_)
    · exact hio.trans (subset_union_left.trans subset_union_left)
    · rw [union_assoc]; exact hCend.trans subset_union_right
  -- the two paths lift; the middle of the first one is in one disk, the second one is between two ordered lifts
  have hol := hkx.2.2.2.2.2.2.2
  obtain ⟨-, -, -, -, -, ha0, ha1⟩ := lift_run hol.1
  have h0A : pt 0 ∈ A.trace := by
    obtain ⟨τ, -, e⟩ := hkx.1
    refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    show A.start = pt 0
    rw [← e, start_part']
    exact ha0
  have h1D : pole ∈ D.trace := by
    obtain ⟨τ, -, e⟩ := hkx.2.1
    refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
    have h1 : D.rev.start = D.run 1 := start_part' _ _ _
    have h2 : x.1.rev.start = x.1.run 1 := start_part' _ _ _
    rw [← h1, ← e, start_part']
    exact h2.trans ha1
  obtain ⟨ht1, he1, htrA⟩ := stub_first hkx.1 hkx.2.2.1
  obtain ⟨ht2, he2, htrD⟩ := stub_last hkx.2.1 hkx.2.2.2.1
  set t1 := x.1.firstTime {A.finish} with ht1d
  set t2 := x.1.firstTime {D.start} with ht2d
  have hAK : A.trace ⊆ K := fun q hq => not_mem_fill_of_mem hq
  have hDL : D.trace ⊆ L := fun q hq => not_mem_fill_of_mem hq
  have ht12 : t1 < t2 := by
    by_contra h
    have : x.1.run t2 ∈ A.trace := htrA ▸ ⟨t2, ⟨ht2.1, not_lt.1 h⟩, rfl⟩
    rw [he2] at this
    exact Set.disjoint_left.1 hdis (hAK this) (hDL ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩)
  have hsub : Icc t1 t2 ⊆ unitInterval := Icc_subset_Icc ht1.1 ht2.2
  have hbet : x.1.between B.entry B.exit = x.1.part t1 t2 := by
    rw [Curve.between, hBe, hBx]
  have hu1 : ∀ t ∈ unitInterval, x.1.run t = A.finish → t = t1 := fun t ht h =>
    (firstTime_of_visits hkx.2.2.1 ht h).symm
  have hu2 : ∀ t ∈ unitInterval, x.1.run t = D.start → t = t2 := fun t ht h =>
    (firstTime_of_visits hkx.2.2.2.1 ht h).symm
  have hmid : ∀ t ∈ Ioo t1 t2, x.1.run t ∈ B.outer := by
    intro t ht
    have htI : t ∈ unitInterval := hsub (Ioo_subset_Icc_self ht)
    have : x.1.run t ∈ (x.1.part t1 t2).trace := by
      rw [Lib.N15_1.trace_part x.1 ht1.1 ht12.le ht2.2]
      exact ⟨t, Ioo_subset_Icc_self ht, rfl⟩
    obtain ⟨v, hv, hve⟩ := this
    by_cases hv0 : v = 0
    · have h : (x.1.part t1 t2).run v = x.1.run t1 := by rw [hv0]; exact start_part' _ _ _
      exact absurd (hu1 t htI (hve.symm.trans (h.trans he1))) ht.1.ne'
    by_cases hv1 : v = 1
    · have h : (x.1.part t1 t2).run v = x.1.run t2 := by rw [hv1]; exact finish_part' _ _ _
      exact absurd (hu2 t htI (hve.symm.trans (h.trans he2))) ht.2.ne
    rw [← hve]
    refine hmO ?_
    show (x.1.part t1 t2).run v ∈ (x.1.between B.entry B.exit).openTrace
    rw [hbet]
    exact ⟨v, ⟨lt_of_le_of_ne hv.1 (Ne.symm hv0), lt_of_le_of_ne hv.2 hv1⟩, rfl⟩
  have hBR : Disjoint B.outer (A.trace ∪ D.trace) := hR.mono_left subset_union_left
  have hinj : InjOn x.1.run (Ioo t1 t2) :=
    inj_window hol.1 hBv.1.1.1 (fun h => Set.disjoint_left.1 hBR h (Or.inl h0A))
      (fun h => Set.disjoint_left.1 hBR h (Or.inr h1D)) ht1.1 ht2.2 hmid
  have hinj' : InjOn x.1.run (Icc t1 t2) := by
    intro s hs t ht h
    by_cases hs1 : s = t1
    · rw [hs1] at h ⊢
      exact (hu1 t (hsub ht) (h.symm.trans he1)).symm
    by_cases ht1' : t = t1
    · rw [ht1'] at h ⊢
      exact hu1 s (hsub hs) (h.trans he1)
    by_cases hs2 : s = t2
    · rw [hs2] at h ⊢
      exact (hu2 t (hsub ht) (h.symm.trans he2)).symm
    by_cases ht2' : t = t2
    · rw [ht2'] at h ⊢
      exact hu2 s (hsub hs) (h.trans he2)
    exact hinj ⟨lt_of_le_of_ne hs.1 (Ne.symm hs1), lt_of_le_of_ne hs.2 hs2⟩
      ⟨lt_of_le_of_ne ht.1 (Ne.symm ht1'), lt_of_le_of_ne ht.2 ht2'⟩ h
  have hmS : (x.1.between B.entry B.exit).Simple := hbet ▸ simple_part_inj ht12 hinj'
  -- the second path off the two fills is off the trace of the first one
  have hnS : ∀ s ∈ Icc lo hi, ∀ t ∈ Icc lo hi, x.2.run s = x.2.run t → x.2.run s ∉ K → x.2.run s ∉ L → s = t := by
    intro s hs t ht he hsK hsL
    have hI : ∀ r ∈ Icc lo hi, r ∈ unitInterval := fun r hr => ⟨hlo.1.trans hr.1, hr.2.trans hhi.2⟩
    have hrunlo : x.2.run lo = C.entry := by
      rw [← start_part' x.2 lo hi, ← hout]; exact hns
    have hslo : s ≠ lo := fun h => hsK (by rw [h, hrunlo]; exact hentry)
    have hshi : s ≠ hi := fun h => hsL (by rw [h, hrunhi]; exact hexit)
    have hsC : x.2.run s ∈ C.outer := by
      have : x.2.run s ∈ (x.2.part lo hi).trace := by
        rw [Lib.N15_1.trace_part x.2 hlo.1 hlohi.le hhi.2]
        exact ⟨s, hs, rfl⟩
      obtain ⟨v, hv, hve⟩ := this
      by_cases hv0 : v = 0
      · have h : (x.2.part lo hi).run v = x.2.run lo := by rw [hv0]; exact start_part' _ _ _
        exact absurd (hve.symm.trans (h.trans hrunlo) ▸ hentry) hsK
      by_cases hv1 : v = 1
      · have h : (x.2.part lo hi).run v = x.2.run hi := by rw [hv1]; exact finish_part' _ _ _
        exact absurd (hve.symm.trans (h.trans hrunhi) ▸ hexit) hsL
      have hm : x.2.run s ∈ (outerPart x.2 C.entry C.exit).openTrace := by
        rw [hout, ← hve]
        exact ⟨v, ⟨lt_of_le_of_ne hv.1 (Ne.symm hv0), lt_of_le_of_ne hv.2 hv1⟩, rfl⟩
      rcases hopen hm with (h | h) | h
      exacts [h, absurd (hAK h) hsK, absurd (hDL h) hsL]
    refine inj_gap hol (hI s hs) (hI t ht) he ?_
    rintro ⟨u, hu, hue⟩
    rcases le_or_gt u t1 with h1 | h1
    · have : x.1.run u ∈ A.trace := htrA ▸ ⟨u, ⟨hu.1, h1⟩, rfl⟩
      exact Set.disjoint_left.1 hCR hsC (Or.inl (hue ▸ this))
    rcases le_or_gt t2 u with h2 | h2
    · have : x.1.run u ∈ D.trace := htrD ⟨u, ⟨h2, hu.2⟩, rfl⟩
      exact Set.disjoint_left.1 hCR hsC (Or.inr (hue ▸ this))
    exact Set.disjoint_left.1 hBC (hue ▸ hmid u ⟨h1, h2⟩) hsC
  refine ⟨A, D, B, C, hdis, ⟨hkx.1, hkx.2.1, hkx.2.2.1, hkx.2.2.2.1⟩, ⟨hBe, hBx⟩, ⟨hBC, hR⟩, ⟨hmS, hmO⟩,
    ⟨hnS, hopen, hns, hnf⟩, hxQ, a, b, hla, hab, hbh, haK, hbL⟩

/-- **`ribbon_supply` from the parts.** The words of `ribbon_supply` are those of the theorem; `hp`, `hP`, `hu` are for
the suppliers of the parts. -/
theorem ribbon_supply_of_parts (p : PairParameters) (P : Measure DirectedPair) (hp : p.good)
    (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u)
    (h1 : RetainedMeasurable P u) (h2 : StubsAE P u) (h3 : PairSupportAE p P u) (h4 : CellPositive p)
    (h5 : RefPaths p) (h6 : RefSupport p) (h7 : RecordMeasurable) :
    RibbonSupply p P u := by
  haveI : IsProbabilityMeasure P := hP.1
  obtain ⟨N0, hst⟩ := h2
  refine ⟨N0, fun s t hs ht B hB hpos => ?_⟩
  set σ : ℝ := u + (s : ℝ) with hσ
  set θ : ℝ := u + (t : ℝ) with hθ
  set R := P.restrict {x : DirectedPair | singleEnds x.1 σ θ} with hRd
  set W : DirectedPair → Curve × Curve × ℤ := fun x => retainedPair x.1 σ θ with hWd
  have hWR : AEMeasurable W R := (h1 s t).2
  obtain ⟨W', hW'm, hWW⟩ : ∃ W' : DirectedPair → Curve × Curve × ℤ, Measurable W' ∧ W =ᵐ[R] W' :=
    ⟨hWR.mk W, hWR.measurable_mk, hWR.ae_eq_mk⟩
  haveI : Nonempty DirectedPair := ⟨(Classical.choice inferInstance, Classical.choice inferInstance)⟩
  obtain ⟨K, hKdef⟩ : ∃ K : Kernel (Curve × Curve × ℤ) DirectedPair, K = condDistrib id W' R := ⟨_, rfl⟩
  haveI : IsMarkovKernel K := by
    rw [hKdef]
    infer_instance
  have hmap : R.map W = R.map W' := Measure.map_congr hWW
  have hpairs : (R.map fun x => (W x, x)) = R.map fun x => (W' x, x) := by
    refine Measure.map_congr ?_
    filter_upwards [hWW] with x hx
    rw [hx]
  have hK : (R.map W) ⊗ₘ K = R.map fun x => (W x, x) := by
    rw [hmap, hpairs, hKdef]
    exact compProd_map_condDistrib (μ := R) (X := W') (Y := id) hW'm.aemeasurable aemeasurable_id
  have hS := h3 s t K inferInstance hK
  have hQ := hst s t hs ht
  -- what holds almost surely holds under the conditional laws, with the value of the retained data
  have hfib : ∀ᵐ w ∂ R.map W, ∀ᵐ x ∂K w, W x = w ∧
      (keepsStubs w.1 (stubD w) w.2.2 x ∧ Disjoint (innerFill w.1) (outerFill (stubD w))) := by
    have h' : ∀ᵐ x ∂ R, W' x = W x ∧ (keepsStubs (W x).1 (stubD (W x)) (W x).2.2 x ∧
        Disjoint (innerFill (W x).1) (outerFill (stubD (W x)))) := by
      filter_upwards [hWW, hQ] with x a b
      exact ⟨a.symm, b⟩
    obtain ⟨M, hMm, hMs, hM0⟩ := conull_part R _ h'
    set G : Set ((Curve × Curve × ℤ) × DirectedPair) := {z | W' z.2 = z.1 ∧ z.2 ∈ M} with hG
    have hGm : MeasurableSet G :=
      (measurableSet_eq_fun (hW'm.comp measurable_snd) measurable_fst).inter (measurable_snd hMm)
    have hae : ∀ᵐ z ∂(R.map W) ⊗ₘ K, z ∈ G := by
      rw [hK, hpairs]
      refine (ae_map_iff (hW'm.prodMk measurable_id).aemeasurable hGm).2 ?_
      have : ∀ᵐ x ∂ R, x ∈ M := hM0
      filter_upwards [this] with x hx
      exact ⟨rfl, hx⟩
    filter_upwards [Measure.ae_ae_of_ae_compProd hae] with w hw
    filter_upwards [hw] with x hx
    obtain ⟨e1, e2⟩ := hMs hx.2
    have e : W x = w := e1.symm.trans hx.1
    exact ⟨e, e ▸ e2⟩
  -- the event has positive probability under almost every conditional law
  have hgood : ∀ᵐ w ∂ R.map W, 0 < K w {x | W x = w ∧ ribbonEvent x} := by
    filter_upwards [hfib, hS] with w h1' h2'
    have hdis : Disjoint (innerFill w.1) (outerFill (stubD w)) := h1'.exists.choose_spec.2.2
    have hr := reached p h4 h5 h6 h7 (K w) w.1 (stubD w) w.2.2 hdis (h1'.mono fun x hx => hx.2.1) (h2' hdis)
    have h0 : K w {x | W x = w}ᶜ = 0 := h1'.mono fun x hx => hx.1
    rw [← measure_inter_conull h0, inter_comm] at hr
    exact hr
  -- back to the pair law
  rw [pos_iff_ne_zero]
  intro h0
  set V := toMeasurable R (W ⁻¹' B ∩ {x | ribbonEvent x}) with hV
  have hVm : MeasurableSet V := measurableSet_toMeasurable _ _
  have hV0 : R V = 0 := by rw [hV, measure_toMeasurable]; exact h0
  have hzero : ((R.map W) ⊗ₘ K) (B ×ˢ V) = 0 := by
    rw [hK, Measure.map_apply_of_aemeasurable (show AEMeasurable (fun x => (W x, x)) R from hWR.prodMk aemeasurable_id) (hB.prod hVm)]
    exact measure_mono_null (fun x hx => hx.2) hV0
  rw [Measure.compProd_apply_prod hB hVm,
    lintegral_eq_zero_iff (Kernel.measurable_coe K hVm)] at hzero
  have : ∀ᵐ w ∂(R.map W).restrict B, False := by
    filter_upwards [hzero, ae_restrict_of_ae hgood, ae_restrict_mem hB] with w hw hg hwB
    have hle : K w {x | W x = w ∧ ribbonEvent x} ≤ K w V := by
      refine measure_mono fun x hx => subset_toMeasurable _ _ ⟨?_, hx.2⟩
      show W x ∈ B
      rw [hx.1]; exact hwB
    exact (hg.trans_le hle).ne' hw
  have hBz : (R.map W) B = 0 := by
    rw [eventually_false_iff_eq_bot, ae_eq_bot, Measure.restrict_eq_zero] at this
    exact this
  exact hpos.ne' hBz

#print axioms IGBlueprint.E3.order_of_near
#print axioms IGBlueprint.E3.ribbon_supply_of_parts

end IGBlueprint.E3

end
end

/-! ### from rb/Parts.lean -/
section
/-!
# Three parts of `ribbon_supply`

`recordMeasurable`, `refSupport_of_first` (from full support of the chordal law) and `refPaths`.
-/


set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

attribute [-instance] IGBlueprint.curveTopology
attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric IGBlueprint.Lib.CurveBorel.sph_secondCountable
  IGBlueprint.Lib.CurveMeas.sph_borel

namespace IGBlueprint.E3
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.CurveBorel

/-! ## The record is measurable -/

theorem le_lastTime_iff (c : Curve) (x : Sph) {a : ℝ} (ha : 0 < a) :
    a ≤ lastTime c x ↔ ∃ t : unitInterval, a ≤ (t : ℝ) ∧ c.rep t = x := by
  have hb : BddAbove (c.times x) := ⟨1, fun t ht => ht.1.2⟩
  constructor
  · intro h
    have hne : (c.times x).Nonempty := by
      by_contra hn
      rw [Set.not_nonempty_iff_eq_empty] at hn
      unfold lastTime at h
      rw [hn, Real.sSup_empty] at h
      linarith
    have hc : IsClosed (c.times x) :=
      (N17_2Window.continuous_run c).continuousOn.preimage_isClosed_of_isClosed isClosed_Icc
        (isClosed_singleton (x := x))
    have hk : IsCompact (c.times x) := isCompact_Icc.of_isClosed_subset hc fun t ht => ht.1
    obtain ⟨hI, hx⟩ := hk.sSup_mem hne
    exact ⟨⟨_, hI⟩, h, by rw [← N1_2.run_eq_rep]; exact hx⟩
  · rintro ⟨t, hat, hx⟩
    exact hat.trans (le_csSup hb ⟨t.2, by rw [N1_2.run_eq_rep]; exact hx⟩)

theorem measurable_lastTime (x : Sph) : Measurable fun c : Curve => lastTime c x := by
  refine measurable_of_Ici fun a => ?_
  rcases le_or_gt a 0 with ha | ha
  · have e : (fun c : Curve => lastTime c x) ⁻¹' Ici a = univ :=
      eq_univ_of_forall fun c => ha.trans (Real.sSup_nonneg fun _ ht => ht.1.1)
    rw [e]
    exact MeasurableSet.univ
  · have hC : IsClosed {q : RawCurve × unitInterval | a ≤ (q.2 : ℝ) ∧ q.1 q.2 = x} :=
      (isClosed_le continuous_const (continuous_subtype_val.comp continuous_snd)).inter
        (isClosed_eq continuous_eval continuous_const)
    have hlate : IsClosed {p : RawCurve | ∃ t : unitInterval, a ≤ (t : ℝ) ∧ p t = x} := by
      have := isClosedMap_fst_of_compactSpace _ hC
      convert this using 1
      ext p
      simp only [mem_setOf_eq, mem_image, Prod.exists, exists_and_right, exists_eq_right]
    have e : (fun c : Curve => lastTime c x) ⁻¹' Ici a =
        Curve.rep ⁻¹' {p : RawCurve | ∃ t : unitInterval, a ≤ (t : ℝ) ∧ p t = x} := by
      ext c
      exact le_lastTime_iff c x ha
    rw [e]
    exact CurveRepMeasurable.measurable_rep hlate.measurableSet

theorem recordMeasurable : RecordMeasurable := by
  intro a b c d
  have hf : ∀ y : Sph, Measurable fun l : Curve => l.firstTime {y} := fun y =>
    N37_3.measurable_firstTime isClosed_singleton
  have h0 : Measurable fun l : Curve => l.between a b :=
    CurveMeas.measurable_part.comp (measurable_id.prodMk ((hf a).prodMk (hf b)))
  have ho : Measurable fun l : Curve => outerPart l c d :=
    CurveMeas.measurable_part.comp (measurable_id.prodMk ((measurable_lastTime c).prodMk (hf d)))
  have hp : Measurable fun l : Curve => pocketPart l c d :=
    (CurveMeas.measurable_part.comp
        (measurable_id.prodMk (measurable_const.prodMk (measurable_lastTime c)))).prodMk
      (CurveMeas.measurable_part.comp (measurable_id.prodMk ((hf d).prodMk measurable_const)))
  exact (h0.comp measurable_fst).prodMk ((ho.comp measurable_snd).prodMk (hp.comp measurable_snd))

/-! ## Facts on the chart of a chord -/

lemma T_symm_pt {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HydroBdry.T.symm (pt z) = pt (QuantumZipper.CA.cayleyInv z) := by
  rw [Homeomorph.symm_apply_eq,
    HydroBdry.T_pt (HydroBdry.mem_H_ne (HydroBdry.bijOn_cayleyInv.mapsTo hz)),
    QuantumZipper.CA.cayley_cayleyInv (show z ≠ 1 by rintro rfl; simp at hz)]

/-- A half-plane chart read in the disc. -/
lemma disc_ext {f : SphereMap} {U : Region} (hf : Extended f half U) :
    Extended (f ∘ HydroBdry.T.symm) disc U := by
  refine HydroBdry.extended_comp hf ?_ SphereRiemann.isRegion_disc ?_
  · rw [← HydroBdry.T_image_half, image_image]
    simp
  · rintro z ⟨w, hw, hwz⟩
    have hz : z = w := (OnePoint.coe_injective hwz).symm
    subst hz
    refine ⟨_, T_symm_pt hw, ?_⟩
    have hd := (InteractingSLE.isConformalBijection_cayleyInv.1 z hw).differentiableAt
      (isOpen_ball.mem_nhds hw)
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds hw] with v hv
    show value (HydroBdry.T.symm (pt v)) = _
    rw [T_symm_pt hv]
    rfl

/-- A boundary point of the half plane maps to the boundary of the image. -/
lemma bdry_frontier {f : SphereMap} {U : Region} (hf : Extended f half U) {z : Sph}
    (hz : z ∈ closure half) (hz' : z ∉ half) : f z ∈ frontier U := by
  have h1 : HydroBdry.T z ∈ closure disc := by
    rw [← HydroBdry.T_image_half, ← HydroBdry.T.image_closure]
    exact mem_image_of_mem _ hz
  have h2 : HydroBdry.T z ∉ disc := by
    rw [← HydroBdry.T_image_half]
    rintro ⟨y, hy, hyz⟩
    exact hz' (HydroBdry.T.injective hyz ▸ hy)
  obtain ⟨w, hw, hwz⟩ := SphereRiemann.closure_disc_subset h1
  have hwc : HydroBdry.T z ∈ unitCircle := by
    refine ⟨w, ?_, hwz⟩
    rcases (mem_closedBall.1 hw).lt_or_eq with h | h
    · exact absurd ⟨w, mem_ball.2 h, hwz⟩ h2
    · exact mem_sphere.2 h
  have := ArcNonconstancy.mapsTo_frontier (disc_ext hf) hwc
  simpa using this

lemma T_tan {t : ℝ} (ht : t ∈ Ioo (-(2 * π)) 0) :
    HydroBdry.T (pt (Real.tan ((t + π) / 2))) = cpt t := by
  set θ := (t + π) / 2 with hθ
  obtain ⟨ha, hb⟩ := ht
  have hc : Real.cos θ ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by rw [hθ]; linarith, by rw [hθ]; linarith⟩).ne'
  have hw : ((Real.tan θ : ℝ) : ℂ) + Complex.I ≠ 0 := by
    intro h
    simpa using congrArg Complex.im h
  rw [HydroBdry.T_pt hw]
  unfold cpt
  refine congrArg pt ?_
  show QuantumZipper.CA.cayley ((Real.tan θ : ℝ) : ℂ) = cis t
  unfold QuantumZipper.CA.cayley cis
  rw [div_eq_iff hw]
  have ht' : (t : ℂ) * Complex.I = (θ : ℂ) * Complex.I + (θ : ℂ) * Complex.I - π * Complex.I := by
    rw [hθ]; push_cast; ring
  rw [ht', Complex.exp_sub, Complex.exp_add, Complex.exp_pi_mul_I, div_neg, div_one, Complex.exp_mul_I,
    Real.tan_eq_sin_div_cos, Complex.ofReal_div, Complex.ofReal_sin, Complex.ofReal_cos]
  set s := Complex.sin (θ : ℂ) with hs
  set c := Complex.cos (θ : ℂ) with hcc
  have hc0 : c ≠ 0 := by
    rw [hcc, ← Complex.ofReal_cos]
    exact_mod_cast hc
  have h : s ^ 2 + c ^ 2 = 1 := Complex.sin_sq_add_cos_sq _
  have h1 : (c + s * Complex.I) * (s + c * Complex.I) = Complex.I := by
    linear_combination Complex.I * h + (s * c) * Complex.I_sq
  have e1 : s / c - Complex.I = (s - c * Complex.I) / c := by field_simp
  have e2 : s / c + Complex.I = (s + c * Complex.I) / c := by field_simp
  have key : s - c * Complex.I = -((c + s * Complex.I) * (c + s * Complex.I)) * (s + c * Complex.I) := by
    linear_combination (c + s * Complex.I) * h1 + s * Complex.I_sq
  rw [e1, e2, ← mul_div_assoc, key]

/-- A half-plane chart is not constant on an interval of the real line. -/
lemma no_const {f : SphereMap} {U : Region} (hf : Extended f half U) {a b : ℝ} (hab : a < b) (p : Sph) :
    ¬ ∀ x ∈ Ioo a b, f (pt x) = p := by
  intro h
  refine ArcNonconstancy.not_const_on_arc (disc_ext hf) (a := 2 * Real.arctan a - π)
    (b := 2 * Real.arctan b - π) (by linarith [Real.arctan_strictMono hab]) p fun t ht => ?_
  have htm : t ∈ Ioo (-(2 * π)) 0 := by
    constructor
    · linarith [ht.1, Real.neg_pi_div_two_lt_arctan a]
    · linarith [ht.2, Real.arctan_lt_pi_div_two b]
  rw [← T_tan htm]
  simp only [Function.comp_apply, Homeomorph.symm_apply_apply]
  have h1 : -(π / 2) < (t + π) / 2 := by linarith [ht.1, Real.neg_pi_div_two_lt_arctan a]
  have h2 : (t + π) / 2 < π / 2 := by linarith [ht.2, Real.arctan_lt_pi_div_two b]
  refine h _ ⟨?_, ?_⟩
  · have := Real.tan_lt_tan_of_lt_of_lt_pi_div_two (Real.neg_pi_div_two_lt_arctan a) h2
      (by linarith [ht.1] : Real.arctan a < (t + π) / 2)
    rwa [Real.tan_arctan] at this
  · have := Real.tan_lt_tan_of_lt_of_lt_pi_div_two h1 (Real.arctan_lt_pi_div_two b)
      (by linarith [ht.2] : (t + π) / 2 < Real.arctan b)
    rwa [Real.tan_arctan] at this

/-! ## Boundary arcs of chords -/

lemma zero_mem_bdry : pt 0 ∉ half := by
  rintro ⟨w, hw, h⟩
  have : w = 0 := OnePoint.coe_injective h
  rw [this] at hw
  exact lt_irrefl (0 : ℝ) hw

lemma pole_mem_bdry : pole ∉ half := by
  rintro ⟨w, -, h⟩
  exact OnePoint.coe_ne_infty w h

/-- A sub-arc of a simple chord which stays out of the half plane covers a real interval. -/
lemma bdry_interval {c : Curve} (hc : c.Simple) (hcl : c.trace ⊆ closure half) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ 1) (h : ∀ t ∈ Icc a b, c.run t ∉ half) :
    ∃ x y : ℝ, x < y ∧ ∀ z ∈ Ioo x y, ∃ t ∈ Icc a b, c.run t = pt z := by
  obtain ⟨a', b', haa, hab', hbb, hpole⟩ : ∃ a' b', a ≤ a' ∧ a' < b' ∧ b' ≤ b ∧ ∀ t ∈ Icc a' b', c.run t ≠ pole := by
    by_cases hp : ∃ t0 ∈ Icc a b, c.run t0 = pole
    · obtain ⟨t0, ht0, he⟩ := hp
      have uniq : ∀ t ∈ Icc a b, c.run t = pole → t = t0 := fun t ht h' =>
        hc ⟨ha.trans ht.1, ht.2.trans hb⟩ ⟨ha.trans ht0.1, ht0.2.trans hb⟩ (h'.trans he.symm)
      rcases le_or_gt t0 ((a + b) / 2) with h0 | h0
      · refine ⟨(a + 3 * b) / 4, b, by linarith, by linarith, le_rfl, fun t ht h' => ?_⟩
        have := uniq t ⟨by linarith [ht.1], ht.2⟩ h'
        linarith [ht.1]
      · refine ⟨a, (3 * a + b) / 4, le_rfl, by linarith, by linarith, fun t ht h' => ?_⟩
        have := uniq t ⟨ht.1, by linarith [ht.2]⟩ h'
        linarith [ht.2]
    · exact ⟨a, b, le_rfl, hab, le_rfl, fun t ht h' => hp ⟨t, ht, h'⟩⟩
  have hsub : Icc a' b' ⊆ Icc a b := Icc_subset_Icc haa hbb
  have hI : Icc a' b' ⊆ unitInterval := hsub.trans (Icc_subset_Icc ha hb)
  set X : ℝ → ℝ := fun t => (value (c.run t)).re with hX
  have hval : ∀ t ∈ Icc a' b', c.run t = pt (X t) := by
    intro t ht
    obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 (hpole t ht)
    have hv : value (c.run t) = w := by rw [← hw]; rfl
    have hwim : w.im = 0 := by
      have hcw : (pt w) ∈ closure half := by
        rw [show pt w = c.run t from hw]
        exact hcl ⟨t, hI ht, rfl⟩
      have h1 : w ∈ closure QuantumZipper.H := by
        have he : IsOpenEmbedding (pt : ℂ → Sph) := OnePoint.isOpenEmbedding_coe
        rw [he.isInducing.closure_eq_preimage_closure_image]
        exact hcw
      have h2 : w ∉ QuantumZipper.H := fun hw' => h t (hsub ht) ⟨w, hw', hw⟩
      have h3 : closure QuantumZipper.H ⊆ {z : ℂ | 0 ≤ z.im} :=
        closure_minimal (fun z (hz : 0 < z.im) => hz.le) (isClosed_le continuous_const Complex.continuous_im)
      exact le_antisymm (not_lt.1 h2) (h3 h1)
    rw [← hw]
    refine congrArg pt ?_
    rw [hX]
    simp only [hv]
    exact Complex.ext (by simp) (by simp [hwim])
  have hXc : ContinuousOn X (Icc a' b') := by
    have he : IsOpenEmbedding (pt : ℂ → Sph) := OnePoint.isOpenEmbedding_coe
    have h1 : ContinuousOn (fun t => ((X t : ℝ) : ℂ)) (Icc a' b') := by
      rw [he.isInducing.continuousOn_iff]
      exact (N17_2Window.continuous_run c).continuousOn.congr fun t ht => (hval t ht).symm
    exact (Complex.continuous_re.comp_continuousOn h1).congr fun t _ => (Complex.ofReal_re _).symm
  have hne : X a' ≠ X b' := by
    intro he
    have ha' : a' ∈ Icc a' b' := ⟨le_rfl, hab'.le⟩
    have hb' : b' ∈ Icc a' b' := ⟨hab'.le, le_rfl⟩
    exact hab'.ne (hc (hI ha') (hI hb') (by rw [hval a' ha', hval b' hb', he]))
  refine ⟨min (X a') (X b'), max (X a') (X b'), min_lt_max.2 hne, fun z hz => ?_⟩
  have hz' : z ∈ uIcc (X a') (X b') := Ioo_subset_Icc_self hz
  obtain ⟨t, ht, htz⟩ := intermediate_value_uIcc (by rwa [uIcc_of_le hab'.le]) hz'
  rw [uIcc_of_le hab'.le] at ht
  exact ⟨t, hsub ht, by rw [hval t ht, htz]⟩

/-- A chord which touches the boundary in no interval has no sub-arc outside the half plane. -/
lemma no_bdry_arc {c : Curve} (hc : c.Simple) (hcl : c.trace ⊆ closure half) (hL : noRealInterval c .left)
    (hR : noRealInterval c .right) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ¬ ∀ t ∈ Icc a b, c.run t ∉ half := by
  intro h
  obtain ⟨x, y, hxy, hz⟩ := bdry_interval hc hcl ha hab hb h
  have htr : Ioo x y ⊆ c.realTrace := by
    intro z hz'
    obtain ⟨t, ht, he⟩ := hz z hz'
    exact ⟨t, ⟨ha.trans ht.1, ht.2.trans hb⟩, he⟩
  have key : ∀ (s : IGBlueprint.Side), noRealInterval c s → ∀ u v : ℝ, u < v → Ioo u v ⊆ c.realTrace → Ioo u v ⊆ s.ray → False := by
    intro s hs u v huv h1 h2
    obtain ⟨z, hz⟩ := nonempty_Ioo.2 huv
    have : z ∈ interior (c.realTrace ∩ s.ray) := interior_maximal (subset_inter h1 h2) isOpen_Ioo hz
    rw [hs] at this
    exact this
  rcases lt_or_ge 0 y with hy | hy
  · refine key .right hR (max x 0) y (max_lt hxy hy) ((Ioo_subset_Ioo_left (le_max_left _ _)).trans htr) ?_
    intro z hz
    show 0 < Side.sign .right * z
    have : 0 < z := (le_max_right x 0).trans_lt hz.1
    simpa [Side.sign] using this
  · refine key .left hL x y hxy htr ?_
    intro z hz
    show 0 < Side.sign .left * z
    have : z < 0 := hz.2.trans_le hy
    simpa [Side.sign] using this

/-! ## The second ribbon is in the support of its chord -/

/-- Between two times of a path which is a reparametrisation of a simple path, equal values force a constant. -/
lemma between_fibre {g r : RawCurve} (h : matchCost g r = 0) (hr : Function.Injective r) {u v w : unitInterval}
    (huv : u ≤ v) (hvw : v ≤ w) (he : g u = g w) : g v = g u := by
  have hx : ∀ n : ℕ, ∃ e : unitInterval ≃o unitInterval, mc g r e < 1 / ((n : ℝ) + 1) := fun n =>
    exists_mc_lt (by rw [h]; positivity)
  choose e he' using hx
  have hlim : ∀ x, Tendsto (fun n => r (e n x)) atTop (𝓝 (g x)) := fun x => by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    rw [dist_comm]
    exact (dist_le_sdist _ _).trans ((le_mc g r (e n) x).trans (he' n).le)
  have hemb : IsClosedEmbedding r := r.continuous.isClosedEmbedding hr
  obtain ⟨s, hs⟩ : g u ∈ range r :=
    hemb.isClosed_range.mem_of_tendsto (hlim u) (.of_forall fun n => mem_range_self _)
  have htu : Tendsto (fun n => e n u) atTop (𝓝 s) := by
    rw [hemb.isInducing.tendsto_nhds_iff, hs]
    exact hlim u
  have htw : Tendsto (fun n => e n w) atTop (𝓝 s) := by
    rw [hemb.isInducing.tendsto_nhds_iff, hs, he]
    exact hlim w
  have htv : Tendsto (fun n => e n v) atTop (𝓝 s) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le htu htw (fun n => (e n).monotone huv) fun n => (e n).monotone hvw
  rw [← hs]
  exact tendsto_nhds_unique (hlim v) ((r.continuous.tendsto s).comp htv)

/-- Full support of the chordal law at the simple chords gives the model of a full ribbon in the support of its
reference. -/
theorem refSupport_of_first (p : PairParameters) (hp : p.good)
    (hFirst : ∀ A : Curve, A.Simple → IsChord half (pt 0) pole A → supportAt (chordal p.q p.word) A) :
    RefSupport p := by
  intro C R hv hfull ε hε
  obtain ⟨⟨hext, he0, he1⟩, hio, hcl, hef, hms, hm0, hm1, hmo⟩ := hv
  obtain ⟨⟨hopen, hends, c0, hc0s, hc0, hcm⟩, -, -⟩ := hfull
  set f := C.chart with hf
  have hfc : ContinuousOn f (closure half) := hext.2
  have hcc : IsCompact (closure half) := isClosed_closure.isCompact
  have hUo : IsOpen C.outer := hext.1.2.1.1
  have hmaps : MapsTo f half C.outer := hext.1.2.2.1.mapsTo
  have h0cl : pt 0 ∈ closure half := hc0.2.2 ⟨0, ⟨le_rfl, zero_le_one⟩, hc0.1⟩
  have h1cl : pole ∈ closure half := hc0.2.2 ⟨1, ⟨zero_le_one, le_rfl⟩, hc0.2.1⟩
  have hent : C.entry ∉ C.outer := by
    have := bdry_frontier hext h0cl zero_mem_bdry
    rw [he0, hUo.frontier_eq] at this
    exact this.2
  have hext' : C.exit ∉ C.outer := by
    have := bdry_frontier hext h1cl pole_mem_bdry
    rw [he1, hUo.frontier_eq] at this
    exact this.2
  -- the model, read through the chart
  have hr0 : ∀ u, c0.rep u ∈ closure half := fun u => hc0.2.2 (N17_2Chart.rep_mem_trace c0 u)
  set g : RawCurve := N17_2Chart.comp f c0.rep hfc hr0 with hg
  have hmodel : C.model = Curve.ofRaw g := by
    rw [← hcm]
    exact N17_2Chart.map_eq hcc hc0.2.2 hfc
  have hrep0 : c0.rep 0 = pt 0 := (N17_2Chart.run_coe c0 0).symm.trans hc0.1
  have hrep1 : c0.rep 1 = pole := (N17_2Chart.run_coe c0 1).symm.trans hc0.2.1
  have hg0 : g 0 = C.entry := by
    show f (c0.rep 0) = C.entry
    rw [hrep0, he0]
  have hg1 : g 1 = C.exit := by
    show f (c0.rep 1) = C.exit
    rw [hrep1, he1]
  have hmc : matchCost g C.model.rep = 0 := by
    rw [← CurveBorel.fd_ofRaw, ← hmodel, N17_2Chart.ofRaw_rep]
    exact dist_self C.model
  have hinj : Function.Injective C.model.rep := by
    intro a b hab
    refine Subtype.ext (hms a.2 b.2 ?_)
    rw [N17_2Chart.run_coe, N17_2Chart.run_coe, hab]
  have htr : C.model.trace = range g := by rw [hmodel, N19_2.trace_ofRaw]
  have hgin : ∀ u : unitInterval, g u ≠ C.entry → g u ≠ C.exit → g u ∈ C.model.openTrace := by
    intro u h0 h1
    obtain ⟨s, hs, hse⟩ : g u ∈ C.model.trace := htr ▸ mem_range_self u
    refine ⟨s, ⟨lt_of_le_of_ne hs.1 ?_, lt_of_le_of_ne hs.2 ?_⟩, hse⟩
    · rintro rfl
      exact h0 (hse.symm.trans hm0)
    · rintro rfl
      exact h1 (hse.symm.trans hm1)
  have hrun0 : ∀ t (ht : t ∈ unitInterval), f (c0.run t) = g ⟨t, ht⟩ := fun t ht =>
    congrArg f (N17_2Chart.run_coe c0 ⟨t, ht⟩)
  -- the interior of the model chord is in the half plane
  have harc : ∀ (a b : ℝ) (y : Sph), 0 ≤ a → a < b → b ≤ 1 → y ∉ C.outer →
      (∀ t (ht : t ∈ unitInterval), t ∈ Icc a b → g ⟨t, ht⟩ = y) → False := by
    intro a b y ha hab hb hy h
    have hI : Icc a b ⊆ unitInterval := Icc_subset_Icc ha hb
    obtain ⟨x, z, hxz, hz⟩ := bdry_interval hc0s hc0.2.2 ha hab hb fun t ht hh =>
      hy (by rw [← h t (hI ht) ht, ← hrun0 t (hI ht)]; exact hmaps hh)
    refine no_const hext hxz y fun v hv => ?_
    obtain ⟨t, ht, he⟩ := hz v hv
    rw [← he, hrun0 t (hI ht), h t (hI ht) ht]
  have hint : ∀ t ∈ Ioo (0 : ℝ) 1, c0.run t ∈ half := by
    intro t ht
    by_contra hn
    have htI : t ∈ unitInterval := Ioo_subset_Icc_self ht
    set u : unitInterval := ⟨t, htI⟩ with hu
    have hcl' : c0.run t ∈ closure half := hc0.2.2 ⟨t, htI, rfl⟩
    have hgu : g u ∉ C.outer := by
      have := bdry_frontier hext hcl' hn
      rw [hrun0 t htI, hUo.frontier_eq] at this
      exact this.2
    have : g u = C.entry ∨ g u = C.exit := by
      by_contra hc'
      rw [not_or] at hc'
      exact hgu (hio (hmo (hgin u hc'.1 hc'.2)))
    rcases this with h | h
    · refine harc 0 t C.entry le_rfl ht.1 ht.2.le hent fun s hs hsm => ?_
      have h0u : (0 : unitInterval) ≤ ⟨s, hs⟩ := hs.1
      have := between_fibre hmc hinj h0u (show (⟨s, hs⟩ : unitInterval) ≤ u from hsm.2) (hg0.trans h.symm)
      rw [this, hg0]
    · refine harc t 1 C.exit ht.1.le ht.2 le_rfl hext' fun s hs hsm => ?_
      have := between_fibre hmc hinj (show u ≤ ⟨s, hs⟩ from hsm.1) (show (⟨s, hs⟩ : unitInterval) ≤ 1 from hs.2)
        (h.trans hg1.symm)
      rw [this, h]
  -- near every point of the model chord the half plane goes into the inner region
  have hnear : ∀ q ∈ c0.trace, ∀ᶠ w in 𝓝 q, w ∈ half → f w ∈ C.inner := by
    rintro q ⟨s, hs, rfl⟩
    have h0e := eventually_nhdsWithin_iff.1 (eventually_sup.1 hends).1
    have h1e := eventually_nhdsWithin_iff.1 (eventually_sup.1 hends).2
    rcases hs.1.eq_or_lt with h0 | h0
    · rw [← h0, show c0.run 0 = pt 0 from hc0.1]
      exact h0e
    rcases hs.2.eq_or_lt with h1 | h1
    · rw [h1, show c0.run 1 = pole from hc0.2.1]
      exact h1e
    have hh : c0.run s ∈ half := hint s ⟨h0, h1⟩
    have hop : IsOpen half := OnePoint.isOpenEmbedding_coe.isOpenMap _ QuantumZipper.isOpen_H
    have hin : f (c0.run s) ∈ C.inner := by
      have hout : f (c0.run s) ∈ C.outer := hmaps hh
      have : f (c0.run s) ∈ C.model.openTrace := by
        rw [hrun0 s hs]
        refine hgin ⟨s, hs⟩ (fun h => hent ?_) fun h => hext' ?_
        · rw [← h, ← hrun0 s hs]; exact hout
        · rw [← h, ← hrun0 s hs]; exact hout
      exact hmo this
    have hat : ContinuousAt f (c0.run s) := hfc.continuousAt (mem_of_superset (hop.mem_nhds hh) subset_closure)
    filter_upwards [hat.preimage_mem_nhds (hopen.mem_nhds hin)] with w hw _ using hw
  set Z : Set Sph := closure (half ∩ f ⁻¹' C.innerᶜ) with hZ
  have hdis : Disjoint c0.trace Z := by
    rw [Set.disjoint_left]
    intro q hq hqZ
    obtain ⟨w, hw1, hw2⟩ := ((mem_closure_iff_frequently.1 hqZ).and_eventually (hnear q hq)).exists
    exact hw1.2 (hw2 hw1.1)
  obtain ⟨η, hη, hηd⟩ := hdis.exists_thickenings (N37_3.isCompact_trace c0) isClosed_closure
  obtain ⟨δ1, hδ1, hcomp⟩ := N17_2Chart.matchCost_comp_le hcc hfc (half_pos hε)
  set δ := min δ1 η with hδ
  -- the chordal law charges the chords near the model chord
  have hlam : 0 < lam p.q := by
    have := hp.1.1
    unfold lam InteractingSLE.sleLambda
    positivity
  have hl : -2 < p.left := by
    have : 0 < (p.r - p.d) / lam p.q := div_pos (sub_pos.2 hp.2.2) hlam
    unfold PairParameters.left
    linarith
  have hrr : -2 < p.right := by
    have : 0 < p.d / lam p.q := div_pos hp.2.1 hlam
    unfold PairParameters.right
    linarith
  have hw : p.word.legal := N15_5.legal_adjacent hl hrr
  obtain ⟨E, hEm, hEs, hE0⟩ := hFirst c0 hc0s hc0 δ (lt_min hδ1 hη)
  have hgood := N7_4.ae_simple_halfChord_legal (k := p.q) ⟨hp.1.1, hp.1.2.le⟩ hw
  obtain ⟨M, hMm, hMs, hM0⟩ := conull_part _ {c : Curve | c.Simple ∧ halfChord c} hgood
  have hae : AEMeasurable (fun c : Curve => c.map f) (chordal p.q p.word) :=
    N17_2Chart.aemeasurable_map hcc hfc (hgood.mono fun c hc => hc.2.2.2)
  have hDm : MeasurableSet {m : Curve | C.model.fd m < ε} := by
    rw [CurveBorel.ball_eq]
    exact Metric.isOpen_ball.measurableSet
  refine ⟨_, hDm, subset_rfl, ?_⟩
  show 0 < ((inChart f (chordal p.q p.word)).restrict {A | C.confined A}) {m | C.model.fd m < ε}
  rw [Measure.restrict_apply hDm]
  have hE' : 0 < chordal p.q p.word (E ∩ M) := by
    rw [measure_inter_conull hM0]
    exact hE0
  refine lt_of_lt_of_le hE' (le_trans (measure_mono ?_) (Measure.le_map_apply hae _))
  rintro c ⟨hcE, hcM⟩
  obtain ⟨-, hch⟩ := hMs hcM
  have hfd : c0.fd c < δ := hEs hcE
  have hr : ∀ u, c.rep u ∈ closure half := fun u => hch.2.2 (N17_2Chart.rep_mem_trace c u)
  have hmap : c.map f = Curve.ofRaw (N17_2Chart.comp f c.rep hfc hr) := N17_2Chart.map_eq hcc hch.2.2 hfc
  have hmcc : matchCost c0.rep c.rep < δ := by
    rw [← CurveBorel.fd_ofRaw, N17_2Chart.ofRaw_rep, N17_2Chart.ofRaw_rep]
    exact hfd
  refine ⟨?_, ?_, ?_, ?_⟩
  · show C.model.fd (c.map f) < ε
    rw [hmodel, hmap, CurveBorel.fd_ofRaw]
    exact (hcomp _ _ hr0 hr (hmcc.trans_le (min_le_left _ _))).trans_lt (half_lt_self hε)
  · show (c.map f).start = C.entry
    rw [hmap, N4_3Rep.start_ofRaw]
    show f (c.rep 0) = C.entry
    rw [show c.rep 0 = pt 0 from (N17_2Chart.run_coe c 0).symm.trans hch.1, he0]
  · show (c.map f).finish = C.exit
    rw [hmap, N4_3Rep.finish_ofRaw]
    show f (c.rep 1) = C.exit
    rw [show c.rep 1 = pole from (N17_2Chart.run_coe c 1).symm.trans hch.2.1, he1]
  · show (c.map f).openTrace ⊆ C.inner ∪ C.endFlanks
    have h1 : (c.map f).openTrace ⊆ (c.map f).trace := image_mono Ioo_subset_Icc_self
    refine h1.trans ?_
    rw [hmap, N19_2.trace_ofRaw]
    rintro _ ⟨u, rfl⟩
    show f (c.rep u) ∈ C.inner ∪ C.endFlanks
    set q := c.rep u with hq
    have hqcl : q ∈ closure half := hr u
    obtain ⟨e, he⟩ := exists_mc_lt (hmcc.trans_le (min_le_right _ _))
    have hqZ : q ∉ Z := by
      intro hqZ
      refine Set.disjoint_left.1 hηd ?_ (self_subset_thickening hη Z hqZ)
      refine Metric.mem_thickening_iff.2 ⟨c0.rep (e.symm u), N17_2Chart.rep_mem_trace c0 _, ?_⟩
      rw [dist_comm]
      have := (dist_le_sdist _ _).trans_lt ((le_mc c0.rep c.rep e (e.symm u)).trans_lt he)
      rwa [e.apply_symm_apply] at this
    have hop : IsOpen half := OnePoint.isOpenEmbedding_coe.isOpenMap _ QuantumZipper.isOpen_H
    have hqc : q ∈ closure (half ∩ f ⁻¹' C.inner) := by
      rw [_root_.mem_closure_iff]
      intro V hV hqV
      obtain ⟨w, ⟨hwV, hwZ⟩, hwh⟩ := _root_.mem_closure_iff.1 hqcl (V ∩ Zᶜ) (hV.inter isClosed_closure.isOpen_compl)
        ⟨hqV, hqZ⟩
      refine ⟨w, hwV, hwh, ?_⟩
      by_contra h
      exact hwZ (subset_closure ⟨hwh, h⟩)
    have hfq : f q ∈ closure C.inner := by
      have h2 : ContinuousWithinAt f (half ∩ f ⁻¹' C.inner) q :=
        (hfc q hqcl).mono (inter_subset_left.trans subset_closure)
      exact closure_mono (image_subset_iff.2 inter_subset_right) (h2.mem_closure_image hqc)
    by_cases hqh : q ∈ half
    · left
      by_contra h
      exact hqZ (subset_closure ⟨hqh, h⟩)
    · right
      by_contra h
      have h3 := bdry_frontier hext hqcl hqh
      rw [hUo.frontier_eq] at h3
      exact h3.2 (hcl ⟨hfq, h⟩)

/-! ## The two reference chords -/

lemma meas_hits {G : Set Sph} (hG : IsClosed G) : MeasurableSet {m : Curve | ∃ u : unitInterval, m.rep u ∈ G} := by
  have hC : IsClosed {q : RawCurve × unitInterval | q.1 q.2 ∈ G} := hG.preimage continuous_eval
  have h : IsClosed {p : RawCurve | ∃ u : unitInterval, p u ∈ G} := by
    have := isClosedMap_fst_of_compactSpace _ hC
    convert this using 1
    ext p
    simp only [mem_setOf_eq, mem_image, Prod.exists, exists_and_right, exists_eq_right]
  exact CurveRepMeasurable.measurable_rep h.measurableSet

/-- Curves with a sub-arc in the closed set `K` which is not a point. -/
lemma meas_arc {K : Set Sph} (hK : IsClosed K) : MeasurableSet {m : Curve | ∃ a b : unitInterval, a ≤ b ∧
    (∀ x ∈ Icc a b, m.rep x ∈ K) ∧ m.rep a ≠ m.rep b} := by
  set X : ℕ → Set RawCurve := fun n => {p | ∃ w : unitInterval × unitInterval, w.1 ≤ w.2 ∧
    (∀ s : unitInterval, p (projIcc 0 1 zero_le_one (w.1 + s * ((w.2 : ℝ) - w.1))) ∈ K) ∧
    1 / ((n : ℝ) + 1) ≤ dist (p w.1) (p w.2)} with hX
  have hXc : ∀ n, IsClosed (X n) := by
    intro n
    have hC : IsClosed {q : RawCurve × (unitInterval × unitInterval) | q.2.1 ≤ q.2.2 ∧
        (∀ s : unitInterval, q.1 (projIcc 0 1 zero_le_one (q.2.1 + s * ((q.2.2 : ℝ) - q.2.1))) ∈ K) ∧
        1 / ((n : ℝ) + 1) ≤ dist (q.1 q.2.1) (q.1 q.2.2)} := by
      refine (isClosed_le (by fun_prop) (by fun_prop)).inter (IsClosed.inter ?_ ?_)
      · have h : ∀ σ : unitInterval, IsClosed {q : RawCurve × (unitInterval × unitInterval) |
            q.1 (projIcc 0 1 zero_le_one (q.2.1 + σ * ((q.2.2 : ℝ) - q.2.1))) ∈ K} := by
          intro σ
          have h1 : Continuous fun q : RawCurve × (unitInterval × unitInterval) =>
              (q.2.1 : ℝ) + σ * ((q.2.2 : ℝ) - q.2.1) := by fun_prop
          have h2 : Continuous fun q : RawCurve × (unitInterval × unitInterval) =>
              (projIcc (0 : ℝ) 1 zero_le_one (q.2.1 + σ * ((q.2.2 : ℝ) - q.2.1)) : unitInterval) :=
            continuous_projIcc.comp h1
          have h3 : Continuous fun q : RawCurve × (unitInterval × unitInterval) =>
              q.1 (projIcc (0 : ℝ) 1 zero_le_one (q.2.1 + σ * ((q.2.2 : ℝ) - q.2.1))) :=
            continuous_eval.comp (continuous_fst.prodMk h2)
          exact hK.preimage h3
        refine cast (congrArg IsClosed ?_) (isClosed_iInter h)
        ext q
        exact mem_iInter
      · exact isClosed_le continuous_const
          ((continuous_eval.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).dist
            (continuous_eval.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))
    have := isClosedMap_fst_of_compactSpace _ hC
    convert this using 1
    ext p
    simp only [hX, mem_setOf_eq, mem_image, Prod.exists, exists_and_right, exists_eq_right]
  have e : {m : Curve | ∃ a b : unitInterval, a ≤ b ∧ (∀ x ∈ Icc a b, m.rep x ∈ K) ∧ m.rep a ≠ m.rep b} =
      Curve.rep ⁻¹' ⋃ n, X n := by
    ext m
    simp only [mem_setOf_eq, mem_preimage, mem_iUnion, hX]
    have hseg : ∀ a b : unitInterval, a ≤ b → ((∀ x ∈ Icc a b, m.rep x ∈ K) ↔
        ∀ s : unitInterval, m.rep (projIcc 0 1 zero_le_one (a + s * ((b : ℝ) - a))) ∈ K) := by
      intro a b hab
      have hab' : (a : ℝ) ≤ b := hab
      have hmem : ∀ s : unitInterval, (a : ℝ) + s * ((b : ℝ) - a) ∈ Icc (a : ℝ) b := fun s => by
        obtain ⟨s0, s1⟩ := s.2
        constructor <;> nlinarith
      have hI : ∀ s : unitInterval, (a : ℝ) + s * ((b : ℝ) - a) ∈ unitInterval := fun s =>
        ⟨a.2.1.trans (hmem s).1, (hmem s).2.trans b.2.2⟩
      constructor
      · intro h s
        rw [projIcc_of_mem zero_le_one (hI s)]
        exact h _ (hmem s)
      · intro h x hx
        have hx1 : (a : ℝ) ≤ x := hx.1
        have hx2 : (x : ℝ) ≤ b := hx.2
        rcases hab'.eq_or_lt with he | he
        · have : x = a := Subtype.ext (le_antisymm (hx2.trans he.ge) hx1)
          have h0 := h 0
          rw [projIcc_of_mem zero_le_one (hI 0)] at h0
          rw [this]
          convert h0 using 2
          exact Subtype.ext (by simp)
        have hs : ((x : ℝ) - a) / ((b : ℝ) - a) ∈ unitInterval :=
          ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩
        have h0 := h ⟨_, hs⟩
        rw [projIcc_of_mem zero_le_one (hI _)] at h0
        convert h0 using 2
        refine Subtype.ext ?_
        have : (b : ℝ) - a ≠ 0 := (sub_pos.2 he).ne'
        show (x : ℝ) = a + ((x : ℝ) - a) / ((b : ℝ) - a) * ((b : ℝ) - a)
        rw [div_mul_cancel₀ _ this]
        ring
    constructor
    · rintro ⟨a, b, hab, h, hne⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (dist_pos.2 hne)
      exact ⟨n, (a, b), hab, (hseg a b hab).1 h, hn.le⟩
    · rintro ⟨n, ⟨a, b⟩, hab, h, hd⟩
      exact ⟨a, b, hab, (hseg a b hab).2 h, dist_pos.1 (lt_of_lt_of_le (by positivity) hd)⟩
  rw [e]
  exact CurveRepMeasurable.measurable_rep (MeasurableSet.iUnion fun n => (hXc n).measurableSet)

/-- The chords of a chart which meet the boundary in no interval. -/
def goodChord (c : Curve) : Prop := c.Simple ∧ halfChord c ∧ noRealInterval c .left ∧ noRealInterval c .right

lemma ae_goodChord {q : ℝ} (hq : flowing q) {w : Word} (hw : w.legal) : ∀ᵐ c ∂chordal q w, goodChord c := by
  filter_upwards [N27_4.ae_noRealInterval_chordal hq hw .left, N27_4.ae_noRealInterval_chordal hq hw .right]
    with c h1 h2
  exact ⟨h1.1, h1.2.1, h1.2.2, h2.2.2⟩

/-- Confinement is measurable up to a null set for the image of a chordal law. -/
lemma confined_null (B : Ribbon) (hv : B.valid) (hopen : IsOpen B.inner) {q : ℝ} (hq : flowing q) {w : Word} (hw : w.legal) :
    NullMeasurableSet {A | B.confined A} (inChart B.chart (chordal q w)) := by
  obtain ⟨⟨hext, he0, he1⟩, hio, hcl, hef, hms, hm0, hm1, hmo⟩ := hv
  set f := B.chart with hf
  have hfc : ContinuousOn f (closure half) := hext.2
  have hcc : IsCompact (closure half) := isClosed_closure.isCompact
  have hUo : IsOpen B.outer := hext.1.2.1.1
  have hmaps : MapsTo f half B.outer := hext.1.2.2.1.mapsTo
  have hgood := ae_goodChord hq hw
  have hae : AEMeasurable (fun c : Curve => c.map f) (chordal q w) :=
    N17_2Chart.aemeasurable_map hcc hfc (hgood.mono fun c hc => hc.2.1.2.2)
  have h0cl : pt 0 ∈ closure half := by
    have : pt 0 ∈ closure half := by
      have he : IsOpenEmbedding (pt : ℂ → Sph) := OnePoint.isOpenEmbedding_coe
      have h0 : (0 : ℂ) ∈ closure QuantumZipper.H := by
        rw [show QuantumZipper.H = {z : ℂ | 0 < z.im} from rfl, Complex.closure_setOf_lt_im]
        exact le_of_eq Complex.zero_im.symm
      exact image_closure_subset_closure_image he.continuous (mem_image_of_mem _ h0)
    exact this
  have h1cl : pole ∈ closure half := by
    have hm : ∀ n : ℕ, pt (((n : ℝ) + 1) * Complex.I) ∈ half := fun n =>
      ⟨_, show 0 < ((((n : ℝ) + 1 : ℝ) : ℂ) * Complex.I).im by
        rw [Complex.im_ofReal_mul, Complex.I_im, mul_one]; positivity, by push_cast; rfl⟩
    have hinf : Tendsto (fun n : ℕ => (((n : ℝ) + 1 : ℝ) : ℂ) * Complex.I) atTop (cocompact ℂ) := by
      rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
      refine tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith
    have ht : Tendsto (fun n : ℕ => pt (((n : ℝ) + 1 : ℝ) * Complex.I)) atTop (𝓝 pole) := by
      have h := OnePoint.tendsto_coe_infty (X := ℂ)
      rw [coclosedCompact_eq_cocompact] at h
      exact h.comp hinf
    refine mem_closure_of_tendsto ht (.of_forall fun n => ?_)
    have := hm n
    push_cast at this ⊢
    exact this
  have hent : B.entry ∉ B.outer := by
    have := bdry_frontier hext h0cl zero_mem_bdry
    rw [he0, hUo.frontier_eq] at this
    exact this.2
  have hext' : B.exit ∉ B.outer := by
    have := bdry_frontier hext h1cl pole_mem_bdry
    rw [he1, hUo.frontier_eq] at this
    exact this.2
  have hendsOut : ∀ y ∈ B.endFlanks, y ∉ B.outer := fun y hy => by
    have := hef hy
    rw [hUo.frontier_eq] at this
    exact this.2
  have hstart : B.entry ∈ closure B.inner := by
    have h := (N17_2Window.continuous_run B.model).continuousOn (s := closure (Ioo (0 : ℝ) 1))
    have : B.model.run 0 ∈ closure (B.model.run '' Ioo 0 1) :=
      h.image_closure ⟨0, by rw [closure_Ioo zero_ne_one]; exact ⟨le_rfl, zero_le_one⟩, rfl⟩
    exact hm0 ▸ closure_mono hmo this
  have hfinish : B.exit ∈ closure B.inner := by
    have h := (N17_2Window.continuous_run B.model).continuousOn (s := closure (Ioo (0 : ℝ) 1))
    have : B.model.run 1 ∈ closure (B.model.run '' Ioo 0 1) :=
      h.image_closure ⟨1, by rw [closure_Ioo zero_ne_one]; exact ⟨zero_le_one, le_rfl⟩, rfl⟩
    exact hm1 ▸ closure_mono hmo this
  obtain ⟨F, hFc, hF⟩ := hUo.exists_iUnion_isClosed.imp fun F h => And.intro h.1 h.2.2.1
  set N : Set Curve := {m | ∃ a b : unitInterval, a ≤ b ∧ (∀ x ∈ Icc a b, m.rep x ∈ B.outerᶜ) ∧ m.rep a ≠ m.rep b}
    with hN
  set S' : Set Curve := {m | m.start = B.entry} ∩ {m | m.finish = B.exit} ∩ {m | m.trace ⊆ closure B.inner} ∩
    ⋂ n, {m : Curve | ∃ u : unitInterval, m.rep u ∈ F n ∩ B.innerᶜ}ᶜ with hS'
  have hNm : MeasurableSet N := meas_arc hUo.isClosed_compl
  -- a chord which meets the boundary in no interval has an image with no arc outside the disk
  have hN0 : inChart f (chordal q w) N = 0 := by
    show (chordal q w).map (fun c => c.map f) N = 0
    rw [Measure.map_apply_of_aemeasurable hae hNm]
    refine measure_eq_zero_iff_ae_notMem.2 (hgood.mono fun c hc hcN => ?_)
    obtain ⟨a, b, hab, harc, hne⟩ := hcN
    obtain ⟨hcs, hch, hcL, hcR⟩ := hc
    have hr : ∀ u, c.rep u ∈ closure half := fun u => hch.2.2 (N17_2Chart.rep_mem_trace c u)
    set g : RawCurve := N17_2Chart.comp f c.rep hfc hr with hg
    set m : Curve := c.map f with hm
    have hmg : m = Curve.ofRaw g := N17_2Chart.map_eq hcc hch.2.2 hfc
    have hmc : matchCost m.rep g = 0 := by
      rw [← CurveBorel.fd_ofRaw, ← hmg, N17_2Chart.ofRaw_rep]
      exact dist_self m
    have hx : ∀ n : ℕ, ∃ e : unitInterval ≃o unitInterval, mc m.rep g e < 1 / ((n : ℝ) + 1) := fun n =>
      exists_mc_lt (by rw [hmc]; positivity)
    choose e he' using hx
    have hd : ∀ n x, dist (m.rep x) (g (e n x)) ≤ 1 / ((n : ℝ) + 1) := fun n x =>
      (dist_le_sdist _ _).trans ((le_mc m.rep g (e n) x).trans (he' n).le)
    obtain ⟨⟨α, β⟩, -, φ, hφ, ht⟩ := (isCompact_univ (X := unitInterval × unitInterval)).tendsto_subseq
      (x := fun n => (e n a, e n b)) fun _ => mem_univ _
    have htα : Tendsto (fun n => e (φ n) a) atTop (𝓝 α) := (continuous_fst.tendsto _).comp ht
    have htβ : Tendsto (fun n => e (φ n) b) atTop (𝓝 β) := (continuous_snd.tendsto _).comp ht
    have h1n : Tendsto (fun n => 1 / ((φ n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
    have hlim : ∀ (x γ : unitInterval), Tendsto (fun n => e (φ n) x) atTop (𝓝 γ) → m.rep x = g γ := by
      intro x γ hγ
      have h2 : Tendsto (fun n => g (e (φ n) x)) atTop (𝓝 (m.rep x)) := by
        rw [tendsto_iff_dist_tendsto_zero]
        refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) h1n
        rw [dist_comm]
        exact hd _ _
      exact tendsto_nhds_unique h2 ((g.continuous.tendsto γ).comp hγ)
    have hαβ : α < β := by
      refine lt_of_le_of_ne (le_of_tendsto_of_tendsto' htα htβ fun n => (e (φ n)).monotone hab) fun h => hne ?_
      rw [hlim a α htα, hlim b β htβ, h]
    have hin : Ioo α β ⊆ {t | g t ∈ B.outerᶜ} := by
      intro t ht'
      have hev : ∀ᶠ n in atTop, (e (φ n)).symm t ∈ Icc a b := by
        filter_upwards [htα.eventually_lt_const ht'.1, htβ.eventually_const_lt ht'.2] with n h1 h2
        constructor
        · have := (e (φ n)).symm.monotone h1.le
          rwa [OrderIso.symm_apply_apply] at this
        · have := (e (φ n)).symm.monotone h2.le
          rwa [OrderIso.symm_apply_apply] at this
      have h3 : Tendsto (fun n => m.rep ((e (φ n)).symm t)) atTop (𝓝 (g t)) := by
        rw [tendsto_iff_dist_tendsto_zero]
        refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) h1n
        have := hd (φ n) ((e (φ n)).symm t)
        rwa [OrderIso.apply_symm_apply] at this
      exact hUo.isClosed_compl.mem_of_tendsto h3 (hev.mono fun n hn => harc _ hn)
    have hαβ' : (α : ℝ) < β := hαβ
    set a' : ℝ := (2 * α + β) / 3 with ha'
    set b' : ℝ := (α + 2 * β) / 3 with hb'
    have ha0 : 0 ≤ a' := by rw [ha']; linarith [α.2.1, β.2.1]
    have hb1 : b' ≤ 1 := by rw [hb']; linarith [α.2.2, β.2.2]
    refine no_bdry_arc hcs hch.2.2 hcL hcR ha0 (show a' < b' by rw [ha', hb']; linarith) hb1 fun t htt hh => ?_
    have htI : t ∈ unitInterval := ⟨ha0.trans htt.1, htt.2.trans hb1⟩
    have h4 : g ⟨t, htI⟩ ∈ B.outerᶜ := hin
      ⟨show (α : ℝ) < t by have := htt.1; rw [ha'] at this; linarith,
        show t < (β : ℝ) by have := htt.2; rw [hb'] at this; linarith⟩
    refine h4 ?_
    show f (c.rep ⟨t, htI⟩) ∈ B.outer
    rw [← N17_2Chart.run_coe c ⟨t, htI⟩]
    exact hmaps hh
  -- outside these curves, confinement is a measurable condition
  have hS'm : MeasurableSet S' := by
    refine (((N1_1.measurable_start (measurableSet_singleton _)).inter
      (N1_1.measurable_finish (measurableSet_singleton _))).inter (meas_in isClosed_closure)).inter
      (MeasurableSet.iInter fun n => (meas_hits ((hFc n).inter ?_)).compl)
    exact hopen.isClosed_compl
  have hsub : S' ⊆ {A | B.confined A} := by
    rintro m ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    refine ⟨h1, h2, fun y hy => ?_⟩
    obtain ⟨s, hs, rfl⟩ := hy
    have hsI : s ∈ unitInterval := Ioo_subset_Icc_self hs
    by_cases hin : m.run s ∈ B.inner
    · exact Or.inl hin
    refine Or.inr ?_
    by_contra hnf
    have hout : m.run s ∈ B.outer := hcl ⟨h3 ⟨s, hsI, rfl⟩, hnf⟩
    rw [← hF] at hout
    obtain ⟨n, hn⟩ := mem_iUnion.1 hout
    refine mem_iInter.1 h4 n ⟨⟨s, hsI⟩, ?_⟩
    rw [← N17_2Chart.run_coe m ⟨s, hsI⟩]
    exact ⟨hn, hin⟩
  have hsup : {A | B.confined A} ⊆ S' ∪ N := by
    rintro m ⟨h1, h2, h3⟩
    by_cases hmN : m ∈ N
    · exact Or.inr hmN
    refine Or.inl ?_
    have hopenTr : ∀ u : unitInterval, m.rep u ≠ B.entry → m.rep u ≠ B.exit → m.rep u ∈ m.openTrace := by
      intro u h4 h5
      refine ⟨u, ⟨lt_of_le_of_ne u.2.1 fun h => h4 ?_, lt_of_le_of_ne u.2.2 fun h => h5 ?_⟩,
        N17_2Chart.run_coe m u⟩
      · rw [← N17_2Chart.run_coe m u, ← h]
        exact h1
      · rw [← N17_2Chart.run_coe m u, h]
        exact h2
    have htrace : m.trace ⊆ closure B.inner := by
      rintro y ⟨s, hs, rfl⟩
      set u0 : unitInterval := ⟨s, hs⟩ with hu0
      rw [show m.run s = m.rep u0 from N17_2Chart.run_coe m u0]
      by_contra hn
      set T : Set unitInterval := {u | u ≤ u0 ∧ m.rep u ∈ closure B.inner} with hT
      have hTc : IsCompact T :=
        ((isClosed_le continuous_id continuous_const).inter
          (isClosed_closure.preimage m.rep.continuous)).isCompact
      have h0T : (0 : unitInterval) ∈ T :=
        ⟨u0.2.1, by rw [← N17_2Chart.run_coe m 0]; exact (show m.run 0 = B.entry from h1) ▸ hstart⟩
      obtain ⟨σ, hσT, hσ⟩ := hTc.exists_isGreatest ⟨_, h0T⟩
      have hσu : σ < u0 := lt_of_le_of_ne hσT.1 fun h => hn (h ▸ hσT.2)
      have hout : Ioc σ u0 ⊆ {u | m.rep u ∈ B.outerᶜ} := by
        intro u hu
        have hun : m.rep u ∉ closure B.inner := fun h => (not_le.2 hu.1) (hσ ⟨hu.2, h⟩)
        have hu' := hopenTr u (fun h => hun (h ▸ hstart)) fun h => hun (h ▸ hfinish)
        rcases h3 hu' with h | h
        · exact absurd (subset_closure h) hun
        · exact hendsOut _ h
      have hcl' : Icc σ u0 ⊆ {u | m.rep u ∈ B.outerᶜ} := by
        rw [← closure_Ioc hσu.ne]
        exact closure_minimal hout (hUo.isClosed_compl.preimage m.rep.continuous)
      refine hmN ⟨σ, u0, hσu.le, fun x hx => hcl' hx, fun h => hn ?_⟩
      exact h ▸ hσT.2
    refine ⟨⟨⟨h1, h2⟩, htrace⟩, mem_iInter.2 fun n => ?_⟩
    rintro ⟨u, huF, hui⟩
    have hout : m.rep u ∈ B.outer := by
      rw [← hF]
      exact mem_iUnion.2 ⟨n, huF⟩
    have hu' := hopenTr u (fun h => hent (h ▸ hout)) fun h => hext' (h ▸ hout)
    rcases h3 hu' with h | h
    · exact hui h
    · exact hendsOut _ h hout
  refine NullMeasurableSet.congr hS'm.nullMeasurableSet (HasSubset.Subset.eventuallyLE hsub |>.antisymm ?_)
  refine ae_le_set.2 (measure_mono_null (fun m hm => ?_) hN0)
  exact (hsup hm.1).resolve_left hm.2

theorem refPaths (p : PairParameters) (hp : p.good) : RefPaths p := by
  intro B hv hopen
  have hlam : 0 < lam p.q := by
    have := hp.1.1
    unfold lam InteractingSLE.sleLambda
    positivity
  have hl : -2 < p.left := by
    have : 0 < (p.r - p.d) / lam p.q := div_pos (sub_pos.2 hp.2.2) hlam
    unfold PairParameters.left
    linarith
  have hrr : -2 < p.right := by
    have : 0 < p.d / lam p.q := div_pos hp.2.1 hlam
    unfold PairParameters.right
    linarith
  have hw : p.word.legal := N15_5.legal_adjacent hl hrr
  have hcum : ∀ (s : IGBlueprint.Side) (r : ℝ), Word.bare.cum s r = 0 := fun s r => by
    cases s <;> exact Finset.sum_eq_zero fun i _ => Fin.elim0 i
  have hb : Word.bare.legal := by
    refine ⟨?_, fun s r _ => by rw [hcum]; norm_num⟩
    unfold Word.ordered InteractingSLE.IsOrderedForceWord
    exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  have hfin : ∀ w : Word, w.legal → IsFiniteMeasure (B.reference p.q w) := by
    intro w hw
    haveI := StageLaw.isProbabilityMeasure_chordal hp.1.1 hw.1
    unfold Ribbon.reference inChart
    infer_instance
  have hconf : ∀ w : Word, w.legal → ∀ᵐ m ∂B.reference p.q w, B.confined m := fun w hw =>
    ae_restrict_mem₀ (confined_null B hv hopen hp.1 hw)
  refine ⟨hfin _ hb, hfin _ hw, ?_, hconf _ hw⟩
  refine (hconf _ hb).and (ae_restrict_of_ae ?_)
  obtain ⟨⟨hext, he0, he1⟩, hio, hcl, hef, hms, hm0, hm1, hmo⟩ := hv
  set f := B.chart with hf
  have hfc : ContinuousOn f (closure half) := hext.2
  have hcc : IsCompact (closure half) := isClosed_closure.isCompact
  have hUo : IsOpen B.outer := hext.1.2.1.1
  have hmaps : MapsTo f half B.outer := hext.1.2.2.1.mapsTo
  have hgood := N27_4.ae_interior_chord (k := p.q) hp.1 hb fun s => ⟨0, le_rfl, fun x _ => hcum s _⟩
  have hae : AEMeasurable (fun c : Curve => c.map f) (chordal p.q .bare) :=
    N17_2Chart.aemeasurable_map hcc hfc (hgood.mono fun c hc => hc.2.1.2.2)
  have hO : MeasurableSet {m : Curve | m.openTrace ⊆ B.outer} := by
    have h : ∀ n : ℕ, IsOpen {g : RawCurve | MapsTo g
        {u : unitInterval | 1 / ((n : ℝ) + 2) ≤ u ∧ (u : ℝ) ≤ 1 - 1 / ((n : ℝ) + 2)} B.outer} := fun n =>
      ContinuousMap.isOpen_setOf_mapsTo
        ((isClosed_le continuous_const continuous_subtype_val).inter
          (isClosed_le continuous_subtype_val continuous_const)).isCompact hUo
    have e : {m : Curve | m.openTrace ⊆ B.outer} = Curve.rep ⁻¹' ⋂ n : ℕ, {g : RawCurve | MapsTo g
        {u : unitInterval | 1 / ((n : ℝ) + 2) ≤ u ∧ (u : ℝ) ≤ 1 - 1 / ((n : ℝ) + 2)} B.outer} := by
      ext m
      simp only [mem_setOf_eq, mem_preimage, mem_iInter]
      constructor
      · intro hm n u hu
        have h0 : 0 < 1 / ((n : ℝ) + 2) := by positivity
        exact hm ⟨u, ⟨h0.trans_le hu.1, hu.2.trans_lt (by linarith)⟩, N17_2Chart.run_coe m u⟩
      · rintro hm y ⟨s, hs, rfl⟩
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min hs.1 (sub_pos.2 hs.2))
        have h2 : 1 / ((n : ℝ) + 2) ≤ 1 / ((n : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) (by linarith)
        have h3 := (h2.trans_lt hn).le.trans (min_le_left _ _)
        have h4 := (h2.trans_lt hn).le.trans (min_le_right _ _)
        have hsI : s ∈ unitInterval := Ioo_subset_Icc_self hs
        rw [show m.run s = m.rep ⟨s, hsI⟩ from N17_2Chart.run_coe m ⟨s, hsI⟩]
        exact hm n ⟨h3, by show s ≤ 1 - 1 / ((n : ℝ) + 2); linarith⟩
    rw [e]
    exact CurveRepMeasurable.measurable_rep (MeasurableSet.iInter fun n => (h n).measurableSet)
  show ∀ᵐ m ∂(chordal p.q .bare).map (fun c => c.map f), m.openTrace ⊆ B.outer
  refine (ae_map_iff hae hO).2 (hgood.mono fun c hc => ?_)
  obtain ⟨hcs, hch, hint⟩ := hc
  have hr : ∀ u, c.rep u ∈ closure half := fun u => hch.2.2 (N17_2Chart.rep_mem_trace c u)
  set g : RawCurve := N17_2Chart.comp f c.rep hfc hr with hg
  have hmg : c.map f = Curve.ofRaw g := N17_2Chart.map_eq hcc hch.2.2 hfc
  have hrep0 : c.rep 0 = pt 0 := (N17_2Chart.run_coe c 0).symm.trans hch.1
  have hrep1 : c.rep 1 = pole := (N17_2Chart.run_coe c 1).symm.trans hch.2.1
  have hg0 : g 0 = B.entry := by
    show f (c.rep 0) = B.entry
    rw [hrep0, he0]
  have hg1 : g 1 = B.exit := by
    show f (c.rep 1) = B.exit
    rw [hrep1, he1]
  have hout : ∀ u : unitInterval, (u : ℝ) ∈ Ioo (0 : ℝ) 1 → g u ∈ B.outer := by
    intro u hu
    show f (c.rep u) ∈ B.outer
    rw [← N17_2Chart.run_coe c u]
    exact hmaps (hint hu)
  have hent : B.entry ∉ B.outer := by
    have := bdry_frontier hext (hch.2.2 ⟨0, ⟨le_rfl, zero_le_one⟩, hch.1⟩) zero_mem_bdry
    rw [he0, hUo.frontier_eq] at this
    exact this.2
  have hext' : B.exit ∉ B.outer := by
    have := bdry_frontier hext (hch.2.2 ⟨1, ⟨zero_le_one, le_rfl⟩, hch.2.1⟩) pole_mem_bdry
    rw [he1, hUo.frontier_eq] at this
    exact this.2
  have hne : B.entry ≠ B.exit := by
    intro h
    have h01 := hms ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
      (show B.model.run 0 = B.model.run 1 from hm0.trans (h.trans hm1.symm))
    exact zero_ne_one h01
  have hginj : Function.Injective g := by
    have hcase : ∀ u : unitInterval, u = 0 ∨ u = 1 ∨ (u : ℝ) ∈ Ioo (0 : ℝ) 1 := by
      intro u
      rcases u.2.1.eq_or_lt with h | h
      · exact Or.inl (Subtype.ext h.symm)
      rcases u.2.2.eq_or_lt with h' | h'
      · exact Or.inr (Or.inl (Subtype.ext h'))
      · exact Or.inr (Or.inr ⟨h, h'⟩)
    intro u v huv
    rcases hcase u with hu | hu | hu <;> rcases hcase v with hv | hv | hv
    · rw [hu, hv]
    · rw [hu, hv, hg0, hg1] at huv; exact absurd huv hne
    · rw [hu, hg0] at huv; exact absurd (huv ▸ hout v hv) hent
    · rw [hu, hv, hg0, hg1] at huv; exact absurd huv.symm hne
    · rw [hu, hv]
    · rw [hu, hg1] at huv; exact absurd (huv ▸ hout v hv) hext'
    · rw [hv, hg0] at huv; exact absurd (huv ▸ hout u hu) hent
    · rw [hv, hg1] at huv; exact absurd (huv ▸ hout u hu) hext'
    · have h1 : f (c.run u) = f (c.run v) := by
        rw [N17_2Chart.run_coe, N17_2Chart.run_coe]
        exact huv
      exact Subtype.ext (hcs u.2 v.2 (hext.1.2.2.1.injOn (hint hu) (hint hv) h1))
  have hms' : (c.map f).Simple := hmg ▸ N4_5B.simple_ofRaw fun u v h => hginj h
  have hstart : (c.map f).start = B.entry := by rw [hmg, N4_3Rep.start_ofRaw, hg0]
  have hfinish : (c.map f).finish = B.exit := by rw [hmg, N4_3Rep.finish_ofRaw, hg1]
  rintro y ⟨s, hs, rfl⟩
  have hsI : s ∈ unitInterval := Ioo_subset_Icc_self hs
  have htr : (c.map f).run s ∈ range g := by
    rw [← N19_2.trace_ofRaw, ← hmg]
    exact ⟨s, hsI, rfl⟩
  obtain ⟨u, hu⟩ := htr
  rw [← hu]
  refine hout u ⟨lt_of_le_of_ne u.2.1 fun h => ?_, lt_of_le_of_ne u.2.2 fun h => ?_⟩
  · have h' : u = 0 := Subtype.ext h.symm
    rw [h', hg0, ← hstart] at hu
    exact hs.1.ne' (hms' hsI ⟨le_rfl, zero_le_one⟩ hu.symm)
  · have h' : u = 1 := Subtype.ext h
    rw [h', hg1, ← hfinish] at hu
    exact hs.2.ne (hms' hsI ⟨zero_le_one, le_rfl⟩ hu.symm)

#print axioms recordMeasurable
#print axioms refSupport_of_first
#print axioms refPaths

end IGBlueprint.E3

end
end

/-! ### from rb/Stubs.lean -/
section
/-! # The stubs of node 78.1

`StubsAE` from the three facts of node 77.5 about the two random curves (the geometry of the first ray,
the tips off the second curve, the ordered lifts).  The two deterministic facts, that very early stubs are
apart and that single tips are read as `keepsStubs` reads them, are those of node 77.5 at real levels. -/


set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

attribute [-instance] IGBlueprint.curveTopology

namespace IGBlueprint.E3

/-- G. Stubs at very negative levels are apart (capacity normalisation: a deterministic bound). -/
theorem stubs_apart : ∀ s t : ℝ, s ≤ -3 → t ≤ -3 → ∀ A : Curve,
    stubGeometry A → stubGeometry (invertedReverse A) → singleEnds A s t →
    Disjoint (innerFill (retainedPair A s t).1) (outerFill (stubD (retainedPair A s t))) := by
  intro s t hs ht A h h' _
  have htr : ∀ C : Curve, stubGeometry C → ∀ u : ℝ,
      (orderedPrefix C u).trace = pt '' (coordinateRay C).trace u := fun C hC u =>
    Lib.N27_1.PrefixState.trace_prefixTo hC.2.1 u
  have hpole : ∀ K : Set ℂ, pole ∈ (pt '' K : Set Sph)ᶜ := by
    rintro K ⟨w, _, hw⟩
    exact OnePoint.coe_ne_infty w hw
  have key : ∀ C : Curve, stubGeometry C → ∀ u : ℝ, ∀ z ∈ innerFill (orderedPrefix C u),
      ∃ w : ℂ, z = pt w ∧ ‖w‖ ≤ 4 * Real.exp u := by
    intro C hC u z hz
    have hz' : z ∉ (coordinateRay C).domain u := by
      unfold innerFill at hz
      rw [htr C hC u] at hz
      exact hz
    have hzp : z ≠ pole := fun hp => hz' (hp ▸ mem_connectedComponentIn (hpole _))
    obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 hzp
    refine ⟨w, hw.symm, (Lib.KoebeAreaBound.generated_exterior_estimates hC.2.1 u).1 w ?_⟩
    change (w : Sph) ∉ _
    rw [hw]
    exact hz'
  refine Set.disjoint_left.2 fun z hz1 hz2 => ?_
  obtain ⟨a, ha, haN⟩ := key A h s z hz1
  set P := orderedPrefix (invertedReverse A) t with hP
  have hinv : Function.Involutive invert := Lib.SphereTopology.invert_invert
  let e : Sph ≃ₜ Sph :=
    { toEquiv := hinv.toPerm invert
      continuous_toFun := Lib.SphereTopology.continuous_invert
      continuous_invFun := Lib.SphereTopology.continuous_invert }
  have hinv_pt : ∀ w : ℂ, invert (pt w) = if w = 0 then pole else pt w⁻¹ := fun _ => rfl
  have hD : (invertedReverse P).trace = e '' P.trace := by
    show (P.rev.map invert).trace = invert '' P.trace
    rw [Lib.N30_2Trace.trace_map _ Lib.SphereTopology.continuous_invert, Lib.N14_1.trace_rev_eq]
  have hPp : pole ∈ (P.trace)ᶜ := by
    rw [hP, htr _ h' t]
    exact hpole _
  have hout : outerFill (invertedReverse P) = e '' innerFill P := by
    have h0 : (pt 0 : Sph) = e pole := rfl
    unfold outerFill innerFill
    rw [hD, ← e.image_compl, h0, ← e.image_connectedComponentIn hPp, ← e.image_compl]
  have hz3 : z ∈ e '' innerFill P := by
    rw [← hout]
    exact hz2
  obtain ⟨y, hy, hyz⟩ := hz3
  obtain ⟨w, hw, hwN⟩ := key _ h' t y hy
  have hyz' : invert (pt w) = pt a := by
    rw [← hw, ← ha]
    exact hyz
  rw [hinv_pt] at hyz'
  by_cases hw0 : w = 0
  · rw [if_pos hw0] at hyz'
    exact absurd hyz' (OnePoint.infty_ne_coe a)
  have haw : w⁻¹ = a := by
    rw [if_neg hw0] at hyz'
    exact OnePoint.coe_injective hyz'
  have h1 : (1 : ℝ) ≤ (4 * Real.exp s) * (4 * Real.exp t) := by
    have h2 : ‖a‖ * ‖w‖ = 1 := by
      rw [← haw, norm_inv, inv_mul_cancel₀ (norm_ne_zero_iff.2 hw0)]
    rw [← h2]
    exact mul_le_mul haN hwN (norm_nonneg _) (by positivity)
  have hs' : s ≤ -3 := hs
  have ht' : t ≤ -3 := ht
  have h3 : Real.exp s * Real.exp t ≤ Real.exp (-6) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  have h4 : (27 : ℝ) ≤ Real.exp 6 := by
    have h5 : (3 : ℝ) ≤ Real.exp 2 := by
      have := Real.add_one_le_exp (2 : ℝ)
      linarith
    have h6 : Real.exp 6 = Real.exp 2 * Real.exp 2 * Real.exp 2 := by
      rw [← Real.exp_add, ← Real.exp_add]
      norm_num
    rw [h6]
    nlinarith [mul_le_mul h5 h5 (by norm_num) (Real.exp_pos 2).le]
  have h7 : Real.exp (-6) * Real.exp 6 = 1 := by
    rw [← Real.exp_add]
    norm_num
  nlinarith [Real.exp_pos (-6), mul_le_mul_of_nonneg_left h4 (Real.exp_pos (-6)).le]

/-- A level of the ray has a time on the path: the clock of the ray is strictly increasing. -/
theorem stub_prefix (C : Curve) (h : stubGeometry C) (s : ℝ) : (orderedPrefix C s).Prefix C := by
  have hm : StrictMono ((coordinateRay C).capTime C) := h.2.2.2.1
  have h0 : ∀ u, 0 ≤ (coordinateRay C).capTime C u := fun u =>
    Real.sInf_nonneg fun t ht => ht.1.1
  have hpos : 0 < (coordinateRay C).capTime C s := (h0 (s - 1)).trans_lt (hm (by linarith))
  have hne : {t ∈ unitInterval | C.part 0 t = (coordinateRay C).prefixTo s}.Nonempty := by
    rcases Set.eq_empty_or_nonempty {t ∈ unitInterval | C.part 0 t = (coordinateRay C).prefixTo s} with he | hne
    · rw [PlaneRay.capTime, he, Real.sInf_empty] at hpos
      exact absurd hpos (lt_irrefl 0)
    · exact hne
  obtain ⟨t, ht, e⟩ := hne
  exact ⟨t, ht, e⟩

/-- K. On single tips the two stubs and the integer are those which `keepsStubs` reads. -/
theorem stubs_kept (A : Curve) (h1 : stubGeometry A) (h2 : stubGeometry (invertedReverse A))
    (s t : ℝ) (h : singleEnds A s t) :
    let w := retainedPair A s t
    w.1.Prefix A ∧ (stubD w).rev.Prefix A.rev ∧ A.visits w.1.finish = 1 ∧
      A.visits (stubD w).start = 1 ∧
      middleTurns A (A.firstTime {w.1.finish}) (A.firstTime {(stubD w).start}) = w.2.2 := by
  have hA : (coordinateRay A).generated := h1.2.1
  have hB : (coordinateRay (invertedReverse A)).generated := h2.2.1
  have hfin : (orderedPrefix A s).finish = pt ((coordinateRay A).η s) :=
    Lib.N27_1.PrefixState.finish_prefixTo hA s
  have hstart : (invertedReverse (orderedPrefix (invertedReverse A) t)).start
      = invert (pt ((coordinateRay (invertedReverse A)).η t)) := by
    have e1 : ∀ C : Curve, (invertedReverse C).start = invert C.finish := fun C => by
      unfold invertedReverse
      rw [Lib.N6_3OpeningSegment.map_start Lib.SphereTopology.continuous_invert, Lib.N31_6.start_rev]
    rw [e1]
    exact congrArg invert (Lib.N27_1.PrefixState.finish_prefixTo hB t)
  have hin : A.firstTime {(orderedPrefix A s).finish} = (coordinateRay A).capTime A s := by
    have e2 : {u | u ∈ unitInterval ∧ A.run u ∈ ({pt ((coordinateRay A).η s)} : Set Sph)}
        = {(coordinateRay A).capTime A s} := h.1
    have e3 : (coordinateRay A).capTime A s ∈ unitInterval := by
      have : (coordinateRay A).capTime A s ∈ A.times (pt ((coordinateRay A).η s)) := by
        rw [show A.times (pt ((coordinateRay A).η s)) = {(coordinateRay A).capTime A s} from h.1]; rfl
      exact this.1
    rw [hfin]
    unfold Curve.firstTime
    rw [e2, csInf_pair]
    exact inf_eq_right.2 e3.2
  have hout : A.firstTime {(invertedReverse (orderedPrefix (invertedReverse A) t)).start} = outerTime A t := by
    rw [hstart, outerTime]
  refine ⟨stub_prefix A h1 s,
    Lib.N77_5Stubs.invertedReverse_prefix (stub_prefix _ h2 t), ?_, ?_, ?_⟩
  · show A.visits (orderedPrefix A s).finish = 1
    rw [hfin]
    unfold Curve.visits
    rw [show A.times (pt ((coordinateRay A).η s)) = {(coordinateRay A).capTime A s} from h.1, Set.encard_singleton]
  · show A.visits (invertedReverse (orderedPrefix (invertedReverse A) t)).start = 1
    rw [hstart]
    have := Lib.N77_5Stubs.visits_invertedReverse (invertedReverse A) _ _ h.2.1
    rwa [Lib.N77_5Stubs.invertedReverse_invol] at this
  · show middleTurns A (A.firstTime {(orderedPrefix A s).finish})
      (A.firstTime {(invertedReverse (orderedPrefix (invertedReverse A) t)).start}) = (retainedPair A s t).2.2
    rw [hin, hout]
    rfl

/-- The stub geometry of both directions of the first curve (node 77.2). -/
def GeometryAE (P : Measure DirectedPair) : Prop :=
  ∀ᵐ x ∂P, x.1 ∈ properCurves ∧ stubGeometry x.1 ∧ stubGeometry (invertedReverse x.1)

/-- The tips of the first curve are not on the second one (node 77.5, `tips_free`). -/
def TipsFreeAE (P : Measure DirectedPair) (u : ℝ) : Prop :=
  ∀ s t : ℚ, ∀ᵐ x ∂P, singleEnds x.1 (u + s) (u + t) →
    (retainedPair x.1 (u + s) (u + t)).1.finish ∉ x.2.trace ∧
      (stubD (retainedPair x.1 (u + s) (u + t))).start ∉ x.2.trace

/-- The second curve runs between two ordered lifts of the first one (node 77.5, `lifts_ordered`). -/
def LiftsOrderedAE (P : Measure DirectedPair) : Prop :=
  ∀ᵐ x ∂P, orderedLifts (heldLift x.1) (relativeLift (heldLift x.1) x.2) x

theorem stubsAE (P : Measure DirectedPair) (u : ℝ) (hm : RetainedMeasurable P u) (hgeo : GeometryAE P)
    (htips : TipsFreeAE P u) (hlift : LiftsOrderedAE P) : StubsAE P u := by
  obtain ⟨N, hN⟩ := exists_nat_ge (u + 3)
  refine ⟨N, fun s t hs ht => ?_⟩
  have key : ∀ q : ℚ, q ≤ -(N : ℚ) → u + q ≤ -3 := by
    intro q hq
    have : (q : ℝ) ≤ -(N : ℝ) := by exact_mod_cast hq
    linarith
  filter_upwards [ae_restrict_of_ae hgeo, ae_restrict_of_ae (htips s t), ae_restrict_of_ae hlift,
    ae_restrict_mem₀ (hm s t).1] with x hg htip hl hx
  have k := stubs_kept x.1 hg.2.1 hg.2.2 (u + s) (u + t) hx
  have hfree := htip hx
  exact ⟨⟨k.1, k.2.1, k.2.2.1, k.2.2.2.1, hfree.1, hfree.2, k.2.2.2.2, hl⟩,
    stubs_apart _ _ (key s hs) (key t ht) x.1 hg.2.1 hg.2.2 hx⟩

#print axioms stubsAE

end IGBlueprint.E3

end
end

/-! ### from rb/Final.lean -/
section
/-! # `ribbon_supply` of node 78.1 from the pieces of other nodes

Every hypothesis below is the statement of a piece of another node, read at the levels `u+s`, `u+t`:
`RetainedMeasurable` (`retained_measurable`), `GeometryAE` (node 77.2), `TipsFreeAE` and `LiftsOrderedAE`
(node 77.5), `PairSupportAE` (node 77.5), `CellPositive` (node 77.4), and the first clause of node 77.3
(`First p.q p.left p.right`). -/


set_option autoImplicit false
noncomputable section

open MeasureTheory Set

namespace IGBlueprint.E3

theorem ribbon_supply_of_pieces (p : PairParameters) (P : Measure DirectedPair) (hp : p.good)
    (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u)
    (hm : RetainedMeasurable P u) (hgeo : GeometryAE P) (htips : TipsFreeAE P u) (hlift : LiftsOrderedAE P)
    (hpair : PairSupportAE p P u) (hcell : CellPositive p)
    (hFirst : ∀ A : Curve, A.Simple → IsChord half (pt 0) pole A → supportAt (chordal p.q p.word) A) :
    RibbonSupply p P u :=
  ribbon_supply_of_parts p P hp hP u hu hm (stubsAE P u hm hgeo htips hlift) hpair hcell (refPaths p hp)
    (refSupport_of_first p hp hFirst) recordMeasurable

#print axioms ribbon_supply_of_pieces

end IGBlueprint.E3

end
end

/-! ### from GoodTimes.lean -/
section
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.E3
open IGBlueprint IGBlueprint.Lib
variable (p : PairParameters) (P : Measure DirectedPair)

/-- Full support of the chordal law at the simple chords, from `N77_3Fin.first`. -/
theorem first_of_good (p : PairParameters) (hp : p.good) :
    ∀ A : Curve, A.Simple → IsChord half (pt 0) pole A → supportAt (chordal p.q p.word) A := by
  have hlam : 0 < lam p.q := div_pos Real.pi_pos (Real.sqrt_pos.2 hp.1.1)
  have hl : -2 < p.left := by
    have := div_pos (sub_pos.2 hp.2.2) hlam
    unfold PairParameters.left; linarith
  have hr : -2 < p.right := by
    have := div_pos hp.2.1 hlam
    unfold PairParameters.right; linarith
  exact IGBlueprint.Lib.N77_3Fin.first hp.1 hl hr

#print axioms first_of_good

/-- `good_times_pos`, from the ribbon supply. -/
theorem good_times_pos (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u)
    (hm : RetainedMeasurable P u) (hgeo : GeometryAE P) (htips : TipsFreeAE P u)
    (hpair : PairSupportAE p P u) (hcell : CellPositive p) :
    ∃ N : ℕ, ∀ s t : ℚ, s ≤ -(N : ℚ) → t ≤ -(N : ℚ) →
      ∀ B : Set (Curve × Curve × ℤ), MeasurableSet B →
        0 < (P.restrict {x | singleEnds x.1 (u + s) (u + t)}).map (fun x => retainedPair x.1 (u + s) (u + t)) B →
        0 < P.restrict {x | singleEnds x.1 (u + s) (u + t)}
          ((fun x => retainedPair x.1 (u + s) (u + t)) ⁻¹' B ∩ {x | ∃ I, goodTimes x I}) :=
  good_times_of_supply p P u
    (ribbon_supply_of_pieces p P hp hP u hu hm hgeo htips (ordered_ae p P hp hP u hu) hpair hcell (first_of_good p hp))

#print axioms good_times_pos
end IGBlueprint.E3

end
end

/-! ### from PiecesOpening.lean -/
section
/-! Root of `opening` (E6c of node 78.1, lem:openingmoves): five open pieces and, without further gaps, the statement. By
w1. The split follows the member of `Base` in tasks/78.1/MEMBER-Base.md: times on the two paths at which an auxiliary can
be attached; the two lenses, seeds and disks there; the support of one flow ray; the success conditions from these.

* `ordered_ae`: the two lifts are ordered. From `OrderedResampling` (disintegration). Writer.
* `good_times_pos`: paths only. Over every set of retained data of positive mass, a set of pairs of positive mass has
  good times. The paper's way (middle resampled given the stubs): the pair support of 77.5 (over 77.4; group L) gives
  positive probability to disjoint ribbons for the middle of the first line and the exterior part of the second, where the
  laws are equivalent to the references, whose lines are simple; on that event good times exist (one deterministic lemma).
  N is that of 77.5 (the two filled stubs are disjoint for s, t <= -N). No range of kappa is special.
* `place_of_times`: at good times the lens between the two colours above, and the one below, exist (Jordan domains,
  Caratheodory), and rational seeds, disks, log branches with a route to the own line. Planar topology.
* `ray_support`: the flow ray of the own angle follows a route and merges with the own line: 24.x, lem:openingmoves. Deep.
  It contains that `flowRayLaw` is a probability (same fact as `aux_kernel`).
* `base_of_place`: deterministic: the two observed lines, their region and a small arc at each attachment. -/


set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

/-! ### The pieces -/
variable (p : PairParameters) (P : Measure DirectedPair)

/-- The statement of `opening`. -/
theorem opening_of_pieces (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u)
    (hm : RetainedMeasurable P u) (hgeo : GeometryAE P) (htips : TipsFreeAE P u)
    (hpair : PairSupportAE p P u) (hcell : CellPositive p) :
    ∃ N : ℕ, ∀ s t : ℚ, s ≤ -(N : ℚ) → t ≤ -(N : ℚ) →
      ∀ B : Set (Curve × Curve × ℤ), MeasurableSet B →
        0 < (P.restrict {x | singleEnds x.1 (u + s) (u + t)}).map (fun x => retainedPair x.1 (u + s) (u + t)) B →
        0 < P.restrict {x | singleEnds x.1 (u + s) (u + t)}
          ((fun x => retainedPair x.1 (u + s) (u + t)) ⁻¹' B ∩
            {x | ∃ e : Exp, 0 < ((auxLaw p e x false).prod (auxLaw p e x true)) {γ | Base e x γ}}) := by
  obtain ⟨N, hN⟩ := good_times_pos p P hp hP u hu hm hgeo htips hpair hcell
  refine ⟨N, fun s t hs ht B hB hpos => ?_⟩
  refine lt_of_lt_of_le (hN s t hs ht B hB hpos) (measure_mono_ae ?_)
  have hJP : P.restrict {x | singleEnds x.1 (u + s) (u + t)} ≪ P :=
    Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  filter_upwards [hJP.ae_le hP.2.1, hJP.ae_le (ordered_ae p P hp hP u hu), hJP.ae_le (place_of_times p P hp hP u hu),
    hJP.ae_le (ray_support p P hp hP u hu)] with x hx ho hpl hs hmem
  obtain ⟨hxB, I, hI⟩ := hmem
  refine ⟨hxB, ?_⟩
  obtain ⟨e, he⟩ := hpl I hI
  have hprob : ∀ j, IsProbabilityMeasure (auxLaw p e x j) := by
    intro j
    unfold auxLaw
    split_ifs with h
    exacts [h.2, inferInstance]
  have := hprob false
  have := hprob true
  have hpos : 0 < ((auxLaw p e x false).prod (auxLaw p e x true))
      ({γ | rayGood e x I false γ} ×ˢ {γ | rayGood e x I true γ}) := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_pos (hs e I hI he false).ne' (hs e I hI he true).ne'
  have hsub : {γ | rayGood e x I false γ} ×ˢ {γ | rayGood e x I true γ} ⊆
      ⋃ A : Bool → ℚ × ℚ, {γ : Ray × Ray | Base (e.withArc A) x γ} := by
    rintro γ ⟨hf, ht⟩
    exact mem_iUnion.2 (base_of_place e x I hx.1 hx.2 ho hI (placeNear_place e x I he) γ (Bool.forall_bool.2 ⟨hf, ht⟩))
  have hex : ∃ A : Bool → ℚ × ℚ, 0 < ((auxLaw p e x false).prod (auxLaw p e x true))
      {γ | Base (e.withArc A) x γ} := by
    by_contra h
    simp only [not_exists, not_lt, nonpos_iff_eq_zero] at h
    exact hpos.ne' (measure_mono_null hsub (measure_iUnion_null h))
  obtain ⟨A, hA⟩ := hex
  exact ⟨e.withArc A, hA⟩

#print axioms opening_of_pieces

end IGBlueprint.E3

end
end

/-! ### from KernelProof.lean -/
section

section
/-! `experiments` of node 78.1 (lem:annobserver, IG.tex 35486-35720), parts E3-E6: the auxiliaries, the trial map, the open
statements and, without further gaps, `ExperimentsEndWell` (`Root81_2.lean, ebb5942ff60c). over BlockQ2
(`BlockQ2.lean, 9d92dccf5652).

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
* `geometry_ae`, `retained_measurable`: 77.2 (on main) and `OrderedResampling`. the author (`PairRoot).
* `ends_ae`: from `SingleTips`, `geometry_ae` and Lib/N78_Ends (proof of the author, `EndsAe.lean; not imported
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
  `Observed.cuts`: our E1 (Lib/N78_StubHull) gives the cut, our E2 (Lib/N78_CrossPath.crossing_of_lifts) the crossing from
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

/-! ### The cut -/

/-! ### The trial -/

/-! ### The source of one experiment -/

variable {p : PairParameters} {J : Measure DirectedPair} {e : Exp}

/-! ### The words of 81.2 (copied from `Root81_2.lean) -/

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
/-! `source_exists` (E3a) and `aux_kernel` (E6a) of node 78.1 from two named parts.

The auxiliary of a colour is a flow ray from the chart seed of its lens. So the whole matter is (A) the chart seed is a
measurable function of the two paths, and (B) the flow ray from a seed `u` of the upper half plane is a measurable function
of `u` and one uniform number. From these two, one jointly measurable sampler of the auxiliary is written down, and both
statements follow from it. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

variable (p : PairParameters) (P : Measure DirectedPair)

/-- The uniform number. -/
def unif : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)

instance : IsProbabilityMeasure unif := ⟨by simp [unif]⟩

/-- Law of the flow ray from the chart seed `u`, lens type `t`, colour `j`. -/
def rayLawAt (t j : Bool) (u : ℂ) : Measure Ray :=
  (maximal (Seed.flow p.q 0 0) (around hWin u)
    (fun w => lensMean (bankL p t) (bankR p t) (w + u) +
      rayAngle p t j * (Seed.flow p.q 0 0).σ)).map Prod.fst

theorem flowRayLaw_eq (e : Exp) (x : DirectedPair) (j : Bool) :
    flowRayLaw p e x j = rayLawAt p (e.side j) j (chartSeed e x j) := rfl

/-- The seed of an existing lens is a point of the upper half plane at height one. -/
theorem chartSeed_height (e : Exp) (x : DirectedPair) (j : Bool) (h : ∃ l, lensProp e x j l) :
    chartSeed e x j ∈ H ∧ (chartSeed e x j).im = 1 := by
  have hl : lensProp e x j (lensOf e x j) := Classical.epsilon_spec h
  obtain ⟨hinc, ⟨u, hu, h1, he⟩, -⟩ := hl
  have hv : (lensOf e x j).valid := by split at hinc <;> exact hinc.1
  have hs : chartSeed e x j ∈ H ∧ (lensOf e x j).liftMap (chartSeed e x j) = e.logSeed j :=
    Classical.epsilon_spec (p := fun u => u ∈ H ∧ (lensOf e x j).liftMap u = e.logSeed j) ⟨u, hu, he⟩
  obtain ⟨⟨-, -, hb, -, -⟩, -⟩ := hv
  have hm : ∀ z ∈ H, pt z ∈ half := fun z hz => mem_image_of_mem _ hz
  have heq : (pt ∘ unpack ∘ (lensOf e x j).chart) (pt (chartSeed e x j)) =
      (pt ∘ unpack ∘ (lensOf e x j).chart) (pt u) := congrArg pt (hs.2.trans he.symm)
  have hcu : chartSeed e x j = u := OnePoint.coe_injective (hb.injOn (hm _ hs.1) (hm u hu) heq)
  exact ⟨hs.1, by rw [hcu]; exact h1⟩

/-- PART B. A measurable sampler of the flow rays in the seeds at height one. -/
def RaySampler (t j : Bool) : Prop :=
  ∃ (G : Set ℂ) (F : ℂ × ℝ → Ray), MeasurableSet G ∧ Measurable F ∧
    ∀ u ∈ H, u.im = 1 → (u ∈ G ↔ IsProbabilityMeasure (rayLawAt p t j u)) ∧
      (u ∈ G → unif.map (fun r => F (u, r)) = rayLawAt p t j u)

/-- One measurable sampler of the auxiliary of a colour, in the paths and the number. -/
theorem aux_sampler (e : Exp) (j : Bool) (hA : SeedMeasurable P e j) (hB : RaySampler p (e.side j) j) :
    ∃ g : DirectedPair × ℝ → Ray, Measurable g ∧ ∀ᵐ x ∂ P, unif.map (fun r => g (x, r)) = auxLaw p e x j := by
  obtain ⟨hL, hs, -⟩ := hA
  obtain ⟨G, F, hG, hF, hFG⟩ := hB
  set Ls : Set DirectedPair := {x | ∃ l, lensProp e x j l} with hLs
  obtain ⟨L, -, hLm, hLe⟩ : ∃ L ⊇ Ls, MeasurableSet L ∧ L =ᵐ[P] Ls := hL.exists_measurable_superset_ae_eq
  set s := hs.mk _ with hsdef
  have hsm : Measurable s := hs.measurable_mk
  have hse : ∀ᵐ x ∂ P, x ∈ Ls → chartSeed e x j = s x := (ae_restrict_iff'₀ hL).1 hs.ae_eq_mk
  set D : Set DirectedPair := L ∩ s ⁻¹' G with hD
  have hDm : MeasurableSet D := hLm.inter (hsm hG)
  set g : DirectedPair × ℝ → Ray := fun z => if z.1 ∈ D then F (s z.1, z.2) else default with hg
  have hgm : Measurable g :=
    Measurable.ite (measurable_fst hDm) (hF.comp ((hsm.comp measurable_fst).prodMk measurable_snd))
      measurable_const
  refine ⟨g, hgm, ?_⟩
  filter_upwards [hse, hLe.mem_iff] with x h1 h3
  have hD' : x ∈ D ↔ (∃ l, lensProp e x j l) ∧ IsProbabilityMeasure (flowRayLaw p e x j) := by
    show x ∈ L ∧ s x ∈ G ↔ x ∈ Ls ∧ _
    rw [h3]
    refine and_congr_right fun hxs => ?_
    have hu : s x ∈ H ∧ (s x).im = 1 := h1 hxs ▸ chartSeed_height e x j hxs
    rw [flowRayLaw_eq, h1 hxs]
    exact (hFG _ hu.1 hu.2).1
  unfold auxLaw
  by_cases hx : x ∈ D
  · rw [if_pos (hD'.1 hx)]
    have hxs : x ∈ Ls := (hD'.1 hx).1
    have hu : s x ∈ H ∧ (s x).im = 1 := h1 hxs ▸ chartSeed_height e x j hxs
    have : (fun r => g (x, r)) = fun r => F (s x, r) := funext fun r => if_pos hx
    rw [this, (hFG _ hu.1 hu.2).2 hx.2, flowRayLaw_eq, h1 hxs]
  · rw [if_neg (fun h => hx (hD'.2 h))]
    have : (fun r => g (x, r)) = fun _ => default := funext fun r => if_neg hx
    rw [this, Measure.map_const, measure_univ, one_smul]

/-- The kernel of a sampler. -/
def samplerKernel (g : DirectedPair × ℝ → Ray) (hg : Measurable g) : Kernel DirectedPair Ray :=
  (Kernel.id ×ₖ Kernel.const DirectedPair unif).map g

theorem samplerKernel_apply (g : DirectedPair × ℝ → Ray) (hg : Measurable g) (x : DirectedPair) :
    samplerKernel g hg x = unif.map (fun r => g (x, r)) := by
  rw [samplerKernel, Kernel.map_apply _ hg, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
    Measure.dirac_prod, Measure.map_map hg measurable_prodMk_left]
  rfl

instance (g : DirectedPair × ℝ → Ray) (hg : Measurable g) : IsSFiniteKernel (samplerKernel g hg) := by
  unfold samplerKernel; infer_instance

theorem samplerKernel_markov (g : DirectedPair × ℝ → Ray) (hg : Measurable g) : IsMarkovKernel (samplerKernel g hg) :=
  Kernel.IsMarkovKernel.map _ hg

/-- E6a from the parts. -/
theorem aux_kernel_of_parts (e : Exp) (hA : ∀ j, SeedMeasurable P e j) (hB : ∀ t j, RaySampler p t j) :
    ∃ κ : Kernel DirectedPair (Ray × Ray), IsMarkovKernel κ ∧
      ∀ᵐ x ∂ P, κ x = (auxLaw p e x false).prod (auxLaw p e x true) := by
  obtain ⟨g0, hg0, h0⟩ := aux_sampler p P e false (hA _) (hB _ _)
  obtain ⟨g1, hg1, h1⟩ := aux_sampler p P e true (hA _) (hB _ _)
  have := samplerKernel_markov g0 hg0
  have := samplerKernel_markov g1 hg1
  refine ⟨samplerKernel g0 hg0 ×ₖ samplerKernel g1 hg1, inferInstance, ?_⟩
  filter_upwards [h0, h1] with x e0 e1
  rw [Kernel.prod_apply, samplerKernel_apply, samplerKernel_apply, e0, e1]

/-- E3a from the parts: the statement of `source_exists`. -/
theorem source_exists_of_parts (J : Measure DirectedPair) (hp : p.good) (hP : OrderedResampling p P)
    (hJ : J = P) (e : Exp) (hA : ∀ j, SeedMeasurable P e j) (hB : ∀ t j, RaySampler p t j) :
    Nonempty (Source p J e) := by
  have : IsProbabilityMeasure P := hP.1
  have : IsFiniteMeasure J := hJ ▸ inferInstance
  have hJP : J ≪ P := hJ ▸ Measure.AbsolutelyContinuous.rfl
  obtain ⟨g0, hg0, h0⟩ := aux_sampler p P e false (hA _) (hB _ _)
  obtain ⟨g1, hg1, h1⟩ := aux_sampler p P e true (hA _) (hB _ _)
  set Γ : DirectedPair × (ℝ × ℝ) → Ray × Ray := fun ω => (g0 (ω.1, ω.2.1), g1 (ω.1, ω.2.2)) with hΓ
  have hΓm : Measurable Γ :=
    (hg0.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
      (hg1.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  refine ⟨Source.ofPairs (J.prod (unif.prod unif)) Prod.fst Γ measurable_fst.aemeasurable hΓm.aemeasurable
    (by rw [Measure.map_fst_prod, measure_univ, one_smul]) fun B C hB' hC => ?_⟩
  have hS : MeasurableSet {ω : DirectedPair × (ℝ × ℝ) | ω.1 ∈ B ∧ Γ ω ∈ C} :=
    (measurable_fst hB').inter (hΓm hC)
  rw [Measure.prod_apply hS, ← lintegral_indicator hB']
  refine lintegral_congr_ae ?_
  filter_upwards [hJP.ae_le h0, hJP.ae_le h1] with x e0 e1
  by_cases hx : x ∈ B
  · have m0 : Measurable fun r => g0 (x, r) := hg0.comp measurable_prodMk_left
    have m1 : Measurable fun r => g1 (x, r) := hg1.comp measurable_prodMk_left
    rw [indicator_of_mem hx, ← e0, ← e1, Measure.map_prod_map unif unif m0 m1, Measure.map_apply (m0.prodMap m1) hC]
    congr 1
    ext r
    simp [hx, hΓ, Prod.map]
  · rw [indicator_of_notMem hx]
    have : Prod.mk x ⁻¹' {ω : DirectedPair × (ℝ × ℝ) | ω.1 ∈ B ∧ Γ ω ∈ C} = ∅ := by
      ext r
      simp [hx]
    rw [this, measure_empty]

end IGBlueprint.E3
end

section
/-! `RaySampler` of 78.1 from two facts on the half plane.

The auxiliary seen from its seed `u` is a flow ray in the window `H - u`, and by `RaySample` its law is the law of the flow
ray from `u` in the half plane with two boundary values. The first named part is the existence of that ray as a function of
the field (in the library); the second, measurability of its law in the seed, is the only new statement. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical unitInterval

namespace IGBlueprint.E3

open IGBlueprint.Lib.N28_2Fin (RayStd decR encR)

variable (p : PairParameters)

/-- Boundary value `L` on the negative half line and `R` on the positive one. -/
def twoSteps (L R : ℝ) : Steps := ⟨fun x => if x < 0 then L else R, {0}⟩

def seedSteps (t : Bool) : Steps := twoSteps (bankL p t) (bankR p t)

/-- PART H (in the library). The flow ray from `u` is a measurable function of the field, and its levels are continuous. -/
def HalfSupply (t j : Bool) : Prop :=
  IsProbabilityMeasure (seedSteps p t).law ∧ ∀ u ∈ H, u.im = 1 → HalfVersion p.q (rayAngle p t j) (seedSteps p t) u (halfRay p.q (rayAngle p t j) (seedSteps p t) u) ∧
    ∀ᵐ h ∂(seedSteps p t).law, ∀ n, halfRay p.q (rayAngle p t j) (seedSteps p t) u h n ∈ IGBlueprint.Lib.N22_1Fin.Good

/-- The law of the half plane flow ray from `u`. -/
def halfLaw (t j : Bool) (u : ℂ) : Measure Ray :=
  (seedSteps p t).law.map (halfRay p.q (rayAngle p t j) (seedSteps p t) u)

/-- PART M (new). The law of the flow ray is measurable in its seed. -/
def HalfLawMeasurable (t j : Bool) : Prop :=
  ∃ μ : ℂ → Measure Ray, Measurable μ ∧ ∀ u ∈ H, u.im = 1 → μ u = halfLaw p t j u

theorem twoSteps_valid (L R : ℝ) : (twoSteps L R).valid := fun y hy => by
  have hy0 : y ≠ 0 := fun h => hy (by simp [twoSteps, h])
  rcases lt_or_gt_of_ne hy0 with h | h
  · filter_upwards [Iio_mem_nhds h] with u hu
    show (if u < 0 then L else R) = (if y < 0 then L else R)
    rw [if_pos (show u < 0 from hu), if_pos h]
  · filter_upwards [Ioi_mem_nhds h] with u hu
    show (if u < 0 then L else R) = (if y < 0 then L else R)
    rw [if_neg (not_lt.2 (le_of_lt (show 0 < u from hu))), if_neg (not_lt.2 h.le)]

theorem twoSteps_mean (L R : ℝ) : EqOn (twoSteps L R).mean (lensMean L R) H := by
  have h := IGBlueprint.Lib.N25_6Fin.mean_spec (twoSteps_valid L R)
  intro z hz
  have h2 := IGBlueprint.Lib.N9_5Fin.two_mean (S := ((twoSteps L R).changes : Set ℝ)) (Finset.finite_toSet _) h
    (A := R) (B := L) (fun x hx => if_neg (not_lt.2 hx.le)) (fun x hx => if_pos hx) hz
  rw [h2]; rfl

theorem maximal_eqOn {s : Seed} {U : Window} {m m' : ℂ → ℝ} (h : ∀ z ∈ points U, m z = m' z) :
    maximal s U m = maximal s U m' := by
  have hP : ∀ V, ExitPrescription (U := U) s m V = ExitPrescription s m' V := fun V => by
    have h1 : ∀ φ : Test U, ∫ z, m z * φ z = ∫ z, m' z * φ z := fun φ => by
      congr 1; funext z
      by_cases hz : z ∈ points U
      · rw [h z hz]
      · rw [image_eq_zero_of_notMem_tsupport fun hm => hz (φ.tsupport_subset hm), mul_zero, mul_zero]
    have h2 : ∀ (e : PlaneRay) (t : ℝ) (ψ : ℂ → ℝ), tsupport ψ ⊆ points U →
        ψ * (e.mean s t - m) = ψ * (e.mean s t - m') := fun e t ψ hψ => by
      funext z
      show ψ z * (e.mean s t z - m z) = ψ z * (e.mean s t z - m' z)
      by_cases hz : z ∈ points U
      · rw [h z hz]
      · rw [image_eq_zero_of_notMem_tsupport fun hm => hz (hψ hm), zero_mul, zero_mul]
    have h3 : ∀ (e : PlaneRay) (t : ℝ) (M : Fld U), e.grounded s m t M ↔ e.grounded s m' t M := fun e t M => by
      unfold PlaneRay.grounded
      refine and_congr Iff.rfl (forall_congr' fun ψ => forall_congr' fun hψ => forall_congr' fun φ =>
        forall_congr' fun _ => ?_)
      have e1 : e.sourceTerm s t m ψ = e.sourceTerm s t m' ψ := by unfold PlaneRay.sourceTerm; rw [h2 e t ψ hψ.2.2.1]
      have e2 : against (m + ψ * (e.mean s t - m)) φ = against (m' + ψ * (e.mean s t - m')) φ := by
        unfold against
        rw [h2 e t ψ hψ.2.2.1]
        congr 1; funext z
        show (m z + _) * φ z = (m' z + _) * φ z
        by_cases hz : z ∈ points U
        · rw [h z hz]
        · rw [image_eq_zero_of_notMem_tsupport fun hm => hz (φ.tsupport_subset hm), mul_zero, mul_zero]
      rw [e1, e2]
    funext J
    unfold ExitPrescription GFF
    simp only [h1, h3]
  have h1 : ∀ V, exitJoint s m V U = exitJoint s m' V U := fun V => by
    unfold exitJoint; rw [hP]
  have h2 : Maximal s U m (exhauster U) = Maximal s U m' (exhauster U) := by
    funext J; unfold Maximal; simp only [h1]
  unfold maximal; rw [h2]

theorem isOpen_upper : IsOpen H := isOpen_lt continuous_const Complex.continuous_im

theorem hWin_ne_top : hWin ≠ ⊤ := fun h => by
  have h0 : (0 : ℂ) ∈ points hWin := by rw [h]; exact mem_univ _
  exact lt_irrefl (0 : ℝ) h0

theorem mem_H_of_mem_around {u w : ℂ} (hw : w ∈ points (around hWin u)) : w + u ∈ H := by
  have hT : hWin ≠ ⊤ := hWin_ne_top
  have ho : IsOpen {w : ℂ | w + u ∈ points hWin} := by
    refine IsOpen.preimage (continuous_id.add continuous_const) ?_
    exact hWin.isOpen
  have e : points (around hWin u) = {w : ℂ | w + u ∈ points hWin} := by
    unfold around
    rw [ite_eq_right hT]
    exact ho.interior_eq
  rw [e] at hw
  exact hw

/-- The law of the auxiliary seen from its seed is the law of the half plane ray. -/
theorem rayLawAt_eq (t j : Bool) (hH : HalfSupply p t j) {u : ℂ} (hu : u ∈ H) (h1 : u.im = 1) :
    rayLawAt p t j u = halfLaw p t j u := by
  obtain ⟨⟨hF, hR⟩, -⟩ := hH.2 u hu h1
  obtain ⟨-, -, hlaw⟩ := hR
  have hT : (Background.proper hWin (seedSteps p t).mean).U ≠ ⊤ := hWin_ne_top
  rw [ite_eq_right hT] at hlaw
  have e : maximal (Seed.flow p.q 0 0) (around hWin u)
      (fun w => lensMean (bankL p t) (bankR p t) (w + u) + rayAngle p t j * (Seed.flow p.q 0 0).σ) =
      maximal (Seed.flow p.q 0 0) (around hWin u)
        (fun w => (seedSteps p t).mean (w + u) + rayAngle p t j * (Seed.flow p.q 0 0).σ) :=
    maximal_eqOn fun w hw => by
      have := twoSteps_mean (bankL p t) (bankR p t) (mem_H_of_mem_around hw)
      show _ = (twoSteps (bankL p t) (bankR p t)).mean (w + u) + _
      rw [this]
  unfold rayLawAt halfLaw
  rw [e]
  have h2 : maximal (Seed.flow p.q 0 0) (around hWin u)
      (fun w => (seedSteps p t).mean (w + u) + rayAngle p t j * (Seed.flow p.q 0 0).σ) =
      (seedSteps p t).law.map (fun x => (halfRay p.q (rayAngle p t j) (seedSteps p t) u x,
        moveField (around hWin u) u (rayAngle p t j * (Seed.flow p.q 0 0).σ) x)) := hlaw.2.symm
  rw [h2, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable (by exact hlaw.1)]
  rfl

/-- **The sampler of 78.1**, from the two parts. -/
theorem raySampler_of_half (t j : Bool) (hH : HalfSupply p t j) (hM : HalfLawMeasurable p t j) : RaySampler p t j := by
  obtain ⟨μ, hμ, hμe⟩ := hM
  have henc : Measurable encR := IGBlueprint.Lib.N28_2Fin.measurable_encR
  set W : Set ℂ := {u | u ∈ H ∧ u.im = 1} with hW
  have hHm : MeasurableSet W :=
    isOpen_upper.measurableSet.inter (measurableSet_eq_fun Complex.measurable_im measurable_const)
  have hmap : Measurable fun u => (μ u).map encR := (Measure.measurable_map encR henc).comp hμ
  let κ : Kernel ℂ RayStd :=
    ⟨fun u => if u ∈ W then (μ u).map encR else Measure.dirac (encR default),
      Measurable.ite hHm hmap measurable_const⟩
  have hlawP : ∀ u ∈ W, IsProbabilityMeasure (seedSteps p t).law ∧
      Measurable (halfRay p.q (rayAngle p t j) (seedSteps p t) u) := fun u hu =>
    ⟨hH.1, (hH.2 u hu.1 hu.2).1.1⟩
  have hprob : ∀ u ∈ W, IsProbabilityMeasure (halfLaw p t j u) := fun u hu => by
    obtain ⟨h1, h2⟩ := hlawP u hu
    exact (Measure.isProbabilityMeasure_map_iff h2.aemeasurable).2 h1
  have : IsMarkovKernel κ := ⟨fun u => by
    show IsProbabilityMeasure (if u ∈ W then (μ u).map encR else Measure.dirac (encR default))
    split_ifs with hu
    · rw [hμe u hu.1 hu.2]
      have := hprob u hu
      exact (Measure.isProbabilityMeasure_map_iff henc.aemeasurable).2 this
    · infer_instance⟩
  have : Nonempty RayStd := ⟨encR default⟩
  obtain ⟨f, hf, hfm⟩ := Kernel.exists_measurable_map_eq_unitInterval κ
  have hproj : Measurable (Set.projIcc (0 : ℝ) 1 zero_le_one) := continuous_projIcc.measurable
  refine ⟨W, fun z => decR (f z.1 (Set.projIcc 0 1 zero_le_one z.2)), hHm, ?_, fun u huH h1 => ?_⟩
  · exact IGBlueprint.Lib.N28_2Fin.measurable_decR.comp
      (hf.comp (measurable_fst.prodMk (hproj.comp measurable_snd)))
  have hu : u ∈ W := ⟨huH, h1⟩
  have hlaw := rayLawAt_eq p t j hH huH h1
  refine ⟨iff_of_true hu (hlaw ▸ hprob u hu), fun _ => ?_⟩
  have hfu : Measurable (f u) := hf.comp measurable_prodMk_left
  have hdec : Measurable decR := IGBlueprint.Lib.N28_2Fin.measurable_decR
  have e1 : unif = (volume : Measure I).map ((↑) : I → ℝ) := by
    rw [unitInterval.measurePreserving_coe.map_eq]
    exact restrict_Ioo_eq_restrict_Icc
  have hm : Measurable fun r : ℝ => decR (f u (Set.projIcc 0 1 zero_le_one r)) :=
    hdec.comp (hfu.comp hproj)
  have e2 : ((fun r : ℝ => decR (f u (Set.projIcc 0 1 zero_le_one r))) ∘ ((↑) : I → ℝ)) = decR ∘ f u := by
    funext s
    simp only [Function.comp_apply, Set.projIcc_val]
  rw [e1, Measure.map_map hm measurable_subtype_coe, e2, ← Measure.map_map hdec hfu, hfm u, hlaw]
  show (if u ∈ W then (μ u).map encR else Measure.dirac (encR default)).map decR = halfLaw p t j u
  rw [if_pos hu, hμe u huH h1]
  obtain ⟨-, hF⟩ := hlawP u hu
  unfold halfLaw
  rw [Measure.map_map henc hF, Measure.map_map hdec (henc.comp hF)]
  refine Measure.map_congr ((hH.2 u huH h1).2.mono fun h hh => ?_)
  show decR (encR (halfRay p.q (rayAngle p t j) (seedSteps p t) u h)) = halfRay p.q (rayAngle p t j) (seedSteps p t) u h
  funext n
  exact IGBlueprint.Lib.N22_1Fin.rayDecode_rayCode (hh n)

end IGBlueprint.E3
end

section
/-! `RaySampler` of 78.1 for seeds at height one, with no further assumption.

For `u.im = 1` the window `H - u` is the fixed half plane `{Im w > -1}`, and only the jump of the boundary values moves with
`u.re`. The level laws are the constructed exit laws of node 22.1 (`Setup.law`): a fixed map of the pasted law of the plane
law and of the free field with the given mean. The mean enters the pasted law only through the free field, which is a
translate of the zero boundary field. So all level laws, hence the law of the ray, are measurable in `u.re`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real Classical unitInterval

namespace IGBlueprint.E3

open IGBlueprint QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm
  IGBlueprint.Lib.N21_3 IGBlueprint.Lib.N21_3Fin IGBlueprint.Lib.N22_1Fin
open IGBlueprint.Lib.N28_2Fin (RayStd decR encR)

/-! ### The pasted law on rectangles, and its dependence on the second law -/

section Glue

variable {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  [StandardBorelSpace Z] [Nonempty Z] {ν : Measure X} [IsProbabilityMeasure ν] {f : X → Y} {g : Z → Y}

theorem glue_prod {P : Measure Z} [IsProbabilityMeasure P] (hf : Measurable f) (hg : Measurable g)
    (hac : P.map g ≪ ν.map f) {A : Set X} {B : Set Z} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    glue ν P f g hf (A ×ˢ B) = ∫⁻ z in B, ((ν.restrict A).map f).rnDeriv (ν.map f) (g z) ∂ P := by
  have hw := isProb_weight (P := P) hf hg hac
  have hd : Measurable ((P.map g).rnDeriv (ν.map f)) := Measure.measurable_rnDeriv _ _
  have hq : Measurable (((ν.restrict A).map f).rnDeriv (ν.map f)) := Measure.measurable_rnDeriv _ _
  have hκ : Measurable fun y => condDistrib id g P y B := Kernel.measurable_coe _ hB
  have h1 : glue ν P f g hf (A ×ˢ B) = ∫⁻ y, (P.map g).rnDeriv (ν.map f) y * condDistrib id g P y B
      ∂((ν.restrict A).map f) := by
    unfold glue
    rw [Measure.compProd_apply_prod hA hB]
    have e : ∀ x, (condDistrib id g P).comap f hf x B = condDistrib id g P (f x) B := fun x => rfl
    simp only [e]
    have hdf : Measurable fun x => (P.map g).rnDeriv (ν.map f) (f x) := hd.comp hf
    have hκf : Measurable fun x => condDistrib id g P (f x) B := hκ.comp hf
    rw [setLIntegral_withDensity_eq_setLIntegral_mul ν hdf hκf hA]
    exact (lintegral_map (μ := ν.restrict A)
      (f := fun y => (P.map g).rnDeriv (ν.map f) y * condDistrib id g P y B) (hd.mul hκ) hf).symm
  have hle : (ν.restrict A).map f ≪ ν.map f :=
    (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).map hf
  have h2 : ∫⁻ y, (P.map g).rnDeriv (ν.map f) y * condDistrib id g P y B ∂((ν.restrict A).map f) =
      ∫⁻ y, ((ν.restrict A).map f).rnDeriv (ν.map f) y * condDistrib id g P y B ∂(P.map g) := by
    refine (lintegral_rnDeriv_mul hle (hd.mul hκ).aemeasurable).symm.trans
      (Eq.trans ?_ (lintegral_rnDeriv_mul hac (hq.mul hκ).aemeasurable))
    refine lintegral_congr fun y => ?_
    simp only [Pi.mul_apply]
    ring
  have h3 : ∫⁻ y, ((ν.restrict A).map f).rnDeriv (ν.map f) y * condDistrib id g P y B ∂(P.map g) =
      ∫⁻ z in B, ((ν.restrict A).map f).rnDeriv (ν.map f) (g z) ∂ P := by
    have hF : Measurable fun w : Y × Z =>
        ((ν.restrict A).map f).rnDeriv (ν.map f) w.1 * B.indicator (fun _ => (1 : ℝ≥0∞)) w.2 :=
      (hq.comp measurable_fst).mul ((measurable_const.indicator hB).comp measurable_snd)
    have hc := compProd_map_condDistrib (μ := P) (X := g) (Y := id) hg.aemeasurable aemeasurable_id
    have h4 := lintegral_map (μ := P) (g := fun z => (g z, id z)) hF (hg.prodMk measurable_id)
    rw [← hc, Measure.lintegral_compProd hF] at h4
    have h5 : ∀ y, ∫⁻ z, ((ν.restrict A).map f).rnDeriv (ν.map f) y * B.indicator (fun _ => (1 : ℝ≥0∞)) z
        ∂(condDistrib id g P y) = ((ν.restrict A).map f).rnDeriv (ν.map f) y * condDistrib id g P y B := fun y => by
      rw [lintegral_const_mul _ (measurable_const.indicator hB), lintegral_indicator_const hB, one_mul]
    simp only [h5] at h4
    rw [h4, ← lintegral_indicator hB]
    refine lintegral_congr fun z => ?_
    by_cases hz : z ∈ B
    · simp [hz]
    · simp [hz]
  rw [h1, h2, h3]

theorem measurable_glue {ι : Type} [MeasurableSpace ι] {P : ι → Measure Z} [∀ a, IsProbabilityMeasure (P a)]
    (hP : Measurable P) (hf : Measurable f) (hg : Measurable g) (hac : ∀ a, (P a).map g ≪ ν.map f) :
    Measurable fun a => glue ν (P a) f g hf := by
  have : ∀ a, IsProbabilityMeasure (glue ν (P a) f g hf) := fun a => by
    have := isProb_weight (P := P a) hf hg (hac a)
    unfold glue
    infer_instance
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure generateFrom_prod.symm isPiSystem_prod ?_
  rintro s ⟨A, hA, B, hB, rfl⟩
  have e : ∀ a, glue ν (P a) f g hf (A ×ˢ B) =
      ∫⁻ z, B.indicator (fun z => ((ν.restrict A).map f).rnDeriv (ν.map f) (g z)) z ∂(P a) := fun a => by
    rw [glue_prod hf hg (hac a) hA hB, lintegral_indicator hB]
  simp only [e]
  exact (Measure.measurable_lintegral ((Measure.measurable_rnDeriv _ _ |>.comp hg).indicator hB)).comp hP

end Glue

/-! ### The means and the free fields -/

variable (p : PairParameters) (t j : Bool)

/-- The fixed window of all seeds at height one. -/
abbrev hW1 : Window := around hWin Complex.I

/-- The mean of the field seen from the seed `a + i`. -/
def mA (a : ℝ) : ℂ → ℝ := fun w =>
  lensMean (bankL p t) (bankR p t) (w + ((a : ℂ) + Complex.I)) + rayAngle p t j * (Seed.flow p.q 0 0).σ

theorem proper_mA (a : ℝ) : properData hW1 (mA p t j a) := by
  have h := IGBlueprint.Lib.N27_1.properData_aroundI 0
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun w hw => ?_⟩
  have hw' : -1 < w.im := IGBlueprint.Lib.N27_1.mem_aroundI.1 hw
  have hs : w + ((a : ℂ) + Complex.I) ∈ Complex.slitPlane := by
    refine Complex.mem_slitPlane_iff.2 (Or.inr (ne_of_gt ?_))
    simp only [Complex.add_im, Complex.ofReal_im, Complex.I_im]
    linarith
  have hf : AnalyticAt ℂ (fun z => (((bankL p t - bankR p t) / π : ℝ) : ℂ) * Complex.log (z + ((a : ℂ) + Complex.I)) +
      ((bankR p t + rayAngle p t j * (Seed.flow p.q 0 0).σ : ℝ) : ℂ) * Complex.I) w :=
    (analyticAt_const.mul (AnalyticAt.clog (f := fun z => z + ((a : ℂ) + Complex.I))
      (analyticAt_id.add analyticAt_const) hs)).add analyticAt_const
  have e : mA p t j a = fun z => ((((bankL p t - bankR p t) / π : ℝ) : ℂ) * Complex.log (z + ((a : ℂ) + Complex.I)) +
      ((bankR p t + rayAngle p t j * (Seed.flow p.q 0 0).σ : ℝ) : ℂ) * Complex.I).im := by
    funext z
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.log_im, Complex.I_re,
      Complex.I_im, mul_zero, zero_mul, add_zero, mul_one]
    unfold mA lensMean
    ring
  rw [e]
  exact hf.harmonicAt_im

/-- The free field with mean `mA a` is the zero boundary field plus `mA a`, so its law is measurable in `a`. -/
theorem measurable_gff_mA : Measurable fun a => gffLaw hW1 (mA p t j a) := by
  have hZ : ZBAdmissible hW1 := (proper_mA p t j 0).1.2
  have hloc : ∀ a, LocallyIntegrableOn (mA p t j a) (points hW1) := fun a =>
    locallyIntegrableOn_of_proper (proper_mA p t j a)
  set P0 : Measure (Fld hW1) := gffLaw hW1 (fun _ => 0)
  have hP0 : IsProbabilityMeasure P0 := IGBlueprint.Lib.N25_2.isProbabilityMeasure_gffLaw hZ locallyIntegrableOn_zero
  have e : ∀ a, gffLaw hW1 (mA p t j a) = P0.map fun T => T + regular hW1 (mA p t j a) := fun a => by
    refine (gff_map_eq (proper_mA p t j a) (P := P0) (h := fun T => T + regular hW1 (mA p t j a)) ?_).symm
    refine (IGBlueprint.Lib.N25_2.gff_iff (hloc a)).2 ⟨hP0, IGBlueprint.Lib.N25_2.measurable_add_fld _, ?_⟩
    simp only [add_sub_cancel_right]
    exact IGBlueprint.Lib.N25_2.isZeroBoundaryGFF_gffLaw_zero hZ
  have hm : Measurable (Function.uncurry fun (a : ℝ) (z : ℂ) => mA p t j a z) := by
    unfold mA lensMean Function.uncurry
    exact ((measurable_const.add (measurable_const.mul
      ((Complex.measurable_arg.comp (measurable_snd.add ((Complex.measurable_ofReal.comp measurable_fst).add
        measurable_const))).div_const _))).add measurable_const)
  have hreg : Measurable fun a => regular hW1 (mA p t j a) := by
    refine measurable_distOn_iff.2 fun φ => ?_
    have h1 : (fun a => regular hW1 (mA p t j a) φ) = fun a => ∫ z, mA p t j a z * φ z := by
      funext a
      exact IGBlueprint.Lib.N25_2.regular_apply (hloc a) φ
    rw [h1]
    have h2 : Measurable (Function.uncurry fun (a : ℝ) (z : ℂ) => mA p t j a z * φ z) :=
      hm.mul (φ.continuous.measurable.comp measurable_snd)
    exact (h2.stronglyMeasurable.integral_prod_right (ν := volume)).measurable
  have hadd : Measurable fun x : ℝ × Fld hW1 => x.2 + regular hW1 (mA p t j x.1) :=
    measurable_distOn_iff.2 fun φ => ((measurable_distOn_apply φ).comp measurable_snd).add
      ((measurable_distOn_apply φ).comp (hreg.comp measurable_fst))
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  have h3 : ∀ a, gffLaw hW1 (mA p t j a) s =
      P0 (Prod.mk a ⁻¹' ((fun x : ℝ × Fld hW1 => x.2 + regular hW1 (mA p t j x.1)) ⁻¹' s)) := fun a => by
    rw [e a, Measure.map_apply (IGBlueprint.Lib.N25_2.measurable_add_fld _) hs]
    rfl
  simp only [h3]
  exact measurable_measure_prodMk_left (hadd hs)

/-! ### The level laws -/

theorem level (hp : p.good) {V : Window} (hV : exitWindow V hW1) :
    Measurable (fun a => (exitJoint (Seed.flow p.q 0 0) (mA p t j a) V hW1).map Prod.fst) ∧
      ∀ a, IsProbabilityMeasure ((exitJoint (Seed.flow p.q 0 0) (mA p t j a) V hW1).map Prod.fst) ∧
        ∀ᵐ γ ∂((exitJoint (Seed.flow p.q 0 0) (mA p t j a) V hW1).map Prod.fst), γ ∈ Good := by
  set s := Seed.flow p.q 0 0 with hsdef
  have hs : s.good := IGBlueprint.Lib.N26_1Fin.flow_good p.q hp.1
  obtain ⟨O, hO, hVO⟩ := exists_outer (proper_mA p t j 0) hV
  obtain ⟨T, M₀, S0⟩ := exists_setup hs (proper_mA p t j 0) hV.1 hO.2.2 hVO
  have S : ∀ a, Setup s (entrance s) (mA p t j a) V O hW1 T M₀ := fun a =>
    ⟨S0.hp, S0.hJ, S0.hsnd, S0.hcan, proper_mA p t j a, S0.hOU, S0.h0, S0.hVO, S0.h0V, S0.hT0, S0.hleave, S0.base⟩
  have := S0.hJ.1
  have hJ : ∀ a, exitJoint s (mA p t j a) V hW1 = (S a).law := fun a =>
    (eq_exitJoint (uniqueExit s hs hW1 _ (proper_mA p t j a) V hV) (S a).prescription).symm
  -- the integer, measurably and without the mean
  have h1 : ∀ k, AEMeasurable (fun x => M₀ x (nearTest k)) (entrance s) := fun k =>
    ((mean_aesm (F := hist fun _ => T) S0.base.green _).mono (fst_le (ν := entrance s) fun _ => T)).aemeasurable
  let lv : PlanePair s × Fld hW1 → ℤ := fun x =>
    nIdx s.r (fun k => x.2 (toW hW1 (nearTest k)) - (h1 k).mk _ x.1) + (0 - turn (x.1.1.U T))
  have hlv : Measurable lv := by
    have h2 : Measurable fun x : PlanePair s × Fld hW1 =>
        nIdx s.r (fun k => x.2 (toW hW1 (nearTest k)) - (h1 k).mk _ x.1) :=
      (measurable_nIdx s.r).comp (measurable_pi_iff.2 fun k =>
        ((measurable_distOn_apply _).comp measurable_snd).sub ((h1 k).measurable_mk.comp measurable_fst))
    have h3 : Measurable fun x : PlanePair s × Fld hW1 => 0 - turn (x.1.1.U T) :=
      (measurable_of_countable fun n : ℤ => 0 - n).comp ((measurable_turnAt T).comp measurable_fst.fst)
    exact (measurable_of_countable fun y : ℤ × ℤ => y.1 + y.2).comp (h2.prodMk h3)
  let Ψ : PlanePair s × Fld hW1 → PlaneRay := fun x => onGood (fun e => e.exitRay V) (x.1.1.addIndex (lv x))
  have hΨ : Measurable Ψ := (measurable_onGood (measurable_exitRay V)).comp
    (measurable_addIndexP.comp (hlv.prodMk measurable_fst.fst))
  have hlaw : ∀ a, (exitJoint s (mA p t j a) V hW1).map Prod.fst = (S a).Q.map Ψ := fun a => by
    rw [hJ a]
    unfold Setup.law
    rw [Measure.map_map measurable_fst (S a).measurable_pairMap]
    refine Measure.map_congr ?_
    have h4 : ∀ᵐ x ∂(entrance s), ∀ k, M₀ x (nearTest k) = (h1 k).mk _ x :=
      ae_all_iff.2 fun k => (h1 k).ae_eq_mk
    filter_upwards [(S a).pairMap_eq, (S a).ae_of_plane h4, (S a).ae_of_plane (S a).ae_good_plane] with x e1 e2 e3
    have e4 : lv x = lvl T M₀ x := by
      show nIdx s.r _ + _ = nIdx s.r _ + _
      congr 2
      funext k
      rw [e2 k]
    show ((S a).pairMap x).1 = Ψ x
    rw [e1]
    show (x.1.1.addIndex (lvl T M₀ x)).exitRay V = onGood (fun e => e.exitRay V) (x.1.1.addIndex (lv x))
    rw [e4, onGood_eq (IGBlueprint.Lib.N26_1Fin.good_addIndex e3 _)]
  have hQ : Measurable fun a => (S a).Q := by
    have : StandardBorelSpace (Fld hW1) := LQGMetric.standardBorelSpace_distOn hW1
    have : Nonempty (Fld hW1) := ⟨0⟩
    have hle : O ≤ hW1 := subset_closure.trans hO.2.2.2
    have hP : ∀ a, IsProbabilityMeasure (gffLaw hW1 (mA p t j a)) := fun a =>
      IGBlueprint.Lib.N25_2.isProbabilityMeasure_gffLaw (proper_mA p t j a).1.2
        (locallyIntegrableOn_of_proper (proper_mA p t j a))
    exact measurable_glue (ν := entrance s) (measurable_gff_mA p t j) (IGBlueprint.Lib.N22_1Fin.measurable_pr (p := s) (O := O) S0.hp)
      (measurable_rd hle) fun a => (paste_equiv S0.hp S0.hsnd (proper_mA p t j a) S0.hOU ⟨0, S0.h0⟩).1
  refine ⟨?_, fun a => ⟨?_, ?_⟩⟩
  · simp only [hlaw]
    exact (Measure.measurable_map Ψ hΨ).comp hQ
  · have := (S a).prob_law
    rw [hJ a]
    exact (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 this
  · rw [hJ a]
    exact (ae_map_iff measurable_fst.aemeasurable IGBlueprint.Lib.N22_1Fin.measurableSet_good).2
      (ae_good (S a).prescription)

/-! ### The law of the ray -/

/-- The law of the flow ray seen from `a + i`. -/
def rayA (a : ℝ) : Measure Ray := (maximal (Seed.flow p.q 0 0) hW1 (mA p t j a)).map Prod.fst

/-- The ray of level `i` from the ray of level `i + k`. -/
def down (V : ℕ → Window) : ℕ → ℕ → PlaneRay → PlaneRay
  | 0, _ => id
  | k + 1, i => onGood (fun e => e.exitRay (V i)) ∘ down V k (i + 1)

theorem measurable_down (V : ℕ → Window) : ∀ k i, Measurable (down V k i)
  | 0, _ => measurable_id
  | k + 1, i => (measurable_onGood (measurable_exitRay (V i))).comp (measurable_down V k (i + 1))

theorem eq_down {V : ℕ → Window} {γ : Ray} (h : ∀ i, onGood (fun e => e.exitRay (V i)) (γ (i + 1)) = γ i) :
    ∀ k i, γ i = down V k i (γ (i + k))
  | 0, _ => rfl
  | k + 1, i => by
    have h1 := eq_down h k (i + 1)
    rw [show i + 1 + k = i + (k + 1) by omega] at h1
    show γ i = onGood (fun e => e.exitRay (V i)) (down V k (i + 1) (γ (i + (k + 1))))
    rw [← h1, h i]

theorem ray_family (hp : p.good) : (Measurable fun a => rayA p t j a) ∧
    ∀ a, IsProbabilityMeasure (rayA p t j a) ∧ ∀ᵐ γ ∂(rayA p t j a), ∀ n, γ n ∈ Good := by
  set s := Seed.flow p.q 0 0 with hsdef
  have hs : s.good := IGBlueprint.Lib.N26_1Fin.flow_good p.q hp.1
  set V := exhauster hW1 with hVdef
  have hW : Exhausts hW1 V := Classical.epsilon_spec (exists_exhausts_of_proper (proper_mA p t j 0))
  have hM : ∀ a, Maximal s hW1 (mA p t j a) V (maximal s hW1 (mA p t j a)) := fun a => by
    have hE : ∀ V', exitWindow V' hW1 → ∃ J : Measure (ExitPair hW1), ExitPrescription s (mA p t j a) V' J :=
      fun V' hV' => by
        obtain ⟨O, hO, hVO⟩ := exists_outer (proper_mA p t j a) hV'
        obtain ⟨T, M₀, S⟩ := exists_setup hs (proper_mA p t j a) hV'.1 hO.2.2 hVO
        exact ⟨_, S.prescription⟩
    exact Classical.epsilon_spec (maximal_spec (proper_mA p t j a) hE
      (fun V' hV' => uniqueExit s hs hW1 _ (proper_mA p t j a) V' hV') hW).exists
  have hlev := fun i => level p t j hp (V := V i) (hW.1 i).1
  have hco : ∀ a i, AEMeasurable (fun x : MaxPair hW1 => x.1 i) (maximal s hW1 (mA p t j a)) ∧
      (maximal s hW1 (mA p t j a)).map (fun x => x.1 i) = (exitJoint s (mA p t j a) (V i) hW1).map Prod.fst :=
    fun a i => by
      have h := (hM a).2.2 i
      have hm : Measurable fun x : MaxPair hW1 => x.1 i := (measurable_pi_apply i).comp measurable_fst
      refine ⟨hm.aemeasurable, ?_⟩
      rw [← h.2, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable h.1]
      rfl
  have hgood : ∀ a, ∀ᵐ x ∂(maximal s hW1 (mA p t j a)), ∀ i, x.1 i ∈ Good := fun a => by
    refine ae_all_iff.2 fun i => ?_
    have h := ((hlev i).2 a).2
    rw [← (hco a i).2] at h
    exact ae_of_ae_map (hco a i).1 h
  have hcons : ∀ a, ∀ᵐ x ∂(maximal s hW1 (mA p t j a)), ∀ i,
      onGood (fun e => e.exitRay (V i)) (x.1 (i + 1)) = x.1 i := fun a => by
    filter_upwards [(hM a).2.1, hgood a] with x h1 h2 i
    rw [onGood_eq (h2 (i + 1))]
    exact (h1 i).2
  have hprob : ∀ a, IsProbabilityMeasure (rayA p t j a) := fun a => by
    have := (hM a).1
    exact (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 this
  refine ⟨?_, fun a => ⟨hprob a, ?_⟩⟩
  · have := hprob
    refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
      (generateFrom_squareCylinders (ι := ℕ) (α := fun _ => PlaneRay)).symm
      (isPiSystem_squareCylinders (fun _ => MeasurableSpace.isPiSystem_measurableSet)
        (fun _ => Set.mem_setOf.2 MeasurableSet.univ)) ?_
    rintro S ⟨F, B, hB, rfl⟩
    have hBm : ∀ i, MeasurableSet (B i) := fun i => hB i (mem_univ _)
    set n := F.sup id with hn
    set C : Set PlaneRay := ⋂ i ∈ F, down V (n - i) i ⁻¹' B i with hC
    have hCm : MeasurableSet C :=
      Finset.measurableSet_biInter _ fun i _ => measurable_down V _ _ (hBm i)
    have hSm : MeasurableSet ((F : Set ℕ).pi B) := MeasurableSet.pi F.countable_toSet fun i _ => hBm i
    have e : ∀ a, rayA p t j a ((F : Set ℕ).pi B) =
        (exitJoint s (mA p t j a) (V n) hW1).map Prod.fst C := fun a => by
      rw [← (hco a n).2, Measure.map_apply₀ (hco a n).1 hCm.nullMeasurableSet]
      unfold rayA
      rw [Measure.map_apply measurable_fst hSm]
      refine measure_congr ?_
      filter_upwards [hcons a] with x hx
      refine propext ?_
      show x.1 ∈ (F : Set ℕ).pi B ↔ x.1 n ∈ C
      rw [hC, mem_iInter₂]
      refine forall₂_congr fun i hi => ?_
      have hin : i ≤ n := Finset.le_sup (f := id) (Finset.mem_coe.1 hi)
      have h1 := eq_down hx (n - i) i
      rw [show i + (n - i) = n by omega] at h1
      show x.1 i ∈ B i ↔ down V (n - i) i (x.1 n) ∈ B i
      rw [← h1]
    simp only [e]
    exact (Measure.measurable_coe hCm).comp (hlev n).1
  · exact (ae_map_iff measurable_fst.aemeasurable (by
      rw [show {γ : Ray | ∀ n, γ n ∈ Good} = ⋂ n, (fun γ : Ray => γ n) ⁻¹' Good by
        ext; simp]
      exact MeasurableSet.iInter fun n => measurable_pi_apply n IGBlueprint.Lib.N22_1Fin.measurableSet_good)).2
      (hgood a)

/-! ### The sampler -/

theorem rayLawAt_height_one {u : ℂ} (hu : u.im = 1) : rayLawAt p t j u = rayA p t j u.re := by
  have hU : around hWin u = hW1 := by
    have e : {w : ℂ | w + u ∈ points hWin} = {w : ℂ | w + Complex.I ∈ points hWin} := by
      ext w
      show 0 < (w + u).im ↔ 0 < (w + Complex.I).im
      rw [Complex.add_im, Complex.add_im, hu, Complex.I_im]
    unfold hW1 around
    rw [e]
  have hm : (fun w => lensMean (bankL p t) (bankR p t) (w + u) + rayAngle p t j * (Seed.flow p.q 0 0).σ) =
      mA p t j u.re := by
    have e : ((u.re : ℂ) + Complex.I) = u := Complex.ext (by simp) (by simp [hu])
    funext w
    unfold mA
    rw [e]
  unfold rayLawAt rayA
  rw [hm]
  exact congrArg (fun U => (maximal (Seed.flow p.q 0 0) U (mA p t j u.re)).map Prod.fst) hU

/-- The law of the flow ray from a seed at height one is measurable in the seed, and it is a probability. -/
theorem rayLaw_measurable_height_one (hp : p.good) :
    ∃ μ : ℂ → Measure Ray, Measurable μ ∧
      ∀ u : ℂ, u.im = 1 → rayLawAt p t j u = μ u ∧ IsProbabilityMeasure (rayLawAt p t j u) := by
  have h := ray_family p t j hp
  refine ⟨fun u => rayA p t j u.re, h.1.comp Complex.measurable_re, fun u hu => ?_⟩
  have e := rayLawAt_height_one p t j hu
  exact ⟨e, e ▸ (h.2 u.re).1⟩

/-- **The sampler of 78.1 for seeds at height one.** -/
theorem raySampler_height_one (hp : p.good) :
    ∃ (G : Set ℂ) (F : ℂ × ℝ → Ray), MeasurableSet G ∧ Measurable F ∧
      ∀ u ∈ H, u.im = 1 → (u ∈ G ↔ IsProbabilityMeasure (rayLawAt p t j u)) ∧
        (u ∈ G → unif.map (fun r => F (u, r)) = rayLawAt p t j u) := by
  have h := ray_family p t j hp
  have henc : Measurable encR := IGBlueprint.Lib.N28_2Fin.measurable_encR
  have hdec : Measurable decR := IGBlueprint.Lib.N28_2Fin.measurable_decR
  let κ : Kernel ℝ RayStd := ⟨fun a => (rayA p t j a).map encR, (Measure.measurable_map encR henc).comp h.1⟩
  have : IsMarkovKernel κ := ⟨fun a => by
    have := (h.2 a).1
    exact (Measure.isProbabilityMeasure_map_iff henc.aemeasurable).2 this⟩
  have : Nonempty RayStd := ⟨encR default⟩
  obtain ⟨f, hf, hfm⟩ := Kernel.exists_measurable_map_eq_unitInterval κ
  have hproj : Measurable (Set.projIcc (0 : ℝ) 1 zero_le_one) := continuous_projIcc.measurable
  refine ⟨univ, fun z => decR (f z.1.re (Set.projIcc 0 1 zero_le_one z.2)), MeasurableSet.univ, ?_,
    fun u _ hu => ?_⟩
  · exact hdec.comp (hf.comp ((Complex.measurable_re.comp measurable_fst).prodMk (hproj.comp measurable_snd)))
  have hlaw := rayLawAt_height_one p t j hu
  refine ⟨iff_of_true (mem_univ _) (hlaw ▸ (h.2 u.re).1), fun _ => ?_⟩
  have hfu : Measurable (f u.re) := hf.comp measurable_prodMk_left
  have e1 : unif = (volume : Measure I).map ((↑) : I → ℝ) := by
    rw [unitInterval.measurePreserving_coe.map_eq]
    exact restrict_Ioo_eq_restrict_Icc
  have hm : Measurable fun r : ℝ => decR (f u.re (Set.projIcc 0 1 zero_le_one r)) := hdec.comp (hfu.comp hproj)
  have e2 : ((fun r : ℝ => decR (f u.re (Set.projIcc 0 1 zero_le_one r))) ∘ ((↑) : I → ℝ)) = decR ∘ f u.re := by
    funext s
    simp only [Function.comp_apply, Set.projIcc_val]
  show unif.map (fun r : ℝ => decR (f u.re (Set.projIcc 0 1 zero_le_one r))) = rayLawAt p t j u
  rw [e1, Measure.map_map hm measurable_subtype_coe, e2, ← Measure.map_map hdec hfu, hfm u.re, hlaw]
  show ((rayA p t j u.re).map encR).map decR = rayA p t j u.re
  rw [Measure.map_map hdec henc]
  conv_rhs => rw [← Measure.map_id (μ := rayA p t j u.re)]
  refine Measure.map_congr ((h.2 u.re).2.mono fun γ hγ => ?_)
  funext n
  exact IGBlueprint.Lib.N22_1Fin.rayDecode_rayCode (hγ n)

/-- PART B of the root, with no further assumption. -/
theorem raySampler (hp : p.good) (t j : Bool) : RaySampler p t j :=
  raySampler_height_one p t j hp

/-- E6a from the measurability of the chart seed alone. -/
theorem aux_kernel_of_seed (P : Measure DirectedPair) (hp : p.good) (e : Exp) (hA : ∀ j, SeedMeasurable P e j) :
    ∃ κ : Kernel DirectedPair (Ray × Ray), IsMarkovKernel κ ∧
      ∀ᵐ x ∂ P, κ x = (auxLaw p e x false).prod (auxLaw p e x true) :=
  aux_kernel_of_parts p P e hA (raySampler p hp)

/-- E3a from the measurability of the chart seed alone. -/
theorem source_exists_of_seed (P J : Measure DirectedPair) (hp : p.good) (hP : OrderedResampling p P)
    (hJ : J = P) (e : Exp) (hA : ∀ j, SeedMeasurable P e j) : Nonempty (Source p J e) :=
  source_exists_of_parts p P J hp hP hJ e hA (raySampler p hp)

end IGBlueprint.E3
end

section
/-! Copies of library lemmas on lifts, their order and lens charts, restated over the definitions of
`P781.BlockQ2` (the library modules that hold them cannot be imported next to it). -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric Function
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.SeedM
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin
  IGBlueprint.Lib.N74_1Ray

local notation "I" => unitInterval
variable {f g : ℝ → ℂ}

end IGBlueprint.SeedM

namespace IGBlueprint.SeedM
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_5 IGBlueprint.Lib.N29_8

end IGBlueprint.SeedM
end

section

end

section
/-! The good set of pairs for node 78.1: both chosen lifts are ordered. It is analytic, described
by Borel conditions on witnesses, and it has full measure under the resampling hypothesis. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real

attribute [-instance] IGBlueprint.curveTopology

namespace IGBlueprint.SeedM
open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin
  IGBlueprint.Lib.N74_1Ray

local notation "I" => unitInterval

/-! ### Borel conditions on a line -/

/-! ### Lifts from witnesses -/

/-! ### The normalisation of the held lift -/

/-! ### The good set -/

end IGBlueprint.SeedM
end

section
/-! `SeedMeasurable` of node 78.1: the set on which the lens of the seed exists is null measurable, and the seed in its chart
depends measurably on the paths. The lens is described by Borel data (its lifted map, its chart and the parameters of its two
walls), and the data give the lens back. -/

set_option autoImplicit false
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace Function Bornology
open scoped NNReal ENNReal Real Classical

attribute [-instance] IGBlueprint.curveTopology

namespace IGBlueprint.SeedM
open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin

/-! ### The data of a lens -/

instance : LocallyCompactSpace Hs := isOpen_Hs.isOpenEmbedding_subtypeVal.locallyCompactSpace

instance : PolishSpace Hs := isOpen_Hs.polishSpace

instance : Nonempty Hs := ⟨⟨Complex.I, by show 0 < Complex.I.im; simp⟩⟩

instance : CompactSpace Kh := isCompact_iff_compactSpace.1 isClosed_closure.isCompact

/-! ### The walls -/

/-! ### The data give a lens -/

/-! ### A lens gives data -/

/-! ### Uniqueness at height one -/

/-! ### From the passages of the pair to the lines of a witness -/

/-! ### The graph of the data is measurable -/

/-! ### The theorem -/

end IGBlueprint.SeedM
end

section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped Classical

namespace IGBlueprint.E3

/-- `LensMeas`. -/
theorem lens_meas (p : PairParameters) (P : Measure DirectedPair) (hP : OrderedResampling p P) (e : Exp) (j : Bool) :
    NullMeasurableSet {x : DirectedPair | ∃ l, lensProp e x j l} P :=
  (IGBlueprint.SeedM.seedMeasurable p P hP e j).1

/-- `KernelExists`, that is `aux_kernel`. -/
theorem kernel_exists (p : PairParameters) (P : Measure DirectedPair) (hp : p.good) (hP : OrderedResampling p P) (e : Exp) :
    ∃ κ : Kernel DirectedPair (Ray × Ray), IsMarkovKernel κ ∧
      ∀ᵐ x ∂ P, κ x = (auxLaw p e x false).prod (auxLaw p e x true) :=
  aux_kernel_of_seed p P hp e fun j => IGBlueprint.SeedM.seedMeasurable p P hP e j

/-- `source_exists`. -/
theorem source_exists_all (p : PairParameters) (P J : Measure DirectedPair) (hp : p.good) (hP : OrderedResampling p P)
    (hJ : J = P) (e : Exp) : Nonempty (Source p J e) :=
  source_exists_of_seed p P J hp hP hJ e fun j => IGBlueprint.SeedM.seedMeasurable p P hP e j

end IGBlueprint.E3
end


#print axioms IGBlueprint.E3.lens_meas
#print axioms IGBlueprint.E3.kernel_exists
#print axioms IGBlueprint.E3.source_exists_all

end
end
end
end
end
end
end
end
end

/-! ### from PiecesE6.lean -/
section
/-! Root of E6 (`IGBlueprint.E3.positive`) of node 78.1: three open pieces and, without further gaps, the statement of
`positive`. By w1.

* `aux_kernel` (elementary given the flow rays): the law of the two auxiliary rays is a Markov kernel of the paths.
  24.x in the two lens charts. `source_exists` (E3a) needs the same fact.
* `base_measurable`: the deterministic success conditions form a set measurable up to a null set.
* `opening` (the mathematics): over every set of retained data of positive mass, a set of pairs of positive mass has ONE of
  the countably many experiments succeeding with positive probability over its rays. lem:openingmoves (IG.tex
  34576-34903), with 27.1, 2.2, 2.3, 77.4, 77.5. Which experiment may depend on the pair.

The glue also uses `retained_measurable`, a piece already stated in `PiecesE3`. -/


set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

variable (p : PairParameters) (P : Measure DirectedPair)

/-- The words of the piece `base_measurable` (E6b), kept as a hypothesis. -/
def BaseMeasurable (p : PairParameters) (P : Measure DirectedPair) : Prop :=
  ∀ (e : Exp) (κ : Kernel DirectedPair (Ray × Ray)) [IsMarkovKernel κ],
    (∀ᵐ x ∂P, κ x = (auxLaw p e x false).prod (auxLaw p e x true)) →
      NullMeasurableSet {q : DirectedPair × (Ray × Ray) | Base e q.1 q.2} (P ⊗ₘ κ)

/-- The statement of `positive`, over the hypotheses which are kept by name. -/
theorem positive_joined (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u)
    (hm : RetainedMeasurable P u) (hgeo : GeometryAE P) (htips : TipsFreeAE P u)
    (hpair : PairSupportAE p P u) (hcell : CellPositive p)
    (hbm : BaseMeasurable p P) :
    ∃ N : ℕ, ∀ s t : ℚ, s ≤ -(N : ℚ) → t ≤ -(N : ℚ) →
      ∀ B : Set (Curve × Curve × ℤ), MeasurableSet B →
        0 < (P.restrict {x | singleEnds x.1 (u + s) (u + t)}).map (fun x => retainedPair x.1 (u + s) (u + t)) B →
        ∃ e : Exp, ∀ S : Source p (P.restrict {x | singleEnds x.1 (u + s) (u + t)}) e,
          0 < S.μ {ω | Base e (S.X ω) (S.Γ ω) ∧ retainedPair (S.X ω).1 (u + s) (u + t) ∈ B} := by
  have : IsProbabilityMeasure P := hP.1
  obtain ⟨N, hN⟩ := opening_of_pieces p P hp hP u hu hm hgeo htips hpair hcell
  refine ⟨N, fun s t hs ht B hB hpos => ?_⟩
  have hopen := hN s t hs ht B hB hpos
  set J := P.restrict {x | singleEnds x.1 (u + s) (u + t)} with hJ
  set F := fun x : DirectedPair => retainedPair x.1 (u + s) (u + t) with hF
  have hJP : J ≪ P := Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  have hFm : AEMeasurable F J := (hm s t).2
  rw [Measure.map_apply_of_aemeasurable hFm hB] at hpos
  choose κ hκm hκ using fun e => kernel_exists p P hp hP e
  have (e : Exp) : IsMarkovKernel (κ e) := hκm e
  -- one experiment serves a part of `F ⁻¹' B` of positive mass
  have hex : ∃ e : Exp, 0 < J (F ⁻¹' B ∩
      {x | 0 < ((auxLaw p e x false).prod (auxLaw p e x true)) {γ | Base e x γ}}) := by
    by_contra h
    simp only [not_exists, not_lt, nonpos_iff_eq_zero] at h
    refine hopen.ne' (measure_mono_null ?_ (measure_iUnion_null h))
    rintro x ⟨hxB, e, he⟩
    exact mem_iUnion.2 ⟨e, hxB, he⟩
  obtain ⟨e, he⟩ := hex
  refine ⟨e, fun S => ?_⟩
  have hXΓ : AEMeasurable (fun ω => (S.X ω, S.Γ ω)) S.μ := S.hX.prodMk S.hΓ
  have hκJ : ∀ᵐ x ∂J, κ e x = (auxLaw p e x false).prod (auxLaw p e x true) := hJP.ae_le (hκ e)
  have : IsFiniteMeasure J := by rw [hJ]; infer_instance
  have hlaw : S.μ.map (fun ω => (S.X ω, S.Γ ω)) = J ⊗ₘ κ e := by
    refine Measure.ext_prod fun {A C} hA hC => ?_
    rw [Measure.map_apply_of_aemeasurable hXΓ (hA.prod hC), Measure.compProd_apply_prod hA hC]
    have h : (fun ω => (S.X ω, S.Γ ω)) ⁻¹' A ×ˢ C = {ω | S.X ω ∈ A ∧ S.Γ ω ∈ C} := rfl
    rw [h, S.auxiliaries A C hA hC]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hκJ] with x hx
    rw [hx]
  have hbase : NullMeasurableSet {q : DirectedPair × (Ray × Ray) | Base e q.1 q.2} (J ⊗ₘ κ e) :=
    (hbm e (κ e) (hκ e)).mono_ac (hJP.compProd_left (κ e))
  obtain ⟨A, hAsub, hAm, hAe⟩ := hbase.exists_measurable_subset_ae_eq
  obtain ⟨C, hCsub, hCm, hCe⟩ :=
    (hFm.nullMeasurableSet_preimage hB).exists_measurable_subset_ae_eq
  have hsec : ∀ᵐ x ∂J, κ e x (Prod.mk x ⁻¹' A)
      = ((auxLaw p e x false).prod (auxLaw p e x true)) {γ | Base e x γ} := by
    have h := Measure.ae_ae_of_ae_compProd (p := fun q : DirectedPair × (Ray × Ray) =>
      (q ∈ A) = (q ∈ {q : DirectedPair × (Ray × Ray) | Base e q.1 q.2})) hAe
    filter_upwards [h, hκJ] with x hx hxk
    rw [← hxk]
    exact measure_congr hx
  have hpos' : 0 < (J ⊗ₘ κ e) (A ∩ C ×ˢ univ) := by
    have h : (J ⊗ₘ κ e) (A ∩ C ×ˢ univ) = ∫⁻ x in C, κ e x (Prod.mk x ⁻¹' A) ∂J := by
      rw [Measure.compProd_apply (hAm.inter (hCm.prod MeasurableSet.univ)),
        ← lintegral_indicator hCm]
      refine lintegral_congr fun x => ?_
      by_cases hx : x ∈ C
      · rw [indicator_of_mem hx]
        congr 1
        ext γ; simp [hx]
      · rw [indicator_of_notMem hx]
        have : Prod.mk x ⁻¹' (A ∩ C ×ˢ univ) = ∅ := by
          ext γ; simp [hx]
        rw [this, measure_empty]
    rw [h]
    refine (setLIntegral_pos_iff (Kernel.measurable_kernel_prodMk_left hAm)).2 ?_
    refine lt_of_lt_of_le he (measure_mono_ae ?_)
    filter_upwards [hsec, hCe] with x hx hxC hmem
    have hxC' : x ∈ C := (Iff.of_eq hxC).2 hmem.1
    refine ⟨?_, hxC'⟩
    rw [Function.mem_support, hx]
    exact hmem.2.ne'
  refine lt_of_lt_of_le hpos' ?_
  rw [← hlaw]
  have hm : MeasurableSet (A ∩ C ×ˢ (univ : Set (Ray × Ray))) := hAm.inter (hCm.prod MeasurableSet.univ)
  rw [Measure.map_apply_of_aemeasurable hXΓ hm]
  refine measure_mono fun ω hω => ?_
  exact ⟨hAsub hω.1, hCsub hω.2.1⟩

#print axioms positive_joined

end IGBlueprint.E3

open Lean in
run_cmd do
  let env ← getEnv
  let skip : List Name := [`Mathlib, `Init, `Lean, `Std, `Batteries, `Aesop, `Qq, `ProofWidgets, `Plausible, `ImportGraph, `LeanSearchClient]
  let nodes : List String := ["n74_0", "n77_0", "n77_1", "n81_1", "n81_2"]
  let isNode (n : Name) : Bool := match n with
    | .str _ s => nodes.contains s || nodes.any (fun x => s.startsWith (x ++ "_"))
    | _ => false
  let mut seen : NameSet := {}
  let mut stack : Array Name := #[`IGBlueprint.E3.positive_joined]
  let mut found : Array (Name × Name) := #[]
  let mut mods : NameSet := {}
  let mut direct : Array Name := #[]
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    let some ci := env.find? n | continue
    let mut used := ci.type.getUsedConstants
    if let some v := ci.value? (allowOpaque := true) then used := used ++ v.getUsedConstants
    if used.contains ``sorryAx then direct := direct.push n
    for m in used do
      if seen.contains m then continue
      seen := seen.insert m
      if isNode m then found := found.push (m, n)
      let md := (env.getModuleIdxFor? m).map (fun i => env.header.moduleNames[i.toNat]!)
      if let some d := md then
        if skip.contains d.getRoot then continue
        let s := d.toString
        if ["N74_", "N77_0", "N77_1", "N81_1", "N81_2"].any (fun x => (s.splitOn x).length > 1) then mods := mods.insert d
      stack := stack.push m
  logInfo m!"NODECHECK seen {seen.size} node constants {found.toList} modules {mods.toList}"
  logInfo m!"SORRYCHECK {direct.toList}"

end
end

/-! ## The join: no input of 77.4, 77.5 or of the trial is left open -/

namespace IGBlueprint.E3

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

section
attribute [-instance] IGBlueprint.curveTopology

/-- `tips_free` of node 77.5 at the levels `u + s, u + t`. -/
theorem tipsFreeAE (p : PairParameters) (P : Measure DirectedPair) (hp : p.good)
    (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) : TipsFreeAE P u := by
  intro s t
  have hgeo := geometry_ae p P hp hP u hu
  have h := Lib.N77_5Tips.tips_free p hp P hP hgeo (u + (s:ℝ)) (u + (t:ℝ))
    (Z₁ := fun A => (Lib.N77_5RayMeas.prefMap (u + (s:ℝ)) A).finish)
    (Z₂ := fun A => invert (Lib.N77_5RayMeas.prefMap (u + (t:ℝ)) (invertedReverse A)).finish)
    (Lib.N1_1.measurable_finish.comp (Lib.N77_5RayMeas.measurable_prefMap _))
    (Lib.SphereTopology.continuous_invert.measurable.comp (Lib.N1_1.measurable_finish.comp
      ((Lib.N77_5RayMeas.measurable_prefMap _).comp Lib.N77_5RayMeas.continuous_invertedReverse.measurable)))
    (hgeo.mono fun x hx => by rw [Lib.N77_5RayMeas.prefMap_eq hx.1 hx.2.1])
    (hgeo.mono fun x hx => by
      rw [Lib.N77_5RayMeas.prefMap_eq (Lib.N77_5RayMeas.proper_invertedReverse hx.1) hx.2.2,
        Lib.N77_5Tips.start_invertedReverse])
  filter_upwards [h] with x hx hs
  exact ⟨hx.1 hs.1, hx.2 hs.2.1⟩

end

/-- `positive_joined` with its six inputs supplied: what is left are the law `P`, `OrderedResampling`
and the single tips at the level `u`. -/
theorem positive_closed (p : PairParameters) (P : Measure DirectedPair) (hp : p.good)
    (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) :
    ∃ N : ℕ, ∀ s t : ℚ, s ≤ -(N : ℚ) → t ≤ -(N : ℚ) →
      ∀ B : Set (Curve × Curve × ℤ), MeasurableSet B →
        0 < (P.restrict {x | singleEnds x.1 (u + s) (u + t)}).map (fun x => retainedPair x.1 (u + s) (u + t)) B →
        ∃ e : Exp, ∀ S : Source p (P.restrict {x | singleEnds x.1 (u + s) (u + t)}) e,
          0 < S.μ {ω | Base e (S.X ω) (S.Γ ω) ∧ retainedPair (S.X ω).1 (u + s) (u + t) ∈ B} :=
  positive_joined p P hp hP u hu (fun s t => retained_measurable p P hp hP u hu s t)
    (geometry_ae p P hp hP u hu) (tipsFreeAE p P hp hP u hu) (pair_support_ae p P hp hP u)
    (cell_positive p hp) (fun e κ _ hκ => base_measurable p P hp hP u hu e κ hκ)

#print axioms positive_closed

end IGBlueprint.E3
