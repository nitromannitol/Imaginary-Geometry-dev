import IGBlueprint.S77OrderedData
import IGBlueprint.S77SupportData
import IGBlueprint.S78AnnulusData
import IGBlueprint.S79GaussianData
import IGBlueprint.S80ClockData
import IGBlueprint.S80EntranceData
import IGBlueprint.S81EndsData
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.N11_1FinGeo
import IGBlueprint.Lib.N15_6R
import IGBlueprint.Lib.N17_2
import IGBlueprint.Lib.N1_1RestartJoin
import IGBlueprint.Lib.N20_0EntranceLaw
import IGBlueprint.Lib.N23_1PrefixCharts
import IGBlueprint.Lib.N24_3CapacityRead
import IGBlueprint.Lib.N26_1GeometricRead
import IGBlueprint.Lib.N27_1HullRead
import IGBlueprint.Lib.N27_4LocalRecMeas
import IGBlueprint.Lib.N4_7Dim
import IGBlueprint.S29BanksData
import IGBlueprint.S29ConesData
import IGBlueprint.S30AccessData
import IGBlueprint.S60ShoreData
import IGBlueprint.S76LimitData
import IGBlueprint.Lib.N1_1Lift
import IGBlueprint.Lib.N5_2W
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.CurveMeasCore
import IGBlueprint.Lib.N17_2Window
import IGBlueprint.Lib.N31_6
import IGBlueprint.Lib.N36_3NullAnalytic
import IGBlueprint.Lib.N27_1PrefixState
import IGBlueprint.Lib.N1_1LiftMeas
import IGBlueprint.Lib.N27_5BankOpen
import IGBlueprint.Lib.N14_1RecordRead
import IGBlueprint.Lib.N17_2Rev
import IGBlueprint.Lib.SphereTopology
import IGBlueprint.Lib.N21_3ExtLog
import IGBlueprint.Lib.N25_2
import IGBlueprint.Lib.N22_1MarkovCore
import IGBlueprint.Lib.N1_1Prefix
import IGBlueprint.Lib.N4_1Transfer
import IGBlueprint.Lib.N21_1Final
import IGBlueprint.Lib.N27_1CapChart
import IGBlueprint.Lib.AeFactor
import IGBlueprint.Lib.RadTransfer
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import IGBlueprint.Lib.N4_1Pull
import IGBlueprint.Lib.N38_6FinAsm
import IGBlueprint.Lib.N73_1FinSym
import IGBlueprint.Lib.N76_9FinSign
import IGBlueprint.Lib.N30_1RawClock
import IGBlueprint.Lib.CurveRepMeasurable
import IGBlueprint.Lib.N1_1Mirror
import IGBlueprint.Lib.N14_1RecordLimit
import IGBlueprint.Lib.N26_1FinRead
import IGBlueprint.Lib.N22_1FinPathMeas
import IGBlueprint.Lib.N74_1Access
import IGBlueprint.Lib.N15_3Return

/-!
# Node 81.2: the selected transitions of the deep trials, part 1

The texts `T791`, `T801` and the pieces `GoodBorelAE`, `CrossingBorel`, `GaussianProb`; one cut.

Taken over from `81.2/Root81_2Initial4.lean` of the other group (lines 2328 to 2955), text and names unchanged; what the library has already is left out.
-/

section SelSupplier3
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.SelSupplier3
open IGBlueprint IGBlueprint.AnnularCut

/- x2: `selectedTransitions` from the texts of BlockQ2. The texts of BlockQ2 are hypotheses (the `example`s check that each is the
text). Four facts are lemmas not proved here
(`GoodBorel`, `CrossingBorel`, `GaussianProb`, `GrowthBorel`). -/


def T791 : Prop := ∀ (p : PairParameters) (I : AnnularCut), p.good → I.marked → I.separated → I.outer.matched p →
    I.twoGraphs p (I.experiment p) ∧
      (∀ A, I.twoGraphs p A → A =ᵐ[I.gaussian p] I.experiment p) ∧
      0 < I.successProbability p ∧
      I.twoRules p (I.selected p) ∧
      (∀ R, I.twoRules p R → R = I.selected p) ∧
      (∀ R : Measure OuterTrial, OuterTrial.observationKernel p R →
        Given (normalize (R.restrict {x | x.test = true})) OuterTrial.data OuterTrial.crossing
          (fun J => J.selected p)) ∧
      AnnularCut.growthMeasurable p ∧
      ∀ s ∈ Ioo 0 I.modulus, I.grows p s (I.unselectedGrowth p s) ∧ I.restarts p s ∧ I.growsAlong p s


def T801 : Prop := ∀ (p : PairParameters), p.good → ∀ (M : OuterObservation), M.good → M.matched p →
    (∃ c s₀, 0 < c ∧ ∀ I : AnnularCut, I.marked → I.outer = M → s₀ ≤ I.modulus →
      let K := pt ⁻¹' I.fill
      let U := win (pt ⁻¹' M.region)
      |I.modulus+I.time-Real.log I.radius| ≤ c*Real.exp I.time ∧
      Metric.diam ((localCoord (InverseOn M.diskChart disc)) '' K) ≤ 8*Real.exp (-I.modulus) ∧
      ENNReal.ofReal I.modulus =
        sInf {v | ∃ ν : Measure ℂ, IsProbabilityMeasure ν ∧ ν Kᶜ = 0 ∧ v = greenEnergy U ν}) ∧
    (∀ (C : ℝ → AnnularCut) (a b : ℝ),
      (∀ t ∈ Icc a b, (C t).marked ∧ (C t).time = t ∧ (C t).outer = M) →
      (∀ t u, t ∈ Icc a b → u ∈ Icc a b → t < u → (C t).stub.StrictPrefix (C u).stub) →
      annClockLaw M C a b ∧
        ∀ E ⊆ Icc a b, volume E = 0 → volume ((fun t => (C t).modulus) '' E) = 0) ∧
    ∀ I : AnnularCut, I.marked → I.separated → I.outer = M →
      ∀ᵐ s ∂(volume.restrict (Ioo 0 I.modulus)),
        ∀ᵐ h ∂I.gaussian p,
          let J := I.unselectedGrowth p s h
          J.separated ∧ J.stub.finish ∉ I.fill ∧
            ∀ A, I.lineBefore p h false A → ((A.map (I.logPoint ∘ value)).times J.stub.finish).encard ≤ 1


/-! ## Four lemmas not proved here -/

/-- The marked cuts with matched outer data form a Borel set. -/
def GoodBorel (p : PairParameters) : Prop := MeasurableSet {J : AnnularCut | J.marked ∧ J.outer.matched p}

/-- The weak form: for countably many finite measures, one Borel set of marked matched cuts that holds almost all
of them. -/
def GoodBorelAE (p : PairParameters) : Prop :=
  ∀ μ : ℕ → Measure AnnularCut, (∀ n, IsFiniteMeasure (μ n)) → ∃ G : Set AnnularCut, MeasurableSet G ∧
    G ⊆ {J | J.marked ∧ J.outer.matched p} ∧ ∀ n, ∀ᵐ J ∂(μ n), J.marked → J.outer.matched p → J ∈ G

/-- The crossing pairs of one cut form a Borel set. -/
def CrossingBorel : Prop := ∀ I : AnnularCut, I.marked → MeasurableSet {x : DirectedPair | I.crossing x}

/-- The Gaussian law of a marked cut is a probability (the free field of its window exists). -/
def GaussianProb (p : PairParameters) : Prop := ∀ I : AnnularCut, I.marked → IsProbabilityMeasure (I.gaussian p)

/-- The cut of modulus `s` is a Borel function of (data cut, crossing), and on successful trials of (observation,
paths). On paper: two lines before the outer edge are nested, and a growth cut is determined by (cut, path, level). -/
def GrowthBorel (p : PairParameters) : Prop :=
  ∃ (Ψ : ℝ → AnnularCut × DirectedPair → AnnularCut)
    (cutAt : ℝ → OuterObservation × DirectedPair → AnnularCut),
    (∀ s, Measurable (Ψ s)) ∧ (∀ s, Measurable (cutAt s)) ∧
    (∀ I : AnnularCut, I.marked → I.stubMark → I.separated → I.outer.matched p → ∀ s ∈ Ioo 0 I.modulus,
      ∀ (A : DirectedPair) (J : AnnularCut), I.crossing A → I.growthCut A.1 s J → J = Ψ s (I, A)) ∧
    ∀ x : OuterTrial, x.success → ∀ s ∈ Ioo 0 x.data.modulus,
      Ψ s (x.data, x.crossing) = cutAt s (x.observation, x.full)

/-! ## Measurability of the retained data and the trials -/

def RetainedMeas : Prop := ∀ (p : PairParameters), p.good → ∀ (P : Measure DirectedPair), OrderedResampling p P →
    ∀ s t : ℝ, AEMeasurable (fun x : DirectedPair => retainedPair x.1 s t) P

def DeepTrials (p : PairParameters) (ν : Measure (OuterObservation × DirectedPair)) : Prop :=
  IsProbabilityMeasure ν ∧ ∀ L : ℝ, ∃ R : Measure OuterTrial, IsFiniteMeasure R ∧
    OuterTrial.observationKernel p R ∧ (∀ᵐ x ∂ R, x.test = true → L < x.data.modulus) ∧
    (normalize (R.restrict {x | x.test = true})).map (fun x => (x.observation, x.full)) = ν

theorem trial_tuple : Measurable (fun T : OuterTrial =>
    (T.observation,T.data,T.auxiliary,T.crossing,T.full,T.field,T.test)) :=
  comap_measurable _

theorem test_set : MeasurableSet {x : OuterTrial | x.test = true} :=
  trial_tuple.snd.snd.snd.snd.snd.snd (measurableSet_singleton true)

def Disint (ν : Measure (OuterObservation × DirectedPair))
    (κ : OuterObservation → Measure DirectedPair) : Prop :=
  (∀ M, IsProbabilityMeasure (κ M)) ∧ Measurable κ ∧
    ν = Measure.bind (ν.map Prod.fst) (fun M => (κ M).map (Prod.mk M))

theorem disint (ν : Measure (OuterObservation × DirectedPair)) [IsProbabilityMeasure ν] :
    ∃ κ, Disint ν κ := by
  refine ⟨fun M => ν.condKernel M, fun M => inferInstance, ν.condKernel.measurable, ?_⟩
  have hm : Measurable fun M : OuterObservation => (ν.condKernel M).map (Prod.mk M) := by
    refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    simp only [Measure.map_apply measurable_prodMk_left hA]
    exact Kernel.measurable_kernel_prodMk_left hA
  ext A hA
  rw [Measure.bind_apply hA hm.aemeasurable]
  simp only [Measure.map_apply measurable_prodMk_left hA]
  conv_lhs => rw [← ν.disintegrate ν.condKernel]
  rw [Measure.compProd_apply hA]
  rfl

theorem outer_tuple : Measurable (fun M : OuterObservation =>
    (M.paths,M.receiverEnds,M.jumps,M.offsets,M.seeds,M.spots)) := comap_measurable _

theorem cut_tuple : Measurable (fun I : AnnularCut =>
    (I.outer,I.stub,I.time,I.modulus,I.driver,I.force)) := comap_measurable _

theorem marks_eq {γ : Type} [MeasurableSpace γ] {a b : γ → Marks} (ha : Measurable a) (hb : Measurable b) :
    MeasurableSet {z | a z = b z} := by
  set g := fun o : Option (ℝ × ℝ) => (o.isSome, o.getD 0) with hg
  have hgm : Measurable g := fun t ht => by
    set A := (fun x : ℝ × ℝ => (true, x)) ⁻¹' t with hA
    have hAm : MeasurableSet A := (measurable_const.prodMk measurable_id : Measurable fun x : ℝ × ℝ => (true, x)) ht
    have h1 : MeasurableSet (some '' A : Set (Option (ℝ × ℝ))) :=
      MeasurableSpace.measurableSet_generateFrom (mem_insert_of_mem _ ⟨A, hAm, rfl⟩)
    have h0 : MeasurableSet ({none} : Set (Option (ℝ × ℝ))) :=
      MeasurableSpace.measurableSet_generateFrom (mem_insert _ _)
    have h2 : MeasurableSet {o : Option (ℝ × ℝ) | o = none ∧ ((false, 0) : Bool × ℝ × ℝ) ∈ t} := by
      by_cases h : ((false, 0) : Bool × ℝ × ℝ) ∈ t
      · have : {o : Option (ℝ × ℝ) | o = none ∧ ((false, 0) : Bool × ℝ × ℝ) ∈ t} = {none} := by
          ext o; simp [h]
        rw [this]; exact h0
      · have : {o : Option (ℝ × ℝ) | o = none ∧ ((false, 0) : Bool × ℝ × ℝ) ∈ t} = ∅ := by
          ext o; simp [h]
        rw [this]; exact MeasurableSet.empty
    have e : g ⁻¹' t = some '' A ∪ {o | o = none ∧ ((false, 0) : Bool × ℝ × ℝ) ∈ t} := by
      ext (_ | x) <;> simp [hg, hA]
    rw [e]
    exact h1.union h2
  have hn : ∀ i : ℕ, Measurable fun l : Marks => l[i]? := fun i =>
    (measurable_pi_apply i).comp (comap_measurable fun l : Marks => fun i : ℕ => l[i]?)
  have hinj : Function.Injective g := by
    rintro (_ | x) (_ | y) h <;> simp_all [hg]
  have e : {z | a z = b z} = ⋂ i : ℕ, {z | g ((a z)[i]?) = g ((b z)[i]?)} := by
    ext z
    simp only [mem_setOf_eq, mem_iInter, hinj.eq_iff]
    exact ⟨fun h i => by rw [h], List.ext_getElem?⟩
  rw [e]
  exact MeasurableSet.iInter fun i =>
    measurableSet_eq_fun (hgm.comp ((hn i).comp ha)) (hgm.comp ((hn i).comp hb))

theorem outer_diag : MeasurableSet {z : OuterObservation × OuterObservation | z.1 = z.2} := by
  have e : {z : OuterObservation × OuterObservation | z.1 = z.2} =
      {z | z.1.paths = z.2.paths} ∩ {z | z.1.receiverEnds = z.2.receiverEnds} ∩ {z | z.1.jumps = z.2.jumps} ∩
      {z | z.1.offsets = z.2.offsets} ∩ {z | z.1.seeds = z.2.seeds} ∩ {z | z.1.spots = z.2.spots} := by
    ext ⟨⟨a,b,c,d,e,f⟩, ⟨a',b',c',d',e',f'⟩⟩
    simp only [mem_setOf_eq, mem_inter_iff, OuterObservation.mk.injEq]
    tauto
  rw [e]
  have h1 : Measurable fun z : OuterObservation × OuterObservation =>
      (z.1.paths,z.1.receiverEnds,z.1.jumps,z.1.offsets,z.1.seeds,z.1.spots) :=
    outer_tuple.comp measurable_fst
  have h2 : Measurable fun z : OuterObservation × OuterObservation =>
      (z.2.paths,z.2.receiverEnds,z.2.jumps,z.2.offsets,z.2.seeds,z.2.spots) :=
    outer_tuple.comp measurable_snd
  refine ((((((?_ : MeasurableSet _).inter ?_).inter ?_).inter ?_).inter ?_).inter ?_)
  · exact measurableSet_eq_fun h1.fst h2.fst
  · exact measurableSet_eq_fun h1.snd.fst h2.snd.fst
  · exact marks_eq h1.snd.snd.fst h2.snd.snd.fst
  · exact measurableSet_eq_fun h1.snd.snd.snd.fst h2.snd.snd.snd.fst
  · exact measurableSet_eq_fun h1.snd.snd.snd.snd.fst h2.snd.snd.snd.snd.fst
  · exact measurableSet_eq_fun h1.snd.snd.snd.snd.snd h2.snd.snd.snd.snd.snd

instance {α : Type} [MeasurableSpace α] [MeasurableSpace.CountablyGenerated α] :
    MeasurableSpace.CountablyGenerated (Option α) := by
  obtain ⟨b, hb, hgen⟩ := MeasurableSpace.CountablyGenerated.isCountablyGenerated (α := α)
  refine ⟨⟨insert {none} ((fun A : Set α => some '' A) '' b), (hb.image _).insert _, le_antisymm ?_ ?_⟩⟩
  · set m' : MeasurableSpace (Option α) :=
      MeasurableSpace.generateFrom (insert {none} ((fun A : Set α => some '' A) '' b)) with hm'
    have hn : MeasurableSet[m'] {none} := MeasurableSpace.measurableSet_generateFrom (mem_insert _ _)
    refine MeasurableSpace.generateFrom_le ?_
    rintro B (rfl | ⟨A, hA, rfl⟩)
    · exact hn
    let n : MeasurableSpace α :=
      { MeasurableSet' := fun A => MeasurableSet[m'] (some '' A)
        measurableSet_empty := by
          rw [image_empty]; exact @MeasurableSet.empty _ m'
        measurableSet_compl := fun A hA => by
          have e : (some '' Aᶜ : Set (Option α)) = ({none} ∪ some '' A)ᶜ := by ext (_ | x) <;> simp
          rw [e]; exact (hn.union hA).compl
        measurableSet_iUnion := fun f hf => by
          rw [image_iUnion]; exact MeasurableSet.iUnion hf }
    have h1 : MeasurableSpace.generateFrom b ≤ n := MeasurableSpace.generateFrom_le fun A hA =>
      MeasurableSpace.measurableSet_generateFrom (mem_insert_of_mem _ ⟨A, hA, rfl⟩)
    have h2 := hgen.le.trans h1
    exact h2 A hA
  · refine MeasurableSpace.generateFrom_mono (insert_subset_insert ?_)
    rintro B ⟨A, hA, rfl⟩
    exact ⟨A, hgen.ge _ (MeasurableSpace.measurableSet_generateFrom hA), rfl⟩

instance {ι α : Type} [Countable ι] [MeasurableSpace α] [MeasurableSpace.CountablyGenerated α] :
    MeasurableSpace.CountablyGenerated (ι → α) := by
  refine ⟨⟨⋃ i : ι, (fun A => (fun f : ι → α => f i) ⁻¹' A) '' MeasurableSpace.countableGeneratingSet α,
    countable_iUnion fun i => MeasurableSpace.countable_countableGeneratingSet.image _, ?_⟩⟩
  rw [← MeasurableSpace.iSup_generateFrom]
  refine iSup_congr fun i => ?_
  change MeasurableSpace.comap (fun f : ι → α => f i) ‹MeasurableSpace α› = _
  conv_lhs => rw [← MeasurableSpace.generateFrom_countableGeneratingSet (α := α)]
  rw [MeasurableSpace.comap_generateFrom]

instance {α : Type} [MeasurableSpace α] [MeasurableSpace.CountablyGenerated α] :
    MeasurableSpace.CountablyGenerated (List α) :=
  MeasurableSpace.CountablyGenerated.comap _

instance : MeasurableSpace.CountablyGenerated (Curve) := inferInstance
instance : MeasurableSpace.CountablyGenerated (DirectedPair) := inferInstance
instance : MeasurableSpace.CountablyGenerated (Bool → ℝ × ℝ) := inferInstance
instance : MeasurableSpace.CountablyGenerated (Marks) := inferInstance
instance : MeasurableSpace.CountablyGenerated (Bool → ℤ) := inferInstance
instance : MeasurableSpace.CountablyGenerated (Bool → ℂ) := inferInstance
instance : MeasurableSpace.CountablyGenerated (Bool → ℂ × ℝ) := inferInstance

instance : MeasurableSpace.CountablyGenerated OuterObservation :=
  MeasurableSpace.CountablyGenerated.comap _

instance : MeasurableSpace.CountablyGenerated AnnularCut :=
  MeasurableSpace.CountablyGenerated.comap _

theorem meas_outer : Measurable (fun I : AnnularCut => I.outer) := cut_tuple.fst

theorem meas_modulus : Measurable (fun I : AnnularCut => I.modulus) := cut_tuple.snd.snd.snd.fst

theorem meas_separated : MeasurableSet {J : AnnularCut | J.separated} :=
  (cut_tuple.snd.snd.snd.snd.snd.sub cut_tuple.snd.snd.snd.snd.fst) measurableSet_Ioo

theorem meas_outer_eq (M : OuterObservation) : MeasurableSet {O : OuterObservation | O = M} :=
  (measurable_id.prodMk (measurable_const : Measurable fun _ : OuterObservation => M)) outer_diag

/-! ## A conditional kernel as a kernel -/

theorem given_kernel {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] [Nonempty Y]
    {P : Measure Ω} [IsFiniteMeasure P] {F : Ω → X} {G : Ω → Y} {K : X → Measure Y} (h : Given P F G K) :
    ∃ κ : Kernel X Y, IsMarkovKernel κ ∧ (∀ᵐ x ∂P.map F, κ x = K x) ∧
      (P.map F) ⊗ₘ κ = P.map (fun ω => (F ω, G ω)) := by
  obtain ⟨hF, hG, hK, hp, heq⟩ := h
  have y0 : Y := Classical.arbitrary Y
  set L := hK.mk K with hLd
  have hL : Measurable L := hK.measurable_mk
  set E := {x : X | L x univ = 1} with hEd
  have hE : MeasurableSet E :=
    ((Measure.measurable_coe MeasurableSet.univ).comp hL) (measurableSet_singleton 1)
  let κ : Kernel X Y := ⟨E.piecewise L (fun _ => Measure.dirac y0), Measurable.piecewise hE hL measurable_const⟩
  have hM : IsMarkovKernel κ := by
    refine ⟨fun x => ⟨?_⟩⟩
    change (E.piecewise L (fun _ => Measure.dirac y0) x) univ = 1
    by_cases hx : x ∈ E
    · rw [piecewise_eq_of_mem _ _ _ hx]; exact hx
    · rw [piecewise_eq_of_notMem _ _ _ hx]; exact measure_univ
  have hae : ∀ᵐ x ∂P.map F, κ x = K x := by
    filter_upwards [hK.ae_eq_mk, hp] with x h1 h2
    have hx : x ∈ E := by
      change L x univ = 1
      rw [hLd, ← h1]
      exact h2.measure_univ
    change E.piecewise L (fun _ => Measure.dirac y0) x = K x
    rw [piecewise_eq_of_mem _ _ _ hx, hLd, ← h1]
  refine ⟨κ, hM, hae, ?_⟩
  refine Measure.ext_prod fun {A B} hA hB => ?_
  rw [Measure.compProd_apply_prod hA hB, Measure.map_apply_of_aemeasurable (hF.prodMk hG) (hA.prod hB)]
  have h1 := heq A B hA hB
  have e : (fun ω => (F ω, G ω)) ⁻¹' (A ×ˢ B) = {ω | F ω ∈ A ∧ G ω ∈ B} := rfl
  rw [e, h1]
  have hKB : AEMeasurable (fun x => K x B) (P.map F) := (Measure.measurable_coe hB).comp_aemeasurable hK
  have h2 : ∫⁻ x in A, K x B ∂P.map F = ∫⁻ ω in F ⁻¹' A, K (F ω) B ∂P := by
    rw [Measure.restrict_map_of_aemeasurable hF hA]
    refine lintegral_map' (hKB.mono_measure ?_) hF.restrict
    rw [← Measure.restrict_map_of_aemeasurable hF hA]
    exact Measure.restrict_le_self
  rw [← h2]
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [hae] with x hx
  rw [hx]

/-- A disintegration of `P` over `F` evaluated on a null measurable set. -/
theorem given_null {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X] [Nonempty Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {F : Ω → X} {K : X → Measure Ω} (h : Given P F id K)
    {S : Set Ω} (hS : NullMeasurableSet S P) :
    AEMeasurable (fun J => K J S) (P.map F) ∧
      ∀ A, MeasurableSet A → P (F ⁻¹' A ∩ S) = ∫⁻ J in A, K J S ∂(P.map F) := by
  obtain ⟨κ, hM, hae, hc⟩ := given_kernel h
  have hF : AEMeasurable F P := h.1
  have hform : ∀ A B, MeasurableSet A → MeasurableSet B → P (F ⁻¹' A ∩ B) = ∫⁻ J in A, κ J B ∂(P.map F) := by
    intro A B hA hB
    rw [← Measure.compProd_apply_prod hA hB, hc,
      Measure.map_apply_of_aemeasurable (hF.prodMk aemeasurable_id) (hA.prod hB)]
    rfl
  set S' := toMeasurable P S with hS'
  have hS'm : MeasurableSet S' := measurableSet_toMeasurable _ _
  have hSS : S ⊆ S' := subset_toMeasurable _ _
  have heq : S' =ᵐ[P] S := hS.toMeasurable_ae_eq
  set N := toMeasurable P (S' \ S) with hN
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : P N = 0 := by
    rw [hN, measure_toMeasurable]
    exact (ae_eq_set.1 heq).1
  have hκN : ∀ᵐ J ∂P.map F, κ J N = 0 := by
    have h1 := hform univ N MeasurableSet.univ hNm
    rw [preimage_univ, univ_inter, hN0, Measure.restrict_univ] at h1
    exact (lintegral_eq_zero_iff (κ.measurable_coe hNm)).1 h1.symm
  have hsame : ∀ᵐ J ∂P.map F, κ J S' = K J S := by
    filter_upwards [hκN, hae] with J h0 hJ
    rw [← hJ]
    refine le_antisymm ?_ (measure_mono hSS)
    have hsub : S' ⊆ S ∪ N := fun ω hω => by
      by_cases hωS : ω ∈ S
      · exact Or.inl hωS
      · exact Or.inr (subset_toMeasurable _ _ ⟨hω, hωS⟩)
    calc κ J S' ≤ κ J (S ∪ N) := measure_mono hsub
      _ ≤ κ J S + κ J N := measure_union_le _ _
      _ = κ J S := by rw [h0, add_zero]
  refine ⟨(κ.measurable_coe hS'm).aemeasurable.congr hsame, fun A hA => ?_⟩
  have h1 := hform A S' hA hS'm
  have e : P (F ⁻¹' A ∩ S) = P (F ⁻¹' A ∩ S') :=
    measure_congr (ae_eq_set_inter (ae_eq_refl _) heq.symm)
  rw [e, h1]
  exact lintegral_congr_ae (ae_restrict_of_ae hsame)

/-! ## One cut: growth, success, composition -/

def Sep (p : PairParameters) (I : AnnularCut) (s : ℝ) : Prop := ∀ᵐ J ∂I.growthLaw p s, J.separated

def Good (p : PairParameters) (J : AnnularCut) : Prop := J.marked ∧ J.separated ∧ J.outer.matched p

def selectedGrowth (p : PairParameters) (I : AnnularCut) (s : ℝ) : Measure AnnularCut :=
  (I.growthLaw p s).withDensity (fun J => J.successProbability p / I.successProbability p)

theorem marked_null {p : PairParameters} (hG : GoodBorelAE p) (μ : Measure AnnularCut) [IsFiniteMeasure μ] :
    NullMeasurableSet {J : AnnularCut | J.marked ∧ J.outer.matched p} μ := by
  obtain ⟨G, hGm, hGS, hae⟩ := hG (fun _ => μ) (fun _ => inferInstance)
  have h : G =ᵐ[μ] {J : AnnularCut | J.marked ∧ J.outer.matched p} := by
    filter_upwards [hae 0] with J hJ
    exact propext ⟨fun h => hGS h, fun h => hJ h.1 h.2⟩
  exact hGm.nullMeasurableSet.congr h

theorem good_null {p : PairParameters} (hG : GoodBorelAE p) (μ : Measure AnnularCut) [IsFiniteMeasure μ] :
    NullMeasurableSet {J : AnnularCut | Good p J} μ := by
  have e : {J : AnnularCut | Good p J} = {J | J.marked ∧ J.outer.matched p} ∩ {J | J.separated} := by
    ext J; simp only [Good, mem_setOf_eq, mem_inter_iff]; tauto
  rw [e]
  exact (marked_null hG μ).inter meas_separated.nullMeasurableSet

theorem good_null_fst {p : PairParameters} (hG : GoodBorelAE p) {β : Type*} [MeasurableSpace β]
    (ρ : Measure (AnnularCut × β)) [IsFiniteMeasure ρ] :
    NullMeasurableSet {z : AnnularCut × β | Good p z.1} ρ :=
  (good_null hG (ρ.map Prod.fst)).preimage ⟨measurable_fst, Measure.AbsolutelyContinuous.rfl⟩

theorem ae_map_null {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {f : α → β}
    {q : β → Prop} (hf : AEMeasurable f μ) (hq : NullMeasurableSet {y | q y} (μ.map f)) (h : ∀ᵐ x ∂μ, q (f x)) :
    ∀ᵐ y ∂μ.map f, q y := by
  rw [ae_iff]
  change (μ.map f) {y | q y}ᶜ = 0
  rw [Measure.map_apply₀ hf hq.compl]
  exact ae_iff.1 h

section Cut
variable {p : PairParameters} (hp : p.good) (h791 : T791) (hGB : GoodBorelAE p) (hCB : CrossingBorel)
  (hGP : GaussianProb p)
include hp h791

theorem growth_aemeas {I : AnnularCut} (hI : Good p I) {s : ℝ} (hs : s ∈ Ioo 0 I.modulus) :
    AEMeasurable (I.unselectedGrowth p s) (I.gaussian p) :=
  ((h791 p I hp hI.1 hI.2.1 hI.2.2).2.2.2.2.2.2.2 s hs).1.1

theorem sp_pos {I : AnnularCut} (hI : Good p I) : 0 < I.successProbability p :=
  (h791 p I hp hI.1 hI.2.1 hI.2.2).2.2.1

include hGP in
omit hp h791 in
theorem sp_ne_top {I : AnnularCut} (hI : Good p I) : I.successProbability p ≠ ⊤ := by
  have := hGP I hI.1
  exact measure_ne_top (I.gaussian p) _

include hCB in
theorem event_null {I : AnnularCut} (hI : Good p I) :
    NullMeasurableSet {h | I.crossing (I.experiment p h)} (I.gaussian p) :=
  ((h791 p I hp hI.1 hI.2.1 hI.2.2).1.1).nullMeasurable (hCB I hI.1)

include hGB

include hGP in
/-- Grown cuts are good, with the same outer data and the modulus of the level. -/
theorem grown_good {I : AnnularCut} (hI : Good p I) {s : ℝ} (hs : s ∈ Ioo 0 I.modulus) (hsep : Sep p I s) :
    ∀ᵐ J ∂I.growthLaw p s, Good p J ∧ J.outer = I.outer ∧ J.modulus = s := by
  have hgr := ((h791 p I hp hI.1 hI.2.1 hI.2.2).2.2.2.2.2.2.2 s hs).1
  have h1 : ∀ᵐ J ∂I.growthLaw p s, (J.marked ∧ J.outer.matched p) ∧ J.outer = I.outer ∧ J.modulus = s := by
    refine ae_map_null (μ := I.gaussian p) (f := I.unselectedGrowth p s) hgr.1 ?_ ?_
    · have := hGP I hI.1
      exact (marked_null hGB _).inter
        ((meas_outer (meas_outer_eq I.outer)).inter (meas_modulus (measurableSet_singleton s))).nullMeasurableSet
    · filter_upwards [hgr.2.1] with h hh
      obtain ⟨A, -, hout, hm, hmod, -⟩ := hh
      exact ⟨⟨hm, hout.symm ▸ hI.2.2⟩, hout, hmod⟩
  filter_upwards [h1, hsep] with J a b
  exact ⟨⟨a.1.1, b, a.1.2⟩, a.2.1, a.2.2⟩

include hCB hGP

/-- What `restarts` and `grows` give for one data cut and one level. -/
theorem restart_data {I : AnnularCut} (hI : Good p I) {s : ℝ} (hs : s ∈ Ioo 0 I.modulus) (hsep : Sep p I s) :
    ∃ K : AnnularCut → Measure (Fld I.window), Given (I.gaussian p) (I.unselectedGrowth p s) id K ∧
      (∀ᵐ J ∂I.growthLaw p s, Good p J ∧ J.modulus = s ∧
        K J {h | I.crossing (I.experiment p h)} = J.successProbability p) ∧
      ∀ u ∈ Ioo 0 s, ∀ᵐ J ∂I.growthLaw p s, ∀ B : Set AnnularCut, MeasurableSet B →
          K J (I.unselectedGrowth p u ⁻¹' B ∩ {h | I.crossing (I.experiment p h)}) =
            J.gaussian p (J.unselectedGrowth p u ⁻¹' B ∩ {h | J.crossing (J.experiment p h)}) ∧
          K J (I.unselectedGrowth p u ⁻¹' B) = J.growthLaw p u B := by
  have h9 := h791 p I hp hI.1 hI.2.1 hI.2.2
  have hgr := (h9.2.2.2.2.2.2.2 s hs).1
  have hre := (h9.2.2.2.2.2.2.2 s hs).2.1
  obtain ⟨K1, hK1, h1⟩ := hgr.2.2
  obtain ⟨⟨K2, hK2, h2⟩, hre2⟩ := hre
  have := hGP I hI.1
  have : StandardBorelSpace (Fld I.window) := LQGMetric.standardBorelSpace_distOn _
  obtain ⟨κ1, hM1, a1, c1⟩ := given_kernel hK1
  obtain ⟨κ2, hM2, a2, c2⟩ := given_kernel hK2
  have huniq : ∀ᵐ J ∂(I.gaussian p).map (I.unselectedGrowth p s), κ1 J = κ2 J :=
    Kernel.ae_eq_of_compProd_eq (c1.trans c2.symm)
  refine ⟨K2, hK2, ?_⟩
  have hg := grown_good hp h791 hGB hGP hI hs hsep
  have hbase : ∀ᵐ J ∂(I.gaussian p).map (I.unselectedGrowth p s), Good p J ∧ J.modulus = s ∧
      HasLawOn (K2 J) (restrictField J.window) (J.gaussian p) ∧
      (∀ᵐ h ∂K2 J, (I.crossing (I.experiment p h) ↔
        J.crossing (J.experiment p (restrictField J.window h)))) := by
    unfold AnnularCut.growthLaw at hg
    filter_upwards [hg, huniq, a1, a2, h1, h2] with J hJ hu e1 e2 r1 r2
    have e12 : K1 J = K2 J := by rw [← e1, hu, e2]
    exact ⟨hJ.1, hJ.2.2, e12 ▸ r1.1, r2 hJ.1.2.1⟩
  unfold AnnularCut.growthLaw
  refine ⟨?_, fun u hu => ?_⟩
  · filter_upwards [hbase] with J ⟨hJg, hmod, hlaw, hsame⟩
    have hE : NullMeasurableSet {h | J.crossing (J.experiment p h)} ((K2 J).map (restrictField J.window)) := by
      rw [hlaw.2]; exact event_null hp h791 hCB hJg
    refine ⟨hJg, hmod, ?_⟩
    have e : K2 J {h | I.crossing (I.experiment p h)} =
        K2 J (restrictField J.window ⁻¹' {h | J.crossing (J.experiment p h)}) :=
      measure_congr (by
        filter_upwards [hsame] with h hh
        exact propext hh)
    rw [e, ← Measure.map_apply₀ hlaw.1 hE, hlaw.2]
    rfl
  · obtain ⟨K3, hK3, h3⟩ := hre2 u hu
    obtain ⟨κ3, hM3, a3, c3⟩ := given_kernel hK3
    have huniq3 : ∀ᵐ J ∂(I.gaussian p).map (I.unselectedGrowth p s), κ3 J = κ2 J :=
      Kernel.ae_eq_of_compProd_eq (c3.trans c2.symm)
    filter_upwards [hbase, huniq3, a3, a2, h3] with J ⟨hJg, hmod, hlaw, hsame⟩ hu3 e3 e2 r3
    intro B hB
    have e32 : K3 J = K2 J := by rw [← e3, hu3, e2]
    have heq : ∀ᵐ h ∂K2 J,
        I.unselectedGrowth p u h = J.unselectedGrowth p u (restrictField J.window h) :=
      e32 ▸ r3 hJg.2.1
    have hE : NullMeasurableSet {h | J.crossing (J.experiment p h)} ((K2 J).map (restrictField J.window)) := by
      rw [hlaw.2]; exact event_null hp h791 hCB hJg
    have huJ : u ∈ Ioo 0 J.modulus := by rw [hmod]; exact hu
    have hG : NullMeasurableSet (J.unselectedGrowth p u ⁻¹' B) ((K2 J).map (restrictField J.window)) := by
      rw [hlaw.2]
      exact (growth_aemeas hp h791 hJg huJ).nullMeasurable hB
    constructor
    · have e : K2 J (I.unselectedGrowth p u ⁻¹' B ∩ {h | I.crossing (I.experiment p h)}) =
          K2 J (restrictField J.window ⁻¹'
            (J.unselectedGrowth p u ⁻¹' B ∩ {h | J.crossing (J.experiment p h)})) :=
        measure_congr (by
          filter_upwards [hsame, heq] with h hh hh'
          refine propext (and_congr ?_ hh)
          change I.unselectedGrowth p u h ∈ B ↔ J.unselectedGrowth p u (restrictField J.window h) ∈ B
          rw [hh'])
      rw [e, ← Measure.map_apply₀ hlaw.1 (hG.inter hE), hlaw.2]
    · have e : K2 J (I.unselectedGrowth p u ⁻¹' B) =
          K2 J (restrictField J.window ⁻¹' (J.unselectedGrowth p u ⁻¹' B)) :=
        measure_congr (by
          filter_upwards [heq] with h hh'
          change (I.unselectedGrowth p u h ∈ B) = (J.unselectedGrowth p u (restrictField J.window h) ∈ B)
          rw [hh'])
      rw [e, ← Measure.map_apply₀ hlaw.1 hG, hlaw.2]
      exact (Measure.map_apply_of_aemeasurable (growth_aemeas hp h791 hJg huJ) hB).symm

/-- Success of the data cut with the grown cut in `B` is the success probability of the grown cut. -/
theorem success_on {I : AnnularCut} (hI : Good p I) {s : ℝ} (hs : s ∈ Ioo 0 I.modulus) (hsep : Sep p I s) :
    AEMeasurable (fun J => J.successProbability p) (I.growthLaw p s) ∧
      ∀ B : Set AnnularCut, MeasurableSet B →
        I.gaussian p (I.unselectedGrowth p s ⁻¹' B ∩ {h | I.crossing (I.experiment p h)}) =
          ∫⁻ J in B, J.successProbability p ∂I.growthLaw p s := by
  obtain ⟨K, hK, h, -⟩ := restart_data hp h791 hGB hCB hGP hI hs hsep
  have := hGP I hI.1
  have h0 := given_null hK (event_null hp h791 hCB hI)
  have he : ∀ᵐ J ∂I.growthLaw p s,
      K J {h | I.crossing (I.experiment p h)} = J.successProbability p := by
    filter_upwards [h] with J hJ using hJ.2.2
  refine ⟨h0.1.congr he, fun B hB => ?_⟩
  rw [h0.2 B hB]
  exact lintegral_congr_ae (ae_restrict_of_ae he)

/-- Growth from a grown cut: still separated, and it composes. -/
theorem compose {I : AnnularCut} (hI : Good p I) {s u : ℝ} (hs : s ∈ Ioo 0 I.modulus) (hu : u ∈ Ioo 0 s)
    (hsep : Sep p I s) (hsepu : Sep p I u) :
    (∀ᵐ J ∂I.growthLaw p s, Sep p J u) ∧
    ∀ B : Set AnnularCut, MeasurableSet B →
      ∫⁻ J, selectedGrowth p J u B ∂selectedGrowth p I s = selectedGrowth p I u B := by
  have huI : u ∈ Ioo 0 I.modulus := ⟨hu.1, hu.2.trans hs.2⟩
  obtain ⟨K, hK, h, hlev⟩ := restart_data hp h791 hGB hCB hGP hI hs hsep
  have h := h.and (hlev u hu)
  have := hGP I hI.1
  have hGu := growth_aemeas hp h791 hI huI
  have hsepJ : ∀ᵐ J ∂I.growthLaw p s, Sep p J u := by
    have hN : NullMeasurableSet (I.unselectedGrowth p u ⁻¹' {J | J.separated}ᶜ) (I.gaussian p) :=
      hGu.nullMeasurable meas_separated.compl
    have h0 := given_null hK hN
    have hz : I.gaussian p (I.unselectedGrowth p u ⁻¹' {J | J.separated}ᶜ) = 0 := by
      rw [← Measure.map_apply_of_aemeasurable hGu meas_separated.compl]
      exact ae_iff.1 hsepu
    have h1 := h0.2 univ MeasurableSet.univ
    rw [preimage_univ, univ_inter, hz, Measure.restrict_univ] at h1
    have h2 := (lintegral_eq_zero_iff' h0.1).1 h1.symm
    unfold AnnularCut.growthLaw at h ⊢
    filter_upwards [h, h2] with J hJ hJ0
    have h3 := (hJ.2 _ meas_separated.compl).2
    refine ae_iff.2 ?_
    exact h3.symm.trans hJ0
  refine ⟨hsepJ, fun B hB => ?_⟩
  have hS : NullMeasurableSet (I.unselectedGrowth p u ⁻¹' B ∩ {h | I.crossing (I.experiment p h)})
      (I.gaussian p) := (hGu.nullMeasurable hB).inter (event_null hp h791 hCB hI)
  have h0 := given_null hK hS
  have hA := success_on hp h791 hGB hCB hGP hI hs hsep
  have hBu := success_on hp h791 hGB hCB hGP hI huI hsepu
  have hI0 : I.successProbability p ≠ 0 := (sp_pos hp h791 hI).ne'
  have hsmall : ∀ᵐ J ∂I.growthLaw p s,
      J.successProbability p / I.successProbability p * selectedGrowth p J u B =
        (I.successProbability p)⁻¹ *
          K J (I.unselectedGrowth p u ⁻¹' B ∩ {h | I.crossing (I.experiment p h)}) := by
    filter_upwards [h, hsepJ] with J hJ hJs
    have hJg : Good p J := hJ.1.1
    have huJ : u ∈ Ioo 0 J.modulus := by rw [hJ.1.2.1]; exact hu
    have hJ0 : J.successProbability p ≠ 0 := (sp_pos hp h791 hJg).ne'
    have hJt : J.successProbability p ≠ ⊤ := sp_ne_top hGP hJg
    have hsJ := success_on hp h791 hGB hCB hGP hJg huJ hJs
    have e1 : selectedGrowth p J u B = (∫⁻ J' in B, J'.successProbability p ∂J.growthLaw p u) *
        (J.successProbability p)⁻¹ := by
      rw [selectedGrowth, withDensity_apply _ hB]
      simp only [div_eq_mul_inv]
      exact lintegral_mul_const'' _ hsJ.1.restrict
    rw [e1, ← hsJ.2 B hB, ← (hJ.2 B hB).1]
    set X := K J (I.unselectedGrowth p u ⁻¹' B ∩ {h | I.crossing (I.experiment p h)})
    rw [div_eq_mul_inv]
    calc J.successProbability p * (I.successProbability p)⁻¹ * (X * (J.successProbability p)⁻¹)
        = (J.successProbability p * (J.successProbability p)⁻¹) * ((I.successProbability p)⁻¹ * X) := by ring
      _ = (I.successProbability p)⁻¹ * X := by rw [ENNReal.mul_inv_cancel hJ0 hJt, one_mul]
  have hdens : AEMeasurable (fun J => J.successProbability p / I.successProbability p) (I.growthLaw p s) := by
    simp only [div_eq_mul_inv]
    exact hA.1.mul_const _
  have hg : AEMeasurable (fun J => selectedGrowth p J u B) (I.growthLaw p s) := by
    have hquot : AEMeasurable (fun J => (J.successProbability p)⁻¹ *
        K J (I.unselectedGrowth p u ⁻¹' B ∩ {h | I.crossing (I.experiment p h)})) (I.growthLaw p s) :=
      hA.1.inv.mul h0.1
    refine hquot.congr ?_
    filter_upwards [h, hsmall] with J hJ hs'
    have hJg : Good p J := hJ.1.1
    have hJ0 : J.successProbability p ≠ 0 := (sp_pos hp h791 hJg).ne'
    have hJt : J.successProbability p ≠ ⊤ := sp_ne_top hGP hJg
    have hIt : I.successProbability p ≠ ⊤ := sp_ne_top hGP hI
    set X := K J (I.unselectedGrowth p u ⁻¹' B ∩ {h | I.crossing (I.experiment p h)})
    set a := J.successProbability p
    set b := I.successProbability p
    set g := selectedGrowth p J u B
    have key : a * g = X := by
      have h1 : b * (a / b * g) = b * (b⁻¹ * X) := by rw [hs']
      rw [← mul_assoc, ← mul_assoc, ENNReal.mul_div_cancel hI0 hIt, ENNReal.mul_inv_cancel hI0 hIt, one_mul] at h1
      exact h1
    rw [← key, ← mul_assoc, ENNReal.inv_mul_cancel hJ0 hJt, one_mul]
  have e2 : ∫⁻ J, selectedGrowth p J u B ∂selectedGrowth p I s =
      ∫⁻ J, J.successProbability p / I.successProbability p * selectedGrowth p J u B ∂I.growthLaw p s :=
    lintegral_withDensity_eq_lintegral_mul₀ hdens hg
  have e3 : ∫⁻ J, K J (I.unselectedGrowth p u ⁻¹' B ∩ {h | I.crossing (I.experiment p h)}) ∂I.growthLaw p s =
      I.gaussian p (I.unselectedGrowth p u ⁻¹' B ∩ {h | I.crossing (I.experiment p h)}) := by
    have h1 := h0.2 univ MeasurableSet.univ
    rw [preimage_univ, univ_inter, Measure.restrict_univ] at h1
    exact h1.symm
  have h4 : ∫⁻ J, K J (I.unselectedGrowth p u ⁻¹' B ∩ {h | I.crossing (I.experiment p h)}) *
        (I.successProbability p)⁻¹ ∂I.growthLaw p s =
      (∫⁻ J, K J (I.unselectedGrowth p u ⁻¹' B ∩ {h | I.crossing (I.experiment p h)}) ∂I.growthLaw p s) *
        (I.successProbability p)⁻¹ := lintegral_mul_const'' _ h0.1
  rw [e2, lintegral_congr_ae hsmall]
  simp_rw [mul_comm ((I.successProbability p)⁻¹)]
  rw [h4, e3, hBu.2 B hB, selectedGrowth, withDensity_apply _ hB]
  simp only [div_eq_mul_inv]
  exact (lintegral_mul_const'' _ hBu.1.restrict).symm

/-- The law of the cut of a selected crossing is the weighted growth law. -/
theorem selected_map {Ψ : AnnularCut × DirectedPair → AnnularCut} (hΨ : Measurable Ψ) {I : AnnularCut}
    (hI : Good p I) {s : ℝ} (hs : s ∈ Ioo 0 I.modulus) (hsep : Sep p I s)
    (hae : ∀ᵐ h ∂I.gaussian p, I.crossing (I.experiment p h) →
      I.unselectedGrowth p s h = Ψ (I, I.experiment p h)) :
    (I.selected p).map (fun y => Ψ (I, y)) = selectedGrowth p I s := by
  have hf : Measurable (fun y : DirectedPair => Ψ (I, y)) := hΨ.comp measurable_prodMk_left
  have hex : AEMeasurable (I.experiment p) (I.gaussian p) := (h791 p I hp hI.1 hI.2.1 hI.2.2).1.1
  have hA := success_on hp h791 hGB hCB hGP hI hs hsep
  have hcr := hCB I hI.1
  ext B hB
  have htot : (((I.gaussian p).map (I.experiment p)).restrict {x | I.crossing x}) univ =
      I.successProbability p := by
    rw [Measure.restrict_apply_univ, Measure.map_apply_of_aemeasurable hex hcr]
    rfl
  have hpart : (((I.gaussian p).map (I.experiment p)).restrict {x | I.crossing x}) ((fun y => Ψ (I, y)) ⁻¹' B) =
      I.gaussian p (I.unselectedGrowth p s ⁻¹' B ∩ {h | I.crossing (I.experiment p h)}) := by
    rw [Measure.restrict_apply (hf hB), Measure.map_apply_of_aemeasurable hex ((hf hB).inter hcr)]
    refine measure_congr ?_
    filter_upwards [hae] with h hh
    refine propext (and_congr_left fun hc => ?_)
    change Ψ (I, I.experiment p h) ∈ B ↔ I.unselectedGrowth p s h ∈ B
    rw [hh hc]
  rw [Measure.map_apply hf hB]
  unfold AnnularCut.selected normalize
  rw [Measure.smul_apply, htot, hpart, hA.2 B hB, selectedGrowth, withDensity_apply _ hB, smul_eq_mul, mul_comm]
  simp only [div_eq_mul_inv]
  exact (lintegral_mul_const'' _ hA.1.restrict).symm

end Cut

end IGBlueprint.SelSupplier3
end
end SelSupplier3
