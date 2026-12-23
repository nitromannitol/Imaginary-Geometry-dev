import IGBlueprint.S77SupportData
import IGBlueprint.S78AnnulusData
import IGBlueprint.S79GaussianData
import IGBlueprint.S80ClockData
import IGBlueprint.S80EntranceData
import IGBlueprint.S81EndsData
import IGBlueprint.S77OrderedData
import IGBlueprint.Lib.N79_1FieldCode
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.CurveMeas
import IGBlueprint.Lib.N5_4PrefixLanding
import IGBlueprint.Lib.N21_2Projective
import IGBlueprint.Lib.N27_1PrefixState
import QuantumZipper.Proofs.Probability.BMExistence
import QuantumZipper.Proofs.Probability.BrownianPathMeas
import IGBlueprint.S76LimitData
import IGBlueprint.S29ConesData
import IGBlueprint.S29BanksData
import IGBlueprint.S30AccessData
import IGBlueprint.S60ShoreData
import IGBlueprint.Lib.SphereTopology
import IGBlueprint.Lib.N2_3Restrict
import IGBlueprint.Lib.N4_1Transfer
import IGBlueprint.Lib.N4_5ZQ
import IGBlueprint.Lib.N1_1LiftCut
import IGBlueprint.Lib.N4_6Transfer
import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import IGBlueprint.Lib.N2_3Patch

/-! The part S77OrderedData of BlockQ2 comes from the tree here, because N79_1FieldCode imports it (as in GrowRoot of 79.1). -/













/-! # Root of node 80.4 (writer x3)

Everything above this line is a copy of `board2/x2/BlockQ2.lean` behind some extra imports. -/

namespace IGBlueprint.Root80_4

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

/-! ## The records are standard Borel (copy of `neon4/lean/IGBlueprint/Lib/N79_1Standard.lean`) -/

theorem standard_of_equiv {α β : Type*} [mα : MeasurableSpace α] [MeasurableSpace β] [StandardBorelSpace β]
    (e : α ≃ᵐ β) : StandardBorelSpace α := by
  obtain ⟨tβ, hbβ, hpβ⟩ := StandardBorelSpace.polish (α := β)
  letI t : TopologicalSpace α := TopologicalSpace.induced e inferInstance
  have h : α ≃ₜ β :=
    { e.toEquiv with
      continuous_toFun := continuous_induced_dom
      continuous_invFun := by
        refine continuous_induced_rng.2 ?_
        have : (e ∘ e.toEquiv.invFun) = id := funext e.toEquiv.right_inv
        rw [this]
        exact continuous_id }
  have : PolishSpace α := h.isClosedEmbedding.polishSpace
  have : BorelSpace α := by
    refine ⟨?_⟩
    exact e.measurableEmbedding.comap_eq.symm.trans
      ((congrArg (MeasurableSpace.comap e) hbβ.measurable_eq).trans borel_comap.symm)
  infer_instance

theorem standard_of_observed {Ω X : Type} [MeasurableSpace X] [StandardBorelSpace X] (F : Ω → X) (G : X → Ω)
    (hG : ∀ ω, G (F ω) = ω) (hF : ∀ x, F (G x) = x) : @StandardBorelSpace Ω (observed F) := by
  letI : MeasurableSpace Ω := observed F
  refine standard_of_equiv
    { toFun := F, invFun := G, left_inv := hG, right_inv := hF,
      measurable_toFun := comap_measurable F, measurable_invFun := ?_ }
  refine measurable_comap_iff.2 ?_
  have : F ∘ G = id := funext hF
  show Measurable (F ∘ G)
  rw [this]
  exact measurable_id

theorem option_standard {α : Type} [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α] :
    StandardBorelSpace (Option α) := by
  classical
  obtain ⟨a₀⟩ := ‹Nonempty α›
  let s : Set (Bool × α) := {x | x.1 = true ∨ x.2 = a₀}
  have hs : MeasurableSet s :=
    (measurable_fst (measurableSet_singleton true)).union (measurable_snd (measurableSet_singleton a₀))
  have := hs.standardBorel
  let f : Option α → s := fun o => o.elim ⟨(false, a₀), Or.inr rfl⟩ fun a => ⟨(true, a), Or.inl rfl⟩
  let g : s → Option α := fun x => if x.1.1 then some x.1.2 else none
  have hsome : Measurable (some : α → Option α) := by
    refine measurable_generateFrom fun B hB => ?_
    rcases hB with rfl | ⟨A, hA, rfl⟩
    · have : (some : α → Option α) ⁻¹' {none} = ∅ := by ext; simp
      rw [this]; exact MeasurableSet.empty
    · rwa [(Option.some_injective α).preimage_image]
  have hk : Measurable (fun o : Option α => (f o).1) := by
    intro B hB
    have e : (fun o => (f o).1) ⁻¹' B =
        some '' ((fun a => ((true, a) : Bool × α)) ⁻¹' B) ∪ ({none} ∩ {_o | (false, a₀) ∈ B}) := by
      ext (_ | a) <;> simp [f]
    rw [e]
    refine (MeasurableSpace.measurableSet_generateFrom
      (Or.inr ⟨_, measurable_prodMk_left hB, rfl⟩)).union ?_
    by_cases h : (false, a₀) ∈ B
    · simp only [h, setOf_true, inter_univ]
      exact MeasurableSpace.measurableSet_generateFrom (Or.inl rfl)
    · simp only [h, setOf_false, inter_empty]; exact MeasurableSet.empty
  have hf : Measurable f := hk.subtype_mk
  refine standard_of_equiv
    { toFun := f, invFun := g, left_inv := ?_, right_inv := ?_, measurable_toFun := hf, measurable_invFun := ?_ }
  · rintro (_ | a) <;> simp [f, g]
  · rintro ⟨⟨b, a⟩, h⟩
    cases b
    · have : a = a₀ := h.resolve_left (by simp)
      subst this
      simp [f, g]
    · simp [f, g]
  · exact Measurable.ite ((measurable_fst.comp measurable_subtype_coe) (measurableSet_singleton true))
      (hsome.comp (measurable_snd.comp measurable_subtype_coe)) measurable_const

theorem list_standard {α : Type} [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α] :
    StandardBorelSpace (List α) := by
  classical
  have : StandardBorelSpace (Option α) := option_standard
  let E : List α → (ℕ → Option α) := fun l i => l[i]?
  let s : Set (ℕ → Option α) := {f | ∃ n, ∀ i, f i = none ↔ n ≤ i}
  have hs : MeasurableSet s := by
    have : s = ⋃ n, ⋂ i, {f : ℕ → Option α | f i = none ↔ n ≤ i} := by
      ext f; simp [s]
    rw [this]
    refine MeasurableSet.iUnion fun n => MeasurableSet.iInter fun i => ?_
    have hnone : MeasurableSet ({none} : Set (Option α)) :=
      MeasurableSpace.measurableSet_generateFrom (Or.inl rfl)
    have h0 : MeasurableSet {f : ℕ → Option α | f i = none} := by
      show MeasurableSet ((fun f : ℕ → Option α => f i) ⁻¹' {none})
      exact measurable_pi_apply i hnone
    by_cases h : n ≤ i
    · simpa only [h, iff_true] using h0
    · simp only [h, iff_false]; exact h0.compl
  have := hs.standardBorel
  have hmem : ∀ l, E l ∈ s := fun l => ⟨l.length, fun i => List.getElem?_eq_none_iff⟩
  choose len hlen using fun f : s => f.2
  have hsome : ∀ (f : s) (i : Fin (len f)), (f.1 i).isSome := fun f i => by
    rw [Option.isSome_iff_ne_none, Ne, hlen f]
    exact not_le.2 i.2
  let D : s → List α := fun f => List.ofFn fun i : Fin (len f) => (f.1 i).get (hsome f i)
  have hED : ∀ f : s, E (D f) = f.1 := by
    intro f
    funext i
    simp only [E, D, List.getElem?_ofFn]
    split_ifs with h
    · simp
    · exact ((hlen f i).2 (not_lt.1 h)).symm
  have hinj : Function.Injective E := fun a b h => List.ext_getElem? fun i => congrFun h i
  refine standard_of_equiv
    { toFun := fun l => ⟨E l, hmem l⟩, invFun := D, left_inv := fun l => hinj (hED _),
      right_inv := fun f => Subtype.ext (hED f),
      measurable_toFun := (comap_measurable E).subtype_mk, measurable_invFun := ?_ }
  refine measurable_comap_iff.2 ?_
  have : E ∘ D = Subtype.val := funext hED
  show Measurable (E ∘ D)
  rw [this]
  exact measurable_subtype_coe

set_option synthInstance.maxSize 1000 in
theorem outer_standard : StandardBorelSpace OuterObservation := by
  have : StandardBorelSpace Marks := list_standard (α := ℝ × ℝ)
  exact standard_of_observed
    (fun M : OuterObservation => (M.paths, M.receiverEnds, M.jumps, M.offsets, M.seeds, M.spots))
    (fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2⟩) (fun _ => rfl) (fun _ => rfl)

set_option synthInstance.maxSize 1000 in
theorem cut_standard : StandardBorelSpace AnnularCut := by
  have : StandardBorelSpace OuterObservation := outer_standard
  exact standard_of_observed
    (fun I : AnnularCut => (I.outer, I.stub, I.time, I.modulus, I.driver, I.force))
    (fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2⟩) (fun _ => rfl) (fun _ => rfl)

theorem cut_tuple : Measurable
    (fun I : AnnularCut => (I.outer, I.stub, I.time, I.modulus, I.driver, I.force)) :=
  comap_measurable _

theorem cut_outer : Measurable (fun I : AnnularCut => I.outer) := measurable_fst.comp cut_tuple
theorem cut_stub : Measurable (fun I : AnnularCut => I.stub) :=
  measurable_fst.comp (measurable_snd.comp cut_tuple)
theorem cut_modulus : Measurable (fun I : AnnularCut => I.modulus) :=
  measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp cut_tuple)))
theorem cut_driver : Measurable (fun I : AnnularCut => I.driver) :=
  measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
    (measurable_snd.comp cut_tuple))))
theorem cut_force : Measurable (fun I : AnnularCut => I.force) :=
  measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
    (measurable_snd.comp cut_tuple))))

/-! ## The strict prefix relation is Borel (proof of `Lib.N42_2.measurable_prefix`, whose module cannot be
imported here) -/

attribute [-instance] IGBlueprint.curveTopology in
theorem measurable_strictPrefix : MeasurableSet {q : Curve × Curve | q.1.StrictPrefix q.2} := by
  have key : ∀ D q : Curve, D.Prefix q ↔ ∀ n : ℕ, ∃ m : ℕ,
      dist D (q.part 0 ((TopologicalSpace.denseSeq unitInterval m : unitInterval) : ℝ)) < 1 / ((n : ℝ) + 1) := by
    intro D q
    have hg : Continuous fun t : unitInterval => q.part 0 (t : ℝ) :=
      (N5_4.continuous_prefix q).comp continuous_subtype_val
    have h1 : D.Prefix q ↔ D ∈ range fun t : unitInterval => q.part 0 (t : ℝ) :=
      ⟨fun ⟨t, ht, e⟩ => ⟨⟨t, ht⟩, e⟩, fun ⟨t, e⟩ => ⟨t, t.2, e⟩⟩
    have h2 : (range fun t : unitInterval => q.part 0 (t : ℝ)) =
        closure (range ((fun t : unitInterval => q.part 0 (t : ℝ)) ∘
          TopologicalSpace.denseSeq unitInterval)) := by
      refine Subset.antisymm ?_
        (closure_minimal (by rintro _ ⟨m, rfl⟩; exact ⟨_, rfl⟩) (isCompact_range hg).isClosed)
      exact hg.range_subset_closure_image_dense (TopologicalSpace.denseRange_denseSeq unitInterval) |>.trans
        (closure_mono (by rw [range_comp]))
    rw [h1, h2, Metric.mem_closure_iff]
    constructor
    · intro h n
      obtain ⟨_, ⟨m, rfl⟩, h3⟩ := h (1 / ((n : ℝ) + 1)) (by positivity)
      exact ⟨m, h3⟩
    · intro h ε hε
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      obtain ⟨m, hm⟩ := h n
      exact ⟨_, ⟨m, rfl⟩, hm.trans hn⟩
  have e : {q : Curve × Curve | q.1.Prefix q.2} = ⋂ n : ℕ, ⋃ m : ℕ,
      {q : Curve × Curve | dist q.1
        (q.2.part 0 ((TopologicalSpace.denseSeq unitInterval m : unitInterval) : ℝ)) < 1 / ((n : ℝ) + 1)} := by
    ext q
    simp only [mem_setOf_eq, mem_iInter, mem_iUnion]
    exact key q.1 q.2
  have hpre : MeasurableSet {q : Curve × Curve | q.1.Prefix q.2} := by
    rw [e]
    have hp : ∀ t : ℝ, Measurable fun c : Curve => c.part 0 t := fun t =>
      CurveMeas.measurable_part.comp (measurable_id.prodMk (measurable_const (a := ((0, t) : ℝ × ℝ))))
    refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun m => ?_
    exact measurableSet_lt (measurable_fst.dist ((hp _).comp measurable_snd)) measurable_const
  exact hpre.inter (isClosed_eq continuous_fst continuous_snd).measurableSet.compl

/-! ## The nodes taken as hypotheses, word for word -/

def N79_1 : Prop :=
  ∀ (p : PairParameters) (I : AnnularCut) (hp : p.good)
    (hI : I.marked) (hs : I.separated) (hm : I.outer.matched p),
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

def N80_1 : Prop :=
  ∀ (p : PairParameters) (hp : p.good) (M : OuterObservation) (hM : M.good) (hm : M.matched p),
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

def N80_2 : Prop :=
  ∀ (p : PairParameters) (hp : p.good) (M : OuterObservation) (hM : M.good) (hm : M.matched p)
    (a : ℝ) (ha : a ∈ Ioo 0 1),
    let L := Real.log a⁻¹
    ∃ s₀ > L, ∀ I : AnnularCut, I.marked → I.separated → I.outer = M →
      s₀ ≤ I.modulus → testCircle I a →
      NormalAt ((I.gaussian p).map (fixedCircle p I a))
        (L*I.slope p) (L-L^2/I.modulus) ∧
      (∀ s ∈ Ioo s₀ I.modulus,
        (∀ᵐ J ∂I.growthLaw p s, testCircle J a ∧ J.separated) →
        NormalAt ((I.growthLaw p s).map (fun J => J.slope p-I.slope p)) 0
          (s⁻¹-I.modulus⁻¹)) ∧
      ∀ F : Fld I.window → AnnularCut, AEMeasurable F (I.gaussian p) →
        (∀ᵐ h ∂I.gaussian p, I.grownIn p h (F h).modulus (F h) ∧
          (F h).modulus ∈ Icc (I.modulus-2) I.modulus ∧ testCircle (F h) a) →
        Conditional (I.gaussian p) F id
          (fun J R => HasLawOn R (restrictField J.window) (J.gaussian p)) →
        2 < I.modulus →
        (∫ h, ((F h).slope p-I.slope p)^2 ∂I.gaussian p) ≤
          (I.modulus-2)⁻¹-I.modulus⁻¹

def N80_3 : Prop :=
  ∀ (p : PairParameters) (hp : p.good) (M : OuterObservation) (hM : M.good) (hm : M.matched p),
    ∃ s₀, ∀ a b C : ℝ, s₀ ≤ a → a ≤ b → 0 ≤ C →
      ∃ ε > (0 : ℝ≥0∞), ∀ I : AnnularCut,
        I.marked → I.separated → I.outer = M → I.modulus ∈ Icc a b →
        |I.slope p| ≤ C → ε ≤ I.successProbability p


/-! ## The named pieces -/

/-- PIECE `Entrance` (pure probability, no geometry): an entrance law of Brownian motion seen at the times
`u n ↓ 0`, with a σ-finite base, has a limit and is Brownian motion started from the limit. -/
def Entrance : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (R : Measure Ω) (C : ℕ → Ω → ℝ) (u : ℕ → ℝ),
    (∀ n, 0 < u n) → StrictAnti u → Tendsto u atTop (𝓝 0) → (∀ n, AEMeasurable (C n) R) →
    (∀ c : ℝ, R {x | |C 0 x| ≤ c} < ⊤) →
    (∀ n (f : ℝ × (Fin n → ℝ) → ℝ≥0∞), Measurable f →
      ∫⁻ x, f (C n x, fun i => C i x - C (i+1) x) ∂R =
        ∫⁻ x, ∫⁻ y, f (C n x, y) ∂(Measure.pi fun i : Fin n => gaussianReal 0 (u i - u (i+1)).toNNReal) ∂R) →
    ∃ c : Ω → ℝ, AEMeasurable c R ∧ (∀ᵐ x ∂R, Tendsto (fun n => C n x) atTop (𝓝 (c x))) ∧
      (∀ a : ℝ, R {x | |c x| ≤ a} < ⊤) ∧
      ∀ P : Measure (ℝ≥0 → ℝ),
        (∃ (N : Experiment) (B : ℝ≥0 → N.space → ℝ),
          IsBrownianReal B N.law ∧ HasLawOn N.law (fun ω t => B t ω) P) →
        ∀ n (f : ℝ × (Fin (n+1) → ℝ) → ℝ≥0∞), Measurable f →
          ∫⁻ x, f (c x, fun i => C i x) ∂R = ∫⁻ x, ∫⁻ X, f (c x, fun i => c x + X (u i).toNNReal) ∂P ∂R

/-- PIECE `FieldExtension`: a chain of cuts with the growth transitions carries one field on the punctured
domain whose restriction to the window of each cut has the law of that cut. -/
def FieldExtension (p : PairParameters) : Prop :=
  N79_1 → ∀ M : OuterObservation, M.good → M.matched p → ∀ s : ℕ → ℝ, (∀ n, 0 < s n) → StrictMono s →
    Tendsto s atTop atTop → ∀ Q : Measure (ℕ → AnnularCut), SigmaFinite Q →
    (∀ n, SigmaFinite (Q.map fun I => I n)) →
    (∀ᵐ I ∂Q, (∀ n, (I n).marked ∧ (I n).separated ∧ (I n).outer = M ∧ (I n).modulus = s n) ∧
      (⋃ n, (I n).region) = M.region \ {pt 0} ∧ ∀ i n, i < n → (I n).stub.StrictPrefix (I i).stub) →
    (∀ i n, i < n → Given Q (fun I => I n) (fun I => I i) (fun J => J.growthLaw p (s i))) →
    (∀ i (f : (ℕ → AnnularCut) × AnnularCut → ℝ≥0∞), Measurable f →
      ∫⁻ I, f (fun k => I (i+1+k), I i) ∂Q =
        ∫⁻ I, ∫⁻ J, f (fun k => I (i+1+k), J) ∂(I (i+1)).growthLaw p (s i) ∂Q) →
    ∃ R : Measure (markedHistory M), R.map Prod.fst = Q ∧
      ∀ n, Conditional R (fun x => x.1 n) id
        (fun J P => HasLawOn P (fun x => restrictField J.window x.2) (J.gaussian p))

def GoodCut (p : PairParameters) (I : AnnularCut) := I.marked ∧ I.separated ∧ I.outer.matched p

/-- `LawCode` of 79.1 (c3; group L proves it): the law of the field of a cut, read in the code, is measurable in the cut. -/
def LawCode (p : PairParameters) : Prop :=
  ∀ μ : Measure AnnularCut, IsFiniteMeasure μ → (∀ᵐ I ∂μ, GoodCut p I) →
    (∀ᵐ I ∂μ, IsProbabilityMeasure (I.gaussian p)) ∧
    AEMeasurable (fun I : AnnularCut => (I.gaussian p).map (IGBlueprint.Lib.N79_1Field.code I.window)) μ

/-! The piece (ig-general, 23 December 2026). Not a word of the statement changes. Further hypotheses of the theorem are
allowed only as named pieces with a supplier (see ASSIGN.md). -/

/-- `GrowthCode` (it follows from `joint_law_measurable` of 79.1, c3): the joint law of the field
code and of the grown cut depends measurably on the cut and the level. -/
def GrowthCode (p : PairParameters) : Prop :=
  ∀ μ : Measure (AnnularCut × ℝ), IsFiniteMeasure μ →
    (∀ᵐ z ∂μ, GoodCut p z.1 ∧ z.2 ∈ Ioo 0 z.1.modulus) →
    AEMeasurable (fun z : AnnularCut × ℝ => (z.1.gaussian p).map
      (fun h => (IGBlueprint.Lib.N79_1Field.code z.1.window h, z.1.unselectedGrowth p z.2 h))) μ


/-- Given the whole tail of cuts from `n + 1` on, the cut `n` and the field off the cut `n + 1` are the growth of a field
with the law of the cut `n + 1`, and that field. -/
def TailCoupled (p : PairParameters) (M : OuterObservation) (s : ℕ → ℝ)
    (R : Measure (markedHistory M)) : Prop :=
  ∀ n, Conditional R (fun x => fun k => x.1 (n + 1 + k)) (fun x => (x.1 n, x.2))
    (fun T Q => HasLawOn Q (fun y => (y.1, restrictField (T 0).window y.2))
      (((T 0).gaussian p).map (fun h => ((T 0).unselectedGrowth p (s n) h, h))))

/-- PIECE `CoupledExtension`: `FieldExtension` with a stronger conclusion. The hypotheses are those of `FieldExtension`, word
for word. The field has the law of each cut given the WHOLE tail of cuts from it on, and each cut is the growth, in this same
field, of the next larger one. -/
def CoupledExtension (p : PairParameters) : Prop :=
  N79_1 → ∀ M : OuterObservation, M.good → M.matched p → ∀ s : ℕ → ℝ, (∀ n, 0 < s n) → StrictMono s →
    Tendsto s atTop atTop → ∀ Q : Measure (ℕ → AnnularCut), SigmaFinite Q →
    (∀ n, SigmaFinite (Q.map fun I => I n)) →
    (∀ᵐ I ∂Q, (∀ n, (I n).marked ∧ (I n).separated ∧ (I n).outer = M ∧ (I n).modulus = s n) ∧
      (⋃ n, (I n).region) = M.region \ {pt 0} ∧ ∀ i n, i < n → (I n).stub.StrictPrefix (I i).stub) →
    (∀ i n, i < n → Given Q (fun I => I n) (fun I => I i) (fun J => J.growthLaw p (s i))) →
    (∀ i (f : (ℕ → AnnularCut) × AnnularCut → ℝ≥0∞), Measurable f →
      ∫⁻ I, f (fun k => I (i+1+k), I i) ∂Q =
        ∫⁻ I, ∫⁻ J, f (fun k => I (i+1+k), J) ∂(I (i+1)).growthLaw p (s i) ∂Q) →
    ∃ R : Measure (markedHistory M), R.map Prod.fst = Q ∧
      (∀ n, Conditional R (fun x => fun k => x.1 (n + k)) id
        (fun T P => HasLawOn P (fun x => restrictField (T 0).window x.2) ((T 0).gaussian p))) ∧
      TailCoupled p M s R

namespace Piece

open IGBlueprint.Lib.N79_1Field IGBlueprint.Lib.N79_1Cross

/-- The window of the punctured domain, on which the extended field lives. -/
noncomputable abbrev Uinf (M : OuterObservation) : Window := win (pt ⁻¹' (M.region \ {pt 0}))

/-- The part of a code that belongs to the blocks inside the window `V`. -/
noncomputable def mask (V : Window) (c : Code) : Code := fun j =>
  if (block j.1 : Set ℂ) ⊆ V then c j else 0

/-- The open window inside a block. -/
def bwin (l : List Disc) : Window := ⟨interior (block l), isOpen_interior⟩

/-- A block fits in the window of a cut whose outer observation is `M`: it lies in the region of `M` and in the
component of the pole in the complement of the stub. -/
def Fit (M : OuterObservation) (l : List Disc) : Set AnnularCut :=
  {J | pt '' (block l : Set ℂ) ⊆ M.region ∧ pt '' (block l : Set ℂ) ⊆ connectedComponentIn J.stub.traceᶜ pole}

/-- The mask of a code by the window of a cut, written with the measurable condition `Fit`. -/
noncomputable def maskF (M : OuterObservation) (J : AnnularCut) (c : Code) : Code := fun j =>
  if J ∈ Fit M j.1 then c j else 0

/-- A code is good for a cut if it vanishes off the blocks that fit, and its part on each fitting block is the code
of a field. -/
def GoodF (M : OuterObservation) (J : AnnularCut) (c : Code) : Prop :=
  (∀ j : Index, J ∉ Fit M j.1 → c j = 0) ∧ ∀ l, J ∈ Fit M l → mask (bwin l) c ∈ range (code (bwin l))

/-- The almost sure description of a chain of cuts. -/
def ChainAE (M : OuterObservation) (s : ℕ → ℝ) (I : ℕ → AnnularCut) : Prop :=
  (∀ n, (I n).marked ∧ (I n).separated ∧ (I n).outer = M ∧ (I n).modulus = s n) ∧
    (⋃ n, (I n).region) = M.region \ {pt 0} ∧ ∀ i n, i < n → (I n).stub.StrictPrefix (I i).stub

/-! ### General measure theory -/

/-- An almost sure property along a measurable map between standard Borel spaces holds almost everywhere under
the image measure, measurable or not. -/
theorem ae_map_of_ae {Ω Y : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Y]
    [StandardBorelSpace Y] (Q : Measure Ω) [SFinite Q] {f : Ω → Y} (hf : Measurable f) {P : Y → Prop}
    (h : ∀ᵐ ω ∂Q, P (f ω)) : ∀ᵐ y ∂Q.map f, P y := by
  have h' : ∀ᵐ y ∂Q.toFinite.map f, P y :=
    IGBlueprint.Lib.N4_6.ae_map_of_injOn hf measurable_id MeasurableSet.univ (injOn_id _)
      (ae_of_all _ fun _ => mem_univ _) (by rw [ae_toFinite]; exact h)
  exact ((absolutelyContinuous_toFinite Q).map hf).ae_le h'

/-- A measure-valued map that is almost everywhere measurable and almost everywhere a probability agrees almost
everywhere with a Markov kernel. -/
theorem exists_version {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Nonempty Y]
    (μ : Measure X) (f : X → Measure Y) (hf : AEMeasurable f μ)
    (hp : ∀ᵐ x ∂μ, IsProbabilityMeasure (f x)) :
    ∃ κ : Kernel X Y, IsMarkovKernel κ ∧ ∀ᵐ x ∂μ, κ x = f x := by
  set g := hf.mk f
  have hgm : Measurable g := hf.measurable_mk
  have hS : MeasurableSet {x | g x univ = 1} :=
    ((Measure.measurable_coe MeasurableSet.univ).comp hgm) (measurableSet_singleton 1)
  let κ : Kernel X Y := ⟨fun x => if g x univ = 1 then g x else Measure.dirac (Classical.arbitrary Y),
    Measurable.ite hS hgm measurable_const⟩
  refine ⟨κ, ⟨fun x => ?_⟩, ?_⟩
  · show IsProbabilityMeasure (if g x univ = 1 then g x else _)
    split_ifs with h
    · exact ⟨h⟩
    · infer_instance
  · filter_upwards [hf.ae_eq_mk, hp] with x h1 h2
    show (if g x univ = 1 then g x else _) = f x
    have h3 : g x = f x := h1.symm
    have h4 : g x univ = 1 := by rw [h3]; exact measure_univ
    rw [if_pos h4, h3]

/-- Disintegration along a map whose image measure is σ-finite. -/
theorem exists_disint {Ω X : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    [MeasurableSpace X] (R : Measure Ω) (F : Ω → X) (hF : Measurable F) [SigmaFinite (R.map F)] :
    ∃ K : Kernel X Ω, IsMarkovKernel K ∧ ∀ G : X × Ω → ℝ≥0∞, Measurable G →
      ∫⁻ ω, G (F ω, ω) ∂R = ∫⁻ x, ∫⁻ ω, G (x, ω) ∂K x ∂(R.map F) := by
  obtain ⟨g, hg0, hgm, hgi⟩ := exists_pos_lintegral_lt_of_sigmaFinite (R.map F) one_ne_zero
  have hgm' : Measurable fun x => (g x : ℝ≥0∞) := measurable_coe_nnreal_ennreal.comp hgm
  have hFid : Measurable fun ω => (F ω, ω) := hF.prodMk measurable_id
  set w : Ω → ℝ≥0∞ := fun ω => (g (F ω) : ℝ≥0∞) with hw
  have hwm : Measurable w := hgm'.comp hF
  set ρ : Measure (X × Ω) := (R.withDensity w).map fun ω => (F ω, ω) with hρ
  have hfin : IsFiniteMeasure ρ := by
    refine ⟨?_⟩
    rw [hρ, Measure.map_apply hFid MeasurableSet.univ, preimage_univ, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, hw, ← lintegral_map hgm' hF]
    exact hgi.trans ENNReal.one_lt_top
  have hfst : ρ.fst = (R.withDensity w).map F := by
    rw [Measure.fst, hρ, Measure.map_map measurable_fst hFid]; rfl
  refine ⟨ρ.condKernel, inferInstance, fun G hG => ?_⟩
  have hinv : Measurable fun x : X => ((g x : ℝ≥0∞))⁻¹ := hgm'.inv
  have hfm : Measurable fun z : X × Ω => G z * ((g z.1 : ℝ≥0∞))⁻¹ := hG.mul (hinv.comp measurable_fst)
  have key : ∫⁻ x, ∫⁻ ω, G (x, ω) * ((g x : ℝ≥0∞))⁻¹ ∂ρ.condKernel x ∂ρ.fst =
      ∫⁻ z, G z * ((g z.1 : ℝ≥0∞))⁻¹ ∂ρ := Measure.lintegral_condKernel hfm
  have hψ : Measurable fun x : X => ∫⁻ ω, G (x, ω) ∂ρ.condKernel x :=
    Measurable.lintegral_kernel_prod_right' (κ := ρ.condKernel) hG
  have hφ : Measurable fun x : X => (∫⁻ ω, G (x, ω) ∂ρ.condKernel x) * ((g x : ℝ≥0∞))⁻¹ := hψ.mul hinv
  have hcancel : ∀ x : X, ∀ a : ℝ≥0∞, (g x : ℝ≥0∞) * (a * ((g x : ℝ≥0∞))⁻¹) = a := fun x a => by
    rw [mul_comm, mul_assoc, ENNReal.inv_mul_cancel (ENNReal.coe_ne_zero.2 (hg0 x).ne') ENNReal.coe_ne_top,
      mul_one]
  have hL : ∫⁻ x, ∫⁻ ω, G (x, ω) * ((g x : ℝ≥0∞))⁻¹ ∂ρ.condKernel x ∂ρ.fst =
      ∫⁻ x, ∫⁻ ω, G (x, ω) ∂ρ.condKernel x ∂(R.map F) := by
    calc _ = ∫⁻ x, (∫⁻ ω, G (x, ω) ∂ρ.condKernel x) * ((g x : ℝ≥0∞))⁻¹ ∂ρ.fst :=
          lintegral_congr fun x => lintegral_mul_const _ (hG.comp measurable_prodMk_left)
      _ = ∫⁻ x, (∫⁻ ω, G (x, ω) ∂ρ.condKernel x) * ((g x : ℝ≥0∞))⁻¹ ∂(R.withDensity w).map F := by
          rw [hfst]
      _ = ∫⁻ ω, (∫⁻ ω', G (F ω, ω') ∂ρ.condKernel (F ω)) * ((g (F ω) : ℝ≥0∞))⁻¹ ∂R.withDensity w :=
          lintegral_map hφ hF
      _ = ∫⁻ ω, w ω * ((∫⁻ ω', G (F ω, ω') ∂ρ.condKernel (F ω)) * ((g (F ω) : ℝ≥0∞))⁻¹) ∂R :=
          lintegral_withDensity_eq_lintegral_mul R hwm (hφ.comp hF)
      _ = ∫⁻ ω, ∫⁻ ω', G (F ω, ω') ∂ρ.condKernel (F ω) ∂R :=
          lintegral_congr fun ω => hcancel _ _
      _ = _ := (lintegral_map hψ hF).symm
  have hR : ∫⁻ z, G z * ((g z.1 : ℝ≥0∞))⁻¹ ∂ρ = ∫⁻ ω, G (F ω, ω) ∂R := by
    calc _ = ∫⁻ ω, G (F ω, ω) * ((g (F ω) : ℝ≥0∞))⁻¹ ∂R.withDensity w := by
          rw [hρ]; exact lintegral_map hfm hFid
      _ = ∫⁻ ω, w ω * (G (F ω, ω) * ((g (F ω) : ℝ≥0∞))⁻¹) ∂R :=
          lintegral_withDensity_eq_lintegral_mul R hwm (hfm.comp hFid)
      _ = _ := lintegral_congr fun ω => hcancel _ _
  exact hR.symm.trans (key.symm.trans hL)

/-- Two Markov kernels with the same integrals against a σ-finite measure agree almost everywhere. -/
theorem ae_eq_of_lintegral {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace.CountableOrCountablyGenerated X Y]
    (μ : Measure X) [SigmaFinite μ] (κ η : Kernel X Y) [IsMarkovKernel κ] [IsMarkovKernel η]
    (h : ∀ G : X × Y → ℝ≥0∞, Measurable G →
      ∫⁻ x, ∫⁻ y, G (x, y) ∂κ x ∂μ = ∫⁻ x, ∫⁻ y, G (x, y) ∂η x ∂μ) :
    ∀ᵐ x ∂μ, κ x = η x := by
  obtain ⟨g, hg0, hgm, hgi⟩ := exists_pos_lintegral_lt_of_sigmaFinite μ one_ne_zero
  have hgm' : Measurable fun x => (g x : ℝ≥0∞) := measurable_coe_nnreal_ennreal.comp hgm
  have hfin : IsFiniteMeasure (μ.withDensity fun x => (g x : ℝ≥0∞)) := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact hgi.trans ENNReal.one_lt_top⟩
  have he : ∀ (k : Kernel X Y) [IsMarkovKernel k] (s : Set (X × Y)), MeasurableSet s →
      ((μ.withDensity fun x => (g x : ℝ≥0∞)) ⊗ₘ k) s =
        ∫⁻ x, ∫⁻ y, (g x : ℝ≥0∞) * s.indicator 1 (x, y) ∂k x ∂μ := by
    intro k _ s hs
    rw [Measure.compProd_apply hs,
      lintegral_withDensity_eq_lintegral_mul _ hgm' (Kernel.measurable_kernel_prodMk_left (κ := k) hs)]
    refine lintegral_congr fun x => ?_
    have e : ∫⁻ y, s.indicator 1 (x, y) ∂k x = k x (Prod.mk x ⁻¹' s) := by
      rw [← lintegral_indicator_one (measurable_prodMk_left hs)]; rfl
    rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, e]
    rfl
  have hc : (μ.withDensity fun x => (g x : ℝ≥0∞)) ⊗ₘ κ = (μ.withDensity fun x => (g x : ℝ≥0∞)) ⊗ₘ η := by
    ext s hs
    rw [he κ s hs, he η s hs]
    exact h _ ((hgm'.comp measurable_fst).mul (measurable_one.indicator hs))
  have hae := Kernel.ae_eq_of_compProd_eq hc
  exact (withDensity_absolutelyContinuous' hgm'.aemeasurable
    (ae_of_all _ fun x => ENNReal.coe_ne_zero.2 (hg0 x).ne')).ae_le hae

/-- The kernel that maps the law `K x` by the section `Φ (x, ·)`. -/
noncomputable def kmap {X Ω Y : Type*} [MeasurableSpace X] [MeasurableSpace Ω] [MeasurableSpace Y]
    (K : Kernel X Ω) [IsSFiniteKernel K] (Φ : X × Ω → Y) (hΦ : Measurable Φ) : Kernel X Y :=
  ⟨fun x => (K x).map fun ω => Φ (x, ω), by
    refine Measure.measurable_of_measurable_coe _ fun t ht => ?_
    have e : (fun x => ((K x).map fun ω => Φ (x, ω)) t) = fun x => K x (Prod.mk x ⁻¹' (Φ ⁻¹' t)) := by
      funext x
      rw [Measure.map_apply (f := fun ω => Φ (x, ω)) (hΦ.comp measurable_prodMk_left) ht]
      rfl
    rw [e]
    exact Kernel.measurable_kernel_prodMk_left (hΦ ht)⟩

theorem kmap_apply {X Ω Y : Type*} [MeasurableSpace X] [MeasurableSpace Ω] [MeasurableSpace Y]
    (K : Kernel X Ω) [IsSFiniteKernel K] (Φ : X × Ω → Y) (hΦ : Measurable Φ) (x : X) :
    kmap K Φ hΦ x = (K x).map fun ω => Φ (x, ω) := rfl

instance {X Ω Y : Type*} [MeasurableSpace X] [MeasurableSpace Ω] [MeasurableSpace Y]
    (K : Kernel X Ω) [IsMarkovKernel K] (Φ : X × Ω → Y) (hΦ : Measurable Φ) :
    IsMarkovKernel (kmap K Φ hΦ) :=
  ⟨fun x => by rw [kmap_apply]; infer_instance⟩

theorem lintegral_kmap {X Ω Y : Type*} [MeasurableSpace X] [MeasurableSpace Ω] [MeasurableSpace Y]
    (K : Kernel X Ω) [IsSFiniteKernel K] (Φ : X × Ω → Y) (hΦ : Measurable Φ) (x : X) (G : Y → ℝ≥0∞)
    (hG : Measurable G) : ∫⁻ y, G y ∂kmap K Φ hΦ x = ∫⁻ ω, G (Φ (x, ω)) ∂K x := by
  have hs : Measurable fun ω => Φ (x, ω) := hΦ.comp measurable_prodMk_left
  rw [kmap_apply]
  exact lintegral_map hG hs

/-- A disintegration formula for all measurable functions gives the conditional law in the sense of `Given`. -/
theorem given_of_disint {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X] (R : Measure Ω) (F : Ω → X)
    (hF : Measurable F) (K : Kernel X Ω) [IsMarkovKernel K]
    (hKR : ∀ G : X × Ω → ℝ≥0∞, Measurable G →
      ∫⁻ ω, G (F ω, ω) ∂R = ∫⁻ x, ∫⁻ ω, G (x, ω) ∂K x ∂(R.map F)) :
    Given R F id ⇑K := by
  refine ⟨hF.aemeasurable, aemeasurable_id, K.measurable.aemeasurable, ae_of_all _ fun _ => inferInstance,
    fun A B hA hB => ?_⟩
  have hG : Measurable fun z : X × Ω => A.indicator (1 : X → ℝ≥0∞) z.1 * B.indicator (1 : Ω → ℝ≥0∞) z.2 :=
    ((measurable_one.indicator hA).comp measurable_fst).mul ((measurable_one.indicator hB).comp measurable_snd)
  have hS : MeasurableSet (F ⁻¹' A ∩ B) := (hF hA).inter hB
  have e1 : ∀ ω, (F ⁻¹' A ∩ B).indicator (1 : Ω → ℝ≥0∞) ω =
      A.indicator (1 : X → ℝ≥0∞) (F ω) * B.indicator (1 : Ω → ℝ≥0∞) ω := fun ω => by
    by_cases h1 : F ω ∈ A <;> by_cases h2 : ω ∈ B <;> simp [h1, h2]
  have e2 : ∀ x, ∫⁻ ω, A.indicator (1 : X → ℝ≥0∞) x * B.indicator (1 : Ω → ℝ≥0∞) ω ∂K x =
      A.indicator (fun x => K x B) x := fun x => by
    rw [lintegral_const_mul' _ _ (by by_cases h1 : x ∈ A <;> simp [h1]), lintegral_indicator_one hB]
    by_cases h1 : x ∈ A <;> simp [h1]
  calc R {ω | F ω ∈ A ∧ id ω ∈ B} = R (F ⁻¹' A ∩ B) := rfl
    _ = ∫⁻ ω, (F ⁻¹' A ∩ B).indicator 1 ω ∂R := (lintegral_indicator_one hS).symm
    _ = ∫⁻ ω, A.indicator (1 : X → ℝ≥0∞) (F ω) * B.indicator (1 : Ω → ℝ≥0∞) ω ∂R := lintegral_congr e1
    _ = ∫⁻ x, ∫⁻ ω, A.indicator (1 : X → ℝ≥0∞) x * B.indicator (1 : Ω → ℝ≥0∞) ω ∂K x ∂(R.map F) :=
        hKR _ hG
    _ = ∫⁻ x, A.indicator (fun x => K x B) x ∂(R.map F) := lintegral_congr e2
    _ = ∫⁻ ω, A.indicator (fun x => K x B) (F ω) ∂R :=
        lintegral_map ((Kernel.measurable_coe K hB).indicator hA) hF
    _ = ∫⁻ ω in F ⁻¹' A, K (F ω) B ∂R := by
        rw [← lintegral_indicator (hF hA)]; rfl

/-- The same disintegration gives the conditional law of any measurable function of the point: it is the image of
the disintegrating kernel. -/
theorem given_map {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] (R : Measure Ω)
    (F : Ω → X) (hF : Measurable F) (G : Ω → Y) (hG : Measurable G) (K : Kernel X Ω) [IsMarkovKernel K]
    (hKR : ∀ G : X × Ω → ℝ≥0∞, Measurable G →
      ∫⁻ ω, G (F ω, ω) ∂R = ∫⁻ x, ∫⁻ ω, G (x, ω) ∂K x ∂(R.map F)) :
    Given R F G ⇑(kmap K (fun z : X × Ω => G z.2) (hG.comp measurable_snd)) := by
  obtain ⟨h1, -, -, -, hrect⟩ := given_of_disint R F hF K hKR
  refine ⟨h1, hG.aemeasurable, (kmap K (fun z : X × Ω => G z.2) (hG.comp measurable_snd)).measurable.aemeasurable,
    ae_of_all _ fun _ => inferInstance, fun A B hA hB => ?_⟩
  have e2 : ∀ x, kmap K (fun z : X × Ω => G z.2) (hG.comp measurable_snd) x B = K x (G ⁻¹' B) := fun x => by
    rw [kmap_apply]
    exact Measure.map_apply hG hB
  exact (hrect A (G ⁻¹' B) hA (hG hB)).trans (lintegral_congr fun ω => (e2 (F ω)).symm)

/-! ### Codes and windows -/

open scoped Distributions in
/-- A test function supported in a compact set, read in a larger window, is the same test function. -/
theorem asTest_supp {U V : Window} {K : TopologicalSpace.Compacts ℂ} (hKU : (K : Set ℂ) ⊆ U)
    (hKV : (K : Set ℂ) ⊆ V) (σ : 𝓓^{⊤}_{K}(ℂ, ℝ)) :
    asTest U (TestFunction.ofSupportedIn hKV σ) = TestFunction.ofSupportedIn hKU σ := by
  have hex : ∃ ψ : Test U, ∀ z, ψ z = (TestFunction.ofSupportedIn hKV σ : Test V) z :=
    ⟨TestFunction.ofSupportedIn hKU σ, fun z => rfl⟩
  have hs := Classical.epsilon_spec hex
  ext z
  exact hs z

/-- The code of a restricted field is the masked code. -/
theorem code_restrict {V U : Window} (hVU : V ≤ U) (h : Fld U) :
    code V (restrictField V h) = mask V (code U h) := by
  funext j
  by_cases hj : (block j.1 : Set ℂ) ⊆ V
  · have hjU : (block j.1 : Set ℂ) ⊆ U := hj.trans (SetLike.coe_subset_coe.2 hVU)
    simp only [code, mask, dif_pos hj, if_pos hj, dif_pos hjU]
    rw [IGBlueprint.Lib.N2_3R.restrictField_apply hVU, asTest_supp hjU hj]
  · simp only [code, mask, dif_neg hj, if_neg hj]

theorem isCompact_trace (c : Curve) : IsCompact c.trace :=
  isCompact_Icc.image (IGBlueprint.Lib.N17_2Window.continuous_run c)

/-- The region of a cut is open. -/
theorem isOpen_region (J : AnnularCut) : IsOpen (pt ⁻¹' J.region) := by
  have h1 : IsOpen J.outer.region := by
    unfold OuterObservation.region
    exact (((isCompact_trace _).union (isCompact_trace _)).isClosed.isOpen_compl).connectedComponentIn
  have h2 : IsOpen (connectedComponentIn J.stub.traceᶜ pole) :=
    ((isCompact_trace _).isClosed.isOpen_compl).connectedComponentIn
  have e : J.region = J.outer.region ∩ connectedComponentIn J.stub.traceᶜ pole := by
    simp only [AnnularCut.region, AnnularCut.fill, Set.sdiff_compl]
  rw [e]
  exact IGBlueprint.Lib.SphereTopology.isOpen_preimage_pt (h1.inter h2)

/-- A block fits exactly when it lies in the window of the cut. -/
theorem fit_iff {M : OuterObservation} {J : AnnularCut} (hJ : J.outer = M) (l : List Disc) :
    J ∈ Fit M l ↔ (block l : Set ℂ) ⊆ J.window := by
  have e : J.region = M.region ∩ connectedComponentIn J.stub.traceᶜ pole := by
    rw [← hJ]; simp only [AnnularCut.region, AnnularCut.fill, Set.sdiff_compl]
  show _ ↔ (block l : Set ℂ) ⊆ interior (pt ⁻¹' J.region)
  rw [(isOpen_region J).interior_eq, e, preimage_inter, subset_inter_iff, ← image_subset_iff,
    ← image_subset_iff]
  exact Iff.rfl

theorem maskF_eq {M : OuterObservation} {J : AnnularCut} (hJ : J.outer = M) : maskF M J = mask J.window := by
  funext c j
  simp only [maskF, mask, fit_iff hJ]

/-- A basic piece of the sphere: a closed disc with rational centre and radius, or its image under
inversion. -/
def sb (i : (ℚ × ℚ × ℚ) × Bool) : Set Sph :=
  cond i.2 (invert '' (pt '' N4_5ZQ.cb i.1)) (pt '' N4_5ZQ.cb i.1)

/-- A finite union of basic pieces. -/
def sL (s : Finset ((ℚ × ℚ × ℚ) × Bool)) : Set Sph := ⋃ i ∈ s, sb i

/-- Every basic piece is compact and preconnected. -/
theorem sb_props (i : (ℚ × ℚ × ℚ) × Bool) : IsCompact (sb i) ∧ IsPreconnected (sb i) := by
  obtain ⟨q, b⟩ := i
  have h1 : IsCompact (pt '' N4_5ZQ.cb q) := (isCompact_closedBall _ _).image OnePoint.continuous_coe
  have h2 : IsPreconnected (pt '' N4_5ZQ.cb q) :=
    (convex_closedBall _ _).isPreconnected.image _ OnePoint.continuous_coe.continuousOn
  cases b
  · exact ⟨h1, h2⟩
  · exact ⟨h1.image SphereTopology.continuous_invert,
      h2.image _ SphereTopology.continuous_invert.continuousOn⟩

theorem sL_union (s t : Finset ((ℚ × ℚ × ℚ) × Bool)) : sL (s ∪ t) = sL s ∪ sL t :=
  Finset.set_biUnion_union s t sb

theorem sL_single (i : (ℚ × ℚ × ℚ) × Bool) : sL {i} = sb i :=
  Finset.set_biUnion_singleton i sb

theorem isCompact_sL (s : Finset ((ℚ × ℚ × ℚ) × Bool)) : IsCompact (sL s) :=
  s.isCompact_biUnion fun i _ => (sb_props i).1

/-- Around a finite point of an open set there is a small rational disc inside the set. -/
theorem exists_cb_pt {O : Set Sph} (hO : IsOpen O) {z : ℂ} (hz : pt z ∈ O) :
    ∃ q, pt '' N4_5ZQ.cb q ∈ 𝓝 (pt z) ∧ pt '' N4_5ZQ.cb q ⊆ O := by
  obtain ⟨q, hq, hqO⟩ := N4_5ZQ.exists_cb (SphereTopology.isOpen_preimage_pt hO) (x := z) hz
  exact ⟨q, OnePoint.isOpenMap_coe.image_mem_nhds hq, image_subset_iff.2 hqO⟩

/-- Every point of an open subset of the sphere has a basic piece as neighbourhood inside the set. -/
theorem exists_sb {O : Set Sph} (hO : IsOpen O) {x : Sph} (hx : x ∈ O) :
    ∃ i, sb i ∈ 𝓝 x ∧ sb i ⊆ O := by
  induction x using OnePoint.rec with
  | infty =>
    have hO' : IsOpen (invert ⁻¹' O) := hO.preimage SphereTopology.continuous_invert
    have h0 : pt 0 ∈ invert ⁻¹' O := by
      show invert (pt 0) ∈ O
      rw [SphereTopology.invert_pt_zero]; exact hx
    obtain ⟨q, hq, hqO⟩ := exists_cb_pt hO' h0
    refine ⟨(q, true), ?_, ?_⟩
    · show invert '' (pt '' N4_5ZQ.cb q) ∈ 𝓝 (OnePoint.infty : Sph)
      have h2 : pt '' N4_5ZQ.cb q ∈ 𝓝 (invert (OnePoint.infty : Sph)) := by
        rw [show invert (OnePoint.infty : Sph) = pt 0 from SphereTopology.invert_pole]; exact hq
      have h1 : invert ⁻¹' (pt '' N4_5ZQ.cb q) ∈ 𝓝 (OnePoint.infty : Sph) :=
        SphereTopology.continuous_invert.continuousAt.preimage_mem_nhds h2
      exact mem_of_superset h1 fun y hy => ⟨invert y, hy, SphereTopology.invert_invert y⟩
    · show invert '' (pt '' N4_5ZQ.cb q) ⊆ O
      rintro _ ⟨y, hy, rfl⟩
      exact hqO hy
  | coe z =>
    obtain ⟨q, hq, hqO⟩ := exists_cb_pt hO (z := z) hx
    exact ⟨(q, false), hq, hqO⟩

/-- A finite union of basic pieces inside `W`, preconnected and containing `x₀`. -/
def GoodL (W : Set Sph) (x₀ : Sph) (s : Finset ((ℚ × ℚ × ℚ) × Bool)) : Prop :=
  sL s ⊆ W ∧ IsPreconnected (sL s) ∧ x₀ ∈ sL s

theorem goodL_union {W : Set Sph} {x₀ : Sph} {s t : Finset ((ℚ × ℚ × ℚ) × Bool)}
    (hs : GoodL W x₀ s) (ht : GoodL W x₀ t) : GoodL W x₀ (s ∪ t) := by
  unfold GoodL at *
  rw [sL_union]
  exact ⟨union_subset hs.1 ht.1, hs.2.1.union x₀ hs.2.2 ht.2.2 ht.2.1, Or.inl hs.2.2⟩

/-- A compact subset of a preconnected open subset `W` of the sphere is covered by a preconnected
finite union of basic pieces that lies in `W` and contains a given point of `W`. -/
theorem exists_L {W : Set Sph} (hW : IsOpen W) (hWc : IsPreconnected W) {x₀ : Sph} (hx₀ : x₀ ∈ W)
    {K : Set Sph} (hK : IsCompact K) (hKW : K ⊆ W) :
    ∃ s, K ⊆ sL s ∧ sL s ⊆ W ∧ IsPreconnected (sL s) ∧ x₀ ∈ sL s := by
  let G : Set Sph := {x | ∃ s, GoodL W x₀ s ∧ sL s ∈ 𝓝 x}
  have memG : ∀ x, x ∈ G ↔ ∃ s, GoodL W x₀ s ∧ sL s ∈ 𝓝 x := fun x => Iff.rfl
  let V : Set Sph := {x | ∃ i, sb i ∈ 𝓝 x ∧ Disjoint (sb i) G}
  have memV : ∀ x, x ∈ V ↔ ∃ i, sb i ∈ 𝓝 x ∧ Disjoint (sb i) G := fun x => Iff.rfl
  have hGo : IsOpen G := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨s, hs, hsx⟩ := (memG x).1 hx
    filter_upwards [interior_mem_nhds.2 hsx] with y hy
    exact (memG y).2 ⟨s, hs, mem_interior_iff_mem_nhds.1 hy⟩
  have hVo : IsOpen V := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨i, hi, hd⟩ := (memV x).1 hx
    filter_upwards [interior_mem_nhds.2 hi] with y hy
    exact (memV y).2 ⟨i, mem_interior_iff_mem_nhds.1 hy, hd⟩
  have hGV : Disjoint G V := by
    rw [Set.disjoint_left]
    intro x hxG hxV
    obtain ⟨i, hi, hd⟩ := (memV x).1 hxV
    exact Set.disjoint_left.1 hd (mem_of_mem_nhds hi) hxG
  have hWGV : W ⊆ G ∪ V := by
    intro x hx
    obtain ⟨i, hi, hiW⟩ := exists_sb hW hx
    by_cases h : ∃ y ∈ sb i, y ∈ G
    · left
      obtain ⟨y, hy, hyG⟩ := h
      obtain ⟨s, hs, hys⟩ := (memG y).1 hyG
      refine (memG x).2 ⟨s ∪ {i}, ?_, ?_⟩
      · unfold GoodL at *
        rw [sL_union, sL_single]
        exact ⟨union_subset hs.1 hiW, hs.2.1.union y (mem_of_mem_nhds hys) hy (sb_props i).2,
          Or.inl hs.2.2⟩
      · rw [sL_union, sL_single]
        exact mem_of_superset hi subset_union_right
    · right
      exact (memV x).2 ⟨i, hi, Set.disjoint_left.2 fun y hy hyG => h ⟨y, hy, hyG⟩⟩
  obtain ⟨i₀, hi₀, hi₀W⟩ := exists_sb hW hx₀
  have hg₀ : GoodL W x₀ {i₀} := by
    unfold GoodL
    rw [sL_single]
    exact ⟨hi₀W, (sb_props i₀).2, mem_of_mem_nhds hi₀⟩
  have hx₀G : x₀ ∈ G := (memG x₀).2 ⟨{i₀}, hg₀, by rw [sL_single]; exact hi₀⟩
  have hWG : W ⊆ G := hWc.subset_left_of_subset_union hGo hVo hGV hWGV ⟨x₀, hx₀, hx₀G⟩
  have : Nonempty {s // GoodL W x₀ s} := ⟨⟨{i₀}, hg₀⟩⟩
  have hcov : K ⊆ ⋃ t : {s // GoodL W x₀ s}, interior (sL t.1) := by
    intro x hx
    obtain ⟨s, hs, hsx⟩ := (memG x).1 (hWG (hKW hx))
    exact mem_iUnion.2 ⟨⟨s, hs⟩, mem_interior_iff_mem_nhds.2 hsx⟩
  have hdir : Directed (· ⊆ ·) (fun t : {s // GoodL W x₀ s} => interior (sL t.1)) := by
    intro a b
    refine ⟨⟨a.1 ∪ b.1, goodL_union a.2 b.2⟩, interior_mono ?_, interior_mono ?_⟩
    · show sL a.1 ⊆ sL (a.1 ∪ b.1)
      rw [sL_union]; exact subset_union_left
    · show sL b.1 ⊆ sL (a.1 ∪ b.1)
      rw [sL_union]; exact subset_union_right
  obtain ⟨t, ht⟩ := hK.elim_directed_cover (fun t : {s // GoodL W x₀ s} => interior (sL t.1))
    (fun _ => isOpen_interior) hcov hdir
  exact ⟨t.1, ht.trans interior_subset, t.2.1, t.2.2.1, t.2.2.2⟩

/-- The set of curves whose complement component of the pole contains a given compact set is measurable. -/
theorem measurableSet_subset_cc {K : Set ℂ} (hK : IsCompact K) :
    MeasurableSet {c : Curve | pt '' K ⊆ connectedComponentIn c.traceᶜ pole} := by
  rcases K.eq_empty_or_nonempty with h0 | ⟨k, hk⟩
  · subst h0
    simp only [image_empty, empty_subset, setOf_true]
    exact MeasurableSet.univ
  have e : {c : Curve | pt '' K ⊆ connectedComponentIn c.traceᶜ pole} =
      ⋃ s : Finset ((ℚ × ℚ × ℚ) × Bool), {c : Curve |
        (pt '' K ⊆ sL s ∧ IsPreconnected (sL s) ∧ pole ∈ sL s) ∧ Disjoint c.trace (sL s)} := by
    ext c
    simp only [mem_setOf_eq, mem_iUnion]
    constructor
    · intro h
      have hk' : pt k ∈ connectedComponentIn c.traceᶜ pole := h (mem_image_of_mem pt hk)
      have hp : pole ∈ c.traceᶜ := connectedComponentIn_nonempty_iff.1 ⟨_, hk'⟩
      have hKc : IsCompact (pt '' K) := hK.image OnePoint.continuous_coe
      obtain ⟨s, h1, h2, h3, h4⟩ :=
        exists_L ((isCompact_trace c).isClosed.isOpen_compl.connectedComponentIn)
          isPreconnected_connectedComponentIn (mem_connectedComponentIn hp) hKc h
      exact ⟨s, ⟨h1, h3, h4⟩,
        Set.disjoint_left.2 fun y hy hy' => connectedComponentIn_subset _ _ (h2 hy') hy⟩
    · rintro ⟨s, ⟨h1, h3, h4⟩, h5⟩
      have hsub : sL s ⊆ c.traceᶜ := fun y hy hyt => Set.disjoint_left.1 h5 hyt hy
      exact h1.trans (h3.subset_connectedComponentIn h4 hsub)
  rw [e]
  refine MeasurableSet.iUnion fun s => ?_
  show MeasurableSet ({_c : Curve | pt '' K ⊆ sL s ∧ IsPreconnected (sL s) ∧ pole ∈ sL s} ∩
    {c : Curve | Disjoint c.trace (sL s)})
  exact (MeasurableSet.const _).inter (N4_1.measurableSet_disjoint_trace (isCompact_sL s))

theorem measurableSet_fit (M : OuterObservation) (l : List Disc) : MeasurableSet (Fit M l) := by
  show MeasurableSet ({J : AnnularCut | pt '' (block l : Set ℂ) ⊆ M.region} ∩
    {J | pt '' (block l : Set ℂ) ⊆ connectedComponentIn J.stub.traceᶜ pole})
  exact (MeasurableSet.const _).inter (cut_stub (measurableSet_subset_cc (block l).isCompact))

theorem measurable_maskF (M : OuterObservation) : Measurable fun z : AnnularCut × Code => maskF M z.1 z.2 :=
  measurable_pi_iff.2 fun j => Measurable.ite (measurable_fst (measurableSet_fit M j.1))
    ((measurable_pi_apply j).comp measurable_snd) measurable_const

theorem window_le {J : AnnularCut} {A : Set Sph} (h : J.region ⊆ A) : J.window ≤ win (pt ⁻¹' A) :=
  fun _ hz => interior_mono (preimage_mono h) hz

/-- Along a chain, the `n`-th cut is almost surely good, has outer observation `M`, and its window lies in the
punctured domain. -/
theorem good_of_chain (p : PairParameters) (M : OuterObservation) (hm : M.matched p) (s : ℕ → ℝ)
    (Q : Measure (ℕ → AnnularCut)) [SigmaFinite Q] (hae : ∀ᵐ I ∂Q, ChainAE M s I) (n : ℕ) :
    ∀ᵐ J ∂(Q.map fun I => I n), GoodCut p J ∧ J.outer = M ∧ J.window ≤ Uinf M := by
  have hstC : StandardBorelSpace AnnularCut := cut_standard
  refine ae_map_of_ae Q (measurable_pi_apply n) ?_
  filter_upwards [hae] with I hI
  obtain ⟨h1, h2, -⟩ := hI
  obtain ⟨hmk, hsep, hout, -⟩ := h1 n
  refine ⟨⟨hmk, hsep, by rw [hout]; exact hm⟩, hout, ?_⟩
  exact window_le ((subset_iUnion (fun k => (I k).region) n).trans h2.subset)

/-- A Markov kernel version of the code law of a cut. -/
theorem exists_codeKernel (p : PairParameters) (hLaw : LawCode p) (ν : Measure AnnularCut) [SigmaFinite ν]
    (hgood : ∀ᵐ J ∂ν, GoodCut p J) :
    ∃ κ : Kernel AnnularCut Code, IsMarkovKernel κ ∧ ∀ᵐ J ∂ν, κ J = (J.gaussian p).map (code J.window) := by
  obtain ⟨hprob, hmeas⟩ := hLaw ν.toFinite inferInstance (by rw [ae_toFinite]; exact hgood)
  rw [ae_toFinite] at hprob
  exact exists_version ν (fun J => (J.gaussian p).map (code J.window))
    (hmeas.mono_ac (absolutelyContinuous_toFinite ν)) (hprob.mono fun J _ => inferInstance)

/-! ### Chains of kernels -/

/-- The trajectory measure of a family of kernels, started from a σ-finite initial law. -/
noncomputable def trajOf {Y : Type} [MeasurableSpace Y] (κ : (n : ℕ) → Kernel (Π _ : Finset.Iic n, Y) Y)
    [∀ n, IsMarkovKernel (κ n)] (μ₀ : Measure (Π _ : Finset.Iic 0, Y)) : Measure (ℕ → Y) :=
  Kernel.traj (X := fun _ => Y) κ 0 ∘ₘ μ₀

instance {Y : Type} [MeasurableSpace Y] (κ : (n : ℕ) → Kernel (Π _ : Finset.Iic n, Y) Y)
    [∀ n, IsMarkovKernel (κ n)] (μ₀ : Measure (Π _ : Finset.Iic 0, Y)) [SFinite μ₀] : SFinite (trajOf κ μ₀) := by
  unfold trajOf; infer_instance

/-- Along a trajectory measure, the next state is drawn from the kernel applied to the past. -/
theorem traj_step {Y : Type} [MeasurableSpace Y] (κ : (n : ℕ) → Kernel (Π _ : Finset.Iic n, Y) Y)
    [∀ n, IsMarkovKernel (κ n)] (μ₀ : Measure (Π _ : Finset.Iic 0, Y)) [SFinite μ₀] (n : ℕ) :
    (trajOf κ μ₀).map (Preorder.frestrictLe n) ⊗ₘ κ n =
      (trajOf κ μ₀).map (fun x => (Preorder.frestrictLe n x, x (n + 1))) := by
  unfold trajOf
  rw [Measure.compProd_eq_comp_prod, Measure.map_comp _ _ (by fun_prop),
    Kernel.traj_map_frestrictLe, Measure.comp_assoc, Measure.map_comp _ _ (by fun_prop)]
  congr with x₀ : 1
  rw [Kernel.comp_apply, ← Measure.compProd_eq_comp_prod, Kernel.map_apply _ (by fun_prop),
    Kernel.partialTraj_compProd_eq_map_traj (Nat.zero_le n)]

theorem lintegral_traj_step {Y : Type} [MeasurableSpace Y] (κ : (n : ℕ) → Kernel (Π _ : Finset.Iic n, Y) Y)
    [∀ n, IsMarkovKernel (κ n)] (μ₀ : Measure (Π _ : Finset.Iic 0, Y)) [SFinite μ₀] (n : ℕ)
    (F : (Π _ : Finset.Iic n, Y) × Y → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ x, F (Preorder.frestrictLe n x, x (n + 1)) ∂trajOf κ μ₀ =
      ∫⁻ x, ∫⁻ y, F (Preorder.frestrictLe n x, y) ∂κ n (Preorder.frestrictLe n x) ∂trajOf κ μ₀ := by
  have h1 : Measurable fun x : ℕ → Y => (Preorder.frestrictLe n x, x (n + 1)) :=
    (Preorder.measurable_frestrictLe n).prodMk (measurable_pi_apply (n + 1))
  have h2 : Measurable (Preorder.frestrictLe n : (ℕ → Y) → (Π _ : Finset.Iic n, Y)) :=
    Preorder.measurable_frestrictLe n
  calc ∫⁻ x, F (Preorder.frestrictLe n x, x (n + 1)) ∂trajOf κ μ₀
      = ∫⁻ z, F z ∂(trajOf κ μ₀).map (fun x => (Preorder.frestrictLe n x, x (n + 1))) :=
        (lintegral_map hF h1).symm
    _ = ∫⁻ z, F z ∂((trajOf κ μ₀).map (Preorder.frestrictLe n) ⊗ₘ κ n) := by rw [traj_step]
    _ = ∫⁻ a, ∫⁻ y, F (a, y) ∂κ n a ∂(trajOf κ μ₀).map (Preorder.frestrictLe n) :=
        Measure.lintegral_compProd hF
    _ = _ := lintegral_map (Measurable.lintegral_kernel_prod_right' hF) h2

/-- The first index of a finite trajectory. -/
def i0 (n : ℕ) : Finset.Iic n := ⟨0, Finset.mem_Iic.2 (Nat.zero_le n)⟩

/-- The last index of a finite trajectory. -/
def iN (n : ℕ) : Finset.Iic n := ⟨n, Finset.mem_Iic.2 le_rfl⟩

/-- The first state of a trajectory measure has the initial law. -/
theorem map_trajOf_zero {Y : Type} [MeasurableSpace Y] (κ : (n : ℕ) → Kernel (Π _ : Finset.Iic n, Y) Y)
    [∀ n, IsMarkovKernel (κ n)] (μ₀ : Measure (Π _ : Finset.Iic 0, Y)) [SFinite μ₀] :
    (trajOf κ μ₀).map (fun x => x 0) = μ₀.map (fun y => y (i0 0)) := by
  have hev : Measurable fun y : (Π _ : Finset.Iic 0, Y) => y (i0 0) := measurable_pi_apply _
  have h2 : Measurable (Preorder.frestrictLe 0 : (ℕ → Y) → (Π _ : Finset.Iic 0, Y)) :=
    Preorder.measurable_frestrictLe 0
  have e : (fun x : ℕ → Y => x 0) = (fun y : (Π _ : Finset.Iic 0, Y) => y (i0 0)) ∘ Preorder.frestrictLe 0 := rfl
  have h0 : (trajOf κ μ₀).map (Preorder.frestrictLe 0) = μ₀ := by
    unfold trajOf
    rw [Measure.map_comp _ _ h2, Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp]
  rw [e, ← Measure.map_map hev h2, h0]

section Link

variable {A : Type} [MeasurableSpace A]

/-- The pair formed by the grown cut with its masked code, and the code of the larger cut. -/
def linkMap (m : A × Code → Code) (z : Code × A) : (A × Code) × Code := ((z.2, m (z.2, z.1)), z.1)

theorem measurable_linkMap {m : A × Code → Code} (hm : Measurable m) : Measurable (linkMap m) :=
  (measurable_snd.prodMk (hm.comp (measurable_snd.prodMk measurable_fst))).prodMk measurable_fst

/-- The conditional law of the code of the larger cut, given the grown cut and its masked code. -/
noncomputable def lamK [StandardBorelSpace A] (m : A × Code → Code) (Γ : Kernel A (Code × A))
    [IsMarkovKernel Γ] : Kernel (A × (A × Code)) Code :=
  Kernel.condKernel (Γ.map (linkMap m))

instance [StandardBorelSpace A] (m : A × Code → Code) (Γ : Kernel A (Code × A)) [IsMarkovKernel Γ] :
    IsMarkovKernel (lamK m Γ) := by
  unfold lamK; infer_instance

/-- Disintegration of the link map: drawing the larger code from `lamK` given the masked pair recovers the joint
law. -/
theorem lam_disint [StandardBorelSpace A] (m : A × Code → Code) (hm : Measurable m) (Γ : Kernel A (Code × A))
    [IsMarkovKernel Γ] (J : A) (F : (A × Code) × Code → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ z, ∫⁻ c, F ((linkMap m z).1, c) ∂lamK m Γ (J, (linkMap m z).1) ∂Γ J = ∫⁻ z, F (linkMap m z) ∂Γ J := by
  have hl : Measurable (linkMap m) := measurable_linkMap hm
  have hg : Measurable fun b : A × Code => ∫⁻ c, F (b, c) ∂lamK m Γ (J, b) :=
    Measurable.lintegral_kernel_prod_right'' hF
  have e1 : ∫⁻ z, F (linkMap m z) ∂Γ J = ∫⁻ w, F w ∂(Γ.map (linkMap m)) J := by
    rw [Kernel.map_apply _ hl]; exact (lintegral_map hF hl).symm
  have e2 : (Γ.map (linkMap m)) J = ((Γ.map (linkMap m)).fst ⊗ₖ lamK m Γ) J := by
    unfold lamK; rw [Kernel.disintegrate]
  have e3 : ∫⁻ w, F w ∂((Γ.map (linkMap m)).fst ⊗ₖ lamK m Γ) J =
      ∫⁻ b, ∫⁻ c, F (b, c) ∂lamK m Γ (J, b) ∂(Γ.map (linkMap m)).fst J :=
    Kernel.lintegral_compProd _ _ _ hF
  have e4 : ∫⁻ b, ∫⁻ c, F (b, c) ∂lamK m Γ (J, b) ∂(Γ.map (linkMap m)).fst J =
      ∫⁻ z, ∫⁻ c, F ((linkMap m z).1, c) ∂lamK m Γ (J, (linkMap m z).1) ∂Γ J := by
    rw [Kernel.fst_apply, Kernel.map_apply _ hl, Measure.map_map measurable_fst hl]
    exact lintegral_map hg (measurable_fst.comp hl)
  rw [e1, e2, e3, e4]

/-- The step kernel of the chain: from the first state, which carries the cuts, and the current code, draw the
code of the next larger cut. -/
noncomputable def chainK (lam : ℕ → Kernel (A × (A × Code)) Code) [∀ n, IsMarkovKernel (lam n)] (n : ℕ) :
    Kernel (Π _ : Finset.Iic n, (ℕ → A) × Code) ((ℕ → A) × Code) :=
  kmap ((lam n).comap (fun y : (Π _ : Finset.Iic n, (ℕ → A) × Code) =>
      ((y (i0 n)).1 (n + 1), ((y (i0 n)).1 n, (y (iN n)).2)))
      (((measurable_pi_apply (n + 1)).comp (measurable_fst.comp (measurable_pi_apply (i0 n)))).prodMk
        (((measurable_pi_apply n).comp (measurable_fst.comp (measurable_pi_apply (i0 n)))).prodMk
          (measurable_snd.comp (measurable_pi_apply (iN n))))))
    (fun q : (Π _ : Finset.Iic n, (ℕ → A) × Code) × Code => ((q.1 (i0 n)).1, q.2))
    ((measurable_fst.comp ((measurable_pi_apply (i0 n)).comp measurable_fst)).prodMk measurable_snd)

instance (lam : ℕ → Kernel (A × (A × Code)) Code) [∀ n, IsMarkovKernel (lam n)] (n : ℕ) :
    IsMarkovKernel (chainK lam n) := by
  unfold chainK; infer_instance

theorem lintegral_chainK (lam : ℕ → Kernel (A × (A × Code)) Code) [∀ n, IsMarkovKernel (lam n)] (n : ℕ)
    (y : Π _ : Finset.Iic n, (ℕ → A) × Code) (G : (ℕ → A) × Code → ℝ≥0∞) (hG : Measurable G) :
    ∫⁻ w, G w ∂chainK lam n y =
      ∫⁻ c, G ((y (i0 n)).1, c) ∂lam n ((y (i0 n)).1 (n + 1), ((y (i0 n)).1 n, (y (iN n)).2)) := by
  unfold chainK
  rw [lintegral_kmap _ _ _ _ _ hG]
  rfl

/-- The step formula of the chain of codes. -/
theorem lintegral_chain_step (lam : ℕ → Kernel (A × (A × Code)) Code) [∀ n, IsMarkovKernel (lam n)]
    (μ₀ : Measure (Π _ : Finset.Iic 0, (ℕ → A) × Code)) [SFinite μ₀] (n : ℕ)
    (G : ((ℕ → A) × Code) × ((ℕ → A) × Code) × ((ℕ → A) × Code) → ℝ≥0∞) (hG : Measurable G) :
    ∫⁻ x, G (x 0, x n, x (n + 1)) ∂trajOf (chainK lam) μ₀ =
      ∫⁻ x, ∫⁻ c, G (x 0, x n, ((x 0).1, c)) ∂lam n ((x 0).1 (n + 1), ((x 0).1 n, (x n).2))
        ∂trajOf (chainK lam) μ₀ := by
  have hF : Measurable fun q : (Π _ : Finset.Iic n, (ℕ → A) × Code) × ((ℕ → A) × Code) =>
      G (q.1 (i0 n), q.1 (iN n), q.2) :=
    hG.comp (((measurable_pi_apply (i0 n)).comp measurable_fst).prodMk
      (((measurable_pi_apply (iN n)).comp measurable_fst).prodMk measurable_snd))
  refine (lintegral_traj_step (chainK lam) μ₀ n _ hF).trans (lintegral_congr fun x => ?_)
  exact lintegral_chainK lam n _ _ (hG.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))

/-- The joint step of the chain: the next code is linked to the current one by the growth law. -/
theorem chain_J [StandardBorelSpace A] (m : A × Code → Code) (hm : Measurable m) (Γ : Kernel A (Code × A))
    [IsMarkovKernel Γ] (κ : Kernel A Code) [IsMarkovKernel κ] (Q : Measure (ℕ → A))
    (P : Measure (ℕ → (ℕ → A) × Code)) (n : ℕ)
    (hstepP : ∀ G : ((ℕ → A) × Code) × ((ℕ → A) × Code) × ((ℕ → A) × Code) → ℝ≥0∞, Measurable G →
      ∫⁻ x, G (x 0, x n, x (n + 1)) ∂P =
        ∫⁻ x, ∫⁻ c, G (x 0, x n, ((x 0).1, c)) ∂lamK m Γ ((x 0).1 (n + 1), ((x 0).1 n, (x n).2)) ∂P)
    (hH : ∀ g : (ℕ → A) × Code → ℝ≥0∞, Measurable g →
      ∫⁻ x, g (fun k => (x 0).1 (n + k), (x n).2) ∂P = ∫⁻ I, ∫⁻ c, g (fun k => I (n + k), c) ∂κ (I n) ∂Q)
    (hstep : ∀ φ : (ℕ → A) × (A × Code) → ℝ≥0∞, Measurable φ →
      ∫⁻ I, ∫⁻ c, φ (fun k => I (n + 1 + k), (I n, c)) ∂κ (I n) ∂Q =
        ∫⁻ I, ∫⁻ z, φ (fun k => I (n + 1 + k), (linkMap m z).1) ∂Γ (I (n + 1)) ∂Q)
    (F : (ℕ → A) × ((A × Code) × Code) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ x, F (fun k => (x 0).1 (n + 1 + k), (((x 0).1 n, (x n).2), (x (n + 1)).2)) ∂P =
      ∫⁻ I, ∫⁻ z, F (fun k => I (n + 1 + k), linkMap m z) ∂Γ (I (n + 1)) ∂Q := by
  have hF' : Measurable fun q : ((ℕ → A) × (A × Code)) × Code => F (q.1.1, (q.1.2, q.2)) :=
    hF.comp ((measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).prodMk
      measurable_snd))
  have hc : Measurable fun w : (ℕ → A) × (A × Code) => (w.1 0, w.2) :=
    ((measurable_pi_apply 0).comp measurable_fst).prodMk measurable_snd
  set ψ : (ℕ → A) × (A × Code) → ℝ≥0∞ := fun w => ∫⁻ c', F (w.1, (w.2, c')) ∂lamK m Γ (w.1 0, w.2) with hψd
  have hψ : Measurable ψ := Measurable.lintegral_kernel_prod_right' (κ := (lamK m Γ).comap _ hc) hF'
  set g : (ℕ → A) × Code → ℝ≥0∞ := fun w => ψ (fun k => w.1 (1 + k), (w.1 0, w.2)) with hgd
  have hg : Measurable g := hψ.comp ((Measurable.of_eval (f := fun w : (ℕ → A) × Code => fun k => w.1 (1 + k))
    fun k => (measurable_pi_apply (1 + k)).comp measurable_fst).prodMk
      (((measurable_pi_apply 0).comp measurable_fst).prodMk measurable_snd))
  have hsh : ∀ I : ℕ → A, (fun k => I (n + (1 + k))) = fun k => I (n + 1 + k) :=
    fun I => funext fun k => by rw [Nat.add_assoc]
  have e2 : ∀ (I : ℕ → A) (c : Code), g (fun k => I (n + k), c) =
      ∫⁻ c', F (fun k => I (n + 1 + k), ((I n, c), c')) ∂lamK m Γ (I (n + 1), (I n, c)) := by
    intro I c
    show ∫⁻ c', F (fun k => I (n + (1 + k)), ((I n, c), c')) ∂lamK m Γ (I (n + 1), (I n, c)) = _
    rw [hsh I]
  have hG : Measurable fun q : ((ℕ → A) × Code) × ((ℕ → A) × Code) × ((ℕ → A) × Code) =>
      F (fun k => q.1.1 (n + 1 + k), ((q.1.1 n, q.2.1.2), q.2.2.2)) :=
    hF.comp ((Measurable.of_eval
      (f := fun q : ((ℕ → A) × Code) × ((ℕ → A) × Code) × ((ℕ → A) × Code) => fun k => q.1.1 (n + 1 + k))
      fun k => (measurable_pi_apply (n + 1 + k)).comp (measurable_fst.comp measurable_fst)).prodMk
      ((((measurable_pi_apply n).comp (measurable_fst.comp measurable_fst)).prodMk
        (measurable_snd.comp (measurable_fst.comp measurable_snd))).prodMk
        (measurable_snd.comp (measurable_snd.comp measurable_snd))))
  calc ∫⁻ x, F (fun k => (x 0).1 (n + 1 + k), (((x 0).1 n, (x n).2), (x (n + 1)).2)) ∂P
      = ∫⁻ x, ∫⁻ c', F (fun k => (x 0).1 (n + 1 + k), (((x 0).1 n, (x n).2), c'))
          ∂lamK m Γ ((x 0).1 (n + 1), ((x 0).1 n, (x n).2)) ∂P := hstepP _ hG
    _ = ∫⁻ x, g (fun k => (x 0).1 (n + k), (x n).2) ∂P :=
        lintegral_congr fun x => (e2 (x 0).1 (x n).2).symm
    _ = ∫⁻ I, ∫⁻ c, g (fun k => I (n + k), c) ∂κ (I n) ∂Q := hH g hg
    _ = ∫⁻ I, ∫⁻ c, ψ (fun k => I (n + 1 + k), (I n, c)) ∂κ (I n) ∂Q :=
        lintegral_congr fun I => lintegral_congr fun c => e2 I c
    _ = ∫⁻ I, ∫⁻ z, ψ (fun k => I (n + 1 + k), (linkMap m z).1) ∂Γ (I (n + 1)) ∂Q := hstep ψ hψ
    _ = _ := lintegral_congr fun I =>
        lam_disint m hm Γ (I (n + 1)) (fun w => F (fun k => I (n + 1 + k), w))
          (hF.comp (measurable_const.prodMk measurable_id))

/-- Equality of codes is a measurable condition. -/
theorem measurableSet_code_eq {X : Type*} [MeasurableSpace X] {f g : X → Code} (hf : Measurable f)
    (hg : Measurable g) : MeasurableSet {x | f x = g x} := by
  have e : {x | f x = g x} = ⋂ j, {x | f x j = g x j} := by
    ext x; simp only [mem_ofPred_eq, mem_iInter, funext_iff]
  rw [e]
  exact MeasurableSet.iInter fun j =>
    measurableSet_eq_fun ((measurable_pi_apply j).comp hf) ((measurable_pi_apply j).comp hg)

/-- Ionescu-Tulcea's theorem for a chain of codes linked by masks: given the code laws of the cuts and the joint
laws of each code with the masked code of the next smaller cut, there is one joint law of all cuts and codes. Under
it, the code of each cut has its code law given the whole tail of cuts from it on, and each cut with the code of the
next larger cut has the joint law given the tail of cuts from the larger one on. -/
theorem chain_exists [StandardBorelSpace A] (m : A × Code → Code) (hm : Measurable m)
    (κC : ℕ → Kernel A Code) [∀ n, IsMarkovKernel (κC n)] (Γ : ℕ → Kernel A (Code × A))
    [∀ n, IsMarkovKernel (Γ n)] (Q : Measure (ℕ → A)) [SFinite Q]
    (hstep : ∀ n (φ : (ℕ → A) × (A × Code) → ℝ≥0∞), Measurable φ →
      ∫⁻ I, ∫⁻ c, φ (fun k => I (n + 1 + k), (I n, c)) ∂κC n (I n) ∂Q =
        ∫⁻ I, ∫⁻ z, φ (fun k => I (n + 1 + k), (linkMap m z).1) ∂Γ n (I (n + 1)) ∂Q)
    (hmarg : ∀ n (ψ : (ℕ → A) × Code → ℝ≥0∞), Measurable ψ →
      ∫⁻ I, ∫⁻ z, ψ (fun k => I (n + 1 + k), z.1) ∂Γ n (I (n + 1)) ∂Q =
        ∫⁻ I, ∫⁻ c, ψ (fun k => I (n + 1 + k), c) ∂κC (n + 1) (I (n + 1)) ∂Q) :
    ∃ P : Measure ((ℕ → A) × (ℕ → Code)), P.map Prod.fst = Q ∧
      (∀ n (f : A × Code → ℝ≥0∞), Measurable f →
        ∫⁻ x, f (x.1 n, x.2 n) ∂P = ∫⁻ I, ∫⁻ c, f (I n, c) ∂κC n (I n) ∂Q) ∧
      (∀ᵐ x ∂P, ∀ n, x.2 n = m (x.1 n, x.2 (n + 1))) ∧
      (∀ n (g : (ℕ → A) × Code → ℝ≥0∞), Measurable g →
        ∫⁻ x, g (fun k => x.1 (n + k), x.2 n) ∂P = ∫⁻ I, ∫⁻ c, g (fun k => I (n + k), c) ∂κC n (I n) ∂Q) ∧
      ∀ n (F : (ℕ → A) × (A × Code) → ℝ≥0∞), Measurable F →
        ∫⁻ x, F (fun k => x.1 (n + 1 + k), (x.1 n, x.2 (n + 1))) ∂P =
          ∫⁻ I, ∫⁻ z, F (fun k => I (n + 1 + k), (z.2, z.1)) ∂Γ n (I (n + 1)) ∂Q := by
  have hconst : Measurable fun z : (ℕ → A) × Code => fun _ : Finset.Iic 0 => z :=
    Measurable.of_eval fun _ => measurable_id
  obtain ⟨κ0, hκ0⟩ : ∃ κ0 : Kernel (ℕ → A) Code, κ0 = (κC 0).comap (fun I => I 0) (measurable_pi_apply 0) :=
    ⟨_, rfl⟩
  have : IsMarkovKernel κ0 := by rw [hκ0]; infer_instance
  obtain ⟨μ₀, hμ₀⟩ : ∃ μ₀ : Measure (Π _ : Finset.Iic 0, (ℕ → A) × Code),
      μ₀ = (Q ⊗ₘ κ0).map fun z _ => z := ⟨_, rfl⟩
  have : SFinite μ₀ := by rw [hμ₀]; infer_instance
  obtain ⟨P', hP'⟩ : ∃ P' : Measure (ℕ → (ℕ → A) × Code), P' = trajOf (chainK fun n => lamK m (Γ n)) μ₀ :=
    ⟨_, rfl⟩
  have h0 : P'.map (fun x => x 0) = Q ⊗ₘ κ0 := by
    rw [hP', map_trajOf_zero, hμ₀, Measure.map_map (measurable_pi_apply _) hconst]
    exact Measure.map_id
  have hstepP : ∀ n (G : ((ℕ → A) × Code) × ((ℕ → A) × Code) × ((ℕ → A) × Code) → ℝ≥0∞), Measurable G →
      ∫⁻ x, G (x 0, x n, x (n + 1)) ∂P' =
        ∫⁻ x, ∫⁻ c, G (x 0, x n, ((x 0).1, c)) ∂lamK m (Γ n) ((x 0).1 (n + 1), ((x 0).1 n, (x n).2)) ∂P' := by
    intro n G hG
    rw [hP']
    exact lintegral_chain_step (fun n => lamK m (Γ n)) μ₀ n G hG
  have H : ∀ n (g : (ℕ → A) × Code → ℝ≥0∞), Measurable g →
      ∫⁻ x, g (fun k => (x 0).1 (n + k), (x n).2) ∂P' = ∫⁻ I, ∫⁻ c, g (fun k => I (n + k), c) ∂κC n (I n) ∂Q := by
    intro n
    induction n with
    | zero =>
      intro g hg
      have hG : Measurable fun y : (ℕ → A) × Code => g (fun k => y.1 (0 + k), y.2) :=
        hg.comp ((Measurable.of_eval (f := fun y : (ℕ → A) × Code => fun k => y.1 (0 + k))
          fun k => (measurable_pi_apply (0 + k)).comp measurable_fst).prodMk measurable_snd)
      calc ∫⁻ x, g (fun k => (x 0).1 (0 + k), (x 0).2) ∂P'
          = ∫⁻ y, g (fun k => y.1 (0 + k), y.2) ∂P'.map (fun x => x 0) :=
            (lintegral_map hG (measurable_pi_apply 0)).symm
        _ = ∫⁻ y, g (fun k => y.1 (0 + k), y.2) ∂(Q ⊗ₘ κ0) := by rw [h0]
        _ = ∫⁻ I, ∫⁻ c, g (fun k => I (0 + k), c) ∂κ0 I ∂Q := Measure.lintegral_compProd hG
        _ = _ := by rw [hκ0]; rfl
    | succ n ih =>
      intro g hg
      exact (chain_J m hm (Γ n) (κC n) Q P' n (hstepP n) ih (hstep n) (fun u => g (u.1, u.2.2))
        (hg.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))).trans (hmarg n g hg)
  have hmask : ∀ n, ∀ᵐ x ∂P', (x n).2 = m ((x 0).1 n, (x (n + 1)).2) := by
    intro n
    have hB : MeasurableSet {w : (A × Code) × Code | w.1.2 = m (w.1.1, w.2)} :=
      measurableSet_code_eq (measurable_snd.comp measurable_fst)
        (hm.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
    have hz : ∀ z : Code × A,
        {w : (A × Code) × Code | w.1.2 = m (w.1.1, w.2)}ᶜ.indicator (1 : (A × Code) × Code → ℝ≥0∞) (linkMap m z) = 0 :=
      fun z => by
        have hmem : linkMap m z ∈ {w : (A × Code) × Code | w.1.2 = m (w.1.1, w.2)} := rfl
        exact Set.indicator_of_notMem (Set.notMem_compl_iff.2 hmem) _
    have hJ := chain_J m hm (Γ n) (κC n) Q P' n (hstepP n) (H n) (hstep n)
      (fun u => {w : (A × Code) × Code | w.1.2 = m (w.1.1, w.2)}ᶜ.indicator (1 : (A × Code) × Code → ℝ≥0∞) u.2)
      ((measurable_one.indicator hB.compl).comp measurable_snd)
    have hmx : Measurable fun x : ℕ → (ℕ → A) × Code => (((x 0).1 n, (x n).2), (x (n + 1)).2) :=
      (((measurable_pi_apply n).comp (measurable_fst.comp (measurable_pi_apply 0))).prodMk
        (measurable_snd.comp (measurable_pi_apply n))).prodMk (measurable_snd.comp (measurable_pi_apply (n + 1)))
    have h1 : ∫⁻ x, {w : (A × Code) × Code | w.1.2 = m (w.1.1, w.2)}ᶜ.indicator (1 : (A × Code) × Code → ℝ≥0∞)
        (((x 0).1 n, (x n).2), (x (n + 1)).2) ∂P' = 0 :=
      hJ.trans ((lintegral_congr fun I => (lintegral_congr fun z => hz z).trans lintegral_zero).trans
        lintegral_zero)
    have h2 := (lintegral_eq_zero_iff ((measurable_one.indicator hB.compl).comp hmx)).1 h1
    filter_upwards [h2] with x hx
    by_contra hne
    have hmem : (((x 0).1 n, (x n).2), (x (n + 1)).2) ∈ {w : (A × Code) × Code | w.1.2 = m (w.1.1, w.2)}ᶜ := hne
    have hx' : {w : (A × Code) × Code | w.1.2 = m (w.1.1, w.2)}ᶜ.indicator (1 : (A × Code) × Code → ℝ≥0∞)
        (((x 0).1 n, (x n).2), (x (n + 1)).2) = 0 := hx
    rw [Set.indicator_of_mem hmem] at hx'
    simp at hx'
  have hΦ : Measurable fun x : ℕ → (ℕ → A) × Code => ((x 0).1, fun n => (x n).2) :=
    (measurable_fst.comp (measurable_pi_apply 0)).prodMk
      (Measurable.of_eval (f := fun x : ℕ → (ℕ → A) × Code => fun n => (x n).2)
        fun n => measurable_snd.comp (measurable_pi_apply n))
  refine ⟨P'.map fun x => ((x 0).1, fun n => (x n).2), ?_, ?_, ?_, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst hΦ]
    have e : (Prod.fst ∘ fun x : ℕ → (ℕ → A) × Code => ((x 0).1, fun n => (x n).2)) =
        Prod.fst ∘ fun x => x 0 := rfl
    rw [e, ← Measure.map_map measurable_fst (measurable_pi_apply 0), h0]
    exact Measure.fst_compProd Q κ0
  · intro n f hf
    have hf' : Measurable fun y : (ℕ → A) × (ℕ → Code) => f (y.1 n, y.2 n) :=
      hf.comp (((measurable_pi_apply n).comp measurable_fst).prodMk ((measurable_pi_apply n).comp measurable_snd))
    exact (lintegral_map hf' hΦ).trans
      (H n (fun w => f (w.1 0, w.2)) (hf.comp (((measurable_pi_apply 0).comp measurable_fst).prodMk measurable_snd)))
  · have hS : MeasurableSet {y : (ℕ → A) × (ℕ → Code) | ∀ n, y.2 n = m (y.1 n, y.2 (n + 1))} := by
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun n => measurableSet_code_eq ((measurable_pi_apply n).comp measurable_snd)
        (hm.comp (((measurable_pi_apply n).comp measurable_fst).prodMk
          ((measurable_pi_apply (n + 1)).comp measurable_snd)))
    rw [ae_map_iff hΦ.aemeasurable hS]
    filter_upwards [ae_all_iff.2 hmask] with x hx
    exact hx
  · intro n g hg
    have ht : Measurable fun y : (ℕ → A) × (ℕ → Code) => fun k => y.1 (n + k) :=
      measurable_pi_iff.2 fun k => (measurable_pi_apply (n + k)).comp measurable_fst
    have hg' : Measurable fun y : (ℕ → A) × (ℕ → Code) => g (fun k => y.1 (n + k), y.2 n) :=
      hg.comp (ht.prodMk ((measurable_pi_apply n).comp measurable_snd))
    exact (lintegral_map hg' hΦ).trans (H n g hg)
  · intro n F hF
    have ht : Measurable fun y : (ℕ → A) × (ℕ → Code) => fun k => y.1 (n + 1 + k) :=
      measurable_pi_iff.2 fun k => (measurable_pi_apply (n + 1 + k)).comp measurable_fst
    have hF' : Measurable fun y : (ℕ → A) × (ℕ → Code) => F (fun k => y.1 (n + 1 + k), (y.1 n, y.2 (n + 1))) :=
      hF.comp (ht.prodMk
        (((measurable_pi_apply n).comp measurable_fst).prodMk ((measurable_pi_apply (n + 1)).comp measurable_snd)))
    have hF2 : Measurable fun u : (ℕ → A) × ((A × Code) × Code) => F (u.1, (u.2.1.1, u.2.2)) :=
      hF.comp (measurable_fst.prodMk ((measurable_fst.comp (measurable_fst.comp measurable_snd)).prodMk
        (measurable_snd.comp measurable_snd)))
    exact (lintegral_map hF' hΦ).trans (chain_J m hm (Γ n) (κC n) Q P' n (hstepP n) (H n) (hstep n) _ hF2)

end Link

/-! ### The growth step -/

/-- The trace of a prefix lies in the trace of the curve. -/
theorem trace_prefix {a b : Curve} (h : a.Prefix b) : a.trace ⊆ b.trace := by
  obtain ⟨t, ht, rfl⟩ := h
  rintro _ ⟨u, hu, rfl⟩
  exact ⟨t * u, unitInterval.mul_mem ht hu, (IGBlueprint.Lib.N1_1.part_run b ht hu).symm⟩

/-- A cut with the same outer observation and a longer stub has a smaller window. -/
theorem window_mono {J J' : AnnularCut} (ho : J.outer = J'.outer) (hp : J'.stub.Prefix J.stub) :
    J.window ≤ J'.window := by
  have e : ∀ K : AnnularCut, K.region = K.outer.region ∩ connectedComponentIn K.stub.traceᶜ pole := fun K => by
    simp only [AnnularCut.region, AnnularCut.fill, Set.sdiff_compl]
  have h : J.region ⊆ J'.region := by
    rw [e J, e J', ho]
    exact inter_subset_inter_right _ (connectedComponentIn_mono _ (compl_subset_compl.2 (trace_prefix hp)))
  exact window_le h

/-- A conditional law in the sense of `Given`, along an almost everywhere measurable map, gives a Markov kernel
that disintegrates the measure along a measurable version of the map. -/
theorem lintegral_of_given {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X] [Nonempty Ω] (P : Measure Ω)
    [IsFiniteMeasure P] {F F' : Ω → X} {K : X → Measure Ω} (hG : Given P F id K) (hF' : Measurable F')
    (hFF : F =ᵐ[P] F') :
    ∃ κ : Kernel X Ω, IsMarkovKernel κ ∧ (∀ᵐ x ∂P.map F', κ x = K x) ∧
      ∀ Ψ : X × Ω → ℝ≥0∞, Measurable Ψ → ∫⁻ ω, Ψ (F' ω, ω) ∂P = ∫⁻ x, ∫⁻ ω, Ψ (x, ω) ∂κ x ∂P.map F' := by
  have hmap : P.map F = P.map F' := Measure.map_congr hFF
  obtain ⟨-, -, hKm, hKp, hrect⟩ := hG
  rw [hmap] at hKm hKp
  obtain ⟨κ, hκM, hκ⟩ := exists_version (P.map F') K hKm hKp
  have hpair : Measurable fun ω => (F' ω, ω) := hF'.prodMk measurable_id
  have hκP : ∀ᵐ ω ∂P, κ (F' ω) = K (F' ω) := ae_of_ae_map hF'.aemeasurable hκ
  have hrect' : ∀ A B, MeasurableSet A → MeasurableSet B →
      P.map (fun ω => (F' ω, ω)) (A ×ˢ B) = (P.map F' ⊗ₘ κ) (A ×ˢ B) := by
    intro A B hA hB
    rw [Measure.map_apply hpair (hA.prod hB), Measure.compProd_apply_prod hA hB,
      setLIntegral_map hA (κ.measurable_coe hB) hF']
    have e1 : P ((fun ω => (F' ω, ω)) ⁻¹' (A ×ˢ B)) = P {ω | F ω ∈ A ∧ id ω ∈ B} := by
      refine measure_congr ?_
      filter_upwards [hFF] with ω h
      show (F' ω ∈ A ∧ ω ∈ B) = (F ω ∈ A ∧ ω ∈ B)
      rw [h]
    have hs : F ⁻¹' A =ᵐ[P] F' ⁻¹' A := hFF.mono fun ω h => by
      show (F ω ∈ A) = (F' ω ∈ A)
      rw [h]
    rw [e1, hrect A B hA hB, setLIntegral_congr hs]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hFF, hκP] with ω h1 h2
    show K (F ω) B = κ (F' ω) B
    rw [h1, h2]
  have heq : P.map (fun ω => (F' ω, ω)) = P.map F' ⊗ₘ κ := by
    refine ext_of_generate_finite _ generateFrom_prod.symm isPiSystem_prod ?_ ?_
    · rintro _ ⟨A, hA, B, hB, rfl⟩
      exact hrect' A B hA hB
    · rw [← Set.univ_prod_univ]
      exact hrect' _ _ MeasurableSet.univ MeasurableSet.univ
  refine ⟨κ, hκM, hκ, fun Ψ hΨ => ?_⟩
  calc ∫⁻ ω, Ψ (F' ω, ω) ∂P = ∫⁻ z, Ψ z ∂P.map (fun ω => (F' ω, ω)) := (lintegral_map hΨ hpair).symm
    _ = ∫⁻ z, Ψ z ∂(P.map F' ⊗ₘ κ) := by rw [heq]
    _ = _ := Measure.lintegral_compProd hΨ

/-- The field code and the grown cut depend almost everywhere measurably on the field. -/
theorem aemeasurable_pair (p : PairParameters) (hp : p.good) (hN : N79_1) {J' : AnnularCut}
    (hJ' : GoodCut p J') {s' : ℝ} (hs' : s' ∈ Ioo 0 J'.modulus) :
    AEMeasurable (fun h => (code J'.window h, J'.unselectedGrowth p s' h)) (J'.gaussian p) :=
  (measurable_code _).aemeasurable.prodMk ((hN p J' hp hJ'.1 hJ'.2.1 hJ'.2.2).2.2.2.2.2.2.2 s' hs').1.1

/-- The second marginal of the joint law of the code and the grown cut is the growth law. -/
theorem lintegral_growth (p : PairParameters) (hp : p.good) (hN : N79_1) {J' : AnnularCut}
    (hJ' : GoodCut p J') {s' : ℝ} (hs' : s' ∈ Ioo 0 J'.modulus) (g : AnnularCut → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ z, g z.2 ∂(J'.gaussian p).map (fun h => (code J'.window h, J'.unselectedGrowth p s' h)) =
      ∫⁻ J, g J ∂J'.growthLaw p s' :=
  (lintegral_map' (f := fun z : Code × AnnularCut => g z.2) (hg.comp measurable_snd).aemeasurable
    (aemeasurable_pair p hp hN hJ' hs')).trans
    (lintegral_map' hg.aemeasurable ((hN p J' hp hJ'.1 hJ'.2.1 hJ'.2.2).2.2.2.2.2.2.2 s' hs').1.1).symm

/-- The step of the chain of codes: drawing a code for the grown cut from the code law of the grown cut, given
the grown cut, is the same as masking the code of the field of the larger cut. -/
theorem growth_step (p : PairParameters) (hp : p.good) (hN : N79_1) (M : OuterObservation) {J' : AnnularCut}
    (hJ' : GoodCut p J') (hJ'M : J'.outer = M) {s' : ℝ} (hs' : s' ∈ Ioo 0 J'.modulus)
    (hpr : IsProbabilityMeasure (J'.gaussian p)) (κ : Kernel AnnularCut Code) (hκ : IsMarkovKernel κ)
    {N : Set AnnularCut} (hκN : ∀ J ∉ N, κ J = (J.gaussian p).map (code J.window))
    (hGN : ∀ᵐ h ∂J'.gaussian p, J'.unselectedGrowth p s' h ∉ N)
    (ψ : AnnularCut × Code → ℝ≥0∞) (hψ : Measurable ψ) :
    ∫⁻ h, ∫⁻ c, ψ (J'.unselectedGrowth p s' h, c) ∂κ (J'.unselectedGrowth p s' h) ∂J'.gaussian p =
      ∫⁻ h, ψ (J'.unselectedGrowth p s' h,
        maskF M (J'.unselectedGrowth p s' h) (code J'.window h)) ∂J'.gaussian p := by
  have := hpr
  have := hκ
  have hstC : StandardBorelSpace AnnularCut := cut_standard
  have hstF : StandardBorelSpace (Fld J'.window) := LQGMetric.standardBorelSpace_distOn _
  have hneF : Nonempty (Fld J'.window) := ⟨0⟩
  have hgr : J'.grows p s' (J'.unselectedGrowth p s') :=
    ((hN p J' hp hJ'.1 hJ'.2.1 hJ'.2.2).2.2.2.2.2.2.2 s' hs').1
  obtain ⟨hGm, hgrown, K, hK, hR⟩ := hgr
  set G := J'.unselectedGrowth p s' with hGd
  set G' := hGm.mk G with hG'd
  have hG'm : Measurable G' := hGm.measurable_mk
  have hGG' : G =ᵐ[J'.gaussian p] G' := hGm.ae_eq_mk
  obtain ⟨κK, hκKM, hκK, hdis⟩ := lintegral_of_given (J'.gaussian p) hK hG'm hGG'
  have hgood : ∀ᵐ x ∂(J'.gaussian p).map G', x ∉ N ∧ x.outer = M ∧ x.window ≤ J'.window := by
    refine ae_map_of_ae _ hG'm ?_
    filter_upwards [hGN, hgrown, hGG'] with h h1 h2 h3
    rw [← h3]
    obtain ⟨A, -, hc⟩ := h2
    exact ⟨h1, hc.1.trans hJ'M, window_mono hc.1 hc.2.2.2.2.1.1⟩
  rw [Measure.map_congr hGG'] at hR
  have hk : Measurable fun x => ∫⁻ c, ψ (x, c) ∂κ x := Measurable.lintegral_kernel_prod_right' (κ := κ) hψ
  have hc2 : Measurable fun z : AnnularCut × Fld J'.window => code J'.window z.2 :=
    Measurable.comp (g := code J'.window) (f := fun z : AnnularCut × Fld J'.window => z.2)
      (measurable_code J'.window) measurable_snd
  have hm2 : Measurable fun z : AnnularCut × Fld J'.window => maskF M z.1 (code J'.window z.2) :=
    Measurable.comp (g := fun z : AnnularCut × Code => maskF M z.1 z.2)
      (f := fun z : AnnularCut × Fld J'.window => (z.1, code J'.window z.2)) (measurable_maskF M)
      (measurable_fst.prodMk hc2)
  have hΨ : Measurable fun z : AnnularCut × Fld J'.window => ψ (z.1, maskF M z.1 (code J'.window z.2)) :=
    Measurable.comp (g := ψ) (f := fun z : AnnularCut × Fld J'.window => (z.1, maskF M z.1 (code J'.window z.2)))
      hψ (measurable_fst.prodMk hm2)
  have hL : ∫⁻ h, ∫⁻ c, ψ (G h, c) ∂κ (G h) ∂J'.gaussian p =
      ∫⁻ x, ∫⁻ c, ψ (x, c) ∂κ x ∂(J'.gaussian p).map G' :=
    (lintegral_congr_ae (hGG'.mono fun h e => congrArg (fun y => ∫⁻ c, ψ (y, c) ∂κ y) e)).trans
      (lintegral_map hk hG'm).symm
  have hR' : ∫⁻ h, ψ (G h, maskF M (G h) (code J'.window h)) ∂J'.gaussian p =
      ∫⁻ x, ∫⁻ ω, ψ (x, maskF M x (code J'.window ω)) ∂κK x ∂(J'.gaussian p).map G' :=
    (lintegral_congr_ae (hGG'.mono fun h e => congrArg (fun y => ψ (y, maskF M y (code J'.window h))) e)).trans
      (hdis _ hΨ)
  refine hL.trans ((lintegral_congr_ae ?_).trans hR'.symm)
  filter_upwards [hR, hκK, hgood] with x hx hxK hxg
  obtain ⟨⟨hlaw1, hlaw2⟩, -⟩ := hx
  obtain ⟨hxN, hxM, hxW⟩ := hxg
  rw [hxK, hκN x hxN]
  have e1 : ∀ ω, maskF M x (code J'.window ω) = code x.window (restrictField x.window ω) := fun ω =>
    (congrFun (maskF_eq hxM) _).trans (code_restrict hxW ω).symm
  have hψx : Measurable fun c => ψ (x, c) := hψ.comp measurable_prodMk_left
  calc ∫⁻ c, ψ (x, c) ∂(x.gaussian p).map (code x.window)
      = ∫⁻ f, ψ (x, code x.window f) ∂x.gaussian p := lintegral_map hψx (measurable_code _)
    _ = ∫⁻ f, ψ (x, code x.window f) ∂(K x).map (restrictField x.window) := by rw [hlaw2]
    _ = ∫⁻ ω, ψ (x, code x.window (restrictField x.window ω)) ∂K x :=
        lintegral_map' (hψx.comp (measurable_code _)).aemeasurable hlaw1
    _ = ∫⁻ ω, ψ (x, maskF M x (code J'.window ω)) ∂K x :=
        lintegral_congr fun ω => congrArg (fun c => ψ (x, c)) (e1 ω).symm

/-- Cuts that are almost surely good have almost surely a probability as field law. -/
theorem prob_of_good (p : PairParameters) (hLaw : LawCode p) (ν : Measure AnnularCut) [SigmaFinite ν]
    (hgood : ∀ᵐ J ∂ν, GoodCut p J) : ∀ᵐ J ∂ν, IsProbabilityMeasure (J.gaussian p) := by
  have h := (hLaw ν.toFinite inferInstance (by rw [ae_toFinite]; exact hgood)).1
  rwa [ae_toFinite] at h

/-- A Markov kernel version of the joint law of the code and the grown cut. -/
theorem exists_growthKernel (p : PairParameters) (hLaw : LawCode p)
    (hGrow : ∀ μ : Measure (AnnularCut × ℝ), IsFiniteMeasure μ →
      (∀ᵐ z ∂μ, GoodCut p z.1 ∧ z.2 ∈ Ioo 0 z.1.modulus) →
      AEMeasurable (fun z : AnnularCut × ℝ => (z.1.gaussian p).map
        (fun h => (code z.1.window h, z.1.unselectedGrowth p z.2 h))) μ)
    [Nonempty AnnularCut] (ν : Measure AnnularCut) [SigmaFinite ν] (s' : ℝ)
    (hgood : ∀ᵐ J ∂ν, GoodCut p J ∧ s' ∈ Ioo 0 J.modulus) :
    ∃ Γ : Kernel AnnularCut (Code × AnnularCut), IsMarkovKernel Γ ∧
      ∀ᵐ J ∂ν, Γ J = (J.gaussian p).map (fun h => (code J.window h, J.unselectedGrowth p s' h)) := by
  have hstC : StandardBorelSpace AnnularCut := cut_standard
  have hg : Measurable fun J : AnnularCut => (J, s') := measurable_id.prodMk measurable_const
  have hae2 : ∀ᵐ z ∂(ν.toFinite.map fun J : AnnularCut => (J, s')),
      GoodCut p z.1 ∧ z.2 ∈ Ioo 0 z.1.modulus :=
    ae_map_of_ae _ hg (by rw [ae_toFinite]; exact hgood)
  have hmeas := (hGrow _ inferInstance hae2).comp_measurable hg
  have hprob := prob_of_good p hLaw ν (hgood.mono fun J h => h.1)
  exact exists_version ν (fun J => (J.gaussian p).map (fun h => (code J.window h, J.unselectedGrowth p s' h)))
    (hmeas.mono_ac (absolutelyContinuous_toFinite ν)) (hprob.mono fun J _ => inferInstance)

theorem measurable_mask (V : Window) : Measurable (mask V) :=
  measurable_pi_iff.2 fun j => by
    by_cases hj : (block j.1 : Set ℂ) ⊆ V
    · have e : (fun c : Code => mask V c j) = fun c => c j := funext fun c => by
        simp only [mask, hj, ↓reduceIte]
      rw [e]; exact measurable_pi_apply j
    · have e : (fun c : Code => mask V c j) = fun _ => 0 := funext fun c => by
        simp only [mask, hj, ↓reduceIte]
      rw [e]; exact measurable_const

/-- Being a good code for a cut is a measurable condition. -/
theorem measurableSet_goodF (M : OuterObservation) :
    MeasurableSet {z : AnnularCut × Code | GoodF M z.1 z.2} := by
  show MeasurableSet {z : AnnularCut × Code | (∀ j : Index, z.1 ∉ Fit M j.1 → z.2 j = 0) ∧
    ∀ l, z.1 ∈ Fit M l → mask (bwin l) z.2 ∈ range (code (bwin l))}
  refine measurableSet_setOfPred.2 (Measurable.and (Measurable.forall fun j => Measurable.imp ?_ ?_)
    (Measurable.forall fun l => Measurable.imp ?_ ?_))
  · exact (measurable_mem.2 (measurable_fst (measurableSet_fit M j.1))).not
  · exact measurableSet_setOfPred.1
      (measurableSet_eq_fun ((measurable_pi_apply j).comp measurable_snd) measurable_const)
  · exact measurable_mem.2 (measurable_fst (measurableSet_fit M l))
  · exact measurable_mem.2 (((measurable_mask (bwin l)).comp measurable_snd)
      (embedding_code (bwin l)).measurableSet_range)

/-- The code of a field on the window of a cut is good for the cut. -/
theorem goodF_code {M : OuterObservation} {J : AnnularCut} (hJ : J.outer = M) (h : Fld J.window) :
    GoodF M J (code J.window h) := by
  refine ⟨fun j hj => ?_, fun l hl => ?_⟩
  · have hj' : ¬ (block j.1 : Set ℂ) ⊆ J.window := fun h' => hj ((fit_iff hJ j.1).2 h')
    simp only [code, dif_neg hj']
  · have hle : bwin l ≤ J.window := fun z hz =>
      (fit_iff hJ l).1 hl (interior_subset (s := (block l : Set ℂ)) hz)
    exact ⟨restrictField (bwin l) h, code_restrict hle h⟩

set_option maxHeartbeats 2000000 in
/-- The chain of codes: Ionescu-Tulcea's theorem, started from the law of the cuts and the code law of the first
cut, with the step that extends the code of a cut to the code of the next larger cut. The code of each cut has
its code law given the whole tail of cuts from it on, and each cut with the code of the next larger cut has the
joint law of the growth and the code given the tail of cuts from the larger one on. -/
theorem exists_chain (p : PairParameters) (hp : p.good) (hLaw : LawCode p)
    (hGrow : ∀ μ : Measure (AnnularCut × ℝ), IsFiniteMeasure μ →
      (∀ᵐ z ∂μ, GoodCut p z.1 ∧ z.2 ∈ Ioo 0 z.1.modulus) →
      AEMeasurable (fun z : AnnularCut × ℝ => (z.1.gaussian p).map
        (fun h => (code z.1.window h, z.1.unselectedGrowth p z.2 h))) μ)
    (hN : N79_1) (M : OuterObservation) (hM : M.good) (hm : M.matched p) (s : ℕ → ℝ)
    (hs0 : ∀ n, 0 < s n) (hsm : StrictMono s) (Q : Measure (ℕ → AnnularCut)) [SigmaFinite Q]
    (hQn : ∀ n, SigmaFinite (Q.map fun I => I n)) (hae : ∀ᵐ I ∂Q, ChainAE M s I)
    (hmk : ∀ i (f : (ℕ → AnnularCut) × AnnularCut → ℝ≥0∞), Measurable f →
      ∫⁻ I, f (fun k => I (i+1+k), I i) ∂Q =
        ∫⁻ I, ∫⁻ J, f (fun k => I (i+1+k), J) ∂(I (i+1)).growthLaw p (s i) ∂Q) :
    ∃ P : Measure ((ℕ → AnnularCut) × (ℕ → Code)), P.map Prod.fst = Q ∧
      (∀ n (f : AnnularCut × Code → ℝ≥0∞), Measurable f →
        ∫⁻ x, f (x.1 n, x.2 n) ∂P = ∫⁻ I, ∫⁻ c, f (I n, c) ∂((I n).gaussian p).map (code (I n).window) ∂Q) ∧
      (∀ᵐ x ∂P, ∀ n, x.2 n = maskF M (x.1 n) (x.2 (n+1)) ∧ GoodF M (x.1 n) (x.2 n)) ∧
      (∀ n (g : (ℕ → AnnularCut) × Code → ℝ≥0∞), Measurable g →
        ∫⁻ x, g (fun k => x.1 (n + k), x.2 n) ∂P =
          ∫⁻ I, ∫⁻ c, g (fun k => I (n + k), c) ∂((I n).gaussian p).map (code (I n).window) ∂Q) ∧
      ∃ Γ' : ℕ → Kernel AnnularCut (AnnularCut × Code), (∀ n, IsMarkovKernel (Γ' n)) ∧
        (∀ n, ∀ᵐ I ∂Q, AEMeasurable ((I (n + 1)).unselectedGrowth p (s n)) ((I (n + 1)).gaussian p) ∧
          Γ' n (I (n + 1)) = ((I (n + 1)).gaussian p).map
            (fun h => ((I (n + 1)).unselectedGrowth p (s n) h, code (I (n + 1)).window h))) ∧
        ∀ n (F : (ℕ → AnnularCut) × (AnnularCut × Code) → ℝ≥0∞), Measurable F →
          ∫⁻ x, F (fun k => x.1 (n + 1 + k), (x.1 n, x.2 (n + 1))) ∂P =
            ∫⁻ I, ∫⁻ z, F (fun k => I (n + 1 + k), z) ∂Γ' n (I (n + 1)) ∂Q := by
  have hstC : StandardBorelSpace AnnularCut := cut_standard
  have hneC : Nonempty AnnularCut := ⟨AnnularCut.mk M M.paths.1 0 0 0 0⟩
  have hn : ∀ k, Measurable fun I : ℕ → AnnularCut => I k := fun k => measurable_pi_apply k
  have hgood := good_of_chain p M hm s Q hae
  choose κC hκCM hκC using fun k => @exists_codeKernel p hLaw _ (hQn k) ((hgood k).mono fun J hJ => hJ.1)
  have hgrowAE : ∀ n, ∀ᵐ J ∂(Q.map fun I => I (n + 1)), GoodCut p J ∧ s n ∈ Ioo 0 J.modulus := by
    intro n
    refine ae_map_of_ae Q (hn (n + 1)) ?_
    filter_upwards [hae] with I hI
    obtain ⟨hmk1, hsep, hout, hmod⟩ := hI.1 (n + 1)
    refine ⟨⟨hmk1, hsep, by rw [hout]; exact hm⟩, ⟨hs0 n, ?_⟩⟩
    rw [hmod]; exact hsm (Nat.lt_succ_self n)
  choose Γ hΓM hΓ using fun n => @exists_growthKernel p hLaw hGrow hneC _ (hQn (n + 1)) (s n) (hgrowAE n)
  have hprob : ∀ n, ∀ᵐ J ∂(Q.map fun I => I n), IsProbabilityMeasure (J.gaussian p) := fun n =>
    @prob_of_good p hLaw _ (hQn n) ((hgood n).mono fun J hJ => hJ.1)
  have hI : ∀ n, ∀ᵐ I ∂Q, GoodCut p (I (n + 1)) ∧ (I (n + 1)).outer = M ∧ s n ∈ Ioo 0 (I (n + 1)).modulus ∧
      IsProbabilityMeasure ((I (n + 1)).gaussian p) ∧
      Γ n (I (n + 1)) = ((I (n + 1)).gaussian p).map
        (fun h => (code (I (n + 1)).window h, (I (n + 1)).unselectedGrowth p (s n) h)) ∧
      κC (n + 1) (I (n + 1)) = ((I (n + 1)).gaussian p).map (code (I (n + 1)).window) := by
    intro n
    filter_upwards [ae_of_ae_map (hn (n + 1)).aemeasurable (hgood (n + 1)),
      ae_of_ae_map (hn (n + 1)).aemeasurable (hgrowAE n), ae_of_ae_map (hn (n + 1)).aemeasurable (hprob (n + 1)),
      ae_of_ae_map (hn (n + 1)).aemeasurable (hΓ n), ae_of_ae_map (hn (n + 1)).aemeasurable (hκC (n + 1))]
      with I h1 h2 h3 h4 h5
    exact ⟨h1.1, h1.2.1, h2.2, h3, h4, h5⟩
  have hmk' : ∀ n (f : (ℕ → AnnularCut) × AnnularCut → ℝ≥0∞), Measurable f →
      ∫⁻ I, f (fun k => I (n + 1 + k), I n) ∂Q =
        ∫⁻ I, ∫⁻ z, f (fun k => I (n + 1 + k), z.2) ∂Γ n (I (n + 1)) ∂Q := by
    intro n f hf
    refine (hmk n f hf).trans (lintegral_congr_ae ?_)
    filter_upwards [hI n] with I hI'
    obtain ⟨hg, -, hs', -, hΓI, -⟩ := hI'
    rw [hΓI]
    exact (lintegral_growth p hp hN hg hs' (fun J => f (fun k => I (n + 1 + k), J))
      (hf.comp measurable_prodMk_left)).symm
  have hNex : ∀ k, ∃ N : Set AnnularCut, MeasurableSet N ∧ (Q.map fun I => I k) N = 0 ∧
      ∀ J ∉ N, κC k J = (J.gaussian p).map (code J.window) := by
    intro k
    obtain ⟨N, hsub, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 (hκC k))
    exact ⟨N, hNm, hN0, fun J hJ => Classical.byContradiction fun hne => hJ (hsub hne)⟩
  choose Nn hNm hN0 hκN using hNex
  have hnull : ∀ n, ∀ᵐ I ∂Q, ∀ᵐ h ∂(I (n + 1)).gaussian p, (I (n + 1)).unselectedGrowth p (s n) h ∉ Nn n := by
    intro n
    have hind : Measurable ((Nn n).indicator (1 : AnnularCut → ℝ≥0∞)) := measurable_one.indicator (hNm n)
    have h0 : ∫⁻ I, (Nn n).indicator (1 : AnnularCut → ℝ≥0∞) (I n) ∂Q = 0 :=
      (lintegral_map hind (hn n)).symm.trans (by rw [lintegral_indicator_one (hNm n)]; exact hN0 n)
    have h1 : ∫⁻ I, ∫⁻ z, (Nn n).indicator (1 : AnnularCut → ℝ≥0∞) z.2 ∂Γ n (I (n + 1)) ∂Q = 0 :=
      (hmk' n (fun u => (Nn n).indicator (1 : AnnularCut → ℝ≥0∞) u.2) (hind.comp measurable_snd)).symm.trans h0
    have hmeasK : Measurable fun I : ℕ → AnnularCut =>
        ∫⁻ z, (Nn n).indicator (1 : AnnularCut → ℝ≥0∞) z.2 ∂Γ n (I (n + 1)) :=
      (Measurable.lintegral_kernel (κ := Γ n) (hind.comp measurable_snd)).comp (hn (n + 1))
    have h2 := (lintegral_eq_zero_iff hmeasK).1 h1
    filter_upwards [h2, hI n] with I hI1 hI2
    obtain ⟨hg, -, hs', -, hΓI, -⟩ := hI2
    have hpair := aemeasurable_pair p hp hN hg hs'
    have e1 : ∫⁻ z, (Nn n).indicator (1 : AnnularCut → ℝ≥0∞) z.2 ∂Γ n (I (n + 1)) = 0 := hI1
    have e2 := (lintegral_eq_zero_iff (hind.comp measurable_snd)).1 e1
    rw [hΓI] at e2
    filter_upwards [ae_of_ae_map hpair e2] with h hh hmem
    have hh' : (Nn n).indicator (1 : AnnularCut → ℝ≥0∞) ((I (n + 1)).unselectedGrowth p (s n) h) = 0 := hh
    rw [Set.indicator_of_mem hmem] at hh'
    simp at hh'
  have hstep : ∀ n (φ : (ℕ → AnnularCut) × (AnnularCut × Code) → ℝ≥0∞), Measurable φ →
      ∫⁻ I, ∫⁻ c, φ (fun k => I (n + 1 + k), (I n, c)) ∂κC n (I n) ∂Q =
        ∫⁻ I, ∫⁻ z, φ (fun k => I (n + 1 + k), (linkMap (fun z : AnnularCut × Code => maskF M z.1 z.2) z).1)
          ∂Γ n (I (n + 1)) ∂Q := by
    intro n φ hφ
    have hΦ1 : Measurable fun w : (ℕ → AnnularCut) × AnnularCut => ∫⁻ c, φ (w.1, (w.2, c)) ∂κC n w.2 :=
      Measurable.lintegral_kernel_prod_right' (κ := (κC n).comap Prod.snd measurable_snd)
        (f := fun q : ((ℕ → AnnularCut) × AnnularCut) × Code => φ (q.1.1, (q.1.2, q.2)))
        (hφ.comp ((measurable_fst.comp measurable_fst).prodMk
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
    refine (hmk' n _ hΦ1).trans (lintegral_congr_ae ?_)
    filter_upwards [hI n, hnull n] with I hI' hGN
    obtain ⟨hg, hout, hs', hpr, hΓI, -⟩ := hI'
    rw [hΓI]
    have hpair := aemeasurable_pair p hp hN hg hs'
    have hpr1 : Measurable fun z : Code × AnnularCut =>
        ((fun k => I (n + 1 + k), z.2) : (ℕ → AnnularCut) × AnnularCut) :=
      measurable_const.prodMk measurable_snd
    have h1m : Measurable fun z : Code × AnnularCut => ∫⁻ c, φ (fun k => I (n + 1 + k), (z.2, c)) ∂κC n z.2 :=
      Measurable.comp (g := fun w : (ℕ → AnnularCut) × AnnularCut => ∫⁻ c, φ (w.1, (w.2, c)) ∂κC n w.2)
        (f := fun z : Code × AnnularCut => ((fun k => I (n + 1 + k), z.2) : (ℕ → AnnularCut) × AnnularCut))
        hΦ1 hpr1
    have hsw : Measurable fun z : Code × AnnularCut => maskF M z.2 z.1 :=
      Measurable.comp (g := fun z : AnnularCut × Code => maskF M z.1 z.2)
        (f := fun z : Code × AnnularCut => (z.2, z.1)) (measurable_maskF M) measurable_swap
    have hpr2 : Measurable fun z : Code × AnnularCut =>
        ((fun k => I (n + 1 + k), (z.2, maskF M z.2 z.1)) : (ℕ → AnnularCut) × (AnnularCut × Code)) :=
      measurable_const.prodMk (measurable_snd.prodMk hsw)
    have h2m : Measurable fun z : Code × AnnularCut =>
        φ (fun k => I (n + 1 + k), (z.2, maskF M z.2 z.1)) :=
      Measurable.comp (g := φ) (f := fun z : Code × AnnularCut =>
        ((fun k => I (n + 1 + k), (z.2, maskF M z.2 z.1)) : (ℕ → AnnularCut) × (AnnularCut × Code))) hφ hpr2
    have k1 : ∫⁻ z, ∫⁻ c, φ (fun k => I (n + 1 + k), (z.2, c)) ∂κC n z.2
          ∂((I (n + 1)).gaussian p).map
            (fun h => (code (I (n + 1)).window h, (I (n + 1)).unselectedGrowth p (s n) h)) =
        ∫⁻ h, ∫⁻ c, φ (fun k => I (n + 1 + k), ((I (n + 1)).unselectedGrowth p (s n) h, c))
          ∂κC n ((I (n + 1)).unselectedGrowth p (s n) h) ∂(I (n + 1)).gaussian p :=
      lintegral_map' h1m.aemeasurable hpair
    have hφw : Measurable fun w : AnnularCut × Code => φ (fun k => I (n + 1 + k), w) :=
      Measurable.comp (g := φ) (f := fun w : AnnularCut × Code =>
        ((fun k => I (n + 1 + k), w) : (ℕ → AnnularCut) × (AnnularCut × Code))) hφ measurable_prodMk_left
    have k2 := growth_step p hp hN M hg hout hs' hpr (κC n) (hκCM n) (hκN n) hGN
      (fun w => φ (fun k => I (n + 1 + k), w)) hφw
    have k3 : ∫⁻ h, φ (fun k => I (n + 1 + k), ((I (n + 1)).unselectedGrowth p (s n) h,
          maskF M ((I (n + 1)).unselectedGrowth p (s n) h) (code (I (n + 1)).window h))) ∂(I (n + 1)).gaussian p =
        ∫⁻ z, φ (fun k => I (n + 1 + k), (z.2, maskF M z.2 z.1))
          ∂((I (n + 1)).gaussian p).map
            (fun h => (code (I (n + 1)).window h, (I (n + 1)).unselectedGrowth p (s n) h)) :=
      (lintegral_map' h2m.aemeasurable hpair).symm
    exact k1.trans (k2.trans k3)
  have hmarg : ∀ n (ψ : (ℕ → AnnularCut) × Code → ℝ≥0∞), Measurable ψ →
      ∫⁻ I, ∫⁻ z, ψ (fun k => I (n + 1 + k), z.1) ∂Γ n (I (n + 1)) ∂Q =
        ∫⁻ I, ∫⁻ c, ψ (fun k => I (n + 1 + k), c) ∂κC (n + 1) (I (n + 1)) ∂Q := by
    intro n ψ hψ
    refine lintegral_congr_ae ?_
    filter_upwards [hI n] with I hI'
    obtain ⟨hg, -, hs', -, hΓI, hκI⟩ := hI'
    rw [hΓI, hκI]
    have hm2 : Measurable fun c : Code => ψ (fun k => I (n + 1 + k), c) :=
      Measurable.comp (g := ψ) (f := fun c : Code => ((fun k => I (n + 1 + k), c) : (ℕ → AnnularCut) × Code))
        hψ measurable_prodMk_left
    have hm1 : Measurable fun z : Code × AnnularCut => ψ (fun k => I (n + 1 + k), z.1) :=
      Measurable.comp (g := fun c : Code => ψ (fun k => I (n + 1 + k), c)) (f := fun z : Code × AnnularCut => z.1)
        hm2 measurable_fst
    exact (lintegral_map' hm1.aemeasurable (aemeasurable_pair p hp hN hg hs')).trans
      (lintegral_map hm2 (measurable_code _)).symm
  obtain ⟨P, hP1, hP2, hP3, hPA, hPB⟩ := chain_exists (fun z : AnnularCut × Code => maskF M z.1 z.2)
    (measurable_maskF M) κC Γ Q hstep hmarg
  have hP2' : ∀ n (f : AnnularCut × Code → ℝ≥0∞), Measurable f →
      ∫⁻ x, f (x.1 n, x.2 n) ∂P = ∫⁻ I, ∫⁻ c, f (I n, c) ∂((I n).gaussian p).map (code (I n).window) ∂Q :=
    fun n f hf => (hP2 n f hf).trans (lintegral_congr_ae ((ae_of_ae_map (hn n).aemeasurable (hκC n)).mono
      fun I h => congrArg (fun μ => ∫⁻ c, f (I n, c) ∂μ) h))
  have hPA' : ∀ n (g : (ℕ → AnnularCut) × Code → ℝ≥0∞), Measurable g →
      ∫⁻ x, g (fun k => x.1 (n + k), x.2 n) ∂P =
        ∫⁻ I, ∫⁻ c, g (fun k => I (n + k), c) ∂((I n).gaussian p).map (code (I n).window) ∂Q :=
    fun n g hg => (hPA n g hg).trans (lintegral_congr_ae ((ae_of_ae_map (hn n).aemeasurable (hκC n)).mono
      fun I h => congrArg (fun μ => ∫⁻ c, g (fun k => I (n + k), c) ∂μ) h))
  set S : Set (AnnularCut × Code) := {z | GoodF M z.1 z.2} with hSd
  have hS : MeasurableSet S := measurableSet_goodF M
  have hind : Measurable (Sᶜ.indicator (1 : AnnularCut × Code → ℝ≥0∞)) := measurable_one.indicator hS.compl
  have hGoodF : ∀ n, ∀ᵐ x ∂P, GoodF M (x.1 n) (x.2 n) := by
    intro n
    have h0 : ∫⁻ x, Sᶜ.indicator (1 : AnnularCut × Code → ℝ≥0∞) (x.1 n, x.2 n) ∂P = 0 := by
      refine (hP2' n _ hind).trans ?_
      refine (lintegral_congr_ae ?_).trans lintegral_zero
      filter_upwards [hae] with I hI'
      have hout : (I n).outer = M := (hI'.1 n).2.2.1
      have e : ∀ h, Sᶜ.indicator (1 : AnnularCut × Code → ℝ≥0∞) (I n, code (I n).window h) = 0 := fun h => by
        have hmem : (I n, code (I n).window h) ∈ S := goodF_code hout h
        exact Set.indicator_of_notMem (Set.notMem_compl_iff.2 hmem) _
      calc _ = ∫⁻ h, Sᶜ.indicator (1 : AnnularCut × Code → ℝ≥0∞) (I n, code (I n).window h) ∂(I n).gaussian p :=
            lintegral_map (f := fun c : Code => Sᶜ.indicator (1 : AnnularCut × Code → ℝ≥0∞) (I n, c))
              (g := code (I n).window)
              (Measurable.comp (g := Sᶜ.indicator (1 : AnnularCut × Code → ℝ≥0∞))
                (f := fun c : Code => ((I n, c) : AnnularCut × Code)) hind measurable_prodMk_left)
              (measurable_code _)
        _ = ∫⁻ _, 0 ∂(I n).gaussian p := lintegral_congr e
        _ = 0 := lintegral_zero
    have hpm : Measurable fun x : (ℕ → AnnularCut) × (ℕ → Code) => (x.1 n, x.2 n) :=
      ((measurable_pi_apply n).comp measurable_fst).prodMk ((measurable_pi_apply n).comp measurable_snd)
    have h2 := (lintegral_eq_zero_iff (hind.comp hpm)).1 h0
    filter_upwards [h2] with x hx
    by_contra hne
    have hmem : (x.1 n, x.2 n) ∈ Sᶜ := hne
    have hx' : Sᶜ.indicator (1 : AnnularCut × Code → ℝ≥0∞) (x.1 n, x.2 n) = 0 := hx
    rw [Set.indicator_of_mem hmem] at hx'
    simp at hx'
  have hsw2 : Measurable fun z : AnnularCut × (Code × AnnularCut) => (z.2.2, z.2.1) :=
    (measurable_snd.comp measurable_snd).prodMk (measurable_fst.comp measurable_snd)
  refine ⟨P, hP1, hP2', ?_, hPA', fun n => kmap (Γ n) _ hsw2, fun n => inferInstance, fun n => ?_,
    fun n F hF => ?_⟩
  · filter_upwards [hP3, ae_all_iff.2 hGoodF] with x h1 h2 n
    exact ⟨h1 n, h2 n⟩
  · filter_upwards [hI n] with I hI'
    obtain ⟨hg, -, hs', -, hΓI, -⟩ := hI'
    have hsw : Measurable fun z : Code × AnnularCut => (z.2, z.1) := measurable_snd.prodMk measurable_fst
    refine ⟨((hN p (I (n + 1)) hp hg.1 hg.2.1 hg.2.2).2.2.2.2.2.2.2 (s n) hs').1.1, ?_⟩
    rw [kmap_apply, hΓI]
    exact AEMeasurable.map_map_of_aemeasurable hsw.aemeasurable (aemeasurable_pair p hp hN hg hs')
  · exact (hPB n F hF).trans (lintegral_congr fun I => (lintegral_kmap (Γ n) _ hsw2 (I (n + 1))
      (fun z => F (fun k => I (n + 1 + k), z)) (hF.comp measurable_prodMk_left)).symm)

/-! ### Gluing the chain of codes -/

theorem mask_of_sub {V : Window} {c : Code} {j : Index} (h : (block j.1 : Set ℂ) ⊆ V) : mask V c j = c j :=
  if_pos h

theorem mask_of_not_sub {V : Window} {c : Code} {j : Index} (h : ¬ (block j.1 : Set ℂ) ⊆ V) : mask V c j = 0 :=
  if_neg h

theorem maskF_of_fit {M : OuterObservation} {J : AnnularCut} {c : Code} {j : Index} (h : J ∈ Fit M j.1) :
    maskF M J c j = c j :=
  if_pos h

theorem maskF_of_not_fit {M : OuterObservation} {J : AnnularCut} {c : Code} {j : Index} (h : J ∉ Fit M j.1) :
    maskF M J c j = 0 :=
  if_neg h

/-- Masking by a smaller window after a larger one is masking by the smaller window. -/
theorem mask_mask {V W : Window} (h : V ≤ W) (c : Code) : mask V (mask W c) = mask V c := by
  funext j
  by_cases hj : (block j.1 : Set ℂ) ⊆ V
  · have hjW : (block j.1 : Set ℂ) ⊆ W := hj.trans (SetLike.coe_subset_coe.2 h)
    rw [mask_of_sub hj, mask_of_sub hj, mask_of_sub hjW]
  · rw [mask_of_not_sub hj, mask_of_not_sub hj]

/-- If the part of a code on a window is the code of a field, so is its part on a smaller window. -/
theorem range_mask_mono {V W : Window} (h : V ≤ W) {c : Code} (hc : mask W c ∈ range (code W)) :
    mask V c ∈ range (code V) := by
  obtain ⟨g, hg⟩ := hc
  exact ⟨restrictField V g, by rw [code_restrict h, hg, mask_mask h]⟩

/-- A code that vanishes on the blocks outside a window, and whose part on each block inside the window is the code
of a field, is the code of a field on the window: the fields on the blocks are consistent and glue. -/
theorem range_of_blocks (U : Window) (c : Code) (h0 : ∀ j : Index, ¬ (block j.1 : Set ℂ) ⊆ U → c j = 0)
    (hb : ∀ l : List Disc, (block l : Set ℂ) ⊆ U → mask (bwin l) c ∈ range (code (bwin l))) :
    c ∈ range (code U) := by
  have hr : ∀ n, mask (N2_3.oWin (N2_3.sn U n)) c ∈ range (code (N2_3.oWin (N2_3.sn U n))) := by
    intro n
    obtain ⟨l, hl1, hl2⟩ := exists_block U.isOpen (N2_3.isCompact_kSet (N2_3.sn U n)) (N2_3.kSet_sn_subset U n)
    refine range_mask_mono (W := bwin l) ?_ (hb l hl2)
    intro z hz
    exact interior_maximal ((N2_3.oSet_subset_kSet _).trans hl1) (N2_3.isOpen_oSet _) hz
  let r : N2_3.Pieces := fun t => decode (N2_3.oWin t) (mask (N2_3.oWin t) c)
  have hcode : ∀ n, code (N2_3.oWin (N2_3.sn U n)) (r (N2_3.sn U n)) = mask (N2_3.oWin (N2_3.sn U n)) c := by
    intro n
    obtain ⟨g, hg⟩ := hr n
    show code _ (decode _ (mask _ c)) = _
    rw [← hg, decode_code]
  have hc : N2_3.Cons U r := by
    intro n
    have hle : N2_3.oWin (N2_3.sn U n) ≤ N2_3.oWin (N2_3.sn U (n + 1)) :=
      N2_3.oSet_mono (N2_3.sn_mono U (Nat.le_succ n))
    apply injective_code
    rw [code_restrict hle, hcode (n + 1), hcode n, mask_mask hle]
  refine ⟨N2_3.glue U r, ?_⟩
  funext j
  by_cases hj : (block j.1 : Set ℂ) ⊆ U
  · obtain ⟨n, hn⟩ := N2_3.exists_sn (block j.1).isCompact hj
    have hjn : (block j.1 : Set ℂ) ⊆ N2_3.oWin (N2_3.sn U n) := hn
    have e := congrFun (hcode n) j
    simp only [code, mask, dif_pos hjn, if_pos hjn] at e
    have hs : tsupport ⇑(TestFunction.ofSupportedIn hj (seq j.1 j.2)) ⊆ N2_3.oSet (N2_3.sn U n) :=
      (seq j.1 j.2).tsupport_subset.trans hn
    simp only [code, dif_pos hj]
    rw [N2_3.glue_apply hc (TestFunction.ofSupportedIn hj (seq j.1 j.2)) hs, asTest_supp hjn hj (seq j.1 j.2)]
    exact e
  · simp only [code, dif_neg hj]
    exact (h0 j hj).symm

/-- Along a chain, the windows of the cuts increase. -/
theorem chain_window_le {M : OuterObservation} {s : ℕ → ℝ} {I : ℕ → AnnularCut} (hC : ChainAE M s I)
    {m n : ℕ} (h : m ≤ n) : (I m).window ≤ (I n).window := by
  rcases h.lt_or_eq with h | rfl
  · exact window_mono (((hC.1 m).2.2.1).trans ((hC.1 n).2.2.1).symm) (hC.2.2 m n h).1
  · exact le_rfl

theorem chain_fit {M : OuterObservation} {s : ℕ → ℝ} {I : ℕ → AnnularCut} (hC : ChainAE M s I) {l : List Disc}
    {m n : ℕ} (h : m ≤ n) (hm : I m ∈ Fit M l) : I n ∈ Fit M l :=
  (fit_iff (hC.1 n).2.2.1 l).2 fun z hz =>
    SetLike.coe_subset_coe.2 (chain_window_le hC h) (((fit_iff (hC.1 m).2.2.1 l).1 hm) hz)

/-- Once a block fits, the codes along the chain keep their value on it. -/
theorem chain_code_stable {M : OuterObservation} {s : ℕ → ℝ} {x : (ℕ → AnnularCut) × (ℕ → Code)}
    (hC : ChainAE M s x.1) (h3 : ∀ n, x.2 n = maskF M (x.1 n) (x.2 (n+1))) {j : Index} {n : ℕ}
    (hn : x.1 n ∈ Fit M j.1) (k : ℕ) : x.2 (n + k) j = x.2 n j := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hf : x.1 (n + k) ∈ Fit M j.1 := chain_fit hC (Nat.le_add_right n k) hn
    have e : x.2 (n + k) j = x.2 (n + k + 1) j := (congrFun (h3 (n + k)) j).trans (maskF_of_fit hf)
    show x.2 (n + k + 1) j = x.2 n j
    rw [← e]
    exact ih

/-- A compact set of blocks inside the punctured domain fits in some cut of the chain. -/
theorem exists_fit_of_subset {M : OuterObservation} {s : ℕ → ℝ} {I : ℕ → AnnularCut} (hC : ChainAE M s I)
    {l : List Disc} (hl : (block l : Set ℂ) ⊆ Uinf M) : ∃ n, I n ∈ Fit M l := by
  have e1 : ((Uinf M : Window) : Set ℂ) = interior (pt ⁻¹' (M.region \ {pt 0})) := rfl
  have e2 : ∀ n, ((I n).window : Set ℂ) = pt ⁻¹' (I n).region := fun n => (isOpen_region (I n)).interior_eq
  have hU : ((Uinf M : Window) : Set ℂ) = ⋃ n, ((I n).window : Set ℂ) := by
    rw [e1, ← hC.2.1, preimage_iUnion, (isOpen_iUnion fun n => isOpen_region (I n)).interior_eq]
    exact iUnion_congr fun n => (e2 n).symm
  obtain ⟨n, hn⟩ := (block l).isCompact.elim_directed_cover (fun n => ((I n).window : Set ℂ))
    (fun n => (I n).window.isOpen) (hl.trans hU.subset)
    (fun m n => ⟨max m n, SetLike.coe_subset_coe.2 (chain_window_le hC (le_max_left m n)),
      SetLike.coe_subset_coe.2 (chain_window_le hC (le_max_right m n))⟩)
  exact ⟨n, (fit_iff (hC.1 n).2.2.1 l).2 hn⟩

/-- The first cut of the chain into which the blocks fit, or any cut if there is none. -/
def hit (M : OuterObservation) (l : List Disc) (n : ℕ) (I : ℕ → AnnularCut) : Prop :=
  I n ∈ Fit M l ∨ ∀ m, I m ∉ Fit M l

theorem exists_hit (M : OuterObservation) (l : List Disc) (I : ℕ → AnnularCut) : ∃ n, hit M l n I := by
  by_cases h : ∃ m, I m ∈ Fit M l
  · obtain ⟨m, hm⟩ := h
    exact ⟨m, Or.inl hm⟩
  · exact ⟨0, Or.inr fun m hm => h ⟨m, hm⟩⟩

/-- The code on the whole punctured domain, read from the first cut of the chain into which each block fits. -/
noncomputable def tot (M : OuterObservation) (x : (ℕ → AnnularCut) × (ℕ → Code)) : Code := fun j =>
  x.2 (Nat.find (exists_hit M j.1 x.1)) j

theorem measurable_tot (M : OuterObservation) : Measurable (tot M) := by
  refine measurable_pi_iff.2 fun j => ?_
  have hF : ∀ m, Measurable fun x : (ℕ → AnnularCut) × (ℕ → Code) => x.1 m ∈ Fit M j.1 := fun m =>
    measurableSet_setOfPred.1 (((measurable_pi_apply m).comp measurable_fst) (measurableSet_fit M j.1))
  exact Measurable.find (f := fun n (x : (ℕ → AnnularCut) × (ℕ → Code)) => x.2 n j)
    (p := fun n x => hit M j.1 n x.1)
    (fun n => (measurable_pi_apply j).comp ((measurable_pi_apply n).comp measurable_snd))
    (fun n => measurableSet_setOfPred.2 ((hF n).or (Measurable.forall fun m => (hF m).not)))
    (fun x => exists_hit M j.1 x.1)

theorem tot_eq {M : OuterObservation} {s : ℕ → ℝ} {x : (ℕ → AnnularCut) × (ℕ → Code)} (hC : ChainAE M s x.1)
    (h3 : ∀ n, x.2 n = maskF M (x.1 n) (x.2 (n+1))) {j : Index} {n : ℕ} (hn : x.1 n ∈ Fit M j.1) :
    tot M x j = x.2 n j := by
  have hN : x.1 (Nat.find (exists_hit M j.1 x.1)) ∈ Fit M j.1 ∨ ∀ m, x.1 m ∉ Fit M j.1 :=
    Nat.find_spec (exists_hit M j.1 x.1)
  have hle : Nat.find (exists_hit M j.1 x.1) ≤ n := Nat.find_min' _ (Or.inl hn)
  have hfit : x.1 (Nat.find (exists_hit M j.1 x.1)) ∈ Fit M j.1 := by
    rcases hN with h | h
    · exact h
    · exact absurd hn (h n)
  show x.2 (Nat.find (exists_hit M j.1 x.1)) j = x.2 n j
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
  rw [hk, chain_code_stable hC h3 hfit k]

theorem maskF_tot {M : OuterObservation} {s : ℕ → ℝ} {x : (ℕ → AnnularCut) × (ℕ → Code)} (hC : ChainAE M s x.1)
    (h3 : ∀ n, x.2 n = maskF M (x.1 n) (x.2 (n+1))) (h3' : ∀ n, GoodF M (x.1 n) (x.2 n)) (n : ℕ) :
    maskF M (x.1 n) (tot M x) = x.2 n := by
  funext j
  by_cases hn : x.1 n ∈ Fit M j.1
  · rw [maskF_of_fit hn, tot_eq hC h3 hn]
  · rw [maskF_of_not_fit hn, (h3' n).1 j hn]

/-- Along a chain of consistent good codes, the code read from the chain is the code of a field on the punctured
domain. -/
theorem tot_mem_range {M : OuterObservation} {s : ℕ → ℝ} {x : (ℕ → AnnularCut) × (ℕ → Code)}
    (hC : ChainAE M s x.1) (h3 : ∀ n, x.2 n = maskF M (x.1 n) (x.2 (n+1)))
    (h3' : ∀ n, GoodF M (x.1 n) (x.2 n)) : tot M x ∈ range (code (Uinf M)) := by
  refine range_of_blocks (Uinf M) (tot M x) (fun j hj => ?_) (fun l hl => ?_)
  · have hno : ∀ n, x.1 n ∉ Fit M j.1 := fun n hn => hj fun z hz =>
      window_le ((subset_iUnion (fun k => (x.1 k).region) n).trans hC.2.1.subset)
        (((fit_iff (hC.1 n).2.2.1 j.1).1 hn) hz)
    show x.2 (Nat.find (exists_hit M j.1 x.1)) j = 0
    exact (h3' _).1 j (hno _)
  · obtain ⟨n, hn⟩ := exists_fit_of_subset hC hl
    have e : mask (bwin l) (tot M x) = mask (bwin l) (x.2 n) := by
      funext j
      by_cases hj : (block j.1 : Set ℂ) ⊆ bwin l
      · have hfj : x.1 n ∈ Fit M j.1 := (fit_iff (hC.1 n).2.2.1 j.1).2 fun z hz =>
          (fit_iff (hC.1 n).2.2.1 l).1 hn (interior_subset (s := (block l : Set ℂ)) (hj hz))
        rw [mask_of_sub hj, mask_of_sub hj, tot_eq hC h3 hfj]
      · rw [mask_of_not_sub hj, mask_of_not_sub hj]
    rw [e]
    exact (h3' n).2 l hn

/-- The code of the field read on the window of a cut. -/
noncomputable def readCode (M : OuterObservation) (z : AnnularCut × markedHistory M) : Code :=
  maskF M z.1 (code (Uinf M) z.2.2)

theorem measurable_readCode (M : OuterObservation) : Measurable (readCode M) := by
  have h2 : Measurable fun z : AnnularCut × markedHistory M => z.2.2 := measurable_snd.comp measurable_snd
  have hc : Measurable fun z : AnnularCut × markedHistory M => code (Uinf M) z.2.2 :=
    Measurable.comp (g := code (Uinf M)) (f := fun z : AnnularCut × markedHistory M => z.2.2)
      (measurable_code (Uinf M)) h2
  have hp : Measurable fun z : AnnularCut × markedHistory M => (z.1, code (Uinf M) z.2.2) :=
    measurable_fst.prodMk hc
  exact Measurable.comp (g := fun z : AnnularCut × Code => maskF M z.1 z.2)
    (f := fun z : AnnularCut × markedHistory M => (z.1, code (Uinf M) z.2.2)) (measurable_maskF M) hp

/-- The chain of codes glues to one field on the punctured domain, whose codes on the windows of the cuts are the
codes of the chain. -/
theorem exists_field2 (M : OuterObservation) (s : ℕ → ℝ) (Q : Measure (ℕ → AnnularCut))
    (hae : ∀ᵐ I ∂Q, ChainAE M s I) (P : Measure ((ℕ → AnnularCut) × (ℕ → Code))) (hP1 : P.map Prod.fst = Q)
    (hP3 : ∀ᵐ x ∂P, ∀ n, x.2 n = maskF M (x.1 n) (x.2 (n+1)) ∧ GoodF M (x.1 n) (x.2 n)) :
    ∃ R : Measure (markedHistory M), R.map Prod.fst = Q ∧
      ∀ f : (ℕ → AnnularCut) × (ℕ → Code) → ℝ≥0∞, Measurable f →
        ∫⁻ y, f (y.1, fun n => maskF M (y.1 n) (code (Uinf M) y.2)) ∂R = ∫⁻ x, f x ∂P := by
  have hae' : ∀ᵐ x ∂P, ChainAE M s x.1 := by
    rw [← hP1] at hae
    exact ae_of_ae_map measurable_fst.aemeasurable hae
  have hkey : ∀ᵐ x ∂P, ∀ n, maskF M (x.1 n) (code (Uinf M) (decode (Uinf M) (tot M x))) = x.2 n := by
    filter_upwards [hae', hP3] with x hC hx n
    have h3 : ∀ n, x.2 n = maskF M (x.1 n) (x.2 (n+1)) := fun n => (hx n).1
    have h3' : ∀ n, GoodF M (x.1 n) (x.2 n) := fun n => (hx n).2
    obtain ⟨g, hg⟩ := tot_mem_range hC h3 h3'
    rw [← hg, decode_code, hg]
    exact maskF_tot hC h3 h3' n
  have hΦ : Measurable fun x : (ℕ → AnnularCut) × (ℕ → Code) =>
      ((x.1, decode (Uinf M) (tot M x)) : markedHistory M) :=
    measurable_fst.prodMk ((measurable_decode _).comp (measurable_tot M))
  have hrc : Measurable fun y : markedHistory M =>
      ((y.1, fun n => maskF M (y.1 n) (code (Uinf M) y.2)) : (ℕ → AnnularCut) × (ℕ → Code)) := by
    have hc : Measurable fun y : markedHistory M => code (Uinf M) y.2 :=
      Measurable.comp (g := code (Uinf M)) (f := fun y : markedHistory M => y.2) (measurable_code _)
        measurable_snd
    have hrcn : ∀ n, Measurable fun y : markedHistory M => maskF M (y.1 n) (code (Uinf M) y.2) := fun n =>
      Measurable.comp (g := fun z : AnnularCut × Code => maskF M z.1 z.2)
        (f := fun y : markedHistory M => ((y.1 n, code (Uinf M) y.2) : AnnularCut × Code))
        (measurable_maskF M) (((measurable_pi_apply n).comp measurable_fst).prodMk hc)
    have hpi : Measurable fun y : markedHistory M => fun n => maskF M (y.1 n) (code (Uinf M) y.2) :=
      measurable_pi_iff.2 hrcn
    exact measurable_fst.prodMk hpi
  refine ⟨P.map fun x => ((x.1, decode (Uinf M) (tot M x)) : markedHistory M), ?_, fun f hf => ?_⟩
  · rw [Measure.map_map measurable_fst hΦ]
    exact hP1
  · have hg : Measurable fun y : markedHistory M => f (y.1, fun n => maskF M (y.1 n) (code (Uinf M) y.2)) :=
      hf.comp hrc
    refine (lintegral_map hg hΦ).trans (lintegral_congr_ae ?_)
    filter_upwards [hkey] with x hx
    have e : (fun n => maskF M (x.1 n) (code (Uinf M) (decode (Uinf M) (tot M x)))) = x.2 := funext hx
    show f (x.1, fun n => maskF M (x.1 n) (code (Uinf M) (decode (Uinf M) (tot M x)))) = f x
    rw [e]

/-- If the code read on the window of a cut has the code law of the cut, then the field restricted to the window
has the law of the cut. -/
theorem hasLawOn_restrict (p : PairParameters) (M : OuterObservation) {J : AnnularCut} (hJ : J.outer = M)
    (hJw : J.window ≤ Uinf M) (ν : Measure (markedHistory M))
    (hν : ν.map (fun x => readCode M (J, x)) = (J.gaussian p).map (code J.window)) :
    HasLawOn ν (fun x : markedHistory M => restrictField J.window x.2) (J.gaussian p) := by
  have hΦJ : Measurable fun x : markedHistory M => readCode M (J, x) :=
    (measurable_readCode M).comp measurable_prodMk_left
  have e : (fun x : markedHistory M => restrictField J.window x.2) =
      decode J.window ∘ fun x => readCode M (J, x) := by
    funext x
    show restrictField J.window x.2 = decode J.window (maskF M J (code (Uinf M) x.2))
    rw [maskF_eq hJ, ← code_restrict hJw, decode_code]
  refine ⟨?_, ?_⟩
  · rw [e]; exact ((measurable_decode _).comp hΦJ).aemeasurable
  · rw [e, ← Measure.map_map (measurable_decode _) hΦJ, hν, map_decode]

/-- If the law of the `n`-th cut is σ-finite, so is the law of the tail of cuts from it on. -/
theorem sigmaFinite_tail (Q : Measure (ℕ → AnnularCut)) (n : ℕ) (h : SigmaFinite (Q.map fun I => I n)) :
    SigmaFinite (Q.map fun I => fun k => I (n + k)) := by
  have htl : Measurable fun I : ℕ → AnnularCut => fun k => I (n + k) :=
    measurable_pi_iff.2 fun k => measurable_pi_apply (n + k)
  refine SigmaFinite.of_map _ (measurable_pi_apply 0).aemeasurable ?_
  rw [Measure.map_map (measurable_pi_apply 0) htl]
  exact h

/-- The history disintegrates along its tail of cuts from the `m`-th on. -/
theorem disint_tail (M : OuterObservation) (R : Measure (markedHistory M)) (m : ℕ)
    [SigmaFinite (R.map fun x : markedHistory M => fun k => x.1 (m + k))] :
    ∃ K : Kernel (ℕ → AnnularCut) (markedHistory M), IsMarkovKernel K ∧
      ∀ G : (ℕ → AnnularCut) × markedHistory M → ℝ≥0∞, Measurable G →
        ∫⁻ ω, G (fun k => ω.1 (m + k), ω) ∂R =
          ∫⁻ T, ∫⁻ ω, G (T, ω) ∂K T ∂(R.map fun x : markedHistory M => fun k => x.1 (m + k)) := by
  have hstC : StandardBorelSpace AnnularCut := cut_standard
  have hstF : StandardBorelSpace (Fld (Uinf M)) := LQGMetric.standardBorelSpace_distOn _
  have hneC : Nonempty AnnularCut := ⟨AnnularCut.mk M M.paths.1 0 0 0 0⟩
  have hneF : Nonempty (Fld (Uinf M)) := ⟨0⟩
  exact exists_disint R (fun x : markedHistory M => fun k => x.1 (m + k))
    (measurable_pi_iff.2 fun k => (measurable_pi_apply (m + k)).comp measurable_fst)

/-- If a cut and the code read on the window of a cut `J` have the joint law of a growth of a field and its code,
then the cut and the field restricted to the window of `J` have the joint law of that growth and the field. -/
theorem hasLawOn_pair (M : OuterObservation) {J : AnnularCut} (hJ : J.outer = M) (hJw : J.window ≤ Uinf M)
    (n : ℕ) (ν : Measure (markedHistory M)) (μ : Measure (Fld J.window)) (Gr : Fld J.window → AnnularCut)
    (hGr : AEMeasurable Gr μ)
    (hν : ν.map (fun x : markedHistory M => (x.1 n, readCode M (J, x))) =
      μ.map (fun h => (Gr h, code J.window h))) :
    HasLawOn (ν.map fun x : markedHistory M => (x.1 n, x.2))
      (fun y : AnnularCut × Fld (Uinf M) => (y.1, restrictField J.window y.2)) (μ.map fun h => (Gr h, h)) := by
  have hd : Measurable fun z : AnnularCut × Code => (z.1, decode J.window z.2) :=
    measurable_fst.prodMk ((measurable_decode _).comp measurable_snd)
  have hΦ : Measurable fun x : markedHistory M => (x.1 n, readCode M (J, x)) :=
    ((measurable_pi_apply n).comp measurable_fst).prodMk ((measurable_readCode M).comp measurable_prodMk_left)
  have hp : Measurable fun x : markedHistory M => (x.1 n, x.2) :=
    ((measurable_pi_apply n).comp measurable_fst).prodMk measurable_snd
  have er : (fun y : AnnularCut × Fld (Uinf M) => (y.1, restrictField J.window y.2)) =
      fun y => (y.1, decode J.window (maskF M J (code (Uinf M) y.2))) := by
    funext y
    rw [maskF_eq hJ, ← code_restrict hJw, decode_code]
  have hc : Measurable fun y : AnnularCut × Fld (Uinf M) => code (Uinf M) y.2 :=
    Measurable.comp (g := code (Uinf M)) (f := fun y : AnnularCut × Fld (Uinf M) => y.2)
      (measurable_code _) measurable_snd
  have hmk : Measurable fun y : AnnularCut × Fld (Uinf M) => maskF M J (code (Uinf M) y.2) :=
    Measurable.comp (g := fun z : AnnularCut × Code => maskF M z.1 z.2)
      (f := fun y : AnnularCut × Fld (Uinf M) => ((J, code (Uinf M) y.2) : AnnularCut × Code))
      (measurable_maskF M) (measurable_const.prodMk hc)
  have hm : Measurable fun y : AnnularCut × Fld (Uinf M) => (y.1, decode J.window (maskF M J (code (Uinf M) y.2))) :=
    measurable_fst.prodMk ((measurable_decode _).comp hmk)
  have e : (fun y : AnnularCut × Fld (Uinf M) => (y.1, decode J.window (maskF M J (code (Uinf M) y.2)))) ∘
      (fun x : markedHistory M => (x.1 n, x.2)) =
      (fun z : AnnularCut × Code => (z.1, decode J.window z.2)) ∘
        fun x : markedHistory M => (x.1 n, readCode M (J, x)) := rfl
  have e2 : (fun z : AnnularCut × Code => (z.1, decode J.window z.2)) ∘
      (fun h : Fld J.window => (Gr h, code J.window h)) = fun h => (Gr h, h) := by
    funext h
    show (Gr h, decode J.window (code J.window h)) = (Gr h, h)
    rw [decode_code]
  refine ⟨?_, ?_⟩
  · rw [er]; exact hm.aemeasurable
  · rw [er, Measure.map_map hm hp, e, ← Measure.map_map hd hΦ, hν,
      AEMeasurable.map_map_of_aemeasurable hd.aemeasurable (hGr.prodMk (measurable_code _).aemeasurable), e2]

/-- If the code of the field on the window of the `n`-th cut has, jointly with the tail of cuts from the `n`-th on,
the law of the tail times the code law of its first cut, then the field restricted to that window has the law of
the cut given the whole tail. -/
theorem conditional_tail (p : PairParameters) (hLaw : LawCode p) (M : OuterObservation) (hm : M.matched p)
    (s : ℕ → ℝ) (Q : Measure (ℕ → AnnularCut)) [SigmaFinite Q] (n : ℕ)
    (hQn : SigmaFinite (Q.map fun I => I n)) (hae : ∀ᵐ I ∂Q, ChainAE M s I) (R : Measure (markedHistory M))
    (hR1 : R.map Prod.fst = Q)
    (hR : ∀ g : (ℕ → AnnularCut) × Code → ℝ≥0∞, Measurable g →
      ∫⁻ x, g (fun k => x.1 (n + k), maskF M (x.1 n) (code (Uinf M) x.2)) ∂R =
        ∫⁻ I, ∫⁻ c, g (fun k => I (n + k), c) ∂((I n).gaussian p).map (code (I n).window) ∂Q) :
    Conditional R (fun x : markedHistory M => fun k => x.1 (n + k)) id
      (fun T P => HasLawOn P (fun x : markedHistory M => restrictField (T 0).window x.2) ((T 0).gaussian p)) := by
  have hstC : StandardBorelSpace AnnularCut := cut_standard
  have hn : Measurable fun I : ℕ → AnnularCut => I n := measurable_pi_apply n
  have htl : Measurable fun I : ℕ → AnnularCut => fun k => I (n + k) :=
    measurable_pi_iff.2 fun k => measurable_pi_apply (n + k)
  have hF : Measurable fun x : markedHistory M => fun k => x.1 (n + k) := htl.comp measurable_fst
  have hmapF : R.map (fun x : markedHistory M => fun k => x.1 (n + k)) = Q.map fun I => fun k => I (n + k) := by
    rw [← hR1, Measure.map_map htl measurable_fst]; rfl
  have hQt : SigmaFinite (Q.map fun I => fun k => I (n + k)) := sigmaFinite_tail Q n hQn
  have : SigmaFinite (R.map fun x : markedHistory M => fun k => x.1 (n + k)) := by rw [hmapF]; exact hQt
  obtain ⟨K, hK, hKR⟩ := disint_tail M R n
  have hgood := good_of_chain p M hm s Q hae n
  obtain ⟨κ, hκ, hκe⟩ := exists_codeKernel p hLaw _ (hgood.mono fun J hJ => hJ.1)
  have hκQ : ∀ᵐ I ∂Q, κ (I n) = ((I n).gaussian p).map (code (I n).window) :=
    ae_of_ae_map hn.aemeasurable hκe
  have hΨ : Measurable fun z : (ℕ → AnnularCut) × markedHistory M => readCode M (z.1 0, z.2) :=
    (measurable_readCode M).comp (((measurable_pi_apply 0).comp measurable_fst).prodMk measurable_snd)
  have hfin : ∀ᵐ T ∂(Q.map fun I => fun k => I (n + k)),
      kmap K (fun z : (ℕ → AnnularCut) × markedHistory M => readCode M (z.1 0, z.2)) hΨ T =
        κ.comap (fun T : ℕ → AnnularCut => T 0) (measurable_pi_apply 0) T := by
    refine ae_eq_of_lintegral _ _ _ fun G hG => ?_
    have hG1 : Measurable fun z : (ℕ → AnnularCut) × markedHistory M => G (z.1, readCode M (z.1 0, z.2)) :=
      hG.comp (measurable_fst.prodMk hΨ)
    have hG2 : Measurable fun T : ℕ → AnnularCut => ∫⁻ c, G (T, c) ∂κ (T 0) :=
      Measurable.lintegral_kernel_prod_right'
        (κ := κ.comap (fun T : ℕ → AnnularCut => T 0) (measurable_pi_apply 0)) hG
    have h1 := hKR _ hG1
    rw [hmapF] at h1
    calc ∫⁻ T, ∫⁻ c, G (T, c) ∂kmap K _ hΨ T ∂(Q.map fun I => fun k => I (n + k))
        = ∫⁻ T, ∫⁻ ω, G (T, readCode M (T 0, ω)) ∂K T ∂(Q.map fun I => fun k => I (n + k)) :=
          lintegral_congr fun T => lintegral_kmap K _ hΨ T (fun c => G (T, c)) (hG.comp measurable_prodMk_left)
      _ = ∫⁻ x, G (fun k => x.1 (n + k), maskF M (x.1 n) (code (Uinf M) x.2)) ∂R := h1.symm
      _ = ∫⁻ I, ∫⁻ c, G (fun k => I (n + k), c) ∂((I n).gaussian p).map (code (I n).window) ∂Q := hR G hG
      _ = ∫⁻ I, ∫⁻ c, G (fun k => I (n + k), c) ∂κ (I n) ∂Q := by
          refine lintegral_congr_ae ?_
          filter_upwards [hκQ] with I hI
          rw [hI]
      _ = ∫⁻ T, ∫⁻ c, G (T, c) ∂κ.comap (fun T : ℕ → AnnularCut => T 0) (measurable_pi_apply 0) T
            ∂(Q.map fun I => fun k => I (n + k)) := (lintegral_map hG2 htl).symm
  refine ⟨⇑K, given_of_disint R _ hF K hKR, ?_⟩
  rw [hmapF]
  have hT : ∀ᵐ T ∂(Q.map fun I => fun k => I (n + k)), (T 0).outer = M ∧ (T 0).window ≤ Uinf M ∧
      κ (T 0) = ((T 0).gaussian p).map (code (T 0).window) := by
    refine ae_map_of_ae Q htl ?_
    filter_upwards [ae_of_ae_map hn.aemeasurable hgood, hκQ] with I h1 h2
    exact ⟨h1.2.1, h1.2.2, h2⟩
  filter_upwards [hT, hfin] with T hT' hTK
  exact hasLawOn_restrict p M hT'.1 hT'.2.1 (K T)
    ((kmap_apply K _ hΨ T).symm.trans (hTK.trans hT'.2.2))

/-- If the cut `n` and the code of the field on the window of the cut `n + 1` have, jointly with the tail of cuts
from the `n + 1`-th on, the law of the tail times the joint law of the growth and the code of its first cut, then
the cut `n` and the field have, given the tail, the joint law of the growth of a field and that field. -/
theorem tail_coupled (p : PairParameters) (M : OuterObservation) (hm : M.matched p) (s : ℕ → ℝ)
    (Q : Measure (ℕ → AnnularCut)) [SigmaFinite Q] (n : ℕ) (hQn : SigmaFinite (Q.map fun I => I (n + 1)))
    (hae : ∀ᵐ I ∂Q, ChainAE M s I) (R : Measure (markedHistory M)) (hR1 : R.map Prod.fst = Q)
    (Γ : Kernel AnnularCut (AnnularCut × Code)) [IsMarkovKernel Γ]
    (hΓ : ∀ᵐ I ∂Q, AEMeasurable ((I (n + 1)).unselectedGrowth p (s n)) ((I (n + 1)).gaussian p) ∧
      Γ (I (n + 1)) = ((I (n + 1)).gaussian p).map
        (fun h => ((I (n + 1)).unselectedGrowth p (s n) h, code (I (n + 1)).window h)))
    (hR : ∀ F : (ℕ → AnnularCut) × (AnnularCut × Code) → ℝ≥0∞, Measurable F →
      ∫⁻ x, F (fun k => x.1 (n + 1 + k), (x.1 n, maskF M (x.1 (n + 1)) (code (Uinf M) x.2))) ∂R =
        ∫⁻ I, ∫⁻ z, F (fun k => I (n + 1 + k), z) ∂Γ (I (n + 1)) ∂Q) :
    Conditional R (fun x : markedHistory M => fun k => x.1 (n + 1 + k)) (fun x => (x.1 n, x.2))
      (fun T P => HasLawOn P (fun y : AnnularCut × Fld (Uinf M) => (y.1, restrictField (T 0).window y.2))
        (((T 0).gaussian p).map (fun h => ((T 0).unselectedGrowth p (s n) h, h)))) := by
  have hstC : StandardBorelSpace AnnularCut := cut_standard
  have hn : Measurable fun I : ℕ → AnnularCut => I (n + 1) := measurable_pi_apply (n + 1)
  have htl : Measurable fun I : ℕ → AnnularCut => fun k => I (n + 1 + k) :=
    measurable_pi_iff.2 fun k => measurable_pi_apply (n + 1 + k)
  have hF : Measurable fun x : markedHistory M => fun k => x.1 (n + 1 + k) := htl.comp measurable_fst
  have hGm : Measurable fun x : markedHistory M => (x.1 n, x.2) :=
    ((measurable_pi_apply n).comp measurable_fst).prodMk measurable_snd
  have hmapF : R.map (fun x : markedHistory M => fun k => x.1 (n + 1 + k)) =
      Q.map fun I => fun k => I (n + 1 + k) := by
    rw [← hR1, Measure.map_map htl measurable_fst]; rfl
  have hQt : SigmaFinite (Q.map fun I => fun k => I (n + 1 + k)) := sigmaFinite_tail Q (n + 1) hQn
  have : SigmaFinite (R.map fun x : markedHistory M => fun k => x.1 (n + 1 + k)) := by rw [hmapF]; exact hQt
  obtain ⟨K, hK, hKR⟩ := disint_tail M R (n + 1)
  have hΨ : Measurable fun z : (ℕ → AnnularCut) × markedHistory M => (z.2.1 n, readCode M (z.1 0, z.2)) :=
    ((measurable_pi_apply n).comp (measurable_fst.comp measurable_snd)).prodMk
      ((measurable_readCode M).comp (((measurable_pi_apply 0).comp measurable_fst).prodMk measurable_snd))
  have hfin : ∀ᵐ T ∂(Q.map fun I => fun k => I (n + 1 + k)),
      kmap K (fun z : (ℕ → AnnularCut) × markedHistory M => (z.2.1 n, readCode M (z.1 0, z.2))) hΨ T =
        Γ.comap (fun T : ℕ → AnnularCut => T 0) (measurable_pi_apply 0) T := by
    refine ae_eq_of_lintegral _ _ _ fun G hG => ?_
    have hG1 : Measurable fun z : (ℕ → AnnularCut) × markedHistory M =>
        G (z.1, (z.2.1 n, readCode M (z.1 0, z.2))) :=
      hG.comp (measurable_fst.prodMk hΨ)
    have hG2 : Measurable fun T : ℕ → AnnularCut => ∫⁻ z, G (T, z) ∂Γ (T 0) :=
      Measurable.lintegral_kernel_prod_right'
        (κ := Γ.comap (fun T : ℕ → AnnularCut => T 0) (measurable_pi_apply 0)) hG
    have h1 := hKR _ hG1
    rw [hmapF] at h1
    calc ∫⁻ T, ∫⁻ z, G (T, z) ∂kmap K _ hΨ T ∂(Q.map fun I => fun k => I (n + 1 + k))
        = ∫⁻ T, ∫⁻ ω, G (T, (ω.1 n, readCode M (T 0, ω))) ∂K T ∂(Q.map fun I => fun k => I (n + 1 + k)) :=
          lintegral_congr fun T => lintegral_kmap K _ hΨ T (fun z => G (T, z)) (hG.comp measurable_prodMk_left)
      _ = ∫⁻ x, G (fun k => x.1 (n + 1 + k), (x.1 n, maskF M (x.1 (n + 1)) (code (Uinf M) x.2))) ∂R :=
          h1.symm
      _ = ∫⁻ I, ∫⁻ z, G (fun k => I (n + 1 + k), z) ∂Γ (I (n + 1)) ∂Q := hR G hG
      _ = ∫⁻ T, ∫⁻ z, G (T, z) ∂Γ.comap (fun T : ℕ → AnnularCut => T 0) (measurable_pi_apply 0) T
            ∂(Q.map fun I => fun k => I (n + 1 + k)) := (lintegral_map hG2 htl).symm
  refine ⟨_, given_map R _ hF (fun x : markedHistory M => (x.1 n, x.2)) hGm K hKR, ?_⟩
  rw [hmapF]
  have hgood := good_of_chain p M hm s Q hae (n + 1)
  have hT : ∀ᵐ T ∂(Q.map fun I => fun k => I (n + 1 + k)), (T 0).outer = M ∧ (T 0).window ≤ Uinf M ∧
      AEMeasurable ((T 0).unselectedGrowth p (s n)) ((T 0).gaussian p) ∧
      Γ (T 0) = ((T 0).gaussian p).map (fun h => ((T 0).unselectedGrowth p (s n) h, code (T 0).window h)) := by
    refine ae_map_of_ae Q htl ?_
    filter_upwards [ae_of_ae_map hn.aemeasurable hgood, hΓ] with I h1 h2
    exact ⟨h1.2.1, h1.2.2, h2.1, h2.2⟩
  filter_upwards [hT, hfin] with T hT' hTK
  exact hasLawOn_pair M hT'.1 hT'.2.1 n (K T) _ _ hT'.2.2.1
    ((kmap_apply K _ hΨ T).symm.trans (hTK.trans hT'.2.2.2))

/-- The field with the law of each cut given the whole tail of cuts from it on, in which each cut is the growth of
the next larger one. -/
theorem coupled_main (p : PairParameters) (hp : p.good) (hLaw : LawCode p)
    (hGrow : ∀ μ : Measure (AnnularCut × ℝ), IsFiniteMeasure μ →
      (∀ᵐ z ∂μ, GoodCut p z.1 ∧ z.2 ∈ Ioo 0 z.1.modulus) →
      AEMeasurable (fun z : AnnularCut × ℝ => (z.1.gaussian p).map
        (fun h => (code z.1.window h, z.1.unselectedGrowth p z.2 h))) μ)
    (hN : N79_1) (M : OuterObservation) (hM : M.good) (hm : M.matched p) (s : ℕ → ℝ)
    (hs0 : ∀ n, 0 < s n) (hsm : StrictMono s) (Q : Measure (ℕ → AnnularCut)) [SigmaFinite Q]
    (hQn : ∀ n, SigmaFinite (Q.map fun I => I n)) (hae : ∀ᵐ I ∂Q, ChainAE M s I)
    (hmk : ∀ i (f : (ℕ → AnnularCut) × AnnularCut → ℝ≥0∞), Measurable f →
      ∫⁻ I, f (fun k => I (i+1+k), I i) ∂Q =
        ∫⁻ I, ∫⁻ J, f (fun k => I (i+1+k), J) ∂(I (i+1)).growthLaw p (s i) ∂Q) :
    ∃ R : Measure (markedHistory M), R.map Prod.fst = Q ∧
      (∀ n, Conditional R (fun x : markedHistory M => fun k => x.1 (n + k)) id
        (fun T P => HasLawOn P (fun x : markedHistory M => restrictField (T 0).window x.2) ((T 0).gaussian p))) ∧
      ∀ n, Conditional R (fun x : markedHistory M => fun k => x.1 (n + 1 + k)) (fun x => (x.1 n, x.2))
        (fun T P => HasLawOn P (fun y : AnnularCut × Fld (Uinf M) => (y.1, restrictField (T 0).window y.2))
          (((T 0).gaussian p).map (fun h => ((T 0).unselectedGrowth p (s n) h, h)))) := by
  obtain ⟨P, hP1, -, hP3, hPA, Γ, hΓM, hΓ, hPB⟩ :=
    exists_chain p hp hLaw hGrow hN M hM hm s hs0 hsm Q hQn hae hmk
  obtain ⟨R, hR1, hR2⟩ := exists_field2 M s Q hae P hP1 hP3
  refine ⟨R, hR1, fun n => ?_, fun n => ?_⟩
  · refine conditional_tail p hLaw M hm s Q n (hQn n) hae R hR1 fun g hg => ?_
    have h1 : Measurable fun x : (ℕ → AnnularCut) × (ℕ → Code) => fun k => x.1 (n + k) :=
      measurable_pi_iff.2 fun k => (measurable_pi_apply (n + k)).comp measurable_fst
    have h2 : Measurable fun x : (ℕ → AnnularCut) × (ℕ → Code) => x.2 n :=
      (measurable_pi_apply n).comp measurable_snd
    have h3 : Measurable fun x : (ℕ → AnnularCut) × (ℕ → Code) => g (fun k => x.1 (n + k), x.2 n) :=
      hg.comp (h1.prodMk h2)
    exact (hR2 _ h3).trans (hPA n g hg)
  · have := hΓM n
    refine tail_coupled p M hm s Q n (hQn (n + 1)) hae R hR1 (Γ n) (hΓ n) fun F hF => ?_
    have h1 : Measurable fun x : (ℕ → AnnularCut) × (ℕ → Code) => fun k => x.1 (n + 1 + k) :=
      measurable_pi_iff.2 fun k => (measurable_pi_apply (n + 1 + k)).comp measurable_fst
    have h2 : Measurable fun x : (ℕ → AnnularCut) × (ℕ → Code) => (x.1 n, x.2 (n + 1)) :=
      ((measurable_pi_apply n).comp measurable_fst).prodMk ((measurable_pi_apply (n + 1)).comp measurable_snd)
    have h3 : Measurable fun x : (ℕ → AnnularCut) × (ℕ → Code) =>
        F (fun k => x.1 (n + 1 + k), (x.1 n, x.2 (n + 1))) :=
      hF.comp (h1.prodMk h2)
    exact (hR2 _ h3).trans (hPB n F hF)

end Piece

/-! The piece (ig-general, 23 December 2026; words of TailCoupled: writer x3). Not a word of the statement changes. Further
hypotheses of the theorem are allowed only as named pieces with a supplier. -/

theorem coupledExtension (p : PairParameters) (hp : p.good) (hLaw : LawCode p) (hGrow : GrowthCode p) :
    CoupledExtension p := by
  intro hN M hM hm s hs0 hsm _ Q hQ hQn hae _ hmk
  exact Piece.coupled_main p hp hLaw hGrow hN M hM hm s hs0 hsm Q hQn hae hmk

end IGBlueprint.Root80_4

#print axioms IGBlueprint.Root80_4.coupledExtension
