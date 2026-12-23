import IGBlueprint.S77SupportData
import IGBlueprint.S78AnnulusData
import IGBlueprint.S79GaussianData
import IGBlueprint.S80ClockData
import IGBlueprint.S80EntranceData
import IGBlueprint.S81EndsData
import IGBlueprint.S77OrderedData
import IGBlueprint.Lib.N79_1ImageAe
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

/-! ## The proof of `GrowthCode` -/

attribute [local instance] cut_standard

def Driven (I : AnnularCut) (A : Curve) : Prop :=
  ∃ e : PlaneRay, e.generated ∧ I.stub = e.prefixTo I.time ∧
    ∃ t > I.time, I.stub.join (A.map (I.logPoint ∘ value)) = e.prefixTo t

/-- PIECE N (c1, `lineBefore_nested`). -/
def Nested (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, I.marked → I.separated → ∀ᵐ h ∂I.gaussian p,
    ∀ A A', I.lineBefore p h false A → I.lineBefore p h false A' → A.Prefix A' ∨ A'.Prefix A

/-- PIECE D (s4, the lines). -/
def DrivenLines (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, I.marked → I.separated → ∀ᵐ h ∂I.gaussian p,
    ∀ A, I.lineBefore p h false A → Driven I A

/-- PIECE G (`growth_det`, tasks/79.1/GrowthDetRoot; its three open pieces are s2's). -/
def Determined (p : PairParameters) : Prop :=
  ∀ (I J J' : AnnularCut) (h : Fld I.window) (u : ℝ) (A A' : Curve), I.marked → I.separated →
    I.lineBefore p h false A → I.lineBefore p h false A' → Driven I A → Driven I A' →
    (A.Prefix A' ∨ A'.Prefix A) → I.growthCut A u J → I.growthCut A' u J' → J = J'

/-- PIECE `GrowNull` (the Borel description of `grownIn`), under the law of the field. -/
def GrowNull (p : PairParameters) : Prop :=
  ∀ (R : Measure (AnnularCut × ℝ)) [IsFiniteMeasure R]
    (κ : Kernel (AnnularCut × ℝ) N79_1Field.Code) [IsFiniteKernel κ],
    (∀ᵐ z ∂ R, GoodCut p z.1 ∧ κ z = (z.1.gaussian p).map (N79_1Field.code z.1.window)) →
    ∀ B : Set AnnularCut, MeasurableSet B →
      ∃ T : Set ((AnnularCut × ℝ) × N79_1Field.Code), MeasurableSet T ∧
        ∀ᵐ z ∂ R, ∀ᵐ x ∂κ z, ((z, x) ∈ T ↔
          ∃ J ∈ B, z.1.grownIn p (N79_1Field.decode z.1.window x) z.2 J)

/-- The law of the field code, as a Markov kernel, together with the way back to the field. -/
theorem code_kernel (p : PairParameters) (hL : LawCode p)
    (R : Measure (AnnularCut × ℝ)) [IsFiniteMeasure R] (hR : ∀ᵐ z ∂R, GoodCut p z.1) :
    ∃ κ : Kernel (AnnularCut × ℝ) N79_1Field.Code, IsMarkovKernel κ ∧
      (∀ᵐ z ∂R, κ z = (z.1.gaussian p).map (N79_1Field.code z.1.window)) ∧
      ∀ᵐ z ∂R, ∀ {P : Fld z.1.window → N79_1Field.Code → Prop},
        (∀ᵐ h ∂z.1.gaussian p, P h (N79_1Field.code z.1.window h)) →
        ∀ᵐ x ∂κ z, P (N79_1Field.decode z.1.window x) x := by
  classical
  set μ := R.map Prod.fst with hμdef
  have hμ : ∀ᵐ I ∂μ, GoodCut p I :=
    N79_1Image.ae_map_of_standard measurable_fst.aemeasurable hR
  have back : ∀ {P : AnnularCut → Prop}, (∀ᵐ I ∂μ, P I) → ∀ᵐ z ∂R, P z.1 := fun h =>
    ae_of_ae_map measurable_fst.aemeasurable h
  obtain ⟨hprob, hκm⟩ := hL μ inferInstance hμ
  set κ0 := hκm.mk _ with hκ0def
  have hκ0 : Measurable κ0 := hκm.measurable_mk
  have hS : MeasurableSet {I | κ0 I univ = 1} :=
    measurableSet_eq_fun ((Measure.measurable_coe MeasurableSet.univ).comp hκ0) measurable_const
  let κ : Kernel (AnnularCut × ℝ) N79_1Field.Code :=
    ⟨fun z => if κ0 z.1 univ = 1 then κ0 z.1 else Measure.dirac 0,
      Measurable.ite (measurable_fst hS) (hκ0.comp measurable_fst) measurable_const⟩
  have hκ : IsMarkovKernel κ := ⟨fun z => by
    show IsProbabilityMeasure (if κ0 z.1 univ = 1 then κ0 z.1 else Measure.dirac 0)
    split_ifs with h
    · exact ⟨h⟩
    · infer_instance⟩
  have hae : ∀ᵐ z ∂R, κ z = (z.1.gaussian p).map (N79_1Field.code z.1.window) := by
    filter_upwards [back (hκm.ae_eq_mk.and hprob)] with z ⟨h1, h2⟩
    have := h2
    have hp : IsProbabilityMeasure ((z.1.gaussian p).map (N79_1Field.code z.1.window)) :=
      ⟨by rw [Measure.map_apply (N79_1Field.measurable_code _) MeasurableSet.univ, preimage_univ,
        measure_univ]⟩
    have h3 : κ0 z.1 univ = 1 := by
      have e : (z.1.gaussian p).map (N79_1Field.code z.1.window) = κ0 z.1 := h1
      rw [← e]
      exact measure_univ
    show (if κ0 z.1 univ = 1 then κ0 z.1 else Measure.dirac 0) = _
    rw [if_pos h3]
    exact h1.symm
  have read : ∀ᵐ z ∂R, ∀ {P : Fld z.1.window → N79_1Field.Code → Prop},
      (∀ᵐ h ∂z.1.gaussian p, P h (N79_1Field.code z.1.window h)) →
      ∀ᵐ x ∂κ z, P (N79_1Field.decode z.1.window x) x := by
    filter_upwards [hae] with z h1 P h
    rw [h1, (N79_1Field.embedding_code _).ae_map_iff]
    filter_upwards [h] with h hh
    rwa [N79_1Field.decode_code]
  exact ⟨κ, hκ, hae, read⟩

/-- `GrowthCode`: the joint law of the field code and of the grown cut depends measurably on the cut and the
level (the argument of `joint_law_measurable` of node 79.1, with the pair in the other order). -/
theorem growthCode (p : PairParameters) (hp : p.good) (h79 : N79_1) (hN : Nested p) (hD : DrivenLines p)
    (hG : Determined p) (hL : LawCode p) (hGw : GrowNull p) : GrowthCode p := by
  intro R hfin hR
  classical
  have := cut_standard
  by_cases hR0 : R = 0
  · subst hR0
    exact aemeasurable_zero_measure
  have : NeZero R := ⟨hR0⟩
  have : Nonempty AnnularCut := (Measure.nonempty_of_neZero R).map Prod.fst
  have hRg : ∀ᵐ z ∂R, GoodCut p z.1 := hR.mono fun _ h => h.1
  obtain ⟨κ, hκ, hae, read⟩ := code_kernel p hL R hRg
  set e := MeasurableSpace.mapNatBool AnnularCut with hedef
  have he : MeasurableEmbedding e := (MeasurableSpace.measurable_mapNatBool AnnularCut).measurableEmbedding
    (MeasurableSpace.injective_mapNatBool AnnularCut)
  set B : ℕ → Set AnnularCut := fun n => e ⁻¹' {f | f n = true} with hBdef
  have hB : ∀ n, MeasurableSet (B n) := fun n =>
    he.measurable (measurableSet_eq_fun (measurable_pi_apply n) measurable_const)
  have := hκ
  choose T hT hTe using fun n => hGw R κ (hRg.and hae) (B n) (hB n)
  set G : (AnnularCut × ℝ) × N79_1Field.Code → AnnularCut :=
    fun y => he.invFun fun n => decide (y ∈ T n) with hGdef
  have hGm : Measurable G := by
    refine he.measurable_invFun.comp (measurable_pi_iff.2 fun n => measurable_to_bool ?_)
    have : (fun y => decide (y ∈ T n)) ⁻¹' {true} = T n := by ext y; simp
    rw [this]
    exact hT n
  have hk : Measurable fun z => (κ z).map (Prod.mk z) := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    simp_rw [Measure.map_apply measurable_prodMk_left hs]
    exact Kernel.measurable_kernel_prodMk_left hs
  have hf : Measurable fun y : (AnnularCut × ℝ) × N79_1Field.Code => (y.2, G y) :=
    measurable_snd.prodMk hGm
  refine ⟨fun z => ((κ z).map (Prod.mk z)).map (fun y : (AnnularCut × ℝ) × N79_1Field.Code => (y.2, G y)),
    (Measure.measurable_map _ hf).comp hk, ?_⟩
  filter_upwards [hR, hae, read, ae_all_iff.2 hTe] with z hz h1 hr hTz
  have huniq : ∀ᵐ h ∂z.1.gaussian p,
      z.1.grownIn p h z.2 (z.1.unselectedGrowth p z.2 h) ∧
        ∀ J, z.1.grownIn p h z.2 J → J = z.1.unselectedGrowth p z.2 h := by
    obtain ⟨⟨-, hin, -⟩, -⟩ := (h79 p z.1 hp hz.1.1 hz.1.2.1 hz.1.2.2).2.2.2.2.2.2.2 z.2 hz.2
    filter_upwards [hin, hN z.1 hz.1.1 hz.1.2.1, hD z.1 hz.1.1 hz.1.2.1] with h h1 hn hd
    refine ⟨h1, fun J hJ => ?_⟩
    obtain ⟨A, hA, hc⟩ := hJ
    obtain ⟨A', hA', hc'⟩ := h1
    exact hG z.1 J _ h z.2 A A' hz.1.1 hz.1.2.1 hA hA' (hd A hA) (hd A' hA') (hn A A' hA hA') hc hc'
  have hux := hr (P := fun h _ => z.1.grownIn p h z.2 (z.1.unselectedGrowth p z.2 h) ∧
    ∀ J, z.1.grownIn p h z.2 J → J = z.1.unselectedGrowth p z.2 h) huniq
  have hGF : ∀ᵐ x ∂κ z, G (z, x) = z.1.unselectedGrowth p z.2 (N79_1Field.decode z.1.window x) := by
    filter_upwards [hux, ae_all_iff.2 hTz] with x ⟨hin, huq⟩ hx
    set F := z.1.unselectedGrowth p z.2 (N79_1Field.decode z.1.window x) with hF
    have : (fun n => decide ((z, x) ∈ T n)) = e F := by
      funext n
      have h2 : (z, x) ∈ T n ↔ e F n = true := by
        refine (hx n).trans ⟨?_, fun h => ⟨F, h, hin⟩⟩
        rintro ⟨J, hJB, hJ⟩
        exact huq J hJ ▸ hJB
      rw [Bool.eq_iff_iff, decide_eq_true_iff]
      exact h2
    show he.invFun (fun n => decide ((z, x) ∈ T n)) = F
    rw [this]
    exact he.leftInverse_invFun F
  have hback : ∀ᵐ h ∂z.1.gaussian p,
      G (z, N79_1Field.code z.1.window h) = z.1.unselectedGrowth p z.2 h := by
    rw [h1, (N79_1Field.embedding_code _).ae_map_iff] at hGF
    filter_upwards [hGF] with h hh
    rwa [N79_1Field.decode_code] at hh
  have hcode := N79_1Field.measurable_code z.1.window
  rw [Measure.map_map hf measurable_prodMk_left, h1,
    Measure.map_map (hf.comp measurable_prodMk_left) hcode]
  refine Measure.map_congr (hback.mono fun h hh => ?_)
  exact Prod.ext rfl hh.symm

end IGBlueprint.Root80_4

#print axioms IGBlueprint.Root80_4.growthCode
