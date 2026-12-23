import IGBlueprint.S77OrderedData
import IGBlueprint.S77SupportData
import IGBlueprint.S78AnnulusData
import IGBlueprint.S79GaussianData
import IGBlueprint.S80ClockData
import IGBlueprint.S80EntranceData
import IGBlueprint.S81EndsData
import IGBlueprint.S79Gaussian
import IGBlueprint.S80Clock
import IGBlueprint.S80Entrance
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













/-! ## Words of `team/c3` ff8acf181, copied verbatim

`Lib/N79_1CrossSets.lean` (`Disc`, `centre`, `disc`) and `Lib/N79_1FieldCode.lean` (`block`, `seq`, `Index`, `Code`,
`code`, `decode`). Those modules reach `S77OrderedData`, whose names collide with the copy above. At assembly this
section is dropped and `IGBlueprint.Lib.N79_1FieldCode` is imported. -/

section FieldCodeWords

set_option autoImplicit false

namespace IGBlueprint.Lib.N79_1Cross

/-- The countably many closed discs. -/
abbrev Disc := (ℚ × ℚ) × ℚ

def centre (i : Disc) : ℂ := (i.1.1 : ℝ) + (i.1.2 : ℝ) * Complex.I

def disc (i : Disc) : Set ℂ := Metric.closedBall (centre i) (i.2 : ℝ)

end IGBlueprint.Lib.N79_1Cross

namespace IGBlueprint.Lib.N79_1Field

open MeasureTheory Set Filter TopologicalSpace IGBlueprint IGBlueprint.Lib.N79_1Cross
open scoped Topology Distributions

/-- A finite union of closed rational discs. -/
def block (l : List Disc) : Compacts ℂ :=
  ⟨⋃ i ∈ {i | i ∈ l}, IGBlueprint.Lib.N79_1Cross.disc i, (List.finite_toSet l).isCompact_biUnion fun _ _ => isCompact_closedBall _ _⟩

/-- A dense sequence among the smooth functions supported in the block. -/
noncomputable def seq (l : List Disc) : ℕ → 𝓓^{⊤}_{block l}(ℂ, ℝ) :=
  Classical.choose (exists_dense_seq 𝓓^{⊤}_{block l}(ℂ, ℝ))

abbrev Index := List Disc × ℕ

abbrev Code := Index → ℝ

open scoped Classical in
/-- The values of a field of the window `U` on the family; zero where the block does not fit in `U`. -/
noncomputable def code (U : Window) (h : Fld U) : Code := fun j =>
  if hj : (block j.1 : Set ℂ) ⊆ U then h (TestFunction.ofSupportedIn hj (seq j.1 j.2)) else 0

/-- The field of the window `U` read from a code. -/
noncomputable def decode (U : Window) : Code → Fld U := Function.extend (code U) id fun _ => 0

end IGBlueprint.Lib.N79_1Field

end FieldCodeWords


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

/-- The cuts that the field code is asked for. -/
def GoodCut (p : PairParameters) (I : AnnularCut) := I.marked ∧ I.separated ∧ I.outer.matched p

/-- `LawCode` of 79.1 (c3; group L proves it), word for word. -/
def LawCode (p : PairParameters) : Prop :=
  ∀ μ : Measure AnnularCut, IsFiniteMeasure μ → (∀ᵐ I ∂μ, GoodCut p I) →
    (∀ᵐ I ∂μ, IsProbabilityMeasure (I.gaussian p)) ∧
    AEMeasurable (fun I : AnnularCut => (I.gaussian p).map (N79_1Field.code I.window)) μ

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

/-- PIECE `GaussianProb`: the first half of the piece `LawCode` of the root of 79.1. -/
def GaussianProb (p : PairParameters) : Prop :=
  ∀ μ : Measure AnnularCut, IsFiniteMeasure μ → (∀ᵐ I ∂μ, GoodCut p I) →
    ∀ᵐ I ∂μ, IsProbabilityMeasure (I.gaussian p)

/-- PIECE `EdgeAngle`, the words of the root of 79.1: on marked cuts the edge angle has a version measurable
in the cut and the height. -/
def EdgeAngleBorel : Prop :=
  ∀ μ : Measure AnnularCut, IsFiniteMeasure μ → (∀ᵐ I ∂μ, I.marked) →
    ∃ θ : AnnularCut × ℝ → ℝ, Measurable θ ∧ ∀ᵐ I ∂μ, ∀ y, θ (I, y) = I.edgeAngle y

/-- In Mathlib a `bind` with a kernel that is not a.e. measurable has one fixed value. -/
theorem bind_fixed {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] [Nonempty (Measure β)]
    (m : Measure α) (f : α → Measure β) (hm : m ≠ 0) (hf : ¬AEMeasurable f m) :
    m.bind f = (Classical.ofNonempty : Measure β) := by
  unfold Measure.bind
  rw [Measure.map_of_not_aemeasurable_of_ne_zero hf hm, Measure.join_dirac]

/-- A fixed measure has at most one level on which it is carried: there is a number above it. -/
theorem level_bound (c : Measure AnnularCut) :
    ∃ c0 : ℝ, ∀ a : ℝ, IsProbabilityMeasure c → (∀ᵐ J ∂c, J.modulus = a) → a < c0 := by
  by_cases h : ∃ a : ℝ, IsProbabilityMeasure c ∧ ∀ᵐ J ∂c, J.modulus = a
  · obtain ⟨a, -, ha⟩ := h
    refine ⟨a+1, fun b hb hbe => ?_⟩
    obtain ⟨J, h1, h2⟩ := (ha.and hbe).exists
    rw [← h2, h1]; exact lt_add_one a
  · exact ⟨0, fun a hp ha => (h ⟨a, hp, ha⟩).elim⟩

/-! ## A chain read backwards from σ-finite marginals -/

section Chain

variable {X : Type} [MeasurableSpace X]

def gl (n : ℕ) (a : X × (ℕ → X)) : ℕ → X := fun j => if j ≤ n then a.2 j else a.1
def ct (n : ℕ) (g : ℕ → X) : ℕ → X := fun j => if j ≤ n then g j else g n
def fl (i : ℕ) (x : ℕ → X) : ℕ → X := fun j => if j ≤ i then x i else x j
def sw (i : ℕ) (x : ℕ → X) (y : X) : ℕ → X := fun j => if j ≤ i then y else x j

theorem measurable_gl (n : ℕ) : Measurable (gl (X := X) n) := by
  refine measurable_pi_iff.2 fun j => ?_
  by_cases h : j ≤ n
  · simp only [gl, if_pos h]; exact (measurable_pi_apply j).comp measurable_snd
  · simp only [gl, if_neg h]; exact measurable_fst

theorem measurable_ct (n : ℕ) : Measurable (ct (X := X) n) := by
  refine measurable_pi_iff.2 fun j => ?_
  by_cases h : j ≤ n
  · simp only [ct, if_pos h]; exact measurable_pi_apply j
  · simp only [ct, if_neg h]; exact measurable_pi_apply n

theorem measurable_fl (i : ℕ) : Measurable (fl (X := X) i) := by
  refine measurable_pi_iff.2 fun j => ?_
  by_cases h : j ≤ i
  · simp only [fl, if_pos h]; exact measurable_pi_apply i
  · simp only [fl, if_neg h]; exact measurable_pi_apply j

theorem measurable_sw (i : ℕ) : Measurable (fun a : (ℕ → X) × X => sw i a.1 a.2) := by
  refine measurable_pi_iff.2 fun j => ?_
  by_cases h : j ≤ i
  · simp only [sw, if_pos h]; exact measurable_snd
  · simp only [sw, if_neg h]; exact (measurable_pi_apply j).comp measurable_fst

theorem measurable_sw_right (i : ℕ) (x : ℕ → X) : Measurable (fun y : X => sw i x y) :=
  (measurable_sw i).comp measurable_prodMk_left

theorem ct_ct {n m : ℕ} (h : n ≤ m) (g : ℕ → X) : ct n (ct m g) = ct n g := by
  funext j
  by_cases hj : j ≤ n
  · simp only [ct, if_pos hj, if_pos (hj.trans h)]
  · simp only [ct, if_neg hj, if_pos h]

/-- Two finite laws of sequences with the same images under all the stoppings are equal. -/
theorem ext_ct (M₁ M₂ : Measure (ℕ → X)) [IsFiniteMeasure M₁] (N : ℕ)
    (h : ∀ n, N ≤ n → M₁.map (ct n) = M₂.map (ct n)) : M₁ = M₂ := by
  let C : Set (Set (ℕ → X)) := {S | ∃ n, N ≤ n ∧ ∃ A : Set (ℕ → X), MeasurableSet A ∧ S = ct n ⁻¹' A}
  have hgen : (MeasurableSpace.pi : MeasurableSpace (ℕ → X)) = MeasurableSpace.generateFrom C := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
    · refine iSup_le fun j => ?_
      rintro S ⟨B, hB, rfl⟩
      refine MeasurableSpace.measurableSet_generateFrom
        ⟨max N j, le_max_left _ _, (fun g => g j) ⁻¹' B, measurable_pi_apply j hB, ?_⟩
      ext g
      simp only [mem_preimage, ct, if_pos (le_max_right N j)]
    · rintro S ⟨n, -, A, hA, rfl⟩
      exact measurable_ct n hA
  have hpi : IsPiSystem C := by
    have key : ∀ n m, n ≤ m → N ≤ m → ∀ A B : Set (ℕ → X), MeasurableSet A → MeasurableSet B →
        ct n ⁻¹' A ∩ ct m ⁻¹' B ∈ C := by
      intro n m hnm hm A B hA hB
      refine ⟨m, hm, ct n ⁻¹' A ∩ B, (measurable_ct n hA).inter hB, ?_⟩
      ext g
      simp only [mem_inter_iff, mem_preimage, ct_ct hnm]
    rintro _ ⟨n, hn, A, hA, rfl⟩ _ ⟨m, hm, B, hB, rfl⟩ -
    rcases le_total n m with h' | h'
    · exact key n m h' hm A B hA hB
    · rw [inter_comm]; exact key m n h' hn B A hB hA
  have huniv : M₁ univ = M₂ univ := by
    have := congrArg (fun m : Measure (ℕ → X) => m univ) (h N le_rfl)
    simpa only [Measure.map_apply (measurable_ct N) MeasurableSet.univ, preimage_univ] using this
  refine ext_of_generate_finite C hgen hpi ?_ huniv
  rintro _ ⟨n, hn, A, hA, rfl⟩
  rw [← Measure.map_apply (measurable_ct n) hA, ← Measure.map_apply (measurable_ct n) hA, h n hn]

variable (κ : ℕ → Kernel X X)

noncomputable def pathK : ℕ → Kernel X (ℕ → X)
  | 0 => Kernel.deterministic (fun z _ => z) (measurable_pi_iff.2 fun _ => measurable_id)
  | n+1 => (Kernel.id ×ₖ (pathK n ∘ₖ κ n)).map (gl n)

variable [∀ n, IsMarkovKernel (κ n)]

instance pathK_markov (n : ℕ) : IsMarkovKernel (pathK κ n) := by
  induction n with
  | zero => unfold pathK; infer_instance
  | succ n ih =>
    unfold pathK
    exact Kernel.IsMarkovKernel.map _ (measurable_gl n)

theorem lint_path_zero (z : X) {g : (ℕ → X) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ t, g t ∂pathK κ 0 z = g (fun _ => z) := by
  rw [pathK]
  exact Kernel.lintegral_deterministic' _ hg

theorem lint_path_succ (n : ℕ) (z : X) {g : (ℕ → X) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ t, g t ∂pathK κ (n+1) z = ∫⁻ w, ∫⁻ t, g (gl n (z, t)) ∂pathK κ n w ∂κ n z := by
  have hg' : Measurable (fun a : X × (ℕ → X) => g (gl n a)) := hg.comp (measurable_gl n)
  rw [pathK, Kernel.lintegral_map _ (measurable_gl n) _ hg, Kernel.lintegral_prod _ _ _ hg',
    Kernel.id_apply, lintegral_dirac' z (Measurable.lintegral_prod_right' (ν := (pathK κ n ∘ₖ κ n) z) hg')]
  exact Kernel.lintegral_comp _ _ _ (hg'.comp measurable_prodMk_left)

variable [MeasurableSingletonClass X]

theorem path_const (n : ℕ) (z : X) : ∀ᵐ t ∂pathK κ n z, ∀ j, n ≤ j → t j = z := by
  have hS : ∀ m (w : X), MeasurableSet {t : ℕ → X | ∀ j, m ≤ j → t j = w} := by
    intro m w
    simp only [setOf_forall]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      show MeasurableSet ((fun t : ℕ → X => t j) ⁻¹' {w}) from
        measurable_pi_apply j (measurableSet_singleton w)
  rw [ae_iff]
  change pathK κ n z {t : ℕ → X | ∀ j, n ≤ j → t j = z}ᶜ = 0
  rw [← lintegral_indicator_one (hS n z).compl]
  have hm : Measurable (({t : ℕ → X | ∀ j, n ≤ j → t j = z}ᶜ).indicator (1 : (ℕ → X) → ℝ≥0∞)) :=
    measurable_one.indicator (hS n z).compl
  cases n with
  | zero =>
    rw [lint_path_zero κ z hm, indicator_of_notMem]
    simp
  | succ n =>
    rw [lint_path_succ κ n z hm]
    have : ∀ t : ℕ → X, gl n (z, t) ∈ {t : ℕ → X | ∀ j, n+1 ≤ j → t j = z} := by
      intro t j hj
      simp only [gl, if_neg (show ¬ j ≤ n by omega)]
    have h0 : ∀ t : ℕ → X, ({t : ℕ → X | ∀ j, n+1 ≤ j → t j = z}ᶜ).indicator (1 : (ℕ → X) → ℝ≥0∞)
        (gl n (z, t)) = 0 := fun t => indicator_of_notMem
        (fun h : gl n (z, t) ∈ {t : ℕ → X | ∀ j, n+1 ≤ j → t j = z}ᶜ => h (this t)) _
    simp only [h0, lintegral_zero]

/-- Below the level `n` the coordinates up to `i` can be drawn again from the one above. -/
theorem path_step (i n : ℕ) (hn : i+1 ≤ n) (z : X) (g : (ℕ → X) → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ t, g (fl i t) ∂pathK κ n z = ∫⁻ t, ∫⁻ y, g (sw i t y) ∂κ i (t (i+1)) ∂pathK κ n z := by
  have hK : ∀ g : (ℕ → X) → ℝ≥0∞, Measurable g →
      Measurable (fun t : ℕ → X => ∫⁻ y, g (sw i t y) ∂κ i (t (i+1))) := by
    intro g hg
    exact Measurable.lintegral_kernel_prod_right (κ := (κ i).comap (fun t : ℕ → X => t (i+1))
      (measurable_pi_apply _)) (f := fun t y => g (sw i t y)) (hg.comp (measurable_sw i))
  induction n, hn using Nat.le_induction generalizing z g with
  | base =>
    have hfl : Measurable (fun t : ℕ → X => g (fl i t)) := hg.comp (measurable_fl i)
    have e1 : ∀ w, ∫⁻ t, g (fl i (gl i (z, t))) ∂pathK κ i w = g (fun j => if j ≤ i then w else z) := by
      intro w
      have : ∀ᵐ t ∂pathK κ i w, g (fl i (gl i (z, t))) = g (fun j => if j ≤ i then w else z) := by
        filter_upwards [path_const κ i w] with t ht
        congr 1
        funext j
        by_cases hj : j ≤ i
        · simp only [fl, gl, if_pos hj, if_pos le_rfl, ht i le_rfl]
        · simp only [fl, gl, if_neg hj]
      rw [lintegral_congr_ae this, lintegral_const, measure_univ, mul_one]
    have e2 : ∀ w, ∫⁻ t, ∫⁻ y, g (sw i (gl i (z, t)) y) ∂κ i ((gl i (z, t)) (i+1)) ∂pathK κ i w =
        ∫⁻ y, g (fun j => if j ≤ i then y else z) ∂κ i z := by
      intro w
      have : ∀ t : ℕ → X, ∫⁻ y, g (sw i (gl i (z, t)) y) ∂κ i ((gl i (z, t)) (i+1)) =
          ∫⁻ y, g (fun j => if j ≤ i then y else z) ∂κ i z := by
        intro t
        have h1 : (gl i (z, t)) (i+1) = z := by simp [gl]
        rw [h1]
        refine lintegral_congr fun y => ?_
        congr 1
        funext j
        by_cases hj : j ≤ i
        · simp only [sw, if_pos hj]
        · simp only [sw, gl, if_neg hj]
      simp only [this, lintegral_const, measure_univ, mul_one]
    rw [lint_path_succ κ i z hfl, lint_path_succ κ i z (hK g hg)]
    simp only [e1, e2, lintegral_const, measure_univ, mul_one]
  | succ n hn ih =>
    have hfl : Measurable (fun t : ℕ → X => g (fl i t)) := hg.comp (measurable_fl i)
    rw [lint_path_succ κ n z hfl, lint_path_succ κ n z (hK g hg)]
    refine lintegral_congr fun w => ?_
    have hg' : Measurable (fun t : ℕ → X => g (gl n (z, t))) :=
      hg.comp ((measurable_gl n).comp measurable_prodMk_left)
    have e1 : ∀ t : ℕ → X, fl i (gl n (z, t)) = gl n (z, fl i t) := by
      intro t
      funext j
      by_cases hj : j ≤ i
      · have h1 : j ≤ n := by omega
        have h2 : i ≤ n := by omega
        simp only [fl, gl, if_pos hj, if_pos h1, if_pos h2]
      · simp only [fl, gl, if_neg hj]
    have e2 : ∀ (t : ℕ → X) (y : X), sw i (gl n (z, t)) y = gl n (z, sw i t y) := by
      intro t y
      funext j
      by_cases hj : j ≤ i
      · have h1 : j ≤ n := by omega
        simp only [sw, gl, if_pos hj, if_pos h1]
      · simp only [sw, gl, if_neg hj]
    have e3 : ∀ t : ℕ → X, (gl n (z, t)) (i+1) = t (i+1) := by
      intro t
      simp only [gl, if_pos hn]
    simp only [e1, e2, e3]
    exact ih w _ hg'

end Chain

theorem chain {X : Type} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    (ν : ℕ → Measure X) [∀ n, SigmaFinite (ν n)] (κ : ℕ → Kernel X X) [∀ n, IsMarkovKernel (κ n)]
    (hν : ∀ n, ν n = (ν (n+1)).bind (κ n)) :
    ∃ Q : Measure (ℕ → X), (∀ n, Q.map (fun x => x n) = ν n) ∧
      ∀ i (f : (ℕ → X) × X → ℝ≥0∞), Measurable f →
        ∫⁻ x, f (fun k => x (i+1+k), x i) ∂Q =
          ∫⁻ x, ∫⁻ y, f (fun k => x (i+1+k), y) ∂κ i (x (i+1)) ∂Q := by
  have htot : ∀ n, ν n univ = ν 0 univ := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [← ih, hν n, Measure.bind_apply MeasurableSet.univ (κ n).aemeasurable]
      simp
  by_cases h0 : ν 0 = 0
  · have hz : ∀ n, ν n = 0 := fun n => by
      rw [← Measure.measure_univ_eq_zero, htot, h0]; rfl
    exact ⟨0, fun n => by rw [Measure.map_zero, hz n], fun i f _ => by simp⟩
  obtain ⟨w, hwpos, hwm, hwint⟩ := exists_pos_lintegral_lt_of_sigmaFinite (ν 0) (ε := 1) one_ne_zero
  have hWm : Measurable (fun z => (w z : ℝ≥0∞)) := hwm.coe_nnreal_ennreal
  have hW0 : ∀ z, (w z : ℝ≥0∞) ≠ 0 := fun z => by
    simpa using (hwpos z).ne'
  obtain ⟨m, hm⟩ : ∃ m, m = ∫⁻ z, (w z : ℝ≥0∞) ∂ν 0 := ⟨_, rfl⟩
  have hm0 : m ≠ 0 := by
    intro h
    rw [hm, lintegral_eq_zero_iff hWm] at h
    refine h0 (Measure.measure_univ_eq_zero.1 ?_)
    have : ∀ᵐ z ∂ν 0, False := h.mono fun z hz => hW0 z hz
    simpa using ae_iff.1 this
  have hmtop : m ≠ ⊤ := by
    rw [hm]; exact (hwint.trans ENNReal.one_lt_top).ne
  set lam : ℕ → Measure (ℕ → X) := fun n => (ν n).bind (pathK κ n) with hlam
  have lint_lam : ∀ n (g : (ℕ → X) → ℝ≥0∞), Measurable g →
      ∫⁻ t, g t ∂lam n = ∫⁻ z, ∫⁻ t, g t ∂pathK κ n z ∂ν n := fun n g hg =>
    Measure.lintegral_bind (pathK κ n).aemeasurable hg.aemeasurable
  have lint_down : ∀ n (g : X → ℝ≥0∞), Measurable g →
      ∫⁻ z, ∫⁻ y, g y ∂κ n z ∂ν (n+1) = ∫⁻ y, g y ∂ν n := by
    intro n g hg
    rw [hν n, Measure.lintegral_bind (κ n).aemeasurable hg.aemeasurable]
  have hm2 : ∀ n (g : (ℕ → X) → ℝ≥0∞), Measurable g →
      Measurable (fun z => ∫⁻ t, g t ∂pathK κ n z) := fun n g hg => hg.lintegral_kernel
  have lam_eval : ∀ n j, j ≤ n → ∀ g : X → ℝ≥0∞, Measurable g → ∫⁻ t, g (t j) ∂lam n = ∫⁻ y, g y ∂ν j := by
    intro n
    induction n with
    | zero =>
      intro j hj g hg
      obtain rfl : j = 0 := by omega
      have hg0 : Measurable (fun t : ℕ → X => g (t 0)) := hg.comp (measurable_pi_apply 0)
      rw [lint_lam 0 _ hg0]
      exact lintegral_congr fun z => lint_path_zero κ z hg0
    | succ n ih =>
      intro j hj g hg
      have hgj : Measurable (fun t : ℕ → X => g (t j)) := hg.comp (measurable_pi_apply j)
      rw [lint_lam (n+1) _ hgj]
      simp only [lint_path_succ κ n _ hgj]
      rcases Nat.lt_or_ge n j with h | h
      · obtain rfl : j = n+1 := by omega
        have : ∀ (z : X) (t : ℕ → X), (gl n (z, t)) (n+1) = z := fun z t => by simp [gl]
        simp only [this, lintegral_const, measure_univ, mul_one]
      · have : ∀ (z : X) (t : ℕ → X), (gl n (z, t)) j = t j := fun z t => by simp [gl, h]
        simp only [this]
        rw [lint_down n _ (hm2 n _ hgj), ← lint_lam n _ hgj]
        exact ih j h g hg
  have lam_ct : ∀ n (g : (ℕ → X) → ℝ≥0∞), Measurable g →
      ∫⁻ t, g (ct n t) ∂lam (n+1) = ∫⁻ t, g t ∂lam n := by
    intro n g hg
    have hgc : Measurable (fun t : ℕ → X => g (ct n t)) := hg.comp (measurable_ct n)
    have e : ∀ (z w : X), ∫⁻ t, g (ct n (gl n (z, t))) ∂pathK κ n w = ∫⁻ t, g t ∂pathK κ n w := by
      intro z w
      refine lintegral_congr_ae ?_
      filter_upwards [path_const κ n w] with t ht
      congr 1
      funext j
      by_cases hj : j ≤ n
      · simp only [ct, gl, if_pos hj]
      · have h1 : n ≤ j := by omega
        simp only [ct, gl, if_neg hj, if_pos le_rfl, ht n le_rfl, ht j h1]
    rw [lint_lam (n+1) _ hgc]
    simp only [lint_path_succ κ n _ hgc, e]
    rw [lint_down n _ (hm2 n _ hg), ← lint_lam n _ hg]
  set ρ : ℕ → Measure (ℕ → X) := fun n => m⁻¹ • (lam n).withDensity (fun t => (w (t 0) : ℝ≥0∞)) with hρ
  have hW0m : Measurable (fun t : ℕ → X => (w (t 0) : ℝ≥0∞)) := hWm.comp (measurable_pi_apply 0)
  have lint_ρ : ∀ n (g : (ℕ → X) → ℝ≥0∞), Measurable g →
      ∫⁻ t, g t ∂ρ n = m⁻¹ * ∫⁻ t, (w (t 0) : ℝ≥0∞) * g t ∂lam n := by
    intro n g hg
    rw [hρ]
    simp only [lintegral_smul_measure, smul_eq_mul]
    rw [lintegral_withDensity_eq_lintegral_mul _ hW0m hg]
    rfl
  have hρprob : ∀ n, IsProbabilityMeasure (ρ n) := by
    intro n
    refine ⟨?_⟩
    have := lint_ρ n (fun _ => 1) measurable_const
    rw [lintegral_one] at this
    rw [this]
    simp only [mul_one]
    rw [lam_eval n 0 (Nat.zero_le _) _ hWm, ← hm, ENNReal.inv_mul_cancel hm0 hmtop]
  have hρct : ∀ n, (ρ (n+1)).map (ct n) = ρ n := by
    intro n
    refine Measure.ext_of_lintegral _ fun g hg => ?_
    have hgc : Measurable (fun t : ℕ → X => g (ct n t)) := hg.comp (measurable_ct n)
    rw [lintegral_map hg (measurable_ct n), lint_ρ (n+1) _ hgc, lint_ρ n _ hg]
    congr 1
    have e : ∀ t : ℕ → X, (w (t 0) : ℝ≥0∞) * g (ct n t) =
        (fun u : ℕ → X => (w (u 0) : ℝ≥0∞) * g u) (ct n t) := by
      intro t
      have : (ct n t) 0 = t 0 := by simp [ct]
      simp only [this]
    simp only [e]
    exact lam_ct n _ (hW0m.mul hg)
  obtain ⟨Q₀, hQ₀, hmarg, hcomp⟩ := IGBlueprint.Lib.N21_2.exists_compatible_sequence
    (X := fun _ : ℕ => ℕ → X) ρ (fun n => ct n) (fun n => measurable_ct n) hρct
  let Φ : (ℕ → ℕ → X) → (ℕ → X) := fun z j => z j j
  have hΦ : Measurable Φ := measurable_pi_iff.2 fun j =>
    (measurable_pi_apply j).comp (measurable_pi_apply j)
  have hQΦ : ∀ᵐ z ∂Q₀, ∀ n, ct n (Φ z) = z n := by
    filter_upwards [hcomp] with z hz n
    have hdiag : ∀ j n, j ≤ n → z n j = z j j := by
      intro j n hjn
      induction n, hjn using Nat.le_induction with
      | base => rfl
      | succ n hjn ih =>
        rw [← ih, ← hz n]
        simp only [ct, if_pos hjn]
    funext j
    by_cases hj : j ≤ n
    · simp only [ct, if_pos hj, Φ]
      exact (hdiag j n hj).symm
    · simp only [ct, if_neg hj, Φ]
      have h1 : z n j = z (n+1) n := by
        conv_lhs => rw [← hz n]
        simp only [ct, if_neg hj]
      rw [← hz n]
      simp only [ct, if_neg hj, ite_self]
  set Q₁ : Measure (ℕ → X) := Q₀.map Φ with hQ₁
  set Q : Measure (ℕ → X) := Q₁.withDensity (fun x => m / (w (x 0) : ℝ≥0∞)) with hQ
  have hdm : Measurable (fun x : ℕ → X => m / (w (x 0) : ℝ≥0∞)) := measurable_const.div hW0m
  have lint_Q : ∀ g : (ℕ → X) → ℝ≥0∞, Measurable g →
      ∫⁻ x, g x ∂Q = ∫⁻ x, m / (w (x 0) : ℝ≥0∞) * g x ∂Q₁ := by
    intro g hg
    rw [hQ, lintegral_withDensity_eq_lintegral_mul _ hdm hg]
    rfl
  have lint_Q₁ : ∀ n (g : (ℕ → X) → ℝ≥0∞), Measurable g → ∫⁻ x, g (ct n x) ∂Q₁ = ∫⁻ t, g t ∂ρ n := by
    intro n g hg
    have h1 : Measurable (fun x : ℕ → X => g (ct n x)) := hg.comp (measurable_ct n)
    rw [hQ₁, lintegral_map h1 hΦ, ← hmarg n, lintegral_map hg (measurable_pi_apply n)]
    refine lintegral_congr_ae ?_
    filter_upwards [hQΦ] with z hz
    rw [hz n]
  have Qct : ∀ n (g : (ℕ → X) → ℝ≥0∞), Measurable g → ∫⁻ x, g (ct n x) ∂Q = ∫⁻ t, g t ∂lam n := by
    intro n g hg
    have h1 : Measurable (fun x : ℕ → X => g (ct n x)) := hg.comp (measurable_ct n)
    have hF : Measurable (fun y : ℕ → X => m / (w (y 0) : ℝ≥0∞) * g y) := hdm.mul hg
    have e : ∀ x : ℕ → X, m / (w (x 0) : ℝ≥0∞) * g (ct n x) =
        (fun y : ℕ → X => m / (w (y 0) : ℝ≥0∞) * g y) (ct n x) := by
      intro x
      have : (ct n x) 0 = x 0 := by simp [ct]
      simp only [this]
    rw [lint_Q _ h1]
    simp only [e]
    rw [lint_Q₁ n _ hF, lint_ρ n _ hF]
    have e' : ∀ t : ℕ → X, (w (t 0) : ℝ≥0∞) * (m / (w (t 0) : ℝ≥0∞) * g t) = m * g t := by
      intro t
      rw [← mul_assoc, ENNReal.mul_div_cancel (hW0 _) ENNReal.coe_ne_top]
    simp only [e']
    rw [lintegral_const_mul _ hg, ← mul_assoc, ENNReal.inv_mul_cancel hm0 hmtop, one_mul]
  have Qeval : ∀ j (g : X → ℝ≥0∞), Measurable g → ∫⁻ x, g (x j) ∂Q = ∫⁻ y, g y ∂ν j := by
    intro j g hg
    have h1 : Measurable (fun t : ℕ → X => g (t j)) := hg.comp (measurable_pi_apply j)
    have e : ∀ x : ℕ → X, g (x j) = (fun t : ℕ → X => g (t j)) (ct j x) := by
      intro x; simp [ct]
    calc ∫⁻ x, g (x j) ∂Q = ∫⁻ x, (fun t : ℕ → X => g (t j)) (ct j x) ∂Q := lintegral_congr e
      _ = ∫⁻ t, g (t j) ∂lam j := Qct j _ h1
      _ = ∫⁻ y, g y ∂ν j := lam_eval j j le_rfl g hg
  refine ⟨Q, fun n => ?_, fun i f hf => ?_⟩
  · refine Measure.ext_of_lintegral _ fun g hg => ?_
    rw [lintegral_map hg (measurable_pi_apply n)]
    exact Qeval n g hg
  obtain ⟨v, hvpos, hvm, hvint⟩ :=
    exists_pos_lintegral_lt_of_sigmaFinite (ν (i+1)) (ε := 1) one_ne_zero
  have hVm : Measurable (fun z => (v z : ℝ≥0∞)) := hvm.coe_nnreal_ennreal
  have hV1 : Measurable (fun x : ℕ → X => (v (x (i+1)) : ℝ≥0∞)) := hVm.comp (measurable_pi_apply _)
  have hV0 : ∀ z, (v z : ℝ≥0∞) ≠ 0 := fun z => by
    simpa using (hvpos z).ne'
  set R : Measure (ℕ → X) := Q.withDensity (fun x => (v (x (i+1)) : ℝ≥0∞)) with hR
  have lint_R : ∀ g : (ℕ → X) → ℝ≥0∞, Measurable g →
      ∫⁻ x, g x ∂R = ∫⁻ x, (v (x (i+1)) : ℝ≥0∞) * g x ∂Q := by
    intro g hg
    rw [hR, lintegral_withDensity_eq_lintegral_mul _ hV1 hg]
    rfl
  have hRfin : IsFiniteMeasure R := by
    refine ⟨?_⟩
    have := lint_R (fun _ => 1) measurable_const
    rw [lintegral_one] at this
    rw [this]
    simp only [mul_one]
    rw [Qeval (i+1) _ hVm]
    exact hvint.trans ENNReal.one_lt_top
  set K : Kernel (ℕ → X) X := (κ i).comap (fun x => x (i+1)) (measurable_pi_apply _) with hK
  have hKm : IsMarkovKernel K := by rw [hK]; infer_instance
  have hinner : ∀ g : (ℕ → X) → ℝ≥0∞, Measurable g →
      Measurable (fun t : ℕ → X => ∫⁻ y, g (sw i t y) ∂κ i (t (i+1))) := by
    intro g hg
    exact Measurable.lintegral_kernel_prod_right (κ := K) (f := fun t y => g (sw i t y))
      (hg.comp (measurable_sw i))
  set M₁ : Measure (ℕ → X) := R.map (fl i) with hM₁
  set M₂ : Measure (ℕ → X) := (R ⊗ₘ K).map (fun a => sw i a.1 a.2) with hM₂
  have lint_M₁ : ∀ g : (ℕ → X) → ℝ≥0∞, Measurable g →
      ∫⁻ x, g x ∂M₁ = ∫⁻ x, (v (x (i+1)) : ℝ≥0∞) * g (fl i x) ∂Q := by
    intro g hg
    have h1 : Measurable (fun x : ℕ → X => g (fl i x)) := hg.comp (measurable_fl i)
    rw [hM₁, lintegral_map hg (measurable_fl i), lint_R _ h1]
  have lint_M₂ : ∀ g : (ℕ → X) → ℝ≥0∞, Measurable g →
      ∫⁻ x, g x ∂M₂ = ∫⁻ x, (v (x (i+1)) : ℝ≥0∞) * ∫⁻ y, g (sw i x y) ∂κ i (x (i+1)) ∂Q := by
    intro g hg
    have h1 : Measurable (fun a : (ℕ → X) × X => g (sw i a.1 a.2)) := hg.comp (measurable_sw i)
    rw [hM₂, lintegral_map hg (measurable_sw i), Measure.lintegral_compProd h1]
    exact lint_R _ (hinner g hg)
  have hM₁fin : IsFiniteMeasure M₁ := by rw [hM₁]; infer_instance
  have hM : M₁ = M₂ := by
    refine ext_ct M₁ M₂ (i+1) fun n hn => ?_
    refine Measure.ext_of_lintegral _ fun φ hφ => ?_
    have hφc : Measurable (fun x : ℕ → X => φ (ct n x)) := hφ.comp (measurable_ct n)
    rw [lintegral_map hφ (measurable_ct n), lintegral_map hφ (measurable_ct n), lint_M₁ _ hφc,
      lint_M₂ _ hφc]
    have hi1 : ∀ x : ℕ → X, (ct n x) (i+1) = x (i+1) := fun x => by simp only [ct, if_pos hn]
    have e1 : ∀ x : ℕ → X, ct n (fl i x) = fl i (ct n x) := by
      intro x
      funext j
      have hin : i ≤ n := by omega
      by_cases hj : j ≤ i
      · have h1 : j ≤ n := by omega
        simp only [ct, fl, if_pos hj, if_pos h1, if_pos hin]
      · by_cases h2 : j ≤ n
        · simp only [ct, fl, if_neg hj, if_pos h2]
        · have h3 : ¬ n ≤ i := by omega
          simp only [ct, fl, if_neg hj, if_neg h2, if_neg h3]
    have e2 : ∀ (x : ℕ → X) (y : X), ct n (sw i x y) = sw i (ct n x) y := by
      intro x y
      funext j
      by_cases hj : j ≤ i
      · have h1 : j ≤ n := by omega
        simp only [ct, sw, if_pos hj, if_pos h1]
      · by_cases h2 : j ≤ n
        · simp only [ct, sw, if_neg hj, if_pos h2]
        · have h3 : ¬ n ≤ i := by omega
          simp only [ct, sw, if_neg hj, if_neg h2, if_neg h3]
    have hF1 : Measurable (fun t : ℕ → X => (v (t (i+1)) : ℝ≥0∞) * φ (fl i t)) :=
      hV1.mul (hφ.comp (measurable_fl i))
    have hF2 : Measurable (fun t : ℕ → X => (v (t (i+1)) : ℝ≥0∞) *
        ∫⁻ y, φ (sw i t y) ∂κ i (t (i+1))) := hV1.mul (hinner φ hφ)
    have a1 : ∫⁻ x, (v (x (i+1)) : ℝ≥0∞) * φ (ct n (fl i x)) ∂Q =
        ∫⁻ t, (v (t (i+1)) : ℝ≥0∞) * φ (fl i t) ∂lam n := by
      rw [← Qct n _ hF1]
      refine lintegral_congr fun x => ?_
      simp only [e1, hi1]
    have a2 : ∫⁻ x, (v (x (i+1)) : ℝ≥0∞) * ∫⁻ y, φ (ct n (sw i x y)) ∂κ i (x (i+1)) ∂Q =
        ∫⁻ t, (v (t (i+1)) : ℝ≥0∞) * ∫⁻ y, φ (sw i t y) ∂κ i (t (i+1)) ∂lam n := by
      rw [← Qct n _ hF2]
      refine lintegral_congr fun x => ?_
      simp only [e2, hi1]
    rw [a1, a2, lint_lam n _ hF1, lint_lam n _ hF2]
    refine lintegral_congr fun z => ?_
    have hg : Measurable (fun t : ℕ → X => (v (t (i+1)) : ℝ≥0∞) * φ t) := hV1.mul hφ
    have := path_step κ i n hn z _ hg
    have f1 : ∀ t : ℕ → X, (fl i t) (i+1) = t (i+1) := fun t => by
      simp only [fl, if_neg (show ¬ i+1 ≤ i by omega)]
    have f2 : ∀ (t : ℕ → X) (y : X), (sw i t y) (i+1) = t (i+1) := fun t y => by
      simp only [sw, if_neg (show ¬ i+1 ≤ i by omega)]
    simp only [f1, f2] at this
    rw [this]
    refine lintegral_congr fun t => ?_
    exact lintegral_const_mul _ (hφ.comp (measurable_sw_right i t))
  set F₀ : (ℕ → X) → ℝ≥0∞ := fun x => f (fun k => x (i+1+k), x i) * ((v (x (i+1)) : ℝ≥0∞))⁻¹ with hF₀
  have htail : Measurable (fun x : ℕ → X => fun k => x (i+1+k)) :=
    measurable_pi_iff.2 fun k => measurable_pi_apply _
  have hF₀m : Measurable F₀ := (hf.comp (htail.prodMk (measurable_pi_apply i))).mul hV1.inv
  have hcancel : ∀ (z : X) (a : ℝ≥0∞), (v z : ℝ≥0∞) * (a * (v z : ℝ≥0∞)⁻¹) = a := by
    intro z a
    rw [mul_comm a, ← mul_assoc, ENNReal.mul_inv_cancel (hV0 z) ENNReal.coe_ne_top, one_mul]
  have s1 : ∀ x : ℕ → X, (fun k => (fl i x) (i+1+k)) = fun k => x (i+1+k) := by
    intro x; funext k
    simp only [fl, if_neg (show ¬ i+1+k ≤ i by omega)]
  have s2 : ∀ (x : ℕ → X) (y : X), (fun k => (sw i x y) (i+1+k)) = fun k => x (i+1+k) := by
    intro x y; funext k
    simp only [sw, if_neg (show ¬ i+1+k ≤ i by omega)]
  have s3 : ∀ x : ℕ → X, (fl i x) i = x i := fun x => by simp [fl]
  have s4 : ∀ x : ℕ → X, (fl i x) (i+1) = x (i+1) := fun x => by
    simp only [fl, if_neg (show ¬ i+1 ≤ i by omega)]
  have s5 : ∀ (x : ℕ → X) (y : X), (sw i x y) i = y := fun x y => by simp [sw]
  have s6 : ∀ (x : ℕ → X) (y : X), (sw i x y) (i+1) = x (i+1) := fun x y => by
    simp only [sw, if_neg (show ¬ i+1 ≤ i by omega)]
  have key := congrArg (fun P : Measure (ℕ → X) => ∫⁻ x, F₀ x ∂P) hM
  simp only [lint_M₁ F₀ hF₀m, lint_M₂ F₀ hF₀m] at key
  have k1 : ∀ x : ℕ → X, (v (x (i+1)) : ℝ≥0∞) * F₀ (fl i x) = f (fun k => x (i+1+k), x i) := by
    intro x
    simp only [hF₀, s1, s3, s4, hcancel]
  have k2 : ∀ x : ℕ → X, (v (x (i+1)) : ℝ≥0∞) * ∫⁻ y, F₀ (sw i x y) ∂κ i (x (i+1)) =
      ∫⁻ y, f (fun k => x (i+1+k), y) ∂κ i (x (i+1)) := by
    intro x
    have hfm : Measurable (fun y : X => f (fun k => x (i+1+k), y)) := hf.comp measurable_prodMk_left
    simp only [hF₀, s2, s5, s6]
    rw [lintegral_mul_const _ hfm, hcancel]
  simp only [k1, k2] at key
  exact key

/-! ## Conditional laws and growth -/

theorem markov_version {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Nonempty Y] (ν : Measure X)
    (K : X → Measure Y) (hK : AEMeasurable K ν) (hp : ∀ᵐ x ∂ν, IsProbabilityMeasure (K x)) :
    ∃ κ : Kernel X Y, IsMarkovKernel κ ∧ ∀ᵐ x ∂ν, κ x = K x := by
  have hm := hK.measurable_mk
  have hs : MeasurableSet {x | hK.mk K x univ = 1} :=
    ((Measure.measurable_coe MeasurableSet.univ).comp hm) (measurableSet_singleton 1)
  let κ : Kernel X Y :=
    ⟨fun x => if hK.mk K x univ = 1 then hK.mk K x else Measure.dirac (Classical.arbitrary Y),
      Measurable.ite hs hm measurable_const⟩
  have hκ : ∀ x, κ x = if hK.mk K x univ = 1 then hK.mk K x else Measure.dirac (Classical.arbitrary Y) :=
    fun _ => rfl
  refine ⟨κ, ⟨fun x => ⟨?_⟩⟩, ?_⟩
  · rw [hκ]
    split_ifs with h
    · exact h
    · exact measure_univ
  · filter_upwards [hK.ae_eq_mk, hp] with x hx hpx
    rw [hκ, ← hx, if_pos hpx.measure_univ]

theorem setLintegral_law {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X] (P : Measure Ω) (F : Ω → X)
    (hF : AEMeasurable F P) (g : X → ℝ≥0∞) (hg : AEMeasurable g (P.map F)) (A : Set X) (hA : MeasurableSet A) :
    ∫⁻ x in A, g x ∂P.map F = ∫⁻ ω in F ⁻¹' A, g (F ω) ∂P := by
  have h1 : (P.map F).restrict A = (P.restrict (F ⁻¹' A)).map F :=
    Measure.restrict_map_of_aemeasurable hF hA
  have h2 : AEMeasurable g ((P.restrict (F ⁻¹' A)).map F) := h1 ▸ hg.restrict
  rw [h1, lintegral_map' h2 hF.restrict]

theorem given_unique {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace.CountablyGenerated Y] [Nonempty Y] (P : Measure Ω) (F : Ω → X) (G : Ω → Y)
    (K₁ K₂ : X → Measure Y) [IsFiniteMeasure (P.map F)] (h₁ : Given P F G K₁) (h₂ : Given P F G K₂) :
    ∀ᵐ x ∂P.map F, K₁ x = K₂ x := by
  obtain ⟨κ₁, hm₁, e₁⟩ := markov_version _ K₁ h₁.2.2.1 h₁.2.2.2.1
  obtain ⟨κ₂, hm₂, e₂⟩ := markov_version _ K₂ h₂.2.2.1 h₂.2.2.2.1
  have key : ∀ (K : X → Measure Y) (κ : Kernel X Y) [IsMarkovKernel κ], Given P F G K →
      (∀ᵐ x ∂P.map F, κ x = K x) → ∀ (A : Set X) (B : Set Y), MeasurableSet A → MeasurableSet B →
      (P.map F ⊗ₘ κ) (A ×ˢ B) = P {ω | F ω ∈ A ∧ G ω ∈ B} := by
    intro K κ _ h e A B hA hB
    have hKB : AEMeasurable (fun x => K x B) (P.map F) :=
      (Measure.measurable_coe hB).comp_aemeasurable h.2.2.1
    rw [Measure.compProd_apply_prod hA hB, h.2.2.2.2 A B hA hB,
      ← setLintegral_law P F h.1 _ hKB A hA]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [e] with x hx
    rw [hx]
  have heq : P.map F ⊗ₘ κ₁ = P.map F ⊗ₘ κ₂ := by
    refine Measure.ext_prod fun {A B} hA hB => ?_
    rw [key K₁ κ₁ h₁ e₁ A B hA hB, key K₂ κ₂ h₂ e₂ A B hA hB]
  have := Kernel.ae_eq_of_compProd_eq heq
  filter_upwards [this, e₁, e₂] with x hx h1 h2
  rw [← h1, ← h2, hx]

theorem given_bind {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] (P : Measure Ω)
    (F : Ω → X) (G : Ω → Y) (K : X → Measure Y) (h : Given P F G K) : P.map G = (P.map F).bind K := by
  ext B hB
  rw [Measure.bind_apply hB h.2.2.1, Measure.map_apply_of_aemeasurable h.2.1 hB]
  have hKB : AEMeasurable (fun x => K x B) (P.map F) :=
    (Measure.measurable_coe hB).comp_aemeasurable h.2.2.1
  have := h.2.2.2.2 univ B MeasurableSet.univ hB
  rw [← setLintegral_law P F h.1 _ hKB univ MeasurableSet.univ, Measure.restrict_univ] at this
  simp only [mem_univ, true_and] at this
  exact this

theorem ae_of_bind {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (m : Measure X) (K : X → Measure Y)
    (hK : AEMeasurable K m) {P : Y → Prop} (h : ∀ᵐ y ∂m.bind K, P y) : ∀ᵐ x ∂m, ∀ᵐ y ∂K x, P y := by
  obtain ⟨N, hsub, hN, h0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  rw [Measure.bind_apply hN hK,
    lintegral_eq_zero_iff' (by exact (Measure.measurable_coe hN).comp_aemeasurable hK)] at h0
  filter_upwards [h0] with x hx
  exact ae_iff.2 (measure_mono_null hsub hx)

/-- Growth to `u` is growth to `s₁` followed by growth to `u` (from `grows` and `restarts`). -/
theorem growth_semigroup (p : PairParameters) (I : AnnularCut) (s₁ u : ℝ)
    [IsProbabilityMeasure (I.gaussian p)]
    (hF : I.grows p s₁ (I.unselectedGrowth p s₁)) (hG : I.grows p u (I.unselectedGrowth p u))
    (hr : I.restarts p s₁) (hu : u ∈ Ioo 0 s₁)
    (hJ : ∀ᵐ J ∂I.growthLaw p s₁, J.separated ∧ J.grows p u (J.unselectedGrowth p u))
    (B : Set AnnularCut) (hB : MeasurableSet B) :
    I.growthLaw p u B = ∫⁻ J, J.growthLaw p u B ∂I.growthLaw p s₁ := by
  have : StandardBorelSpace (Fld I.window) := LQGMetric.standardBorelSpace_distOn I.window
  have : Nonempty (Fld I.window) := ⟨0⟩
  obtain ⟨K₁, hK₁, hR₁⟩ := hF.2.2
  obtain ⟨K₂, hK₂, hR₂⟩ := hr.2 u hu
  have hfin : IsFiniteMeasure ((I.gaussian p).map (I.unselectedGrowth p s₁)) := inferInstance
  have h12 := given_unique _ _ _ K₁ K₂ hK₁ hK₂
  have hbind := given_bind _ _ _ K₂ hK₂
  rw [Measure.map_id] at hbind
  have hGm : AEMeasurable (I.unselectedGrowth p u) (I.gaussian p) := hG.1
  have hae : ∀ᵐ J ∂I.growthLaw p s₁, ∀ᵐ h ∂K₂ J,
      I.unselectedGrowth p u h = hGm.mk (I.unselectedGrowth p u) h := by
    have h0 := hGm.ae_eq_mk
    generalize hGm.mk (I.unselectedGrowth p u) = g at h0 ⊢
    rw [hbind] at h0
    exact ae_of_bind _ K₂ hK₂.2.2.1 h0
  have hL : I.growthLaw p u B = ∫⁻ J, K₂ J (hGm.mk (I.unselectedGrowth p u) ⁻¹' B) ∂I.growthLaw p s₁ := by
    have hB' := hGm.measurable_mk hB
    unfold AnnularCut.growthLaw
    rw [Measure.map_congr hGm.ae_eq_mk, Measure.map_apply hGm.measurable_mk hB]
    refine (congrArg (fun m : Measure (Fld I.window) =>
      m (hGm.mk (I.unselectedGrowth p u) ⁻¹' B)) hbind).trans ?_
    exact Measure.bind_apply hB' hK₂.2.2.1
  rw [hL]
  refine lintegral_congr_ae ?_
  have h12' : ∀ᵐ J ∂I.growthLaw p s₁, K₁ J = K₂ J := h12
  have hR₁' : ∀ᵐ J ∂I.growthLaw p s₁, HasLawOn (K₁ J) (restrictField J.window) (J.gaussian p) ∧
      (J.separated → J.twoGraphs p (J.experiment p)) := hR₁
  have hR₂' : ∀ᵐ J ∂I.growthLaw p s₁, J.separated →
      ∀ᵐ h ∂K₂ J, I.unselectedGrowth p u h = J.unselectedGrowth p u (restrictField J.window h) := hR₂
  filter_upwards [hJ, h12', hR₁', hR₂', hae] with J hJJ h12J h1J h2J haeJ
  have hlaw : HasLawOn (K₂ J) (restrictField J.window) (J.gaussian p) := h12J ▸ h1J.1
  have hFJ : AEMeasurable (J.unselectedGrowth p u) ((K₂ J).map (restrictField J.window)) := by
    rw [hlaw.2]; exact hJJ.2.1
  have hcomp : AEMeasurable (J.unselectedGrowth p u ∘ restrictField J.window) (K₂ J) :=
    hFJ.comp_aemeasurable hlaw.1
  have e : J.growthLaw p u = (K₂ J).map (J.unselectedGrowth p u ∘ restrictField J.window) := by
    unfold AnnularCut.growthLaw
    rw [← hlaw.2, AEMeasurable.map_map_of_aemeasurable hFJ hlaw.1]
  rw [e, Measure.map_apply_of_aemeasurable hcomp hB]
  refine measure_congr ?_
  filter_upwards [h2J hJJ.1, haeJ] with h h2 h3
  change (hGm.mk (I.unselectedGrowth p u) h ∈ B) =
    (J.unselectedGrowth p u (restrictField J.window h) ∈ B)
  rw [← h3, h2]

/-! ## Geometry and the slope -/

theorem cut_geometry (M : OuterObservation) (hM : M.good) (I : AnnularCut) (hI : I.marked) (hIM : I.outer = M)
    (hd : Metric.diam ((localCoord (InverseOn M.diskChart disc)) '' (pt ⁻¹' I.fill)) ≤
      8*Real.exp (-I.modulus)) :
    pt 0 ∈ I.fill ∧ I.fill ⊆ M.region ∧
      ∀ z ∈ I.fill, ∃ v : ℂ, v ∈ D ∧ ‖v‖ ≤ 8*Real.exp (-I.modulus) ∧ M.diskChart (pt v) = z := by
  obtain ⟨-, hsub, -, -, -, -, -, ⟨e, he, hstub, -⟩, -⟩ := hI
  rw [hIM] at hsub
  have hbij : BijOn M.diskChart disc M.region := hM.2.2.2.1.1.2.2.1
  have hpole : pole ∉ M.region := by
    intro h
    have h1 : pole ∈ (M.paths.1.trace ∪ M.paths.2.trace)ᶜ :=
      connectedComponentIn_subset _ _ h
    exact h1 (Or.inl ⟨1, ⟨zero_le_one, le_rfl⟩, hM.1⟩)
  have h0 : pt 0 ∈ I.fill := by
    have h1 : pt 0 ∈ I.stub.trace := by
      rw [hstub]
      exact ⟨0, ⟨le_rfl, zero_le_one⟩, N27_1.PrefixState.start_prefixTo he I.time⟩
    intro h2
    exact (connectedComponentIn_subset _ _ h2) h1
  have h0D : (0 : ℂ) ∈ D := Metric.mem_ball_self zero_lt_one
  have key : ∀ z ∈ I.fill, ∃ v : ℂ, v ∈ D ∧ M.diskChart (pt v) = z ∧
      v ∈ (localCoord (InverseOn M.diskChart disc)) '' (pt ⁻¹' I.fill) := by
    intro z hz
    have hzp : z ≠ pole := fun h => hpole (h ▸ hsub hz)
    obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 hzp
    obtain ⟨x, hx, hfx⟩ := hbij.surjOn (hsub hz)
    obtain ⟨v, hv, rfl⟩ := hx
    refine ⟨v, hv, hfx, w, ?_, ?_⟩
    · change pt w ∈ I.fill
      rw [show pt w = z from hw]; exact hz
    · have hex : ∃ x, x ∈ disc ∧ M.diskChart x = pt w :=
        ⟨pt v, ⟨v, hv, rfl⟩, hfx.trans hw.symm⟩
      have hsp := Classical.epsilon_spec hex
      have hinv : InverseOn M.diskChart disc (pt w) = pt v :=
        hbij.injOn hsp.1 ⟨v, hv, rfl⟩ (hsp.2.trans (hw.trans hfx.symm))
      change value (InverseOn M.diskChart disc (pt w)) = v
      rw [hinv]
      rfl
  have hbdd : Bornology.IsBounded ((localCoord (InverseOn M.diskChart disc)) '' (pt ⁻¹' I.fill)) := by
    refine (Metric.isBounded_ball (x := (0 : ℂ)) (r := 1)).subset ?_
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨x, hx, hfx⟩ := hbij.surjOn (hsub hw)
    have hex : ∃ x, x ∈ disc ∧ M.diskChart x = pt w := ⟨x, hx, hfx⟩
    have hsp := Classical.epsilon_spec hex
    obtain ⟨v, hv, hv'⟩ := hsp.1
    change value (InverseOn M.diskChart disc (pt w)) ∈ D
    rw [show InverseOn M.diskChart disc (pt w) = pt v from hv'.symm]
    exact hv
  have h0S : (0 : ℂ) ∈ (localCoord (InverseOn M.diskChart disc)) '' (pt ⁻¹' I.fill) := by
    obtain ⟨v, hv, hfv, hvS⟩ := key _ h0
    have : pt v = pt 0 := hbij.injOn ⟨v, hv, rfl⟩ ⟨0, h0D, rfl⟩ (hfv.trans hM.2.2.1.symm)
    rwa [OnePoint.coe_injective this] at hvS
  refine ⟨h0, hsub, fun z hz => ?_⟩
  obtain ⟨v, hv, hfv, hvS⟩ := key z hz
  refine ⟨v, hv, ?_, hfv⟩
  have := (Metric.dist_le_diam_of_mem hbdd hvS h0S).trans hd
  rwa [dist_zero_right] at this

theorem measurable_stepSum (l : List (ℝ × ℝ)) :
    Measurable (fun x : ℝ => (l.map fun m => if m.1 ≤ x then m.2 else 0).sum) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (Measurable.ite measurableSet_Ici measurable_const measurable_const).add ih

theorem slope_aemeasurable (hEdge : EdgeAngleBorel) (p : PairParameters) (M : OuterObservation)
    (lam' : Measure AnnularCut) [IsFiniteMeasure lam'] (h : ∀ᵐ I ∂lam', I.marked ∧ I.outer = M) :
    AEMeasurable (fun I : AnnularCut => I.slope p) lam' := by
  obtain ⟨θ, hθm, hθ⟩ := hEdge lam' inferInstance (h.mono fun I hI => hI.1)
  have hfl : Measurable (fun a : AnnularCut × ℝ => ((⌊a.2/fullTurn⌋ : ℤ) : ℝ)) :=
    (measurable_from_top (f := fun n : ℤ => (n : ℝ))).comp
      (Int.measurable_floor.comp (measurable_snd.div_const _))
  have hy' : Measurable (fun a : AnnularCut × ℝ => a.2 - fullTurn*((⌊a.2/fullTurn⌋ : ℤ) : ℝ)) :=
    measurable_snd.sub (measurable_const.mul hfl)
  let gR : AnnularCut × ℝ → ℝ := fun a =>
    (if a.2 - fullTurn*((⌊a.2/fullTurn⌋ : ℤ) : ℝ) ∈ Ioo 0 fullTurn then
      (M.boundary).value (θ (a.1, a.2 - fullTurn*((⌊a.2/fullTurn⌋ : ℤ) : ℝ))) else 0)
      - ((⌊a.2/fullTurn⌋ : ℤ) : ℝ)*p.r + AnnularCut.γ p*a.2
  have hgR : Measurable gR := by
    refine ((Measurable.ite (hy' measurableSet_Ioo) ?_ measurable_const).sub
      (hfl.mul_const _)).add (measurable_const.mul measurable_snd)
    exact (measurable_stepSum M.jumps).comp (hθm.comp (measurable_fst.prodMk hy'))
  have hfl2 : Measurable (fun a : AnnularCut × ℝ => ((⌊(a.2-a.1.driver)/fullTurn⌋ : ℤ) : ℝ)) :=
    (measurable_from_top (f := fun n : ℤ => (n : ℝ))).comp (Int.measurable_floor.comp
      ((measurable_snd.sub (cut_driver.comp measurable_fst)).div_const _))
  let gL : AnnularCut × ℝ → ℝ := fun a =>
    (-π*chi p.q/2) + (if a.2 - fullTurn*((⌊(a.2-a.1.driver)/fullTurn⌋ : ℤ) : ℝ) < a.1.force
      then -lam p.q else lam p.q-p.r) - ((⌊(a.2-a.1.driver)/fullTurn⌋ : ℤ) : ℝ)*p.r + AnnularCut.γ p*a.2
  have hgL : Measurable gL := by
    refine ((measurable_const.add (Measurable.ite ?_ measurable_const measurable_const)).sub
      (hfl2.mul_const _)).add (measurable_const.mul measurable_snd)
    exact measurableSet_lt (measurable_snd.sub (measurable_const.mul hfl2))
      (cut_force.comp measurable_fst)
  have hint : ∀ g : AnnularCut × ℝ → ℝ, Measurable g →
      Measurable (fun I : AnnularCut => AnnularCut.bankMean (fun y => g (I, y))) := by
    intro g hg
    have h2 : (0:ℝ) ≤ fullTurn := by
      unfold fullTurn; positivity
    simp only [AnnularCut.bankMean, intervalIntegral.integral_of_le h2]
    exact (hg.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Ioc (0:ℝ) fullTurn))).measurable.div_const _
  refine ⟨fun I => (AnnularCut.bankMean (fun y => gL (I, y)) - AnnularCut.bankMean (fun y => gR (I, y)))/I.modulus,
    ((hint gL hgL).sub (hint gR hgR)).div cut_modulus, ?_⟩
  filter_upwards [h, hθ] with I hI hIθ
  have eL : (fun y => AnnularCut.leftHeight p I y+AnnularCut.γ p*y) = fun y => gL (I, y) := rfl
  have eR : (fun y => AnnularCut.rightHeight p I y+AnnularCut.γ p*y) = fun y => gR (I, y) := by
    funext y
    simp only [AnnularCut.rightHeight, AnnularCut.rightBank, gR, hIθ, hI.2]
  unfold AnnularCut.slope
  rw [eL, eR]

theorem normal_map (μ : Measure ℝ) (v : ℝ) (h : NormalAt μ 0 v) : μ = gaussianReal 0 v.toNNReal := by
  have := h.1
  refine Measure.ext_of_charFun ?_
  funext t
  have h1 := h.2.2 t
  rw [charFun_apply_real, charFun_gaussianReal]
  have h2 : ∀ x : ℝ, Complex.exp (t * x * Complex.I) = cis (t*x) := by
    intro x
    unfold cis
    push_cast
    ring_nf
  simp only [h2, h1, charGaussian]
  congr 1
  rw [Real.coe_toNNReal _ h.2.1]
  push_cast
  ring

/-! ## The root -/

theorem n80_4_of (h79 : N79_1) (h801 : N80_1) (h802 : N80_2) (h803 : N80_3) (hEnt : Entrance)
    (p : PairParameters) (M : OuterObservation) (hp : p.good) (hM : M.good) (hm : M.matched p)
    (hLaw : LawCode p) (hExt : LawCode p → FieldExtension p) (hEdge : EdgeAngleBorel) (hGau : GaussianProb p) :
    ∃ s₀ : ℝ, ∀ (s : ℕ → ℝ) (μ : ℕ → Measure AnnularCut), s₀ ≤ s 0 →
      selectedTransitions p M s μ →
      ∃ R : Measure (markedHistory M), unselectedEntrance p M s μ R ∧
        ∃! ζ : Measure ℝ, (∀ c : ℝ, ζ (Icc (-c) c) < ⊤) ∧
          gaussianSteps p s ζ (R.map Prod.fst) := by
  have : StandardBorelSpace AnnularCut := cut_standard
  have : StandardBorelSpace OuterObservation := outer_standard
  obtain ⟨c1, s1, -, hfill⟩ := (h801 p hp M hM hm).1
  have h802' := h802 p hp M hM hm (1/2) ⟨by norm_num, by norm_num⟩
  obtain ⟨s2, -, h2⟩ := h802'
  obtain ⟨s3, h3⟩ := h803 p hp M hM hm
  have hne : Nonempty (Measure AnnularCut) := ⟨0⟩
  obtain ⟨c0, hc0⟩ := level_bound (Classical.ofNonempty : Measure AnnularCut)
  refine ⟨max (max (max s1 (s2+1)) (max s3 (max (Real.log 16 + 1) 1))) c0, fun s μ hs0 hsel => ?_⟩
  obtain ⟨hsmono, hstop, hμ, htrans⟩ := hsel
  simp only [max_le_iff] at hs0
  obtain ⟨⟨⟨hs1, hs2⟩, hs3, hs4, hs5⟩, hsc⟩ := hs0
  have hle : ∀ n, s 0 ≤ s n := fun n => hsmono.monotone (Nat.zero_le n)
  have hspos : ∀ n, 0 < s n := fun n => lt_of_lt_of_le one_pos (hs5.trans (hle n))
  have hμp : ∀ n, IsProbabilityMeasure (μ n) := fun n => (hμ n).1
  have hμae : ∀ n, ∀ᵐ I ∂μ n, I.marked ∧ I.separated ∧ I.outer = M ∧ I.modulus = s n ∧
      0 < I.successProbability p ∧
      ∀ i < n, ∀ᵐ J ∂I.growthLaw p (s i), J.marked ∧ J.separated := fun n => (hμ n).2
  have hmatched : ∀ I : AnnularCut, I.outer = M → I.outer.matched p := fun I h => h ▸ hm
  -- growth measurability
  obtain ⟨I₀, h₀⟩ := (hμae 0).exists
  have hgm : AnnularCut.growthMeasurable p :=
    (h79 p I₀ hp h₀.1 h₀.2.1 (hmatched _ h₀.2.2.1)).2.2.2.2.2.2.1
  have meas : ∀ (lam' : Measure AnnularCut) [IsFiniteMeasure lam'] (c : ℝ), 0 < c →
      (∀ᵐ I ∂lam', I.marked ∧ I.separated ∧ I.outer = M ∧ c < I.modulus) →
      AEMeasurable (fun I => I.growthLaw p c) lam' ∧
        AEMeasurable (fun I => I.successProbability p) lam' := by
    intro lam' _ c hc hae
    have he : MeasurableEmbedding (fun I : AnnularCut => (I, c)) := measurableEmbedding_prod_mk_right c
    have h1 := hgm (lam'.map (fun I => (I, c))) inferInstance (by
      rw [he.ae_map_iff]
      filter_upwards [hae] with I hI
      exact ⟨hI.1, hI.2.1, hmatched _ hI.2.2.1, hc, hI.2.2.2⟩)
    exact ⟨he.aemeasurable_map_iff.1 h1.1, he.aemeasurable_map_iff.1 h1.2⟩
  have gauss : ∀ (lam' : Measure AnnularCut) [IsFiniteMeasure lam'],
      (∀ᵐ I ∂lam', I.marked ∧ I.separated ∧ I.outer = M) →
      ∀ᵐ I ∂lam', IsProbabilityMeasure (I.gaussian p) := fun lam' _ hae =>
    hGau lam' inferInstance (hae.mono fun I h => ⟨h.1, h.2.1, hmatched _ h.2.2⟩)
  have hμg : ∀ n, ∀ᵐ I ∂μ n, IsProbabilityMeasure (I.gaussian p) := fun n =>
    gauss (μ n) ((hμae n).mono fun I h => ⟨h.1, h.2.1, h.2.2.1⟩)
  have hHμ : ∀ n, AEMeasurable (fun I => I.successProbability p) (μ n) := by
    intro n
    refine (meas (μ n) (s n/2) (half_pos (hspos n)) ((hμae n).mono fun I h => ?_)).2
    exact ⟨h.1, h.2.1, h.2.2.1, by rw [h.2.2.2.1]; exact half_lt_self (hspos n)⟩
  have hKμ : ∀ i n, i < n → AEMeasurable (fun I => I.growthLaw p (s i)) (μ n) := by
    intro i n hin
    refine (meas (μ n) (s i) (hspos i) ((hμae n).mono fun I h => ?_)).1
    exact ⟨h.1, h.2.1, h.2.2.1, by rw [h.2.2.2.1]; exact hsmono hin⟩
  have hHle : ∀ n, ∀ᵐ I ∂μ n, I.successProbability p ≤ 1 := by
    intro n
    filter_upwards [hμg n] with I hI
    unfold AnnularCut.successProbability
    exact prob_le_one
  obtain ⟨ν, hν⟩ : ∃ ν : ℕ → Measure AnnularCut, ν = fun n => removeSelection p (μ n) := ⟨_, rfl⟩
  have hνd : ∀ n, ν n = (μ n).withDensity (fun I => (I.successProbability p)⁻¹) := fun n => by
    rw [hν]; rfl
  have hνμ : ∀ n, ν n ≪ μ n := fun n => by
    rw [hνd]; exact withDensity_absolutelyContinuous _ _
  have hμν : ∀ n, μ n ≪ ν n := by
    intro n
    rw [hνd]
    refine withDensity_absolutelyContinuous' (hHμ n).inv ?_
    filter_upwards [hHle n] with I hI
    exact ENNReal.inv_ne_zero.2 (hI.trans_lt ENNReal.one_lt_top).ne
  have hνσ : ∀ n, SigmaFinite (ν n) := by
    intro n
    rw [hνd]
    refine SigmaFinite.withDensity_of_ne_top ?_
    filter_upwards [hμae n] with I hI
    exact ENNReal.inv_ne_top.2 hI.2.2.2.2.1.ne'
  have lint_ν : ∀ n (g : AnnularCut → ℝ≥0∞), AEMeasurable g (μ n) →
      ∫⁻ I, g I ∂ν n = ∫⁻ I, (I.successProbability p)⁻¹ * g I ∂μ n := by
    intro n g hg
    have hHi : AEMeasurable (fun I => (I.successProbability p)⁻¹) (μ n) := (hHμ n).inv
    rw [hνd, lintegral_withDensity_eq_lintegral_mul₀ hHi hg]
    rfl
  -- the cuts grown from a cut of level n
  have hG : ∀ n, ∀ᵐ I ∂μ n, ∀ i < n, IsProbabilityMeasure (I.growthLaw p (s i)) ∧
      ∀ᵐ J ∂I.growthLaw p (s i), (J.marked ∧ J.separated ∧ J.outer = M ∧ J.modulus = s i) ∧
        I.stub.StrictPrefix J.stub := by
    intro n
    filter_upwards [hμae n, hμg n] with I hI hIg i hin
    have hsi : s i ∈ Ioo 0 I.modulus := ⟨hspos i, by rw [hI.2.2.2.1]; exact hsmono hin⟩
    have hgr := ((h79 p I hp hI.1 hI.2.1 (hmatched _ hI.2.2.1)).2.2.2.2.2.2.2 (s i) hsi).1
    have hprob : IsProbabilityMeasure (I.growthLaw p (s i)) :=
      (Measure.isProbabilityMeasure_map_iff hgr.1).2 hIg
    refine ⟨hprob, ?_⟩
    have hS : MeasurableSet {J : AnnularCut | J.outer = M ∧ J.modulus = s i ∧ I.stub.StrictPrefix J.stub} := by
      refine (cut_outer (measurableSet_singleton M)).inter
        ((cut_modulus (measurableSet_singleton (s i))).inter ?_)
      exact (measurable_const.prodMk cut_stub :
        Measurable (fun J : AnnularCut => (I.stub, J.stub))) measurable_strictPrefix
    have h4 : ∀ᵐ J ∂I.growthLaw p (s i),
        J.outer = M ∧ J.modulus = s i ∧ I.stub.StrictPrefix J.stub := by
      unfold AnnularCut.growthLaw
      rw [ae_map_iff hgr.1 hS]
      filter_upwards [hgr.2.1] with h hh
      obtain ⟨A, -, hA⟩ := hh
      exact ⟨hA.1.trans hI.2.2.1, hA.2.2.1, hA.2.2.2.2.1⟩
    filter_upwards [h4, hI.2.2.2.2.2 i hin] with J hJ hJ'
    exact ⟨⟨hJ'.1, hJ'.2, hJ.1, hJ.2.1⟩, hJ.2.2⟩
  have hHpos : ∀ I : AnnularCut, I.marked → I.separated → I.outer = M → 0 < I.successProbability p :=
    fun I h1 h2 h3 => (h79 p I hp h1 h2 (hmatched _ h3)).2.2.1
  have hbindν : ∀ i n, i < n → ν i = (ν n).bind (fun I => I.growthLaw p (s i)) := by
    intro i n hin
    have htr := htrans i n hin
    have hK' : AEMeasurable (fun I : AnnularCut => (I.growthLaw p (s i)).withDensity
        (fun J => J.successProbability p / I.successProbability p)) (μ n) := by
      -- were this kernel not measurable, `μ i` would be the fixed value of `bind`, carried on another level
      by_contra hnk
      have : IsProbabilityMeasure (μ n) := hμp n
      have hfix : μ i = (Classical.ofNonempty : Measure AnnularCut) :=
        htr.trans (bind_fixed (μ n) _ (IsProbabilityMeasure.ne_zero _) hnk)
      have h1 : s i < c0 := hc0 (s i) (by rw [← hfix]; exact hμp i)
        (by rw [← hfix]; exact (hμae i).mono fun I h => h.2.2.2.1)
      exact absurd (hsc.trans (hle i)) (not_le.2 h1)
    refine Measure.ext_of_lintegral _ fun g hg => ?_
    have hKν : AEMeasurable (fun I => I.growthLaw p (s i)) (ν n) := (hKμ i n hin).mono_ac (hνμ n)
    rw [Measure.lintegral_bind hKν hg.aemeasurable, lint_ν i g hg.aemeasurable,
      lint_ν n (fun I => ∫⁻ J, g J ∂I.growthLaw p (s i))
        ((Measure.measurable_lintegral hg).comp_aemeasurable (hKμ i n hin))]
    have hfm : AEMeasurable (fun J : AnnularCut => (J.successProbability p)⁻¹ * g J) (μ i) :=
      (hHμ i).inv.mul hg.aemeasurable
    have hfm' := hfm
    rw [htr] at hfm'
    conv_lhs => rw [htr]
    rw [Measure.lintegral_bind hK' hfm']
    refine lintegral_congr_ae ?_
    filter_upwards [hG n, hμae n] with I hI hIa
    obtain ⟨hprob, hJ⟩ := hI i hin
    have hJ3 : ∀ᵐ J ∂I.growthLaw p (s i), J.marked ∧ J.separated ∧ J.outer = M :=
      hJ.mono fun J h => ⟨h.1.1, h.1.2.1, h.1.2.2.1⟩
    have hHK : AEMeasurable (fun J => J.successProbability p) (I.growthLaw p (s i)) := by
      refine (meas _ (s i/2) (half_pos (hspos i)) (hJ.mono fun J h => ?_)).2
      exact ⟨h.1.1, h.1.2.1, h.1.2.2.1, by rw [h.1.2.2.2]; exact half_lt_self (hspos i)⟩
    have hH0 : I.successProbability p ≠ 0 := hIa.2.2.2.2.1.ne'
    have hf1 : AEMeasurable (fun J => J.successProbability p / I.successProbability p)
        (I.growthLaw p (s i)) := hHK.div_const _
    have hg1 : AEMeasurable (fun J => (J.successProbability p)⁻¹ * g J) (I.growthLaw p (s i)) :=
      hHK.inv.mul hg.aemeasurable
    rw [lintegral_withDensity_eq_lintegral_mul₀ hf1 hg1]
    rw [← lintegral_const_mul _ hg]
    refine lintegral_congr_ae ?_
    filter_upwards [hJ, gauss _ hJ3] with J hJJ hJg
    have h1 : J.successProbability p ≠ 0 := (hHpos J hJJ.1.1 hJJ.1.2.1 hJJ.1.2.2.1).ne'
    have h2 : J.successProbability p ≠ ⊤ := by
      refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
      unfold AnnularCut.successProbability
      exact prob_le_one
    simp only [Pi.mul_apply, div_eq_mul_inv]
    rw [mul_comm (J.successProbability p), mul_assoc, ← mul_assoc (J.successProbability p),
      ENNReal.mul_inv_cancel h1 h2, one_mul]
  have hsemi : ∀ i n, i+1 < n → ∀ᵐ I ∂μ n, I.growthLaw p (s i) =
      (I.growthLaw p (s (i+1))).bind (fun J => J.growthLaw p (s i)) := by
    intro i n hin
    filter_upwards [hμae n, hμg n, hG n] with I hI hIg hIG
    have hmI := hmatched _ hI.2.2.1
    have hsi1 : s (i+1) ∈ Ioo 0 I.modulus := ⟨hspos _, by rw [hI.2.2.2.1]; exact hsmono hin⟩
    have hsi : s i ∈ Ioo 0 I.modulus :=
      ⟨hspos _, by rw [hI.2.2.2.1]; exact hsmono (by omega)⟩
    have hsii : s i < s (i+1) := hsmono (Nat.lt_succ_self i)
    have h791 := (h79 p I hp hI.1 hI.2.1 hmI).2.2.2.2.2.2.2
    obtain ⟨hprob, hJ⟩ := hIG (i+1) hin
    have hKi : AEMeasurable (fun J => J.growthLaw p (s i)) (I.growthLaw p (s (i+1))) := by
      refine (meas _ (s i) (hspos i) (hJ.mono fun J h => ?_)).1
      exact ⟨h.1.1, h.1.2.1, h.1.2.2.1, by rw [h.1.2.2.2]; exact hsii⟩
    ext B hB
    rw [Measure.bind_apply hB hKi]
    refine growth_semigroup p I (s (i+1)) (s i) (h791 _ hsi1).1 (h791 _ hsi).1 (h791 _ hsi1).2.1
      ⟨hspos i, hsii⟩ (hJ.mono fun J h => ⟨h.1.2.1, ?_⟩) B hB
    exact ((h79 p J hp h.1.1 h.1.2.1 (hmatched _ h.1.2.2.1)).2.2.2.2.2.2.2 (s i)
      ⟨hspos i, by rw [h.1.2.2.2]; exact hsii⟩).1
  have hGν : ∀ n, ∀ᵐ I ∂ν n, ∀ i < n, IsProbabilityMeasure (I.growthLaw p (s i)) ∧
      ∀ᵐ J ∂I.growthLaw p (s i), (J.marked ∧ J.separated ∧ J.outer = M ∧ J.modulus = s i) ∧
        I.stub.StrictPrefix J.stub := fun n => (hνμ n).ae_le (hG n)
  -- the chain
  have hne : Nonempty AnnularCut := ⟨I₀⟩
  have hκ : ∀ i, ∃ κ : Kernel AnnularCut AnnularCut, IsMarkovKernel κ ∧
      ∀ᵐ I ∂ν (i+1), κ I = I.growthLaw p (s i) := fun i =>
    markov_version _ _ ((hKμ i (i+1) (Nat.lt_succ_self i)).mono_ac (hνμ _))
      ((hGν (i+1)).mono fun I h => (h i (Nat.lt_succ_self i)).1)
  choose κ hκm hκe using hκ
  have hνκ : ∀ n, ν n = (ν (n+1)).bind (κ n) := by
    intro n
    rw [hbindν n (n+1) (Nat.lt_succ_self n)]
    exact Measure.bind_congr_right (Filter.EventuallyEq.symm (hκe n))
  obtain ⟨Q, hQe, hQm⟩ := chain ν κ hνκ
  have hQae : ∀ (n : ℕ) (P : AnnularCut → Prop), (∀ᵐ I ∂ν n, P I) → ∀ᵐ x ∂Q, P (x n) := by
    intro n P h
    rw [← hQe n] at h
    exact ae_of_ae_map (measurable_pi_apply n).aemeasurable h
  have hQmarkov : ∀ i (f : (ℕ → AnnularCut) × AnnularCut → ℝ≥0∞), Measurable f →
      ∫⁻ x, f (fun k => x (i+1+k), x i) ∂Q =
        ∫⁻ x, ∫⁻ J, f (fun k => x (i+1+k), J) ∂(x (i+1)).growthLaw p (s i) ∂Q := by
    intro i f hf
    rw [hQm i f hf]
    refine lintegral_congr_ae ?_
    filter_upwards [hQae (i+1) _ (hκe i)] with x hx
    rw [hx]
  have hpair : ∀ d i (Φ : AnnularCut × AnnularCut → ℝ≥0∞), Measurable Φ →
      ∫⁻ x, Φ (x (i+1+d), x i) ∂Q = ∫⁻ I, ∫⁻ J, Φ (I, J) ∂I.growthLaw p (s i) ∂ν (i+1+d) := by
    intro d
    induction d with
    | zero =>
      intro i Φ hΦ
      have hΦ' : Measurable (fun a : AnnularCut × AnnularCut => ∫⁻ y, Φ (a.1, y) ∂κ i a.2) :=
        Measurable.lintegral_kernel_prod_right (κ := (κ i).comap Prod.snd measurable_snd)
          (f := fun a y => Φ (a.1, y))
          (hΦ.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
      have h1 := hQm i (fun a => Φ (a.1 0, a.2))
        (hΦ.comp (((measurable_pi_apply 0).comp measurable_fst).prodMk measurable_snd))
      simp only [Nat.add_zero] at h1 ⊢
      have h2 : ∫⁻ x, ∫⁻ y, Φ (x (i+1), y) ∂κ i (x (i+1)) ∂Q =
          ∫⁻ I, ∫⁻ y, Φ (I, y) ∂κ i I ∂ν (i+1) := by
        rw [← hQe (i+1)]
        exact (lintegral_map (hΦ'.comp (measurable_id.prodMk measurable_id))
          (measurable_pi_apply (i+1))).symm
      rw [h1, h2]
      refine lintegral_congr_ae ?_
      filter_upwards [hκe i] with I hI
      rw [hI]
    | succ d ih =>
      intro i Φ hΦ
      have hΦ' : Measurable (fun a : AnnularCut × AnnularCut => ∫⁻ y, Φ (a.1, y) ∂κ i a.2) :=
        Measurable.lintegral_kernel_prod_right (κ := (κ i).comap Prod.snd measurable_snd)
          (f := fun a y => Φ (a.1, y))
          (hΦ.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
      have h1 := hQm i (fun a => Φ (a.1 (d+1), a.2))
        (hΦ.comp (((measurable_pi_apply (d+1)).comp measurable_fst).prodMk measurable_snd))
      have e : i+1+(d+1) = i+1+1+d := by omega
      have h2 := ih (i+1) _ hΦ'
      rw [← e] at h2
      rw [h1, h2]
      have hin : i+1 < i+1+(d+1) := by omega
      refine lintegral_congr_ae ?_
      have h3 : ∀ᵐ I ∂ν (i+1+(d+1)), ∀ᵐ J ∂I.growthLaw p (s (i+1)), κ i J = J.growthLaw p (s i) := by
        have h4 := hκe i
        rw [hbindν (i+1) (i+1+(d+1)) hin] at h4
        exact ae_of_bind _ _ ((hKμ (i+1) _ hin).mono_ac (hνμ _)) h4
      filter_upwards [h3, (hνμ _).ae_le (hsemi i _ hin), hGν (i+1+(d+1))] with I h3I h4I h5I
      have hKi : AEMeasurable (fun J => J.growthLaw p (s i)) (I.growthLaw p (s (i+1))) := by
        obtain ⟨hprob, hJ⟩ := h5I (i+1) hin
        refine (meas _ (s i) (hspos i) (hJ.mono fun J h => ?_)).1
        exact ⟨h.1.1, h.1.2.1, h.1.2.2.1, by rw [h.1.2.2.2]; exact hsmono (Nat.lt_succ_self i)⟩
      have hΦI : Measurable (fun y : AnnularCut => Φ (I, y)) := hΦ.comp measurable_prodMk_left
      rw [h4I, Measure.lintegral_bind hKi hΦI.aemeasurable]
      refine lintegral_congr_ae ?_
      filter_upwards [h3I] with J hJ
      rw [hJ]
  have hpair' : ∀ i n, i < n → ∀ (Φ : AnnularCut × AnnularCut → ℝ≥0∞), Measurable Φ →
      ∫⁻ x, Φ (x n, x i) ∂Q = ∫⁻ I, ∫⁻ J, Φ (I, J) ∂I.growthLaw p (s i) ∂ν n := by
    intro i n hin Φ hΦ
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hin)
    exact hpair d i Φ hΦ
  have hQσ : SigmaFinite Q := by
    have : SigmaFinite (Q.map fun x => x 0) := by rw [hQe 0]; exact hνσ 0
    exact SigmaFinite.of_map Q (measurable_pi_apply 0).aemeasurable this
  have hgiven : ∀ i n, i < n → Given Q (fun x => x n) (fun x => x i) (fun J => J.growthLaw p (s i)) := by
    intro i n hin
    have hKν : AEMeasurable (fun I => I.growthLaw p (s i)) (ν n) := (hKμ i n hin).mono_ac (hνμ n)
    refine ⟨(measurable_pi_apply n).aemeasurable, (measurable_pi_apply i).aemeasurable, ?_, ?_, ?_⟩
    · rw [hQe n]; exact hKν
    · rw [hQe n]; exact (hGν n).mono fun I h => (h i hin).1
    intro A B hA hB
    have h1 := hpair' i n hin ((A ×ˢ B).indicator 1) (measurable_one.indicator (hA.prod hB))
    have e1 : ∫⁻ x, (A ×ˢ B).indicator (1 : AnnularCut × AnnularCut → ℝ≥0∞) (x n, x i) ∂Q =
        Q {x | x n ∈ A ∧ x i ∈ B} := by
      have hm : Measurable (fun x : ℕ → AnnularCut => (x n, x i)) :=
        (measurable_pi_apply n).prodMk (measurable_pi_apply i)
      have : MeasurableSet {x : ℕ → AnnularCut | x n ∈ A ∧ x i ∈ B} := hm (hA.prod hB)
      rw [← lintegral_indicator_one this]
      refine lintegral_congr fun x => ?_
      simp only [indicator_apply, mem_prod, mem_setOf_eq, Pi.one_apply]
    have e2 : ∀ I : AnnularCut, ∫⁻ J, (A ×ˢ B).indicator (1 : AnnularCut × AnnularCut → ℝ≥0∞) (I, J)
        ∂I.growthLaw p (s i) = A.indicator (fun I => I.growthLaw p (s i) B) I := by
      intro I
      by_cases hI : I ∈ A
      · rw [indicator_of_mem hI, ← lintegral_indicator_one hB]
        refine lintegral_congr fun J => ?_
        simp only [indicator_apply, mem_prod, hI, true_and, Pi.one_apply]
      · rw [indicator_of_notMem hI]
        have : ∀ J, (A ×ˢ B).indicator (1 : AnnularCut × AnnularCut → ℝ≥0∞) (I, J) = 0 := fun J =>
          indicator_of_notMem (fun h => hI h.1) _
        simp only [this, lintegral_zero]
    rw [e1] at h1
    rw [h1]
    simp only [e2]
    have hKB : AEMeasurable (fun I => I.growthLaw p (s i) B) (Q.map fun x => x n) := by
      rw [hQe n]; exact (Measure.measurable_coe hB).comp_aemeasurable hKν
    rw [lintegral_indicator hA, ← hQe n]
    exact setLintegral_law Q (fun x => x n) (measurable_pi_apply n).aemeasurable _ hKB A hA
  have hGood : ∀ n, ∀ᵐ I ∂ν n, I.marked ∧ I.separated ∧ I.outer = M ∧ I.modulus = s n := fun n =>
    (hνμ n).ae_le ((hμae n).mono fun I h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩)
  have hgeom : ∀ (n : ℕ) (I : AnnularCut), I.marked → I.outer = M → I.modulus = s n →
      pt 0 ∈ I.fill ∧ I.fill ⊆ M.region ∧ ∀ z ∈ I.fill, ∃ v : ℂ, v ∈ D ∧
        ‖v‖ ≤ 8*Real.exp (-I.modulus) ∧ M.diskChart (pt v) = z := by
    intro n I h1 h2 h3
    exact cut_geometry M hM I h1 h2 (hfill I h1 h2 (by rw [h3]; exact hs1.trans (hle n))).2.1
  have hpre : ∀ i n, i < n → ∀ᵐ x ∂Q, (x n).stub.StrictPrefix (x i).stub := by
    intro i n hin
    have hT : MeasurableSet {a : AnnularCut × AnnularCut | a.1.stub.StrictPrefix a.2.stub}ᶜ :=
      (((cut_stub.comp measurable_fst).prodMk (cut_stub.comp measurable_snd) :
        Measurable (fun a : AnnularCut × AnnularCut => (a.1.stub, a.2.stub)))
          measurable_strictPrefix).compl
    have h1 := hpair' i n hin _ (measurable_one.indicator hT)
    have h2 : ∫⁻ I, ∫⁻ J, ({a : AnnularCut × AnnularCut | a.1.stub.StrictPrefix a.2.stub}ᶜ).indicator
        (1 : AnnularCut × AnnularCut → ℝ≥0∞) (I, J) ∂I.growthLaw p (s i) ∂ν n = 0 := by
      rw [← lintegral_zero (μ := ν n)]
      refine lintegral_congr_ae ?_
      filter_upwards [hGν n] with I hI
      rw [← lintegral_zero (μ := I.growthLaw p (s i))]
      refine lintegral_congr_ae ?_
      filter_upwards [(hI i hin).2] with J hJ
      exact indicator_of_notMem (fun h : (I, J) ∈ {a : AnnularCut × AnnularCut | a.1.stub.StrictPrefix a.2.stub}ᶜ =>
        h hJ.2) _
    rw [h2, lintegral_eq_zero_iff (by
      exact (measurable_one.indicator hT).comp
        ((measurable_pi_apply n).prodMk (measurable_pi_apply i)))] at h1
    filter_upwards [h1] with x hx
    by_contra hc
    have : (x n, x i) ∈ {a : AnnularCut × AnnularCut | a.1.stub.StrictPrefix a.2.stub}ᶜ := hc
    rw [indicator_of_mem this] at hx
    exact one_ne_zero hx
  have hsupp : ∀ᵐ x ∂Q, (∀ n, (x n).marked ∧ (x n).separated ∧ (x n).outer = M ∧ (x n).modulus = s n) ∧
      (⋃ n, (x n).region) = M.region \ {pt 0} ∧ ∀ i n, i < n → (x n).stub.StrictPrefix (x i).stub := by
    have h1 : ∀ᵐ x ∂Q, ∀ n, (x n).marked ∧ (x n).separated ∧ (x n).outer = M ∧ (x n).modulus = s n :=
      ae_all_iff.2 fun n => hQae n _ (hGood n)
    have h2 : ∀ᵐ x ∂Q, ∀ i n, i < n → (x n).stub.StrictPrefix (x i).stub := by
      refine ae_all_iff.2 fun i => ae_all_iff.2 fun n => ?_
      by_cases h : i < n
      · exact (hpre i n h).mono fun x hx _ => hx
      · exact ae_of_all _ fun x h' => absurd h' h
    filter_upwards [h1, h2] with x hx hx2
    refine ⟨hx, ?_, hx2⟩
    have hreg : ∀ n, (x n).region = M.region \ (x n).fill := fun n => by
      unfold AnnularCut.region
      rw [(hx n).2.2.1]
    apply Subset.antisymm
    · refine iUnion_subset fun n => ?_
      rw [hreg n]
      intro z hz
      refine ⟨hz.1, fun h => hz.2 ?_⟩
      rw [mem_singleton_iff.1 h]
      exact (hgeom n _ (hx n).1 (hx n).2.2.1 (hx n).2.2.2).1
    · rintro z ⟨hz, hz0⟩
      have hbij : BijOn M.diskChart disc M.region := hM.2.2.2.1.1.2.2.1
      obtain ⟨y, ⟨v, hv, rfl⟩, hfy⟩ := hbij.surjOn hz
      have hv0 : v ≠ 0 := by
        rintro rfl
        exact hz0 (mem_singleton_iff.2 (hfy.symm.trans hM.2.2.1))
      have htend : Tendsto (fun n => 8*Real.exp (-s n)) atTop (𝓝 0) := by
        simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp hstop).const_mul 8
      obtain ⟨n, hn⟩ := (htend.eventually_lt_const (norm_pos_iff.2 hv0)).exists
      refine mem_iUnion.2 ⟨n, ?_⟩
      rw [hreg n]
      refine ⟨hz, fun hzf => ?_⟩
      obtain ⟨v', hv', hnv', hfv'⟩ := (hgeom n _ (hx n).1 (hx n).2.2.1 (hx n).2.2.2).2.2 z hzf
      have : pt v' = pt v := hbij.injOn ⟨v', hv', rfl⟩ ⟨v, hv, rfl⟩ (hfv'.trans hfy.symm)
      rw [OnePoint.coe_injective this, (hx n).2.2.2] at hnv'
      exact absurd (hnv'.trans_lt hn) (lt_irrefl _)
  have hσmap : ∀ n, SigmaFinite (Q.map fun x => x n) := fun n => by rw [hQe n]; exact hνσ n
  obtain ⟨R, hRQ, hRc⟩ := hExt hLaw h79 M hM hm s hspos hsmono hstop Q hQσ hσmap hsupp hgiven hQmarkov
  have hReval : ∀ n, R.map (fun x : markedHistory M => x.1 n) = ν n := by
    intro n
    rw [← hQe n, ← hRQ, Measure.map_map (measurable_pi_apply n) measurable_fst]
    rfl
  -- slopes
  have hslμ : ∀ n, AEMeasurable (fun I : AnnularCut => I.slope p) (μ n) := fun n =>
    slope_aemeasurable hEdge p M (μ n) ((hμae n).mono fun I h => ⟨h.1, h.2.2.1⟩)
  have hslν : ∀ n, AEMeasurable (fun I : AnnularCut => I.slope p) (ν n) := fun n =>
    (hslμ n).mono_ac (hνμ n)
  have hfinite : ∀ n (C : ℝ), (ν n) {J | |J.slope p| ≤ C} < ⊤ := by
    intro n C
    obtain ⟨ε, hε, h⟩ := h3 (s n) (s n) (max C 0) (hs3.trans (hle n)) le_rfl (le_max_right _ _)
    have hg := (hslμ n).measurable_mk
    have hS : MeasurableSet {J | |(hslμ n).mk _ J| ≤ C} :=
      measurableSet_le (continuous_abs.measurable.comp hg) measurable_const
    have e : ν n {J | |J.slope p| ≤ C} = ν n {J | |(hslμ n).mk _ J| ≤ C} := by
      refine measure_congr ?_
      filter_upwards [(hνμ n).ae_le (hslμ n).ae_eq_mk] with J hJ
      change (|J.slope p| ≤ C) = (|(hslμ n).mk _ J| ≤ C)
      rw [← hJ]
    rw [e, hνd, withDensity_apply _ hS]
    have hb : ∫⁻ J in {J | |(hslμ n).mk _ J| ≤ C}, (J.successProbability p)⁻¹ ∂μ n ≤
        ∫⁻ _ in {J | |(hslμ n).mk _ J| ≤ C}, ε⁻¹ ∂μ n := by
      refine setLIntegral_mono_ae aemeasurable_const ?_
      filter_upwards [hμae n, (hslμ n).ae_eq_mk] with J hJ hJs hJm
      refine ENNReal.inv_le_inv.2 (h J hJ.1 hJ.2.1 hJ.2.2.1 ?_ ?_)
      · rw [hJ.2.2.2.1]; exact ⟨le_rfl, le_rfl⟩
      · rw [hJs]; exact hJm.trans (le_max_left _ _)
    refine hb.trans_lt ?_
    rw [setLIntegral_const]
    exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 hε) (measure_lt_top _ _)
  have hentr : unselectedEntrance p M s μ R := by
    have hνn : ∀ n, removeSelection p (μ n) = ν n := fun n => by rw [hν]
    refine ⟨fun n => ⟨?_, ?_, hRc n⟩, fun i n hin => ?_, ?_, fun n => ?_⟩
    · dsimp only; rw [hνn]; exact hReval n
    · dsimp only; rw [hνn]; exact hfinite n
    · have hg := hgiven i n hin
      have hRfst : ∀ (g : (ℕ → AnnularCut) → ℝ≥0∞) (A : Set (ℕ → AnnularCut)), MeasurableSet A →
          AEMeasurable g Q → ∫⁻ x in Prod.fst ⁻¹' A, g x.1 ∂R = ∫⁻ x in A, g x ∂Q := by
        intro g A hA hgm'
        rw [← hRQ] at hgm' ⊢
        exact (setLintegral_law R Prod.fst measurable_fst.aemeasurable g hgm' A hA).symm
      have hK : AEMeasurable (fun J => J.growthLaw p (s i)) (R.map fun x : markedHistory M => x.1 n) := by
        rw [hReval n]; exact (hKμ i n hin).mono_ac (hνμ n)
      refine ⟨((measurable_pi_apply n).comp measurable_fst).aemeasurable,
        ((measurable_pi_apply i).comp measurable_fst).aemeasurable, hK, ?_, ?_⟩
      · rw [hReval n]; exact (hGν n).mono fun I h => (h i hin).1
      intro A B hA hB
      have h1 := hg.2.2.2.2 A B hA hB
      have hm1 : MeasurableSet {x : ℕ → AnnularCut | x n ∈ A ∧ x i ∈ B} :=
        ((measurable_pi_apply n) hA).inter ((measurable_pi_apply i) hB)
      have e1 : R {x : markedHistory M | x.1 n ∈ A ∧ x.1 i ∈ B} = Q {x | x n ∈ A ∧ x i ∈ B} := by
        rw [← hRQ, Measure.map_apply measurable_fst hm1]
        rfl
      have hKQ : AEMeasurable (fun x : ℕ → AnnularCut => (x n).growthLaw p (s i) B) Q := by
        have : AEMeasurable (fun J => J.growthLaw p (s i) B) (Q.map fun x => x n) :=
          (Measure.measurable_coe hB).comp_aemeasurable hg.2.2.1
        exact this.comp_aemeasurable (measurable_pi_apply n).aemeasurable
      have e2 := hRfst _ ((fun x : ℕ → AnnularCut => x n) ⁻¹' A) ((measurable_pi_apply n) hA) hKQ
      rw [e1, h1]
      exact e2.symm
    · have h1 := hsupp
      rw [← hRQ] at h1
      have h2 := ae_of_ae_map measurable_fst.aemeasurable h1
      filter_upwards [h2] with x hx
      exact ⟨fun n => (hx.1 n).2.2.2, hx.2.1, hx.2.2⟩
    · have hHR : AEMeasurable (fun x : markedHistory M => (x.1 n).successProbability p) R := by
        have : AEMeasurable (fun I => I.successProbability p) (R.map fun x : markedHistory M => x.1 n) := by
          rw [hReval n]; exact (hHμ n).mono_ac (hνμ n)
        exact this.comp_aemeasurable ((measurable_pi_apply n).comp measurable_fst).aemeasurable
      have hev : Measurable (fun x : markedHistory M => x.1 n) := (measurable_pi_apply n).comp measurable_fst
      refine Measure.ext_of_lintegral _ fun g hg => ?_
      have hgev : Measurable (fun x : markedHistory M => g (x.1 n)) := hg.comp hev
      rw [lintegral_map hg hev, lintegral_withDensity_eq_lintegral_mul₀ hHR hgev.aemeasurable]
      have hHg : AEMeasurable (fun I => I.successProbability p * g I) (ν n) :=
        ((hHμ n).mono_ac (hνμ n)).mul hg.aemeasurable
      have e1 : ∫⁻ x, ((fun x : markedHistory M => (x.1 n).successProbability p) *
            fun x : markedHistory M => g (x.1 n)) x ∂R = ∫⁻ I, I.successProbability p * g I ∂ν n := by
        have h' : AEMeasurable (fun I => I.successProbability p * g I)
            (R.map fun x : markedHistory M => x.1 n) := by rw [hReval n]; exact hHg
        rw [← hReval n, lintegral_map' h' hev.aemeasurable]
        rfl
      rw [e1, lint_ν n (fun I => I.successProbability p * g I) ((hHμ n).mul hg.aemeasurable)]
      refine lintegral_congr_ae ?_
      filter_upwards [hμae n, hHle n] with I hI hI1
      rw [← mul_assoc, ENNReal.inv_mul_cancel hI.2.2.2.2.1.ne'
        (ne_top_of_le_ne_top ENNReal.one_ne_top hI1), one_mul]
  -- the entrance
  obtain ⟨u, hu⟩ : ∃ u : ℕ → ℝ, u = fun n => (s n)⁻¹ := ⟨_, rfl⟩
  have hupos : ∀ n, 0 < u n := fun n => by rw [hu]; exact inv_pos.2 (hspos n)
  have huanti : StrictAnti u := fun a b h => by
    rw [hu]; exact inv_strictAnti₀ (hspos a) (hsmono h)
  have hutend : Tendsto u atTop (𝓝 0) := by
    rw [hu]; exact tendsto_inv_atTop_zero.comp hstop
  have hCm : ∀ n, AEMeasurable (fun x : ℕ → AnnularCut => (x n).slope p) Q := by
    intro n
    have : AEMeasurable (fun I : AnnularCut => I.slope p) (Q.map fun x => x n) := by
      rw [hQe n]; exact hslν n
    exact this.comp_aemeasurable (measurable_pi_apply n).aemeasurable
  have hC0 : ∀ c : ℝ, Q {x : ℕ → AnnularCut | |(x 0).slope p| ≤ c} < ⊤ := by
    intro c
    have h1 := Measure.le_map_apply (μ := Q) (measurable_pi_apply (X := fun _ : ℕ => AnnularCut) 0).aemeasurable
      {J : AnnularCut | |J.slope p| ≤ c}
    rw [hQe 0] at h1
    exact h1.trans_lt (hfinite 0 c)
  obtain ⟨g, hg⟩ : ∃ g : ℕ → AnnularCut → ℝ, ∀ n, Measurable (g n) ∧
      ∀ᵐ I ∂ν n, I.slope p = g n I :=
    ⟨fun n => (hslν n).mk _, fun n => ⟨(hslν n).measurable_mk, (hslν n).ae_eq_mk⟩⟩
  have hgQ : ∀ᵐ x ∂Q, ∀ n, (x n).slope p = g n (x n) :=
    ae_all_iff.2 fun n => hQae n _ (hg n).2
  have hstep : ∀ k, ∀ᵐ x ∂Q, ((x (k+1)).growthLaw p (s k)).map (fun J => g k J - g (k+1) (x (k+1))) =
      gaussianReal 0 (u k - u (k+1)).toNNReal := by
    intro k
    refine hQae (k+1) (fun I => (I.growthLaw p (s k)).map (fun J => g k J - g (k+1) I) =
      gaussianReal 0 (u k - u (k+1)).toNNReal) ?_
    have hk : k < k+1 := Nat.lt_succ_self k
    have h4 : ∀ᵐ I ∂ν (k+1), ∀ᵐ J ∂I.growthLaw p (s k), J.slope p = g k J := by
      have h5 := (hg k).2
      rw [hbindν k (k+1) hk] at h5
      exact ae_of_bind _ _ ((hKμ k _ hk).mono_ac (hνμ _)) h5
    filter_upwards [h4, hGood (k+1), hGν (k+1), (hg (k+1)).2] with I hJs hI hIG hIs
    have htc : ∀ (n : ℕ) (J : AnnularCut), J.marked → J.outer = M → J.modulus = s n → testCircle J (1/2) := by
      intro n J h1 h2' h3' z hz
      obtain ⟨v, -, hv, hfv⟩ := (hgeom n J h1 h2' h3').2.2 z hz
      refine ⟨pt v, ⟨v, ?_, rfl⟩, by rw [h2']; exact hfv⟩
      rw [mem_ball_zero_iff]
      refine hv.trans_lt ?_
      have h6 : Real.log 16 + 1 ≤ J.modulus := by rw [h3']; exact hs4.trans (hle n)
      have h7 : Real.exp (-J.modulus) ≤ Real.exp (-(Real.log 16 + 1)) :=
        Real.exp_le_exp.2 (neg_le_neg h6)
      have h8 : Real.exp (-(Real.log 16 + 1)) = (16:ℝ)⁻¹ * Real.exp (-1) := by
        rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_log (by norm_num : (0:ℝ) < 16)]
      have h9 : Real.exp (-1) < 1 := by
        rw [Real.exp_lt_one_iff]; norm_num
      rw [h8] at h7
      linarith
    have hs2k : s2 < s k := by
      have := hle k
      linarith
    have hskI : s k < I.modulus := by rw [hI.2.2.2]; exact hsmono hk
    have hmod : s2 ≤ I.modulus := hs2k.le.trans hskI.le
    obtain ⟨hprob, hJ⟩ := hIG k hk
    have hN := (h2 I hI.1 hI.2.1 hI.2.2.1 hmod (htc (k+1) I hI.1 hI.2.2.1 hI.2.2.2)).2.1 (s k)
      ⟨hs2k, hskI⟩ (hJ.mono fun J h => ⟨htc k J h.1.1 h.1.2.2.1 h.1.2.2.2, h.1.2.1⟩)
    have e : (I.growthLaw p (s k)).map (fun J => g k J - g (k+1) I) =
        (I.growthLaw p (s k)).map (fun J => J.slope p - I.slope p) := by
      refine Measure.map_congr ?_
      filter_upwards [hJs] with J hJ'
      rw [hJ', hIs]
    rw [e, normal_map _ _ hN]
    congr 2
    rw [hu, hI.2.2.2]
  have hinc : ∀ d i (f : ℝ × (Fin d → ℝ) → ℝ≥0∞), Measurable f →
      ∫⁻ x, f (g (i+d) (x (i+d)), fun j : Fin d => g (i+j) (x (i+j)) - g (i+j+1) (x (i+j+1))) ∂Q =
        ∫⁻ x, ∫⁻ y, f (g (i+d) (x (i+d)), y)
          ∂(Measure.pi fun j : Fin d => gaussianReal 0 (u (i+j) - u (i+j+1)).toNNReal) ∂Q := by
    intro d
    induction d with
    | zero =>
      intro i f hf
      refine lintegral_congr fun x => ?_
      have : ∀ y : Fin 0 → ℝ, f (g (i+0) (x (i+0)), y) =
          f (g (i+0) (x (i+0)), fun j : Fin 0 => g (i+j) (x (i+j)) - g (i+j+1) (x (i+j+1))) := by
        intro y
        congr 2
        exact Subsingleton.elim _ _
      simp only [this, lintegral_const, measure_univ, mul_one]
    | succ d ih =>
      intro i f hf
      have hcons : Measurable (fun a : ℝ × (Fin d → ℝ) => (Fin.cons a.1 a.2 : Fin (d+1) → ℝ)) := by
        refine measurable_pi_iff.2 fun j => ?_
        refine Fin.cases ?_ (fun j => ?_) j
        · simp only [Fin.cons_zero]; exact measurable_fst
        · simp only [Fin.cons_succ]; exact (measurable_pi_apply j).comp measurable_snd
      have hid : i+(d+1) = i+1+d := by omega
      set c : (ℕ → AnnularCut) → ℝ := fun x => g (i+1+d) (x (i+1+d)) with hc
      set Δ : (ℕ → AnnularCut) → (Fin d → ℝ) := fun x j =>
        g (i+1+j) (x (i+1+j)) - g (i+1+j+1) (x (i+1+j+1)) with hΔ
      have hcm : Measurable c := (hg _).1.comp (measurable_pi_apply _)
      have hΔm : Measurable Δ := measurable_pi_iff.2 fun j =>
        ((hg _).1.comp (measurable_pi_apply _)).sub ((hg _).1.comp (measurable_pi_apply _))
      set γ0 := gaussianReal 0 (u i - u (i+1)).toNNReal with hγ0
      set π1 := Measure.pi fun j : Fin d => gaussianReal 0 (u (i+1+j) - u (i+1+j+1)).toNNReal with hπ1
      have hsplit : ∀ (x : ℕ → AnnularCut),
          (fun j : Fin (d+1) => g (i+j) (x (i+j)) - g (i+j+1) (x (i+j+1))) =
            Fin.cons (g i (x i) - g (i+1) (x (i+1))) (Δ x) := by
        intro x
        funext j
        refine Fin.cases ?_ (fun j => ?_) j
        · simp only [Fin.cons_zero, Fin.val_zero, Nat.add_zero]
        · have e : i + (j.succ : ℕ) = i+1+(j : ℕ) := by
            rw [Fin.val_succ]; omega
          simp only [Fin.cons_succ, hΔ, e]
      let F : (ℕ → AnnularCut) × AnnularCut → ℝ≥0∞ := fun a =>
        f (g (i+1+d) (a.1 d), Fin.cons (g i a.2 - g (i+1) (a.1 0))
          (fun j : Fin d => g (i+1+j) (a.1 j) - g (i+1+j+1) (a.1 (j+1))))
      have hFm : Measurable F := by
        refine hf.comp (Measurable.prodMk ((hg _).1.comp ((measurable_pi_apply d).comp measurable_fst)) ?_)
        refine hcons.comp (Measurable.prodMk
          (((hg _).1.comp measurable_snd).sub ((hg _).1.comp ((measurable_pi_apply 0).comp measurable_fst)))
          (measurable_pi_iff.2 fun j => ?_))
        exact ((hg _).1.comp ((measurable_pi_apply (j : ℕ)).comp measurable_fst)).sub
          ((hg _).1.comp ((measurable_pi_apply ((j : ℕ)+1)).comp measurable_fst))
      have hF : ∀ (x : ℕ → AnnularCut) (y : AnnularCut), F (fun k => x (i+1+k), y) =
          f (c x, Fin.cons (g i y - g (i+1) (x (i+1))) (Δ x)) := by
        intro x y
        simp only [F, hc, hΔ, Nat.add_zero, Nat.add_assoc]
      have hm2 : Measurable (fun a : (ℕ → AnnularCut) × ℝ => f (c a.1, Fin.cons a.2 (Δ a.1))) :=
        hf.comp ((hcm.comp measurable_fst).prodMk
          (hcons.comp (measurable_snd.prodMk (hΔm.comp measurable_fst))))
      have step1 : ∫⁻ x, f (g (i+(d+1)) (x (i+(d+1))),
            fun j : Fin (d+1) => g (i+j) (x (i+j)) - g (i+j+1) (x (i+j+1))) ∂Q =
          ∫⁻ x, ∫⁻ z, f (c x, Fin.cons z (Δ x)) ∂γ0 ∂Q := by
        have h1 := hQmarkov i F hFm
        have e1 : ∫⁻ x, f (g (i+(d+1)) (x (i+(d+1))),
              fun j : Fin (d+1) => g (i+j) (x (i+j)) - g (i+j+1) (x (i+j+1))) ∂Q =
            ∫⁻ x, F (fun k => x (i+1+k), x i) ∂Q := by
          refine lintegral_congr fun x => ?_
          rw [hF, hsplit, hc]
          simp only [hid]
        rw [e1, h1]
        refine lintegral_congr_ae ?_
        filter_upwards [hstep i, hQae (i+1) _ (hGν (i+1))] with x hx hxG
        have hym : Measurable (fun J : AnnularCut => g i J - g (i+1) (x (i+1))) :=
          (hg _).1.sub measurable_const
        have hzm : Measurable (fun z : ℝ => f (c x, Fin.cons z (Δ x))) :=
          hm2.comp (measurable_prodMk_left (x := x))
        simp only [hF]
        rw [← lintegral_map hzm hym, hx]
      have step2 : ∫⁻ x, ∫⁻ z, f (c x, Fin.cons z (Δ x)) ∂γ0 ∂Q =
          ∫⁻ x, ∫⁻ z, ∫⁻ y, f (c x, Fin.cons z y) ∂π1 ∂γ0 ∂Q := by
        have hm3 : Measurable (fun a : ((ℕ → AnnularCut) × ℝ) × (Fin d → ℝ) =>
            f (c a.1.1, Fin.cons a.1.2 a.2)) :=
          hf.comp ((hcm.comp (measurable_fst.comp measurable_fst)).prodMk
            (hcons.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
        have hm4 : Measurable (fun a : (ℕ → AnnularCut) × ℝ => ∫⁻ y, f (c a.1, Fin.cons a.2 y) ∂π1) :=
          hm3.lintegral_prod_right'
        rw [lintegral_lintegral_swap (f := fun x z => f (c x, Fin.cons z (Δ x))) hm2.aemeasurable,
          lintegral_lintegral_swap (f := fun x z => ∫⁻ y, f (c x, Fin.cons z y) ∂π1) hm4.aemeasurable]
        refine lintegral_congr fun z => ?_
        exact ih (i+1) (fun a => f (a.1, Fin.cons z a.2))
          (hf.comp (measurable_fst.prodMk (hcons.comp (measurable_const.prodMk measurable_snd))))
      rw [step1, step2]
      refine lintegral_congr fun x => ?_
      have hcx : g (i+(d+1)) (x (i+(d+1))) = c x := by simp only [hc, hid]
      rw [hcx]
      have hmp := measurePreserving_piFinSuccAbove (n := d) (α := fun _ => ℝ)
        (fun j : Fin (d+1) => gaussianReal 0 (u (i+j) - u (i+j+1)).toNNReal) 0
      have h0 : gaussianReal 0 (u (i+((0 : Fin (d+1)) : ℕ)) - u (i+((0 : Fin (d+1)) : ℕ)+1)).toNNReal = γ0 := by
        rw [hγ0]
        simp only [Fin.val_zero, Nat.add_zero]
      have h1 : (Measure.pi fun j : Fin d => gaussianReal 0
          (u (i+((Fin.succAbove 0 j : Fin (d+1)) : ℕ)) -
            u (i+((Fin.succAbove 0 j : Fin (d+1)) : ℕ)+1)).toNNReal) = π1 := by
        rw [hπ1]
        congr 1
        funext j
        have e : i + ((Fin.succAbove (0 : Fin (d+1)) j : Fin (d+1)) : ℕ) = i+1+(j : ℕ) := by
          rw [Fin.zero_succAbove, Fin.val_succ]; omega
        rw [e]
      rw [h0, h1] at hmp
      have hfm : Measurable (fun a : ℝ × (Fin d → ℝ) => f (c x, Fin.cons a.1 a.2)) :=
        hf.comp (measurable_const.prodMk hcons)
      have h2' := hmp.symm.lintegral_comp (f := fun w : Fin (d+1) → ℝ => f (c x, w))
        (hf.comp (measurable_const.prodMk measurable_id))
      rw [← h2', lintegral_prod _ (by
        exact (hf.comp (measurable_const.prodMk (measurable_id.comp
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d+1) => ℝ) 0).symm.measurable))).aemeasurable)]
      refine lintegral_congr fun z => lintegral_congr fun y => ?_
      congr 2
      change Fin.cons z y = Fin.insertNth (α := fun _ : Fin (d+1) => ℝ) (0 : Fin (d+1)) z y
      rw [Fin.insertNth_zero']
  have hbase : ∀ n (f : ℝ × (Fin n → ℝ) → ℝ≥0∞), Measurable f →
      ∫⁻ x, f ((x n).slope p, fun i : Fin n => (x i).slope p - (x (i+1)).slope p) ∂Q =
        ∫⁻ x, ∫⁻ y, f ((x n).slope p, y)
          ∂(Measure.pi fun i : Fin n => gaussianReal 0 (u i - u (i+1)).toNNReal) ∂Q := by
    intro n f hf
    have h1 := hinc n 0 f hf
    simp only [Nat.zero_add] at h1
    have e1 : ∫⁻ x, f ((x n).slope p, fun i : Fin n => (x i).slope p - (x (i+1)).slope p) ∂Q =
        ∫⁻ x, f (g n (x n), fun j : Fin n => g j (x j) - g (j+1) (x (j+1))) ∂Q := by
      refine lintegral_congr_ae ?_
      filter_upwards [hgQ] with x hx
      simp only [hx]
    rw [e1, h1]
    refine lintegral_congr_ae ?_
    filter_upwards [hgQ] with x hx
    simp only [hx]
  obtain ⟨c, hcm, hctend, hcfin, hcsteps⟩ := hEnt (ℕ → AnnularCut) Q (fun n x => (x n).slope p) u
    hupos huanti hutend hCm hC0 hbase
  have hBM : ∃ P : Measure (ℝ≥0 → ℝ), ∃ (N : Experiment) (B : ℝ≥0 → N.space → ℝ),
      IsBrownianReal B N.law ∧ HasLawOn N.law (fun ω u => B u ω) P := by
    have key : ∀ (Ω : Type) [MeasurableSpace Ω] (Pm : Measure Ω) (B : ℝ≥0 → Ω → ℝ), IsBrownianReal B Pm →
        ∃ P : Measure (ℝ≥0 → ℝ), ∃ (N : Experiment) (B : ℝ≥0 → N.space → ℝ),
          IsBrownianReal B N.law ∧ HasLawOn N.law (fun ω u => B u ω) P := by
      intro Ω _ Pm B hB
      exact ⟨Pm.map (fun ω u => B u ω), ⟨Ω, ‹_›, Pm⟩, B, hB,
        QuantumZipper.IsBrownianReal.aemeasurable_pathOf hB, rfl⟩
    obtain ⟨B, hB⟩ := QuantumZipper.BMExist.exists_isBrownianReal_stdP
    exact key _ _ _ hB
  have hcl : ∀ᵐ x ∂Q, limUnder atTop (fun n => (x n).slope p) = c x :=
    hctend.mono fun x hx => hx.limUnder_eq
  have hζ : Q.map (fun x => limUnder atTop (fun n => (x n).slope p)) = Q.map c := Measure.map_congr hcl
  have hsteps : gaussianSteps p s (Q.map (fun x => limUnder atTop (fun n => (x n).slope p))) Q := by
    refine ⟨?_, rfl, fun n f hf => ?_⟩
    · filter_upwards [hctend, hcl] with x hx hx'
      rw [hx']; exact hx
    obtain ⟨P, hP⟩ : ∃ P, P = Classical.epsilon (fun P : Measure (ℝ≥0 → ℝ) =>
        ∃ (N : Experiment) (B : ℝ≥0 → N.space → ℝ),
          IsBrownianReal B N.law ∧ HasLawOn N.law (fun ω u => B u ω) P) := ⟨_, rfl⟩
    have hPs : ∃ (N : Experiment) (B : ℝ≥0 → N.space → ℝ),
        IsBrownianReal B N.law ∧ HasLawOn N.law (fun ω u => B u ω) P := by
      rw [hP]; exact Classical.epsilon_spec hBM
    have hPp : IsProbabilityMeasure P := by
      obtain ⟨N, B, hB, hlaw⟩ := hPs
      have : IsProbabilityMeasure N.law := hB.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
      rw [← hlaw.2]
      exact (Measure.isProbabilityMeasure_map_iff hlaw.1).2 this
    rw [← hP, hζ]
    have e1 : ∫⁻ x, f (limUnder atTop (fun m => (x m).slope p), fun i : Fin (n+1) => (x i).slope p) ∂Q =
        ∫⁻ x, f (c x, fun i : Fin (n+1) => (x i).slope p) ∂Q := by
      refine lintegral_congr_ae ?_
      filter_upwards [hcl] with x hx
      rw [hx]
    have hinner : Measurable (fun b : ℝ =>
        ∫⁻ X, f (b, fun i : Fin (n+1) => b + X ((s i)⁻¹).toNNReal) ∂P) := by
      have : Measurable (fun a : ℝ × (ℝ≥0 → ℝ) =>
          f (a.1, fun i : Fin (n+1) => a.1 + a.2 ((s i)⁻¹).toNNReal)) :=
        hf.comp (measurable_fst.prodMk (measurable_pi_iff.2 fun i =>
          measurable_fst.add ((measurable_pi_apply _).comp measurable_snd)))
      exact this.lintegral_prod_right'
    rw [e1, lintegral_map' hinner.aemeasurable hcm, hcsteps P hPs n f hf, hu]
  refine ⟨R, hentr, Q.map (fun x => limUnder atTop (fun n => (x n).slope p)), ⟨fun a => ?_, ?_⟩,
    fun ζ' h => ?_⟩
  · rw [hζ, Measure.map_apply_of_aemeasurable hcm measurableSet_Icc]
    have : c ⁻¹' Icc (-a) a = {x | |c x| ≤ a} := by
      ext x
      simp only [mem_preimage, mem_Icc, mem_setOf_eq, abs_le]
    rw [this]
    exact hcfin a
  · rw [hRQ]; exact hsteps
  · have h1 := h.2.2.1
    rw [hRQ] at h1
    exact h1.symm

end IGBlueprint.Root80_4

#check (IGBlueprint.n79_1 : IGBlueprint.Root80_4.N79_1)
#check (IGBlueprint.n80_1 : IGBlueprint.Root80_4.N80_1)
#check (IGBlueprint.n80_2 : IGBlueprint.Root80_4.N80_2)
#check (IGBlueprint.n80_3 : IGBlueprint.Root80_4.N80_3)
#check (IGBlueprint.Root80_4.n80_4_of : IGBlueprint.Root80_4.N79_1 → IGBlueprint.Root80_4.N80_1 →
  IGBlueprint.Root80_4.N80_2 → IGBlueprint.Root80_4.N80_3 → IGBlueprint.Root80_4.Entrance →
  ∀ (p : IGBlueprint.PairParameters) (M : IGBlueprint.OuterObservation), p.good → M.good → M.matched p →
    IGBlueprint.Root80_4.LawCode p → (IGBlueprint.Root80_4.LawCode p → IGBlueprint.Root80_4.FieldExtension p) →
    IGBlueprint.Root80_4.EdgeAngleBorel → IGBlueprint.Root80_4.GaussianProb p → _)
#print axioms IGBlueprint.Root80_4.n80_4_of

-- the conclusion is the type of the node `n80_4` itself
example (h79 : IGBlueprint.Root80_4.N79_1) (h801 : IGBlueprint.Root80_4.N80_1)
    (h802 : IGBlueprint.Root80_4.N80_2) (h803 : IGBlueprint.Root80_4.N80_3) (hEnt : IGBlueprint.Root80_4.Entrance)
    (p : IGBlueprint.PairParameters) (M : IGBlueprint.OuterObservation) (hp : p.good) (hM : M.good)
    (hm : M.matched p) (hL : IGBlueprint.Root80_4.LawCode p)
    (hE : IGBlueprint.Root80_4.LawCode p → IGBlueprint.Root80_4.FieldExtension p) (hEd : IGBlueprint.Root80_4.EdgeAngleBorel)
    (hG : IGBlueprint.Root80_4.GaussianProb p) :
    type_of% (IGBlueprint.n80_4 p M hp hM hm) :=
  IGBlueprint.Root80_4.n80_4_of h79 h801 h802 h803 hEnt p M hp hM hm hL hE hEd hG
