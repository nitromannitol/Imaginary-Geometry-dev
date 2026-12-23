import IGBlueprint.S77OrderedData
import IGBlueprint.S77SupportData
import IGBlueprint.S78AnnulusData
import IGBlueprint.S79GaussianData
import IGBlueprint.S80ClockData
import IGBlueprint.S80EntranceData
import IGBlueprint.S81EndsData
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


/-! # Root of node 80.5 (writer x3)

Everything above this line is a copy of `board2/x2/BlockQ2.lean` behind some extra imports. -/

namespace IGBlueprint.Root80_5

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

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

/-- PIECE `EdgeAngle`, the words of the root of 79.1: on marked cuts the edge angle has a version measurable
in the cut and the height. -/
def EdgeAngleBorel : Prop :=
  ∀ μ : Measure AnnularCut, IsFiniteMeasure μ → (∀ᵐ I ∂μ, I.marked) →
    ∃ θ : AnnularCut × ℝ → ℝ, Measurable θ ∧ ∀ᵐ I ∂μ, ∀ y, θ (I, y) = I.edgeAngle y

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

theorem ae_of_bind {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (m : Measure X) (K : X → Measure Y)
    (hK : AEMeasurable K m) {P : Y → Prop} (h : ∀ᵐ y ∂m.bind K, P y) : ∀ᵐ x ∂m, ∀ᵐ y ∂K x, P y := by
  obtain ⟨N, hsub, hN, h0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  rw [Measure.bind_apply hN hK,
    lintegral_eq_zero_iff' (by exact (Measure.measurable_coe hN).comp_aemeasurable hK)] at h0
  filter_upwards [h0] with x hx
  exact ae_iff.2 (measure_mono_null hsub hx)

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


/-- The cuts that the field code is asked for. -/
def GoodCut (p : PairParameters) (I : AnnularCut) := I.marked ∧ I.separated ∧ I.outer.matched p

/-- PIECE `GrowNull` (the Borel description of `grownIn`), under the law of the field. -/
def GrowNull (p : PairParameters) : Prop :=
  ∀ (R : Measure (AnnularCut × ℝ)) [IsFiniteMeasure R]
    (κ : Kernel (AnnularCut × ℝ) N79_1Field.Code) [IsFiniteKernel κ],
    (∀ᵐ z ∂ R, GoodCut p z.1 ∧ κ z = (z.1.gaussian p).map (N79_1Field.code z.1.window)) →
    ∀ B : Set AnnularCut, MeasurableSet B →
      ∃ T : Set ((AnnularCut × ℝ) × N79_1Field.Code), MeasurableSet T ∧
        ∀ᵐ z ∂ R, ∀ᵐ x ∂κ z, ((z, x) ∈ T ↔
          ∃ J ∈ B, z.1.grownIn p (N79_1Field.decode z.1.window x) z.2 J)

/-! ## The named pieces -/

/-- PIECE `DriftRead`: the limit slope is read from the cut at any one level. -/
def DriftRead (p : PairParameters) : Prop :=
  ∀ M : OuterObservation, M.good → M.matched p → ∀ (s : ℕ → ℝ) (μ : ℕ → Measure AnnularCut),
    selectedTransitions p M s μ → ∀ R : Measure (markedHistory M), unselectedEntrance p M s μ R →
    ∀ ζ : Measure ℝ, gaussianSteps p s ζ (R.map Prod.fst) →
    ∀ n, ∃ g : AnnularCut → ℝ, Measurable g ∧ ∀ᵐ x ∂R, annularLimit p x.1 = g (x.1 n)

/-- PIECE `DiskLimit`: along cuts closing on 0 with slopes tending to `c` the windowed fields are the
disk field with the logarithmic singularity of strength `c`. -/
def DiskLimit (p : PairParameters) : Prop :=
  ∀ M : OuterObservation, M.good → M.matched p → ∀ s : ℕ → ℝ, StrictMono s → Tendsto s atTop atTop →
    ∀ (c : ℝ) (P : Measure (markedHistory M)), IsProbabilityMeasure P →
    (∀ n, Conditional P (fun x => x.1 n) id
      (fun I J => HasLawOn J (fun x => restrictField I.window x.2) (I.gaussian p))) →
    (∀ᵐ x ∂P, (∀ n, (x.1 n).marked ∧ (x.1 n).separated ∧ (x.1 n).outer = M ∧ (x.1 n).modulus = s n) ∧
      (⋃ n, (x.1 n).region) = M.region \ {pt 0} ∧ ∀ i n, i < n → (x.1 n).stub.StrictPrefix (x.1 i).stub) →
    (∀ᵐ x ∂P, Tendsto (fun n => (x.1 n).slope p) atTop (𝓝 c)) →
    HasLawOn P (fun x => M.diskFieldAtZero p x.2)
      ((M.regularDisk p c).map (restrictField (win (D \ {0}))))

/-- PIECE `RayReading`: the ray chosen for the cut of level 0 is good for all very early times and
carries the stubs of all cuts that end that early. -/
def RayReading (p : PairParameters) : Prop :=
  ∀ M : OuterObservation, M.good → M.matched p → ∀ (s : ℕ → ℝ) (μ : ℕ → Measure AnnularCut),
    selectedTransitions p M s μ → ∀ R : Measure (markedHistory M), unselectedEntrance p M s μ R →
    ∃ t₀ : ℝ, ∀ᵐ x ∂R, ∀ t ≤ t₀, ((x.1 0).geometricRay).geometricTo t ∧
      ∀ n, (x.1 n).time ≤ t → (x.1 n).stub = ((x.1 0).geometricRay).prefixTo (x.1 n).time

/-- PIECE `Domination`: on almost every fibre the initial path is dominated by the whole-plane path with
the drift of the fibre. -/
def Domination (p : PairParameters) : Prop :=
  ∀ M : OuterObservation, M.good → M.matched p → ∀ (s : ℕ → ℝ) (μ : ℕ → Measure AnnularCut),
    selectedTransitions p M s μ → ∀ R : Measure (markedHistory M), unselectedEntrance p M s μ R →
    ∀ ζ : Measure ℝ, gaussianSteps p s ζ (R.map Prod.fst) →
    ∀ L : Kernel ℝ (markedHistory M), IsMarkovKernel L → R = Measure.bind ζ L →
    (∀ᵐ c ∂ζ, IsProbabilityMeasure (L c) ∧
      (∀ᵐ x ∂L c, Tendsto (fun n => (x.1 n).slope p) atTop (𝓝 c)) ∧
      (∀ n, Conditional (L c) (fun x => x.1 n) id
        (fun I J => HasLawOn J (fun x => restrictField I.window x.2) (I.gaussian p))) ∧
      (∀ i n, i < n → Given (L c) (fun x => x.1 n) (fun x => x.1 i) (fun J => J.growthLaw p (s i)))) →
    ∀ᵐ c ∂ζ, ∃ t₀ : ℝ, ∀ t ≤ t₀,
      AEMeasurable (fun x : markedHistory M => ((x.1 0).geometricRay).prefixTo t) (L c) ∧
      (L c).map (fun x : markedHistory M => ((x.1 0).geometricRay).prefixTo t) ≪
        (wpLaw p.q p.ρ (-c/Real.sqrt p.q)).map (fun e => e.prefixTo t)

/-! ## Disintegration over the drift -/

theorem disint {Y : Type} [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y] (R : Measure Y)
    (F : Y → ℝ) (hF : Measurable F) [SigmaFinite (R.map F)] :
    ∃ L : Kernel ℝ Y, IsMarkovKernel L ∧ R = (R.map F).bind L ∧ ∀ᵐ c ∂R.map F, ∀ᵐ x ∂L c, F x = c := by
  obtain ⟨ζ, hζ⟩ : ∃ ζ, ζ = R.map F := ⟨_, rfl⟩
  have : SigmaFinite ζ := by rw [hζ]; infer_instance
  obtain ⟨w, hwpos, hwm, hwint⟩ := exists_pos_lintegral_lt_of_sigmaFinite ζ (ε := 1) one_ne_zero
  have hWm : Measurable (fun c => (w c : ℝ≥0∞)) := hwm.coe_nnreal_ennreal
  have hW0 : ∀ c, (w c : ℝ≥0∞) ≠ 0 := fun c => by simpa using (hwpos c).ne'
  have hWF : Measurable (fun x => (w (F x) : ℝ≥0∞)) := hWm.comp hF
  set RW : Measure Y := R.withDensity (fun x => (w (F x) : ℝ≥0∞)) with hRW
  have lint_RW : ∀ g : Y → ℝ≥0∞, Measurable g → ∫⁻ x, g x ∂RW = ∫⁻ x, (w (F x) : ℝ≥0∞) * g x ∂R := by
    intro g hg
    rw [hRW, lintegral_withDensity_eq_lintegral_mul _ hWF hg]
    rfl
  have hfin : IsFiniteMeasure RW := by
    refine ⟨?_⟩
    have := lint_RW (fun _ => 1) measurable_const
    rw [lintegral_one] at this
    rw [this]
    simp only [mul_one]
    rw [← lintegral_map hWm hF, ← hζ]
    exact hwint.trans ENNReal.one_lt_top
  set ρ : Measure (ℝ × Y) := RW.map (fun x => (F x, x)) with hρ
  have hpair : Measurable (fun x => (F x, x)) := hF.prodMk measurable_id
  have hfst : ρ.fst = ζ.withDensity (fun c => (w c : ℝ≥0∞)) := by
    have e : (RW.map (fun x => (F x, x))).fst = RW.map F := Measure.fst_map_prodMk hF measurable_id
    rw [hρ, e]
    refine Measure.ext_of_lintegral _ fun g hg => ?_
    have hgF : Measurable (fun x => g (F x)) := hg.comp hF
    have hm : Measurable (fun c => (w c : ℝ≥0∞) * g c) := hWm.mul hg
    rw [lintegral_map hg hF, lint_RW _ hgF, lintegral_withDensity_eq_lintegral_mul _ hWm hg, hζ,
      ← lintegral_map hm hF]
    rfl
  have hdis : ρ.fst ⊗ₘ ρ.condKernel = ρ := ρ.disintegrate ρ.condKernel
  have hFc : ∀ᵐ c ∂ρ.fst, ∀ᵐ x ∂ρ.condKernel c, F x = c := by
    have h1 : ∀ᵐ z ∂ρ, F z.2 = z.1 := by
      rw [hρ, ae_map_iff hpair.aemeasurable (show MeasurableSet {z : ℝ × Y | F z.2 = z.1} from
        measurableSet_eq_fun (hF.comp measurable_snd) measurable_fst)]
      exact ae_of_all _ fun x => rfl
    rw [← hdis] at h1
    exact Measure.ae_ae_of_ae_compProd h1
  have hac : ζ ≪ ρ.fst := by
    rw [hfst]
    exact withDensity_absolutelyContinuous' hWm.aemeasurable (ae_of_all _ hW0)
  refine ⟨ρ.condKernel, inferInstance, ?_, ?_⟩
  swap
  · rw [← hζ]; exact hac.ae_le hFc
  rw [← hζ]
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  rw [Measure.lintegral_bind ρ.condKernel.aemeasurable hg.aemeasurable]
  have hinv : Measurable (fun z : ℝ × Y => g z.2 * (w z.1 : ℝ≥0∞)⁻¹) :=
    (hg.comp measurable_snd).mul (hWm.comp measurable_fst).inv
  have hcancel : ∀ (c : ℝ) (a : ℝ≥0∞), (w c : ℝ≥0∞) * (a * (w c : ℝ≥0∞)⁻¹) = a := by
    intro c a
    rw [mul_comm a, ← mul_assoc, ENNReal.mul_inv_cancel (hW0 c) ENNReal.coe_ne_top, one_mul]
  have h1 : ∫⁻ x, g x ∂R = ∫⁻ z, g z.2 * (w z.1 : ℝ≥0∞)⁻¹ ∂ρ := by
    have hgi : Measurable (fun x => g x * (w (F x) : ℝ≥0∞)⁻¹) := hg.mul hWF.inv
    rw [hρ, lintegral_map hinv hpair, lint_RW _ hgi]
    simp only [hcancel]
  have hinner : Measurable (fun c => ∫⁻ x, g x ∂ρ.condKernel c) := hg.lintegral_kernel
  rw [h1]
  conv_lhs => rw [← hdis]
  rw [Measure.lintegral_compProd hinv]
  simp only [lintegral_mul_const _ hg]
  have hm2 : Measurable (fun c => (∫⁻ x, g x ∂ρ.condKernel c) * (w c : ℝ≥0∞)⁻¹) := hinner.mul hWm.inv
  rw [hfst, lintegral_withDensity_eq_lintegral_mul _ hWm hm2]
  refine lintegral_congr fun c => ?_
  exact hcancel c _

/-- A property almost sure for the image under `G` is almost sure on almost every fibre. -/
theorem ae_fiber {Y X : Type} [MeasurableSpace Y] [MeasurableSpace X] (R : Measure Y) (ζ : Measure ℝ)
    (L : Kernel ℝ Y) (hR : R = ζ.bind L) (G : Y → X) (hG : Measurable G) {P : X → Prop}
    (h : ∀ᵐ x ∂R.map G, P x) : ∀ᵐ c ∂ζ, ∀ᵐ x ∂(L c).map G, P x := by
  obtain ⟨N, hsub, hN, h0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  rw [Measure.map_apply hG hN] at h0
  have h1 : ∀ᵐ y ∂ζ.bind L, G y ∉ N := by
    rw [← hR]
    exact measure_eq_zero_iff_ae_notMem.1 h0
  filter_upwards [ae_of_bind ζ L L.aemeasurable h1] with c hc
  refine ae_iff.2 (measure_mono_null hsub ?_)
  rw [Measure.map_apply hG hN]
  exact measure_eq_zero_iff_ae_notMem.2 hc

theorem map_pair_of_given {Y X Z : Type} [MeasurableSpace Y] [MeasurableSpace X] [MeasurableSpace Z]
    (R : Measure Y) (G : Y → X) (hG : Measurable G) (H : Y → Z) (hH : Measurable H)
    (κ : Kernel X Z) [IsMarkovKernel κ] [SigmaFinite (R.map G)]
    (hrect : ∀ (A : Set X) (B : Set Z), MeasurableSet A → MeasurableSet B →
      R {y | G y ∈ A ∧ H y ∈ B} = ∫⁻ x in A, κ x B ∂R.map G) :
    R.map (fun y => (G y, H y)) = R.map G ⊗ₘ κ := by
  obtain ⟨ν, hν⟩ : ∃ ν, ν = R.map G := ⟨_, rfl⟩
  have : SigmaFinite ν := by rw [hν]; infer_instance
  have hGH : Measurable (fun y => (G y, H y)) := hG.prodMk hH
  rw [← hν] at hrect ⊢
  have hcover : ⋃ n, (spanningSets ν n ×ˢ (univ : Set Z)) = univ := by
    rw [← iUnion_prod_const, iUnion_spanningSets, univ_prod_univ]
  have key : ∀ n, (R.map (fun y => (G y, H y))).restrict (spanningSets ν n ×ˢ univ) =
      (ν ⊗ₘ κ).restrict (spanningSets ν n ×ˢ univ) := by
    intro n
    have hSm := measurableSet_spanningSets ν n
    have hval : ∀ (A : Set X) (B : Set Z), MeasurableSet A → MeasurableSet B →
        (R.map (fun y => (G y, H y))).restrict (spanningSets ν n ×ˢ univ) (A ×ˢ B) =
          (ν ⊗ₘ κ).restrict (spanningSets ν n ×ˢ univ) (A ×ˢ B) := by
      intro A B hA hB
      have hAS : MeasurableSet (A ∩ spanningSets ν n) := hA.inter hSm
      rw [Measure.restrict_apply (hA.prod hB), Measure.restrict_apply (hA.prod hB), prod_inter_prod,
        inter_univ, Measure.map_apply hGH (hAS.prod hB), Measure.compProd_apply_prod hAS hB]
      exact hrect _ B hAS hB
    have hfin : IsFiniteMeasure ((ν ⊗ₘ κ).restrict (spanningSets ν n ×ˢ univ)) := by
      refine ⟨?_⟩
      rw [Measure.restrict_apply_univ, Measure.compProd_apply_prod hSm MeasurableSet.univ]
      simp only [measure_univ, lintegral_const, Measure.restrict_apply_univ, one_mul]
      exact measure_spanningSets_lt_top ν n
    have hfin' : IsFiniteMeasure ((R.map (fun y => (G y, H y))).restrict (spanningSets ν n ×ˢ univ)) := by
      refine ⟨?_⟩
      have := hval univ univ MeasurableSet.univ MeasurableSet.univ
      rw [univ_prod_univ] at this
      rw [this]
      exact measure_lt_top _ _
    exact Measure.ext_prod fun {A B} hA hB => hval A B hA hB
  have h1 := (Measure.restrict_iUnion_congr (μ := R.map (fun y => (G y, H y))) (ν := ν ⊗ₘ κ)
    (s := fun n => spanningSets ν n ×ˢ (univ : Set Z))).2 key
  rwa [hcover, Measure.restrict_univ, Measure.restrict_univ] at h1

/-- A conditional law given `G` stays one on almost every fibre of a function of `G`. -/
theorem given_fiber {Y X Z : Type} [MeasurableSpace Y] [MeasurableSpace X] [MeasurableSpace Z]
    [StandardBorelSpace X] [StandardBorelSpace Z] [Nonempty Z]
    (R : Measure Y) (ζ : Measure ℝ) [SigmaFinite ζ] (L : Kernel ℝ Y) [IsMarkovKernel L] (hR : R = ζ.bind L)
    (F : Y → ℝ) (hF : Measurable F) (hFL : ∀ᵐ c ∂ζ, ∀ᵐ y ∂L c, F y = c)
    (G : Y → X) (hG : Measurable G) (g : X → ℝ) (hg : Measurable g) (hFg : ∀ᵐ y ∂R, F y = g (G y))
    (H : Y → Z) (hH : Measurable H) [SigmaFinite (R.map G)] (K : X → Measure Z) (hK : Given R G H K) :
    ∃ κ : Kernel X Z, IsMarkovKernel κ ∧ (∀ᵐ x ∂R.map G, κ x = K x) ∧ ∀ᵐ c ∂ζ, Given (L c) G H κ := by
  obtain ⟨κ, hκm, hκ⟩ := markov_version (R.map G) K hK.2.2.1 hK.2.2.2.1
  refine ⟨κ, hκm, hκ, ?_⟩
  have hGH : Measurable (fun y => (G y, H y)) := hG.prodMk hH
  have hpairR : R.map (fun y => (G y, H y)) = R.map G ⊗ₘ κ := by
    refine map_pair_of_given R G hG H hH κ fun A B hA hB => ?_
    have h1 := hK.2.2.2.2 A B hA hB
    have hKB : AEMeasurable (fun x => K x B) (R.map G) :=
      (Measure.measurable_coe hB).comp_aemeasurable hK.2.2.1
    rw [h1, ← setLintegral_law R G hG.aemeasurable _ hKB A hA]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hκ] with x hx
    rw [hx]
  obtain ⟨w, hwpos, hwm, hwint⟩ := exists_pos_lintegral_lt_of_sigmaFinite ζ (ε := 1) one_ne_zero
  have hWm : Measurable (fun c => (w c : ℝ≥0∞)) := hwm.coe_nnreal_ennreal
  have hW0 : ∀ c, (w c : ℝ≥0∞) ≠ 0 := fun c => by simpa using (hwpos c).ne'
  set ζ' : Measure ℝ := ζ.withDensity (fun c => (w c : ℝ≥0∞)) with hζ'
  have hζ'fin : IsFiniteMeasure ζ' :=
    isFiniteMeasure_withDensity (hwint.trans ENNReal.one_lt_top).ne
  have hac : ζ ≪ ζ' := withDensity_absolutelyContinuous' hWm.aemeasurable (ae_of_all _ hW0)
  set η₁ : Kernel ℝ (X × Z) := L.map (fun y => (G y, H y)) with hη₁
  set η₂ : Kernel ℝ (X × Z) := (L.map G) ⊗ₖ (Kernel.prodMkLeft ℝ κ) with hη₂
  have h1m : IsMarkovKernel η₁ := by rw [hη₁]; exact Kernel.IsMarkovKernel.map _ hGH
  have hLG : IsMarkovKernel (L.map G) := Kernel.IsMarkovKernel.map _ hG
  have h2m : IsMarkovKernel η₂ := by rw [hη₂]; infer_instance
  have lint_down : ∀ h : Y → ℝ≥0∞, Measurable h →
      ∫⁻ c, ∫⁻ y, h y ∂L c ∂ζ' = ∫⁻ y, (w (F y) : ℝ≥0∞) * h y ∂R := by
    intro h hh
    have hm : Measurable (fun c => ∫⁻ y, h y ∂L c) := hh.lintegral_kernel
    have hwF : Measurable (fun y => (w (F y) : ℝ≥0∞) * h y) := (hWm.comp hF).mul hh
    rw [hζ', lintegral_withDensity_eq_lintegral_mul _ hWm hm]
    conv_rhs => rw [hR, Measure.lintegral_bind L.aemeasurable hwF.aemeasurable]
    refine lintegral_congr_ae ?_
    filter_upwards [hFL] with c hc
    simp only [Pi.mul_apply]
    rw [← lintegral_const_mul _ hh]
    refine lintegral_congr_ae ?_
    filter_upwards [hc] with y hy
    rw [hy]
  have heq : ζ' ⊗ₘ η₁ = ζ' ⊗ₘ η₂ := by
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    rw [Measure.lintegral_compProd hf, Measure.lintegral_compProd hf]
    have hfGH : Measurable (fun a : ℝ × Y => f (a.1, (G a.2, H a.2))) :=
      hf.comp (measurable_fst.prodMk (hGH.comp measurable_snd))
    have e1 : ∫⁻ c, ∫⁻ z, f (c, z) ∂η₁ c ∂ζ' =
        ∫⁻ a, (w (g a.1) : ℝ≥0∞) * f (g a.1, a) ∂R.map (fun y => (G y, H y)) := by
      have hk : Measurable (fun a : X × Z => (w (g a.1) : ℝ≥0∞) * f (g a.1, a)) :=
        (hWm.comp (hg.comp measurable_fst)).mul
          (hf.comp ((hg.comp measurable_fst).prodMk measurable_id))
      have hfy : Measurable (fun y => f (F y, (G y, H y))) := hf.comp (hF.prodMk hGH)
      have h3 : ∫⁻ c, ∫⁻ z, f (c, z) ∂η₁ c ∂ζ' = ∫⁻ c, ∫⁻ y, f (F y, (G y, H y)) ∂L c ∂ζ' := by
        refine lintegral_congr_ae ?_
        have hFL' : ∀ᵐ c ∂ζ', ∀ᵐ y ∂L c, F y = c :=
          (withDensity_absolutelyContinuous _ _).ae_le hFL
        filter_upwards [hFL'] with c hc
        have hfc : Measurable (fun z => f (c, z)) := hf.comp measurable_prodMk_left
        rw [hη₁, Kernel.map_apply _ hGH, lintegral_map hfc hGH]
        refine lintegral_congr_ae ?_
        filter_upwards [hc] with y hy
        rw [hy]
      rw [h3, lint_down _ hfy, lintegral_map hk hGH]
      refine lintegral_congr_ae ?_
      filter_upwards [hFg] with y hy
      simp only [hy]
    have e2 : ∫⁻ c, ∫⁻ z, f (c, z) ∂η₂ c ∂ζ' =
        ∫⁻ x, ∫⁻ z, (w (g x) : ℝ≥0∞) * f (g x, (x, z)) ∂κ x ∂R.map G := by
      set Φ : ℝ × X → ℝ≥0∞ := fun a => ∫⁻ z, f (a.1, (a.2, z)) ∂κ a.2 with hΦ
      have hΦm : Measurable Φ := by
        have : Measurable (fun b : (ℝ × X) × Z => f (b.1.1, (b.1.2, b.2))) :=
          hf.comp ((measurable_fst.comp measurable_fst).prodMk
            ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
        exact this.lintegral_kernel_prod_right' (κ := κ.comap Prod.snd measurable_snd)
      have hΦg : Measurable (fun x => Φ (g x, x)) := hΦm.comp (hg.prodMk measurable_id)
      have hΦy : Measurable (fun y => Φ (F y, G y)) := hΦm.comp (hF.prodMk hG)
      have h3 : ∫⁻ c, ∫⁻ z, f (c, z) ∂η₂ c ∂ζ' = ∫⁻ c, ∫⁻ y, Φ (F y, G y) ∂L c ∂ζ' := by
        refine lintegral_congr_ae ?_
        have hFL' : ∀ᵐ c ∂ζ', ∀ᵐ y ∂L c, F y = c :=
          (withDensity_absolutelyContinuous _ _).ae_le hFL
        filter_upwards [hFL'] with c hc
        have hfc : Measurable (fun z => f (c, z)) := hf.comp measurable_prodMk_left
        have hΦc : Measurable (fun x => Φ (c, x)) := hΦm.comp measurable_prodMk_left
        rw [hη₂, Kernel.lintegral_compProd _ _ _ hfc, Kernel.map_apply _ hG]
        change ∫⁻ x, Φ (c, x) ∂(L c).map G = _
        rw [lintegral_map hΦc hG]
        refine lintegral_congr_ae ?_
        filter_upwards [hc] with y hy
        rw [hy]
      have hwΦ : Measurable (fun x => (w (g x) : ℝ≥0∞) * Φ (g x, x)) := (hWm.comp hg).mul hΦg
      have h4 : ∫⁻ y, (w (F y) : ℝ≥0∞) * Φ (F y, G y) ∂R =
          ∫⁻ x, (w (g x) : ℝ≥0∞) * Φ (g x, x) ∂R.map G := by
        rw [lintegral_map hwΦ hG]
        refine lintegral_congr_ae ?_
        filter_upwards [hFg] with y hy
        rw [hy]
      rw [h3, lint_down _ hΦy, h4]
      refine lintegral_congr fun x => ?_
      have : Measurable (fun z => f (g x, (x, z))) :=
        hf.comp (measurable_const.prodMk measurable_prodMk_left)
      rw [lintegral_const_mul _ this]
    have hk : Measurable (fun a : X × Z => (w (g a.1) : ℝ≥0∞) * f (g a.1, a)) :=
      (hWm.comp (hg.comp measurable_fst)).mul
        (hf.comp ((hg.comp measurable_fst).prodMk measurable_id))
    rw [e1, e2, hpairR, Measure.lintegral_compProd hk]
  have hη : ∀ᵐ c ∂ζ, η₁ c = η₂ c := hac.ae_le (Kernel.ae_eq_of_compProd_eq heq)
  have hKK := ae_fiber R ζ L hR G hG hκ
  filter_upwards [hη, hKK] with c hc hKc
  refine ⟨hG.aemeasurable, hH.aemeasurable, κ.aemeasurable,
    ae_of_all _ fun x => inferInstance, fun A B hA hB => ?_⟩
  have h1 := congrArg (fun m : Measure (X × Z) => m (A ×ˢ B)) hc
  simp only [hη₁, hη₂] at h1
  rw [Kernel.map_apply _ hGH, Measure.map_apply hGH (hA.prod hB),
    Kernel.compProd_apply (hA.prod hB), Kernel.map_apply _ hG] at h1
  have e3 : ∀ x, (Kernel.prodMkLeft ℝ κ) (c, x) (Prod.mk x ⁻¹' (A ×ˢ B)) =
      A.indicator (fun x => κ x B) x := by
    intro x
    change κ x (Prod.mk x ⁻¹' (A ×ˢ B)) = _
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx, mk_preimage_prod_right hx]
    · rw [indicator_of_notMem hx, mk_preimage_prod_right_eq_empty hx, measure_empty]
  simp only [e3] at h1
  rw [lintegral_indicator hA] at h1
  have hκB : AEMeasurable (fun x => κ x B) ((L c).map G) := (κ.measurable_coe hB).aemeasurable
  rw [setLintegral_law (L c) G hG.aemeasurable _ hκB A hA] at h1
  exact h1

/-! ## The root -/

theorem n80_5_of (p : PairParameters) (M : OuterObservation) (hp : p.good) (hM : M.good) (hm : M.matched p)
    (h79 : N79_1) (hEdge : EdgeAngleBorel) (hGrow : GrowNull p)
    (hDriftOf : p.good → N79_1 → EdgeAngleBorel → GrowNull p → DriftRead p) (hDisk : DiskLimit p) (hRay : RayReading p)
    (hDom : Domination p)
    (s : ℕ → ℝ) (μ : ℕ → Measure AnnularCut) (hs : selectedTransitions p M s μ)
    (R : Measure (markedHistory M)) (h : unselectedEntrance p M s μ R)
    (ζ : Measure ℝ) (hζ : gaussianSteps p s ζ (R.map Prod.fst)) :
    let F := fun x : markedHistory M => annularLimit p x.1
    let V := win (D \ {0})
    ∃ L : ℝ → Measure (markedHistory M), AEMeasurable L ζ ∧ R = Measure.bind ζ L ∧
      ∀ᵐ c ∂ζ,
        IsProbabilityMeasure (L c) ∧
        HasLawOn (L c) (fun x => M.diskFieldAtZero p x.2)
          ((M.regularDisk p c).map (restrictField V)) ∧
        (∀ n, Conditional (L c) (fun x => x.1 n) id
          (fun I J => HasLawOn J (fun x => restrictField I.window x.2) (I.gaussian p))) ∧
        ∃ t₀ : ℝ, ∀ t ≤ t₀,
          durableInitial p M c t (L c) ∧
          durableInitial p M c t (normalize ((L c).withDensity
            (fun x => (x.1 0).successProbability p))) ∧
          (∀ᵐ x ∂L c, F x = c) := by
  intro F V
  have hDrift : DriftRead p := hDriftOf hp h79 hEdge hGrow
  have hSC : StandardBorelSpace AnnularCut := cut_standard
  have hSF : StandardBorelSpace (Fld (win (pt ⁻¹' (M.region \ {pt 0})))) :=
    LQGMetric.standardBorelSpace_distOn _
  have hNF : Nonempty (Fld (win (pt ⁻¹' (M.region \ {pt 0})))) := ⟨0⟩
  have hDr := hDrift M hM hm s μ hs R h ζ hζ
  have hRy := hRay M hM hm s μ hs R h
  have hDm := hDom M hM hm s μ hs R h ζ hζ
  have hDk := hDisk M hM hm s hs.1 hs.2.1
  obtain ⟨hsmono, hstop, hμ, htrans⟩ := hs
  obtain ⟨hu1, hu2, hu3, -⟩ := h
  have hμp : ∀ n, IsProbabilityMeasure (μ n) := fun n => (hμ n).1
  have hne : Nonempty AnnularCut := nonempty_of_isProbabilityMeasure (μ 0)
  have hμae : ∀ n, ∀ᵐ I ∂μ n, I.marked ∧ I.separated ∧ I.outer = M ∧ I.modulus = s n ∧
      0 < I.successProbability p := fun n =>
    (hμ n).2.mono fun I h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
  have hReval : ∀ n, R.map (fun x : markedHistory M => x.1 n) = removeSelection p (μ n) :=
    fun n => (hu1 n).1
  have hνμ : ∀ n, removeSelection p (μ n) ≪ μ n := fun n => withDensity_absolutelyContinuous _ _
  have hνσ : ∀ n, SigmaFinite (removeSelection p (μ n)) := by
    intro n
    have := hμp n
    unfold removeSelection
    refine SigmaFinite.withDensity_of_ne_top ?_
    filter_upwards [hμae n] with I hI
    exact ENNReal.inv_ne_top.2 hI.2.2.2.2.ne'
  have hev : ∀ n, Measurable (fun x : markedHistory M => x.1 n) := fun n =>
    (measurable_pi_apply n).comp measurable_fst
  have hRσ : ∀ n, SigmaFinite (R.map (fun x : markedHistory M => x.1 n)) := fun n => by
    rw [hReval n]; exact hνσ n
  have hGood : ∀ n, ∀ᵐ x ∂R, (x.1 n).marked ∧ (x.1 n).separated ∧ (x.1 n).outer = M ∧
      (x.1 n).modulus = s n := by
    intro n
    have h1 : ∀ᵐ I ∂removeSelection p (μ n), I.marked ∧ I.separated ∧ I.outer = M ∧ I.modulus = s n :=
      (hνμ n).ae_le ((hμae n).mono fun I h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩)
    rw [← hReval n] at h1
    exact ae_of_ae_map (hev n).aemeasurable h1
  have hsupp : ∀ᵐ x ∂R, (∀ n, (x.1 n).marked ∧ (x.1 n).separated ∧ (x.1 n).outer = M ∧
      (x.1 n).modulus = s n) ∧ (⋃ n, (x.1 n).region) = M.region \ {pt 0} ∧
      ∀ i n, i < n → (x.1 n).stub.StrictPrefix (x.1 i).stub := by
    filter_upwards [ae_all_iff.2 hGood, hu3] with x h1 h2
    exact ⟨h1, h2.2.1, h2.2.2⟩
  -- the drift
  have hslμ : ∀ n, AEMeasurable (fun I : AnnularCut => I.slope p) (μ n) := fun n => by
    have := hμp n
    exact slope_aemeasurable hEdge p M (μ n) ((hμae n).mono fun I h => ⟨h.1, h.2.2.1⟩)
  have hslR : ∀ n, AEMeasurable (fun x : markedHistory M => (x.1 n).slope p) R := by
    intro n
    have h1 : AEMeasurable (fun I : AnnularCut => I.slope p) (R.map fun x : markedHistory M => x.1 n) := by
      rw [hReval n]; exact (hslμ n).mono_ac (hνμ n)
    exact h1.comp_aemeasurable (hev n).aemeasurable
  obtain ⟨hconv, hmapζ, hform⟩ := hζ
  have hconvR : ∀ᵐ x ∂R, Tendsto (fun n => (x.1 n).slope p) atTop (𝓝 (F x)) :=
    ae_of_ae_map measurable_fst.aemeasurable hconv
  have hFm : AEMeasurable F R := aemeasurable_of_tendsto_metrizable_ae atTop hslR hconvR
  have hQeval : ∀ n, (R.map Prod.fst).map (fun I : ℕ → AnnularCut => I n) = removeSelection p (μ n) := by
    intro n
    rw [Measure.map_map (measurable_pi_apply n) measurable_fst]
    exact hReval n
  have hslQ : ∀ n, AEMeasurable (fun I : ℕ → AnnularCut => (I n).slope p) (R.map Prod.fst) := by
    intro n
    have h1 : AEMeasurable (fun J : AnnularCut => J.slope p)
        ((R.map Prod.fst).map fun I : ℕ → AnnularCut => I n) := by
      rw [hQeval n]; exact (hslμ n).mono_ac (hνμ n)
    exact h1.comp_aemeasurable (measurable_pi_apply n).aemeasurable
  have hcQ : AEMeasurable (fun I : ℕ → AnnularCut => limUnder atTop (fun n => (I n).slope p))
      (R.map Prod.fst) := aemeasurable_of_tendsto_metrizable_ae atTop hslQ hconv
  have hζF : ζ = R.map (hFm.mk F) := by
    rw [← hmapζ, AEMeasurable.map_map_of_aemeasurable hcQ measurable_fst.aemeasurable]
    exact Measure.map_congr hFm.ae_eq_mk
  -- the law of the drift is sigma finite
  have hζfin : ∀ a : ℝ, ζ (Icc (-a) a) < ⊤ := by
    intro a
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
    obtain ⟨u, hu⟩ : ∃ u : ℝ≥0, u = (s 0)⁻¹.toNNReal := ⟨_, rfl⟩
    have hK : ∃ K : ℕ, P {X | |X u| ≤ K} ≠ 0 := by
      by_contra hc
      have h0 : ∀ K : ℕ, P {X | |X u| ≤ K} = 0 := fun K => by
        by_contra h; exact hc ⟨K, h⟩
      have hcov : (⋃ K : ℕ, {X : ℝ≥0 → ℝ | |X u| ≤ K}) = univ := by
        refine eq_univ_of_forall fun X => ?_
        obtain ⟨K, hK⟩ := exists_nat_ge |X u|
        exact mem_iUnion.2 ⟨K, hK⟩
      have := measure_iUnion_null (μ := P) h0
      rw [hcov, measure_univ] at this
      exact one_ne_zero this
    obtain ⟨K, hK⟩ := hK
    have hBm : MeasurableSet {z : ℝ × (Fin (0+1) → ℝ) | |z.1| ≤ a ∧ |z.2 0 - z.1| ≤ K} := by
      refine (measurableSet_le (continuous_abs.measurable.comp measurable_fst) measurable_const).inter ?_
      exact measurableSet_le (continuous_abs.measurable.comp
        (((measurable_pi_apply (X := fun _ : Fin (0+1) => ℝ) (0 : Fin (0+1))).comp measurable_snd).sub
          measurable_fst)) measurable_const
    have h1 := hform 0 (({z : ℝ × (Fin (0+1) → ℝ) | |z.1| ≤ a ∧ |z.2 0 - z.1| ≤ K}).indicator
        (1 : ℝ × (Fin (0+1) → ℝ) → ℝ≥0∞))
      (measurable_one.indicator hBm)
    rw [← hP] at h1
    have hRHS : ∀ b : ℝ, ∫⁻ X, ({z : ℝ × (Fin (0+1) → ℝ) | |z.1| ≤ a ∧ |z.2 0 - z.1| ≤ K}).indicator 1
        (b, fun i : Fin (0+1) => b + X ((s i)⁻¹.toNNReal)) ∂P =
        (Icc (-a) a).indicator (fun _ => P {X | |X u| ≤ K}) b := by
      intro b
      have hS : MeasurableSet {X : ℝ≥0 → ℝ | |X u| ≤ K} :=
        measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply u)) measurable_const
      have e : ∀ X : ℝ≥0 → ℝ,
          ({z : ℝ × (Fin (0+1) → ℝ) | |z.1| ≤ a ∧ |z.2 0 - z.1| ≤ K}).indicator
            (1 : ℝ × (Fin (0+1) → ℝ) → ℝ≥0∞)
            (b, fun i : Fin (0+1) => b + X ((s i)⁻¹.toNNReal)) =
          (Icc (-a) a).indicator (fun _ => ({X : ℝ≥0 → ℝ | |X u| ≤ K}).indicator (1 : (ℝ≥0 → ℝ) → ℝ≥0∞) X) b := by
        intro X
        have e0 : b + X ((s ((0 : Fin (0+1)) : ℕ))⁻¹.toNNReal) - b = X u := by
          rw [hu]; simp
        by_cases hb : b ∈ Icc (-a) a
        · rw [indicator_of_mem hb]
          have hb' : |b| ≤ a := abs_le.2 hb
          simp only [indicator_apply, mem_setOf_eq, hb', true_and, e0, Pi.one_apply]
        · rw [indicator_of_notMem hb]
          exact indicator_of_notMem (fun h => hb (abs_le.1 h.1)) _
      simp only [e]
      by_cases hb : b ∈ Icc (-a) a
      · simp only [indicator_of_mem hb]
        exact lintegral_indicator_one hS
      · simp only [indicator_of_notMem hb, lintegral_zero]
    simp only [hRHS] at h1
    rw [lintegral_indicator_const measurableSet_Icc] at h1
    have hLHS : ∫⁻ I, ({z : ℝ × (Fin (0+1) → ℝ) | |z.1| ≤ a ∧ |z.2 0 - z.1| ≤ K}).indicator 1
        (limUnder atTop (fun n => (I n).slope p), fun i : Fin (0+1) => (I i).slope p)
          ∂(R.map Prod.fst) < ⊤ := by
      have hle : ∫⁻ I, ({z : ℝ × (Fin (0+1) → ℝ) | |z.1| ≤ a ∧ |z.2 0 - z.1| ≤ K}).indicator 1
          (limUnder atTop (fun n => (I n).slope p), fun i : Fin (0+1) => (I i).slope p)
            ∂(R.map Prod.fst) ≤
          (R.map Prod.fst) ((fun I : ℕ → AnnularCut => I 0) ⁻¹' {J : AnnularCut | |J.slope p| ≤ a+K}) := by
        refine le_trans (lintegral_mono fun I => ?_) (lintegral_indicator_one_le _)
        by_cases hI : (limUnder atTop (fun n => (I n).slope p), fun i : Fin (0+1) => (I i).slope p) ∈
            {z : ℝ × (Fin (0+1) → ℝ) | |z.1| ≤ a ∧ |z.2 0 - z.1| ≤ K}
        · have h2 : I ∈ (fun I : ℕ → AnnularCut => I 0) ⁻¹' {J : AnnularCut | |J.slope p| ≤ a+K} := by
            change |(I 0).slope p| ≤ a+K
            have h3 : |limUnder atTop (fun n => (I n).slope p)| ≤ a := hI.1
            have h4 : |(I 0).slope p - limUnder atTop (fun n => (I n).slope p)| ≤ K := hI.2
            have := abs_add_le ((I 0).slope p - limUnder atTop (fun n => (I n).slope p))
              (limUnder atTop (fun n => (I n).slope p))
            rw [sub_add_cancel] at this
            linarith
          rw [indicator_of_mem hI, indicator_of_mem h2]
          exact le_rfl
        · rw [indicator_of_notMem hI]
          exact zero_le
      refine hle.trans_lt ?_
      have h2 := Measure.le_map_apply (μ := R.map Prod.fst)
        (measurable_pi_apply (X := fun _ : ℕ => AnnularCut) 0).aemeasurable
        {J : AnnularCut | |J.slope p| ≤ a+K}
      rw [hQeval 0] at h2
      exact h2.trans_lt ((hu1 0).2.1 (a+K))
    rw [h1] at hLHS
    exact lt_top_iff_ne_top.2 fun htop => by
      rw [htop, ENNReal.mul_top hK] at hLHS
      exact lt_irrefl _ hLHS
  have hζσ : SigmaFinite ζ := by
    have : IsFiniteMeasureOnCompacts ζ := ⟨fun C hC => by
      obtain ⟨a, ha⟩ := hC.isBounded.subset_closedBall (0 : ℝ)
      rw [Real.closedBall_eq_Icc, zero_sub, zero_add] at ha
      exact (measure_mono ha).trans_lt (hζfin a)⟩
    infer_instance
  -- disintegration
  have hFmk : Measurable (hFm.mk F) := hFm.measurable_mk
  have hσ' : SigmaFinite (R.map (hFm.mk F)) := by rw [← hζF]; exact hζσ
  obtain ⟨L, hLm, hRL, hFL⟩ := disint R (hFm.mk F) hFmk
  rw [← hζF] at hRL hFL
  have hFg : ∀ n, ∃ g : AnnularCut → ℝ, Measurable g ∧ ∀ᵐ x ∂R, hFm.mk F x = g (x.1 n) := by
    intro n
    obtain ⟨g, hg, h1⟩ := hDr n
    refine ⟨g, hg, ?_⟩
    filter_upwards [h1, hFm.ae_eq_mk] with x h2 h3
    rw [← h3]; exact h2
  choose g hgm hg using hFg
  -- conditional laws on the fibres
  have hfield : ∀ n, ∀ᵐ c ∂ζ, Conditional (L c) (fun x => x.1 n) id
      (fun I J => HasLawOn J (fun x => restrictField I.window x.2) (I.gaussian p)) := by
    intro n
    obtain ⟨K, hK, hKR⟩ := (hu1 n).2.2
    have := hRσ n
    have hidm : Measurable (id : markedHistory M → markedHistory M) := measurable_id
    obtain ⟨κ, -, hκ, hfib⟩ := given_fiber R ζ L hRL (hFm.mk F) hFmk hFL (fun x => x.1 n) (hev n)
      (g n) (hgm n) (hg n) id hidm K hK
    have h2 : ∀ᵐ I ∂R.map (fun x : markedHistory M => x.1 n),
        HasLawOn (κ I) (fun x => restrictField I.window x.2) (I.gaussian p) := by
      filter_upwards [hκ, hKR] with I h3 h4
      rw [h3]; exact h4
    filter_upwards [hfib, ae_fiber R ζ L hRL _ (hev n) h2] with c h3 h4
    exact ⟨κ, h3, h4⟩
  have hgrow : ∀ i n, i < n → ∀ᵐ c ∂ζ,
      Given (L c) (fun x => x.1 n) (fun x => x.1 i) (fun J => J.growthLaw p (s i)) := by
    intro i n hin
    have := hRσ n
    have hK := hu2 i n hin
    obtain ⟨κ, hκm, hκ, hfib⟩ := given_fiber R ζ L hRL (hFm.mk F) hFmk hFL (fun x => x.1 n) (hev n)
      (g n) (hgm n) (hg n) (fun x => x.1 i) (hev i) _ hK
    filter_upwards [hfib, ae_fiber R ζ L hRL _ (hev n) hκ] with c h3 h4
    refine ⟨h3.1, h3.2.1, h3.2.2.1.congr h4, ?_, fun A B hA hB => ?_⟩
    · filter_upwards [h4] with I hI
      rw [← hI]
      have := hκm
      infer_instance
    rw [h3.2.2.2.2 A B hA hB]
    have h5 : ∀ᵐ x ∂L c, κ (x.1 n) B = (x.1 n).growthLaw p (s i) B := by
      filter_upwards [ae_of_ae_map (hev n).aemeasurable h4] with x hx
      rw [hx]
    exact lintegral_congr_ae (ae_restrict_of_ae h5)
  -- almost sure properties on the fibres
  have down : ∀ {P : markedHistory M → Prop}, (∀ᵐ x ∂R, P x) → ∀ᵐ c ∂ζ, ∀ᵐ x ∂L c, P x := by
    intro P hP
    rw [hRL] at hP
    exact ae_of_bind ζ L L.aemeasurable hP
  have hlim : ∀ᵐ c ∂ζ, ∀ᵐ x ∂L c, Tendsto (fun n => (x.1 n).slope p) atTop (𝓝 c) ∧ F x = c := by
    have h1 : ∀ᵐ x ∂R, Tendsto (fun n => (x.1 n).slope p) atTop (𝓝 (F x)) ∧ F x = hFm.mk F x :=
      hconvR.and hFm.ae_eq_mk
    filter_upwards [down h1, hFL] with c h2 h3
    filter_upwards [h2, h3] with x h4 h5
    have : F x = c := h4.2.trans h5
    exact ⟨this ▸ h4.1, this⟩
  have hfib : ∀ᵐ c ∂ζ, IsProbabilityMeasure (L c) ∧
      (∀ᵐ x ∂L c, Tendsto (fun n => (x.1 n).slope p) atTop (𝓝 c)) ∧
      (∀ n, Conditional (L c) (fun x => x.1 n) id
        (fun I J => HasLawOn J (fun x => restrictField I.window x.2) (I.gaussian p))) ∧
      (∀ i n, i < n → Given (L c) (fun x => x.1 n) (fun x => x.1 i) (fun J => J.growthLaw p (s i))) := by
    have h1 := ae_all_iff.2 hfield
    have h2 : ∀ᵐ c ∂ζ, ∀ i n, i < n →
        Given (L c) (fun x => x.1 n) (fun x => x.1 i) (fun J => J.growthLaw p (s i)) := by
      refine ae_all_iff.2 fun i => ae_all_iff.2 fun n => ?_
      by_cases hin : i < n
      · exact (hgrow i n hin).mono fun c hc _ => hc
      · exact ae_of_all _ fun c h' => absurd h' hin
    filter_upwards [h1, h2, hlim] with c h3 h4 h5
    exact ⟨inferInstance, h5.mono fun x hx => hx.1, h3, h4⟩
  have hdom := hDm L hLm hRL hfib
  obtain ⟨tr, htr⟩ := hRy
  refine ⟨L, L.aemeasurable, hRL, ?_⟩
  filter_upwards [hfib, hlim, hdom, down hsupp, down htr] with c h1 h2 h3 h4 h5
  obtain ⟨td, htd⟩ := h3
  refine ⟨h1.1, hDk c (L c) h1.1 h1.2.2.1 h4 h1.2.1, h1.2.2.1, min tr td, fun t ht => ?_⟩
  obtain ⟨hGm, hGac⟩ := htd t (ht.trans (min_le_right _ _))
  have hae : ∀ᵐ x ∂L c, Tendsto (fun n => (x.1 n).slope p) atTop (𝓝 c) ∧
      ∃ e : PlaneRay, e.geometricTo t ∧ e.prefixTo t = ((x.1 0).geometricRay).prefixTo t ∧
        ∀ n, (x.1 n).time ≤ t → (x.1 n).stub = e.prefixTo (x.1 n).time := by
    filter_upwards [h1.2.1, h5] with x hx1 hx2
    have h6 := hx2 t (ht.trans (min_le_left _ _))
    exact ⟨hx1, _, h6.1, rfl, h6.2⟩
  refine ⟨⟨hae, hGac⟩, ?_, h2.mono fun x hx => hx.2⟩
  have hac : normalize ((L c).withDensity (fun x => (x.1 0).successProbability p)) ≪ L c :=
    Measure.smul_absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)
  refine ⟨hac.ae_le hae, ?_⟩
  refine Measure.AbsolutelyContinuous.trans (Measure.AbsolutelyContinuous.mk fun S hS h0 => ?_) hGac
  rw [Measure.map_apply_of_aemeasurable hGm hS] at h0
  rw [Measure.map_apply_of_aemeasurable (hGm.mono_ac hac) hS]
  exact hac h0

end IGBlueprint.Root80_5

#check (IGBlueprint.Root80_5.n80_5_of : ∀ (p : IGBlueprint.PairParameters) (M : IGBlueprint.OuterObservation),
  p.good → M.good → M.matched p → IGBlueprint.Root80_5.N79_1 → IGBlueprint.Root80_5.EdgeAngleBorel →
  IGBlueprint.Root80_5.GrowNull p → (p.good → IGBlueprint.Root80_5.N79_1 → IGBlueprint.Root80_5.EdgeAngleBorel →
    IGBlueprint.Root80_5.GrowNull p → IGBlueprint.Root80_5.DriftRead p) →
  IGBlueprint.Root80_5.DiskLimit p → IGBlueprint.Root80_5.RayReading p →
  IGBlueprint.Root80_5.Domination p → _)
#print axioms IGBlueprint.Root80_5.n80_5_of

-- the conclusion is the type of the node `n80_5` itself: the two types are compared as terms
open Lean Elab Tactic Meta in
partial def IGBlueprint.Root80_5.diffTerms (s t : Expr) : StateT Nat MetaM Unit := do
  if s == t then return
  match s, t with
  | .app f u, .app g v => diffTerms f g; diffTerms u v
  | .lam _ d e _, .lam _ d' e' _ => diffTerms d d'; diffTerms e e'
  | .forallE _ d e _, .forallE _ d' e' _ => diffTerms d d'; diffTerms e e'
  | .letE _ d v e _, .letE _ d' v' e' _ => diffTerms d d'; diffTerms v v'; diffTerms e e'
  | .mdata _ e, t => diffTerms e t
  | s, .mdata _ e => diffTerms s e
  | s, t =>
    modify (· + 1)
    if (← get) ≤ 8 then logInfo m!"DIFF {s}\n  VS {t}\n  RAW {toString s}\n  RAW {toString t}"

open Lean Elab Tactic Meta in
elab "sameType" a:ident b:ident : tactic => withMainContext do
  let some x := (← getLCtx).findFromUserName? a.getId | throwError "first"
  let some y := (← getLCtx).findFromUserName? b.getId | throwError "second"
  let s ← instantiateMVars x.type
  let t ← instantiateMVars y.type
  let (_, n) ← (IGBlueprint.Root80_5.diffTerms s t).run 0
  logInfo m!"SAMETYPE differences: {n}"

open MeasureTheory in
example (p : IGBlueprint.PairParameters) (M : IGBlueprint.OuterObservation) (hp : p.good) (hM : M.good)
    (hm : M.matched p) (s : ℕ → ℝ) (μ : ℕ → Measure IGBlueprint.AnnularCut)
    (hs : IGBlueprint.selectedTransitions p M s μ) (R : Measure (IGBlueprint.markedHistory M))
    (h : IGBlueprint.unselectedEntrance p M s μ R) (ζ : Measure ℝ)
    (hζ : IGBlueprint.gaussianSteps p s ζ (R.map Prod.fst))
    (h79 : IGBlueprint.Root80_5.N79_1) (hE : IGBlueprint.Root80_5.EdgeAngleBorel)
    (hG : IGBlueprint.Root80_5.GrowNull p)
    (h1 : p.good → IGBlueprint.Root80_5.N79_1 → IGBlueprint.Root80_5.EdgeAngleBorel →
      IGBlueprint.Root80_5.GrowNull p → IGBlueprint.Root80_5.DriftRead p)
    (h2 : IGBlueprint.Root80_5.DiskLimit p) (h3 : IGBlueprint.Root80_5.RayReading p)
    (h4 : IGBlueprint.Root80_5.Domination p) : True := by
  have node := IGBlueprint.n80_5 p M hp hM hm s μ hs R h ζ hζ
  have root := IGBlueprint.Root80_5.n80_5_of p M hp hM hm h79 hE hG h1 h2 h3 h4 s μ hs R h ζ hζ
  sameType node root
  trivial
