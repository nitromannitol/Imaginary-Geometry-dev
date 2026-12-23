import IGBlueprint.S77OrderedData
import IGBlueprint.S77SupportData
import IGBlueprint.S78AnnulusData
import IGBlueprint.S79GaussianData
import IGBlueprint.S80ClockData
import IGBlueprint.S80EntranceData
import IGBlueprint.S81EndsData
import IGBlueprint.S79Gaussian
import IGBlueprint.S80Clock
import IGBlueprint.Lib.N21_2FinPull
import IGBlueprint.Lib.N76_1FinRead
import IGBlueprint.Lib.N76_1FinDirCov
import IGBlueprint.Lib.N25_2GffLaw
import IGBlueprint.Lib.N25_2FieldBasics
import IGBlueprint.Lib.N4_7
import IGBlueprint.Lib.N36_3Order
import SupercriticalConformalCovariance.GM24.Bridge
import IGBlueprint.S76LimitData
import IGBlueprint.S29ConesData
import IGBlueprint.S29BanksData
import IGBlueprint.S30AccessData
import IGBlueprint.S60ShoreData
import QuantumZipper.Proofs.GFF.K3.Polar
import QuantumZipper.Proofs.GFF.K3.MixedM7D2
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import QuantumZipper.Proofs.GFF.K3.Conformal
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional













/-! # Root of node 80.2: the annular slope read from one circle average (IG.tex, sec:fixedcircle)

Proved here from nodes 79.1 and 80.1 (hypotheses, word for word) and three pieces:
`PieceMean`, `PieceVar` (deterministic: mean and variance of the circle average in a marked cut),
and `PieceConv` (the mollified circle pairings of a zero boundary field converge).
80.1 is not used. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Root802

open QuantumZipper LQGMetric SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal
  IGBlueprint.Lib.N76_1CircleRead IGBlueprint.Lib.N76_1CircleIndex IGBlueprint.Lib.N76_1ZeroWidth
  IGBlueprint.Lib.N76_1CoupledProbe IGBlueprint.Lib.N76_1CirclePatch IGBlueprint.Lib.N76_1PushedTest
  IGBlueprint.Lib.N76_1TargetSmooth IGBlueprint.Lib.N76_1SourceMixture IGBlueprint.Lib.N76_1TargetDensity
  IGBlueprint.Lib.N76_1BumpScale IGBlueprint.Lib.N76_1Fin

/-! ### The records are standard Borel (the proofs of the root of node 80.4, after `N79_1Standard`) -/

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

-- the curve space keeps only the topology of its metric, as elsewhere in the library
attribute [-instance] curveTopology

/-! ### Node texts, word for word -/

def T79_1 : Prop := ∀ (p : PairParameters) (I : AnnularCut) (hp : p.good)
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

def T80_1 : Prop := ∀ (p : PairParameters) (hp : p.good) (M : OuterObservation) (hM : M.good) (hm : M.matched p),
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

def T80_2 : Prop := ∀ (p : PairParameters) (hp : p.good) (M : OuterObservation) (hM : M.good) (hm : M.matched p)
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

example : T79_1 := n79_1
example : T80_1 := n80_1
example : T80_2 := n80_2

/-! ### Pieces -/

/-- The window of `diskField`: the part of the unit disk that the chart sends into the region of the cut. -/
def diskWin (J : AnnularCut) : Window :=
  win (D ∩ (pt ∘ localCoord J.outer.diskChart) ⁻¹' J.region)

/-- Piece: the mean of the field in disk coordinates is continuous, and its average on the circle of radius
`a` is the outer value plus `log (1/a)` times the slope. -/
def PieceMean : Prop :=
  ∀ p : PairParameters, p.good → ∀ J : AnnularCut, J.marked → J.outer.matched p →
    ∀ a ∈ Ioo (0:ℝ) 1, testCircle J a →
      ContinuousOn (fun z => J.physicalMean p (localCoord J.outer.diskChart z)) (points (diskWin J)) ∧
      Real.circleAverage (fun z => J.physicalMean p (localCoord J.outer.diskChart z)) 0 a =
        J.outer.diskMean p 0 + Real.log a⁻¹ * J.slope p

/-- Piece: the variance of the mollified circle pairings tends to `L - L^2/s`. -/
def PieceVar : Prop :=
  ∀ J : AnnularCut, J.marked → ∀ a ∈ Ioo (0:ℝ) 1, testCircle J a →
    Tendsto (fun n => zeroGFFTestCov (diskWin J) (circleTest (U := diskWin J) 0 a n)
        (circleTest (U := diskWin J) 0 a n)) atTop
      (𝓝 (Real.log a⁻¹ - (Real.log a⁻¹)^2 / J.modulus))

/-! ### Helpers for the variance piece -/

/-- The disk window of a marked cut is read through an injective conformal chart. -/
theorem pvChart (J : AnnularCut) (hJ : J.marked) :
    (∀ z, z ∈ points (diskWin J) ↔ z ∈ D ∧ J.outer.diskChart (pt z) ∈ J.region) ∧
    InjOn J.outer.diskChart disc ∧
    IsConformalBijection (localCoord J.outer.diskChart) (diskWin J) J.window ∧
    points J.window = pt ⁻¹' J.region := by
  obtain ⟨⟨hp1, -, -, hext, -⟩, -, -, -, hmap, -⟩ := hJ
  obtain ⟨-, -, hbij, hcont, hdiff⟩ := hext.1
  have hpole : pole ∉ J.outer.region := fun h =>
    connectedComponentIn_subset _ _ h (Or.inl ⟨1, unitInterval.one_mem, hp1⟩)
  have hopen : IsOpen J.region := hmap.1.2.1.1
  have hsub : J.region ⊆ J.outer.region := sdiff_subset
  have hD : ∀ z ∈ D, pt z ∈ disc := fun z hz => ⟨z, hz, rfl⟩
  have hval : ∀ z ∈ D, pt (localCoord J.outer.diskChart z) = J.outer.diskChart (pt z) := by
    intro z hz
    have h1 : J.outer.diskChart (pt z) ∈ J.outer.region := hbij.mapsTo (hD z hz)
    have h2 : J.outer.diskChart (pt z) ≠ pole := fun h => hpole (h ▸ h1)
    obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 h2
    show pt (value (J.outer.diskChart (pt z))) = _
    rw [← hw]; rfl
  have hDo : IsOpen D := Metric.isOpen_ball
  have hcontpt : ContinuousOn (fun z => J.outer.diskChart (pt z)) D :=
    hcont.comp OnePoint.continuous_coe.continuousOn hD
  have hV : IsOpen (D ∩ (pt ∘ localCoord J.outer.diskChart) ⁻¹' J.region) := by
    have : D ∩ (pt ∘ localCoord J.outer.diskChart) ⁻¹' J.region =
        D ∩ (fun z => J.outer.diskChart (pt z)) ⁻¹' J.region := by
      ext z
      constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨h1, ?_⟩
      · rw [mem_preimage, ← hval z h1]; exact h2
      · rw [mem_preimage, Function.comp_apply, hval z h1]; exact h2
    rw [this]; exact hcontpt.isOpen_inter_preimage hDo hopen
  have hmem : ∀ z, z ∈ points (diskWin J) ↔ z ∈ D ∧ J.outer.diskChart (pt z) ∈ J.region := by
    intro z
    show z ∈ interior (D ∩ (pt ∘ localCoord J.outer.diskChart) ⁻¹' J.region) ↔ _
    rw [hV.interior_eq]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, hval z h1 ▸ h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, show pt (localCoord J.outer.diskChart z) ∈ J.region by rw [hval z h1]; exact h2⟩
  have hwin : points J.window = pt ⁻¹' J.region :=
    (hopen.preimage OnePoint.continuous_coe).interior_eq
  refine ⟨hmem, hbij.injOn, ⟨?_, ?_, ?_, ?_⟩, hwin⟩
  · intro z hz
    have h := (hmem z).1 hz
    have h2 : J.outer.diskChart (pt z) ≠ pole := fun e => hpole (e ▸ hsub h.2)
    exact (hdiff z (hD z h.1) h2).differentiableWithinAt
  · intro z hz
    have h := (hmem z).1 hz
    change localCoord J.outer.diskChart z ∈ points J.window
    rw [hwin, mem_preimage, hval z h.1]; exact h.2
  · intro x hx y hy e
    have h1 := (hmem x).1 hx
    have h2 := (hmem y).1 hy
    have e' : J.outer.diskChart (pt x) = J.outer.diskChart (pt y) := by
      rw [← hval x h1.1, ← hval y h2.1, e]
    exact OnePoint.coe_injective (hbij.injOn (hD x h1.1) (hD y h2.1) e')
  · intro w hw
    change w ∈ points J.window at hw
    rw [hwin, mem_preimage] at hw
    obtain ⟨x, ⟨z, hz, rfl⟩, hx⟩ := hbij.surjOn (hsub hw)
    refine ⟨z, (hmem z).2 ⟨hz, hx ▸ hw⟩, ?_⟩
    show value (J.outer.diskChart (pt z)) = w
    rw [hx]; rfl

/-- The disk window of a marked cut is bounded. -/
theorem pvBounded (J : AnnularCut) (hJ : J.marked) : Bornology.IsBounded (points (diskWin J)) :=
  (Metric.isBounded_ball (x := (0:ℂ)) (r := 1)).subset fun z hz => ((pvChart J hJ).1 z |>.1 hz).1

/-- The test circle lies in the disk window. -/
theorem pvSphere (J : AnnularCut) (hJ : J.marked) {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 1)
    (ht : testCircle J a) : sphere (0:ℂ) a ⊆ points (diskWin J) := by
  intro z hz
  have hn : ‖z‖ = a := by simpa using hz
  have hzD : z ∈ D := by
    show z ∈ Metric.ball (0:ℂ) 1
    simpa [hn] using ha.2
  obtain ⟨hmem, hinj, -, -⟩ := pvChart J hJ
  have hbij : J.outer.diskChart (pt z) ∈ J.outer.region :=
    hJ.1.2.2.2.1.1.2.2.1.mapsTo ⟨z, hzD, rfl⟩
  refine (hmem z).2 ⟨hzD, hbij, fun h => ?_⟩
  obtain ⟨x, ⟨w, hw, rfl⟩, hx⟩ := ht h
  have hwa : ‖w‖ < a := by simpa using hw
  have hwD : w ∈ D := by
    show w ∈ Metric.ball (0:ℂ) 1
    simpa using hwa.trans ha.2
  have := OnePoint.coe_injective (hinj ⟨w, hwD, rfl⟩ ⟨z, hzD, rfl⟩ hx)
  rw [this, hn] at hwa
  exact lt_irrefl _ hwa

/-- The disk window of a marked cut is admissible. -/
theorem pvAdm (J : AnnularCut) (hJ : J.marked) : ZBAdmissible (diskWin J) :=
  LQGMetric.zbAdmissible_of_isBounded (pvBounded J hJ)

/-- In a Hilbert space, vectors of a closed subspace that test like `F` on a dense part converge to the
part of `F` orthogonal to `Q`, whose squared norm is `L - L^2/s`. -/
theorem pv_hilbert {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : Submodule ℝ E) (R : ℕ → E) (F Q : E) (L s : ℝ)
    (hR : ∀ n, R n ∈ S.topologicalClosure) (hQ : ∀ x ∈ S, inner ℝ x Q = 0)
    (hP : F - L • Q ∈ S.topologicalClosure) (hF : ‖F‖ ^ 2 = L) (hQn : ‖Q‖ ^ 2 = 1 / s)
    (hc : ∀ η > 0, ∀ᶠ n in atTop, ∀ x ∈ S, |inner ℝ (R n) x - inner ℝ F x| ≤ η * ‖x‖) :
    Tendsto (fun n => ‖R n‖ ^ 2) atTop (𝓝 (L - L ^ 2 / s)) := by
  have hQc : ∀ x ∈ S.topologicalClosure, inner ℝ x Q = 0 := by
    intro x hx
    have hcl : IsClosed {x : E | inner ℝ x Q = 0} :=
      isClosed_eq (continuous_id.inner continuous_const) continuous_const
    have hx' : x ∈ closure (S : Set E) := by rw [← Submodule.topologicalClosure_coe]; exact hx
    exact closure_minimal (fun y hy => hQ y hy) hcl hx'
  have hPQ := hQc _ hP
  have hFQ : inner ℝ F Q = L * (1 / s) := by
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hQn] at hPQ
    linarith
  have hQF : inner ℝ Q F = L * (1 / s) := by rw [real_inner_comm]; exact hFQ
  have hPn : ‖F - L • Q‖ ^ 2 = L - L ^ 2 / s := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hFQ, hQF, hF, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hQn]
    ring
  have hcP : ∀ η > 0, ∀ᶠ n in atTop, ∀ x ∈ S.topologicalClosure,
      |inner ℝ (R n) x - inner ℝ F x| ≤ η * ‖x‖ := by
    intro η hη
    filter_upwards [hc η hη] with n hn x hx
    have hcl : IsClosed {x : E | |inner ℝ (R n) x - inner ℝ F x| ≤ η * ‖x‖} :=
      isClosed_le (((continuous_const.inner continuous_id).sub
        (continuous_const.inner continuous_id)).abs) (continuous_const.mul continuous_norm)
    have hx' : x ∈ closure (S : Set E) := by rw [← Submodule.topologicalClosure_coe]; exact hx
    exact closure_minimal (fun y hy => hn y hy) hcl hx'
  have hconv : Tendsto R atTop (𝓝 (F - L • Q)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hcP (ε / 2) (half_pos hε)] with n hn
    have hx : R n - (F - L • Q) ∈ S.topologicalClosure := sub_mem (hR n) hP
    have h1 := hn _ hx
    have h2 : inner ℝ F (R n - (F - L • Q)) = inner ℝ (F - L • Q) (R n - (F - L • Q)) := by
      rw [inner_sub_left, real_inner_smul_left, ← real_inner_comm Q, hQc _ hx, mul_zero,
        sub_zero]
    rw [h2, ← inner_sub_left, real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _)] at h1
    rw [dist_eq_norm]
    have h3 := norm_nonneg (R n - (F - L • Q))
    nlinarith
  have h := hconv.norm.pow 2
  rwa [hPn] at h

/-- Inside the unit disk, the disk window misses only points of norm less than `a`. -/
theorem pv_geom (J : AnnularCut) (hJ : J.marked) {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 1)
    (ht : testCircle J a) :
    (∀ z ∈ points (diskWin J), z ∈ D) ∧ (∀ z ∈ D, z ∉ points (diskWin J) → ‖z‖ < a) := by
  obtain ⟨hmem, hinj, -, -⟩ := pvChart J hJ
  refine ⟨fun z hz => ((hmem z).1 hz).1, fun z hzD hz => ?_⟩
  by_contra hza
  have hbij : J.outer.diskChart (pt z) ∈ J.outer.region :=
    hJ.1.2.2.2.1.1.2.2.1.mapsTo ⟨z, hzD, rfl⟩
  refine hz ((hmem z).2 ⟨hzD, hbij, fun h => ?_⟩)
  obtain ⟨x, ⟨w, hw, rfl⟩, hx⟩ := ht h
  have hwa : ‖w‖ < a := by simpa using hw
  have hwD : w ∈ D := by
    show w ∈ Metric.ball (0:ℂ) 1
    simpa using hwa.trans ha.2
  have := OnePoint.coe_injective (hinj ⟨w, hwD, rfl⟩ ⟨z, hzD, rfl⟩ hx)
  rw [this] at hwa
  exact hza hwa

/-- The gradient values of any function are measurable. -/
theorem pv_meas_gradVal (f : ℂ → ℝ) : Measurable (QuantumZipper.K3.gradVal f) := by
  have h1 : Measurable fun p : ℂ × Fin 2 => fderiv ℝ f p.1 1 :=
    (measurable_fderiv_apply_const ℝ f 1).comp measurable_fst
  have hI : Measurable fun p : ℂ × Fin 2 => fderiv ℝ f p.1 Complex.I :=
    (measurable_fderiv_apply_const ℝ f Complex.I).comp measurable_fst
  have : QuantumZipper.K3.gradVal f = fun p => (Real.sqrt (2 * Real.pi))⁻¹ *
      (if p.2 = 0 then fderiv ℝ f p.1 1 else fderiv ℝ f p.1 Complex.I) := by
    funext p; simp only [QuantumZipper.K3.gradVal, QuantumZipper.K3.gradVec]; split_ifs <;> rfl
  rw [this]
  exact measurable_const.mul (Measurable.ite (measurable_snd (measurableSet_singleton 0)) h1 hI)

/-- A Lipschitz function has square integrable gradient values on a bounded set. -/
theorem pv_memLp_lip {U : Set ℂ} (hU : Bornology.IsBounded U) {f : ℂ → ℝ} {K : ℝ≥0}
    (hf : LipschitzWith K f) :
    MemLp (QuantumZipper.K3.gradVal f) 2 (QuantumZipper.K3.gradMeasure U) := by
  have hE : IntegrableOn (fun z => ‖fderiv ℝ f z‖ ^ 2) U := by
    have : IsFiniteMeasure (volume.restrict U) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hU.measure_lt_top⟩
    refine Integrable.of_bound ((measurable_fderiv ℝ f).norm.pow_const 2).aestronglyMeasurable
      ((K:ℝ) ^ 2) (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_fderiv_le_of_lipschitz ℝ hf) 2
  rw [memLp_two_iff_integrable_sq (pv_meas_gradVal f).aestronglyMeasurable]
  refine Integrable.mono' ((hE.const_mul (2 * Real.pi)⁻¹).comp_fst
    (Measure.count : Measure (Fin 2))) ((pv_meas_gradVal f).pow_const 2).aestronglyMeasurable
    (Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← QuantumZipper.K3.sum_gradVal_sq]
  exact Finset.single_le_sum (f := fun i => QuantumZipper.K3.gradVal f (p.1, i) ^ 2)
    (fun i _ => sq_nonneg _) (Finset.mem_univ p.2)

/-- The pointwise pairing of gradient values. -/
theorem pv_sum_mul (f h : ℂ → ℝ) (z : ℂ) :
    ∑ i : Fin 2, QuantumZipper.K3.gradVal f (z, i) * QuantumZipper.K3.gradVal h (z, i) =
      (2 * Real.pi)⁻¹ * QuantumZipper.K3.gradInner f h z := by
  have hc : (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ = (2 * Real.pi)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
  have e0 : QuantumZipper.K3.gradVec 0 = 1 := rfl
  have e1 : QuantumZipper.K3.gradVec 1 = Complex.I := rfl
  rw [Fin.sum_univ_two]
  simp only [QuantumZipper.K3.gradVal, QuantumZipper.K3.gradInner, e0, e1]
  rw [← hc]; ring

/-- The inner product of two gradient features is the integral of the pointwise pairing. -/
theorem pv_inner_feat {U : Set ℂ} {f h : ℂ → ℝ}
    (hf : MemLp (QuantumZipper.K3.gradVal f) 2 (QuantumZipper.K3.gradMeasure U))
    (hh : MemLp (QuantumZipper.K3.gradVal h) 2 (QuantumZipper.K3.gradMeasure U)) :
    inner ℝ (QuantumZipper.K3.gradFeat U f) (QuantumZipper.K3.gradFeat U h) =
      (2 * Real.pi)⁻¹ * ∫ z in U, QuantumZipper.K3.gradInner f h z := by
  rw [QuantumZipper.K3.gradFeat, QuantumZipper.K3.gradFeat, dif_pos hf, dif_pos hh, L2.inner_def]
  have hae : (fun p => inner ℝ (hf.toLp _ p) (hh.toLp _ p)) =ᵐ[QuantumZipper.K3.gradMeasure U]
      fun p => QuantumZipper.K3.gradVal f p * QuantumZipper.K3.gradVal h p := by
    filter_upwards [hf.coeFn_toLp, hh.coeFn_toLp] with p hp hq
    rw [hp, hq]; simp only [RCLike.inner_apply, conj_trivial]; ring
  have hint : Integrable (fun p => QuantumZipper.K3.gradVal f p * QuantumZipper.K3.gradVal h p)
      (QuantumZipper.K3.gradMeasure U) :=
    (L2.integrable_inner (𝕜 := ℝ) (hf.toLp _) (hh.toLp _)).congr hae
  rw [integral_congr_ae hae, integral_prod _ hint]
  simp only [integral_count, pv_sum_mul]
  rw [integral_const_mul]

/-- The truncated logarithm is differentiable off its circle. -/
theorem pv_trunc_diff {a : ℝ} (ha : 0 < a) {c z : ℂ} (hz : ‖z - c‖ ≠ a) :
    DifferentiableAt ℝ (QuantumZipper.K3.truncLog c a) z := by
  rcases lt_or_gt_of_ne hz with hlt | hgt
  · have hloc : QuantumZipper.K3.truncLog c a =ᶠ[𝓝 z] fun _ => Real.log a := by
      have hopen : IsOpen {y : ℂ | ‖y - c‖ < a} := isOpen_lt (by fun_prop) continuous_const
      filter_upwards [hopen.mem_nhds hlt] with y hy
      have hy' : ‖y - c‖ < a := hy
      simp only [QuantumZipper.K3.truncLog, max_eq_left hy'.le]
    exact ((hasFDerivAt_const _ _).congr_of_eventuallyEq hloc).differentiableAt
  · exact (QuantumZipper.K3.hasFDerivAt_truncLog_of_lt c ha hgt).differentiableAt

/-- The truncated logarithm is locally constant inside its circle. -/
theorem pv_trunc_fd0 {a : ℝ} {c z : ℂ} (hz : ‖z - c‖ < a) :
    fderiv ℝ (QuantumZipper.K3.truncLog c a) z = 0 := by
  have hloc : QuantumZipper.K3.truncLog c a =ᶠ[𝓝 z] fun _ => Real.log a := by
    have hopen : IsOpen {y : ℂ | ‖y - c‖ < a} := isOpen_lt (by fun_prop) continuous_const
    filter_upwards [hopen.mem_nhds hz] with y hy
    have hy' : ‖y - c‖ < a := hy
    simp only [QuantumZipper.K3.truncLog, max_eq_left hy'.le]
  exact ((hasFDerivAt_const _ _).congr_of_eventuallyEq hloc).fderiv

/-- Outside its circle the truncated logarithm has an explicit derivative. -/
theorem pv_trunc_apply {a : ℝ} (ha : 0 < a) {c z : ℂ} (hz : a < ‖z - c‖) (v : ℂ) :
    fderiv ℝ (QuantumZipper.K3.truncLog c a) z v =
      (‖z - c‖ ^ 2)⁻¹ * ((z - c).re * v.re + (z - c).im * v.im) := by
  rw [(QuantumZipper.K3.hasFDerivAt_truncLog_of_lt c ha hz).fderiv]
  simp [Complex.inner] <;> ring

/-- Outside its circle the truncated logarithm has squared gradient `1/|z|^2`. -/
theorem pv_trunc_sq {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : a < ‖z - 0‖) :
    QuantumZipper.K3.gradInner (QuantumZipper.K3.truncLog 0 a) (QuantumZipper.K3.truncLog 0 a) z =
      (‖z‖ ^ 2)⁻¹ := by
  have hd := QuantumZipper.K3.hasFDerivAt_truncLog_of_lt 0 ha hz
  have hpos : 0 < ‖z‖ := by rw [sub_zero] at hz; exact ha.trans hz
  have h1 : fderiv ℝ (QuantumZipper.K3.truncLog 0 a) z 1 = (‖z‖ ^ 2)⁻¹ * z.re := by
    rw [hd.fderiv]; simp [Complex.inner] <;> ring
  have hI : fderiv ℝ (QuantumZipper.K3.truncLog 0 a) z Complex.I = (‖z‖ ^ 2)⁻¹ * z.im := by
    rw [hd.fderiv]; simp [Complex.inner] <;> ring
  have hn : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hz2 : ‖z‖ ^ 2 ≠ 0 := by positivity
  rw [QuantumZipper.K3.gradInner, h1, hI,
    show (‖z‖ ^ 2)⁻¹ * z.re * ((‖z‖ ^ 2)⁻¹ * z.re) + (‖z‖ ^ 2)⁻¹ * z.im * ((‖z‖ ^ 2)⁻¹ * z.im) =
      ((‖z‖ ^ 2)⁻¹) ^ 2 * (z.re ^ 2 + z.im ^ 2) by ring, hn, sq ((‖z‖ ^ 2)⁻¹), mul_assoc,
    inv_mul_cancel₀ hz2, mul_one]

/-- The integral of `1/|z|^2` over the annulus between radii `a` and `1`. -/
theorem pv_ring_int {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) :
    ∫ z : ℂ, (Ioo a 1).indicator (fun t : ℝ => (t ^ 2)⁻¹) ‖z‖ = 2 * Real.pi * Real.log a⁻¹ := by
  rw [integral_fun_norm_addHaar volume (fun t => (Ioo a 1).indicator (fun t : ℝ => (t ^ 2)⁻¹) t),
    Complex.finrank_real_complex]
  have hball : (volume : Measure ℂ).real (ball 0 1) = Real.pi := by
    rw [measureReal_def, Complex.volume_ball]; simp
  have h2 : ∫ y in Ioi (0:ℝ), y ^ (2 - 1) • (Ioo a 1).indicator (fun t : ℝ => (t ^ 2)⁻¹) y =
      Real.log a⁻¹ := by
    have e : ∫ y in Ioi (0:ℝ), y ^ (2 - 1) • (Ioo a 1).indicator (fun t : ℝ => (t ^ 2)⁻¹) y =
        ∫ y in Ioo a 1, y⁻¹ := by
      rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioi]
      congr 1; funext y
      simp only [Set.indicator_apply, mem_Ioo, mem_Ioi, smul_eq_mul]
      by_cases h2 : a < y ∧ y < 1
      · have h1 : 0 < y := ha.1.trans h2.1
        simp only [h1, h2, and_self, ↓reduceIte]
        show y ^ 1 * (y ^ 2)⁻¹ = y⁻¹
        rw [pow_one, sq, mul_inv, ← mul_assoc, mul_inv_cancel₀ h1.ne', one_mul]
      · simp only [h2, ↓reduceIte, mul_zero, ite_self]
    rw [e, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ha.2.le,
      integral_inv_of_pos ha.1 one_pos, one_div]
  rw [hball, h2, nsmul_eq_mul, smul_eq_mul]
  push_cast
  ring

/-- The truncated logarithm has energy `log (1/a)` on the disk window. -/
theorem pv_trunc_norm (J : AnnularCut) (hJ : J.marked) {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 1)
    (ht : testCircle J a) :
    ‖QuantumZipper.K3.gradFeat (diskWin J : Set ℂ) (QuantumZipper.K3.truncLog 0 a)‖ ^ 2 =
      Real.log a⁻¹ := by
  have hU := pvBounded J hJ
  obtain ⟨hgD, hgA⟩ := pv_geom J hJ ha ht
  have hL := pv_memLp_lip (U := (diskWin J : Set ℂ)) hU
    (QuantumZipper.K3.lipschitzWith_truncLog 0 ha.1)
  rw [← real_inner_self_eq_norm_sq, pv_inner_feat hL hL]
  have hmeas : MeasurableSet (diskWin J : Set ℂ) := (diskWin J).isOpen.measurableSet
  rw [← integral_indicator hmeas]
  have hae : (diskWin J : Set ℂ).indicator
      (QuantumZipper.K3.gradInner (QuantumZipper.K3.truncLog 0 a) (QuantumZipper.K3.truncLog 0 a))
      =ᵐ[volume] fun z => (Ioo a 1).indicator (fun t : ℝ => (t ^ 2)⁻¹) ‖z‖ := by
    have hs : volume (sphere (0:ℂ) a) = 0 := Measure.addHaar_sphere volume 0 a
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hs] with z hz
    have hz' : ‖z - 0‖ ≠ a := by simpa [mem_sphere, dist_eq_norm] using hz
    rcases lt_or_gt_of_ne hz' with hlt | hgt
    · have h0 : QuantumZipper.K3.gradInner (QuantumZipper.K3.truncLog 0 a)
          (QuantumZipper.K3.truncLog 0 a) z = 0 := by
        simp [QuantumZipper.K3.gradInner, pv_trunc_fd0 hlt]
      have hlt' : ‖z‖ < a := by rwa [sub_zero] at hlt
      have hn : ‖z‖ ∉ Ioo a 1 := fun h => lt_asymm hlt' h.1
      rw [indicator_of_notMem hn]
      by_cases hzU : z ∈ (diskWin J : Set ℂ)
      · rw [indicator_of_mem hzU, h0]
      · rw [indicator_of_notMem hzU]
    · have hz0 : a < ‖z‖ := by rwa [sub_zero] at hgt
      by_cases hzU : z ∈ (diskWin J : Set ℂ)
      · have h1 : ‖z‖ < 1 := mem_ball_zero_iff.1 (hgD z hzU)
        rw [indicator_of_mem hzU, indicator_of_mem (show ‖z‖ ∈ Ioo a 1 from ⟨hz0, h1⟩),
          pv_trunc_sq ha.1 hgt]
      · have hn : ‖z‖ ∉ Ioo a 1 := fun h => (hgA z (mem_ball_zero_iff.2 h.2) hzU).not_gt hz0
        rw [indicator_of_notMem hzU, indicator_of_notMem hn]
  rw [integral_congr_ae hae, pv_ring_int ha, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

/-- The truncated logarithm represents minus the circle average on smooth compactly supported
functions of a bounded open set. -/
theorem pv_trunc_pair {U : Set ℂ} (hU : Bornology.IsBounded U) {a : ℝ} (ha : 0 < a) {c : ℂ}
    {g : ℂ → ℝ} (hg : g ∈ QuantumZipper.zeroSpace U) :
    inner ℝ (QuantumZipper.K3.gradFeat U g) (QuantumZipper.K3.gradFeat U (QuantumZipper.K3.truncLog c a)) =
      -∫ w, g w ∂QuantumZipper.circleUnif c a := by
  have hV := QuantumZipper.K3.isDNSpace_zeroSpace U
  have hg1 : ContDiff ℝ 1 g := hV.smooth g hg
  rw [pv_inner_feat (QuantumZipper.K3.memLp_gradVal hg1 (hV.energy g hg))
    (pv_memLp_lip hU (QuantumZipper.K3.lipschitzWith_truncLog c ha))]
  have h0 : ∫ z in U, QuantumZipper.K3.gradInner g (QuantumZipper.K3.truncLog c a) z =
      ∫ z, QuantumZipper.K3.gradInner g (QuantumZipper.K3.truncLog c a) z := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
    have : fderiv ℝ g z = 0 := by
      by_contra hne
      exact hz (hg.2.2 (support_fderiv_subset (𝕜 := ℝ) (f := g) hne))
    simp [QuantumZipper.K3.gradInner, this]
  have hae : (fun z => QuantumZipper.K3.gradInner g (QuantumZipper.K3.truncLog c a) z) =ᵐ[volume]
      fun z => if a < ‖z - c‖ then fderiv ℝ g z ((z - c) / ((‖z - c‖ ^ 2 : ℝ) : ℂ)) else 0 := by
    have hs : volume (sphere c a) = 0 := Measure.addHaar_sphere volume c a
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hs] with z hz
    have hz' : ‖z - c‖ ≠ a := by simpa [mem_sphere, dist_eq_norm] using hz
    have hd := pv_trunc_diff ha hz'
    rw [← QuantumZipper.K3.truncLog_lineDeriv_combo c ha (fderiv ℝ g z) hz',
      QuantumZipper.K3.gradInner, hd.lineDeriv_eq_fderiv, hd.lineDeriv_eq_fderiv]
    ring
  rw [h0, integral_congr_ae hae,
    QuantumZipper.K3.integral_fderiv_radial_eq_circle hg1 hg.2.1 c ha.le, neg_mul, mul_neg,
    ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

/-- The pointwise pairing of two Lipschitz functions is bounded. -/
theorem pv_gradInner_bound {f h : ℂ → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f)
    (hh : LipschitzWith K h) (z : ℂ) :
    ‖QuantumZipper.K3.gradInner f h z‖ ≤ 2 * (K:ℝ) ^ 2 := by
  have hv : ∀ {k : ℂ → ℝ}, LipschitzWith K k → ∀ v : ℂ, ‖v‖ = 1 → |fderiv ℝ k z v| ≤ K := by
    intro k hk v hv1
    have h1 := (fderiv ℝ k z).le_opNorm v
    rw [hv1, mul_one, Real.norm_eq_abs] at h1
    exact h1.trans (norm_fderiv_le_of_lipschitz ℝ hk)
  have hf1 := hv hf 1 norm_one
  have hfI := hv hf Complex.I Complex.norm_I
  have hh1 := hv hh 1 norm_one
  have hhI := hv hh Complex.I Complex.norm_I
  rw [QuantumZipper.K3.gradInner, Real.norm_eq_abs]
  calc _ ≤ |fderiv ℝ f z 1 * fderiv ℝ h z 1| +
        |fderiv ℝ f z Complex.I * fderiv ℝ h z Complex.I| := abs_add_le _ _
    _ = |fderiv ℝ f z 1| * |fderiv ℝ h z 1| +
        |fderiv ℝ f z Complex.I| * |fderiv ℝ h z Complex.I| := by rw [abs_mul, abs_mul]
    _ ≤ (K:ℝ) * K + (K:ℝ) * K :=
        add_le_add (mul_le_mul hf1 hh1 (abs_nonneg _) (NNReal.coe_nonneg K))
          (mul_le_mul hfI hhI (abs_nonneg _) (NNReal.coe_nonneg K))
    _ = 2 * (K:ℝ) ^ 2 := by ring

/-- The pointwise pairing of gradients is measurable. -/
theorem pv_meas_gradInner (f h : ℂ → ℝ) : Measurable (QuantumZipper.K3.gradInner f h) := by
  have e : QuantumZipper.K3.gradInner f h = fun z => fderiv ℝ f z 1 * fderiv ℝ h z 1 +
      fderiv ℝ f z Complex.I * fderiv ℝ h z Complex.I := by
    funext z; rfl
  rw [e]
  exact ((measurable_fderiv_apply_const ℝ f 1).mul (measurable_fderiv_apply_const ℝ h 1)).add
    ((measurable_fderiv_apply_const ℝ f Complex.I).mul (measurable_fderiv_apply_const ℝ h Complex.I))

/-- Off the circle, the derivative of the truncated logarithm moves continuously with the center. -/
theorem pv_fd_tendsto {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : ‖z‖ ≠ a) (v : ℂ) :
    Tendsto (fun c : ℂ => fderiv ℝ (QuantumZipper.K3.truncLog c a) z v) (𝓝 0)
      (𝓝 (fderiv ℝ (QuantumZipper.K3.truncLog 0 a) z v)) := by
  have hcont : Continuous fun c : ℂ => ‖z - c‖ := by fun_prop
  rcases lt_or_gt_of_ne hz with hlt | hgt
  · have hev : ∀ᶠ c in 𝓝 (0:ℂ), ‖z - c‖ < a :=
      hcont.continuousAt.eventually_lt continuousAt_const (by simpa using hlt)
    rw [pv_trunc_fd0 (a := a) (c := 0) (z := z) (by simpa using hlt)]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev] with c hc
    rw [pv_trunc_fd0 hc]
  · have hev : ∀ᶠ c in 𝓝 (0:ℂ), a < ‖z - c‖ :=
      continuousAt_const.eventually_lt hcont.continuousAt (by simpa using hgt)
    have hne : ‖z - 0‖ ^ 2 ≠ 0 := by rw [sub_zero]; exact pow_ne_zero 2 (ha.trans hgt).ne'
    have hf : ContinuousAt (fun c : ℂ =>
        (‖z - c‖ ^ 2)⁻¹ * ((z - c).re * v.re + (z - c).im * v.im)) 0 :=
      ((hcont.pow 2).continuousAt.inv₀ hne).mul (by fun_prop)
    rw [pv_trunc_apply ha (c := 0) (z := z) (by simpa using hgt)]
    refine hf.tendsto.congr' ?_
    filter_upwards [hev] with c hc
    rw [pv_trunc_apply ha hc]

/-- The energy pairing of two truncated logarithms on a set. -/
def pvI (U : Set ℂ) (a : ℝ) (c d : ℂ) : ℝ :=
  ∫ z in U, QuantumZipper.K3.gradInner (QuantumZipper.K3.truncLog c a)
    (QuantumZipper.K3.truncLog d a) z

/-- The energy pairing of truncated logarithms is continuous in the centers. -/
theorem pv_dct {U : Set ℂ} (hU : Bornology.IsBounded U) {a : ℝ} (ha : 0 < a) {p q : ℂ → ℂ}
    (hp : Tendsto p (𝓝 0) (𝓝 0)) (hq : Tendsto q (𝓝 0) (𝓝 0)) :
    Tendsto (fun c => pvI U a (p c) (q c)) (𝓝 0) (𝓝 (pvI U a 0 0)) := by
  have : IsFiniteMeasure (volume.restrict U) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hU.measure_lt_top⟩
  unfold pvI
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun _ => 2 * ((Real.toNNReal a⁻¹ : ℝ≥0) : ℝ) ^ 2)
    (Eventually.of_forall fun c => (pv_meas_gradInner _ _).aestronglyMeasurable)
    (Eventually.of_forall fun c => ae_of_all _ fun z =>
      pv_gradInner_bound (QuantumZipper.K3.lipschitzWith_truncLog _ ha)
        (QuantumZipper.K3.lipschitzWith_truncLog _ ha) z)
    (integrable_const _) ?_
  have hs : volume (sphere (0:ℂ) a) = 0 := Measure.addHaar_sphere volume 0 a
  refine ae_restrict_of_ae ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hs] with z hz
  have hz' : ‖z‖ ≠ a := by simpa [mem_sphere, dist_eq_norm] using hz
  simp only [QuantumZipper.K3.gradInner]
  exact (((pv_fd_tendsto ha hz' 1).comp hp).mul ((pv_fd_tendsto ha hz' 1).comp hq)).add
    (((pv_fd_tendsto ha hz' Complex.I).comp hp).mul ((pv_fd_tendsto ha hz' Complex.I).comp hq))

/-- The gradient feature of a truncated logarithm moves continuously with the center. -/
theorem pv_feat_cont {U : Set ℂ} (hU : Bornology.IsBounded U) {a : ℝ} (ha : 0 < a) :
    ∀ η > 0, ∃ δ > 0, ∀ x : ℂ, ‖x‖ < δ →
      ‖QuantumZipper.K3.gradFeat U (QuantumZipper.K3.truncLog x a) -
        QuantumZipper.K3.gradFeat U (QuantumZipper.K3.truncLog 0 a)‖ ≤ η := by
  have hL : ∀ c : ℂ, MemLp (QuantumZipper.K3.gradVal (QuantumZipper.K3.truncLog c a)) 2
      (QuantumZipper.K3.gradMeasure U) :=
    fun c => pv_memLp_lip hU (QuantumZipper.K3.lipschitzWith_truncLog c ha)
  have he : ∀ c : ℂ, ‖QuantumZipper.K3.gradFeat U (QuantumZipper.K3.truncLog c a) -
      QuantumZipper.K3.gradFeat U (QuantumZipper.K3.truncLog 0 a)‖ ^ 2 =
      (2 * Real.pi)⁻¹ * pvI U a c c - 2 * (2 * Real.pi)⁻¹ * pvI U a c 0 +
        (2 * Real.pi)⁻¹ * pvI U a 0 0 := by
    intro c
    rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      pv_inner_feat (hL c) (hL c), pv_inner_feat (hL c) (hL 0), pv_inner_feat (hL 0) (hL 0)]
    unfold pvI
    ring
  have h : Tendsto (fun c : ℂ => (2 * Real.pi)⁻¹ * pvI U a c c -
      2 * (2 * Real.pi)⁻¹ * pvI U a c 0 + (2 * Real.pi)⁻¹ * pvI U a 0 0) (𝓝 0)
      (𝓝 ((2 * Real.pi)⁻¹ * pvI U a 0 0 - 2 * (2 * Real.pi)⁻¹ * pvI U a 0 0 +
        (2 * Real.pi)⁻¹ * pvI U a 0 0)) :=
    ((tendsto_const_nhds.mul (pv_dct hU ha tendsto_id tendsto_id)).sub
      (tendsto_const_nhds.mul (pv_dct hU ha tendsto_id tendsto_const_nhds))).add tendsto_const_nhds
  rw [show (2 * Real.pi)⁻¹ * pvI U a 0 0 - 2 * (2 * Real.pi)⁻¹ * pvI U a 0 0 +
      (2 * Real.pi)⁻¹ * pvI U a 0 0 = 0 by ring] at h
  have h3 := h.congr fun c => (he c).symm
  intro η hη
  obtain ⟨δ, hδ, hδ'⟩ := Metric.tendsto_nhds_nhds.1 h3 (η ^ 2) (by positivity)
  refine ⟨δ, hδ, fun x hx => ?_⟩
  have h4 : ‖QuantumZipper.K3.gradFeat U (QuantumZipper.K3.truncLog x a) -
      QuantumZipper.K3.gradFeat U (QuantumZipper.K3.truncLog 0 a)‖ ^ 2 < η ^ 2 := by
    have := hδ' (show dist x 0 < δ by rwa [dist_zero_right])
    simpa [Real.dist_eq] using this
  by_contra hc
  have hc' := not_le.1 hc
  nlinarith [norm_nonneg (QuantumZipper.K3.gradFeat U (QuantumZipper.K3.truncLog x a) -
      QuantumZipper.K3.gradFeat U (QuantumZipper.K3.truncLog 0 a))]

/-- The scale of the mollified circle tests tends to zero. -/
theorem pvScaleLim : Tendsto (fun n : ℕ => ((n:ℝ)+1)⁻¹) atTop (𝓝 0) := by
  simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)

/-- A closed annulus around a circle of the window still lies in the window. -/
theorem pvAnnulusNear (V : Window) {a : ℝ} (ha : 0 < a) (h : sphere (0:ℂ) a ⊆ points V) :
    ∃ δ > 0, δ < a ∧ {w : ℂ | |‖w‖ - a| ≤ δ} ⊆ points V := by
  obtain ⟨δ, hδ, hth⟩ := (isCompact_sphere (0:ℂ) a).exists_cthickening_subset_open V.isOpen h
  refine ⟨min δ (a/2), lt_min hδ (half_pos ha), (min_le_right _ _).trans_lt (half_lt_self ha),
    fun w hw => hth ?_⟩
  have hw' : |‖w‖ - a| ≤ min δ (a/2) := hw
  have hw0 : 0 < ‖w‖ := by
    have := (abs_le.1 hw').1
    have := min_le_right δ (a/2)
    linarith
  refine mem_cthickening_of_dist_le w ((a/‖w‖ : ℝ) • w) δ _ ?_ ?_
  · rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hw0.ne']
  · rw [dist_eq_norm, show w - (a/‖w‖ : ℝ) • w = (1 - a/‖w‖ : ℝ) • w by rw [sub_smul, one_smul],
      norm_smul, Real.norm_eq_abs]
    calc |1 - a/‖w‖| * ‖w‖ = |1 - a/‖w‖| * |‖w‖| := by rw [abs_of_pos hw0]
      _ = |‖w‖ - a| := by rw [← abs_mul, sub_mul, one_mul, div_mul_cancel₀ _ hw0.ne']
      _ ≤ δ := hw'.trans (min_le_left _ _)

/-- The mollified circle vanishes away from the circle. -/
theorem pvKernelZero {ε a : ℝ} (hε : 0 < ε) (ha : 0 < a) {w : ℂ} (h : ε < |‖w‖ - a|) :
    circleKernel ε (0, a) w = 0 := by
  unfold circleKernel
  rw [Real.circleAverage_congr_sphere (f₂ := fun _ => (0:ℝ))]
  · exact Real.circleAverage_const _ _ _
  · intro v hv
    have hv' : ‖v‖ = a := by simpa [abs_of_pos ha] using hv
    refine scaledBump_zero hε (h.trans_le ?_)
    rw [← hv']; exact abs_norm_sub_norm_le w v

/-- Eventually the circle test is the mollified circle. -/
theorem pvCircleApply (V : Window) {a : ℝ} (ha : 0 < a) (h : sphere (0:ℂ) a ⊆ points V) :
    ∀ᶠ n : ℕ in atTop, ∀ w, (circleTest (U := V) 0 a n) w = circleKernel ((n:ℝ)+1)⁻¹ (0, a) w := by
  obtain ⟨δ, hδ, -, hK⟩ := pvAnnulusNear V ha h
  filter_upwards [pvScaleLim.eventually (Iic_mem_nhds hδ)] with n hn w
  have ht : (0:ℝ) < ((n:ℝ)+1)⁻¹ := by positivity
  have hs : tsupport (circleKernel ((n:ℝ)+1)⁻¹ (0, a)) ⊆ points V := by
    refine Subset.trans (closure_minimal (t := {w : ℂ | |‖w‖ - a| ≤ δ}) (fun w hw => ?_)
      (isClosed_le (by fun_prop) continuous_const)) hK
    by_contra hc
    exact hw (pvKernelZero ht ha (lt_of_le_of_lt hn (not_le.1 hc)))
  exact Classical.epsilon_spec (show ∃ f : Test V, ∀ w, f w = circleKernel ((n:ℝ)+1)⁻¹ (0, a) w from
    ⟨⟨circleKernel _ (0, a), circleKernel_smooth ht _, circleKernel_compact ht _, hs⟩, fun _ => rfl⟩) w

/-- A real bilinear identity for the two coordinate directions turned by a complex number. -/
theorem pv_bilin (L M : ℂ →L[ℝ] ℝ) (c : ℂ) :
    L c * M c + L (Complex.I * c) * M (Complex.I * c) =
      (L 1 * M 1 + L Complex.I * M Complex.I) * ‖c‖ ^ 2 := by
  obtain ⟨x, y, rfl⟩ : ∃ x y : ℝ, c = x • (1:ℂ) + y • Complex.I :=
    ⟨c.re, c.im, by apply Complex.ext <;> simp⟩
  have he : Complex.I * (x • (1:ℂ) + y • Complex.I) = (-y) • (1:ℂ) + x • Complex.I := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  have hn : ‖x • (1:ℂ) + y • Complex.I‖ ^ 2 = x * x + y * y := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp
  rw [he, hn, QuantumZipper.K3.apply_eq_smul L, QuantumZipper.K3.apply_eq_smul M,
    QuantumZipper.K3.apply_eq_smul L, QuantumZipper.K3.apply_eq_smul M]
  ring

/-- The pointwise pairing of gradients transforms under a holomorphic map by the squared derivative. -/
theorem pv_ginner_comp {u v : ℂ → ℝ} {G : ℂ → ℂ} {w : ℂ} (hG : DifferentiableAt ℂ G w)
    (hu : DifferentiableAt ℝ u (G w)) (hv : DifferentiableAt ℝ v (G w)) :
    QuantumZipper.K3.gradInner (u ∘ G) (v ∘ G) w =
      ‖deriv G w‖ ^ 2 * QuantumZipper.K3.gradInner u v (G w) := by
  have hfu : fderiv ℝ (u ∘ G) w = (fderiv ℝ u (G w)).comp (fderiv ℝ G w) :=
    (hu.hasFDerivAt.comp w (hG.restrictScalars ℝ).hasFDerivAt).fderiv
  have hfv : fderiv ℝ (v ∘ G) w = (fderiv ℝ v (G w)).comp (fderiv ℝ G w) :=
    (hv.hasFDerivAt.comp w (hG.restrictScalars ℝ).hasFDerivAt).fderiv
  simp only [QuantumZipper.K3.gradInner, hfu, hfv, ContinuousLinearMap.comp_apply]
  rw [QuantumZipper.K3.fderiv_real_apply_one hG, QuantumZipper.K3.fderiv_real_apply_I hG, pv_bilin]
  ring

/-- The energy pairing is invariant under a conformal map. -/
theorem pv_transport {G : ℂ → ℂ} {R U : Set ℂ} (hG : QuantumZipper.K3.IsConformalOnto G R U)
    {u v : ℂ → ℝ} (hu : ∀ z ∈ U, DifferentiableAt ℝ u z) (hv : ∀ z ∈ U, DifferentiableAt ℝ v z) :
    (IntegrableOn (QuantumZipper.K3.gradInner u v) U ↔
      IntegrableOn (QuantumZipper.K3.gradInner (u ∘ G) (v ∘ G)) R) ∧
    ∫ z in U, QuantumZipper.K3.gradInner u v z =
      ∫ w in R, QuantumZipper.K3.gradInner (u ∘ G) (v ∘ G) w := by
  have hm : MeasurableSet R := hG.isOpen.measurableSet
  have hd : ∀ w ∈ R, DifferentiableAt ℂ G w :=
    fun w hw => hG.diffOn.differentiableAt (hG.isOpen.mem_nhds hw)
  have hf' : ∀ w ∈ R, HasFDerivWithinAt G (fderiv ℝ G w) R w :=
    fun w hw => ((hd w hw).restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt
  have hGU : ∀ w ∈ R, G w ∈ U := fun w hw => by rw [← hG.image_eq]; exact mem_image_of_mem G hw
  have hpt : EqOn (fun w => |(fderiv ℝ G w).det| • QuantumZipper.K3.gradInner u v (G w))
      (QuantumZipper.K3.gradInner (u ∘ G) (v ∘ G)) R := by
    intro w hw
    show |(fderiv ℝ G w).det| • QuantumZipper.K3.gradInner u v (G w) = _
    rw [QuantumZipper.abs_det_fderiv_eq_normSq (hd w hw), smul_eq_mul,
      pv_ginner_comp (hd w hw) (hu _ (hGU w hw)) (hv _ (hGU w hw))]
  have h1 := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hm hf' hG.injOn
    (QuantumZipper.K3.gradInner u v)
  have h2 := integral_image_eq_integral_abs_det_fderiv_smul volume hm hf' hG.injOn
    (QuantumZipper.K3.gradInner u v)
  rw [hG.image_eq] at h1 h2
  exact ⟨h1.trans ⟨fun h => h.congr_fun hpt hm, fun h => h.congr_fun hpt.symm hm⟩,
    by rw [h2]; exact setIntegral_congr_fun hm hpt⟩

/-- Finite energy gives square integrable gradient values. -/
theorem pv_memLp_of {U : Set ℂ} {f : ℂ → ℝ} (hE : IntegrableOn (fun z => ‖fderiv ℝ f z‖ ^ 2) U) :
    MemLp (QuantumZipper.K3.gradVal f) 2 (QuantumZipper.K3.gradMeasure U) := by
  rw [memLp_two_iff_integrable_sq (pv_meas_gradVal f).aestronglyMeasurable]
  refine Integrable.mono' ((hE.const_mul (2 * Real.pi)⁻¹).comp_fst
    (Measure.count : Measure (Fin 2))) ((pv_meas_gradVal f).pow_const 2).aestronglyMeasurable
    (Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← QuantumZipper.K3.sum_gradVal_sq]
  exact Finset.single_le_sum (f := fun i => QuantumZipper.K3.gradVal f (p.1, i) ^ 2)
    (fun i _ => sq_nonneg _) (Finset.mem_univ p.2)

/-- Gradient features are linear in functions whose derivatives combine linearly almost everywhere. -/
theorem pv_feat_lin {U : Set ℂ} {f h k : ℂ → ℝ} (c₁ c₂ : ℝ)
    (hf : MemLp (QuantumZipper.K3.gradVal f) 2 (QuantumZipper.K3.gradMeasure U))
    (hh : MemLp (QuantumZipper.K3.gradVal h) 2 (QuantumZipper.K3.gradMeasure U))
    (hk : ∀ᵐ z ∂volume.restrict U, fderiv ℝ k z = c₁ • fderiv ℝ f z + c₂ • fderiv ℝ h z) :
    MemLp (QuantumZipper.K3.gradVal k) 2 (QuantumZipper.K3.gradMeasure U) ∧
      QuantumZipper.K3.gradFeat U k =
        c₁ • QuantumZipper.K3.gradFeat U f + c₂ • QuantumZipper.K3.gradFeat U h := by
  have hae : (c₁ • QuantumZipper.K3.gradVal f + c₂ • QuantumZipper.K3.gradVal h)
      =ᵐ[QuantumZipper.K3.gradMeasure U] QuantumZipper.K3.gradVal k := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hk] with p hp
    simp only [QuantumZipper.K3.gradVal, hp, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply]
    ring
  have hs := (hf.const_smul c₁).add (hh.const_smul c₂)
  have hm := hs.ae_eq hae
  refine ⟨hm, ?_⟩
  rw [QuantumZipper.K3.gradFeat, QuantumZipper.K3.gradFeat, QuantumZipper.K3.gradFeat,
    dif_pos hm, dif_pos hf, dif_pos hh]
  exact MemLp.toLp_congr hm hs hae.symm

/-- Gradient features tend to zero when the derivatives do, under a dominating energy. -/
theorem pv_feat_tendsto {U : Set ℂ} {d : ℕ → ℂ → ℝ} {B : ℂ → ℝ} (hB : IntegrableOn B U)
    (hb : ∀ n, ∀ᵐ z ∂volume.restrict U, ‖fderiv ℝ (d n) z‖ ^ 2 ≤ B z)
    (hlim : ∀ᵐ z ∂volume.restrict U, Tendsto (fun n => fderiv ℝ (d n) z) atTop (𝓝 0)) :
    Tendsto (fun n => QuantumZipper.K3.gradFeat U (d n)) atTop (𝓝 0) := by
  have hb' : ∀ n, ∀ᵐ z ∂volume.restrict U, ‖‖fderiv ℝ (d n) z‖ ^ 2‖ ≤ B z := fun n => by
    filter_upwards [hb n] with z hz
    rwa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hE : ∀ n, IntegrableOn (fun z => ‖fderiv ℝ (d n) z‖ ^ 2) U := fun n =>
    Integrable.mono' hB ((measurable_fderiv ℝ (d n)).norm.pow_const 2).aestronglyMeasurable (hb' n)
  have hM : ∀ n, MemLp (QuantumZipper.K3.gradVal (d n)) 2 (QuantumZipper.K3.gradMeasure U) :=
    fun n => pv_memLp_of (hE n)
  have hn : ∀ n, ‖QuantumZipper.K3.gradFeat U (d n)‖ ^ 2 =
      (2 * Real.pi)⁻¹ * ∫ z in U, ‖fderiv ℝ (d n) z‖ ^ 2 := by
    intro n
    rw [← real_inner_self_eq_norm_sq, pv_inner_feat (hM n) (hM n)]
    simp only [QuantumZipper.K3.norm_fderiv_sq_eq_gradInner]
  have hI : Tendsto (fun n => ∫ z in U, ‖fderiv ℝ (d n) z‖ ^ 2) atTop (𝓝 0) := by
    have h := MeasureTheory.tendsto_integral_of_dominated_convergence
      (F := fun n z => ‖fderiv ℝ (d n) z‖ ^ 2) (f := fun _ => (0:ℝ)) (μ := volume.restrict U) B
      (fun n => (hE n).aestronglyMeasurable) hB hb'
      (by filter_upwards [hlim] with z hz; simpa using hz.norm.pow 2)
    simpa using h
  have hsq : Tendsto (fun n => ‖QuantumZipper.K3.gradFeat U (d n)‖ ^ 2) atTop (𝓝 0) := by
    simp only [hn]
    simpa using hI.const_mul (2 * Real.pi)⁻¹
  have hnorm : Tendsto (fun n => ‖QuantumZipper.K3.gradFeat U (d n)‖) atTop (𝓝 0) := by
    have h := hsq.sqrt
    simp only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] at h
    exact h
  exact tendsto_zero_iff_norm_tendsto_zero.2 hnorm

/-- A property holding on a set off a circle holds almost everywhere on the set. -/
theorem pv_ae_off {U : Set ℂ} {a : ℝ} {P : ℂ → Prop} (hU : MeasurableSet U)
    (h : ∀ z ∈ U, ‖z‖ ≠ a → P z) : ∀ᵐ z ∂volume.restrict U, P z := by
  have hs : volume (sphere (0:ℂ) a) = 0 := Measure.addHaar_sphere volume 0 a
  filter_upwards [ae_restrict_mem hU, ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp hs)]
    with z hz hz'
  exact h z hz (fun e => hz' (mem_sphere_zero_iff_norm.2 e))

/-- A smooth function that vanishes below `1` and is the identity above `2`. -/
def pvChi (t : ℝ) : ℝ := t * Real.smoothTransition (t - 1)

theorem pvChi_low {t : ℝ} (h : t ≤ 1) : pvChi t = 0 := by
  rw [pvChi, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]

theorem pvChi_high {t : ℝ} (h : 2 ≤ t) : pvChi t = t := by
  rw [pvChi, Real.smoothTransition.one_of_one_le (by linarith), mul_one]

theorem pvChi_smooth {n : ℕ∞} : ContDiff ℝ n pvChi := by
  unfold pvChi
  exact contDiff_id.mul (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))

/-- The derivative of the cutoff is bounded. -/
theorem pvChi_deriv_bound : ∃ C : ℝ, 1 ≤ C ∧ ∀ t, |deriv pvChi t| ≤ C := by
  have hc : Continuous (deriv pvChi) := (pvChi_smooth (n := 1)).continuous_deriv (by simp)
  obtain ⟨C, hC⟩ :=
    (isCompact_Icc (a := (0:ℝ)) (b := 3)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max C 1, le_max_right _ _, fun t => ?_⟩
  rcases lt_or_ge t 0 with h0 | h0
  · have hloc : pvChi =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [gt_mem_nhds (show t < 1 by linarith)] with x hx
      exact pvChi_low hx.le
    rw [hloc.deriv_eq, deriv_const, abs_zero]
    exact zero_le_one.trans (le_max_right _ _)
  rcases le_or_gt t 3 with h3 | h3
  · have := hC t ⟨h0, h3⟩
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_max_left _ _)
  · have hloc : pvChi =ᶠ[𝓝 t] fun x => x := by
      filter_upwards [lt_mem_nhds (show (2:ℝ) < t by linarith)] with x hx
      exact pvChi_high hx.le
    rw [hloc.deriv_eq, deriv_id'', abs_one]
    exact le_max_right _ _

/-- The cutoff at scale `ε`. -/
def pvChiE (ε t : ℝ) : ℝ := ε * pvChi (t / ε)

theorem pvChiE_low {ε t : ℝ} (hε : 0 < ε) (h : t ≤ ε) : pvChiE ε t = 0 := by
  rw [pvChiE, pvChi_low ((div_le_one hε).2 h), mul_zero]

theorem pvChiE_high {ε t : ℝ} (hε : 0 < ε) (h : 2 * ε ≤ t) : pvChiE ε t = t := by
  rw [pvChiE, pvChi_high ((le_div_iff₀ hε).2 h), mul_comm, div_mul_cancel₀ _ hε.ne']

theorem pvChiE_smooth {n : ℕ∞} (ε : ℝ) : ContDiff ℝ n (pvChiE ε) := by
  unfold pvChiE
  exact contDiff_const.mul (pvChi_smooth.comp (contDiff_id.div_const ε))

theorem pvChiE_hasDeriv {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    HasDerivAt (pvChiE ε) (deriv pvChi (t / ε)) t := by
  have hd : HasDerivAt pvChi (deriv pvChi (t / ε)) (t / ε) :=
    ((pvChi_smooth (n := 1)).differentiable (by simp) _).hasDerivAt
  have h := (hd.comp t ((hasDerivAt_id t).div_const ε)).const_mul ε
  have hε' := hε.ne'
  have e : ε * (deriv pvChi (t / ε) * (1 / ε)) = deriv pvChi (t / ε) := by field_simp
  rw [e] at h
  exact h

/-- A smooth cutoff of the unit interval: `0` near `0`, `1` near `1`, the identity in between. -/
def pvPsi (ε t : ℝ) : ℝ := 1 - pvChiE ε (1 - pvChiE ε t)

theorem pvPsi_low {ε t : ℝ} (hε : 0 < ε) (h4 : 4 * ε ≤ 1) (h : t ≤ ε) : pvPsi ε t = 0 := by
  rw [pvPsi, pvChiE_low hε h, sub_zero, pvChiE_high hε (by linarith), sub_self]

theorem pvPsi_high {ε t : ℝ} (hε : 0 < ε) (h4 : 4 * ε ≤ 1) (h : 1 - ε ≤ t) : pvPsi ε t = 1 := by
  rw [pvPsi, pvChiE_high (t := t) hε (by linarith), pvChiE_low (t := 1 - t) hε (by linarith),
    sub_zero]

theorem pvPsi_mid {ε t : ℝ} (hε : 0 < ε) (h1 : 2 * ε ≤ t) (h2 : t ≤ 1 - 2 * ε) : pvPsi ε t = t := by
  rw [pvPsi, pvChiE_high hε h1, pvChiE_high hε (by linarith)]; ring

theorem pvPsi_smooth {n : ℕ∞} (ε : ℝ) : ContDiff ℝ n (pvPsi ε) := by
  unfold pvPsi
  exact contDiff_const.sub ((pvChiE_smooth ε).comp (contDiff_const.sub (pvChiE_smooth ε)))

theorem pvPsi_hasDeriv {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    HasDerivAt (pvPsi ε) (deriv pvChi ((1 - pvChiE ε t) / ε) * deriv pvChi (t / ε)) t := by
  have h1 := pvChiE_hasDeriv hε t
  have h2 := pvChiE_hasDeriv hε (1 - pvChiE ε t)
  have h := (h2.comp t (h1.const_sub 1)).const_sub 1
  rw [show deriv pvChi ((1 - pvChiE ε t) / ε) * deriv pvChi (t / ε) =
    -(deriv pvChi ((1 - pvChiE ε t) / ε) * -deriv pvChi (t / ε)) by ring]
  exact h

theorem pvPsi_deriv_bound {ε C : ℝ} (hε : 0 < ε) (hC : ∀ t, |deriv pvChi t| ≤ C) (t : ℝ) :
    |deriv (pvPsi ε) t| ≤ C * C := by
  rw [(pvPsi_hasDeriv hε t).deriv, abs_mul]
  exact mul_le_mul (hC _) (hC _) (abs_nonneg _) ((abs_nonneg _).trans (hC 0))

theorem pvPsi_deriv_one {ε t : ℝ} (hε : 0 < ε) (h1 : 2 * ε < t) (h2 : t < 1 - 2 * ε) :
    deriv (pvPsi ε) t = 1 := by
  have hloc : pvPsi ε =ᶠ[𝓝 t] fun x => x := by
    filter_upwards [lt_mem_nhds h1, gt_mem_nhds h2] with x hx1 hx2
    exact pvPsi_mid hε hx1.le hx2.le
  rw [hloc.deriv_eq, deriv_id'']

/-- The scales of the cutoffs. -/
def pvEps (n : ℕ) : ℝ := ((n:ℝ) + 4)⁻¹

theorem pvEps_pos (n : ℕ) : 0 < pvEps n := by unfold pvEps; positivity

theorem pvEps_four (n : ℕ) : 4 * pvEps n ≤ 1 := by
  unfold pvEps
  have h : (4:ℝ) ≤ (n:ℝ) + 4 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
  rw [← div_eq_mul_inv, div_le_one (by positivity)]
  exact h

theorem pvEps_tendsto : Tendsto pvEps atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

theorem pvPsi_deriv_ev {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    ∀ᶠ n in atTop, deriv (pvPsi (pvEps n)) t = 1 := by
  have hm : 0 < min t (1 - t) / 3 := by
    have := ht.1; have := ht.2
    exact div_pos (lt_min ht.1 (by linarith)) (by norm_num)
  filter_upwards [pvEps_tendsto.eventually (gt_mem_nhds hm)] with n hn
  have h1 := min_le_left t (1 - t)
  have h2 := min_le_right t (1 - t)
  have hp := pvEps_pos n
  exact pvPsi_deriv_one hp (by linarith) (by linarith)

/-- The truncated logarithm normalized to equal `1` inside the circle of radius `a`. -/
def pvP (a : ℝ) (z : ℂ) : ℝ := (Real.log a)⁻¹ * QuantumZipper.K3.truncLog 0 a z

theorem pvP_cont {a : ℝ} (ha : 0 < a) : Continuous (pvP a) := by
  unfold pvP QuantumZipper.K3.truncLog
  refine continuous_const.mul (Continuous.log (continuous_const.max (by fun_prop)) fun z => ?_)
  exact (ha.trans_le (le_max_left _ _)).ne'

theorem pvP_in {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) {z : ℂ} (hz : ‖z‖ ≤ a) : pvP a z = 1 := by
  have hl : Real.log a ≠ 0 := (Real.log_neg ha.1 ha.2).ne
  rw [pvP, QuantumZipper.K3.truncLog, sub_zero, max_eq_left hz, inv_mul_cancel₀ hl]

theorem pvP_out {a : ℝ} {z : ℂ} (hz : a ≤ ‖z‖) : pvP a z = (Real.log a)⁻¹ * Real.log ‖z‖ := by
  rw [pvP, QuantumZipper.K3.truncLog, sub_zero, max_eq_right hz]

theorem pvP_one {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) {z : ℂ} (hz : ‖z‖ = 1) : pvP a z = 0 := by
  rw [pvP_out (by rw [hz]; exact ha.2.le), hz, Real.log_one, mul_zero]

theorem pvP_mem {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) {z : ℂ} (h1 : a < ‖z‖) (h2 : ‖z‖ < 1) :
    pvP a z ∈ Ioo (0:ℝ) 1 := by
  have hla : Real.log a < 0 := Real.log_neg ha.1 ha.2
  have hz0 : 0 < ‖z‖ := ha.1.trans h1
  have hl1 : Real.log a < Real.log ‖z‖ := Real.log_lt_log ha.1 h1
  have hl2 : Real.log ‖z‖ < 0 := Real.log_neg hz0 h2
  rw [pvP_out h1.le, inv_mul_eq_div]
  exact ⟨div_pos_of_neg_of_neg hl2 hla, (div_lt_one_of_neg hla).2 hl1⟩

/-- The cutoff of the normalized logarithm is smooth on the whole plane. -/
theorem pvP_smooth {a ε : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) (hε : 0 < ε) (h4 : 4 * ε ≤ 1) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z => pvPsi ε (pvP a z)) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : 1 - ε < pvP a x
  · have hev : (fun z => pvPsi ε (pvP a z)) =ᶠ[𝓝 x] fun _ => (1:ℝ) := by
      filter_upwards [((pvP_cont ha.1).tendsto x).eventually (lt_mem_nhds hx)] with z hz
      exact pvPsi_high hε h4 hz.le
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hxa : a < ‖x‖ := by
      by_contra h
      rw [pvP_in ha (not_lt.1 h)] at hx
      linarith
    have hx0 : x ≠ 0 := by
      intro e
      rw [e, norm_zero] at hxa
      linarith [ha.1]
    have hev : pvP a =ᶠ[𝓝 x] fun z => (Real.log a)⁻¹ * Real.log ‖z‖ := by
      filter_upwards [(continuous_norm.tendsto x).eventually (lt_mem_nhds hxa)] with z hz
      exact pvP_out hz.le
    have h1 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z : ℂ => Real.log ‖z‖) x :=
      (Real.contDiffAt_log.2 (norm_ne_zero_iff.2 hx0)).comp x (contDiffAt_norm ℝ hx0)
    have h2 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (pvP a) x :=
      (contDiffAt_const.mul h1).congr_of_eventuallyEq hev
    exact (pvPsi_smooth (n := ⊤) ε).contDiffAt.comp x h2

/-- The cutoff difference between the normalized logarithm and `ω`, extended by zero. -/
def pvF (U : Set ℂ) (a L ε : ℝ) (ω : ℂ → ℝ) (z : ℂ) : ℝ :=
  if z ∈ U then L * (pvPsi ε (pvP a z) - pvPsi ε (ω z)) else 0

/-- The cutoff differences are test functions. -/
theorem pvF_mem {U : Set ℂ} (hUo : IsOpen U) (hUD : ∀ z ∈ U, ‖z‖ < 1) {a : ℝ}
    (ha : a ∈ Ioo (0:ℝ) 1) (hA : ∀ z : ℂ, ‖z‖ < 1 → z ∉ U → ‖z‖ < a) {ω : ℂ → ℝ}
    (hωs : ∀ z ∈ U, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ω z)
    (hout : ∀ x : ℂ, ‖x‖ = 1 → ∀ δ > 0, ∀ᶠ z in 𝓝 x, z ∈ U → ω z < δ)
    (hin : ∀ x : ℂ, ‖x‖ < 1 → x ∉ U → ∀ δ > 0, ∀ᶠ z in 𝓝 x, z ∈ U → 1 - δ < ω z)
    (L : ℝ) {ε : ℝ} (hε : 0 < ε) (h4 : 4 * ε ≤ 1) :
    pvF U a L ε ω ∈ QuantumZipper.zeroSpace U := by
  have hvan : ∀ x, x ∉ U → pvF U a L ε ω =ᶠ[𝓝 x] 0 := by
    intro x hx
    have key : ∀ᶠ z in 𝓝 x, z ∈ U → pvPsi ε (pvP a z) = pvPsi ε (ω z) := by
      rcases lt_trichotomy ‖x‖ 1 with h | h | h
      · have hxa := hA x h hx
        filter_upwards [(continuous_norm.tendsto x).eventually (gt_mem_nhds hxa),
          hin x h hx ε hε] with z hz hzω hzU
        rw [pvPsi_high hε h4 (by rw [pvP_in ha hz.le]; linarith), pvPsi_high hε h4 (hzω hzU).le]
      · have hp0 : pvP a x < ε := by rw [pvP_one ha h]; exact hε
        filter_upwards [((pvP_cont ha.1).tendsto x).eventually (gt_mem_nhds hp0),
          hout x h ε hε] with z hz hzω hzU
        rw [pvPsi_low hε h4 hz.le, pvPsi_low hε h4 (hzω hzU).le]
      · filter_upwards [(continuous_norm.tendsto x).eventually (lt_mem_nhds h)] with z hz hzU
        exact absurd (hUD z hzU) (not_lt.2 hz.le)
    filter_upwards [key] with z hz
    show pvF U a L ε ω z = 0
    unfold pvF
    split_ifs with hzU
    · rw [hz hzU, sub_self, mul_zero]
    · rfl
  have hts : tsupport (pvF U a L ε ω) ⊆ U := by
    intro x hx
    by_contra hxU
    exact (notMem_tsupport_iff_eventuallyEq.2 (hvan x hxU)) hx
  refine ⟨?_, ?_, hts⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ U
    · have hev : pvF U a L ε ω =ᶠ[𝓝 x] fun z => L * (pvPsi ε (pvP a z) - pvPsi ε (ω z)) := by
        filter_upwards [hUo.mem_nhds hx] with z hz
        simp only [pvF, if_pos hz]
      have h1 := (pvP_smooth ha hε h4).contDiffAt (x := x)
      have h2 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z => pvPsi ε (ω z)) x :=
        (pvPsi_smooth (n := ⊤) ε).contDiffAt.comp x (hωs x hx)
      exact (contDiffAt_const.mul (h1.sub h2)).congr_of_eventuallyEq hev
    · exact (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq (hvan x hx)
  · exact IsCompact.of_isClosed_subset (isCompact_closedBall (0:ℂ) 1) (isClosed_tsupport _)
      (fun z hz => mem_closedBall_zero_iff.2 (hUD z (hts hz)).le)

/-- The derivative of a cutoff difference inside `U` and off the circle of radius `a`. -/
theorem pvF_hasFDeriv {U : Set ℂ} (hUo : IsOpen U) {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) {ω : ℂ → ℝ}
    (L : ℝ) {ε : ℝ} (hε : 0 < ε) {z : ℂ} (hz : z ∈ U) (hza : ‖z‖ ≠ a)
    (hω : DifferentiableAt ℝ ω z) :
    HasFDerivAt (pvF U a L ε ω)
      (L • (deriv (pvPsi ε) (pvP a z) •
          ((Real.log a)⁻¹ • fderiv ℝ (QuantumZipper.K3.truncLog 0 a) z) -
        deriv (pvPsi ε) (ω z) • fderiv ℝ ω z)) z := by
  have hψ : ∀ t, HasDerivAt (pvPsi ε) (deriv (pvPsi ε) t) t := fun t =>
    (pvPsi_hasDeriv hε t).differentiableAt.hasDerivAt
  have hT := (pv_trunc_diff (a := a) ha.1 (c := 0) (z := z) (by rwa [sub_zero])).hasFDerivAt
  have hp : HasFDerivAt (pvP a)
      ((Real.log a)⁻¹ • fderiv ℝ (QuantumZipper.K3.truncLog 0 a) z) z :=
    hT.const_mul _
  have h1 := (hψ (pvP a z)).comp_hasFDerivAt z hp
  have h2 := (hψ (ω z)).comp_hasFDerivAt z hω.hasFDerivAt
  have hev : pvF U a L ε ω =ᶠ[𝓝 z] fun y => L * ((pvPsi ε ∘ pvP a) y - (pvPsi ε ∘ ω) y) := by
    filter_upwards [hUo.mem_nhds hz] with y hy
    simp only [pvF, if_pos hy, Function.comp_apply]
  exact ((h1.sub h2).const_mul L).congr_of_eventuallyEq hev

/-- The truncated logarithm minus a harmonic measure of the hole lies in the closure of the features. -/
theorem pv_close {U : Set ℂ} (hUo : IsOpen U) (hUD : ∀ z ∈ U, ‖z‖ < 1) {a : ℝ}
    (ha : a ∈ Ioo (0:ℝ) 1) (hA : ∀ z : ℂ, ‖z‖ < 1 → z ∉ U → ‖z‖ < a) {ω : ℂ → ℝ}
    (hωs : ∀ z ∈ U, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ω z)
    (hω01 : ∀ z ∈ U, ω z ∈ Ioo (0:ℝ) 1)
    (hωE : IntegrableOn (fun z => ‖fderiv ℝ ω z‖ ^ 2) U)
    (hout : ∀ x : ℂ, ‖x‖ = 1 → ∀ δ > 0, ∀ᶠ z in 𝓝 x, z ∈ U → ω z < δ)
    (hin : ∀ x : ℂ, ‖x‖ < 1 → x ∉ U → ∀ δ > 0, ∀ᶠ z in 𝓝 x, z ∈ U → 1 - δ < ω z) :
    -QuantumZipper.K3.gradFeat U (QuantumZipper.K3.truncLog 0 a) -
        Real.log a⁻¹ • QuantumZipper.K3.gradFeat U ω ∈
      QuantumZipper.K3.gradClosure U (QuantumZipper.zeroSpace U) := by
  set L := Real.log a⁻¹ with hLdef
  have hla : Real.log a < 0 := Real.log_neg ha.1 ha.2
  have hL : 0 < L := by rw [hLdef, Real.log_inv]; linarith
  have hLc : L * (Real.log a)⁻¹ = -1 := by
    rw [hLdef, Real.log_inv, neg_mul, mul_inv_cancel₀ hla.ne]
  have hUm : MeasurableSet U := hUo.measurableSet
  have hUb : Bornology.IsBounded U :=
    Metric.isBounded_ball.subset fun z hz => mem_ball_zero_iff.2 (hUD z hz)
  have hTL : LipschitzWith (Real.toNNReal a⁻¹) (QuantumZipper.K3.truncLog 0 a) :=
    QuantumZipper.K3.lipschitzWith_truncLog 0 ha.1
  have hTm := pv_memLp_lip (U := U) hUb hTL
  have hωm := pv_memLp_of hωE
  have hTE : IntegrableOn (fun z => ‖fderiv ℝ (QuantumZipper.K3.truncLog 0 a) z‖ ^ 2) U := by
    have : IsFiniteMeasure (volume.restrict U) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hUb.measure_lt_top⟩
    refine Integrable.of_bound
      ((measurable_fderiv ℝ (QuantumZipper.K3.truncLog 0 a)).norm.pow_const 2).aestronglyMeasurable
      (((Real.toNNReal a⁻¹ : ℝ≥0) : ℝ) ^ 2) (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_fderiv_le_of_lipschitz ℝ hTL) 2
  have hωd : ∀ z ∈ U, DifferentiableAt ℝ ω z := fun z hz =>
    (hωs z hz).differentiableAt (by simp)
  have hkd : ∀ z ∈ U, ‖z‖ ≠ a →
      HasFDerivAt (fun y => (-1) * QuantumZipper.K3.truncLog 0 a y + (-L) * ω y)
        ((-1 : ℝ) • fderiv ℝ (QuantumZipper.K3.truncLog 0 a) z + (-L) • fderiv ℝ ω z) z :=
    fun z hz hza =>
      ((pv_trunc_diff (a := a) ha.1 (c := 0) (z := z) (by rwa [sub_zero])).hasFDerivAt.const_mul
        (-1)).add ((hωd z hz).hasFDerivAt.const_mul (-L))
  obtain ⟨hkm, hFk⟩ := pv_feat_lin (U := U)
    (k := fun y => (-1) * QuantumZipper.K3.truncLog 0 a y + (-L) * ω y) (-1) (-L) hTm hωm
    (pv_ae_off hUm fun z hz hza => (hkd z hz hza).fderiv)
  have hdd : ∀ n : ℕ, ∀ z ∈ U, ‖z‖ ≠ a →
      fderiv ℝ (fun y => pvF U a L (pvEps n) ω y -
          ((-1) * QuantumZipper.K3.truncLog 0 a y + (-L) * ω y)) z =
        (1 - deriv (pvPsi (pvEps n)) (pvP a z)) • fderiv ℝ (QuantumZipper.K3.truncLog 0 a) z +
          (L * (1 - deriv (pvPsi (pvEps n)) (ω z))) • fderiv ℝ ω z := by
    intro n z hz hza
    have hD : HasFDerivAt (fun y => pvF U a L (pvEps n) ω y -
        ((-1) * QuantumZipper.K3.truncLog 0 a y + (-L) * ω y)) _ z :=
      (pvF_hasFDeriv hUo ha L (pvEps_pos n) hz hza (hωd z hz)).sub (hkd z hz hza)
    rw [hD.fderiv]
    ext v
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul]
    linear_combination
      (deriv (pvPsi (pvEps n)) (pvP a z) * fderiv ℝ (QuantumZipper.K3.truncLog 0 a) z v) * hLc
  obtain ⟨C, hC1, hC⟩ := pvChi_deriv_bound
  have hK0 : 0 ≤ C * C + 1 := by positivity
  have hψb : ∀ (n : ℕ) (t : ℝ), |1 - deriv (pvPsi (pvEps n)) t| ≤ C * C + 1 := by
    intro n t
    have h := abs_le.1 (pvPsi_deriv_bound (pvEps_pos n) hC t)
    rw [abs_le]
    constructor <;> linarith [h.1, h.2]
  have hB : IntegrableOn (fun z =>
      2 * (C * C + 1) ^ 2 * ‖fderiv ℝ (QuantumZipper.K3.truncLog 0 a) z‖ ^ 2 +
        2 * (L * (C * C + 1)) ^ 2 * ‖fderiv ℝ ω z‖ ^ 2) U :=
    (hTE.const_mul _).add (hωE.const_mul _)
  have hb : ∀ n : ℕ, ∀ᵐ z ∂volume.restrict U,
      ‖fderiv ℝ (fun y => pvF U a L (pvEps n) ω y -
          ((-1) * QuantumZipper.K3.truncLog 0 a y + (-L) * ω y)) z‖ ^ 2 ≤
        2 * (C * C + 1) ^ 2 * ‖fderiv ℝ (QuantumZipper.K3.truncLog 0 a) z‖ ^ 2 +
          2 * (L * (C * C + 1)) ^ 2 * ‖fderiv ℝ ω z‖ ^ 2 := by
    intro n
    refine pv_ae_off (a := a) hUm fun z hz (hza : ‖z‖ ≠ a) => ?_
    rw [hdd n z hz hza]
    have h1 := hψb n (pvP a z)
    have h2 := hψb n (ω z)
    have hn : ‖(1 - deriv (pvPsi (pvEps n)) (pvP a z)) •
          fderiv ℝ (QuantumZipper.K3.truncLog 0 a) z +
        (L * (1 - deriv (pvPsi (pvEps n)) (ω z))) • fderiv ℝ ω z‖ ≤
        (C * C + 1) * ‖fderiv ℝ (QuantumZipper.K3.truncLog 0 a) z‖ +
          L * ((C * C + 1) * ‖fderiv ℝ ω z‖) := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hL, mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)) hL.le
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hn 2
    nlinarith [sq_nonneg ((C * C + 1) * ‖fderiv ℝ (QuantumZipper.K3.truncLog 0 a) z‖ -
      L * ((C * C + 1) * ‖fderiv ℝ ω z‖))]
  have hlim : ∀ᵐ z ∂volume.restrict U, Tendsto (fun n : ℕ =>
      fderiv ℝ (fun y => pvF U a L (pvEps n) ω y -
        ((-1) * QuantumZipper.K3.truncLog 0 a y + (-L) * ω y)) z) atTop (𝓝 0) := by
    refine pv_ae_off (a := a) hUm fun z hz (hza : ‖z‖ ≠ a) => ?_
    have hω1 := hω01 z hz
    have hev : ∀ᶠ n : ℕ in atTop, fderiv ℝ (fun y => pvF U a L (pvEps n) ω y -
        ((-1) * QuantumZipper.K3.truncLog 0 a y + (-L) * ω y)) z = 0 := by
      rcases lt_or_gt_of_ne hza with hlt | hgt
      · filter_upwards [pvPsi_deriv_ev hω1] with n hn
        rw [hdd n z hz hza, hn, pv_trunc_fd0 (a := a) (c := 0) (z := z) (by rwa [sub_zero]),
          sub_self, mul_zero, zero_smul, smul_zero, add_zero]
      · filter_upwards [pvPsi_deriv_ev hω1, pvPsi_deriv_ev (pvP_mem ha hgt (hUD z hz))]
          with n hn hn'
        rw [hdd n z hz hza, hn, hn', sub_self, mul_zero, zero_smul, zero_smul, add_zero]
    exact tendsto_const_nhds.congr' (hev.mono fun n hn => hn.symm)
  have hdt := pv_feat_tendsto (d := fun n y => pvF U a L (pvEps n) ω y -
    ((-1) * QuantumZipper.K3.truncLog 0 a y + (-L) * ω y)) hB hb hlim
  have hfe : ∀ n : ℕ, QuantumZipper.K3.gradFeat U (pvF U a L (pvEps n) ω) =
      QuantumZipper.K3.gradFeat U (fun y => pvF U a L (pvEps n) ω y -
        ((-1) * QuantumZipper.K3.truncLog 0 a y + (-L) * ω y)) +
      QuantumZipper.K3.gradFeat U
        (fun y => (-1) * QuantumZipper.K3.truncLog 0 a y + (-L) * ω y) := by
    intro n
    have hdm : MemLp (QuantumZipper.K3.gradVal (fun y => pvF U a L (pvEps n) ω y -
        ((-1) * QuantumZipper.K3.truncLog 0 a y + (-L) * ω y))) 2
        (QuantumZipper.K3.gradMeasure U) := by
      refine pv_memLp_of (Integrable.mono' hB
        ((measurable_fderiv ℝ _).norm.pow_const 2).aestronglyMeasurable ?_)
      filter_upwards [hb n] with z hz
      rwa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hae : ∀ᵐ z ∂volume.restrict U, fderiv ℝ (pvF U a L (pvEps n) ω) z =
        (1 : ℝ) • fderiv ℝ (fun y => pvF U a L (pvEps n) ω y -
          ((-1) * QuantumZipper.K3.truncLog 0 a y + (-L) * ω y)) z +
        (1 : ℝ) • fderiv ℝ (fun y => (-1) * QuantumZipper.K3.truncLog 0 a y + (-L) * ω y) z :=
      pv_ae_off (a := a) hUm fun z hz (hza : ‖z‖ ≠ a) => by
        have hF := pvF_hasFDeriv hUo ha L (pvEps_pos n) hz hza (hωd z hz)
        have hK := hkd z hz hza
        have hD : HasFDerivAt (fun y => pvF U a L (pvEps n) ω y -
            ((-1) * QuantumZipper.K3.truncLog 0 a y + (-L) * ω y)) _ z := hF.sub hK
        rw [hF.fderiv, hD.fderiv, hK.fderiv, one_smul, one_smul, sub_add_cancel]
    have h := (pv_feat_lin (k := pvF U a L (pvEps n) ω) 1 1 hdm hkm hae).2
    rw [h, one_smul, one_smul]
  have hlim2 : Tendsto (fun n : ℕ => QuantumZipper.K3.gradFeat U (pvF U a L (pvEps n) ω)) atTop
      (𝓝 (QuantumZipper.K3.gradFeat U
        (fun y => (-1) * QuantumZipper.K3.truncLog 0 a y + (-L) * ω y))) := by
    have h : Tendsto (fun n : ℕ => QuantumZipper.K3.gradFeat U (fun y => pvF U a L (pvEps n) ω y -
          ((-1) * QuantumZipper.K3.truncLog 0 a y + (-L) * ω y)) +
        QuantumZipper.K3.gradFeat U
          (fun y => (-1) * QuantumZipper.K3.truncLog 0 a y + (-L) * ω y)) atTop
        (𝓝 (0 + QuantumZipper.K3.gradFeat U
          (fun y => (-1) * QuantumZipper.K3.truncLog 0 a y + (-L) * ω y))) :=
      hdt.add tendsto_const_nhds
    rw [zero_add] at h
    exact h.congr fun n => (hfe n).symm
  have hcl : IsClosed ((QuantumZipper.K3.gradClosure U (QuantumZipper.zeroSpace U) :
      Submodule ℝ (QuantumZipper.K3.GradSpace U)) : Set (QuantumZipper.K3.GradSpace U)) :=
    Submodule.isClosed_topologicalClosure _
  have hmem := hcl.mem_of_tendsto hlim2 (Eventually.of_forall fun n =>
    QuantumZipper.K3.gradFeat_mem_gradClosure
      (pvF_mem hUo hUD ha hA hωs hout hin L (pvEps_pos n) (pvEps_four n)))
  rw [hFk] at hmem
  have e : -QuantumZipper.K3.gradFeat U (QuantumZipper.K3.truncLog 0 a) -
      L • QuantumZipper.K3.gradFeat U ω =
      (-1 : ℝ) • QuantumZipper.K3.gradFeat U (QuantumZipper.K3.truncLog 0 a) +
        (-L) • QuantumZipper.K3.gradFeat U ω := by
    rw [neg_one_smul, neg_smul, sub_eq_add_neg]
  rw [e]
  exact hmem

/-- A conformal map onto a round annulus gives the correcting vector. -/
theorem pv_Qgen {U : Set ℂ} (hUo : IsOpen U) (hUD : ∀ z ∈ U, ‖z‖ < 1) {a : ℝ}
    (ha : a ∈ Ioo (0:ℝ) 1) (hA : ∀ z : ℂ, ‖z‖ < 1 → z ∉ U → ‖z‖ < a) {s : ℝ} (hs : 0 < s)
    {Φ : ℂ → ℂ} (hΦ : QuantumZipper.K3.IsConformalOnto Φ U (AnnularCut.ring s))
    (hin : ∀ x : ℂ, ‖x‖ < 1 → x ∉ U → ∀ r > Real.exp (-s), ∀ᶠ z in 𝓝 x, z ∈ U → ‖Φ z‖ < r)
    (hout : ∀ x : ℂ, ‖x‖ = 1 → ∀ r < 1, ∀ᶠ z in 𝓝 x, z ∈ U → r < ‖Φ z‖) :
    ∃ Q : QuantumZipper.K3.GradSpace U, ‖Q‖ ^ 2 = 1 / s ∧
      (∀ g ∈ QuantumZipper.zeroSpace U, inner ℝ (QuantumZipper.K3.gradFeat U g) Q = 0) ∧
      -QuantumZipper.K3.gradFeat U (QuantumZipper.K3.truncLog 0 a) - Real.log a⁻¹ • Q ∈
        QuantumZipper.K3.gradClosure U (QuantumZipper.zeroSpace U) := by
  have hb0 : 0 < Real.exp (-s) := Real.exp_pos _
  have hb1 : Real.exp (-s) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hRo : IsOpen (AnnularCut.ring s) := hΦ.isOpen_target
  have hRm : MeasurableSet (AnnularCut.ring s) := hRo.measurableSet
  have hRb : Bornology.IsBounded (AnnularCut.ring s) :=
    (Metric.isBounded_ball (x := (0:ℂ)) (r := 1)).subset fun w hw => mem_ball_zero_iff.2 hw.2
  obtain ⟨G, hG, hΦG, -⟩ : ∃ G : ℂ → ℂ, QuantumZipper.K3.IsConformalOnto G (AnnularCut.ring s) U ∧
      (∀ w ∈ AnnularCut.ring s, Φ (G w) = w) ∧ (∀ z ∈ U, G (Φ z) = z) :=
    ⟨_, QuantumZipper.K3.isConformalOnto_symm hΦ,
      fun w hw => QuantumZipper.CA.univalentOPH_apply_symm_apply hΦ.isOpen hΦ.diffOn hΦ.injOn
        (by rw [hΦ.image_eq]; exact hw),
      fun z hz => QuantumZipper.CA.univalentOPH_symm_apply_apply hΦ.isOpen hΦ.diffOn hΦ.injOn hz⟩
  have hΦR : ∀ z ∈ U, Φ z ∈ AnnularCut.ring s := fun z hz => by
    rw [← hΦ.image_eq]; exact mem_image_of_mem Φ hz
  have hΦne : ∀ z ∈ U, Φ z ≠ 0 := fun z hz h => by
    have h1 : Real.exp (-s) < ‖Φ z‖ := (hΦR z hz).1
    rw [h, norm_zero] at h1
    linarith
  set ω : ℂ → ℝ := fun z => (-s⁻¹) * Real.log ‖Φ z‖ with hωdef
  have hωs : ∀ z ∈ U, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ω z := by
    intro z hz
    have h1 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Φ z :=
      hΦ.contDiffOn.contDiffAt (hUo.mem_nhds hz)
    have h2 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => ‖Φ x‖) z :=
      h1.norm ℝ (hΦne z hz)
    have h4 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => Real.log ‖Φ x‖) z :=
      h2.log (norm_ne_zero_iff.2 (hΦne z hz))
    show ContDiffAt ℝ _ (fun x => (-s⁻¹) * Real.log ‖Φ x‖) z
    exact contDiffAt_const.mul h4
  have hωd : ∀ z ∈ U, DifferentiableAt ℝ ω z := fun z hz => (hωs z hz).differentiableAt (by simp)
  have hωv : ∀ z ∈ U, ω z = -Real.log ‖Φ z‖ / s := fun z _ => by
    show (-s⁻¹) * Real.log ‖Φ z‖ = _
    ring
  have hlog : ∀ z ∈ U, -s < Real.log ‖Φ z‖ ∧ Real.log ‖Φ z‖ < 0 := by
    intro z hz
    have h := hΦR z hz
    refine ⟨?_, Real.log_neg (hb0.trans h.1) h.2⟩
    have h1 := Real.log_lt_log hb0 h.1
    rwa [Real.log_exp] at h1
  have hω01 : ∀ z ∈ U, ω z ∈ Ioo (0:ℝ) 1 := by
    intro z hz
    obtain ⟨h1, h2⟩ := hlog z hz
    rw [hωv z hz]
    exact ⟨div_pos (by linarith) hs, (div_lt_one hs).2 (by linarith)⟩
  have hout' : ∀ x : ℂ, ‖x‖ = 1 → ∀ δ > 0, ∀ᶠ z in 𝓝 x, z ∈ U → ω z < δ := by
    intro x hx δ hδ
    have hsδ := mul_pos hs hδ
    filter_upwards [hout x hx (Real.exp (-(s * δ))) (Real.exp_lt_one_iff.2 (by linarith))]
      with z hz hzU
    have h := Real.log_lt_log (Real.exp_pos _) (hz hzU)
    rw [Real.log_exp] at h
    have e : δ * s = s * δ := mul_comm _ _
    rw [hωv z hzU, div_lt_iff₀ hs]
    linarith
  have hin' : ∀ x : ℂ, ‖x‖ < 1 → x ∉ U → ∀ δ > 0, ∀ᶠ z in 𝓝 x, z ∈ U → 1 - δ < ω z := by
    intro x hx hxU δ hδ
    have hsδ := mul_pos hs hδ
    have e1 : s * (1 - δ) = s - s * δ := by ring
    have hr : Real.exp (-s) < Real.exp (-(s * (1 - δ))) := Real.exp_lt_exp.2 (by linarith)
    filter_upwards [hin x hx hxU _ hr] with z hz hzU
    have h := Real.log_lt_log (norm_pos_iff.2 (hΦne z hzU)) (hz hzU)
    rw [Real.log_exp] at h
    have e2 : (1 - δ) * s = s * (1 - δ) := mul_comm _ _
    rw [hωv z hzU, lt_div_iff₀ hs]
    linarith
  have hTd : ∀ w ∈ AnnularCut.ring s,
      DifferentiableAt ℝ (QuantumZipper.K3.truncLog 0 (Real.exp (-s))) w :=
    fun w hw => pv_trunc_diff hb0 (by rw [sub_zero]; exact hw.1.ne')
  have hfdω : ∀ w ∈ AnnularCut.ring s, fderiv ℝ (ω ∘ G) w =
      (-s⁻¹) • fderiv ℝ (QuantumZipper.K3.truncLog 0 (Real.exp (-s))) w := by
    intro w hw
    have hev : (ω ∘ G) =ᶠ[𝓝 w]
        fun v => (-s⁻¹) * QuantumZipper.K3.truncLog 0 (Real.exp (-s)) v := by
      filter_upwards [hRo.mem_nhds hw] with v hv
      show (-s⁻¹) * Real.log ‖Φ (G v)‖ = (-s⁻¹) * Real.log (max (Real.exp (-s)) ‖v - 0‖)
      rw [hΦG v hv, sub_zero, max_eq_right hv.1.le]
    rw [hev.fderiv_eq, fderiv_const_mul (hTd w hw)]
  have hgiω : ∀ w ∈ AnnularCut.ring s, QuantumZipper.K3.gradInner (ω ∘ G) (ω ∘ G) w =
      s⁻¹ ^ 2 * QuantumZipper.K3.gradInner (QuantumZipper.K3.truncLog 0 (Real.exp (-s)))
        (QuantumZipper.K3.truncLog 0 (Real.exp (-s))) w := by
    intro w hw
    simp only [QuantumZipper.K3.gradInner, hfdω w hw, ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  have hTint : IntegrableOn (QuantumZipper.K3.gradInner
      (QuantumZipper.K3.truncLog 0 (Real.exp (-s))) (QuantumZipper.K3.truncLog 0 (Real.exp (-s))))
      (AnnularCut.ring s) := by
    have : IsFiniteMeasure (volume.restrict (AnnularCut.ring s)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hRb.measure_lt_top⟩
    exact Integrable.of_bound (pv_meas_gradInner _ _).aestronglyMeasurable _
      (ae_of_all _ fun w => pv_gradInner_bound (QuantumZipper.K3.lipschitzWith_truncLog 0 hb0)
        (QuantumZipper.K3.lipschitzWith_truncLog 0 hb0) w)
  obtain ⟨hTω1, hTω2⟩ := pv_transport hG hωd hωd
  have hωint : IntegrableOn (QuantumZipper.K3.gradInner ω ω) U :=
    hTω1.2 (IntegrableOn.congr_fun (hTint.const_mul (s⁻¹ ^ 2)) (fun w hw => (hgiω w hw).symm) hRm)
  have hωE : IntegrableOn (fun z => ‖fderiv ℝ ω z‖ ^ 2) U := by
    simp only [QuantumZipper.K3.norm_fderiv_sq_eq_gradInner]
    exact hωint
  have hQm := pv_memLp_of hωE
  have hring : ∫ w in AnnularCut.ring s, QuantumZipper.K3.gradInner
      (QuantumZipper.K3.truncLog 0 (Real.exp (-s))) (QuantumZipper.K3.truncLog 0 (Real.exp (-s))) w =
        2 * Real.pi * s := by
    rw [← integral_indicator hRm]
    have he : (AnnularCut.ring s).indicator (QuantumZipper.K3.gradInner
        (QuantumZipper.K3.truncLog 0 (Real.exp (-s))) (QuantumZipper.K3.truncLog 0 (Real.exp (-s)))) =
        fun w => (Ioo (Real.exp (-s)) 1).indicator (fun t : ℝ => (t ^ 2)⁻¹) ‖w‖ := by
      funext w
      by_cases hw : w ∈ AnnularCut.ring s
      · rw [indicator_of_mem hw, indicator_of_mem (show ‖w‖ ∈ Ioo (Real.exp (-s)) 1 from hw),
          pv_trunc_sq hb0 (by rw [sub_zero]; exact hw.1)]
      · rw [indicator_of_notMem hw,
          indicator_of_notMem (show ‖w‖ ∉ Ioo (Real.exp (-s)) 1 from hw)]
    rw [he, pv_ring_int ⟨hb0, hb1⟩, Real.exp_neg, inv_inv, Real.log_exp]
  have hQn : ‖QuantumZipper.K3.gradFeat U ω‖ ^ 2 = 1 / s := by
    rw [← real_inner_self_eq_norm_sq, pv_inner_feat hQm hQm, hTω2,
      setIntegral_congr_fun hRm hgiω, integral_const_mul, hring,
      show (2 * Real.pi)⁻¹ * (s⁻¹ ^ 2 * (2 * Real.pi * s)) =
        ((2 * Real.pi)⁻¹ * (2 * Real.pi)) * (s⁻¹ * s) * s⁻¹ by ring,
      inv_mul_cancel₀ (by positivity), inv_mul_cancel₀ hs.ne', one_mul, one_mul, one_div]
  have horth : ∀ g ∈ QuantumZipper.zeroSpace U,
      inner ℝ (QuantumZipper.K3.gradFeat U g) (QuantumZipper.K3.gradFeat U ω) = 0 := by
    intro g hg
    have hVU := QuantumZipper.K3.isDNSpace_zeroSpace U
    have hg1 : ContDiff ℝ 1 g := hVU.smooth g hg
    have hgd : ∀ z ∈ U, DifferentiableAt ℝ g z := fun z _ => hg1.differentiable one_ne_zero z
    set h : ℂ → ℝ := fun w => if w ∈ AnnularCut.ring s then g (G w) else 0 with hhdef
    have hh : h ∈ QuantumZipper.zeroSpace (AnnularCut.ring s) :=
      QuantumZipper.K3.extByZero_mem_zeroSpace hΦ hG hΦG hg
    have hVR := QuantumZipper.K3.isDNSpace_zeroSpace (AnnularCut.ring s)
    have hh1 : ContDiff ℝ 1 h := hVR.smooth h hh
    have hfdg : ∀ w ∈ AnnularCut.ring s, fderiv ℝ (g ∘ G) w = fderiv ℝ h w := by
      intro w hw
      have hev : (g ∘ G) =ᶠ[𝓝 w] h := by
        filter_upwards [hRo.mem_nhds hw] with v hv
        show g (G v) = if v ∈ AnnularCut.ring s then g (G v) else 0
        rw [if_pos hv]
      exact hev.fderiv_eq
    have hgi : ∀ w ∈ AnnularCut.ring s, QuantumZipper.K3.gradInner (g ∘ G) (ω ∘ G) w =
        (-s⁻¹) * QuantumZipper.K3.gradInner h (QuantumZipper.K3.truncLog 0 (Real.exp (-s))) w := by
      intro w hw
      simp only [QuantumZipper.K3.gradInner, hfdg w hw, hfdω w hw, ContinuousLinearMap.smul_apply,
        smul_eq_mul]
      ring
    have hcirc : ∫ w, h w ∂QuantumZipper.circleUnif 0 (Real.exp (-s)) = 0 := by
      rw [QuantumZipper.circleUnif, integral_smul_measure,
        integral_map (continuous_circleMap 0 _).aemeasurable hh1.continuous.aestronglyMeasurable]
      have h0 : ∀ θ : ℝ, h (circleMap 0 (Real.exp (-s)) θ) = 0 := by
        intro θ
        have hn : ‖circleMap 0 (Real.exp (-s)) θ‖ = Real.exp (-s) := by
          rw [norm_circleMap_zero, abs_of_pos hb0]
        have hnot : circleMap 0 (Real.exp (-s)) θ ∉ AnnularCut.ring s := fun hm => by
          have h1 : Real.exp (-s) < ‖circleMap 0 (Real.exp (-s)) θ‖ := hm.1
          rw [hn] at h1
          exact lt_irrefl _ h1
        show (if circleMap 0 (Real.exp (-s)) θ ∈ AnnularCut.ring s then
          g (G (circleMap 0 (Real.exp (-s)) θ)) else 0) = 0
        rw [if_neg hnot]
      simp only [h0, integral_zero, smul_zero]
    have hpair := pv_trunc_pair hRb hb0 (c := 0) hh
    rw [pv_inner_feat (QuantumZipper.K3.memLp_gradVal hh1 (hVR.energy h hh))
      (pv_memLp_lip hRb (QuantumZipper.K3.lipschitzWith_truncLog 0 hb0)), hcirc, neg_zero] at hpair
    have h2 : ∫ w in AnnularCut.ring s, QuantumZipper.K3.gradInner h
        (QuantumZipper.K3.truncLog 0 (Real.exp (-s))) w = 0 := by
      have hπ : (2 * Real.pi)⁻¹ ≠ 0 := by positivity
      exact (mul_eq_zero.1 hpair).resolve_left hπ
    rw [pv_inner_feat (QuantumZipper.K3.memLp_gradVal hg1 (hVU.energy g hg)) hQm,
      (pv_transport hG hgd hωd).2, setIntegral_congr_fun hRm hgi, integral_const_mul, h2,
      mul_zero, mul_zero]
  exact ⟨QuantumZipper.K3.gradFeat U ω, hQn, horth,
    pv_close hUo hUD ha hA hωs hω01 hωE hout' hin'⟩

/-- A point of the sphere other than the pole is the point of its value. -/
theorem pv_pt_value {p : Sph} (h : p ≠ pole) : pt (value p) = p := by
  obtain ⟨w, rfl⟩ := OnePoint.ne_infty_iff_exists.1 h
  rfl

/-- An injective holomorphic map of an open set is conformal onto its image. -/
theorem pv_conf_mk {f : ℂ → ℂ} {A B : Set ℂ} (hA : IsOpen A) (hd : DifferentiableOn ℂ f A)
    (hinj : InjOn f A) (himg : f '' A = B) : QuantumZipper.K3.IsConformalOnto f A B :=
  ⟨hA, hd, hinj, himg, fun _ hz => QuantumZipper.CA.deriv_ne_zero_of_injOn hA hd hinj hz⟩

/-- Conformal maps compose. -/
theorem pv_conf_comp {f g : ℂ → ℂ} {A B C : Set ℂ} (hg : QuantumZipper.K3.IsConformalOnto g B C)
    (hf : QuantumZipper.K3.IsConformalOnto f A B) : QuantumZipper.K3.IsConformalOnto (g ∘ f) A C := by
  have hmt : MapsTo f A B := fun z hz => by rw [← hf.image_eq]; exact mem_image_of_mem f hz
  exact pv_conf_mk hf.isOpen (hg.diffOn.comp hf.diffOn hmt) (hg.injOn.comp hf.injOn hmt)
    (by rw [image_comp, hf.image_eq, hg.image_eq])

/-- The local coordinate of a uniformization of an open plane set onto a region avoiding the pole is
conformal onto the plane points of the region. -/
theorem pv_lc {f : SphereMap} {A : Set ℂ} {V : Set Sph} (hA : IsOpen A)
    (hf : IsUniformization f (pt '' A) V) (hp : pole ∉ V) :
    QuantumZipper.K3.IsConformalOnto (localCoord f) A (pt ⁻¹' V) ∧
      ∀ z ∈ A, pt (localCoord f z) = f (pt z) := by
  obtain ⟨-, -, hbij, -, hdiff⟩ := hf
  have hne : ∀ z ∈ A, f (pt z) ≠ pole := fun z hz e => hp (by rw [← e]; exact hbij.mapsTo ⟨z, hz, rfl⟩)
  have hval : ∀ z ∈ A, pt (localCoord f z) = f (pt z) := fun z hz => pv_pt_value (hne z hz)
  have hd : DifferentiableOn ℂ (localCoord f) A := fun z hz =>
    (hdiff z ⟨z, hz, rfl⟩ (hne z hz)).differentiableWithinAt
  have hinj : InjOn (localCoord f) A := by
    intro x hx y hy e
    have e' : f (pt x) = f (pt y) := by rw [← hval x hx, ← hval y hy, e]
    exact OnePoint.coe_injective (hbij.injOn ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ e')
  refine ⟨pv_conf_mk hA hd hinj ?_, hval⟩
  apply Subset.antisymm
  · rintro _ ⟨z, hz, rfl⟩
    rw [mem_preimage, hval z hz]; exact hbij.mapsTo ⟨z, hz, rfl⟩
  · intro w hw
    rw [mem_preimage] at hw
    obtain ⟨_, ⟨z, hz, rfl⟩, hx⟩ := hbij.surjOn hw
    refine ⟨z, hz, ?_⟩
    show value (f (pt z)) = w
    rw [hx]; rfl

/-- An extended uniformization sends limit points of its domain into the closure of its region, and
boundary points outside the region. -/
theorem pv_edge {f : SphereMap} {A : Set ℂ} {V : Set Sph} (hA : IsOpen A)
    (hf : Extended f (pt '' A) V) (hp : pole ∉ V) {x : ℂ} (hx : x ∈ closure A) :
    f (pt x) ∈ closure V ∧ (x ∉ A → f (pt x) ∉ V) := by
  obtain ⟨hc, hval⟩ := pv_lc hA hf.1 hp
  have hcl : pt x ∈ closure (pt '' A) :=
    image_closure_subset_closure_image OnePoint.continuous_coe ⟨x, hx, rfl⟩
  have himg : f '' (pt '' A) = V := hf.1.2.2.1.image_eq
  refine ⟨by rw [← himg]; exact hf.2.image_closure ⟨pt x, hcl, rfl⟩, fun hxA hV => hxA ?_⟩
  obtain ⟨a, haA, hax⟩ := mem_closure_iff_seq_limit.1 hx
  have hlim : Tendsto (fun n => f (pt (a n))) atTop (𝓝 (f (pt x))) :=
    (hf.2 (pt x) hcl).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨(OnePoint.continuous_coe.tendsto x).comp hax,
        Eventually.of_forall fun n => subset_closure ⟨a n, haA n, rfl⟩⟩)
  have hv : pt (value (f (pt x))) = f (pt x) := pv_pt_value fun e => hp (e ▸ hV)
  have hl : Tendsto (fun n => localCoord f (a n)) atTop (𝓝 (value (f (pt x)))) := by
    have h2 : Tendsto (fun n => pt (localCoord f (a n))) atTop (𝓝 (pt (value (f (pt x))))) := by
      rw [hv]; exact hlim.congr fun n => (hval _ (haA n)).symm
    exact OnePoint.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff.2 h2
  have hvA : value (f (pt x)) ∈ localCoord f '' A := by
    rw [hc.image_eq, mem_preimage, hv]; exact hV
  obtain ⟨x', hx'A, hx'v⟩ := hvA
  have h3 := ((QuantumZipper.CA.univalentOPH hc.isOpen hc.diffOn hc.injOn).continuousAt_symm
    (by rw [QuantumZipper.CA.univalentOPH_target]; exact ⟨x', hx'A, hx'v⟩)).tendsto.comp hl
  have h4 : Tendsto a atTop (𝓝 x') := by
    rw [← hx'v, QuantumZipper.CA.univalentOPH_symm_apply_apply hc.isOpen hc.diffOn hc.injOn hx'A] at h3
    exact h3.congr fun n =>
      QuantumZipper.CA.univalentOPH_symm_apply_apply hc.isOpen hc.diffOn hc.injOn (haA n)
  rw [tendsto_nhds_unique hax h4]; exact hx'A

/-- The open ring is open. -/
theorem pv_ring_open (s : ℝ) : IsOpen (AnnularCut.ring s) := by
  have h : IsOpen ({w : ℂ | Real.exp (-s) < ‖w‖} ∩ {w : ℂ | ‖w‖ < 1}) :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  exact h

/-- The closed annulus is compact. -/
theorem pv_K_compact (s : ℝ) : IsCompact {w : ℂ | Real.exp (-s) ≤ ‖w‖ ∧ ‖w‖ ≤ 1} := by
  have h : IsClosed ({w : ℂ | Real.exp (-s) ≤ ‖w‖} ∩ {w : ℂ | ‖w‖ ≤ 1}) :=
    (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
  exact (isCompact_closedBall (0:ℂ) 1).of_isClosed_subset h fun w hw => mem_closedBall_zero_iff.2 hw.2

/-- The closed annulus lies in the closure of the open ring. -/
theorem pv_K_closure {s : ℝ} (hs : 0 < s) {w : ℂ} (h1 : Real.exp (-s) ≤ ‖w‖) (h2 : ‖w‖ ≤ 1) :
    w ∈ closure (AnnularCut.ring s) := by
  have he0 : 0 < Real.exp (-s) := Real.exp_pos _
  have he : Real.exp (-s) < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
  have hn : 0 < ‖w‖ := he0.trans_le h1
  have hab : Real.exp (-s) / ‖w‖ < 1 / ‖w‖ := div_lt_div_of_pos_right he hn
  have hcl : (1:ℝ) ∈ closure (Ioo (Real.exp (-s) / ‖w‖) (1 / ‖w‖)) := by
    rw [closure_Ioo hab.ne]
    exact ⟨(div_le_one hn).2 h1, (one_le_div hn).2 h2⟩
  have hne := mem_closure_iff_nhdsWithin_neBot.1 hcl
  have hc : Continuous fun t : ℝ => (t : ℂ) * w := Complex.continuous_ofReal.mul continuous_const
  have ht : Tendsto (fun t : ℝ => (t : ℂ) * w) (𝓝[Ioo (Real.exp (-s) / ‖w‖) (1 / ‖w‖)] 1) (𝓝 w) := by
    have h := (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Ioo (Real.exp (-s) / ‖w‖) (1 / ‖w‖)))
    simpa using h
  refine mem_closure_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : 0 < t := (div_pos he0 hn).trans ht.1
  show Real.exp (-s) < ‖(t : ℂ) * w‖ ∧ ‖(t : ℂ) * w‖ < 1
  rw [norm_mul, Complex.norm_of_nonneg ht0.le]
  exact ⟨(div_lt_iff₀ hn).1 ht.1, (lt_div_iff₀ hn).1 ht.2⟩

/-- An extended map of the ring is continuous on the closed annulus. -/
theorem pv_muK {μ : SphereMap} {s : ℝ} (hs : 0 < s) {V : Set Sph}
    (hμ : Extended μ (pt '' AnnularCut.ring s) V) :
    ContinuousOn (fun w => μ (pt w)) {w : ℂ | Real.exp (-s) ≤ ‖w‖ ∧ ‖w‖ ≤ 1} :=
  hμ.2.comp OnePoint.continuous_coe.continuousOn fun w hw =>
    image_closure_subset_closure_image OnePoint.continuous_coe ⟨w, pv_K_closure hs hw.1 hw.2, rfl⟩

/-- Boundary behaviour of a map onto the ring that is read through a boundary map continuous on the
closed annulus. -/
theorem pv_bd {U : Set ℂ} {s : ℝ} {O R : Set Sph} {c B : ℂ → Sph} {Φ : ℂ → ℂ}
    (hR : R ⊆ O) (hU : ∀ z, z ∈ U ↔ z ∈ D ∧ c z ∈ R)
    (hc : ContinuousOn c (closedBall 0 1)) (hcD : ∀ z ∈ D, c z ∈ O)
    (hc1 : ∀ x : ℂ, ‖x‖ = 1 → c x ∉ O)
    (hB : ContinuousOn B {w : ℂ | Real.exp (-s) ≤ ‖w‖ ∧ ‖w‖ ≤ 1})
    (hBr : ∀ w ∈ AnnularCut.ring s, B w ∈ R) (hBi : ∀ w : ℂ, ‖w‖ = Real.exp (-s) → B w ∈ O)
    (hBo : ∀ w : ℂ, ‖w‖ = 1 → B w ∉ O)
    (hΦ : ∀ z ∈ U, Φ z ∈ AnnularCut.ring s) (hΦB : ∀ z ∈ U, B (Φ z) = c z) :
    (∀ x : ℂ, ‖x‖ < 1 → x ∉ U → ∀ r > Real.exp (-s), ∀ᶠ z in 𝓝 x, z ∈ U → ‖Φ z‖ < r) ∧
      (∀ x : ℂ, ‖x‖ = 1 → ∀ r < 1, ∀ᶠ z in 𝓝 x, z ∈ U → r < ‖Φ z‖) := by
  have key : ∀ x : ℂ, ‖x‖ ≤ 1 → ∀ z : ℕ → ℂ, (∀ n, z n ∈ U) → Tendsto z atTop (𝓝 x) →
      ∃ w, (Real.exp (-s) ≤ ‖w‖ ∧ ‖w‖ ≤ 1) ∧ B w = c x ∧
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun n => Φ (z (φ n))) atTop (𝓝 w) := by
    intro x hx z hzU hz
    have hzK : ∀ n, Φ (z n) ∈ {w : ℂ | Real.exp (-s) ≤ ‖w‖ ∧ ‖w‖ ≤ 1} :=
      fun n => ⟨(hΦ _ (hzU n)).1.le, (hΦ _ (hzU n)).2.le⟩
    have hzB : ∀ n, z n ∈ closedBall (0:ℂ) 1 :=
      fun n => mem_closedBall_zero_iff.2 (mem_ball_zero_iff.1 ((hU _).1 (hzU n)).1).le
    obtain ⟨w, hw, φ, hφ, hlim⟩ := (pv_K_compact s).tendsto_subseq hzK
    refine ⟨w, hw, ?_, φ, hφ, hlim⟩
    have h1 : Tendsto (fun n => B (Φ (z (φ n)))) atTop (𝓝 (B w)) :=
      (hB w hw).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun n => hzK (φ n)⟩)
    have h2 : Tendsto (fun n => c (z (φ n))) atTop (𝓝 (c x)) :=
      (hc x (mem_closedBall_zero_iff.2 hx)).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨hz.comp hφ.tendsto_atTop, Eventually.of_forall fun n => hzB (φ n)⟩)
    exact tendsto_nhds_unique (h1.congr fun n => hΦB (z (φ n)) (hzU (φ n))) h2
  refine ⟨fun x hx hxU r hr => ?_, fun x hx r hr => ?_⟩
  · by_contra hne
    rw [Filter.not_eventually] at hne
    obtain ⟨z, hz, hzp⟩ := exists_seq_forall_of_frequently hne
    have hzU : ∀ n, z n ∈ U := fun n => (not_imp.1 (hzp n)).1
    have hzr : ∀ n, r ≤ ‖Φ (z n)‖ := fun n => not_lt.1 (not_imp.1 (hzp n)).2
    obtain ⟨w, hw, hBw, φ, hφ, hlim⟩ := key x hx.le z hzU hz
    have hrw : r ≤ ‖w‖ := ge_of_tendsto' ((continuous_norm.tendsto w).comp hlim) fun n => hzr _
    have hxD : x ∈ D := mem_ball_zero_iff.2 hx
    have hcx : c x ∉ R := fun h => hxU ((hU x).2 ⟨hxD, h⟩)
    rcases hw.2.lt_or_eq with h1 | h1
    · exact hcx (by rw [← hBw]; exact hBr w ⟨lt_of_lt_of_le hr hrw, h1⟩)
    · exact hBo w h1 (by rw [hBw]; exact hcD x hxD)
  · by_contra hne
    rw [Filter.not_eventually] at hne
    obtain ⟨z, hz, hzp⟩ := exists_seq_forall_of_frequently hne
    have hzU : ∀ n, z n ∈ U := fun n => (not_imp.1 (hzp n)).1
    have hzr : ∀ n, ‖Φ (z n)‖ ≤ r := fun n => not_lt.1 (not_imp.1 (hzp n)).2
    obtain ⟨w, hw, hBw, φ, hφ, hlim⟩ := key x hx.le z hzU hz
    have hrw : ‖w‖ ≤ r := le_of_tendsto' ((continuous_norm.tendsto w).comp hlim) fun n => hzr _
    rcases hw.1.lt_or_eq with h1 | h1
    · exact hc1 x hx (by rw [← hBw]; exact hR (hBr w ⟨h1, lt_of_le_of_lt hrw hr⟩))
    · exact hc1 x hx (by rw [← hBw]; exact hBi w h1.symm)

/-- The two boundary circles of the ring go one into the outer region and the other outside it. -/
theorem pv_orient {μ : SphereMap} {s : ℝ} (hs : 0 < s) {O F : Set Sph}
    (hO : IsPreconnected O) (hOo : IsOpen O) (hFO : F ⊆ O) (hFc : IsClosed F) (hFn : F.Nonempty)
    (hμ : Extended μ (pt '' AnnularCut.ring s) (O \ F)) (hp : pole ∉ O)
    (hy : ∃ y ∈ closure (O \ F), y ∉ O) :
    ((∀ w : ℂ, ‖w‖ = Real.exp (-s) → μ (pt w) ∈ O) ∧ ∀ w : ℂ, ‖w‖ = 1 → μ (pt w) ∉ O) ∨
      ((∀ w : ℂ, ‖w‖ = Real.exp (-s) → μ (pt w) ∉ O) ∧ ∀ w : ℂ, ‖w‖ = 1 → μ (pt w) ∈ O) := by
  have hpR : pole ∉ O \ F := fun h => hp h.1
  have he1 : Real.exp (-s) < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
  have hfK := pv_muK hs hμ
  have hRo : IsOpen (O \ F) := hμ.1.2.1.1
  have hRimg : μ '' (pt '' AnnularCut.ring s) = O \ F := hμ.1.2.2.1.image_eq
  have hin : ∀ w ∈ AnnularCut.ring s, μ (pt w) ∈ O \ F :=
    fun w hw => hμ.1.2.2.1.mapsTo ⟨w, hw, rfl⟩
  have hcirc : ∀ w : ℂ, Real.exp (-s) ≤ ‖w‖ → ‖w‖ ≤ 1 → w ∉ AnnularCut.ring s →
      ‖w‖ = Real.exp (-s) ∨ ‖w‖ = 1 := by
    intro w h1 h2 hw
    rcases h1.lt_or_eq with h1 | h1
    · rcases h2.lt_or_eq with h2 | h2
      · exact (hw ⟨h1, h2⟩).elim
      · exact Or.inr h2
    · exact Or.inl h1.symm
  have hbd : ∀ w : ℂ, Real.exp (-s) ≤ ‖w‖ → ‖w‖ ≤ 1 → w ∉ AnnularCut.ring s → μ (pt w) ∉ O \ F :=
    fun w h1 h2 hw => (pv_edge (pv_ring_open s) hμ hpR (pv_K_closure hs h1 h2)).2 hw
  have hdich : ∀ t : ℝ, t = Real.exp (-s) ∨ t = 1 →
      (∀ w : ℂ, ‖w‖ = t → μ (pt w) ∈ F) ∨ (∀ w : ℂ, ‖w‖ = t → μ (pt w) ∉ O) := by
    intro t ht
    have hle : ∀ w : ℂ, ‖w‖ = t → Real.exp (-s) ≤ ‖w‖ ∧ ‖w‖ ≤ 1 ∧ w ∉ AnnularCut.ring s := by
      intro w hw
      rcases ht with rfl | rfl
      · exact ⟨hw.ge, hw.le.trans he1.le, fun h => h.1.ne' hw⟩
      · exact ⟨by rw [hw]; exact he1.le, hw.le, fun h => h.2.ne hw⟩
    have hsub : (fun w => μ (pt w)) '' sphere (0:ℂ) t ⊆ F ∪ Oᶜ := by
      rintro _ ⟨w, hw, rfl⟩
      obtain ⟨h1, h2, h3⟩ := hle w (mem_sphere_zero_iff_norm.1 hw)
      by_cases hO' : μ (pt w) ∈ O
      · exact Or.inl (Classical.byContradiction fun hF => hbd w h1 h2 h3 ⟨hO', hF⟩)
      · exact Or.inr hO'
    have hS : IsPreconnected ((fun w => μ (pt w)) '' sphere (0:ℂ) t) :=
      (isPreconnected_sphere (by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two)
        (0:ℂ) t).image _ (hfK.mono fun w hw =>
          ⟨(hle w (mem_sphere_zero_iff_norm.1 hw)).1, (hle w (mem_sphere_zero_iff_norm.1 hw)).2.1⟩)
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 hS F Oᶜ hFc hOo.isClosed_compl hsub
        (subset_empty_iff.1 fun y hy => hy.2.2 (hFO hy.2.1)) with h | h
    · exact Or.inl fun w hw => h ⟨w, mem_sphere_zero_iff_norm.2 hw, rfl⟩
    · exact Or.inr fun w hw => h ⟨w, mem_sphere_zero_iff_norm.2 hw, rfl⟩
  have hclR : closure (O \ F) ⊆
      (fun w => μ (pt w)) '' {w : ℂ | Real.exp (-s) ≤ ‖w‖ ∧ ‖w‖ ≤ 1} := by
    refine closure_minimal ?_ ((pv_K_compact s).image_of_continuousOn hfK).isClosed
    rw [← hRimg]
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨w, ⟨hw.1.le, hw.2.le⟩, rfl⟩
  have hFR : ∃ y ∈ F, y ∈ closure (O \ F) := by
    by_contra hne
    have hsub : O ⊆ (O \ F) ∪ (closure (O \ F))ᶜ := by
      intro y hy
      by_cases hyF : y ∈ F
      · exact Or.inr fun hc => hne ⟨y, hyF, hc⟩
      · exact Or.inl ⟨hy, hyF⟩
    rcases hO.subset_or_subset hRo isClosed_closure.isOpen_compl
        (Set.disjoint_left.2 fun y h1 h2 => h2 (subset_closure h1)) hsub with h | h
    · obtain ⟨y, hy⟩ := hFn
      exact (h (hFO hy)).2 hy
    · obtain ⟨y, hy⟩ := hμ.1.2.1.2.nonempty
      exact h hy.1 (subset_closure hy)
  obtain ⟨y₁, hy₁F, hy₁c⟩ := hFR
  obtain ⟨w₁, hw₁, rfl⟩ := hclR hy₁c
  have hw₁' : w₁ ∉ AnnularCut.ring s := fun h => (hin w₁ h).2 hy₁F
  obtain ⟨y₂, hy₂c, hy₂O⟩ := hy
  obtain ⟨w₂, hw₂, rfl⟩ := hclR hy₂c
  have hw₂' : w₂ ∉ AnnularCut.ring s := fun h => hy₂O (hin w₂ h).1
  have c₁ := hcirc w₁ hw₁.1 hw₁.2 hw₁'
  have c₂ := hcirc w₂ hw₂.1 hw₂.2 hw₂'
  rcases hdich _ (Or.inl rfl) with hA | hA <;> rcases hdich _ (Or.inr rfl) with hB | hB
  · exact absurd (hFO (c₂.elim (hA w₂) (hB w₂))) hy₂O
  · exact Or.inl ⟨fun w hw => hFO (hA w hw), hB⟩
  · exact Or.inr ⟨hA, fun w hw => hFO (hB w hw)⟩
  · exact absurd (hFO hy₁F) (c₁.elim (hA w₁) (hB w₁))

/-- The inversion of the ring that exchanges its two circles. -/
theorem pv_inv {s : ℝ} (w : ℂ) :
    ‖(Real.exp (-s) : ℂ) / w‖ = Real.exp (-s) / ‖w‖ ∧
      (Real.exp (-s) : ℂ) / ((Real.exp (-s) : ℂ) / w) = w := by
  have he : (Real.exp (-s) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
  exact ⟨by rw [norm_div, Complex.norm_of_nonneg (Real.exp_pos _).le], div_div_cancel₀ he⟩

/-- The inversion maps the ring into itself. -/
theorem pv_inv_ring {s : ℝ} {w : ℂ} (hw : w ∈ AnnularCut.ring s) :
    (Real.exp (-s) : ℂ) / w ∈ AnnularCut.ring s := by
  have he := Real.exp_pos (-s)
  have hn : 0 < ‖w‖ := he.trans hw.1
  show Real.exp (-s) < ‖(Real.exp (-s) : ℂ) / w‖ ∧ ‖(Real.exp (-s) : ℂ) / w‖ < 1
  rw [(pv_inv (s := s) w).1]
  exact ⟨(lt_div_iff₀ hn).2 (mul_lt_of_lt_one_right he hw.2), (div_lt_one hn).2 hw.1⟩

/-- The inversion is a conformal map of the ring onto itself. -/
theorem pv_inv_conf (s : ℝ) : QuantumZipper.K3.IsConformalOnto (fun w : ℂ => (Real.exp (-s) : ℂ) / w)
    (AnnularCut.ring s) (AnnularCut.ring s) := by
  have hne : ∀ w ∈ AnnularCut.ring s, w ≠ 0 := fun w hw h =>
    lt_asymm (Real.exp_pos (-s)) (by have := hw.1; rwa [h, norm_zero] at this)
  refine pv_conf_mk (pv_ring_open s) (fun w hw =>
    ((differentiableAt_const _).div differentiableAt_id (hne w hw)).differentiableWithinAt) ?_ ?_
  · intro a ha b hb h
    have h' : (Real.exp (-s) : ℂ) / a = (Real.exp (-s) : ℂ) / b := h
    rw [← (pv_inv (s := s) a).2, h', (pv_inv (s := s) b).2]
  · apply Subset.antisymm
    · rintro _ ⟨w, hw, rfl⟩; exact pv_inv_ring hw
    · intro w hw; exact ⟨_, pv_inv_ring hw, (pv_inv (s := s) w).2⟩

/-- The disk window of a marked cut is conformally a round annulus of the cut's modulus, with the
hole going to the inner circle and the unit circle to the outer circle. -/
theorem pv_Jmap (J : AnnularCut) (hJ : J.marked) :
    ∃ Φ : ℂ → ℂ, QuantumZipper.K3.IsConformalOnto Φ (diskWin J : Set ℂ) (AnnularCut.ring J.modulus) ∧
      (∀ x : ℂ, ‖x‖ < 1 → x ∉ (diskWin J : Set ℂ) → ∀ r > Real.exp (-J.modulus),
        ∀ᶠ z in 𝓝 x, z ∈ (diskWin J : Set ℂ) → ‖Φ z‖ < r) ∧
      (∀ x : ℂ, ‖x‖ = 1 → ∀ r < 1, ∀ᶠ z in 𝓝 x, z ∈ (diskWin J : Set ℂ) → r < ‖Φ z‖) := by
  obtain ⟨hmem, -, -, -⟩ := pvChart J hJ
  obtain ⟨⟨hp1, -, -, hext, -⟩, hFO, hFc, hs, hmap, -⟩ := hJ
  have hpole : pole ∉ J.outer.region := fun h =>
    connectedComponentIn_subset _ _ h (Or.inl ⟨1, unitInterval.one_mem, hp1⟩)
  have hRO : J.region ⊆ J.outer.region := sdiff_subset
  have hpR : pole ∉ J.region := fun h => hpole (hRO h)
  have hDo : IsOpen D := Metric.isOpen_ball
  have hcl1 : closure D = closedBall (0:ℂ) 1 := closure_ball (0:ℂ) one_ne_zero
  obtain ⟨hχ, hvχ⟩ := pv_lc (A := D) hDo hext.1 hpole
  obtain ⟨hm, hvm⟩ := pv_lc (pv_ring_open J.modulus) hmap.1 hpR
  have hUD : ∀ z ∈ (diskWin J : Set ℂ), z ∈ D := fun z hz => ((hmem z).1 hz).1
  have hψ : QuantumZipper.K3.IsConformalOnto (localCoord J.outer.diskChart) (diskWin J : Set ℂ)
      (pt ⁻¹' J.region) := by
    refine pv_conf_mk (diskWin J).isOpen (hχ.diffOn.mono hUD) (hχ.injOn.mono hUD) ?_
    apply Subset.antisymm
    · rintro _ ⟨z, hz, rfl⟩
      rw [mem_preimage, hvχ z (hUD z hz)]; exact ((hmem z).1 hz).2
    · intro v hv
      rw [mem_preimage] at hv
      have hv' : v ∈ localCoord J.outer.diskChart '' D := by
        rw [hχ.image_eq]; exact hRO hv
      obtain ⟨z, hz, rfl⟩ := hv'
      refine ⟨z, (hmem z).2 ⟨hz, ?_⟩, rfl⟩
      rw [← hvχ z hz]; exact hv
  obtain ⟨Φ₀, hΦ₀, hid⟩ : ∃ Φ₀ : ℂ → ℂ, QuantumZipper.K3.IsConformalOnto Φ₀ (diskWin J : Set ℂ)
      (AnnularCut.ring J.modulus) ∧
      ∀ z ∈ (diskWin J : Set ℂ), J.map (pt (Φ₀ z)) = J.outer.diskChart (pt z) := by
    have hc := pv_conf_comp (QuantumZipper.K3.isConformalOnto_symm hm) hψ
    refine ⟨_, hc, fun z hz => ?_⟩
    have hr : ((QuantumZipper.CA.univalentOPH hm.isOpen hm.diffOn hm.injOn).symm ∘
        localCoord J.outer.diskChart) z ∈ AnnularCut.ring J.modulus := by
      have h0 := mem_image_of_mem ((QuantumZipper.CA.univalentOPH hm.isOpen hm.diffOn
        hm.injOn).symm ∘ localCoord J.outer.diskChart) hz
      rw [hc.image_eq] at h0
      exact h0
    rw [← hvm _ hr, ← hvχ z (hUD z hz)]
    congr 1
    exact QuantumZipper.CA.univalentOPH_apply_symm_apply hm.isOpen hm.diffOn hm.injOn
      (by rw [hm.image_eq, ← hψ.image_eq]; exact mem_image_of_mem _ hz)
  have hΦr : ∀ z ∈ (diskWin J : Set ℂ), Φ₀ z ∈ AnnularCut.ring J.modulus :=
    fun z hz => by rw [← hΦ₀.image_eq]; exact mem_image_of_mem _ hz
  have hc : ContinuousOn (fun z => J.outer.diskChart (pt z)) (closedBall 0 1) := by
    refine hext.2.comp OnePoint.continuous_coe.continuousOn fun z hz => ?_
    have h := image_closure_subset_closure_image (s := D) OnePoint.continuous_coe
      ⟨z, (show z ∈ closure D by rw [hcl1]; exact hz), rfl⟩
    exact h
  have hcD : ∀ z ∈ D, J.outer.diskChart (pt z) ∈ J.outer.region :=
    fun z hz => hext.1.2.2.1.mapsTo ⟨z, hz, rfl⟩
  have hc1 : ∀ x : ℂ, ‖x‖ = 1 → J.outer.diskChart (pt x) ∉ J.outer.region := fun x hx =>
    (pv_edge (A := D) (x := x) hDo hext hpole
      (by rw [hcl1]; exact mem_closedBall_zero_iff.2 hx.le)).2 fun h => (mem_ball_zero_iff.1 h).ne hx
  have hy : ∃ y ∈ closure J.region, y ∉ J.outer.region := by
    have h1 := (pv_edge (A := D) (x := 1) hDo hext hpole
      (by rw [hcl1]; exact mem_closedBall_zero_iff.2 (by simp))).1
    have h1O := hc1 1 (by simp)
    refine ⟨_, ?_, h1O⟩
    have h2 : closure J.outer.region ⊆ closure J.region ∪ J.fill := by
      calc closure J.outer.region ⊆ closure (J.region ∪ J.fill) := closure_mono (by
            intro y hy
            by_cases hF : y ∈ J.fill
            · exact Or.inr hF
            · exact Or.inl ⟨hy, hF⟩)
        _ = closure J.region ∪ J.fill := by rw [closure_union, hFc.isClosed.closure_eq]
    rcases h2 h1 with h | h
    · exact h
    · exact absurd (hFO h) h1O
  have hFn : J.fill.Nonempty :=
    ⟨J.stub.run 0, fun h => connectedComponentIn_subset _ _ h ⟨0, unitInterval.zero_mem, rfl⟩⟩
  have hor := pv_orient (O := J.outer.region) (F := J.fill) hs hext.1.2.1.2.isPreconnected
    hext.1.2.1.1 hFO hFc.isClosed hFn hmap hpole hy
  have hμK := pv_muK hs hmap
  have hBr : ∀ w ∈ AnnularCut.ring J.modulus, J.map (pt w) ∈ J.region :=
    fun w hw => hmap.1.2.2.1.mapsTo ⟨w, hw, rfl⟩
  rcases hor with ⟨hi, ho⟩ | ⟨hi, ho⟩
  · exact ⟨Φ₀, hΦ₀, pv_bd (U := (diskWin J : Set ℂ)) (c := fun z => J.outer.diskChart (pt z))
      (B := fun w => J.map (pt w)) hRO hmem hc hcD hc1 hμK hBr hi ho hΦr hid⟩
  · have he := Real.exp_pos (-J.modulus)
    have hB : ContinuousOn (fun w : ℂ => J.map (pt ((Real.exp (-J.modulus) : ℂ) / w)))
        {w : ℂ | Real.exp (-J.modulus) ≤ ‖w‖ ∧ ‖w‖ ≤ 1} := by
      refine hμK.comp (continuousOn_const.div continuousOn_id fun w hw h => ?_) fun w hw => ?_
      · have := hw.1
        rw [show w = 0 from h, norm_zero] at this
        exact absurd this (not_le.2 he)
      · have hn : 0 < ‖w‖ := he.trans_le hw.1
        show Real.exp (-J.modulus) ≤ ‖(Real.exp (-J.modulus) : ℂ) / w‖ ∧
          ‖(Real.exp (-J.modulus) : ℂ) / w‖ ≤ 1
        rw [(pv_inv (s := J.modulus) w).1]
        exact ⟨(le_div_iff₀ hn).2 (mul_le_of_le_one_right he.le hw.2), (div_le_one hn).2 hw.1⟩
    refine ⟨(fun w : ℂ => (Real.exp (-J.modulus) : ℂ) / w) ∘ Φ₀,
      pv_conf_comp (pv_inv_conf J.modulus) hΦ₀,
      pv_bd (U := (diskWin J : Set ℂ)) (c := fun z => J.outer.diskChart (pt z))
        (B := fun w : ℂ => J.map (pt ((Real.exp (-J.modulus) : ℂ) / w)))
        (Φ := (fun w : ℂ => (Real.exp (-J.modulus) : ℂ) / w) ∘ Φ₀) hRO hmem hc hcD hc1 hB
        (fun w hw => hBr _ (pv_inv_ring hw)) (fun w hw => ho _ ?_) (fun w hw => hi _ ?_)
        (fun z hz => pv_inv_ring (hΦr z hz)) fun z hz => ?_⟩
    · rw [(pv_inv (s := J.modulus) w).1, hw, div_self he.ne']
    · rw [(pv_inv (s := J.modulus) w).1, hw, div_one]
    · show J.map (pt ((Real.exp (-J.modulus) : ℂ) / ((Real.exp (-J.modulus) : ℂ) / Φ₀ z))) =
        J.outer.diskChart (pt z)
      rw [(pv_inv (s := J.modulus) (Φ₀ z)).2]; exact hid z hz

/-- The harmonic measure of the hole gives a vector orthogonal to the features, of squared norm `1/s`,
that corrects the truncated logarithm into the closure of the features. -/
theorem pv_Qex (J : AnnularCut) (hJ : J.marked) {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) (ht : testCircle J a) :
    ∃ Q : QuantumZipper.K3.GradSpace (diskWin J : Set ℂ), ‖Q‖ ^ 2 = 1 / J.modulus ∧
      (∀ g ∈ QuantumZipper.zeroSpace (diskWin J : Set ℂ),
        inner ℝ (QuantumZipper.K3.gradFeat (diskWin J : Set ℂ) g) Q = 0) ∧
      -QuantumZipper.K3.gradFeat (diskWin J : Set ℂ) (QuantumZipper.K3.truncLog 0 a) -
          Real.log a⁻¹ • Q ∈
        QuantumZipper.K3.gradClosure (diskWin J : Set ℂ) (QuantumZipper.zeroSpace (diskWin J : Set ℂ)) := by
  obtain ⟨Φ, hΦ, hin, hout⟩ := pv_Jmap J hJ
  obtain ⟨hgD, hgA⟩ := pv_geom J hJ ha ht
  exact pv_Qgen (diskWin J).isOpen (fun z hz => mem_ball_zero_iff.1 (hgD z hz)) ha
    (fun z hz hzU => hgA z (mem_ball_zero_iff.2 hz) hzU) hJ.2.2.2.1 hΦ hin hout

/-- The mollified circle tests pair with smooth functions like the circle average, uniformly against
the energy. -/
theorem pv_test_bound (J : AnnularCut) (hJ : J.marked) {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 1)
    (ht : testCircle J a) :
    ∀ η > 0, ∀ᶠ n in atTop, ∀ g ∈ QuantumZipper.zeroSpace (diskWin J : Set ℂ),
      |(∫ x, g x * circleTest (U := diskWin J) 0 a n x) - ∫ w, g w ∂QuantumZipper.circleUnif 0 a| ≤
        η * ‖QuantumZipper.K3.gradFeat (diskWin J : Set ℂ) g‖ := by
  intro η hη
  have hU := pvBounded J hJ
  obtain ⟨δ, hδ, hF⟩ := pv_feat_cont (U := (diskWin J : Set ℂ)) hU ha.1 η hη
  have hsph := pvSphere J hJ ha ht
  filter_upwards [pvScaleLim.eventually (Iio_mem_nhds hδ), pvCircleApply (diskWin J) ha.1 hsph]
    with n hn happ g hg
  have ht0 : (0:ℝ) < ((n:ℝ)+1)⁻¹ := by positivity
  set t : ℝ := ((n:ℝ)+1)⁻¹ with htdef
  have hV := QuantumZipper.K3.isDNSpace_zeroSpace (diskWin J : Set ℂ)
  have hg1 : ContDiff ℝ 1 g := hV.smooth g hg
  have hgc : Continuous g := hg1.continuous
  have hgm : Measurable g := hgc.measurable
  obtain ⟨C, hC⟩ := hg.2.1.exists_bound_of_continuous hgc
  have hcirc : ∀ c : ℂ, ∫ v, g (c + a • v) ∂QuantumZipper.circleUnif 0 1 =
      ∫ w, g w ∂QuantumZipper.circleUnif c a := by
    intro c
    rw [← circle_map c a,
      integral_map (φ := fun v : ℂ => c + a • v) (by fun_prop) hgm.aestronglyMeasurable]
  have hint : Integrable (fun p : ℂ × ℂ => g (0 + t • p.1 + a • p.2)) base :=
    Integrable.of_bound (hgc.comp (by fun_prop)).aestronglyMeasurable C (ae_of_all _ fun p => hC _)
  have hint0 : Integrable (fun p : ℂ × ℂ => g (0 + a • p.2)) base :=
    Integrable.of_bound (hgc.comp (by fun_prop)).aestronglyMeasurable C (ae_of_all _ fun p => hC _)
  have h1 : (∫ x, g x * circleTest (U := diskWin J) 0 a n x) =
      ∫ p, g (0 + t • p.1 + a • p.2) ∂base := by
    rw [← integral_kernel_mul ht0 0 a hgm]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    simp only
    rw [happ w, mul_comm]
  have h2 : ∫ w, g w ∂QuantumZipper.circleUnif 0 a = ∫ p, g (0 + a • p.2) ∂base := by
    rw [base_eq, integral_fun_snd (fun v : ℂ => g (0 + a • v)), probReal_univ, one_smul, hcirc 0]
  have hintd : Integrable (fun p : ℂ × ℂ => g (0 + t • p.1 + a • p.2) - g (0 + a • p.2)) base :=
    hint.sub hint0
  rw [base_eq] at hintd
  have hbd : ∀ᵐ u ∂IGBlueprint.Lib.N76_1Fin.beta,
      ‖∫ v, (g (0 + t • u + a • v) - g (0 + a • v)) ∂QuantumZipper.circleUnif 0 1‖ ≤
        η * ‖QuantumZipper.K3.gradFeat (diskWin J : Set ℂ) g‖ := by
    filter_upwards [IGBlueprint.Lib.N76_1BumpScale.unit_bump_ae] with u hu
    have i1 : Integrable (fun v : ℂ => g (0 + t • u + a • v)) (QuantumZipper.circleUnif 0 1) :=
      Integrable.of_bound (hgc.comp (by fun_prop)).aestronglyMeasurable C (ae_of_all _ fun p => hC _)
    have i2 : Integrable (fun v : ℂ => g (0 + a • v)) (QuantumZipper.circleUnif 0 1) :=
      Integrable.of_bound (hgc.comp (by fun_prop)).aestronglyMeasurable C (ae_of_all _ fun p => hC _)
    have e : ∫ v, (g (0 + t • u + a • v) - g (0 + a • v)) ∂QuantumZipper.circleUnif 0 1 =
        inner ℝ (QuantumZipper.K3.gradFeat (diskWin J : Set ℂ) g)
          (QuantumZipper.K3.gradFeat (diskWin J : Set ℂ) (QuantumZipper.K3.truncLog 0 a) -
            QuantumZipper.K3.gradFeat (diskWin J : Set ℂ) (QuantumZipper.K3.truncLog (0 + t • u) a)) := by
      rw [integral_sub i1 i2, hcirc, hcirc, inner_sub_right,
        pv_trunc_pair (U := (diskWin J : Set ℂ)) hU ha.1 hg,
        pv_trunc_pair (U := (diskWin J : Set ℂ)) hU ha.1 hg]
      ring
    rw [e, Real.norm_eq_abs]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [norm_sub_rev]
    refine hF _ ?_
    rw [zero_add, norm_smul, Real.norm_of_nonneg ht0.le]
    calc t * ‖u‖ ≤ t * 1 := mul_le_mul_of_nonneg_left hu ht0.le
      _ = t := mul_one t
      _ < δ := hn
  rw [h1, h2, ← integral_sub hint hint0, base_eq, integral_prod _ hintd, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const hbd).trans (le_of_eq ?_)
  rw [probReal_univ, mul_one]

/-- The two vectors of the variance computation. -/
theorem pv_vectors (J : AnnularCut) (hJ : J.marked) {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 1)
    (ht : testCircle J a) :
    ∃ F Q : QuantumZipper.K3.GradSpace (diskWin J : Set ℂ),
      ‖F‖ ^ 2 = Real.log a⁻¹ ∧ ‖Q‖ ^ 2 = 1 / J.modulus ∧
      (∀ g ∈ QuantumZipper.zeroSpace (diskWin J : Set ℂ),
        inner ℝ (QuantumZipper.K3.gradFeat (diskWin J : Set ℂ) g) Q = 0) ∧
      F - Real.log a⁻¹ • Q ∈
        QuantumZipper.K3.gradClosure (diskWin J : Set ℂ) (QuantumZipper.zeroSpace (diskWin J : Set ℂ)) ∧
      ∀ g ∈ QuantumZipper.zeroSpace (diskWin J : Set ℂ),
        inner ℝ (QuantumZipper.K3.gradFeat (diskWin J : Set ℂ) g) F =
          ∫ w, g w ∂QuantumZipper.circleUnif 0 a := by
  obtain ⟨Q, hQn, hQ, hP⟩ := pv_Qex J hJ ha ht
  refine ⟨-QuantumZipper.K3.gradFeat (diskWin J : Set ℂ) (QuantumZipper.K3.truncLog 0 a), Q,
    ?_, hQn, hQ, hP, fun g hg => ?_⟩
  · rw [norm_neg]; exact pv_trunc_norm J hJ ha ht
  · rw [inner_neg_right, pv_trunc_pair (U := (diskWin J : Set ℂ)) (c := 0) (pvBounded J hJ) ha.1 hg,
      neg_neg]

/-- The variance piece for one cut and one radius. -/
theorem pv_main (J : AnnularCut) (hJ : J.marked) {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 1)
    (ht : testCircle J a) :
    Tendsto (fun n => zeroGFFTestCov (diskWin J) (circleTest (U := diskWin J) 0 a n)
        (circleTest (U := diskWin J) 0 a n)) atTop
      (𝓝 (Real.log a⁻¹ - (Real.log a⁻¹)^2 / J.modulus)) := by
  have hadm := pvAdm J hJ
  have hsph := pvSphere J hJ ha ht
  have hne : (points (diskWin J)).Nonempty :=
    ⟨(a:ℂ), hsph (by rw [mem_sphere_zero_iff_norm, Complex.norm_real, Real.norm_of_nonneg ha.1.le])⟩
  have hpos := QuantumZipper.K3.exists_pos_energy_zeroSpace_m7d (diskWin J).isOpen hne
  obtain ⟨F, Q, hF, hQn, hQ, hP, hpair⟩ := pv_vectors J hJ ha ht
  have hV := QuantumZipper.K3.isDNSpace_zeroSpace (diskWin J : Set ℂ)
  have key := pv_hilbert (Submodule.span ℝ (QuantumZipper.K3.gradFeat (diskWin J : Set ℂ) ''
      QuantumZipper.zeroSpace (diskWin J : Set ℂ)))
    (fun n => zbRiesz (diskWin J) (circleTest (U := diskWin J) 0 a n)) F Q (Real.log a⁻¹) J.modulus
    (fun n => zbRiesz_mem _) ?_ hP hF hQn ?_
  · refine (tendsto_congr (fun n => ?_)).2 key
    rw [LQGMetric.zeroGFFTestCov_eq_inner hadm, real_inner_self_eq_norm_sq]
  · intro x hx
    obtain ⟨g, hg, rfl⟩ := QuantumZipper.K3.mem_image_of_mem_span hV hx
    exact hQ g hg
  · intro η hη
    filter_upwards [pv_test_bound J hJ ha ht η hη] with n hn x hx
    obtain ⟨g, hg, rfl⟩ := QuantumZipper.K3.mem_image_of_mem_span hV hx
    rw [inner_zbRiesz_gradFeat hadm hpos _ hg, real_inner_comm (QuantumZipper.K3.gradFeat _ g) F,
      hpair g hg]
    exact hn g hg

/-! The piece (ig-general, 23 December 2026). Replace the last sorry; not a word of the statement changes. -/

theorem pieceVar : PieceVar := by
  intro J hJ a ha ht
  exact pv_main J hJ ha ht

end IGBlueprint.Root802

#print axioms IGBlueprint.Root802.pieceVar
