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

/-- Piece: on a circle inside a bounded window (its disk need not be inside) the mollified pairings of
the zero boundary field converge. -/
def PieceConv : Prop :=
  ∀ U : Window, Bornology.IsBounded (points U) → ∀ r : ℝ, 0 < r → sphere (0:ℂ) r ⊆ points U →
    ∀ᵐ h ∂gffLaw U 0, ∃ v, Tendsto (fun n => h (circleTest (U := U) 0 r n)) atTop (𝓝 v)

/-! ### Geometry of a marked cut -/

theorem chart (J : AnnularCut) (hJ : J.marked) :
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

theorem bounded_diskWin (J : AnnularCut) (hJ : J.marked) : Bornology.IsBounded (points (diskWin J)) :=
  (Metric.isBounded_ball (x := (0:ℂ)) (r := 1)).subset fun z hz => ((chart J hJ).1 z |>.1 hz).1

theorem sphere_sub (J : AnnularCut) (hJ : J.marked) {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 1)
    (ht : testCircle J a) : sphere (0:ℂ) a ⊆ points (diskWin J) := by
  intro z hz
  have hn : ‖z‖ = a := by simpa using hz
  have hzD : z ∈ D := by
    show z ∈ Metric.ball (0:ℂ) 1
    simpa [hn] using ha.2
  obtain ⟨hmem, hinj, -, -⟩ := chart J hJ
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

theorem adm_diskWin (J : AnnularCut) (hJ : J.marked) : ZBAdmissible (diskWin J) :=
  zbAdmissible_of_isBounded (bounded_diskWin J hJ)

theorem adm_window (J : AnnularCut) (hJ : J.marked) : ZBAdmissible J.window :=
  zbAdmissible_of_conf (GM24.isConformalBijection_invFunOn (chart J hJ).2.2.1) (adm_diskWin J hJ)

theorem region_sub {I J : AnnularCut} (ho : J.outer = I.outer) (hpre : I.stub.StrictPrefix J.stub) :
    J.region ⊆ I.region := by
  have htr : I.stub.trace ⊆ J.stub.trace := IGBlueprint.Lib.N36_3.trace_prefix_subset hpre.1
  have : I.fill ⊆ J.fill :=
    compl_subset_compl.2 (connectedComponentIn_mono _ (compl_subset_compl.2 htr))
  show J.outer.region \ J.fill ⊆ I.outer.region \ I.fill
  rw [ho]
  exact sdiff_subset_sdiff_right this

/-! ### The circle tests around a hole -/

theorem scale_lim : Tendsto (fun n : ℕ => ((n:ℝ)+1)⁻¹) atTop (𝓝 0) := by
  simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)

theorem annulus_near (V : Window) {a : ℝ} (ha : 0 < a) (h : sphere (0:ℂ) a ⊆ points V) :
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

theorem kernel_zero {ε a : ℝ} (hε : 0 < ε) (ha : 0 < a) {w : ℂ} (h : ε < |‖w‖ - a|) :
    circleKernel ε (0, a) w = 0 := by
  unfold circleKernel
  rw [Real.circleAverage_congr_sphere (f₂ := fun _ => (0:ℝ))]
  · exact Real.circleAverage_const _ _ _
  · intro v hv
    have hv' : ‖v‖ = a := by simpa [abs_of_pos ha] using hv
    refine scaledBump_zero hε (h.trans_le ?_)
    rw [← hv']; exact abs_norm_sub_norm_le w v

theorem circle_apply (V : Window) {a : ℝ} (ha : 0 < a) (h : sphere (0:ℂ) a ⊆ points V) :
    ∀ᶠ n : ℕ in atTop, ∀ w, (circleTest (U := V) 0 a n) w = circleKernel ((n:ℝ)+1)⁻¹ (0, a) w := by
  obtain ⟨δ, hδ, -, hK⟩ := annulus_near V ha h
  filter_upwards [scale_lim.eventually (Iic_mem_nhds hδ)] with n hn w
  have ht : (0:ℝ) < ((n:ℝ)+1)⁻¹ := by positivity
  have hs : tsupport (circleKernel ((n:ℝ)+1)⁻¹ (0, a)) ⊆ points V := by
    refine Subset.trans (closure_minimal (t := {w : ℂ | |‖w‖ - a| ≤ δ}) (fun w hw => ?_)
      (isClosed_le (by fun_prop) continuous_const)) hK
    by_contra hc
    exact hw (kernel_zero ht ha (lt_of_le_of_lt hn (not_le.1 hc)))
  exact Classical.epsilon_spec (show ∃ f : Test V, ∀ w, f w = circleKernel ((n:ℝ)+1)⁻¹ (0, a) w from
    ⟨⟨circleKernel _ (0, a), circleKernel_smooth ht _, circleKernel_compact ht _, hs⟩, fun _ => rfl⟩) w

/-- The mollified circle test integrates a function continuous near the circle to its circle average. -/
theorem tendsto_average' (V : Window) {a : ℝ} (ha : 0 < a) (h : sphere (0:ℂ) a ⊆ points V)
    (b : ℂ → ℝ) (hb : ContinuousOn b (points V)) :
    Tendsto (fun n => ∫ w, b w * circleTest (U := V) 0 a n w) atTop
      (𝓝 (Real.circleAverage b 0 a)) := by
  obtain ⟨δ, hδ, hδa, hsub⟩ := annulus_near V ha h
  let g : ℂ → ℝ := (points V).piecewise b fun _ => 0
  have hg : Measurable g := ContinuousOn.measurable_piecewise hb continuousOn_const
    V.isOpen.measurableSet
  have hge : ∀ w ∈ points V, g w = b w := fun w hw => piecewise_eq_of_mem _ _ _ hw
  have hae : ∀ᵐ p ∂base, ‖p.1‖ ≤ 1 ∧ ‖p.2‖ = 1 := by
    rw [base_eq]
    exact (Measure.quasiMeasurePreserving_fst.ae IGBlueprint.Lib.N76_1BumpScale.unit_bump_ae).and
      (Measure.quasiMeasurePreserving_snd.ae ae_unit_circle)
  let K : Set ℂ := {w : ℂ | |‖w‖ - a| ≤ δ}
  have hK : IsCompact K := by
    refine (isCompact_closedBall (0:ℂ) (a+δ)).of_isClosed_subset
      (isClosed_le (by fun_prop) continuous_const) fun w hw => ?_
    have := (abs_le.1 (show |‖w‖ - a| ≤ δ from hw)).2
    rw [mem_closedBall_zero_iff]; linarith
  have hnv : ∀ v : ℂ, ‖v‖ = 1 → ‖(0:ℂ) + a • v‖ = a := fun v hv => by
    rw [zero_add, norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_pos ha]
  have h0m : ∀ v : ℂ, ‖v‖ = 1 → (0:ℂ) + a • v ∈ K := fun v hv => by
    show |‖(0:ℂ) + a • v‖ - a| ≤ δ
    rw [hnv v hv, sub_self, abs_zero]; exact hδ.le
  have hshift : ∀ t : ℝ, 0 < t → ∀ u v : ℂ, ‖u‖ ≤ 1 → ‖v‖ = 1 →
      |‖(0:ℂ) + t • u + a • v‖ - a| ≤ t := by
    intro t ht u v hu hv
    have h1 := abs_norm_sub_norm_le ((0:ℂ) + t • u + a • v) ((0:ℂ) + a • v)
    rw [hnv v hv] at h1
    refine h1.trans ?_
    rw [show (0:ℂ) + t • u + a • v - ((0:ℂ) + a • v) = t • u by abel, norm_smul, Real.norm_eq_abs,
      abs_of_pos ht]
    exact mul_le_of_le_one_right ht.le hu
  have h0 : Real.circleAverage b 0 a = ∫ p, g (0 + a • p.2) ∂base := by
    rw [base_eq, integral_fun_snd (fun v : ℂ => g (0 + a • v)), probReal_univ, one_smul,
      ← integral_map (φ := fun v : ℂ => (0:ℂ) + a • v) (by fun_prop) hg.aestronglyMeasurable,
      IGBlueprint.Lib.N76_1SourceMixture.circle_map, CoordReg.integral_circleUnif_eq_circleAverage hg]
    refine Real.circleAverage_congr_sphere fun w hw => (hge w (h ?_)).symm
    rwa [abs_of_pos ha] at hw
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hb.mono hsub)
  have hint : ∀ t : ℝ, 0 < t → t ≤ δ →
      Integrable (fun p : ℂ × ℂ => g (0 + t • p.1 + a • p.2)) base := fun t ht htr => by
    refine Integrable.of_bound (hg.comp (by fun_prop)).aestronglyMeasurable C ?_
    filter_upwards [hae] with p hp
    have h1 : (0:ℂ) + t • p.1 + a • p.2 ∈ K := (hshift t ht _ _ hp.1 hp.2).trans htr
    rw [hge _ (hsub h1)]
    exact hC _ h1
  have hint0 : Integrable (fun p : ℂ × ℂ => g (0 + a • p.2)) base := by
    refine Integrable.of_bound (hg.comp (by fun_prop)).aestronglyMeasurable C ?_
    filter_upwards [hae] with p hp
    rw [hge _ (hsub (h0m _ hp.2))]
    exact hC _ (h0m _ hp.2)
  rw [h0, Metric.tendsto_atTop']
  intro ε hε
  obtain ⟨η, hη, hu⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous (hb.mono hsub)) (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((scale_lim.eventually (Iio_mem_nhds (lt_min hη hδ))).and
    (circle_apply V ha h))
  refine ⟨N, fun n hn => ?_⟩
  have ht : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
  obtain ⟨hn', happ⟩ := hN n hn.le
  have h1 : ((n : ℝ) + 1)⁻¹ < η := hn'.trans_le (min_le_left _ _)
  have h2 : ((n : ℝ) + 1)⁻¹ ≤ δ := (hn'.trans_le (min_le_right _ _)).le
  have h3 : ∫ w, b w * circleTest (U := V) 0 a n w =
      ∫ p, g (0 + ((n : ℝ) + 1)⁻¹ • p.1 + a • p.2) ∂base := by
    rw [← integral_kernel_mul ht 0 a hg]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    simp only
    rw [happ w, mul_comm]
    by_cases hw : w ∈ points V
    · rw [hge w hw]
    · have h4 : circleKernel ((n : ℝ) + 1)⁻¹ (0, a) w = 0 :=
        kernel_zero ht ha (lt_of_not_ge fun hle => hw (hsub (show w ∈ K from hle.trans h2)))
      rw [h4, zero_mul, zero_mul]
  rw [h3, dist_eq_norm, ← integral_sub (hint _ ht h2) hint0]
  refine lt_of_le_of_lt (norm_integral_le_of_norm_le_const (C := ε / 2) ?_) (by simp; linarith)
  filter_upwards [hae] with p hp
  have m1 : (0:ℂ) + ((n : ℝ) + 1)⁻¹ • p.1 + a • p.2 ∈ K := (hshift _ ht _ _ hp.1 hp.2).trans h2
  have m2 := h0m _ hp.2
  rw [hge _ (hsub m1), hge _ (hsub m2), ← dist_eq_norm]
  refine (hu _ m1 _ m2 ?_).le
  rw [dist_eq_norm, show (0:ℂ) + ((n : ℝ) + 1)⁻¹ • p.1 + a • p.2 - (0 + a • p.2) =
    ((n : ℝ) + 1)⁻¹ • p.1 by abel, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
  exact lt_of_le_of_lt (mul_le_of_le_one_right ht.le hp.1) h1

/-! ### The statistic as a pairing of the field -/

theorem field_pair (p : PairParameters) (J : AnnularCut) (hJ : J.marked) (h : Fld J.window)
    (χ : Test (diskWin J)) : J.diskField p h χ = h (confPushTest (chart J hJ).2.2.1 χ) := by
  have hF := (chart J hJ).2.2.1
  obtain ⟨P, p1, -, p3⟩ := IGBlueprint.Lib.N21_2Fin.pullAdd_formula_with_testValues
    (U := J.window) (V := diskWin J) (f := localCoord J.outer.diskChart) hF.1 hF.2.injOn hF.2.mapsTo
  show pullAdd (diskWin J) (localCoord J.outer.diskChart) (fun _ => 0) h χ = _
  rw [p3 (fun _ => 0) continuousOn_const h χ]
  simp only [zero_mul, integral_zero, add_zero]
  congr 1
  ext y
  have himg : localCoord J.outer.diskChart '' points (diskWin J) = points J.window := hF.2.image_eq
  rw [p1, himg]
  rfl

theorem fixed_eq (p : PairParameters) (J : AnnularCut) (hJ : J.marked) (a : ℝ) (h : Fld J.window) :
    fixedCircle p J a h = limUnder atTop (fun n => h (confPushTest (chart J hJ).2.2.1
      (circleTest (U := diskWin J) 0 a n))) - J.outer.diskMean p 0 := by
  have : (fun n => J.diskField p h (circleTest (U := diskWin J) 0 a n)) =
      fun n => h (confPushTest (chart J hJ).2.2.1 (circleTest (U := diskWin J) 0 a n)) :=
    funext fun n => field_pair p J hJ h _
  show limUnder atTop (fun n => J.diskField p h (circleTest (U := diskWin J) 0 a n)) - _ = _
  rw [this]

theorem meas_fixed (p : PairParameters) (J : AnnularCut) (hJ : J.marked) (a : ℝ) :
    Measurable (fixedCircle p J a) := by
  rw [show fixedCircle p J a = _ from funext (fixed_eq p J hJ a)]
  exact (StronglyMeasurable.limUnder fun n =>
    (measurable_distOn_apply _).stronglyMeasurable).measurable.sub_const _

/-- Cutting more out of the window does not change the statistic of a circle that stays outside. -/
theorem fixed_restrict (p : PairParameters) {I J : AnnularCut} (hI : I.marked) (hJ : J.marked)
    (ho : J.outer = I.outer) (hreg : J.region ⊆ I.region) {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 1)
    (htI : testCircle I a) (htJ : testCircle J a) (h : Fld I.window) :
    fixedCircle p I a h = fixedCircle p J a (restrictField J.window h) := by
  have hFI := (chart I hI).2.2.1
  have hFJ := (chart J hJ).2.2.1
  have hV : diskWin J ≤ diskWin I := fun z hz => by
    have h1 := (chart J hJ).1 z |>.1 hz
    rw [ho] at h1
    exact (chart I hI).1 z |>.2 ⟨h1.1, hreg h1.2⟩
  have hW : J.window ≤ I.window := interior_mono (preimage_mono hreg)
  have hF : localCoord J.outer.diskChart = localCoord I.outer.diskChart := by rw [ho]
  have hev : (fun n => h (confPushTest hFI (circleTest (U := diskWin I) 0 a n))) =ᶠ[atTop]
      fun n => restrictField J.window h (confPushTest hFJ (circleTest (U := diskWin J) 0 a n)) := by
    filter_upwards [circle_apply (diskWin I) ha.1 (sphere_sub I hI ha htI),
      circle_apply (diskWin J) ha.1 (sphere_sub J hJ ha htJ)] with n hnI hnJ
    rw [IGBlueprint.Lib.N4_7.restrictField_apply hW]
    congr 1
    ext y
    rw [IGBlueprint.Lib.N4_7.asTest_apply hW]
    show (points I.window).indicator (fun y =>
          ‖deriv (Function.invFunOn (localCoord I.outer.diskChart) (points (diskWin I))) y‖ ^ 2 *
          circleTest (U := diskWin I) 0 a n
            (Function.invFunOn (localCoord I.outer.diskChart) (points (diskWin I)) y)) y =
      (points J.window).indicator (fun y =>
          ‖deriv (Function.invFunOn (localCoord J.outer.diskChart) (points (diskWin J))) y‖ ^ 2 *
          circleTest (U := diskWin J) 0 a n
            (Function.invFunOn (localCoord J.outer.diskChart) (points (diskWin J)) y)) y
    rw [hF]
    set F := localCoord I.outer.diskChart with hFdef
    have hbI : BijOn F (points (diskWin I)) (points I.window) := hFI.2
    have hbJ : BijOn F (points (diskWin J)) (points J.window) := hF ▸ hFJ.2
    have hsame : ∀ y ∈ points J.window, Function.invFunOn F (points (diskWin I)) y =
        Function.invFunOn F (points (diskWin J)) y := by
      intro y hy
      have h1 := hbJ.surjOn.mapsTo_invFunOn hy
      have h2 := hbJ.surjOn.rightInvOn_invFunOn hy
      have := hbI.injOn.leftInvOn_invFunOn (hV h1)
      rwa [h2] at this
    by_cases hy : y ∈ points J.window
    · have hyI : y ∈ points I.window := hW hy
      have hd : deriv (Function.invFunOn F (points (diskWin I))) y =
          deriv (Function.invFunOn F (points (diskWin J))) y :=
        Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_of_mem (J.window.isOpen.mem_nhds hy) hsame)
      rw [indicator_of_mem hy, indicator_of_mem hyI, hd, hsame y hy, hnI, hnJ]
    · rw [indicator_of_notMem hy]
      by_cases hyI : y ∈ points I.window
      · rw [indicator_of_mem hyI]
        have h0 : circleTest (U := diskWin I) 0 a n
            (Function.invFunOn F (points (diskWin I)) y) = 0 := by
          by_contra hc
          rw [hnI, ← hnJ] at hc
          have hz := (circleTest (U := diskWin J) 0 a n).tsupport_subset (subset_tsupport _ hc)
          have := hbJ.mapsTo hz
          rw [hbI.surjOn.rightInvOn_invFunOn hyI] at this
          exact hy this
        rw [h0, mul_zero]
      · rw [indicator_of_notMem hyI]
  rw [fixed_eq p I hI, fixed_eq p J hJ]
  refine congrArg₂ (fun x y : ℝ => x - y) ?_ (by rw [ho])
  unfold limUnder
  rw [Filter.map_congr hev]

/-! ### The law of the statistic -/

theorem integral_cis {m v : ℝ} (hv : 0 ≤ v) (t : ℝ) :
    ∫ x, cis (t * x) ∂gaussianReal m v.toNNReal =
      Complex.exp (t * m * Complex.I - v * t^2 / 2) := by
  have h := charFun_gaussianReal (μ := m) (v := v.toNNReal) t
  rw [charFun_apply_real] at h
  rw [show (∫ x, cis (t * x) ∂gaussianReal m v.toNNReal) =
      ∫ x, Complex.exp (t * x * Complex.I) ∂gaussianReal m v.toNNReal from
    integral_congr_ae (ae_of_all _ fun x => by simp only [cis, Complex.ofReal_mul]), h,
    Real.coe_toNNReal v hv]

theorem fixed_law (hConv : PieceConv) (hMean : PieceMean) (hVar : PieceVar) (p : PairParameters)
    (hp : p.good) (J : AnnularCut) (hJ : J.marked) (hm : J.outer.matched p) {a : ℝ}
    (ha : a ∈ Ioo (0:ℝ) 1) (ht : testCircle J a) :
    IsProbabilityMeasure (J.gaussian p) ∧
      (J.gaussian p).map (fixedCircle p J a) = gaussianReal (Real.log a⁻¹ * J.slope p)
        (Real.log a⁻¹ - (Real.log a⁻¹)^2 / J.modulus).toNNReal ∧
      0 ≤ Real.log a⁻¹ - (Real.log a⁻¹)^2 / J.modulus := by
  have hF := (chart J hJ).2.2.1
  obtain ⟨hcont, havg⟩ := hMean p hp J hJ hm a ha ht
  set m := J.physicalMean p with hmdef
  have hmloc : LocallyIntegrableOn m (points J.window) := by
    refine ContinuousOn.locallyIntegrableOn ?_ J.window.isOpen.measurableSet
    have hG := GM24.isConformalBijection_invFunOn hF
    have : EqOn (fun w => m (localCoord J.outer.diskChart
        (Function.invFunOn (localCoord J.outer.diskChart) (points (diskWin J)) w))) m
        (points J.window) := fun w hw => congrArg m (hF.2.surjOn.rightInvOn_invFunOn hw)
    exact (hcont.comp hG.1.continuousOn hG.2.mapsTo).congr this.symm
  have hadmW := adm_window J hJ
  have hadmV := adm_diskWin J hJ
  have hP : IsProbabilityMeasure (J.gaussian p) :=
    (IGBlueprint.Lib.N25_2.gff_gffLaw hadmW hmloc).1
  have hzb := IGBlueprint.Lib.N25_2.isZeroBoundaryGFF_gffLaw hadmW hmloc
  change IsZeroBoundaryGFF J.window (fun T => T - regular J.window m) (J.gaussian p) at hzb
  set μ := J.gaussian p with hμ
  have hpull := isZeroBoundaryGFF_distPullback hF hzb
  have hlaw : μ.map (fun ω => distPullback hF (ω - regular J.window m)) = gffLaw (diskWin J) 0 :=
    IGBlueprint.Lib.N25_2.map_eq_gffLaw_zero hadmV hpull
  have hconv := hConv (diskWin J) (bounded_diskWin J hJ) a ha.1 (sphere_sub J hJ ha ht)
  rw [← hlaw] at hconv
  have hconv' := ae_of_ae_map hpull.measurable.aemeasurable hconv
  set ct := fun n => circleTest (U := diskWin J) 0 a n with hct
  set ψ := fun n => confPushTest hF (ct n) with hψ
  set mn := fun n => ∫ w, m (localCoord J.outer.diskChart w) * ct n w with hmn
  set vn := fun n => zeroGFFTestCov J.window (ψ n) (ψ n) with hvn
  set Y := fun (n : ℕ) (h : Fld J.window) => (h - regular J.window m) (ψ n) with hY
  have hXY : ∀ n h, h (ψ n) = Y n h + mn n := by
    intro n h
    show h (ψ n) = h (ψ n) - regular J.window m (ψ n) + mn n
    rw [IGBlueprint.Lib.N25_2.regular_apply hmloc, integral_mul_confPushTest hF (ct n) m]
    ring
  have hYm : ∀ n, Measurable (Y n) := fun n => (measurable_distOn_apply (ψ n)).comp hzb.measurable
  have hmnlim : Tendsto mn atTop (𝓝 (J.outer.diskMean p 0 + Real.log a⁻¹ * J.slope p)) :=
    havg ▸ tendsto_average' (diskWin J) ha.1 (sphere_sub J hJ ha ht) _ hcont
  have hvnlim : Tendsto vn atTop (𝓝 (Real.log a⁻¹ - (Real.log a⁻¹)^2 / J.modulus)) := by
    refine (hVar J hJ a ha ht).congr fun n => ?_
    exact (zeroGFFTestCov_conformal hF (ct n) (ct n)).symm
  have hYlaw : ∀ n, μ.map (Y n) = gaussianReal 0 (vn n).toNNReal ∧ 0 ≤ vn n := by
    intro n
    have hg := (hzb.process.gaussian.hasGaussianLaw_eval (ψ n)).map_eq_gaussianReal
    have h0 : ∫ h, Y n h ∂μ = 0 := hzb.process.centered (ψ n)
    have h1 : Var[Y n; μ] = vn n := by
      rw [← covariance_self (hYm n).aemeasurable]
      exact hzb.process.covariance_eq (ψ n) (ψ n)
    refine ⟨?_, h1 ▸ variance_nonneg _ _⟩
    change μ.map (Y n) = gaussianReal (∫ h, Y n h ∂μ) (Var[Y n; μ]).toNNReal at hg
    rw [hg, h0, h1]
  have hv0 : 0 ≤ Real.log a⁻¹ - (Real.log a⁻¹)^2 / J.modulus :=
    ge_of_tendsto' hvnlim fun n => (hYlaw n).2
  refine ⟨hP, ?_, hv0⟩
  set c := J.outer.diskMean p 0 with hc
  have hZm : Measurable (fixedCircle p J a) := meas_fixed p J hJ a
  have hZlim : ∀ᵐ h ∂μ, Tendsto (fun n => h (ψ n) - c) atTop (𝓝 (fixedCircle p J a h)) := by
    filter_upwards [hconv'] with h hh
    obtain ⟨v, hv⟩ := hh
    have hv' : Tendsto (fun n => Y n h) atTop (𝓝 v) := hv
    have hX : Tendsto (fun n => h (ψ n)) atTop
        (𝓝 (v + (c + Real.log a⁻¹ * J.slope p))) :=
      (hv'.add hmnlim).congr fun n => (hXY n h).symm
    have hZ : fixedCircle p J a h = v + (c + Real.log a⁻¹ * J.slope p) - c := by
      rw [fixed_eq p J hJ a h]
      exact congrArg (· - c) hX.limUnder_eq
    rw [hZ]
    exact hX.sub_const c
  haveI : IsProbabilityMeasure (μ.map (fixedCircle p J a)) :=
    (Measure.isProbabilityMeasure_map_iff hZm.aemeasurable).2 inferInstance
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_apply_real, charFun_gaussianReal, Real.coe_toNNReal _ hv0,
    integral_map hZm.aemeasurable (by fun_prop)]
  have h1 : Tendsto (fun n => ∫ h, Complex.exp (t * ((h (ψ n) - c : ℝ) : ℂ) * Complex.I) ∂μ) atTop
      (𝓝 (∫ h, Complex.exp (t * (fixedCircle p J a h : ℂ) * Complex.I) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun n => ?_) (integrable_const _)
      (fun n => ae_of_all _ fun h => ?_) ?_
    · have : Measurable fun h : Fld J.window => h (ψ n) - c := (measurable_distOn_apply _).sub_const _
      exact (Complex.measurable_exp.comp ((measurable_const.mul
        (Complex.measurable_ofReal.comp this)).mul_const _)).aestronglyMeasurable
    · rw [show (t:ℂ) * ((h (ψ n) - c : ℝ) : ℂ) = ((t * (h (ψ n) - c) : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    · filter_upwards [hZlim] with h hh
      exact (Complex.continuous_exp.tendsto _).comp
        (((Complex.continuous_ofReal.tendsto _).comp hh).const_mul _ |>.mul_const _)
  refine tendsto_nhds_unique h1 ?_
  have h2 : ∀ n, ∫ h, Complex.exp (t * ((h (ψ n) - c : ℝ) : ℂ) * Complex.I) ∂μ =
      Complex.exp (t * (0:ℝ) * Complex.I - (vn n) * t^2 / 2) *
        Complex.exp (t * ((mn n - c : ℝ) : ℂ) * Complex.I) := by
    intro n
    have h3 := charFun_gaussianReal (μ := 0) (v := (vn n).toNNReal) t
    rw [← (hYlaw n).1, charFun_apply_real, integral_map (hYm n).aemeasurable (by fun_prop),
      Real.coe_toNNReal _ (hYlaw n).2] at h3
    rw [← h3, ← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun h => ?_)
    simp only
    rw [← Complex.exp_add, hXY n h]
    congr 1
    push_cast
    ring
  simp only [h2]
  have h4 : Tendsto (fun n => mn n - c) atTop (𝓝 (Real.log a⁻¹ * J.slope p)) := by
    have := hmnlim.sub_const c
    rwa [add_sub_cancel_left] at this
  have h5 : Complex.exp (t * ((Real.log a⁻¹ * J.slope p : ℝ) : ℂ) * Complex.I -
        ((Real.log a⁻¹ - (Real.log a⁻¹)^2 / J.modulus : ℝ) : ℂ) * t^2 / 2) =
      Complex.exp (t * (0:ℝ) * Complex.I -
          ((Real.log a⁻¹ - (Real.log a⁻¹)^2 / J.modulus : ℝ) : ℂ) * t^2 / 2) *
        Complex.exp (t * ((Real.log a⁻¹ * J.slope p : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [h5]
  refine Tendsto.mul ?_ ?_
  · refine (Complex.continuous_exp.tendsto _).comp (tendsto_const_nhds.sub ?_)
    exact (((Complex.continuous_ofReal.tendsto _).comp hvnlim).mul_const _).div_const _
  · exact (Complex.continuous_exp.tendsto _).comp
      (((Complex.continuous_ofReal.tendsto _).comp h4).const_mul _ |>.mul_const _)

/-! ### The conditional law -/

theorem disint {W : Window} (μ : Measure (Fld W)) (F : Fld W → AnnularCut)
    (R : AnnularCut → Measure (Fld W) → Prop) (h : Conditional μ F id R) :
    ∃ κ : Kernel AnnularCut (Fld W), IsMarkovKernel κ ∧ (∀ᵐ J ∂μ.map F, R J (κ J)) ∧
      (∀ᵐ x ∂μ, R (F x) (κ (F x))) ∧ κ ∘ₘ μ.map F = μ ∧
      ∀ A B, MeasurableSet A → MeasurableSet B →
        μ {x | F x ∈ A ∧ x ∈ B} = ∫⁻ J in A, κ J B ∂μ.map F := by
  obtain ⟨K, ⟨hF, -, hK, hprob, heq⟩, hR⟩ := h
  let K' := hK.mk K
  have hK' : Measurable K' := hK.measurable_mk
  let G : AnnularCut → Measure (Fld W) := fun J =>
    if K' J univ = 1 then K' J else Measure.dirac 0
  have hG : Measurable G := Measurable.ite
    ((Measure.measurable_coe MeasurableSet.univ).comp hK' (measurableSet_singleton 1))
    hK' measurable_const
  let κ : Kernel AnnularCut (Fld W) := ⟨G, hG⟩
  have hκ : IsMarkovKernel κ := ⟨fun J => by
    show IsProbabilityMeasure (G J)
    by_cases hJ : K' J univ = 1
    · rw [show G J = K' J from if_pos hJ]; exact ⟨hJ⟩
    · rw [show G J = Measure.dirac 0 from if_neg hJ]; infer_instance⟩
  have hae : ∀ᵐ J ∂μ.map F, κ J = K J := by
    filter_upwards [hK.ae_eq_mk, hprob] with J h1 h2
    have h3 : K' J univ = 1 := by
      show (hK.mk K) J univ = 1
      rw [← h1]; exact h2.measure_univ
    show G J = K J
    rw [show G J = K' J from if_pos h3]
    exact h1.symm
  have hR' : ∀ᵐ J ∂μ.map F, R J (κ J) := by
    filter_upwards [hae, hR] with J h1 h2
    rw [h1]; exact h2
  have joint : ∀ A B, MeasurableSet A → MeasurableSet B →
      μ {x | F x ∈ A ∧ x ∈ B} = ∫⁻ J in A, κ J B ∂μ.map F := by
    intro A B hA hB
    have h1 : (μ.map F).restrict A = (μ.restrict (F ⁻¹' A)).map F :=
      Measure.restrict_map_of_aemeasurable hF hA
    have h2 : AEMeasurable (fun J => K J B) ((μ.map F).restrict A) :=
      ((Measure.measurable_coe hB).comp_aemeasurable hK).restrict
    rw [lintegral_congr_ae (show (fun J => κ J B) =ᵐ[(μ.map F).restrict A] fun J => K J B from
      ae_restrict_of_ae (hae.mono fun J h => by simp only [h]))]
    refine (heq A B hA hB).trans ?_
    rw [h1] at h2 ⊢
    exact (lintegral_map' h2 hF.restrict).symm
  refine ⟨κ, hκ, hR', ae_of_ae_map hF hR', ?_, joint⟩
  ext B hB
  rw [Measure.bind_apply hB κ.aemeasurable,
    lintegral_congr_ae (show (fun J => κ J B) =ᵐ[μ.map F] fun J => K J B from
      hae.mono fun J h => by simp only [h]),
    lintegral_map' (show AEMeasurable (fun J => K J B) (μ.map F) from
      (Measure.measurable_coe hB).comp_aemeasurable hK) hF]
  have := heq univ B MeasurableSet.univ hB
  simpa using this.symm

/-- What holds for almost every value `F x` holds for almost every point under the law of `F`,
whether or not it is a measurable property: the space of values is countably separated and `F` has
a disintegration. -/
theorem ae_of_disint {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace.CountablySeparated X] [Nonempty X] (μ : Measure Ω) (F : Ω → X)
    (hF : AEMeasurable F μ) (κ : Kernel X Ω) [IsMarkovKernel κ]
    (joint : ∀ A B, MeasurableSet A → MeasurableSet B →
      μ {x | F x ∈ A ∧ x ∈ B} = ∫⁻ J in A, κ J B ∂μ.map F)
    (Q : X → Prop) (hQ : ∀ᵐ x ∂μ, Q (F x)) : ∀ᵐ J ∂μ.map F, Q J := by
  obtain ⟨S, hS, hsep⟩ := exists_seq_separating X MeasurableSet.empty univ
  set G := hF.mk F with hGdef
  have hG : Measurable G := hF.measurable_mk
  have hFG : F =ᵐ[μ] G := hF.ae_eq_mk
  have joint' : ∀ A B, MeasurableSet A → MeasurableSet B →
      μ (G ⁻¹' A ∩ B) = ∫⁻ J in A, κ J B ∂μ.map F := by
    intro A B hA hB
    rw [← joint A B hA hB]
    refine measure_congr (hFG.mono fun x hx => propext ?_)
    change (G x ∈ A ∧ x ∈ B) ↔ (F x ∈ A ∧ x ∈ B)
    rw [hx]
  have zero : ∀ A, MeasurableSet A → ∀ᵐ J ∂μ.map F, J ∈ A → κ J (G ⁻¹' Aᶜ) = 0 := by
    intro A hA
    have h1 := joint' A (G ⁻¹' Aᶜ) hA (hG hA.compl)
    rw [← preimage_inter, inter_compl_self, preimage_empty, measure_empty] at h1
    exact (ae_restrict_iff' hA).1
      ((lintegral_eq_zero_iff (κ.measurable_coe (hG hA.compl))).1 h1.symm)
  have h1 : ∀ᵐ J ∂μ.map F, ∀ n, ∀ᵐ x ∂κ J, (G x ∈ S n ↔ J ∈ S n) := by
    refine ae_all_iff.2 fun n => ?_
    filter_upwards [zero _ (hS n), zero _ (hS n).compl] with J ha hb
    by_cases hJ : J ∈ S n
    · exact (measure_eq_zero_iff_ae_notMem.1 (ha hJ)).mono fun x hx =>
        iff_of_true (not_not.1 hx) hJ
    · exact (measure_eq_zero_iff_ae_notMem.1 (hb hJ)).mono fun x hx =>
        iff_of_false (fun h => hx (fun h' => h' h)) hJ
  have hbad : ∀ᵐ x ∂μ, Q (F x) ∧ F x = G x := hQ.and hFG
  set T := toMeasurable μ {x | ¬ (Q (F x) ∧ F x = G x)} with hTdef
  have hT : MeasurableSet T := measurableSet_toMeasurable _ _
  have hT0 : μ T = 0 := by rw [hTdef, measure_toMeasurable]; exact ae_iff.1 hbad
  have h2 : ∀ᵐ J ∂μ.map F, κ J T = 0 := by
    have h := joint' univ T MeasurableSet.univ hT
    rw [preimage_univ, univ_inter, hT0, Measure.restrict_univ] at h
    exact (lintegral_eq_zero_iff (κ.measurable_coe hT)).1 h.symm
  filter_upwards [h1, h2] with J hJ hJT
  have h3 : ∀ᵐ x ∂κ J, G x = J ∧ x ∉ T := by
    filter_upwards [ae_all_iff.2 hJ, measure_eq_zero_iff_ae_notMem.1 hJT] with x hx hxT
    exact ⟨hsep _ (mem_univ _) _ (mem_univ _) hx, hxT⟩
  obtain ⟨x, hxG, hxT⟩ := h3.exists
  have h4 : Q (F x) ∧ F x = G x := by
    by_contra h
    exact hxT (subset_toMeasurable _ _ h)
  rw [h4.2, hxG] at h4
  exact h4.1

theorem transfer (hConv : PieceConv) (hMean : PieceMean) (hVar : PieceVar) (p : PairParameters)
    (hp : p.good) {I J : AnnularCut} (hI : I.marked) (hJ : J.marked) (hm : J.outer.matched p)
    (ho : J.outer = I.outer) (hpre : I.stub.StrictPrefix J.stub) {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 1)
    (htI : testCircle I a) (htJ : testCircle J a) (ρ : Measure (Fld I.window))
    (hρ : HasLawOn ρ (restrictField J.window) (J.gaussian p)) :
    ρ.map (fixedCircle p I a) = gaussianReal (Real.log a⁻¹ * J.slope p)
        (Real.log a⁻¹ - (Real.log a⁻¹)^2 / J.modulus).toNNReal ∧
      0 ≤ Real.log a⁻¹ - (Real.log a⁻¹)^2 / J.modulus := by
  obtain ⟨-, h1, h2⟩ := fixed_law hConv hMean hVar p hp J hJ hm ha htJ
  have e : fixedCircle p I a = fixedCircle p J a ∘ restrictField J.window :=
    funext fun h => fixed_restrict p hI hJ ho (region_sub ho hpre) ha htI htJ h
  refine ⟨?_, h2⟩
  rw [e, ← AEMeasurable.map_map_of_aemeasurable (meas_fixed p J hJ a).aemeasurable hρ.1, hρ.2, h1]

theorem lintegral_sq (m : ℝ) (v : ℝ≥0) (c : ℝ) :
    ∫⁻ x, ENNReal.ofReal ((x - c)^2) ∂gaussianReal m v = ENNReal.ofReal (v + (m - c)^2) := by
  have hL : MemLp (fun x : ℝ => x - c) 2 (gaussianReal m v) :=
    (memLp_id_gaussianReal' 2 (by simp)).sub (memLp_const c)
  rw [← ofReal_integral_eq_lintegral_ofReal hL.integrable_sq (ae_of_all _ fun _ => sq_nonneg _)]
  congr 1
  have h1 := variance_eq_sub hL
  have h2 : Var[fun x : ℝ => x - c; gaussianReal m v] = v := by
    rw [variance_sub_const (by fun_prop)]
    exact variance_id_gaussianReal
  have h3 : ∫ x, x - c ∂gaussianReal m v = m - c := by
    have hi : Integrable (fun x : ℝ => x) (gaussianReal m v) :=
      (memLp_id_gaussianReal 1).integrable (by simp)
    rw [integral_sub hi (integrable_const c), integral_id_gaussianReal]
    simp
  rw [h2, h3] at h1
  simp only [Pi.pow_apply] at h1
  linarith

/-! ### The root -/

theorem n80_2_root (h791 : T79_1) (_h801 : T80_1) (hConv : PieceConv) (hMean : PieceMean)
    (hVar : PieceVar) : T80_2 := by
  intro p hp M _ hM a ha
  show ∃ s₀ > Real.log a⁻¹, ∀ I : AnnularCut, I.marked → I.separated → I.outer = M →
    s₀ ≤ I.modulus → testCircle I a →
    NormalAt ((I.gaussian p).map (fixedCircle p I a))
      (Real.log a⁻¹ * I.slope p) (Real.log a⁻¹-(Real.log a⁻¹)^2/I.modulus) ∧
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
  set L := Real.log a⁻¹ with hLdef
  have hL : 0 < L := Real.log_pos ((one_lt_inv₀ ha.1).2 ha.2)
  refine ⟨L + 3, by linarith, fun I hI hsep hIM hs₀ htI => ?_⟩
  have hmI : I.outer.matched p := hIM ▸ hM
  obtain ⟨hPI, hlawI, hvI⟩ := fixed_law hConv hMean hVar p hp I hI hmI ha htI
  rw [← hLdef] at hlawI hvI
  have hZm : Measurable (fixedCircle p I a) := meas_fixed p I hI a
  set Z := fixedCircle p I a with hZ
  set μ := I.gaussian p with hμ
  set S := I.modulus with hS
  set cI := I.slope p with hcI
  refine ⟨?_, ?_, ?_⟩
  · rw [hlawI]
    refine ⟨inferInstance, hvI, fun t => ?_⟩
    rw [integral_cis hvI]
    unfold charGaussian
    congr 1
    push_cast
    ring
  · intro s hs hae
    have hsS : s ∈ Ioo 0 S := ⟨by linarith [hs.1], hs.2⟩
    have hs0 : 0 < s := hsS.1
    obtain ⟨-, -, -, -, -, -, -, hg⟩ := h791 p I hp hI hsep hmI
    obtain ⟨hgrows, -, -⟩ := hg s hsS
    obtain ⟨hFm, hin, hcond⟩ := hgrows
    set F := I.unselectedGrowth p s with hFdef
    have hν : I.growthLaw p s = μ.map F := rfl
    rw [hν] at hae ⊢
    haveI : IsProbabilityMeasure (μ.map F) := (Measure.isProbabilityMeasure_map_iff hFm).2 inferInstance
    obtain ⟨κ, hκ, hR, -, hcomp, joint⟩ := disint μ F _ hcond
    have hG : ∀ᵐ J ∂μ.map F,
        J.marked ∧ J.outer = I.outer ∧ J.modulus = s ∧ I.stub.StrictPrefix J.stub := by
      have : StandardBorelSpace AnnularCut := cut_standard
      have : Nonempty AnnularCut := ⟨I⟩
      exact ae_of_disint μ F hFm κ joint
        (fun J => J.marked ∧ J.outer = I.outer ∧ J.modulus = s ∧ I.stub.StrictPrefix J.stub)
        (hin.mono fun h ⟨_, _, hA⟩ => ⟨hA.2.1, hA.1, hA.2.2.1, hA.2.2.2.2.1⟩)
    set vs := L - L^2/s with hvs
    have hlaw : ∀ᵐ J ∂μ.map F, (κ J).map Z = gaussianReal (L * J.slope p) vs.toNNReal ∧ 0 ≤ vs := by
      filter_upwards [hG, hae, hR] with J hJ hJa hJR
      obtain ⟨hJm, ho, hmod, hpre⟩ := hJ
      have := transfer hConv hMean hVar p hp hI hJm (ho ▸ hmI) ho hpre ha htI hJa.1 (κ J) hJR.1
      rw [hmod] at this
      exact this
    have hvs0 : 0 ≤ vs := by
      haveI : (ae (μ.map F)).NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero _)
      obtain ⟨J, hJ⟩ := hlaw.exists
      exact hJ.2
    let mk : AnnularCut → ℝ := fun J => ∫ h, Z h ∂κ J
    have hmk : Measurable mk := (hZm.stronglyMeasurable.integral_kernel (κ := κ)).measurable
    have hslope : (fun J : AnnularCut => J.slope p - cI) =ᵐ[μ.map F] fun J => mk J / L - cI := by
      filter_upwards [hlaw] with J hJ
      have : mk J = L * J.slope p := by
        show ∫ h, Z h ∂κ J = _
        rw [← integral_map (f := fun x : ℝ => x) hZm.aemeasurable (by fun_prop), hJ.1,
          integral_id_gaussianReal]
      rw [this, mul_div_cancel_left₀ _ hL.ne']
    have hg' : AEMeasurable (fun J : AnnularCut => J.slope p - cI) (μ.map F) :=
      ((hmk.div_const L).sub_const cI).aemeasurable.congr hslope.symm
    refine ⟨(Measure.isProbabilityMeasure_map_iff hg').2 inferInstance, sub_nonneg.2 (inv_anti₀ hs0 hs.2.le), fun t => ?_⟩
    have hcis : Continuous fun x : ℝ => cis (t * x) := by unfold cis; fun_prop
    rw [integral_map hg' hcis.aestronglyMeasurable]
    set u := t / L with hu
    have huL : u * L = t := div_mul_cancel₀ _ hL.ne'
    have hcis' : Continuous fun x : ℝ => cis (u * x) := by unfold cis; fun_prop
    have h1 : ∫ h, cis (u * Z h) ∂μ = ∫ J, ∫ h, cis (u * Z h) ∂κ J ∂μ.map F := by
      have hi : Integrable (fun h => cis (u * Z h)) (κ ∘ₘ μ.map F) := by
        rw [hcomp]
        refine Integrable.of_bound (hcis'.measurable.comp hZm).aestronglyMeasurable 1
          (ae_of_all _ fun h => ?_)
        simp only [cis, Complex.norm_exp_ofReal_mul_I, le_refl]
      conv_lhs => rw [← hcomp]
      rw [Measure.comp_eq_comp_const_apply] at hi ⊢
      rw [Kernel.integral_comp hi]
      rfl
    have h2 : ∫ h, cis (u * Z h) ∂μ =
        Complex.exp (u * (L * cI : ℝ) * Complex.I - (L - L^2/S : ℝ) * u^2 / 2) := by
      rw [← integral_map (f := fun x : ℝ => cis (u * x)) hZm.aemeasurable hcis'.aestronglyMeasurable,
        hlawI, integral_cis hvI]
    have h3 : ∫ J, ∫ h, cis (u * Z h) ∂κ J ∂μ.map F =
        (∫ J, cis (t * (J.slope p - cI)) ∂μ.map F) *
          Complex.exp (u * (L * cI : ℝ) * Complex.I - (vs:ℂ) * u^2 / 2) := by
      rw [← integral_mul_const]
      refine integral_congr_ae ?_
      filter_upwards [hlaw] with J hJ
      rw [← integral_map (f := fun x : ℝ => cis (u * x)) hZm.aemeasurable hcis'.aestronglyMeasurable,
        hJ.1, integral_cis hvs0]
      unfold cis
      rw [← Complex.exp_add]
      congr 1
      rw [← huL]
      push_cast
      ring
    have h4 := h2.symm.trans (h1.trans h3)
    have h5 : Complex.exp (u * (L * cI : ℝ) * Complex.I - (L - L^2/S : ℝ) * u^2 / 2) =
        charGaussian (t * 0) (t^2 * (s⁻¹ - S⁻¹)) *
          Complex.exp (u * (L * cI : ℝ) * Complex.I - (vs:ℂ) * u^2 / 2) := by
      unfold charGaussian
      rw [← Complex.exp_add]
      congr 1
      rw [← huL, hvs]
      have hLc : (L:ℂ) ≠ 0 := by exact_mod_cast hL.ne'
      push_cast
      ring
    exact (mul_right_cancel₀ (Complex.exp_ne_zero _) (h5.symm.trans h4)).symm
  · intro F hFm hin hcond h2S
    obtain ⟨κ, hκ, -, hR, hcomp, -⟩ := disint μ F _ hcond
    have hlaw : ∀ᵐ h ∂μ, (κ (F h)).map Z = gaussianReal (L * (F h).slope p)
          (L - L^2/(F h).modulus).toNNReal ∧ 0 ≤ L - L^2/(F h).modulus ∧ S - 2 ≤ (F h).modulus := by
      filter_upwards [hin, hR] with h hh hR
      obtain ⟨⟨_, _, hA⟩, hmod, htJ⟩ := hh
      have := transfer hConv hMean hVar p hp hI hA.2.1 (hA.1 ▸ hmI) hA.1 hA.2.2.2.2.1 ha htI htJ
        (κ (F h)) hR
      exact ⟨this.1, this.2, hmod.1⟩
    let mk : AnnularCut → ℝ := fun J => ∫ h, Z h ∂κ J
    have hmk : Measurable mk := (hZm.stronglyMeasurable.integral_kernel (κ := κ)).measurable
    have hslope : (fun h => (F h).slope p - cI) =ᵐ[μ] fun h => mk (F h) / L - cI := by
      filter_upwards [hlaw] with h hh
      have : mk (F h) = L * (F h).slope p := by
        show ∫ x, Z x ∂κ (F h) = _
        rw [← integral_map (f := fun x : ℝ => x) hZm.aemeasurable (by fun_prop), hh.1,
          integral_id_gaussianReal]
      rw [this, mul_div_cancel_left₀ _ hL.ne']
    have hdm : AEMeasurable (fun h => (F h).slope p - cI) μ :=
      (((hmk.comp_aemeasurable hFm).div_const L).sub_const cI).congr hslope.symm
    have hS2 : L + 1 ≤ S - 2 := by linarith
    have hS2pos : 0 < S - 2 := by linarith
    set w := L - L^2/(S-2) with hw
    have hw0 : 0 ≤ w := by
      rw [hw, sub_nonneg, div_le_iff₀ hS2pos, sq]
      exact mul_le_mul_of_nonneg_left (by linarith) hL.le
    set B := (S-2)⁻¹ - S⁻¹ with hB
    have hB0 : 0 ≤ B := sub_nonneg.2 (inv_anti₀ hS2pos (by linarith))
    have hvS : L - L^2/S = w + L^2 * B := by rw [hw, hB]; ring
    let q : AnnularCut → ℝ≥0∞ := fun J => ∫⁻ h, ENNReal.ofReal ((Z h - L * cI)^2) ∂κ J
    have hsq : Measurable fun h => ENNReal.ofReal ((Z h - L * cI)^2) :=
      ((hZm.sub_const _).pow_const 2).ennreal_ofReal
    have hq : Measurable q := hsq.lintegral_kernel
    have htot : ∫⁻ h, q (F h) ∂μ = ENNReal.ofReal (L - L^2/S) := by
      rw [← lintegral_map' hq.aemeasurable hFm]
      show ∫⁻ J, ∫⁻ h, ENNReal.ofReal ((Z h - L * cI)^2) ∂κ J ∂μ.map F = _
      rw [← Measure.lintegral_bind κ.aemeasurable hsq.aemeasurable, hcomp,
        ← lintegral_map (f := fun x : ℝ => ENNReal.ofReal ((x - L * cI)^2)) (by fun_prop) hZm, hlawI,
        lintegral_sq, Real.coe_toNNReal _ hvI, sub_self, zero_pow two_ne_zero, add_zero]
    have hlow : ∀ᵐ h ∂μ, ENNReal.ofReal w +
        ENNReal.ofReal (L^2) * ENNReal.ofReal (((F h).slope p - cI)^2) ≤ q (F h) := by
      filter_upwards [hlaw] with h hh
      have e : q (F h) = ENNReal.ofReal
          ((L - L^2/(F h).modulus) + (L * (F h).slope p - L * cI)^2) := by
        show ∫⁻ x, ENNReal.ofReal ((Z x - L * cI)^2) ∂κ (F h) = _
        rw [← lintegral_map (f := fun y : ℝ => ENNReal.ofReal ((y - L * cI)^2)) (by fun_prop) hZm,
          hh.1, lintegral_sq, Real.coe_toNNReal _ hh.2.1]
      rw [e, ← ENNReal.ofReal_mul (sq_nonneg L), ← ENNReal.ofReal_add hw0 (by positivity)]
      refine ENNReal.ofReal_le_ofReal (add_le_add ?_ (le_of_eq (by ring)))
      rw [hw]
      exact sub_le_sub_left (div_le_div_of_nonneg_left (sq_nonneg L) hS2pos hh.2.2) _
    have hmain := lintegral_mono_ae hlow
    rw [htot, lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hvS,
      ENNReal.ofReal_add hw0 (mul_nonneg (sq_nonneg L) hB0),
      ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top, ENNReal.ofReal_mul (sq_nonneg L),
      ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 (pow_pos hL 2)).ne' ENNReal.ofReal_ne_top] at hmain
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _)
      (hdm.pow_const 2).aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hB0 hmain

#print axioms n80_2_root

end IGBlueprint.Root802
