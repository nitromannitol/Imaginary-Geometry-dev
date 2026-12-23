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
import IGBlueprint.Lib.N76_1FinChart
import IGBlueprint.Lib.N76_1FinCurve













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

namespace Piece

/-- The circle of radius `r` about the origin, as a curve index. -/
def circ (r : ℝ) : CurveIndex :=
  BoundedContinuousFunction.mkOfCompact ⟨fun u : UnitCircle => r • u.val, by fun_prop⟩

/-- A closed neighbourhood of a circle inside a window stays a positive distance away from the
complement of the window. -/
theorem margin (U : Window) {r : ℝ} (hsub : sphere (0:ℂ) r ⊆ points U) :
    ∃ δ > 0, ∀ z ∈ sphere (0:ℂ) r, ∀ w ∉ points U, δ < dist z w := by
  obtain ⟨δ, hδ, hth⟩ := (isCompact_sphere (0:ℂ) r).exists_cthickening_subset_open U.isOpen hsub
  refine ⟨δ, hδ, fun z hz w hw => ?_⟩
  by_contra hc
  exact hw (hth (mem_cthickening_of_dist_le w z δ _ hz (by rw [dist_comm]; exact not_lt.1 hc)))

/-- The circle with a small positive width lies in one of the analytic classes of image circles:
only a buffer around the circle itself has to lie in the window, not the disk. -/
theorem circ_good (U : Window) {r : ℝ} (hr : 0 < r) {B k n : ℕ} {s : ℝ}
    (hB : 2 * r ≤ (B : ℝ) + 1)
    (hk : ∀ z ∈ sphere (0:ℂ) r, ∀ w ∉ points U, 2 * aa k ≤ dist z w)
    (hn : (1/2 : ℝ) ^ n ≤ r) (hs : 0 < s) (hsa : s ≤ aa k) :
    (circ r, s) ∈ IGBlueprint.Lib.N76_1CircleIndex.good U (rr 0) ((B : ℝ) + 1) (aa k) (mm 0) n := by
  have hnorm : ∀ u : UnitCircle, ‖r • u.val‖ = r := fun u => by
    rw [norm_smul, Real.norm_of_nonneg hr.le, mem_sphere_zero_iff_norm.1 u.property, mul_one]
  have h8 : mm 0 ≤ 1 := by unfold mm; norm_num
  have hmr : mm 0 * (1/2 : ℝ) ^ n ≤ r :=
    calc mm 0 * (1/2 : ℝ) ^ n ≤ 1 * (1/2 : ℝ) ^ n := mul_le_mul_of_nonneg_right h8 (by positivity)
      _ ≤ r := by rw [one_mul]; exact hn
  have hrr : rr 0 = 2 := by unfold rr; norm_num
  refine ⟨⟨hs, hsa⟩, fun u => ⟨?_, mem_iInter.2 fun w => ?_⟩, fun u v => ?_,
    fun z => (r : ℂ) * z, by fun_prop, fun z hz => ?_, fun u => ?_⟩
  · refine mem_closedBall_zero_iff.2 ?_
    show ‖r • u.val‖ ≤ (B : ℝ) + 1
    rw [hnorm u]
    linarith
  · exact hk (r • u.val) (mem_sphere_zero_iff_norm.2 (hnorm u)) w.val w.property
  · show mm 0 * (1/2 : ℝ) ^ n * ‖u.val - v.val‖ ≤ ‖r • u.val - r • v.val‖
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hr.le]
    exact mul_le_mul_of_nonneg_right hmr (norm_nonneg _)
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    have h1 : ‖z‖ ≤ 2 := hrr ▸ mem_closedBall_zero_iff.1 hz
    calc r * ‖z‖ ≤ r * 2 := mul_le_mul_of_nonneg_left h1 hr.le
      _ ≤ (B : ℝ) + 1 := by linarith
  · show (r : ℂ) * u.val = r • u.val
    exact Complex.real_smul.symm

/-- The mollified circle test of scale `1/(N+1)` is the smoothed reading of the circle at that
width, as soon as the circle with this width lies in a class. -/
theorem read_eq (U : Window) {r : ℝ} (h : Fld U) {B k n N : ℕ}
    (hx : (circ r, ((N : ℝ) + 1)⁻¹) ∈
      IGBlueprint.Lib.N76_1CircleIndex.good U (rr 0) ((B : ℝ) + 1) (aa k) (mm 0) n) :
    h (circleTest (U := U) 0 r N) = smoothRead h (circ r) ((N : ℝ) + 1)⁻¹ := by
  have hmap : (circleUnif 0 1).map (circleEval (circ r, ((N : ℝ) + 1)⁻¹)) =
      (circleUnif 0 1).map (fun v : ℂ => 0 + r • v) := by
    refine Measure.map_congr ?_
    filter_upwards [ae_unit_circle] with v hv
    show circleEval (circ r, ((N : ℝ) + 1)⁻¹) v = 0 + r • v
    rw [zero_add]
    exact circleEval_coe (circ r, ((N : ℝ) + 1)⁻¹) ⟨v, mem_sphere_zero_iff_norm.2 hv⟩
  have hker : ∀ w, IGBlueprint.Lib.N76_1CircleIndex.test (aa_pos k) ⟨_, hx⟩ w =
      circleKernel ((N : ℝ) + 1)⁻¹ (0, r) w := fun w => by
    show targetKernel ((N : ℝ) + 1)⁻¹
      ((circleUnif 0 1).map (circleEval (circ r, ((N : ℝ) + 1)⁻¹))) w = _
    rw [hmap, literal_kernel]
  have hct : ∀ w, (circleTest (U := U) 0 r N) w = circleKernel ((N : ℝ) + 1)⁻¹ (0, r) w :=
    fun w => Classical.epsilon_spec (show ∃ f : Test U, ∀ w, f w = circleKernel ((N : ℝ) + 1)⁻¹ (0, r) w
      from ⟨_, hker⟩) w
  rw [smoothRead_eq (aa_pos k) h hx]
  congr 1
  ext w
  rw [hct w, hker w]

end Piece

/-! The piece (ig-general, 23 December 2026). Replace the last sorry; not a word of the statement changes. -/

theorem pieceConv : PieceConv := by
  intro U hU r hr hsub
  filter_upwards [step_chart U hU] with h hh
  obtain ⟨δ, hδ, hfar⟩ := Piece.margin U hsub
  obtain ⟨k, hk⟩ := (aa_tendsto.eventually (Iio_mem_nhds (half_pos hδ))).exists
  have hk' : aa k < δ / 2 := hk
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hr (show (1/2 : ℝ) < 1 by norm_num)
  obtain ⟨M, -, hM⟩ := class_control hh 0 ⌈2 * r⌉₊ k 0
  obtain ⟨-, -, hlim⟩ := hM n
  have hB : 2 * r ≤ ((⌈2 * r⌉₊ : ℕ) : ℝ) + 1 := (Nat.le_ceil _).trans (by linarith)
  have hkk : ∀ z ∈ sphere (0:ℂ) r, ∀ w ∉ points U, 2 * aa k ≤ dist z w := fun z hz w hw => by
    have := hfar z hz w hw
    linarith
  refine ⟨rawRead h (Piece.circ r), ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨η, hη, hη'⟩ := hlim ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 (scales_limit.eventually (Iio_mem_nhds (lt_min hη (aa_pos k))))
  refine ⟨N, fun m hm => ?_⟩
  have h1 : ((m : ℝ) + 1)⁻¹ < min η (aa k) := hN m hm
  have hx := Piece.circ_good U hr hB hkk hn.le (by positivity) (h1.trans_le (min_le_right _ _)).le
  rw [Piece.read_eq U h hx]
  exact hη' _ _ hx (h1.trans_le (min_le_left _ _))

end IGBlueprint.Root802

#print axioms IGBlueprint.Root802.pieceConv
