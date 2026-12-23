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
import IGBlueprint.Lib.N79_2Glue
import IGBlueprint.Lib.N79_2Edge
import IGBlueprint.Lib.N79_2EdgeArg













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

section MeanTools1
open IGBlueprint.Lib.N79_2

/-- The point of the unit circle at angle `t`. -/
def um (t : ℝ) : ℂ := circleMap 0 1 t

lemma norm_um (t : ℝ) : ‖um t‖ = 1 := by simp [um]

lemma continuous_um : Continuous um := continuous_circleMap 0 1

lemma um_sub_ne {z : ℂ} (hz : ‖z‖ < 1) (t : ℝ) : um t - z ≠ 0 := by
  intro h
  rw [sub_eq_zero] at h
  rw [← h, norm_um] at hz
  exact lt_irrefl _ hz

/-- The Poisson kernel of the unit disk. -/
def pk (z : ℂ) (t : ℝ) : ℝ := (1 - ‖z‖ ^ 2) / ‖um t - z‖ ^ 2

lemma pk_eq (z : ℂ) (t : ℝ) : ((um t + z) / (um t - z)).re = pk z t := by
  unfold pk
  have h1 : (um t).re * (um t).re + (um t).im * (um t).im = 1 := by
    have := Complex.sq_norm (um t)
    rw [norm_um, Complex.normSq_apply] at this
    linarith
  rw [Complex.div_re, ← add_div, Complex.sq_norm, Complex.sq_norm]
  congr 1
  simp only [Complex.normSq_apply, Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im]
  linear_combination h1

lemma pk_nonneg {z : ℂ} (hz : ‖z‖ < 1) (t : ℝ) : 0 ≤ pk z t := by
  unfold pk
  have : ‖z‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hz.le
  exact div_nonneg (by linarith) (sq_nonneg _)

lemma continuous_pk {z : ℂ} (hz : ‖z‖ < 1) : Continuous (pk z) := by
  unfold pk
  refine continuous_const.div ((continuous_um.sub continuous_const).norm.pow 2) fun t => ?_
  exact pow_ne_zero _ (norm_ne_zero_iff.2 (um_sub_ne hz t))

lemma ii_bdd {u : ℝ → ℝ} (hu : Measurable u) {C : ℝ} (hC : ∀ t, |u t| ≤ C) (a b : ℝ) :
    IntervalIntegrable u volume a b :=
  (intervalIntegrable_const (c := C)).mono_fun' hu.aestronglyMeasurable
    (Eventually.of_forall fun t => by simpa using hC t)

/-- The Dirichlet problem on the unit disk for bounded measurable data. -/
theorem disk_dirichlet {G : ℂ → ℝ} (hG : Measurable G) {C : ℝ} (hC : ∀ ζ, |G ζ| ≤ C) :
    ∃ h : ℂ → ℝ, InnerProductSpace.HarmonicOnNhd h (ball 0 1) ∧
      (∀ z ∈ ball (0:ℂ) 1, |h z| ≤ C) ∧
      ∀ ζ₀ ∈ sphere (0:ℂ) 1, ContinuousWithinAt G (sphere 0 1) ζ₀ →
        Tendsto h (𝓝[ball 0 1] ζ₀) (𝓝 (G ζ₀)) := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hgm : Measurable fun t => G (um t) := hG.comp continuous_um.measurable
  have hgi : IntervalIntegrable (fun t => (G (um t) : ℂ)) volume 0 (2 * π) := by
    have h := ii_bdd hgm (fun t => hC (um t)) 0 (2 * π)
    exact ⟨Integrable.ofReal h.1, Integrable.ofReal h.2⟩
  set Φ : ℂ → ℂ := fun w =>
    (2 * π * Complex.I : ℂ)⁻¹ • ∮ ζ in C(0, 1), (ζ - w)⁻¹ • (G ζ : ℂ) with hΦ
  set c : ℂ := (2 * π : ℂ)⁻¹ * ∫ t in (0:ℝ)..2 * π, (G (um t) : ℂ) with hc
  set h : ℂ → ℝ := fun z => (2 * Φ z - c).re with hh
  have hΦa : AnalyticOnNhd ℂ Φ (ball 0 1) := by
    have hps := hasFPowerSeriesOn_cauchy_integral (f := fun ζ => (G ζ : ℂ)) (c := 0)
      (R := 1) hgi one_pos
    have := hps.analyticOnNhd
    rw [Metric.eball_coe] at this
    simpa [hΦ] using this
  have hJ {z : ℂ} (hz : ‖z‖ < 1) :
      ∫ t in (0:ℝ)..2 * π, um t / (um t - z) * (G (um t) : ℂ) = (2 * π : ℂ) * Φ z := by
    have h1 : (∮ ζ in C(0, 1), (ζ - z)⁻¹ • (G ζ : ℂ)) =
        Complex.I * ∫ t in (0:ℝ)..2 * π, um t / (um t - z) * (G (um t) : ℂ) := by
      rw [circleIntegral, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ => ?_
      simp only [deriv_circleMap, smul_eq_mul, um]
      ring
    simp only [hΦ]
    rw [h1, smul_eq_mul]
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp
  have hrep {z : ℂ} (hz : ‖z‖ < 1) :
      ∫ t in (0:ℝ)..2 * π, pk z t * G (um t) = 2 * π * h z := by
    have hf : Continuous fun t => um t / (um t - z) :=
      continuous_um.div (continuous_um.sub continuous_const) (um_sub_ne hz)
    have hf2 : Continuous fun t => (um t + z) / (um t - z) :=
      (continuous_um.add continuous_const).div (continuous_um.sub continuous_const) (um_sub_ne hz)
    have i1 := hgi.continuousOn_mul hf.continuousOn
    have i2 := hgi.continuousOn_mul hf2.continuousOn
    have h2 : ∫ t in (0:ℝ)..2 * π, (um t + z) / (um t - z) * (G (um t) : ℂ) =
        (2 * π : ℂ) * (2 * Φ z - c) := by
      have h3 : ∫ t in (0:ℝ)..2 * π, (um t + z) / (um t - z) * (G (um t) : ℂ) =
          ∫ t in (0:ℝ)..2 * π, (2 * (um t / (um t - z) * (G (um t) : ℂ)) - (G (um t) : ℂ)) := by
        refine intervalIntegral.integral_congr fun t _ => ?_
        have := um_sub_ne hz t
        field_simp
        ring
      rw [h3, intervalIntegral.integral_sub (i1.const_mul 2) hgi,
        intervalIntegral.integral_const_mul, hJ hz, hc]
      have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      field_simp
    have h4 := Complex.reCLM.intervalIntegral_comp_comm i2
    simp only [Complex.reCLM_apply] at h4
    rw [h2] at h4
    have h5 : ((2 * π : ℂ) * (2 * Φ z - c)).re = 2 * π * h z := by
      rw [show (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) by push_cast; ring, Complex.re_ofReal_mul]
    rw [h5] at h4
    rw [← h4]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [Complex.re_mul_ofReal, pk_eq]
  have hipk {z : ℂ} (hz : ‖z‖ < 1) : IntervalIntegrable (pk z) volume 0 (2 * π) :=
    (continuous_pk hz).intervalIntegrable _ _
  have hmass {z : ℂ} (hz : ‖z‖ < 1) : ∫ t in (0:ℝ)..2 * π, pk z t = 2 * π := by
    have hf2 : Continuous fun t => (um t + z) / (um t - z) :=
      (continuous_um.add continuous_const).div (continuous_um.sub continuous_const) (um_sub_ne hz)
    have hf : Continuous fun t => um t / (um t - z) :=
      continuous_um.div (continuous_um.sub continuous_const) (um_sub_ne hz)
    have h1 : ∫ t in (0:ℝ)..2 * π, um t / (um t - z) = (2 * π : ℂ) := by
      have h2 : (∮ ζ in C(0, 1), (ζ - z)⁻¹) =
          Complex.I * ∫ t in (0:ℝ)..2 * π, um t / (um t - z) := by
        rw [circleIntegral, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t _ => ?_
        simp only [deriv_circleMap, smul_eq_mul, um]
        ring
      rw [circleIntegral.integral_sub_inv_of_mem_ball (by simpa using hz)] at h2
      have h3 := mul_left_cancel₀ Complex.I_ne_zero
        (show Complex.I * (2 * π : ℂ) = Complex.I * ∫ t in (0:ℝ)..2 * π, um t / (um t - z) by
          rw [← h2]; ring)
      exact h3.symm
    have h6 : ∫ t in (0:ℝ)..2 * π, (um t + z) / (um t - z) = (2 * π : ℂ) := by
      have h3 : ∫ t in (0:ℝ)..2 * π, (um t + z) / (um t - z) =
          ∫ t in (0:ℝ)..2 * π, (2 * (um t / (um t - z)) - 1) := by
        refine intervalIntegral.integral_congr fun t _ => ?_
        have := um_sub_ne hz t
        field_simp
        ring
      rw [h3, intervalIntegral.integral_sub ((hf.intervalIntegrable _ _).const_mul 2)
          intervalIntegrable_const, intervalIntegral.integral_const_mul, h1,
        intervalIntegral.integral_const]
      simp
      ring
    have h4 := Complex.reCLM.intervalIntegral_comp_comm (hf2.intervalIntegrable (μ := volume) 0 (2 * π))
    simp only [Complex.reCLM_apply] at h4
    rw [h6] at h4
    simp only [pk_eq] at h4
    rw [h4]
    simp
  have hipkG {z : ℂ} (hz : ‖z‖ < 1) :
      IntervalIntegrable (fun t => pk z t * G (um t)) volume 0 (2 * π) :=
    (ii_bdd hgm (fun t => hC _) _ _).continuousOn_mul (continuous_pk hz).continuousOn
  have h2π : (0:ℝ) ≤ 2 * π := by positivity
  refine ⟨h, fun z hz => ?_, fun z hz => ?_, fun ζ₀ hζ₀ hcont => ?_⟩
  · have ha : AnalyticAt ℂ (fun z => 2 * Φ z - c) z :=
      (analyticAt_const.mul (hΦa z hz)).sub analyticAt_const
    exact ha.harmonicAt_re
  · have hz' : ‖z‖ < 1 := by simpa using hz
    have h1 : ‖∫ t in (0:ℝ)..2 * π, pk z t * G (um t)‖ ≤ ∫ t in (0:ℝ)..2 * π, pk z t * C := by
      refine intervalIntegral.norm_integral_le_of_norm_le h2π
        (Eventually.of_forall fun t _ => ?_) ((hipk hz').mul_const C)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pk_nonneg hz' t)]
      exact mul_le_mul_of_nonneg_left (hC _) (pk_nonneg hz' t)
    rw [hrep hz', intervalIntegral.integral_mul_const, hmass hz', Real.norm_eq_abs, abs_mul,
      abs_of_nonneg h2π] at h1
    exact le_of_mul_le_mul_left h1 (by positivity)
  · rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hGδ⟩ := Metric.continuousWithinAt_iff.1 hcont (ε / 4) (by linarith)
    refine ⟨min (δ / 2) (ε * δ ^ 2 / (64 * (C + 1))), lt_min (by linarith) (by positivity),
      fun {z} hz hd => ?_⟩
    have hz' : ‖z‖ < 1 := by simpa using hz
    have hd1 : dist z ζ₀ < δ / 2 := hd.trans_le (min_le_left _ _)
    have hd2 : dist z ζ₀ < ε * δ ^ 2 / (64 * (C + 1)) := hd.trans_le (min_le_right _ _)
    have h1z : 0 ≤ 1 - ‖z‖ ^ 2 := by
      have : ‖z‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hz'.le
      linarith
    set E : ℝ := 8 * C * (1 - ‖z‖ ^ 2) / δ ^ 2 with hE
    have hE0 : 0 ≤ E := by positivity
    have hpt (t : ℝ) : ‖pk z t * (G (um t) - G ζ₀)‖ ≤ pk z t * (ε / 4) + E := by
      have hp := pk_nonneg hz' t
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp]
      by_cases hn : dist (um t) ζ₀ < δ
      · have := hGδ (show um t ∈ sphere (0:ℂ) 1 by simp [norm_um]) hn
        rw [Real.dist_eq] at this
        have := mul_le_mul_of_nonneg_left this.le hp
        linarith
      · have hfar : δ / 2 ≤ ‖um t - z‖ := by
          have h3 := dist_triangle (um t) z ζ₀
          rw [dist_eq_norm (um t) z] at h3
          have := not_lt.1 hn
          linarith
        have h4 : pk z t ≤ (1 - ‖z‖ ^ 2) / (δ / 2) ^ 2 := by
          unfold pk
          refine div_le_div_of_nonneg_left h1z (by positivity) ?_
          exact pow_le_pow_left₀ (by positivity) hfar 2
        have h5 : |G (um t) - G ζ₀| ≤ 2 * C := by
          refine (abs_sub _ _).trans ?_
          linarith [hC (um t), hC ζ₀]
        have h6 := mul_le_mul h4 h5 (abs_nonneg _) (by positivity)
        have h7 : (1 - ‖z‖ ^ 2) / (δ / 2) ^ 2 * (2 * C) = E := by
          rw [hE]; field_simp; ring
        have : 0 ≤ pk z t * (ε / 4) := mul_nonneg hp (by linarith)
        linarith
    have h1 : ‖∫ t in (0:ℝ)..2 * π, pk z t * (G (um t) - G ζ₀)‖ ≤
        ∫ t in (0:ℝ)..2 * π, (pk z t * (ε / 4) + E) :=
      intervalIntegral.norm_integral_le_of_norm_le h2π (Eventually.of_forall fun t _ => hpt t)
        (((hipk hz').mul_const _).add intervalIntegrable_const)
    have h8 : ∫ t in (0:ℝ)..2 * π, pk z t * (G (um t) - G ζ₀) = 2 * π * (h z - G ζ₀) := by
      simp only [mul_sub]
      rw [intervalIntegral.integral_sub (hipkG hz') ((hipk hz').mul_const _), hrep hz',
        intervalIntegral.integral_mul_const, hmass hz']
    have h9 : ∫ t in (0:ℝ)..2 * π, (pk z t * (ε / 4) + E) = 2 * π * (ε / 4 + E) := by
      rw [intervalIntegral.integral_add ((hipk hz').mul_const _) intervalIntegrable_const,
        intervalIntegral.integral_mul_const, hmass hz', intervalIntegral.integral_const,
        smul_eq_mul]
      ring
    rw [h8, h9, Real.norm_eq_abs, abs_mul, abs_of_nonneg h2π] at h1
    have h10 : |h z - G ζ₀| ≤ ε / 4 + E := le_of_mul_le_mul_left h1 (by positivity)
    have h11 : 1 - ‖z‖ ^ 2 ≤ 2 * dist z ζ₀ := by
      have h12 : 1 - ‖z‖ ≤ dist z ζ₀ := by
        have h13 := norm_sub_norm_le ζ₀ z
        rw [show ‖ζ₀‖ = 1 by simpa using hζ₀, ← dist_eq_norm, dist_comm] at h13
        exact h13
      nlinarith [norm_nonneg z]
    have h14 : E ≤ ε / 4 := by
      rw [hE, div_le_iff₀ (by positivity)]
      rw [lt_div_iff₀ (by positivity)] at hd2
      have h15 : 8 * C * (1 - ‖z‖ ^ 2) ≤ 8 * C * (2 * dist z ζ₀) :=
        mul_le_mul_of_nonneg_left h11 (by positivity)
      nlinarith [dist_nonneg (x := z) (y := ζ₀)]
    rw [Real.dist_eq]
    linarith

end MeanTools1

section MeanTools2
open IGBlueprint.Lib.N79_2

/-- The Poisson integral of the left edge has its data as a two variable limit. -/
theorem tendsto2_V {m : ℝ} (hm : 0 < m) {g : ℝ → ℝ} (hg : Measurable g) {C : ℝ}
    (hC : ∀ s, |g s| ≤ C) {y : ℝ} (hc : ContinuousAt g y) :
    Tendsto (V m g) (𝓝[strip m] ((y:ℂ) * Complex.I)) (𝓝 (g y)) := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hgδ⟩ := Metric.continuousAt_iff.1 hc (ε / 4) (by linarith)
  set ψ : ℝ → ℝ := fun u => if |u| < δ / 2 then ε / 4 else 2 * C with hψ
  have hψm : Measurable ψ :=
    Measurable.ite (measurableSet_lt measurable_id.norm measurable_const) measurable_const
      measurable_const
  have hψb (s : ℝ) : |ψ s| ≤ ε / 4 + 2 * C := by
    simp only [hψ]
    split_ifs
    · rw [abs_of_nonneg (by linarith)]; linarith
    · rw [abs_of_nonneg (by linarith)]; linarith
  have hψ0 : ψ 0 = ε / 4 := by
    simp only [hψ, abs_zero]
    exact if_pos (by linarith)
  have hψc : ContinuousAt ψ 0 := by
    have h : ψ =ᶠ[𝓝 0] fun _ => ε / 4 := by
      filter_upwards [Metric.ball_mem_nhds (0:ℝ) (half_pos hδ)] with u hu
      rw [mem_ball_zero_iff, Real.norm_eq_abs] at hu
      exact if_pos hu
    exact (continuousAt_congr h).2 continuousAt_const
  have ht := tendsto_V hm hψm hψb hψc
  rw [hψ0] at ht
  have hev : ∀ᶠ x : ℝ in 𝓝[>] 0, V m ψ (x + (0:ℝ) * Complex.I) < ε / 2 :=
    ht.eventually (eventually_lt_nhds (by linarith))
  obtain ⟨b, hb, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  refine ⟨min (δ / 2) (min b (ε * m / (2 * (C + 1)))),
    lt_min (by linarith) (lt_min hb (by positivity)), fun {w} hw hd => ?_⟩
  have hw' : w.re ∈ Ioo 0 m := hw
  have hd1 : dist w ((y:ℂ) * Complex.I) < δ / 2 := hd.trans_le (min_le_left _ _)
  have hd2 : dist w ((y:ℂ) * Complex.I) < b :=
    hd.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hd3 : dist w ((y:ℂ) * Complex.I) < ε * m / (2 * (C + 1)) :=
    hd.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hre : w.re ≤ dist w ((y:ℂ) * Complex.I) := by
    have h1 := Complex.abs_re_le_norm (w - (y:ℂ) * Complex.I)
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, sub_zero] at h1
    rw [dist_eq_norm]
    exact (le_abs_self _).trans h1
  have him : |w.im - y| ≤ dist w ((y:ℂ) * Complex.I) := by
    have h1 := Complex.abs_im_le_norm (w - (y:ℂ) * Complex.I)
    simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
      Complex.ofReal_im, Complex.I_re, mul_zero, add_zero] at h1
    rw [dist_eq_norm]
    exact h1
  set x := w.re with hx
  set t := w.im with htdef
  have hxm : x ∈ Ioo 0 m := hw'
  have hsm : V m ψ (x + (0:ℝ) * Complex.I) < ε / 2 := hsub ⟨hxm.1, hre.trans_lt hd2⟩
  have hPi : Integrable (fun s => P m x (t - s)) := (integrable_P hm hxm).comp_sub_left t
  have hPg : Integrable (fun s => P m x (t - s) * g s) := integrable_V hm hxm t hg hC
  have hPψ : Integrable (fun s => P m x (t - s) * ψ (s - t)) :=
    integrable_V hm hxm t (hψm.comp (measurable_id.sub_const t)) (fun s => hψb _)
  have hmass : ∫ s, P m x (t - s) = 1 - x / m := by
    rw [integral_sub_left_eq_self (P m x) volume t, integral_P hm hxm]
  have hVψ : V m ψ (x + (0:ℝ) * Complex.I) = ∫ s, P m x (t - s) * ψ (s - t) := by
    have h1 : (x + ((0:ℝ):ℂ) * Complex.I).re = x := by simp
    have h2 : (x + ((0:ℝ):ℂ) * Complex.I).im = 0 := by simp
    unfold V
    rw [h1, h2]
    rw [← integral_sub_right_eq_self (fun s => P m x (0 - s) * ψ s) t]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    simp only [zero_sub, neg_sub]
  have hV : V m g w = ∫ s, P m x (t - s) * g s := rfl
  have h1 : |V m g w - g y * (1 - x / m)| ≤ V m ψ (x + (0:ℝ) * Complex.I) := by
    have h2 : V m g w - g y * (1 - x / m) = ∫ s, P m x (t - s) * (g s - g y) := by
      simp only [mul_sub]
      rw [integral_sub hPg (hPi.mul_const _), integral_mul_const, hmass, hV, mul_comm (g y)]
      ring
    rw [h2, hVψ, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le hPψ (Eventually.of_forall fun s => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P_nonneg hm hxm _)]
    refine mul_le_mul_of_nonneg_left ?_ (P_nonneg hm hxm _)
    simp only [hψ]
    split_ifs with h
    · have h3 : dist s y < δ := by
        rw [Real.dist_eq]
        have h4 := abs_sub_le s t y
        have h5 := him.trans_lt hd1
        linarith
      have := hgδ h3
      rw [Real.dist_eq] at this
      exact this.le
    · refine (abs_sub _ _).trans ?_
      linarith [hC s, hC y]
  have h6 : |g y| * (x / m) < ε / 2 := by
    have h7 : x < ε * m / (2 * (C + 1)) := hre.trans_lt hd3
    rw [lt_div_iff₀ (by positivity)] at h7
    have h8 : |g y| * (x / m) ≤ C * (x / m) :=
      mul_le_mul_of_nonneg_right (hC y) (div_nonneg hxm.1.le hm.le)
    refine h8.trans_lt ?_
    rw [← mul_div_assoc, div_lt_iff₀ hm]
    nlinarith [hxm.1]
  have h9 : |g y * (1 - x / m) - g y| = |g y| * (x / m) := by
    rw [show g y * (1 - x / m) - g y = -(g y * (x / m)) by ring, abs_neg, abs_mul,
      abs_of_nonneg (div_nonneg hxm.1.le hm.le)]
  rw [Real.dist_eq]
  have h10 := abs_sub_le (V m g w) (g y * (1 - x / m)) (g y)
  linarith

/-- The Dirichlet problem on the strip, with a two variable limit at the right edge. -/
theorem strip2 {m : ℝ} (hm : 0 < m) {gL gR : ℝ → ℝ} (hL : Measurable gL)
    (hR : Measurable gR) {C : ℝ} (hbL : ∀ s, |gL s| ≤ C) (hbR : ∀ s, |gR s| ≤ C) {T : ℝ}
    (hpL : Function.Periodic gL T) (hpR : Function.Periodic gR T) :
    ∃ u : ℂ → ℝ, InnerProductSpace.HarmonicOnNhd u (strip m) ∧
      (∀ z, u (z + T * Complex.I) = u z) ∧ (∀ z ∈ strip m, |u z| ≤ C) ∧
      (∀ y, ContinuousAt gL y →
        Tendsto (fun x : ℝ => u (x + y * Complex.I)) (𝓝[>] 0) (𝓝 (gL y))) ∧
      (∀ y, ContinuousAt gR y →
        Tendsto u (𝓝[strip m] ((m:ℂ) + y * Complex.I)) (𝓝 (gR y))) := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hbL 0)
  set h : ℝ → ℝ := fun s => gR (-s) with hh
  have hh1 : Measurable h := hR.comp measurable_neg
  have hh2 : ∀ s, |h s| ≤ C := fun s => hbR _
  have hh3 : Function.Periodic h T := fun s => by
    simp only [hh]
    rw [neg_add, ← sub_eq_add_neg]
    exact hpR.sub_eq _
  have hmem {z : ℂ} (hz : z.re ∈ Ioo 0 m) : ((m : ℂ) - z).re ∈ Ioo 0 m := by
    rw [Complex.sub_re, Complex.ofReal_re]
    exact ⟨by linarith [hz.2], by linarith [hz.1]⟩
  have hrefl : InnerProductSpace.HarmonicOnNhd (fun z => V m h ((m : ℂ) - z)) (strip m) := by
    intro z hz
    have hU : IsOpen (strip m) := isOpen_strip m
    have ha : AnalyticAt ℂ (fun z => F m h ((m : ℂ) - z)) z := by
      refine DifferentiableOn.analyticAt (s := strip m) (fun v hv => ?_) (hU.mem_nhds hz)
      exact ((differentiableAt_F hm (hmem hv) hh1 hh2).comp v
        (differentiableAt_id.const_sub _)).differentiableWithinAt
    have ha' := ha.harmonicAt_re.const_smul (c := (2 * m)⁻¹)
    refine (InnerProductSpace.harmonicAt_congr_nhds ?_).1 ha'
    filter_upwards [hU.mem_nhds hz] with v hv
    change (2 * m)⁻¹ * (F m h ((m : ℂ) - v)).re = V m h ((m : ℂ) - v)
    rw [re_F hm (hmem hv) hh1 hh2, inv_mul_cancel_left₀ (mul_pos two_pos hm).ne']
  have hbd {z : ℂ} (hz : z.re ∈ Ioo 0 m) : |V m h ((m : ℂ) - z)| ≤ C * (z.re / m) := by
    have := abs_V_le hm (hmem hz) hh2
    rw [Complex.sub_re, Complex.ofReal_re, sub_div, div_self hm.ne', sub_sub_cancel] at this
    exact this
  refine ⟨fun z => V m gL z + V m h ((m : ℂ) - z),
    fun z hz => (harmonicOnNhd_V hm hL hbL z hz).add (hrefl z hz), fun z => ?_, fun z hz => ?_,
    fun y hy => ?_, fun y hy => ?_⟩
  · have h2 : (m : ℂ) - (z + T * Complex.I) + T * Complex.I = (m : ℂ) - z := by ring
    have h3 := V_periodic (m := m) hh3 ((m : ℂ) - (z + T * Complex.I))
    rw [h2] at h3
    dsimp only
    rw [V_periodic hpL, ← h3]
  · have h1 := abs_V_le hm hz hbL
    have h2 := hbd hz
    refine (abs_add_le _ _).trans ?_
    have hz' : z.re ∈ Ioo 0 m := hz
    nlinarith
  · have hzero : Tendsto (fun x : ℝ => V m h ((m : ℂ) - (x + y * Complex.I))) (𝓝[>] 0) (𝓝 0) := by
      have hlin : Tendsto (fun x : ℝ => C * (x / m)) (𝓝[>] 0) (𝓝 0) := by
        have hc : Continuous fun x : ℝ => C * (x / m) := by fun_prop
        have h0 := hc.tendsto 0
        simp only [zero_div, mul_zero] at h0
        exact h0.mono_left nhdsWithin_le_nhds
      refine squeeze_zero_norm' ?_ hlin
      filter_upwards [Ioo_mem_nhdsGT hm] with x hx
      have h := hbd (z := x + y * Complex.I) (by simpa using hx)
      simpa using h
    have := (tendsto_V hm hL hbL hy).add hzero
    rwa [add_zero] at this
  · have hzero : Tendsto (V m gL) (𝓝[strip m] ((m:ℂ) + y * Complex.I)) (𝓝 0) := by
      have hlin : Tendsto (fun w : ℂ => C * (1 - w.re / m))
          (𝓝[strip m] ((m:ℂ) + y * Complex.I)) (𝓝 0) := by
        have hc : Continuous fun w : ℂ => C * (1 - w.re / m) := by
          have := Complex.continuous_re
          fun_prop
        have h0 := hc.tendsto ((m:ℂ) + y * Complex.I)
        have h1 : ((m:ℂ) + y * Complex.I).re = m := by simp
        rw [h1, div_self hm.ne', sub_self, mul_zero] at h0
        exact h0.mono_left nhdsWithin_le_nhds
      refine squeeze_zero_norm' ?_ hlin
      filter_upwards [self_mem_nhdsWithin] with w hw
      exact abs_V_le hm hw hbL
    have hsub : Tendsto (fun w : ℂ => (m:ℂ) - w) (𝓝[strip m] ((m:ℂ) + y * Complex.I))
        (𝓝[strip m] (((-y : ℝ) : ℂ) * Complex.I)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h0 := (continuous_const.sub continuous_id : Continuous fun w : ℂ => (m:ℂ) - w).tendsto
          ((m:ℂ) + y * Complex.I)
        have h1 : (m:ℂ) - ((m:ℂ) + y * Complex.I) = ((-y : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        simp only [Pi.sub_apply, id_eq, h1] at h0
        exact h0.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with w hw
        exact hmem hw
    have hcont : ContinuousAt h (-y) := by
      have h1 : ContinuousAt gR (- -y) := by rwa [neg_neg]
      exact h1.comp continuousAt_neg
    have hmain := (tendsto2_V hm hh1 hh2 hcont).comp hsub
    rw [show h (-y) = gR y by simp only [hh, neg_neg]] at hmain
    have := hzero.add hmain
    rwa [zero_add] at this

end MeanTools2

section MeanTools3
open IGBlueprint.Lib.N79_2

/-- A holomorphic function on a vertical strip has a primitive. -/
theorem strip_primitive {p q : ℝ} (hpq : p < q) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g {z : ℂ | z.re ∈ Ioo p q}) :
    ∃ Φ : ℂ → ℂ, ∀ v ∈ {z : ℂ | z.re ∈ Ioo p q}, HasDerivAt Φ (g v) v := by
  set U : Set ℂ := {z : ℂ | z.re ∈ Ioo p q} with hU
  have hUo : IsOpen U := isOpen_Ioo.preimage Complex.continuous_re
  have hqp : 0 < q - p := by linarith
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hqp' : ((q - p : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hqp.ne'
  set k : ℂ := ((q - p : ℝ) : ℂ) / (π * Complex.I) with hk
  set c : ℂ := π * Complex.I / ((q - p : ℝ) : ℂ) with hcdef
  have hkc : k * c = 1 := by
    rw [hk, hcdef]; field_simp
  have hc_eq : c = ((π / (q - p) : ℝ) : ℂ) * Complex.I := by
    rw [hcdef]; push_cast; ring
  have hk_eq : k = -(((q - p) / π : ℝ) : ℂ) * Complex.I := by
    rw [hk]; push_cast; field_simp; rw [Complex.I_sq]; ring
  set M : ℂ → ℂ := fun z => Complex.I * ((1 + z) / (1 - z)) with hM
  set σ : ℂ → ℂ := fun z => (p:ℂ) + k * Complex.log (M z) with hσ
  set s : ℂ → ℂ := fun v => Complex.exp (c * (v - p)) with hs
  set τ : ℂ → ℂ := fun v => (s v - Complex.I) / (s v + Complex.I) with hτ
  have h1z {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) : (1:ℂ) - z ≠ 0 := by
    intro h
    rw [sub_eq_zero] at h
    rw [← h] at hz
    simp at hz
  have hMim {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) : 0 < (M z).im := by
    have hn : Complex.normSq z < 1 := by
      rw [← Complex.sq_norm]
      have : ‖z‖ < 1 := by simpa using hz
      exact pow_lt_one₀ (norm_nonneg _) this two_ne_zero
    have h0 : 0 < Complex.normSq (1 - z) := Complex.normSq_pos.2 (h1z hz)
    simp only [hM, Complex.mul_im, Complex.I_re, zero_mul, Complex.I_im, one_mul, zero_add]
    rw [Complex.div_re, ← add_div]
    refine div_pos ?_ h0
    rw [Complex.normSq_apply] at hn
    simp only [Complex.add_re, Complex.one_re, Complex.sub_re, Complex.add_im, Complex.one_im,
      zero_add, Complex.sub_im, zero_sub]
    nlinarith
  have hσd {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) : DifferentiableAt ℂ σ z := by
    have h1 : DifferentiableAt ℂ M z :=
      (((differentiableAt_const _).add differentiableAt_id).div
        ((differentiableAt_const _).sub differentiableAt_id) (h1z hz)).const_mul _
    exact ((h1.clog (Complex.mem_slitPlane_iff.2 (Or.inr (hMim hz).ne'))).const_mul k).const_add _
  have hσmem {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) : σ z ∈ U := by
    have h1 := hMim hz
    have h2 : 0 < (M z).arg := by
      refine lt_of_le_of_ne (Complex.arg_nonneg_iff.2 h1.le) fun h => ?_
      exact h1.ne' (Complex.arg_eq_zero_iff.1 h.symm).2
    have h3 : (M z).arg < π := Complex.arg_lt_pi_iff.2 (Or.inr h1.ne')
    have h4 : (σ z).re = p + (q - p) / π * (M z).arg := by
      simp only [hσ, hk_eq, Complex.add_re, Complex.ofReal_re, neg_mul, Complex.neg_re,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_im,
        mul_zero, zero_mul, mul_one, sub_zero, add_zero, zero_sub, neg_neg, Complex.log_im]
    have h5 : 0 < (q - p) / π := div_pos hqp Real.pi_pos
    have h6 : (q - p) / π * π = q - p := div_mul_cancel₀ _ Real.pi_ne_zero
    have h7 := mul_lt_mul_of_pos_left h3 h5
    have h8 := mul_pos h5 h2
    show (σ z).re ∈ Ioo p q
    rw [h4]
    exact ⟨by linarith, by linarith⟩
  have hsim {v : ℂ} (hv : v ∈ U) : 0 < (s v).im := by
    have hv' : v.re ∈ Ioo p q := hv
    have h1 : (c * (v - p)).im = π / (q - p) * (v.re - p) := by
      rw [hc_eq, mul_assoc, Complex.im_ofReal_mul, Complex.I_mul_im, Complex.sub_re,
        Complex.ofReal_re]
    have h2 : 0 < π / (q - p) := div_pos Real.pi_pos hqp
    have h3 : π / (q - p) * (q - p) = π := div_mul_cancel₀ _ hqp.ne'
    have h4 := mul_lt_mul_of_pos_left (show v.re - p < q - p by linarith [hv'.2]) h2
    simp only [hs, Complex.exp_im]
    refine mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi ?_ ?_)
    · rw [h1]; exact mul_pos h2 (by linarith [hv'.1])
    · rw [h1]; linarith
  have hsI {v : ℂ} (hv : v ∈ U) : s v + Complex.I ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp only [Complex.add_im, Complex.I_im, Complex.zero_im] at this
    linarith [hsim hv]
  have hτmem {v : ℂ} (hv : v ∈ U) : τ v ∈ ball (0:ℂ) 1 := by
    have h0 := hsim hv
    rw [mem_ball_zero_iff]
    simp only [hτ]
    rw [norm_div, div_lt_one (norm_pos_iff.2 (hsI hv))]
    have h1 : ‖s v - Complex.I‖ ^ 2 < ‖s v + Complex.I‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.I_re, sub_zero, Complex.sub_im, Complex.I_im,
        Complex.add_re, add_zero, Complex.add_im]
      nlinarith
    exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1
  have hστ {v : ℂ} (hv : v ∈ U) : σ (τ v) = v := by
    have hv' : v.re ∈ Ioo p q := hv
    have h0 := hsI hv
    have h1 : M (τ v) = s v := by
      have h2 : (1:ℂ) - τ v ≠ 0 := h1z (hτmem hv)
      have h3 : 1 + τ v = 2 * s v / (s v + Complex.I) := by
        simp only [hτ]; field_simp; ring
      have h4 : 1 - τ v = 2 * Complex.I / (s v + Complex.I) := by
        simp only [hτ]; field_simp; ring
      simp only [hM, h3, h4]
      have := Complex.I_ne_zero
      field_simp
    have h5 : (c * (v - p)).im = π / (q - p) * (v.re - p) := by
      rw [hc_eq, mul_assoc, Complex.im_ofReal_mul, Complex.I_mul_im, Complex.sub_re,
        Complex.ofReal_re]
    have h6 : 0 < π / (q - p) := div_pos Real.pi_pos hqp
    have h7 : π / (q - p) * (q - p) = π := div_mul_cancel₀ _ hqp.ne'
    have h8 := mul_lt_mul_of_pos_left (show v.re - p < q - p by linarith [hv'.2]) h6
    have h9 : 0 < π / (q - p) * (v.re - p) := mul_pos h6 (by linarith [hv'.1])
    have h10 : Complex.log (s v) = c * (v - p) := by
      simp only [hs]
      refine Complex.log_exp ?_ ?_
      · rw [h5]; linarith [Real.pi_pos]
      · rw [h5]; linarith
    simp only [hσ, h1, h10]
    rw [← mul_assoc, hkc, one_mul]
    ring
  have hτd {v : ℂ} (hv : v ∈ U) : DifferentiableAt ℂ τ v := by
    have h1 : DifferentiableAt ℂ s v :=
      ((differentiableAt_id.sub_const _).const_mul c).cexp
    exact (h1.sub_const _).div (h1.add_const _) (hsI hv)
  have hgσ : DifferentiableOn ℂ (fun z => g (σ z) * deriv σ z) (ball 0 1) := by
    have h1 : DifferentiableOn ℂ σ (ball 0 1) := fun z hz => (hσd hz).differentiableWithinAt
    refine DifferentiableOn.mul ?_ (h1.deriv isOpen_ball)
    exact hg.comp h1 fun z hz => hσmem hz
  obtain ⟨Φ0, hΦ0⟩ := hgσ.isExactOn_ball
  refine ⟨fun v => Φ0 (τ v), fun v hv => ?_⟩
  have h1 := hΦ0 (τ v) (hτmem hv)
  have h2 := (hτd hv).hasDerivAt
  have h3 := h1.comp v h2
  have h4 := ((hσd (hτmem hv)).hasDerivAt).comp v h2
  have h5 : HasDerivAt (σ ∘ τ) 1 v := by
    refine (hasDerivAt_id v).congr_of_eventuallyEq ?_
    filter_upwards [hUo.mem_nhds hv] with u hu
    exact hστ hu
  have h6 := h4.unique h5
  beta_reduce at h3
  rw [hστ hv] at h3
  rw [mul_assoc, h6, mul_one] at h3
  exact h3

/-- A holomorphic function on a strip whose derivative shifts by `I κ` under the period has
an affine mean over the periods of the vertical lines. -/
theorem mean_of_holo {p q : ℝ} (hpq : p < q) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F {z : ℂ | z.re ∈ Ioo p q}) {κ : ℝ}
    (hper : ∀ z ∈ {z : ℂ | z.re ∈ Ioo p q},
      F (z + (2 * π : ℝ) * Complex.I) = F z + Complex.I * κ) :
    ∃ α : ℝ, ∀ x ∈ Ioo p q,
      ∫ y in (0:ℝ)..2 * π, (F (x + y * Complex.I)).re = α + κ * x := by
  set U : Set ℂ := {z : ℂ | z.re ∈ Ioo p q} with hU
  have hUo : IsOpen U := isOpen_Ioo.preimage Complex.continuous_re
  have hUc : Convex ℝ U := (convex_Ioo p q).linear_preimage Complex.reLm
  obtain ⟨X, hX⟩ := strip_primitive hpq hF
  have hsh {z : ℂ} (hz : z ∈ U) : z + (2 * π : ℝ) * Complex.I ∈ U := by
    have : (z + (2 * π : ℝ) * Complex.I).re = z.re := by simp
    show (z + (2 * π : ℝ) * Complex.I).re ∈ Ioo p q
    rw [this]; exact hz
  set D : ℂ → ℂ := fun z => X (z + (2 * π : ℝ) * Complex.I) - X z - Complex.I * κ * z with hD
  have hDd {z : ℂ} (hz : z ∈ U) : HasDerivAt D 0 z := by
    have h1 := (hX _ (hsh hz)).comp_add_const z ((2 * π : ℝ) * Complex.I)
    have h2 := (h1.sub (hX z hz)).sub ((hasDerivAt_id z).const_mul (Complex.I * κ))
    refine h2.congr_deriv ?_
    rw [hper z hz]; ring
  set z0 : ℂ := (((p + q) / 2 : ℝ) : ℂ) with hz0
  have hz0U : z0 ∈ U := by
    show z0.re ∈ Ioo p q
    rw [hz0, Complex.ofReal_re]
    exact ⟨by linarith, by linarith⟩
  have hDc {z : ℂ} (hz : z ∈ U) : D z = D z0 := by
    refine hUo.is_const_of_deriv_eq_zero hUc.isPreconnected
      (fun w hw => (hDd hw).differentiableAt.differentiableWithinAt)
      (fun w hw => (hDd hw).deriv) hz hz0U
  refine ⟨(-Complex.I * D z0).re, fun x hx => ?_⟩
  have hmem (y : ℝ) : (x:ℂ) + y * Complex.I ∈ U := by
    show ((x:ℂ) + y * Complex.I).re ∈ Ioo p q
    have : ((x:ℂ) + y * Complex.I).re = x := by simp
    rw [this]; exact hx
  have hline : Continuous fun y : ℝ => (x:ℂ) + y * Complex.I := by fun_prop
  have hFc : Continuous fun y : ℝ => F (x + y * Complex.I) :=
    hF.continuousOn.comp_continuous hline hmem
  have hderiv (y : ℝ) : HasDerivAt (fun y : ℝ => -Complex.I * X (x + y * Complex.I))
      (F (x + y * Complex.I)) y := by
    have h1 : HasDerivAt (fun y : ℝ => (x:ℂ) + y * Complex.I) Complex.I y := by
      simpa using ((hasDerivAt_id y).ofReal_comp.mul_const Complex.I).const_add (x:ℂ)
    have h2 := ((hX _ (hmem y)).comp y h1).const_mul (-Complex.I)
    refine h2.congr_deriv ?_
    linear_combination -(F (x + y * Complex.I)) * Complex.I_sq
  have h3 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 2 * π)
    (fun y _ => hderiv y) (hFc.intervalIntegrable _ _)
  have h4 : ∫ y in (0:ℝ)..2 * π, F (x + y * Complex.I) = (κ:ℂ) * x + -Complex.I * D z0 := by
    rw [h3, ← hDc (show (x:ℂ) ∈ U by simpa [hU] using hx)]
    simp only [hD, Complex.ofReal_zero, zero_mul, add_zero]
    linear_combination -(κ:ℂ) * x * Complex.I_sq
  have h5 := Complex.reCLM.intervalIntegral_comp_comm
    (hFc.intervalIntegrable (μ := volume) 0 (2 * π))
  simp only [Complex.reCLM_apply] at h5
  rw [h5, h4, Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re, add_comm]

/-- Cauchy-Riemann: a holomorphic function with constant real part on an open convex set is
constant. -/
theorem const_of_re_const {S : Set ℂ} (hS : IsOpen S) (hc : Convex ℝ S) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F S) {r : ℝ} (hr : ∀ z ∈ S, (F z).re = r) :
    ∀ z ∈ S, ∀ w ∈ S, F z = F w := by
  have h0 : ∀ z ∈ S, deriv F z = 0 := by
    intro z hz
    have hd := (hF.differentiableAt (hS.mem_nhds hz)).hasDerivAt
    have h1 : ∀ e : ℂ, (deriv F z * e).re = 0 := by
      intro e
      have h2 : HasDerivAt (fun t : ℝ => z + t * e) e 0 := by
        simpa using ((hasDerivAt_id (0:ℝ)).ofReal_comp.mul_const e).const_add z
      have h3 : HasDerivAt (fun t : ℝ => F (z + t * e)) (deriv F z * e) 0 := by
        have h4 : HasDerivAt F (deriv F z) (z + ((0:ℝ):ℂ) * e) := by simpa using hd
        exact h4.comp (0:ℝ) h2
      have h5 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0:ℝ) h3
      have h6 : HasDerivAt (fun t : ℝ => (F (z + t * e)).re) 0 0 := by
        refine (hasDerivAt_const (0:ℝ) r).congr_of_eventuallyEq ?_
        have h7 : Continuous fun t : ℝ => z + t * e := by fun_prop
        have h8 : (fun t : ℝ => z + t * e) ⁻¹' S ∈ 𝓝 (0:ℝ) :=
          h7.continuousAt.preimage_mem_nhds (by simpa using hS.mem_nhds hz)
        filter_upwards [h8] with t ht
        exact hr _ ht
      exact h5.unique h6
    have h9 := h1 1
    have h10 := h1 Complex.I
    rw [mul_one] at h9
    rw [Complex.mul_I_re] at h10
    exact Complex.ext h9 (by simpa using neg_eq_zero.1 h10)
  intro z hz w hw
  exact hS.is_const_of_deriv_eq_zero hc.isPreconnected hF h0 hz hw

/-- A harmonic function of period `2 π I` on a strip is the real part of a holomorphic
function which shifts by `I κ`. -/
theorem holo_of_harmonic {p q : ℝ} (hpq : p < q) {v : ℂ → ℝ}
    (hv : InnerProductSpace.HarmonicOnNhd v {z : ℂ | z.re ∈ Ioo p q})
    (hper : ∀ z ∈ {z : ℂ | z.re ∈ Ioo p q}, v (z + (2 * π : ℝ) * Complex.I) = v z) :
    ∃ (F : ℂ → ℂ) (κ : ℝ), DifferentiableOn ℂ F {z : ℂ | z.re ∈ Ioo p q} ∧
      (∀ z ∈ {z : ℂ | z.re ∈ Ioo p q}, v z = (F z).re) ∧
      ∀ z ∈ {z : ℂ | z.re ∈ Ioo p q}, F (z + (2 * π : ℝ) * Complex.I) = F z + Complex.I * κ := by
  set U : Set ℂ := {z : ℂ | z.re ∈ Ioo p q} with hU
  have hUo : IsOpen U := isOpen_Ioo.preimage Complex.continuous_re
  have hUc : Convex ℝ U := (convex_Ioo p q).linear_preimage Complex.reLm
  set g : ℂ → ℂ := fun z => fderiv ℝ v z 1 - Complex.I * fderiv ℝ v z Complex.I with hg
  have hgd : DifferentiableOn ℂ g U := fun z hz =>
    (HarmonicAt.analyticAt_complex_partial
      (hv z hz)).differentiableAt.differentiableWithinAt
  obtain ⟨Φ, hΦ⟩ := strip_primitive hpq hgd
  have hsh {z : ℂ} (hz : z ∈ U) : z + (2 * π : ℝ) * Complex.I ∈ U := by
    have : (z + (2 * π : ℝ) * Complex.I).re = z.re := by simp
    show (z + (2 * π : ℝ) * Complex.I).re ∈ Ioo p q
    rw [this]; exact hz
  set z0 : ℂ := (((p + q) / 2 : ℝ) : ℂ) with hz0
  have hz0U : z0 ∈ U := by
    show z0.re ∈ Ioo p q
    rw [hz0, Complex.ofReal_re]
    exact ⟨by linarith, by linarith⟩
  have hvd {z : ℂ} (hz : z ∈ U) : DifferentiableAt ℝ v z :=
    (hv z hz).1.differentiableAt (by norm_num)
  have hre {z : ℂ} (hz : z ∈ U) :
      HasFDerivAt (fun w => v w - (Φ w).re) (0 : ℂ →L[ℝ] ℝ) z := by
    have h1 : HasFDerivAt Φ ((ContinuousLinearMap.toSpanSingleton ℂ (g z)).restrictScalars ℝ) z :=
      (hΦ z hz).hasFDerivAt.restrictScalars ℝ
    have h2 := Complex.reCLM.hasFDerivAt.comp z h1
    have h3 := (hvd hz).hasFDerivAt.sub h2
    refine h3.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun e => ?_
    have h4 : e = (e.re : ℝ) • (1:ℂ) + (e.im : ℝ) • Complex.I := by
      simp [Complex.real_smul]
    have h5 : fderiv ℝ v z e = e.re * fderiv ℝ v z 1 + e.im * fderiv ℝ v z Complex.I := by
      conv_lhs => rw [h4]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have h6 : (e * g z).re = e.re * fderiv ℝ v z 1 + e.im * fderiv ℝ v z Complex.I := by
      simp [hg, Complex.mul_re]
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
      smul_eq_mul, Complex.reCLM_apply, ContinuousLinearMap.zero_apply]
    rw [h5, h6, sub_self]
  set c : ℝ := v z0 - (Φ z0).re with hc
  have hconst {z : ℂ} (hz : z ∈ U) : v z - (Φ z).re = c := by
    refine hUo.is_const_of_fderiv_eq_zero (𝕜 := ℝ) hUc.isPreconnected
      (fun w hw => (hre hw).differentiableAt.differentiableWithinAt)
      (fun w hw => (hre hw).fderiv) hz hz0U
  set Fn : ℂ → ℂ := fun z => Φ z + c with hFn
  have hFd : DifferentiableOn ℂ Fn U := fun z hz =>
    ((hΦ z hz).differentiableAt.add_const _).differentiableWithinAt
  have hvF : ∀ z ∈ U, v z = (Fn z).re := by
    intro z hz
    have := hconst hz
    simp only [hFn, Complex.add_re, Complex.ofReal_re]
    linarith
  have hgper {z : ℂ} (hz : z ∈ U) : g (z + (2 * π : ℝ) * Complex.I) = g z := by
    have h1 : (fun w => v (w + (2 * π : ℝ) * Complex.I)) =ᶠ[𝓝 z] v := by
      filter_upwards [hUo.mem_nhds hz] with w hw
      exact hper w hw
    have h2 := h1.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp_add_right] at h2
    simp only [hg, h2]
  set D : ℂ → ℂ := fun z => Φ (z + (2 * π : ℝ) * Complex.I) - Φ z with hD
  have hDd {z : ℂ} (hz : z ∈ U) : HasDerivAt D 0 z := by
    have h1 := (hΦ _ (hsh hz)).comp_add_const z ((2 * π : ℝ) * Complex.I)
    have h2 := h1.sub (hΦ z hz)
    refine h2.congr_deriv ?_
    rw [hgper hz, sub_self]
  have hDc {z : ℂ} (hz : z ∈ U) : D z = D z0 := by
    refine hUo.is_const_of_deriv_eq_zero hUc.isPreconnected
      (fun w hw => (hDd hw).differentiableAt.differentiableWithinAt)
      (fun w hw => (hDd hw).deriv) hz hz0U
  have hDre : (D z0).re = 0 := by
    have h1 := hconst hz0U
    have h2 := hconst (hsh hz0U)
    rw [hper z0 hz0U] at h2
    simp only [hD, Complex.sub_re]
    linarith
  have hDI : D z0 = Complex.I * ((D z0).im : ℂ) := by
    apply Complex.ext
    · simp [hDre]
    · simp
  refine ⟨Fn, (D z0).im, hFd, hvF, fun z hz => ?_⟩
  have h1 := hDc hz
  simp only [hD] at h1 hDI ⊢
  simp only [hFn]
  linear_combination h1 + hDI

end MeanTools3

section MeanGeo
open IGBlueprint.Lib.N79_2

/-! ### Geometry of a marked cut -/

lemma mean_chart (J : AnnularCut) (hJ : J.marked) :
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

lemma strip_shift {m : ℝ} {w : ℂ} (hw : w ∈ strip m) (c : ℝ) :
    w + (c:ℂ) * Complex.I ∈ strip m := by
  have : (w + (c:ℂ) * Complex.I).re = w.re := by simp
  show (w + (c:ℂ) * Complex.I).re ∈ Ioo 0 m
  rw [this]; exact hw

/-- Moving the base point of the strip along the edge. -/
lemma tendsto_shift {m c y : ℝ} :
    Tendsto (fun w : ℂ => w + (c:ℂ) * Complex.I) (𝓝[strip m] ((m:ℂ) + y * Complex.I))
      (𝓝[strip m] ((m:ℂ) + (y + c : ℝ) * Complex.I)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have hc : Continuous fun w : ℂ => w + (c:ℂ) * Complex.I := by fun_prop
    have h : Tendsto (fun w : ℂ => w + (c:ℂ) * Complex.I) (𝓝 ((m:ℂ) + y * Complex.I))
        (𝓝 ((m:ℂ) + y * Complex.I + c * Complex.I)) := hc.tendsto _
    have e : (m:ℂ) + y * Complex.I + c * Complex.I = (m:ℂ) + (y + c : ℝ) * Complex.I := by
      push_cast; ring
    rw [e] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with w hw
    exact strip_shift hw c

variable (J : AnnularCut)

lemma cut_read (hJ : J.marked) {w : ℂ} (hw : w ∈ strip J.modulus) :
    J.diskLog w ∈ D ∧ J.outer.diskChart (pt (J.diskLog w)) = J.logPoint w ∧
      J.logPoint w ∈ J.region := by
  have hbij : BijOn J.map (pt '' AnnularCut.ring J.modulus) J.region := hJ.2.2.2.2.1.1.2.2.1
  have h1 : pt (Complex.exp (w - (J.modulus:ℂ))) ∈ pt '' AnnularCut.ring J.modulus :=
    mem_image_of_mem _ (exp_mem_ringSet hw)
  have h2 : J.logPoint w ∈ J.region := hbij.mapsTo h1
  have hc : BijOn J.outer.diskChart disc J.outer.region := hJ.1.2.2.2.1.1.2.2.1
  have h3 : ∃ x, x ∈ disc ∧ J.outer.diskChart x = J.logPoint w := hc.surjOn h2.1
  have h4 := Classical.epsilon_spec h3
  have hpole : pole ∉ J.outer.region := fun h =>
    connectedComponentIn_subset _ _ h (Or.inl ⟨1, unitInterval.one_mem, hJ.1.1⟩)
  have h5 : pt (value (J.logPoint w)) = J.logPoint w :=
    IGBlueprint.Lib.N79_2.pt_value (fun h => hpole (h ▸ h2.1))
  obtain ⟨u, hu, hx⟩ := h4.1
  have h6 : J.diskLog w = u := by
    show value (InverseOn J.outer.diskChart disc (pt (value (J.logPoint w)))) = u
    rw [h5]
    unfold InverseOn
    rw [← hx]
    rfl
  refine ⟨h6 ▸ hu, ?_, h2⟩
  rw [h6, hx]
  exact h4.2

lemma diskLog_inj (hJ : J.marked) {w w' : ℂ} (hw : w ∈ strip J.modulus)
    (hw' : w' ∈ strip J.modulus) (h : J.diskLog w = J.diskLog w') :
    ∃ j : ℤ, w' = w + ((2 * π * j : ℝ) : ℂ) * Complex.I := by
  have hbij : BijOn J.map (pt '' AnnularCut.ring J.modulus) J.region := hJ.2.2.2.2.1.1.2.2.1
  have h1 : J.logPoint w' = J.logPoint w := by
    rw [← (cut_read J hJ hw).2.1, ← (cut_read J hJ hw').2.1, h]
  have h2 := hbij.injOn (mem_image_of_mem _ (exp_mem_ringSet hw'))
    (mem_image_of_mem _ (exp_mem_ringSet hw)) h1
  have h3 : Complex.exp (w' - (J.modulus:ℂ)) = Complex.exp (w - (J.modulus:ℂ)) :=
    OnePoint.coe_injective h2
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h3
  refine ⟨n, ?_⟩
  push_cast
  linear_combination hn

lemma diskLog_periodic (w : ℂ) (j : ℤ) :
    J.diskLog (w + ((2 * π * j : ℝ) : ℂ) * Complex.I) = J.diskLog w := by
  have h : Complex.exp (w + ((2 * π * j : ℝ) : ℂ) * Complex.I - (J.modulus:ℂ)) =
      Complex.exp (w - (J.modulus:ℂ)) := by
    refine Complex.exp_eq_exp_iff_exists_int.2 ⟨j, ?_⟩
    push_cast; ring
  unfold AnnularCut.diskLog AnnularCut.logPoint
  rw [h]

lemma diskLog_add (w : ℂ) :
    J.diskLog (w + ((2 * π : ℝ) : ℂ) * Complex.I) = J.diskLog w := by
  have := diskLog_periodic J w 1
  simpa using this

lemma diskLog_surj (hJ : J.marked) {u : ℂ} (hu : u ∈ points (diskWin J)) :
    ∃ w ∈ strip J.modulus, J.diskLog w = u := by
  have h1 := ((mean_chart J hJ).1 u).1 hu
  have hbij : BijOn J.map (pt '' AnnularCut.ring J.modulus) J.region := hJ.2.2.2.2.1.1.2.2.1
  obtain ⟨z', ⟨z, hz, rfl⟩, hz'⟩ := hbij.surjOn h1.2
  have hz0 : 0 < ‖z‖ := (Real.exp_pos _).trans hz.1
  set w : ℂ := (J.modulus:ℂ) + Complex.log z with hwdef
  have hw : w ∈ strip J.modulus := by
    have hre : w.re = J.modulus + Real.log ‖z‖ := by
      simp [hwdef, Complex.log_re]
    have h2 : -J.modulus < Real.log ‖z‖ := by
      have := Real.log_lt_log (Real.exp_pos _) hz.1
      rwa [Real.log_exp] at this
    have h3 : Real.log ‖z‖ < 0 := Real.log_neg hz0 hz.2
    show w.re ∈ Ioo 0 J.modulus
    rw [hre]
    exact ⟨by linarith, by linarith⟩
  have he : Complex.exp (w - (J.modulus:ℂ)) = z := by
    rw [hwdef, add_sub_cancel_left, Complex.exp_log (norm_pos_iff.1 hz0)]
  have hl : J.logPoint w = J.outer.diskChart (pt u) := by
    unfold AnnularCut.logPoint
    rw [he]; exact hz'
  refine ⟨w, hw, ?_⟩
  have h4 := cut_read J hJ hw
  have hc : BijOn J.outer.diskChart disc J.outer.region := hJ.1.2.2.2.1.1.2.2.1
  have h5 := hc.injOn (show pt (J.diskLog w) ∈ disc from ⟨_, h4.1, rfl⟩)
    (show pt u ∈ disc from ⟨_, h1.1, rfl⟩) (h4.2.1.trans hl)
  exact OnePoint.coe_injective h5

lemma edge_facts (hJ : J.marked) :
    DifferentiableOn ℂ J.diskLog (strip J.modulus) ∧
    (∀ w ∈ strip J.modulus, J.diskLog w ≠ 0 ∧ ‖J.diskLog w‖ < 1) ∧
    DifferentiableOn ℂ J.diskLift (strip J.modulus) ∧
    (∀ w ∈ strip J.modulus, Complex.exp (J.diskLift w) = J.diskLog w) ∧
    Tendsto J.diskLift (𝓝[strip J.modulus] (J.modulus:ℂ)) (𝓝 0) ∧
    Continuous J.edgeAngle ∧ StrictMono J.edgeAngle ∧ J.edgeAngle 0 = 0 ∧
    (∀ y ∈ Ioo 0 (2 * π), J.edgeAngle y ∈ Ioo 0 (2 * π)) ∧
    ∀ y : ℝ, Tendsto J.diskLog (𝓝[strip J.modulus] ((J.modulus:ℂ) + y * Complex.I))
      (𝓝 (Complex.exp ((J.edgeAngle y : ℂ) * Complex.I))) := by
  have hm : 0 < J.modulus := hJ.2.2.2.1
  have ho := hJ.1
  have hc : Extended J.outer.diskChart disc J.outer.region := ho.2.2.2.1
  obtain ⟨e, hg, hs⟩ := hJ.2.2.2.2.2.2.2.1
  have h0 : pt 0 ∈ J.fill := by
    have h := pt_zero_mem_fill hg J.time
    rw [← hs.1] at h
    exact h
  have h0' : J.outer.diskChart (pt 0) ∉ J.region := by
    rw [ho.2.2.1]
    exact fun h => h.2 h0
  have hp := pole_not_mem_region (d := J.outer.paths.2) ho.1 (pt 0)
  have hA := stripDisk_props hJ.2.2.2.2.1 hc (show J.region ⊆ J.outer.region from sdiff_subset)
    h0' hp
  have hB := stripDisk_edge hm hJ.2.2.2.2.1 hc (show J.region ⊆ J.outer.region from sdiff_subset)
    h0' hp hJ.2.2.2.2.2.2.2.2.1 hJ.2.2.2.2.2.2.2.2.2.2 _ rfl
  have hC := hB.2 J.edgeAngle rfl
  exact ⟨hA.1, fun w hw => ⟨hA.2.1 w hw, hA.2.2 w hw⟩, hB.1.1, hB.1.2.1, hB.1.2.2,
    hC.1, hC.2.1, hC.2.2.1, hC.2.2.2.1, hC.2.2.2.2⟩

/-- The reflection of the logarithm of the disk coordinate at the outer edge. -/
lemma edge_reflect (hJ : J.marked) (y : ℝ) :
    ∃ δ > 0, ∃ E : ℂ → ℂ, DifferentiableOn ℂ E (ball ((J.modulus:ℂ) + y * Complex.I) δ) ∧
      EqOn E J.diskLift (ball ((J.modulus:ℂ) + y * Complex.I) δ ∩ strip J.modulus) ∧
      (∀ v ∈ ball ((J.modulus:ℂ) + y * Complex.I) δ, J.modulus ≤ v.re → 0 ≤ (E v).re) ∧
      E ((J.modulus:ℂ) + y * Complex.I) = (J.edgeAngle y : ℂ) * Complex.I ∧
      (deriv E ((J.modulus:ℂ) + y * Complex.I)).im = 0 ∧
      0 < (deriv E ((J.modulus:ℂ) + y * Complex.I)).re := by
  have hm : 0 < J.modulus := hJ.2.2.2.1
  obtain ⟨hdd, hdn, hld, hle, hl0, hec, hem, he0, heI, het⟩ := edge_facts J hJ
  set m := J.modulus with hmdef
  have hrm {w : ℂ} (hw : w ∈ strip m) : (m:ℂ) - w ∈ strip m := by
    have h1 : ((m:ℂ) - w).re = m - w.re := by simp
    show ((m:ℂ) - w).re ∈ Ioo 0 m
    rw [h1]
    exact ⟨by linarith [hw.2], by linarith [hw.1]⟩
  have hmod (t : ℝ) : Tendsto (fun w => ‖J.diskLog ((m:ℂ) - w)‖)
      (𝓝[strip m] ((t:ℂ) * Complex.I)) (𝓝 1) := by
    have h1 : Tendsto (fun w : ℂ => (m:ℂ) - w) (𝓝[strip m] ((t:ℂ) * Complex.I))
        (𝓝[strip m] ((m:ℂ) + ((-t : ℝ) : ℂ) * Complex.I)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h := (continuous_const.sub continuous_id : Continuous fun w : ℂ => (m:ℂ) - w).tendsto
          ((t:ℂ) * Complex.I)
        have e : (m:ℂ) - (t:ℂ) * Complex.I = (m:ℂ) + ((-t : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        simp only [Pi.sub_apply, id_eq, e] at h
        exact h.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with w hw
        exact hrm hw
    have h2 := ((het (-t)).comp h1).norm
    rw [Complex.norm_exp_ofReal_mul_I] at h2
    exact h2
  have hLd : DifferentiableOn ℂ (fun w => J.diskLift ((m:ℂ) - w)) (strip m) :=
    hld.comp (differentiableOn_id.const_sub _) fun w hw => hrm hw
  obtain ⟨δ, hδ, H, hHd, hHe, hHs, hHb⟩ := left_reflect hm (G := fun w => J.diskLog ((m:ℂ) - w))
    (L := fun w => J.diskLift ((m:ℂ) - w)) hLd (fun w hw => hle _ (hrm hw))
    (fun w hw => (hdn _ (hrm hw)).2) hmod (-y)
  set c : ℂ := (m:ℂ) + y * Complex.I with hc
  have hball {v : ℂ} (hv : v ∈ ball c δ) : (m:ℂ) - v ∈ ball (((-y : ℝ) : ℂ) * Complex.I) δ := by
    rw [mem_ball, dist_eq_norm] at hv ⊢
    have : (m:ℂ) - v - ((-y : ℝ) : ℂ) * Complex.I = -(v - c) := by rw [hc]; push_cast; ring
    rw [this, norm_neg]; exact hv
  set E : ℂ → ℂ := fun v => H ((m:ℂ) - v) with hE
  have hEd : DifferentiableOn ℂ E (ball c δ) :=
    hHd.comp (differentiableOn_id.const_sub _) fun v hv => hball hv
  have hEe : EqOn E J.diskLift (ball c δ ∩ strip m) := by
    intro v hv
    have := hHe ⟨hball hv.1, hrm hv.2⟩
    simp only [sub_sub_cancel] at this
    exact this
  have hcc : (m:ℂ) - c = ((-y : ℝ) : ℂ) * Complex.I := by rw [hc]; push_cast; ring
  have hcb : c ∈ ball c δ := mem_ball_self hδ
  have hHc := hHb (-y) (mem_ball_self hδ)
  have hEc : DifferentiableAt ℂ E c := hEd.differentiableAt (isOpen_ball.mem_nhds hcb)
  have hne : (𝓝[strip m] c).NeBot := neBot_edge hm y
  have hlim : Tendsto J.diskLift (𝓝[strip m] c) (𝓝 (E c)) := by
    refine (hEc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hcb)]
      with v h1 h2
    exact hEe ⟨h2, h1⟩
  have hea : J.edgeAngle y = (E c).im := by
    show (limUnder (𝓝[strip m] c) J.diskLift).im = _
    rw [hlim.limUnder_eq]
  have hEre : (E c).re = 0 := by
    simp only [hE, hcc]; exact hHc.1
  have hder : deriv E c = -deriv H (((-y : ℝ) : ℂ) * Complex.I) := by
    have := deriv_comp_const_sub H (m:ℂ) c
    rw [hcc] at this
    exact this
  refine ⟨δ, hδ, E, hEd, hEe, fun v hv hvm => ?_, ?_, ?_, ?_⟩
  · refine hHs _ (hball hv) ?_
    have : ((m:ℂ) - v).re = m - v.re := by simp
    rw [this]; linarith
  · apply Complex.ext
    · simp [hEre]
    · simp [hea]
  · rw [hder, Complex.neg_im, hHc.2.1, neg_zero]
  · rw [hder, Complex.neg_re]
    linarith [hHc.2.2]

lemma lift_edge (hJ : J.marked) (y : ℝ) :
    Tendsto J.diskLift (𝓝[strip J.modulus] ((J.modulus:ℂ) + y * Complex.I))
      (𝓝 ((J.edgeAngle y : ℂ) * Complex.I)) := by
  obtain ⟨δ, hδ, E, hEd, hEe, -, hEc, -, -⟩ := edge_reflect J hJ y
  have hcb := mem_ball_self (x := (J.modulus:ℂ) + y * Complex.I) hδ
  have h := (hEd.differentiableAt (isOpen_ball.mem_nhds hcb)).continuousAt.tendsto
  rw [hEc] at h
  refine (h.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hcb)]
    with v h1 h2
  exact hEe ⟨h2, h1⟩

lemma edge_two_pi (hJ : J.marked) : J.edgeAngle (2 * π) = 2 * π := by
  have hm : 0 < J.modulus := hJ.2.2.2.1
  obtain ⟨hdd, hdn, hld, hle, hl0, hec, hem, he0, heI, het⟩ := edge_facts J hJ
  have h1 : Tendsto J.diskLog (𝓝[strip J.modulus] ((J.modulus:ℂ) + (0:ℝ) * Complex.I))
      (𝓝 (Complex.exp ((J.edgeAngle (2 * π) : ℂ) * Complex.I))) := by
    have h := (het (0 + 2 * π)).comp (tendsto_shift (m := J.modulus) (c := 2 * π) (y := 0))
    rw [zero_add] at h
    exact h.congr fun w => diskLog_add J w
  have hne := neBot_edge hm 0
  have h2 := tendsto_nhds_unique h1 (het 0)
  rw [he0, Complex.ofReal_zero, zero_mul, Complex.exp_zero] at h2
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h2
  have h3 : J.edgeAngle (2 * π) = n * (2 * π) := by
    have := congrArg Complex.im hn
    simpa using this
  have hπ := Real.pi_pos
  have h4 : 0 < J.edgeAngle (2 * π) := by
    have := hem (show (0:ℝ) < 2 * π by positivity)
    rwa [he0] at this
  have h5 : J.edgeAngle (2 * π) ≤ 2 * π := by
    have hclos : (2 * π) ∈ closure (Ioo 0 (2 * π)) := by
      rw [closure_Ioo (by positivity)]
      exact ⟨by positivity, le_refl _⟩
    have hsub : Ioo (0:ℝ) (2 * π) ⊆ J.edgeAngle ⁻¹' Iic (2 * π) := fun y hy => (heI y hy).2.le
    exact closure_minimal hsub (isClosed_Iic.preimage hec) hclos
  have h6 : (0:ℝ) < n := by
    by_contra h
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) (show (0:ℝ) ≤ 2 * π by positivity)
    linarith
  have h7 : (n:ℝ) ≤ 1 := by
    by_contra h
    have := mul_lt_mul_of_pos_right (not_le.1 h) (show (0:ℝ) < 2 * π by positivity)
    linarith
  have h8 : n = 1 := by
    have a : 0 < n := by exact_mod_cast h6
    have b : n ≤ 1 := by exact_mod_cast h7
    omega
  rw [h3, h8]; simp

/-- Two branches of the logarithm on the strip differ by a constant. -/
lemma log_const {m : ℝ} {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f (strip m))
    (hg : DifferentiableOn ℂ g (strip m))
    (h : ∀ w ∈ strip m, Complex.exp (f w) = Complex.exp (g w)) :
    ∀ w ∈ strip m, ∀ w' ∈ strip m, f w - g w = f w' - g w' := by
  have hd := hf.sub hg
  have hre : ∀ w ∈ strip m, (f w - g w).re = 0 := by
    intro w hw
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (h w hw)
    rw [hn]
    simp
  have him : ∀ w ∈ strip m, ∃ k : ℤ, (f w - g w).im = k * (2 * π) := by
    intro w hw
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (h w hw)
    refine ⟨n, ?_⟩
    rw [hn]
    simp
  intro w hw w' hw'
  exact const_of_re_const (isOpen_strip m) (convex_strip m) hd hre w hw w' hw'

lemma lift_add (hJ : J.marked) {w : ℂ} (hw : w ∈ strip J.modulus) :
    J.diskLift (w + ((2 * π : ℝ) : ℂ) * Complex.I) =
      J.diskLift w + ((2 * π : ℝ) : ℂ) * Complex.I := by
  have hm : 0 < J.modulus := hJ.2.2.2.1
  obtain ⟨hdd, hdn, hld, hle, hl0, hec, hem, he0, heI, het⟩ := edge_facts J hJ
  set f : ℂ → ℂ := fun w => J.diskLift (w + ((2 * π : ℝ) : ℂ) * Complex.I) with hf
  have hfd : DifferentiableOn ℂ f (strip J.modulus) :=
    hld.comp (differentiableOn_id.add_const _) fun w hw => strip_shift hw _
  have he : ∀ w ∈ strip J.modulus, Complex.exp (f w) = Complex.exp (J.diskLift w) := by
    intro w hw
    rw [hle w hw, hf]
    simp only
    rw [hle _ (strip_shift hw _), diskLog_add]
  have hne := neBot_edge hm 0
  have h1 : Tendsto (fun w => f w - J.diskLift w)
      (𝓝[strip J.modulus] ((J.modulus:ℂ) + (0:ℝ) * Complex.I))
      (𝓝 (((2 * π : ℝ) : ℂ) * Complex.I - 0)) := by
    have h2 := (lift_edge J hJ (0 + 2 * π)).comp
      (tendsto_shift (m := J.modulus) (c := 2 * π) (y := 0))
    rw [zero_add, edge_two_pi J hJ] at h2
    refine h2.sub ?_
    simpa using hl0
  have h3 : Tendsto (fun w => f w - J.diskLift w)
      (𝓝[strip J.modulus] ((J.modulus:ℂ) + (0:ℝ) * Complex.I))
      (𝓝 (f w - J.diskLift w)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with v hv
    exact log_const hfd hld he w hw v hv
  have h4 := tendsto_nhds_unique h3 h1
  rw [sub_zero] at h4
  simp only [hf] at h4
  linear_combination h4

lemma lift_deriv_ne (hJ : J.marked) {w : ℂ} (hw : w ∈ strip J.modulus) :
    deriv J.diskLift w ≠ 0 := by
  obtain ⟨hdd, hdn, hld, hle, hl0, hec, hem, he0, heI, het⟩ := edge_facts J hJ
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 (isOpen_strip J.modulus) w hw
  have hπ := Real.pi_gt_three
  refine QuantumZipper.CA.deriv_ne_zero_of_injOn (U := ball w (min r 1)) isOpen_ball
    (hld.mono ((ball_subset_ball (min_le_left _ _)).trans hsub)) ?_
    (mem_ball_self (lt_min hr one_pos))
  intro a ha b hb hab
  have has := (ball_subset_ball (min_le_left _ _)).trans hsub ha
  have hbs := (ball_subset_ball (min_le_left _ _)).trans hsub hb
  have h1 : J.diskLog a = J.diskLog b := by rw [← hle a has, ← hle b hbs, hab]
  obtain ⟨j, hj⟩ := diskLog_inj J hJ has hbs h1
  have h2 : dist b a < 2 := by
    have h3 := dist_triangle b w a
    have h4 := (mem_ball.1 ha).trans_le (min_le_right r 1)
    have h5 := (mem_ball.1 hb).trans_le (min_le_right r 1)
    rw [dist_comm w a] at h3
    linarith
  have h6 : j = 0 := by
    by_contra h0
    have h7 : (1:ℝ) ≤ |(j:ℝ)| := by
      have := Int.one_le_abs h0
      exact_mod_cast this
    rw [dist_eq_norm, hj, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * π)] at h2
    have := mul_le_mul_of_nonneg_left h7 (show (0:ℝ) ≤ 2 * π by positivity)
    linarith
  rw [h6] at hj
  simpa using hj.symm

lemma lift_deriv_add (hJ : J.marked) {w : ℂ} (hw : w ∈ strip J.modulus) :
    deriv J.diskLift (w + ((2 * π : ℝ) : ℂ) * Complex.I) = deriv J.diskLift w := by
  have h : (fun v => J.diskLift (v + ((2 * π : ℝ) : ℂ) * Complex.I)) =ᶠ[𝓝 w]
      fun v => J.diskLift v + ((2 * π : ℝ) : ℂ) * Complex.I := by
    filter_upwards [(isOpen_strip J.modulus).mem_nhds hw] with v hv
    exact lift_add J hJ hv
  have h1 := h.deriv_eq
  rwa [deriv_comp_add_const, deriv_add_const] at h1

/-- At every height of the outer edge the derivative of the logarithm has a positive limit. -/
lemma deriv_edge (hJ : J.marked) (y : ℝ) :
    ∃ d : ℝ, 0 < d ∧ Tendsto (deriv J.diskLift)
      (𝓝[strip J.modulus] ((J.modulus:ℂ) + y * Complex.I)) (𝓝 (d:ℂ)) := by
  obtain ⟨δ, hδ, E, hEd, hEe, -, -, him, hre⟩ := edge_reflect J hJ y
  set c : ℂ := (J.modulus:ℂ) + y * Complex.I with hc
  have hcb : c ∈ ball c δ := mem_ball_self hδ
  refine ⟨(deriv E c).re, hre, ?_⟩
  have h0 : ((deriv E c).re : ℂ) = deriv E c :=
    Complex.ext (by simp) (by simp [him])
  rw [h0]
  have h1 : ContinuousAt (deriv E) c :=
    ((hEd.analyticOnNhd isOpen_ball).deriv c hcb).continuousAt
  refine (h1.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hcb)]
    with v h2 h3
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [(isOpen_ball.inter (isOpen_strip J.modulus)).mem_nhds ⟨h3, h2⟩] with u hu
  exact hEe hu

/-- A continuous logarithm of the derivative, real on the outer edge. -/
lemma log_deriv (hJ : J.marked) :
    ∃ (L : ℂ → ℂ) (d0 : ℝ), 0 < d0 ∧ DifferentiableOn ℂ L (strip J.modulus) ∧
      (∀ w ∈ strip J.modulus, Complex.exp (L w) * d0 = deriv J.diskLift w) ∧
      (∀ w ∈ strip J.modulus, L (w + ((2 * π : ℝ) : ℂ) * Complex.I) = L w) ∧
      (∀ y : ℝ, ∃ t : ℝ, Tendsto L
        (𝓝[strip J.modulus] ((J.modulus:ℂ) + y * Complex.I)) (𝓝 (t:ℂ))) ∧
      ∀ w ∈ strip J.modulus, J.diskTurn w = (L w).im := by
  have hm : 0 < J.modulus := hJ.2.2.2.1
  obtain ⟨hdd, hdn, hld, hle, hl0, hec, hem, he0, heI, het⟩ := edge_facts J hJ
  set m := J.modulus with hmdef
  have hdiffd : DifferentiableOn ℂ (deriv J.diskLift) (strip m) := hld.deriv (isOpen_strip m)
  obtain ⟨d0, hd0, hd0t⟩ := deriv_edge J hJ 0
  have hm0 : ((m:ℂ) + (0:ℝ) * Complex.I) = (m:ℂ) := by simp
  rw [← hmdef, hm0] at hd0t
  have hd0' : (d0:ℂ) ≠ 0 := by exact_mod_cast hd0.ne'
  set g : ℂ → ℂ := fun w => deriv J.diskLift w / d0 with hg
  have hgd : DifferentiableOn ℂ g (strip m) := hdiffd.div_const _
  have hg0 : ∀ w ∈ strip m, g w ≠ 0 := fun w hw => div_ne_zero (lift_deriv_ne J hJ hw) hd0'
  have hg1 : Tendsto g (𝓝[strip m] (m:ℂ)) (𝓝 1) := by
    have := hd0t.div_const (d0:ℂ)
    rwa [div_self hd0'] at this
  obtain ⟨L, hLd, hLe, hL0⟩ := exists_strip_lift hm hgd hg0 hg1
  have hLder : ∀ w ∈ strip m, Complex.exp (L w) * d0 = deriv J.diskLift w := by
    intro w hw
    rw [hLe w hw]
    exact div_mul_cancel₀ _ hd0'
  -- the limits on the edge
  have hE : ∀ y : ℝ, ∃ δ > 0, ∃ κ : ℝ, ∀ y' : ℝ, |y' - y| < δ →
      ∃ t : ℝ, Tendsto L (𝓝[strip m] ((m:ℂ) + y' * Complex.I)) (𝓝 ((t:ℂ) + κ * Complex.I)) := by
    intro y
    obtain ⟨δ, hδ, E, hEd, hEe, -, -, him, hre⟩ := edge_reflect J hJ y
    rw [← hmdef] at hEd hEe him hre
    set c : ℂ := (m:ℂ) + y * Complex.I with hc
    have hcb : c ∈ ball c δ := mem_ball_self hδ
    have hEa := hEd.analyticOnNhd isOpen_ball
    have h1 : ContinuousAt (deriv E) c := (hEa.deriv c hcb).continuousAt
    have h2 : ∀ᶠ v in 𝓝 c, v ∈ ball c δ ∧ 0 < (deriv E v).re := by
      refine Filter.Eventually.and (isOpen_ball.mem_nhds hcb) ?_
      exact (Complex.continuous_re.continuousAt.comp h1).eventually (eventually_gt_nhds hre)
    obtain ⟨r, hr, hrsub⟩ := Metric.eventually_nhds_iff_ball.1 h2
    set S : Set ℂ := ball c r ∩ strip m with hS
    have hSo : IsOpen S := isOpen_ball.inter (isOpen_strip m)
    have hSc : Convex ℝ S := (convex_ball c r).inter (convex_strip m)
    set ℓ : ℂ → ℂ := fun v => Complex.log (deriv E v / d0) with hℓ
    have hslit {v : ℂ} (hv : v ∈ ball c r) : deriv E v / d0 ∈ Complex.slitPlane := by
      refine Complex.mem_slitPlane_iff.2 (Or.inl ?_)
      rw [Complex.div_ofReal_re]
      exact div_pos (hrsub v hv).2 hd0
    have hℓd : DifferentiableOn ℂ ℓ S := fun v hv =>
      (((hEa.deriv v (hrsub v hv.1).1).differentiableAt.div_const _).clog
        (hslit hv.1)).differentiableWithinAt
    have hderiv : ∀ v ∈ S, deriv J.diskLift v = deriv E v := by
      intro v hv
      refine Filter.EventuallyEq.deriv_eq ?_
      filter_upwards [(isOpen_ball.inter (isOpen_strip m)).mem_nhds
        ⟨(hrsub v hv.1).1, hv.2⟩] with u hu
      exact (hEe hu).symm
    have hexp : ∀ v ∈ S, Complex.exp (L v) = Complex.exp (ℓ v) := by
      intro v hv
      rw [hLe v hv.2, hℓ]
      simp only
      rw [Complex.exp_log (Complex.slitPlane_ne_zero (hslit hv.1)), hg]
      simp only
      rw [hderiv v hv]
    have hsre : ∀ v ∈ S, (L v - ℓ v).re = 0 := by
      intro v hv
      obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (hexp v hv)
      rw [hn]
      simp
    have hcS : ∃ v0, v0 ∈ S := by
      have := neBot_edge hm y
      have h3 : S ∈ 𝓝[strip m] c :=
        inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds c hr)) self_mem_nhdsWithin
      exact Filter.nonempty_of_mem h3
    obtain ⟨v0, hv0⟩ := hcS
    have hconst : ∀ v ∈ S, L v - ℓ v = L v0 - ℓ v0 := fun v hv =>
      const_of_re_const hSo hSc ((hLd.mono inter_subset_right).sub hℓd) hsre v hv v0 hv0
    refine ⟨r, hr, (L v0 - ℓ v0).im, fun y' hy' => ?_⟩
    set c' : ℂ := (m:ℂ) + y' * Complex.I with hc'
    have hc'b : c' ∈ ball c r := by
      rw [mem_ball, dist_eq_norm]
      have : c' - c = ((y' - y : ℝ) : ℂ) * Complex.I := by rw [hc, hc']; push_cast; ring
      rw [this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      exact hy'
    have hne := neBot_edge hm y'
    have hSn : S ∈ 𝓝[strip m] c' :=
      inter_mem (mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hc'b)) self_mem_nhdsWithin
    have hEc' : ContinuousAt (deriv E) c' := (hEa.deriv c' (hrsub c' hc'b).1).continuousAt
    obtain ⟨d', hd', hd't⟩ := deriv_edge J hJ y'
    rw [← hmdef, ← hc'] at hd't
    have h4 : Tendsto (deriv J.diskLift) (𝓝[strip m] c') (𝓝 (deriv E c')) := by
      refine (hEc'.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [hSn] with v hv
      exact (hderiv v hv).symm
    have h5 : deriv E c' = (d':ℂ) := tendsto_nhds_unique h4 hd't
    have hℓc : ContinuousAt ℓ c' :=
      ((hEc'.div_const _).clog (hslit hc'b))
    have h6 : ℓ c' = (Real.log (d' / d0) : ℂ) := by
      simp only [hℓ, h5]
      rw [← Complex.ofReal_div, Complex.ofReal_log (div_nonneg hd'.le hd0.le)]
    refine ⟨Real.log (d' / d0), ?_⟩
    have h7 : L v0 - ℓ v0 = ((L v0 - ℓ v0).im : ℂ) * Complex.I := by
      apply Complex.ext
      · have := hsre v0 hv0
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im,
          Complex.I_im, mul_one, sub_self]
        exact this
      · simp
    have h8 := (hℓc.tendsto.mono_left (nhdsWithin_le_nhds (s := strip m))).add_const
      (L v0 - ℓ v0)
    rw [h6] at h8
    rw [← h7]
    refine h8.congr' ?_
    filter_upwards [hSn] with v hv
    rw [← hconst v hv]; ring
  choose δ hδ κ hκ using hE
  have hκlc : IsLocallyConstant κ := by
    refine (IsLocallyConstant.iff_eventually_eq κ).2 fun y => ?_
    filter_upwards [Metric.ball_mem_nhds y (hδ y)] with y' hy'
    rw [Metric.mem_ball, Real.dist_eq] at hy'
    have hne := neBot_edge hm y'
    obtain ⟨t1, h1⟩ := hκ y y' hy'
    obtain ⟨t2, h2⟩ := hκ y' y' (by rw [sub_self, abs_zero]; exact hδ y')
    have h3 := congrArg Complex.im (tendsto_nhds_unique h1 h2)
    simpa using h3.symm
  have hκ0 : κ 0 = 0 := by
    have hne := neBot_edge hm 0
    obtain ⟨t1, h1⟩ := hκ 0 0 (by rw [sub_self, abs_zero]; exact hδ 0)
    rw [hm0] at h1 hne
    have h3 := congrArg Complex.im (tendsto_nhds_unique h1 hL0)
    simpa using h3
  have hLt : ∀ y : ℝ, ∃ t : ℝ, Tendsto L (𝓝[strip m] ((m:ℂ) + y * Complex.I)) (𝓝 (t:ℂ)) := by
    intro y
    obtain ⟨t, ht⟩ := hκ y y (by rw [sub_self, abs_zero]; exact hδ y)
    rw [hκlc.apply_eq_of_preconnectedSpace y 0, hκ0, Complex.ofReal_zero, zero_mul, add_zero] at ht
    exact ⟨t, ht⟩
  have hLper : ∀ w ∈ strip m, L (w + ((2 * π : ℝ) : ℂ) * Complex.I) = L w := by
    intro w hw
    set f : ℂ → ℂ := fun w => L (w + ((2 * π : ℝ) : ℂ) * Complex.I) with hf
    have hfd : DifferentiableOn ℂ f (strip m) :=
      hLd.comp (differentiableOn_id.add_const _) fun w hw => strip_shift hw _
    have he : ∀ w ∈ strip m, Complex.exp (f w) = Complex.exp (L w) := by
      intro w hw
      simp only [hf]
      rw [hLe w hw, hLe _ (strip_shift hw _), hg]
      simp only
      rw [lift_deriv_add J hJ hw]
    have hne := neBot_edge hm 0
    obtain ⟨t, ht⟩ := hLt (0 + 2 * π)
    have h1 : Tendsto (fun w => f w - L w) (𝓝[strip m] ((m:ℂ) + (0:ℝ) * Complex.I))
        (𝓝 ((t:ℂ) - 0)) := by
      refine (ht.comp (tendsto_shift (m := m) (c := 2 * π) (y := 0))).sub ?_
      rw [hm0]; exact hL0
    have h3 : Tendsto (fun w => f w - L w) (𝓝[strip m] ((m:ℂ) + (0:ℝ) * Complex.I))
        (𝓝 (f w - L w)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with v hv
      exact log_const hfd hLd he w hw v hv
    have h4 := tendsto_nhds_unique h3 h1
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (he w hw)
    have h5 : f w - L w = 0 := by
      have h6 : (f w - L w).re = 0 := by rw [hn]; simp
      have h7 : (f w - L w).im = 0 := by rw [h4]; simp
      exact Complex.ext h6 h7
    exact sub_eq_zero.1 h5
  -- the turn is the imaginary part
  have hturn : ∀ w ∈ strip m, J.diskTurn w = (L w).im := by
    set a : ℂ → ℝ := fun w => (L w).im with ha
    set P : (ℂ → ℝ) → Prop := fun a => Lift J.openStrip J.diskLift a ∧
      Tendsto a (𝓝[J.openStrip] (m:ℂ)) (𝓝 0) with hP
    have hPa : P a := by
      refine ⟨⟨Complex.continuous_im.comp_continuousOn hLd.continuousOn, fun w hw => ?_⟩, ?_⟩
      · have h1 : Complex.exp (L w + (Real.log d0 : ℂ)) = deriv J.diskLift w := by
          rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hd0]
          exact hLder w hw
        exact argOf_of_exp (k := 0) h1 (by simp [ha])
      · have := (Complex.continuous_im.tendsto 0).comp hL0
        exact this
    have hPt : P J.diskTurn := Classical.epsilon_spec (p := P) ⟨a, hPa⟩
    have hk : ∀ w ∈ strip m, ∃ k : ℤ, J.diskTurn w - a w = k * (2 * π) := fun w hw =>
      argOf_sub (hPt.1.2 w hw) (hPa.1.2 w hw)
    have hc := const_of_two_pi (convex_strip m).isPreconnected (hPt.1.1.sub hPa.1.1) hk
    intro w hw
    have hne : (𝓝[strip m] (m:ℂ)).NeBot := by
      have := neBot_edge hm 0
      rwa [hm0] at this
    have h1 : Tendsto (fun v => J.diskTurn v - a v) (𝓝[strip m] (m:ℂ)) (𝓝 (0 - 0)) :=
      hPt.2.sub hPa.2
    have h2 : Tendsto (fun v => J.diskTurn v - a v) (𝓝[strip m] (m:ℂ))
        (𝓝 (J.diskTurn w - a w)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with v hv
      exact hc w hw v hv
    have h3 := tendsto_nhds_unique h2 h1
    rw [sub_zero] at h3
    exact sub_eq_zero.1 h3
  exact ⟨L, d0, hd0, hLd, hLder, hLper, hLt, hturn⟩

end MeanGeo

section MeanMain
open IGBlueprint.Lib.N79_2

/-! ### The regular part of the mean -/

lemma regular_spec (p : PairParameters) {J : AnnularCut} (hJ : J.marked) :
    AnnularCut.harmonicCylinder p J (J.regularMean p) ∧
    ∀ y ∈ Ioo 0 (2 * π), y - 2 * π * (⌊y / (2 * π)⌋ : ℤ) ∉ J.rightBank.changes →
      Tendsto (J.regularMean p) (𝓝[strip J.modulus] ((J.modulus:ℂ) + y * Complex.I))
        (𝓝 (AnnularCut.rightHeight p J y + AnnularCut.γ p * y)) := by
  have hm : 0 < J.modulus := hJ.2.2.2.1
  obtain ⟨hdd, hdn, hld, hle, hl0, hec, hem, he0, heI, het⟩ := edge_facts J hJ
  have hiff (u : ℂ → ℝ) : AnnularCut.harmonicCylinder p J u ↔
      IsCylinder J.modulus p.r J.driver J.force (-π * chi p.q / 2) (-lam p.q) (lam p.q - p.r)
        J.rightBank u := by
    have hd (z : ℂ) : deck 1 z = z + (2 * π : ℝ) * Complex.I := by simp [deck, fullTurn]
    unfold AnnularCut.harmonicCylinder IsCylinder Harmonic
    simp only [hd]
    rfl
  have hex : ∃ u, AnnularCut.harmonicCylinder p J u := by
    obtain ⟨u, hu⟩ := exists_isCylinder hm p.r J.driver J.force (-π * chi p.q / 2)
      (-lam p.q) (lam p.q - p.r) J.outer.jumps hec hem.injective
    exact ⟨u, (hiff u).2 hu⟩
  have hreg : AnnularCut.harmonicCylinder p J (J.regularMean p) := Classical.epsilon_spec hex
  refine ⟨hreg, fun y _ hy => ?_⟩
  set v := J.regularMean p with hv
  obtain ⟨hvh, hvp, ⟨C, hvC⟩, hvl, hvr⟩ := (hiff v).1 hreg
  have hC0 : 0 ≤ C := by
    have h := hvC ((J.modulus / 2 : ℝ) : ℂ)
      (show ((J.modulus / 2 : ℝ) : ℂ).re ∈ Ioo 0 J.modulus by
        rw [Complex.ofReal_re]; exact ⟨by linarith, by linarith⟩)
    exact (abs_nonneg _).trans h
  set fL : ℝ → ℝ := fun y => leftData p.r J.driver J.force (-π * chi p.q / 2) (-lam p.q)
    (lam p.q - p.r) y + p.r / (2 * π) * y with hfL
  set fR : ℝ → ℝ := fun y => rightData p.r J.rightBank.value y + p.r / (2 * π) * y with hfR
  set cl : ℝ → ℝ := fun t => max (-C) (min C t) with hcl
  have hclc : Continuous cl := continuous_const.max (continuous_const.min continuous_id)
  have hclb (t : ℝ) : |cl t| ≤ C :=
    abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hclid (t : ℝ) (ht : |t| ≤ C) : cl t = t := by
    obtain ⟨h1, h2⟩ := abs_le.1 ht
    simp only [hcl]
    rw [min_eq_right h2, max_eq_right h1]
  have hbm : Measurable J.rightBank.value := by
    refine Measurable.ite measurableSet_Ioo ?_ measurable_const
    exact (measurable_jumpSteps J.outer.jumps).comp hec.measurable
  have hfLm : Measurable fL :=
    (measurable_leftData _ _ _ _ _ _).add (measurable_id.const_mul _)
  have hfRm : Measurable fR := (measurable_rightData _ hbm).add (measurable_id.const_mul _)
  set gL : ℝ → ℝ := fun y => cl (fL y) with hgL
  set gR : ℝ → ℝ := fun y => cl (fR y) with hgR
  have hpL : Function.Periodic gL (2 * π) := fun y => by
    exact congrArg cl (leftData_periodic p.r J.driver J.force (-π * chi p.q / 2) (-lam p.q)
      (lam p.q - p.r) y)
  have hpR : Function.Periodic gR (2 * π) := fun y => by
    exact congrArg cl (rightData_periodic p.r J.rightBank.value y)
  obtain ⟨u, huh, hup, huC, hul, hur⟩ := strip2 hm (hclc.measurable.comp hfLm)
    (hclc.measurable.comp hfRm) (fun s => hclb _) (fun s => hclb _) hpL hpR
  set E : Set ℝ := (range fun j : ℤ => J.driver + 2 * π * j) ∪
    (range fun j : ℤ => J.force + 2 * π * j) ∪
    ⋃ n : ℤ, (fun c : ℝ => c + 2 * π * n) '' (J.rightBank.changes : Set ℝ) with hE
  have hEc : E.Countable :=
    ((countable_range _).union (countable_range _)).union
      (countable_iUnion fun _ => J.rightBank.changes.countable_toSet.image _)
  have hl (y : ℝ) (hy : y ∉ E) :
      ∀ j : ℤ, y ≠ J.driver + 2 * π * j ∧ y ≠ J.force + 2 * π * j :=
    fun j => ⟨fun h => hy (Or.inl (Or.inl ⟨j, h.symm⟩)), fun h => hy (Or.inl (Or.inr ⟨j, h.symm⟩))⟩
  have hr (y : ℝ) (hy : y ∉ E) : y - 2 * π * (⌊y / (2 * π)⌋ : ℤ) ∉ J.rightBank.changes :=
    fun h => hy (Or.inr (mem_iUnion.2 ⟨⌊y / (2 * π)⌋, _, h, by ring⟩))
  have h0 : (0 : ℝ) ∈ (J.rightBank.changes : Set ℝ) := Finset.mem_insert_self _ _
  have hbc : ∀ w ∈ Ioo (0 : ℝ) (2 * π), w ∉ (J.rightBank.changes : Set ℝ) →
      ContinuousAt J.rightBank.value w := by
    intro w hw hn
    have h := eventually_readSteps (b := jumpSteps J.outer.jumps) (e := J.edgeAngle)
      (T := 2 * π) (valid_of_jumps _) hec.continuousOn hem.injective.injOn hw hn
    exact continuousAt_const.congr (h.mono fun z hz => hz.symm)
  -- the data are bounded where they are continuous
  have hbdL (y : ℝ) (hy : ∀ j : ℤ, y ≠ J.driver + 2 * π * j ∧ y ≠ J.force + 2 * π * j) :
      |fL y| ≤ C := by
    have h := hvl y hy
    refine le_of_tendsto h.abs ?_
    filter_upwards [Ioo_mem_nhdsGT hm] with x hx
    exact hvC _ (by simpa using hx)
  have hbdR (y : ℝ) (hy : y - 2 * π * (⌊y / (2 * π)⌋ : ℤ) ∉ J.rightBank.changes) :
      |fR y| ≤ C := by
    have h := hvr y hy
    refine le_of_tendsto h.abs ?_
    filter_upwards [Ioo_mem_nhdsLT hm] with x hx
    exact hvC _ (by simpa using hx)
  have hcL (y : ℝ) (hy : ∀ j : ℤ, y ≠ J.driver + 2 * π * j ∧ y ≠ J.force + 2 * π * j) :
      ContinuousAt gL y := hclc.continuousAt.comp (continuousAt_leftData hy)
  have hcR (y : ℝ) (hy : y - 2 * π * (⌊y / (2 * π)⌋ : ℤ) ∉ J.rightBank.changes) :
      ContinuousAt gR y :=
    hclc.continuousAt.comp (continuousAt_rightData (S := (J.rightBank.changes : Set ℝ)) h0 hbc hy)
  have h := eq_zero_of_zero_limits hm (d := v - u) (C := C + C) (E := E)
    (fun z hz => (hvh z hz).sub (huh z hz))
    (fun z hz => by simp only [Pi.sub_apply, hvp z hz, hup z])
    (fun z hz => (abs_sub _ _).trans (add_le_add (hvC z hz) (huC z hz))) hEc
    (fun y hy => by
      have h1 := hul y (hcL y (hl y hy))
      rw [show (cl ∘ fL) y = fL y from hclid _ (hbdL y (hl y hy))] at h1
      have h := (hvl y (hl y hy)).sub h1
      change Tendsto _ _ (𝓝 (fL y - fL y)) at h
      rwa [sub_self] at h)
    (fun y hy => by
      have h1 : Tendsto (fun x : ℝ => u (x + y * Complex.I)) (𝓝[<] J.modulus) (𝓝 (gR y)) := by
        refine (hur y (hcR y (hr y hy))).comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
        · have hc : Continuous fun x : ℝ => (x:ℂ) + y * Complex.I := by fun_prop
          exact (hc.tendsto J.modulus).mono_left nhdsWithin_le_nhds
        · filter_upwards [Ioo_mem_nhdsLT hm] with x hx
          show ((x:ℂ) + y * Complex.I).re ∈ Ioo 0 J.modulus
          simpa using hx
      rw [show gR y = fR y from hclid _ (hbdR y (hr y hy))] at h1
      have h := (hvr y (hr y hy)).sub h1
      change Tendsto _ _ (𝓝 (fR y - fR y)) at h
      rwa [sub_self] at h)
  have hu := hur y (hcR y hy)
  rw [show (cl ∘ fR) y = fR y from hclid _ (hbdR y hy)] at hu
  refine hu.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  have := h w hw
  simp only [Pi.sub_apply] at this
  linarith

/-! ### The harmonic function of the disk -/

/-- The angle in `(0, 2π]` of a point of the circle. -/
def argT (ζ : ℂ) : ℝ := π + Complex.arg (-ζ)

lemma argT_cis {y : ℝ} (hy : y ∈ Ioo 0 (2 * π)) :
    argT (cis y) = y ∧ ContinuousAt argT (cis y) := by
  have h1 : -cis y = Complex.exp (((y - π : ℝ) : ℂ) * Complex.I) := by
    unfold cis
    rw [show (((y - π : ℝ) : ℂ) * Complex.I) = (y:ℂ) * Complex.I - (π:ℂ) * Complex.I by
      push_cast; ring, Complex.exp_sub, Complex.exp_pi_mul_I]
    ring
  have h2 : Complex.arg (-cis y) = y - π := by
    rw [h1, Complex.arg_exp_mul_I, toIocMod_eq_self]
    exact ⟨by linarith [hy.1], by linarith [hy.2, Real.pi_pos]⟩
  refine ⟨by unfold argT; rw [h2]; ring, ?_⟩
  have h3 : -cis y ∈ Complex.slitPlane := by
    refine Complex.mem_slitPlane_iff_arg.2 ⟨?_, ?_⟩
    · rw [h2]; intro h; linarith [hy.2]
    · rw [h1]; exact Complex.exp_ne_zero _
  exact continuousAt_const.add
    (ContinuousAt.comp (g := Complex.arg) (Complex.continuousAt_arg h3) continuousAt_id.neg)

lemma disk_data (p : PairParameters) {J : AnnularCut} :
    ∃ G : ℂ → ℝ, Measurable G ∧ (∃ C, ∀ ζ, |G ζ| ≤ C) ∧
      ∀ y ∈ Ioo 0 fullTurn, y ∉ J.outer.boundary.changes →
        ContinuousAt G (cis y) ∧ G (cis y) = J.outer.boundary.value y + AnnularCut.γ p * y := by
  have hb : J.outer.boundary.value = (jumpSteps J.outer.jumps).value := rfl
  have hargm : Measurable argT :=
    measurable_const.add (Complex.measurable_arg.comp measurable_neg)
  have hargb (ζ : ℂ) : |argT ζ| ≤ 2 * π := by
    have h1 := Complex.neg_pi_lt_arg (-ζ)
    have h2 := Complex.arg_le_pi (-ζ)
    rw [abs_le]; unfold argT
    exact ⟨by linarith [Real.pi_pos], by linarith⟩
  refine ⟨fun ζ => J.outer.boundary.value (argT ζ) + AnnularCut.γ p * argT ζ, ?_, ?_, ?_⟩
  · rw [hb]
    exact ((measurable_jumpSteps _).comp hargm).add (hargm.const_mul _)
  · refine ⟨(J.outer.jumps.map fun m => |m.2|).sum + |AnnularCut.γ p| * (2 * π), fun ζ => ?_⟩
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [hb]; exact abs_jumpSteps_le _ _
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hargb ζ) (abs_nonneg _)
  · intro y hy hn
    have hy' : y ∈ Ioo 0 (2 * π) := hy
    obtain ⟨h1, h2⟩ := argT_cis hy'
    refine ⟨?_, by simp only [h1]⟩
    have h3 : ∀ m ∈ J.outer.jumps, m.1 ≠ y := by
      intro m hm h
      refine hn ?_
      show y ∈ (J.outer.jumps.map Prod.fst).toFinset
      exact List.mem_toFinset.2 (List.mem_map.2 ⟨m, hm, h⟩)
    have h4 : ContinuousAt J.outer.boundary.value y := by
      rw [hb]
      exact continuousAt_const.congr
        ((eventually_jumpSum J.outer.jumps h3).mono fun z hz => hz.symm)
    have h5 : ContinuousAt J.outer.boundary.value (argT (cis y)) := by rw [h1]; exact h4
    exact (ContinuousAt.comp (g := J.outer.boundary.value) h5 h2).add (h2.const_mul _)

lemma norm_cis_ray (t θ : ℝ) :
    ‖Complex.exp ((t:ℂ) + θ * Complex.I)‖ = Real.exp t := by
  rw [Complex.norm_exp]; simp

lemma ray_tendsto (θ : ℝ) :
    Tendsto (fun t : ℝ => Complex.exp ((t:ℂ) + θ * Complex.I)) (𝓝[<] 0) (𝓝[D] (cis θ)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have hc : Continuous fun t : ℝ => Complex.exp ((t:ℂ) + θ * Complex.I) := by fun_prop
    have h := hc.tendsto 0
    simp only [Complex.ofReal_zero, zero_add] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht
    show Complex.exp ((t:ℂ) + θ * Complex.I) ∈ Metric.ball (0:ℂ) 1
    rw [mem_ball_zero_iff, norm_cis_ray, Real.exp_lt_one_iff]
    exact ht

/-- Almost every angle of one turn is a point of continuity of the disk data. -/
lemma ae_good (M : OuterObservation) :
    ∀ᵐ θ : ℝ, θ ∈ uIoc 0 (2 * π) → θ ∈ Ioo 0 fullTurn ∧ θ ∉ M.boundary.changes := by
  have h1 : ∀ᵐ θ : ℝ, θ ∉ (M.boundary.changes : Set ℝ) :=
    M.boundary.changes.countable_toSet.ae_notMem _
  have h2 : ∀ᵐ θ : ℝ, θ ∉ ({2 * π} : Set ℝ) := (countable_singleton _).ae_notMem _
  filter_upwards [h1, h2] with θ a b hθ
  rw [uIoc_of_le (by positivity)] at hθ
  exact ⟨⟨hθ.1, lt_of_le_of_ne hθ.2 b⟩, a⟩

lemma diskMean_eq (p : PairParameters) {J : AnnularCut} {G : ℂ → ℝ} (hG : Measurable G)
    {C : ℝ} (hC : ∀ ζ, |G ζ| ≤ C)
    (hGs : ∀ y ∈ Ioo 0 fullTurn, y ∉ J.outer.boundary.changes →
      ContinuousAt G (cis y) ∧ G (cis y) = J.outer.boundary.value y + AnnularCut.γ p * y) :
    J.outer.diskMean p 0 = (2 * π)⁻¹ * ∫ θ in (0:ℝ)..2 * π, G (cis θ) := by
  set Pr : (ℂ → ℝ) → Prop := fun h =>
    Harmonic D h ∧ (∃ L, ∀ z ∈ D, |h z| ≤ L) ∧
      ∀ y ∈ Ioo 0 fullTurn, y ∉ J.outer.boundary.changes → Tendsto h (𝓝[D] (cis y))
        (𝓝 (J.outer.boundary.value y + AnnularCut.γ p * y)) with hPr
  have hex : ∃ h, Pr h := by
    obtain ⟨h, hh, hb, hl⟩ := disk_dirichlet hG hC
    refine ⟨h, hh, ⟨C, hb⟩, fun y hy hn => ?_⟩
    have hs : cis y ∈ sphere (0:ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm]; exact Complex.norm_exp_ofReal_mul_I y
    have := hl (cis y) hs (hGs y hy hn).1.continuousWithinAt
    rwa [(hGs y hy hn).2] at this
  have hspec : Pr (J.outer.diskMean p) := Classical.epsilon_spec hex
  obtain ⟨hh, ⟨L, hL⟩, hl⟩ := hspec
  set h := J.outer.diskMean p with hhdef
  have h1 (t : ℝ) (ht : t < 0) :
      ∫ θ in (0:ℝ)..2 * π, h (Complex.exp ((t:ℂ) + θ * Complex.I)) = 2 * π * h 0 := by
    have hr : |Real.exp t| = Real.exp t := abs_of_pos (Real.exp_pos _)
    have h2 := InnerProductSpace.HarmonicOnNhd.circleAverage_eq (f := h) (c := 0)
      (R := Real.exp t) (by
        rw [hr]
        exact fun z hz => hh z (closedBall_subset_ball (Real.exp_lt_one_iff.2 ht) hz))
    rw [Real.circleAverage_def, smul_eq_mul] at h2
    have h3 : ∫ θ in (0:ℝ)..2 * π, h (circleMap 0 (Real.exp t) θ) =
        ∫ θ in (0:ℝ)..2 * π, h (Complex.exp ((t:ℂ) + θ * Complex.I)) := by
      refine intervalIntegral.integral_congr fun θ _ => ?_
      simp only [circleMap, zero_add, Complex.ofReal_exp, Complex.exp_add]
    rw [h3] at h2
    rw [← h2, mul_inv_cancel_left₀ (by positivity : (2 * π : ℝ) ≠ 0)]
  have h4 : Tendsto (fun t : ℝ => ∫ θ in (0:ℝ)..2 * π, h (Complex.exp ((t:ℂ) + θ * Complex.I)))
      (𝓝[<] 0) (𝓝 (∫ θ in (0:ℝ)..2 * π, G (cis θ))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => L)
      ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have hc : Continuous fun θ : ℝ => h (Complex.exp ((t:ℂ) + θ * Complex.I)) := by
        have hg : Continuous fun θ : ℝ => Complex.exp ((t:ℂ) + θ * Complex.I) := by fun_prop
        refine continuous_iff_continuousAt.2 fun θ => ?_
        have hmem : Complex.exp ((t:ℂ) + θ * Complex.I) ∈ D := by
          show _ ∈ Metric.ball (0:ℂ) 1
          rw [mem_ball_zero_iff, norm_cis_ray, Real.exp_lt_one_iff]; exact ht
        exact ContinuousAt.comp (g := h) (hh _ hmem).1.continuousAt hg.continuousAt
      exact hc.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with t ht
      refine Eventually.of_forall fun θ _ => ?_
      refine hL _ ?_
      show _ ∈ Metric.ball (0:ℂ) 1
      rw [mem_ball_zero_iff, norm_cis_ray, Real.exp_lt_one_iff]; exact ht
    · filter_upwards [ae_good J.outer] with θ hθ hm
      obtain ⟨a, b⟩ := hθ hm
      rw [(hGs θ a b).2]
      exact (hl θ a b).comp (ray_tendsto θ)
  have h5 : Tendsto (fun t : ℝ => ∫ θ in (0:ℝ)..2 * π, h (Complex.exp ((t:ℂ) + θ * Complex.I)))
      (𝓝[<] 0) (𝓝 (2 * π * h 0)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (h1 t ht).symm
  have h6 := tendsto_nhds_unique h5 h4
  rw [← h6, inv_mul_cancel_left₀ (by positivity : (2 * π : ℝ) ≠ 0)]

/-! ### Assembly -/

/-- A function of period `2 π I` on the strip has all the integer periods. -/
lemma per_int {m : ℝ} {f : ℂ → ℝ}
    (h : ∀ w ∈ strip m, f (w + ((2 * π : ℝ) : ℂ) * Complex.I) = f w) {w : ℂ} (hw : w ∈ strip m)
    (j : ℤ) : f (w + ((2 * π * j : ℝ) : ℂ) * Complex.I) = f w := by
  have hp : Function.Periodic (fun t : ℝ => f (w + (t:ℂ) * Complex.I)) (2 * π) := by
    intro t
    have := h _ (strip_shift hw t)
    try simp only
    rw [show w + ((t + 2 * π : ℝ) : ℂ) * Complex.I =
      w + (t:ℂ) * Complex.I + ((2 * π : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact this
  have := (hp.int_mul j) 0
  simp only [zero_add, Complex.ofReal_zero, zero_mul, add_zero] at this
  rw [mul_comm (2 * π)]
  exact this

/-- The physical mean read in the disk coordinate. -/
lemma mean_data (p : PairParameters) {J : AnnularCut} (hJ : J.marked) :
    ∃ (M : ℂ → ℝ),
      (∀ w ∈ strip J.modulus, J.physicalMean p (localCoord J.outer.diskChart (J.diskLog w)) = M w) ∧
      (∀ w, M w = J.regularMean p w + AnnularCut.γ p * ((J.diskLift w).im - w.im) +
        chi p.q * J.diskTurn w) ∧
      InnerProductSpace.HarmonicOnNhd M (strip J.modulus) ∧
      (∀ w ∈ strip J.modulus, M (w + ((2 * π : ℝ) : ℂ) * Complex.I) = M w) := by
  have hm : 0 < J.modulus := hJ.2.2.2.1
  obtain ⟨hdd, hdn, hld, hle, hl0, hec, hem, he0, heI, het⟩ := edge_facts J hJ
  obtain ⟨L, d0, hd0, hLd, hLe, hLp, hLt, hturn⟩ := log_deriv J hJ
  have hreg := (regular_spec p hJ).1
  set M : ℂ → ℝ := fun w => J.regularMean p w + AnnularCut.γ p * ((J.diskLift w).im - w.im) +
    chi p.q * J.diskTurn w with hM
  have hMp : ∀ w ∈ strip J.modulus, M (w + ((2 * π : ℝ) : ℂ) * Complex.I) = M w := by
    intro w hw
    have h1 : J.regularMean p (w + ((2 * π : ℝ) : ℂ) * Complex.I) = J.regularMean p w := by
      have h := hreg.2.1 w hw
      have hd : deck 1 w = w + ((2 * π : ℝ) : ℂ) * Complex.I := by simp [deck, fullTurn]
      rwa [hd] at h
    have h2 : J.diskTurn (w + ((2 * π : ℝ) : ℂ) * Complex.I) = J.diskTurn w := by
      rw [hturn _ (strip_shift hw _), hturn w hw, hLp w hw]
    simp only [hM]
    rw [h1, h2, lift_add J hJ hw]
    have h3 : (J.diskLift w + ((2 * π : ℝ) : ℂ) * Complex.I).im -
        (w + ((2 * π : ℝ) : ℂ) * Complex.I).im = (J.diskLift w).im - w.im := by
      simp
    rw [h3]
  refine ⟨M, fun w hw => ?_, fun w => rfl, ?_, hMp⟩
  · have hcr := cut_read J hJ hw
    have hpole : pole ∉ J.outer.region := fun h =>
      connectedComponentIn_subset _ _ h (Or.inl ⟨1, unitInterval.one_mem, hJ.1.1⟩)
    have hne : J.logPoint w ≠ pole := fun h => hpole (h ▸ hcr.2.2.1)
    have h1 : pt (localCoord J.outer.diskChart (J.diskLog w)) = J.logPoint w := by
      show pt (value (J.outer.diskChart (pt (J.diskLog w)))) = _
      rw [hcr.2.1]
      exact IGBlueprint.Lib.N79_2.pt_value hne
    set z := localCoord J.outer.diskChart (J.diskLog w) with hz
    set Pr : ℂ → Prop := fun w' => w'.re ∈ Ioo 0 J.modulus ∧ w'.im ∈ Ico 0 fullTurn ∧
      J.logPoint w' = pt z with hPr
    have hex : ∃ w', Pr w' := by
      set n : ℤ := ⌊w.im / (2 * π)⌋ with hn
      set w' := w + ((2 * π * (-n : ℤ) : ℝ) : ℂ) * Complex.I with hw'
      have h2π : (0:ℝ) < 2 * π := by positivity
      have hre : w'.re = w.re := by simp [hw']
      have him : w'.im = w.im - 2 * π * n := by
        simp [hw']; ring
      refine ⟨w', ?_, ?_, ?_⟩
      · rw [hre]; exact hw
      · rw [him]
        have a := Int.floor_le (w.im / (2 * π))
        have b := Int.lt_floor_add_one (w.im / (2 * π))
        rw [← hn] at a b
        rw [le_div_iff₀ h2π] at a
        rw [div_lt_iff₀ h2π] at b
        show w.im - 2 * π * n ∈ Ico 0 (2 * π)
        exact ⟨by linarith, by linarith⟩
      · rw [h1]
        have h3 : Complex.exp (w' - (J.modulus:ℂ)) = Complex.exp (w - (J.modulus:ℂ)) := by
          refine Complex.exp_eq_exp_iff_exists_int.2 ⟨-n, ?_⟩
          rw [hw']; push_cast; ring
        unfold AnnularCut.logPoint
        rw [h3]
    have hspec : Pr (Classical.epsilon Pr) := Classical.epsilon_spec hex
    set w' := Classical.epsilon Pr with hw'
    have hw's : w' ∈ strip J.modulus := hspec.1
    have h4 : J.diskLog w = J.diskLog w' := by
      unfold AnnularCut.diskLog
      rw [hspec.2.2, h1]
    obtain ⟨j, hj⟩ := diskLog_inj J hJ hw hw's h4
    show M w' = M w
    rw [hj]
    exact per_int hMp hw j
  · intro w hw
    have hU : IsOpen (strip J.modulus) := isOpen_strip J.modulus
    have h1 := hreg.1 w hw
    have h2 : InnerProductSpace.HarmonicAt (fun w => AnnularCut.γ p * ((J.diskLift w).im - w.im)) w := by
      have ha : AnalyticAt ℂ (fun w => J.diskLift w - w) w :=
        (hld.analyticAt (hU.mem_nhds hw)).sub analyticAt_id
      exact (ha.harmonicAt_im.const_smul (c := AnnularCut.γ p))
    have h3 : InnerProductSpace.HarmonicAt (fun w => chi p.q * J.diskTurn w) w := by
      have h4 := (hLd.analyticAt (hU.mem_nhds hw)).harmonicAt_im.const_smul (c := chi p.q)
      refine (InnerProductSpace.harmonicAt_congr_nhds ?_).1 h4
      filter_upwards [hU.mem_nhds hw] with v hv
      show chi p.q * (L v).im = chi p.q * J.diskTurn v
      rw [hturn v hv]
    exact (h1.add h2).add h3

/-- Near every point of the window the physical mean is the real part of a holomorphic
function. -/
lemma mean_local (p : PairParameters) {J : AnnularCut} (hJ : J.marked) {u : ℂ}
    (hu : u ∈ points (diskWin J)) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G u ∧
      (fun z => J.physicalMean p (localCoord J.outer.diskChart z)) =ᶠ[𝓝 u] fun z => (G z).re := by
  have hm : 0 < J.modulus := hJ.2.2.2.1
  obtain ⟨hdd, hdn, hld, hle, hl0, hec, hem, he0, heI, het⟩ := edge_facts J hJ
  obtain ⟨M, hHM, -, hMh, hMp⟩ := mean_data p hJ
  obtain ⟨F, κ, hFd, hFv, -⟩ := holo_of_harmonic hm hMh hMp
  obtain ⟨w, hw, hwu⟩ := diskLog_surj J hJ hu
  have hU : IsOpen (strip J.modulus) := isOpen_strip J.modulus
  have han : AnalyticAt ℂ J.diskLog w := hdd.analyticAt (hU.mem_nhds hw)
  have hder : deriv J.diskLog w ≠ 0 := by
    have h1 : J.diskLog =ᶠ[𝓝 w] fun v => Complex.exp (J.diskLift v) := by
      filter_upwards [hU.mem_nhds hw] with v hv
      exact (hle v hv).symm
    rw [h1.deriv_eq]
    have h2 := ((hld.differentiableAt (hU.mem_nhds hw)).hasDerivAt).cexp
    rw [h2.deriv]
    exact mul_ne_zero (Complex.exp_ne_zero _) (lift_deriv_ne J hJ hw)
  have hstr := han.hasStrictDerivAt.hasStrictFDerivAt_equiv hder
  set e := hstr.toOpenPartialHomeomorph J.diskLog with he
  have hec' : (e : ℂ → ℂ) = J.diskLog := hstr.toOpenPartialHomeomorph_coe
  have hws : w ∈ e.source := hstr.mem_toOpenPartialHomeomorph_source
  have hwt : u ∈ e.target := by
    have := e.map_source hws
    rwa [hec', hwu] at this
  have hsymm : e.symm u = w := by
    have := e.left_inv hws
    rwa [hec', hwu] at this
  have hcont : ContinuousAt e.symm u := e.continuousAt_symm hwt
  have hd0 : ∀ᶠ v in 𝓝 w, deriv J.diskLog v ≠ 0 ∧ v ∈ strip J.modulus := by
    refine Filter.Eventually.and ?_ (hU.mem_nhds hw)
    exact han.deriv.continuousAt.eventually_ne hder
  have hev : ∀ᶠ v in 𝓝 u, v ∈ e.target ∧ deriv J.diskLog (e.symm v) ≠ 0 ∧
      e.symm v ∈ strip J.modulus := by
    refine Filter.Eventually.and (e.open_target.mem_nhds hwt) ?_
    have h1 : Tendsto e.symm (𝓝 u) (𝓝 w) := by rw [← hsymm]; exact hcont
    exact h1.eventually hd0
  have hsd : ∀ᶠ v in 𝓝 u, DifferentiableAt ℂ e.symm v := by
    filter_upwards [hev] with v hv
    have h1 : HasDerivAt e (deriv J.diskLog (e.symm v)) (e.symm v) := by
      rw [hec']
      exact (hdd.differentiableAt (hU.mem_nhds hv.2.2)).hasDerivAt
    exact (e.hasDerivAt_symm hv.1 hv.2.1 h1).differentiableAt
  have hsa : AnalyticAt ℂ e.symm u := Complex.analyticAt_iff_eventually_differentiableAt.2 hsd
  have hFa : AnalyticAt ℂ F (e.symm u) := by
    rw [hsymm]; exact hFd.analyticAt (hU.mem_nhds hw)
  refine ⟨F ∘ e.symm, hFa.comp hsa, ?_⟩
  filter_upwards [hev] with v hv
  have h1 : J.diskLog (e.symm v) = v := by
    have := e.right_inv hv.1
    rwa [hec'] at this
  have h2 := hHM _ hv.2.2
  rw [h1] at h2
  rw [h2]
  exact hFv _ hv.2.2

/-- The annulus near the outer circle lies in the window. -/
lemma annulus_sub {J : AnnularCut} (hJ : J.marked) {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 1)
    (htc : testCircle J a) :
    ∃ a' ∈ Ioo 0 a, ∀ u : ℂ, a' < ‖u‖ → ‖u‖ < 1 → u ∈ points (diskWin J) := by
  have hmc := mean_chart J hJ
  have hbij : BijOn J.outer.diskChart disc J.outer.region := hJ.1.2.2.2.1.1.2.2.1
  have hout : ∀ u : ℂ, a ≤ ‖u‖ → ‖u‖ < 1 → u ∈ points (diskWin J) := by
    intro u h1 h2
    have huD : u ∈ D := by
      show u ∈ Metric.ball (0:ℂ) 1
      rwa [mem_ball_zero_iff]
    have hud : pt u ∈ disc := ⟨u, huD, rfl⟩
    refine (hmc.1 u).2 ⟨huD, hbij.mapsTo hud, fun hf => ?_⟩
    obtain ⟨x, ⟨v, hv, rfl⟩, hx⟩ := htc hf
    have hv' : ‖v‖ < a := by simpa using hv
    have hvd : pt v ∈ disc := ⟨v, by
      show v ∈ Metric.ball (0:ℂ) 1
      rw [mem_ball_zero_iff]; exact hv'.trans ha.2, rfl⟩
    have := OnePoint.coe_injective (hbij.injOn hvd hud hx)
    rw [this] at hv'
    exact absurd h1 (not_le.2 hv')
  have hsub : sphere (0:ℂ) a ⊆ points (diskWin J) := by
    intro u hu
    rw [mem_sphere_zero_iff_norm] at hu
    exact hout u hu.ge (hu ▸ ha.2)
  have hopen : IsOpen (points (diskWin J)) := isOpen_interior
  obtain ⟨δ, hδ, hsubδ⟩ := (isCompact_sphere (0:ℂ) a).exists_thickening_subset_open hopen hsub
  refine ⟨a - min δ (a / 2), ⟨?_, ?_⟩, fun u h1 h2 => ?_⟩
  · have := min_le_right δ (a / 2)
    linarith [ha.1]
  · have := lt_min hδ (half_pos ha.1)
    linarith
  by_cases hu : a ≤ ‖u‖
  · exact hout u hu h2
  · have hu' := not_le.1 hu
    have hn : 0 < ‖u‖ := by
      have := min_le_right δ (a / 2)
      linarith [ha.1]
    refine hsubδ (Metric.mem_thickening_iff.2 ⟨((a / ‖u‖ : ℝ) : ℂ) * u, ?_, ?_⟩)
    · rw [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (div_pos ha.1 hn), div_mul_cancel₀ _ hn.ne']
    · rw [dist_eq_norm, show u - ((a / ‖u‖ : ℝ) : ℂ) * u = ((1 - a / ‖u‖ : ℝ) : ℂ) * u by
        push_cast; ring, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have h3 : 1 - a / ‖u‖ ≤ 0 := by
        rw [sub_nonpos, one_le_div hn]; exact hu'.le
      rw [abs_of_nonpos h3, neg_sub, sub_mul, div_mul_cancel₀ _ hn.ne', one_mul]
      have := min_le_left δ (a / 2)
      linarith

/-- Bounds on a collar of the outer edge. -/
lemma collar {J : AnnularCut} (hJ : J.marked) {L : ℂ → ℂ}
    (hLp : ∀ w ∈ strip J.modulus, L (w + ((2 * π : ℝ) : ℂ) * Complex.I) = L w)
    (hLt : ∀ y : ℝ, ∃ t : ℝ, Tendsto L
      (𝓝[strip J.modulus] ((J.modulus:ℂ) + y * Complex.I)) (𝓝 (t:ℂ)))
    {a : ℝ} (ha : a < 0) :
    ∃ x1 ∈ Ioo 0 J.modulus, ∃ B : ℝ, ∀ w ∈ strip J.modulus, x1 < w.re →
      a < (J.diskLift w).re ∧ |(J.diskLift w).im - w.im| ≤ B ∧ |(L w).im| ≤ B := by
  have hm : 0 < J.modulus := hJ.2.2.2.1
  set m := J.modulus with hmdef
  have hlocal : ∀ y : ℝ, ∃ r > 0, ∃ B : ℝ, ∀ w ∈ strip m,
      w ∈ ball ((m:ℂ) + y * Complex.I) r →
      a < (J.diskLift w).re ∧ |(J.diskLift w).im - w.im| ≤ B ∧ |(L w).im| ≤ B := by
    intro y
    have h1 := lift_edge J hJ y
    rw [← hmdef] at h1
    obtain ⟨t, h2⟩ := hLt y
    have hre : ∀ᶠ w in 𝓝[strip m] ((m:ℂ) + y * Complex.I), a < (J.diskLift w).re := by
      have h := (Complex.continuous_re.tendsto _).comp h1
      have e : ((J.edgeAngle y : ℂ) * Complex.I).re = 0 := by simp
      rw [e] at h
      exact h.eventually (eventually_gt_nhds ha)
    have him : ∀ᶠ w in 𝓝[strip m] ((m:ℂ) + y * Complex.I),
        |(J.diskLift w).im - w.im| < |J.edgeAngle y - y| + 1 := by
      have h := ((Complex.continuous_im.tendsto _).comp h1).sub
        ((Complex.continuous_im.tendsto ((m:ℂ) + y * Complex.I)).mono_left
          (nhdsWithin_le_nhds (s := strip m)))
      have e : ((J.edgeAngle y : ℂ) * Complex.I).im - ((m:ℂ) + y * Complex.I).im =
          J.edgeAngle y - y := by simp
      rw [e] at h
      exact h.abs.eventually (eventually_lt_nhds (lt_add_one _))
    have hL : ∀ᶠ w in 𝓝[strip m] ((m:ℂ) + y * Complex.I), |(L w).im| < 1 := by
      have h := (Complex.continuous_im.tendsto _).comp h2
      rw [Complex.ofReal_im] at h
      have h' := h.abs
      rw [abs_zero] at h'
      exact h'.eventually (eventually_lt_nhds one_pos)
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhdsWithin_iff.1 (hre.and (him.and hL))
    refine ⟨r, hr, max (|J.edgeAngle y - y| + 1) 1, fun w hw hwb => ?_⟩
    have h := hsub ⟨hwb, hw⟩
    exact ⟨h.1, h.2.1.le.trans (le_max_left _ _), h.2.2.le.trans (le_max_right _ _)⟩
  choose r hr B hB using hlocal
  set K : Set ℂ := (fun y : ℝ => (m:ℂ) + y * Complex.I) '' Icc 0 (2 * π) with hK
  have hKc : IsCompact K := isCompact_Icc.image (by fun_prop)
  obtain ⟨t, ht⟩ := isCompact_Icc.elim_finite_subcover
    (s := Icc (0:ℝ) (2 * π))
    (fun y : ℝ => (fun s : ℝ => (m:ℂ) + s * Complex.I) ⁻¹' ball ((m:ℂ) + y * Complex.I) (r y))
    (fun y => isOpen_ball.preimage (by fun_prop))
    (fun y _ => mem_iUnion.2 ⟨y, mem_ball_self (hr y)⟩)
  set O : Set ℂ := ⋃ y : ℝ, ⋃ _ : y ∈ t, ball ((m:ℂ) + y * Complex.I) (r y) with hO
  have hOo : IsOpen O := isOpen_biUnion fun _ _ => isOpen_ball
  have hKO : K ⊆ O := by
    rintro _ ⟨s, hs, rfl⟩
    have := ht hs
    rw [mem_iUnion₂] at this
    obtain ⟨y, hy, h⟩ := this
    exact mem_biUnion hy h
  obtain ⟨ε, hε, hεO⟩ := hKc.exists_thickening_subset_open hOo hKO
  set Bs : ℝ := ∑ y ∈ t, |B y| with hBs
  have hmin : 0 < min ε (m / 2) := lt_min hε (by linarith)
  refine ⟨m - min ε (m / 2), ⟨?_, by linarith⟩, Bs, fun w hw hx => ?_⟩
  · have := min_le_right ε (m / 2)
    linarith
  set n : ℤ := ⌊w.im / (2 * π)⌋ with hn
  have h2π : (0:ℝ) < 2 * π := by positivity
  set w' := w + ((2 * π * (-n : ℤ) : ℝ) : ℂ) * Complex.I with hw'
  have hre : w'.re = w.re := by simp [hw']
  have him : w'.im = w.im - 2 * π * n := by
    simp [hw']; ring
  have him' : w'.im ∈ Icc 0 (2 * π) := by
    have a1 := Int.floor_le (w.im / (2 * π))
    have b1 := Int.lt_floor_add_one (w.im / (2 * π))
    rw [← hn] at a1 b1
    rw [le_div_iff₀ h2π] at a1
    rw [div_lt_iff₀ h2π] at b1
    rw [him]
    exact ⟨by linarith, by linarith⟩
  have hw's : w' ∈ strip m := by
    show w'.re ∈ Ioo 0 m
    rw [hre]; exact hw
  have hwO : w' ∈ O := by
    refine hεO (Metric.mem_thickening_iff.2 ⟨(m:ℂ) + w'.im * Complex.I, ⟨w'.im, him', rfl⟩, ?_⟩)
    have e : w' - ((m:ℂ) + w'.im * Complex.I) = ((w'.re - m : ℝ) : ℂ) := by
      apply Complex.ext
      · simp
      · simp
    rw [dist_eq_norm, e, Complex.norm_real, Real.norm_eq_abs, hre,
      abs_of_nonpos (by linarith [hw.2] : w.re - m ≤ 0)]
    have := min_le_left ε (m / 2)
    linarith
  rw [hO, mem_iUnion₂] at hwO
  obtain ⟨y, hy, hyb⟩ := hwO
  have hbound := hB y w' hw's hyb
  have hBy : B y ≤ Bs :=
    (le_abs_self _).trans (Finset.single_le_sum (f := fun y => |B y|) (fun _ _ => abs_nonneg _) hy)
  have hwe : w = w' + ((2 * π * n : ℝ) : ℂ) * Complex.I := by
    rw [hw']; push_cast; ring
  have hlift : J.diskLift w = J.diskLift w' + ((2 * π * n : ℝ) : ℂ) * Complex.I := by
    have h := per_int (m := m) (f := fun v => ((J.diskLift v - v).re)) (fun v hv => by
      try simp only
      rw [lift_add J hJ hv, add_sub_add_right_eq_sub]) hw's n
    have h' := per_int (m := m) (f := fun v => ((J.diskLift v - v).im)) (fun v hv => by
      try simp only
      rw [lift_add J hJ hv, add_sub_add_right_eq_sub]) hw's n
    rw [← hwe] at h h'
    have h2 : J.diskLift w - w = J.diskLift w' - w' := Complex.ext h h'
    linear_combination h2 + hwe
  have hLw : L w = L w' := by
    have h := per_int (m := m) (f := fun v => (L v).im) (fun v hv => by
      try simp only
      rw [hLp v hv]) hw's n
    have h' := per_int (m := m) (f := fun v => (L v).re) (fun v hv => by
      try simp only
      rw [hLp v hv]) hw's n
    rw [← hwe] at h h'
    exact Complex.ext h' h
  refine ⟨?_, ?_, ?_⟩
  · have : (J.diskLift w).re = (J.diskLift w').re := by rw [hlift]; simp
    rw [this]; exact hbound.1
  · have : (J.diskLift w).im - w.im = (J.diskLift w').im - w'.im := by
      rw [hlift, him]; simp; ring
    rw [this]; exact hbound.2.1.trans hBy
  · rw [hLw]; exact hbound.2.2.trans hBy

end MeanMain

section MeanEnd
open IGBlueprint.Lib.N79_2

/-- The edge angle takes every value of one turn. -/
lemma edge_onto {J : AnnularCut} (hJ : J.marked) {θ : ℝ} (hθ : θ ∈ Icc 0 (2 * π)) :
    ∃ y ∈ Icc 0 (2 * π), J.edgeAngle y = θ := by
  obtain ⟨hdd, hdn, hld, hle, hl0, hec, hem, he0, heI, het⟩ := edge_facts J hJ
  have h := intermediate_value_Icc (a := (0:ℝ)) (b := 2 * π) (by positivity) hec.continuousOn
  rw [he0, edge_two_pi J hJ] at h
  exact h hθ

/-- Everything just left of the imaginary axis is reached from the collar of the outer edge. -/
lemma lift_surj {J : AnnularCut} (hJ : J.marked) {x1 : ℝ} (hx1 : x1 ∈ Ioo 0 J.modulus) :
    ∃ ε > 0, ∀ v : ℂ, -ε < v.re → v.re < 0 →
      ∃ w ∈ strip J.modulus, x1 < w.re ∧ J.diskLift w = v := by
  have hm : 0 < J.modulus := hJ.2.2.2.1
  obtain ⟨hdd, hdn, hld, hle, hl0, hec, hem, he0, heI, het⟩ := edge_facts J hJ
  set m := J.modulus with hmdef
  have hlocal : ∀ y : ℝ, ∃ ρ > 0, ∀ v ∈ ball ((J.edgeAngle y : ℂ) * Complex.I) ρ, v.re < 0 →
      ∃ w ∈ strip m, x1 < w.re ∧ J.diskLift w = v := by
    intro y
    obtain ⟨δ, hδ, E, hEd, hEq, hsign, hEc, -, hpos⟩ := edge_reflect J hJ y
    rw [← hmdef] at hEd hEq hsign hEc hpos
    set c : ℂ := (m:ℂ) + y * Complex.I with hc
    have han : AnalyticAt ℂ E c := hEd.analyticAt (ball_mem_nhds c hδ)
    have hne : deriv E c ≠ 0 := by
      intro h; rw [h] at hpos; simp at hpos
    have hmap := (han.hasStrictDerivAt.hasStrictFDerivAt_equiv hne).map_nhds_eq_of_equiv
    have hN : ball c (min δ (m - x1)) ∈ 𝓝 c :=
      ball_mem_nhds c (lt_min hδ (by linarith [hx1.2]))
    have himg : E '' ball c (min δ (m - x1)) ∈ 𝓝 (E c) := by
      rw [← hmap]; exact image_mem_map hN
    rw [hEc] at himg
    obtain ⟨ρ, hρ, hsub⟩ := Metric.mem_nhds_iff.1 himg
    refine ⟨ρ, hρ, fun v hv hre => ?_⟩
    obtain ⟨w, hw, hwv⟩ := hsub hv
    have hwδ : w ∈ ball c δ := ball_subset_ball (min_le_left _ _) hw
    have hwm : w.re < m := by
      by_contra h
      have := hsign w hwδ (not_lt.1 h)
      rw [hwv] at this
      linarith
    have hwx : x1 < w.re := by
      have h1 : |(w - c).re| < m - x1 := by
        refine (Complex.abs_re_le_norm _).trans_lt ?_
        rw [← dist_eq_norm]
        exact (mem_ball.1 hw).trans_le (min_le_right _ _)
      have h2 : (w - c).re = w.re - m := by simp [hc]
      rw [h2] at h1
      linarith [(abs_lt.1 h1).1]
    have hws : w ∈ strip m := ⟨hx1.1.trans hwx, hwm⟩
    refine ⟨w, hws, hwx, ?_⟩
    rw [← hwv]; exact (hEq ⟨hwδ, hws⟩).symm
  choose ρ hρ hρs using hlocal
  set K : Set ℂ := (fun t : ℝ => (t:ℂ) * Complex.I) '' Icc 0 (2 * π) with hK
  have hKc : IsCompact K := isCompact_Icc.image (by fun_prop)
  set O : Set ℂ := ⋃ y : ℝ, ball ((J.edgeAngle y : ℂ) * Complex.I) (ρ y) with hO
  have hOo : IsOpen O := isOpen_iUnion fun _ => isOpen_ball
  have hKO : K ⊆ O := by
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨y, -, hy⟩ := edge_onto hJ hs
    refine mem_iUnion.2 ⟨y, ?_⟩
    show (s:ℂ) * Complex.I ∈ _
    rw [hy]
    exact mem_ball_self (hρ y)
  obtain ⟨ε, hε, hεO⟩ := hKc.exists_thickening_subset_open hOo hKO
  refine ⟨ε, hε, fun v h1 h2 => ?_⟩
  have h2π : (0:ℝ) < 2 * π := by positivity
  set n : ℤ := ⌊v.im / (2 * π)⌋ with hn
  set v' := v - ((2 * π * n : ℝ) : ℂ) * Complex.I with hv'
  have hre : v'.re = v.re := by simp [hv']
  have him : v'.im = v.im - 2 * π * n := by
    simp [hv']
  have him' : v'.im ∈ Icc 0 (2 * π) := by
    have a1 := Int.floor_le (v.im / (2 * π))
    have b1 := Int.lt_floor_add_one (v.im / (2 * π))
    rw [← hn] at a1 b1
    rw [le_div_iff₀ h2π] at a1
    rw [div_lt_iff₀ h2π] at b1
    rw [him]
    exact ⟨by linarith, by linarith⟩
  have hvO : v' ∈ O := by
    refine hεO (Metric.mem_thickening_iff.2 ⟨(v'.im:ℂ) * Complex.I, ⟨v'.im, him', rfl⟩, ?_⟩)
    have e : v' - (v'.im:ℂ) * Complex.I = ((v'.re : ℝ) : ℂ) := by
      apply Complex.ext
      · simp
      · simp
    rw [dist_eq_norm, e, Complex.norm_real, Real.norm_eq_abs, hre, abs_of_neg h2]
    linarith
  rw [hO, mem_iUnion] at hvO
  obtain ⟨y, hy⟩ := hvO
  obtain ⟨w, hws, hwx, hwv⟩ := hρs y v' hy (by rw [hre]; exact h2)
  refine ⟨w + ((2 * π * n : ℝ) : ℂ) * Complex.I, strip_shift hws _, by simpa using hwx, ?_⟩
  have h := per_int (m := m) (f := fun v => ((J.diskLift v - v).re)) (fun v hv => by
    try simp only
    rw [lift_add J hJ hv, add_sub_add_right_eq_sub]) hws n
  have h' := per_int (m := m) (f := fun v => ((J.diskLift v - v).im)) (fun v hv => by
    try simp only
    rw [lift_add J hJ hv, add_sub_add_right_eq_sub]) hws n
  have h3 := Complex.ext (z := J.diskLift (w + ((2 * π * n : ℝ) : ℂ) * Complex.I) -
    (w + ((2 * π * n : ℝ) : ℂ) * Complex.I)) (w := J.diskLift w - w) h h'
  rw [hwv, hv'] at h3
  linear_combination h3

/-- Points of the strip over `a' < re < 0` are sent into the annulus. -/
lemma exp_annulus {a' : ℝ} (ha' : 0 < a') {v : ℂ} (hv : v.re ∈ Ioo (Real.log a') 0) :
    a' < ‖Complex.exp v‖ ∧ ‖Complex.exp v‖ < 1 := by
  rw [Complex.norm_exp]
  refine ⟨?_, Real.exp_lt_one_iff.2 hv.2⟩
  have := Real.exp_lt_exp.2 hv.1
  rwa [Real.exp_log ha'] at this

set_option maxHeartbeats 1600000 in
theorem pieceMean_aux (p : PairParameters) (J : AnnularCut) (hJ : J.marked) (a : ℝ)
    (ha : a ∈ Ioo (0:ℝ) 1) (htc : testCircle J a) :
    ContinuousOn (fun z => J.physicalMean p (localCoord J.outer.diskChart z))
      (points (diskWin J)) ∧
    Real.circleAverage (fun z => J.physicalMean p (localCoord J.outer.diskChart z)) 0 a =
      J.outer.diskMean p 0 + Real.log a⁻¹ * J.slope p := by
  set H : ℂ → ℝ := fun z => J.physicalMean p (localCoord J.outer.diskChart z) with hH
  have hm : 0 < J.modulus := hJ.2.2.2.1
  set m := J.modulus with hmdef
  have h2π : (0:ℝ) < 2 * π := by positivity
  have hcontH : ContinuousOn H (points (diskWin J)) := by
    intro u hu
    obtain ⟨G, hG, he⟩ := mean_local p hJ hu
    have h : ContinuousAt (fun z => (G z).re) u :=
      Complex.continuous_re.continuousAt.comp hG.continuousAt
    exact (h.congr he.symm).continuousWithinAt
  refine ⟨hcontH, ?_⟩
  obtain ⟨hdd, hdn, hld, hle, hl0, hec, hem, he0, heI, het⟩ := edge_facts J hJ
  obtain ⟨M, hHM, hMdef, hMh, hMp⟩ := mean_data p hJ
  obtain ⟨L, d0, hd0, hLd, hLe, hLp, hLt, hturn⟩ := log_deriv J hJ
  rw [← hmdef] at hdd hld hle het hHM hMh hMp hLd hLe hLp hLt hturn
  obtain ⟨hreg, hright⟩ := regular_spec p hJ
  set R := J.regularMean p with hR
  obtain ⟨C, hRC⟩ := hreg.2.2.1
  rw [← hmdef] at hRC
  -- the function in the logarithmic coordinate of the disk
  obtain ⟨a', ha', hann⟩ := annulus_sub hJ ha htc
  have hla : Real.log a' < 0 := Real.log_neg ha'.1 (ha'.2.trans ha.2)
  have hlaa : Real.log a' < Real.log a := Real.log_lt_log ha'.1 ha'.2
  have hloga : Real.log a < 0 := Real.log_neg ha.1 ha.2
  set V : ℂ → ℝ := fun v => H (Complex.exp v) with hV
  have hVh : InnerProductSpace.HarmonicOnNhd V {z : ℂ | z.re ∈ Ioo (Real.log a') 0} := by
    intro v hv
    obtain ⟨h1, h2⟩ := exp_annulus ha'.1 hv
    obtain ⟨G, hG, he⟩ := mean_local p hJ (hann _ h1 h2)
    have h : InnerProductSpace.HarmonicAt (fun v => (G (Complex.exp v)).re) v :=
      (AnalyticAt.comp (g := G) (f := Complex.exp) hG analyticAt_cexp).harmonicAt_re
    refine (InnerProductSpace.harmonicAt_congr_nhds ?_).1 h
    have h3 : Tendsto Complex.exp (𝓝 v) (𝓝 (Complex.exp v)) := Complex.continuous_exp.tendsto v
    filter_upwards [h3.eventually he] with w hw
    exact hw.symm
  have hVp : ∀ z ∈ {z : ℂ | z.re ∈ Ioo (Real.log a') 0},
      V (z + (2 * π : ℝ) * Complex.I) = V z := by
    intro z _
    simp only [hV]
    rw [show ((2 * π : ℝ) : ℂ) * Complex.I = 2 * π * Complex.I by push_cast; ring,
      Complex.exp_periodic z]
  obtain ⟨FV, κV, hFVd, hFVv, hFVp⟩ := holo_of_harmonic hla hVh hVp
  obtain ⟨αV, hVm⟩ := mean_of_holo hla hFVd hFVp
  have hVI : ∀ x ∈ Ioo (Real.log a') 0,
      ∫ y in (0:ℝ)..2 * π, V (x + y * Complex.I) = αV + κV * x := by
    intro x hx
    rw [← hVm x hx]
    refine intervalIntegral.integral_congr fun y _ => hFVv _ ?_
    show ((x:ℂ) + y * Complex.I).re ∈ Ioo (Real.log a') 0
    simpa using hx
  -- the mean in the annulus
  obtain ⟨FM, κM, hFMd, hFMv, hFMp⟩ := holo_of_harmonic hm hMh hMp
  obtain ⟨αM, hMm⟩ := mean_of_holo hm hFMd hFMp
  have hMI : ∀ x ∈ Ioo 0 m, ∫ y in (0:ℝ)..2 * π, M (x + y * Complex.I) = αM + κM * x := by
    intro x hx
    rw [← hMm x hx]
    refine intervalIntegral.integral_congr fun y _ => hFMv _ ?_
    show ((x:ℂ) + y * Complex.I).re ∈ Ioo 0 m
    simpa using hx
  -- the collar
  obtain ⟨x1, hx1, B, hcol⟩ := collar hJ hLp hLt hla
  rw [← hmdef] at hx1 hcol
  have hVM : ∀ w ∈ strip m, x1 < w.re →
      (J.diskLift w).re ∈ Ioo (Real.log a') 0 ∧ V (J.diskLift w) = M w := by
    intro w hw hx
    have h1 := (hcol w hw hx).1
    have h2 : (J.diskLift w).re < 0 := by
      have h := (cut_read J hJ (w := w) hw).1
      have h' : ‖J.diskLog w‖ < 1 := by
        have h'' : J.diskLog w ∈ Metric.ball (0:ℂ) 1 := h
        rwa [mem_ball_zero_iff] at h''
      rw [← hle w hw, Complex.norm_exp] at h'
      exact Real.exp_lt_one_iff.1 h'
    refine ⟨⟨h1, h2⟩, ?_⟩
    show H (Complex.exp (J.diskLift w)) = M w
    rw [hle w hw]
    exact hHM w hw
  have hκ1 : κM = κV := by
    set S : Set ℂ := {z : ℂ | z.re ∈ Ioo x1 m} with hS
    have hSs : S ⊆ strip m := fun z hz => ⟨hx1.1.trans hz.1, hz.2⟩
    have hSo : IsOpen S := isOpen_Ioo.preimage Complex.continuous_re
    have hSc : Convex ℝ S := (convex_Ioo x1 m).linear_preimage Complex.reLm
    have hD : DifferentiableOn ℂ (fun w => FM w - FV (J.diskLift w)) S := by
      refine (hFMd.mono hSs).sub (hFVd.comp (hld.mono hSs) fun w hw => ?_)
      exact (hVM w (hSs hw) hw.1).1
    have hre : ∀ z ∈ S, (FM z - FV (J.diskLift z)).re = 0 := by
      intro z hz
      obtain ⟨h1, h2⟩ := hVM z (hSs hz) hz.1
      rw [Complex.sub_re, ← hFMv z (hSs hz), ← hFVv _ h1, h2, sub_self]
    set w0 : ℂ := (((x1 + m) / 2 : ℝ) : ℂ) with hw0
    have hw0S : w0 ∈ S := by
      show w0.re ∈ Ioo x1 m
      rw [hw0, Complex.ofReal_re]
      exact ⟨by linarith [hx1.2], by linarith [hx1.2]⟩
    have hw1S : w0 + ((2 * π : ℝ) : ℂ) * Complex.I ∈ S := by
      show (w0 + ((2 * π : ℝ) : ℂ) * Complex.I).re ∈ Ioo x1 m
      have : (w0 + ((2 * π : ℝ) : ℂ) * Complex.I).re = w0.re := by simp
      rw [this]; exact hw0S
    have h := const_of_re_const hSo hSc hD hre _ hw1S _ hw0S
    have h1 := hFMp w0 (hSs hw0S)
    have h2 := hFVp (J.diskLift w0) (hVM w0 (hSs hw0S) hw0S.1).1
    rw [lift_add J hJ (hSs hw0S)] at h
    rw [h1, h2] at h
    have h3 : Complex.I * (κM:ℂ) = Complex.I * (κV:ℂ) := by linear_combination h
    exact_mod_cast mul_left_cancel₀ Complex.I_ne_zero h3
  -- the three parts of the mean on a vertical segment
  obtain ⟨FR, κR, hFRd, hFRv, hFRp⟩ := holo_of_harmonic hm hreg.1 (fun z hz => by
    have h := hreg.2.1 z hz
    have hd : deck 1 z = z + ((2 * π : ℝ) : ℂ) * Complex.I := by simp [deck, fullTurn]
    rwa [hd] at h)
  obtain ⟨αR, hRm⟩ := mean_of_holo hm hFRd hFRp
  have hRI : ∀ x ∈ Ioo 0 m, ∫ y in (0:ℝ)..2 * π, R (x + y * Complex.I) = αR + κR * x := by
    intro x hx
    rw [← hRm x hx]
    refine intervalIntegral.integral_congr fun y _ => hFRv _ ?_
    show ((x:ℂ) + y * Complex.I).re ∈ Ioo 0 m
    simpa using hx
  have hsmem (x : ℝ) (hx : x ∈ Ioo 0 m) (y : ℝ) : (x:ℂ) + y * Complex.I ∈ strip m := by
    show ((x:ℂ) + y * Complex.I).re ∈ Ioo 0 m
    simpa using hx
  have hscont (f : ℂ → ℝ) (hf : ContinuousOn f (strip m)) (x : ℝ) (hx : x ∈ Ioo 0 m) :
      IntervalIntegrable (fun y : ℝ => f (x + y * Complex.I)) volume 0 (2 * π) := by
    refine Continuous.intervalIntegrable ?_ _ _
    exact hf.comp_continuous (by fun_prop) (hsmem x hx)
  have hζ : DifferentiableOn ℂ (fun w => -Complex.I * (J.diskLift w - w)) (strip m) :=
    (differentiableOn_const _).mul (hld.sub differentiableOn_id)
  obtain ⟨α1, h1m⟩ := mean_of_holo hm hζ (κ := 0) (fun z hz => by
    have h := lift_add J hJ hz
    try simp only
    rw [h, Complex.ofReal_zero, mul_zero, add_zero]
    ring)
  have hLi : DifferentiableOn ℂ (fun w => -Complex.I * L w) (strip m) :=
    (differentiableOn_const _).mul hLd
  obtain ⟨α2, h2m⟩ := mean_of_holo hm hLi (κ := 0) (fun z hz => by
    try simp only
    rw [hLp z hz, Complex.ofReal_zero, mul_zero, add_zero])
  have hsum : ∀ x ∈ Ioo 0 m, αM + κM * x =
      (αR + κR * x) + AnnularCut.γ p * α1 + chi p.q * α2 := by
    intro x hx
    have e1 : ∫ y in (0:ℝ)..2 * π, ((J.diskLift (x + y * Complex.I)).im - y) = α1 := by
      have h := h1m x hx
      rw [zero_mul, add_zero] at h
      rw [← h]
      refine intervalIntegral.integral_congr fun y _ => ?_
      simp
    have e2 : ∫ y in (0:ℝ)..2 * π, (L (x + y * Complex.I)).im = α2 := by
      have h := h2m x hx
      rw [zero_mul, add_zero] at h
      rw [← h]
      refine intervalIntegral.integral_congr fun y _ => ?_
      simp
    have i1 : IntervalIntegrable (fun y : ℝ => R (x + y * Complex.I)) volume 0 (2 * π) :=
      hscont R (fun z hz => (hreg.1 z hz).1.continuousAt.continuousWithinAt) x hx
    have i2 : IntervalIntegrable (fun y : ℝ => (J.diskLift (x + y * Complex.I)).im - y)
        volume 0 (2 * π) := by
      refine (Continuous.intervalIntegrable ?_ _ _)
      have h : Continuous fun y : ℝ => J.diskLift (x + y * Complex.I) :=
        hld.continuousOn.comp_continuous (by fun_prop) (hsmem x hx)
      exact (Complex.continuous_im.comp h).sub continuous_id
    have i3 : IntervalIntegrable (fun y : ℝ => (L (x + y * Complex.I)).im) volume 0 (2 * π) :=
      hscont (fun w => (L w).im)
        (Complex.continuous_im.comp_continuousOn hLd.continuousOn) x hx
    rw [← hMI x hx, ← hRI x hx, ← e1, ← e2,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add i1 (i2.const_mul _),
      ← intervalIntegral.integral_add (i1.add (i2.const_mul _)) (i3.const_mul _)]
    refine intervalIntegral.integral_congr fun y _ => ?_
    try simp only
    rw [hMdef, hturn _ (hsmem x hx y)]
    have : ((x:ℂ) + y * Complex.I).im = y := by simp
    rw [this]
  have hκ2 : κM = κR := by
    have h1 := hsum (m / 3) ⟨by linarith, by linarith⟩
    have h2 := hsum (2 * m / 3) ⟨by linarith, by linarith⟩
    have h3 : (κM - κR) * (m / 3) = 0 := by linear_combination h2 - h1
    rcases mul_eq_zero.1 h3 with h | h
    · linarith
    · linarith
  -- the slope from the data on the two edges
  set IL : ℝ := ∫ y in (0:ℝ)..2 * π, (AnnularCut.leftHeight p J y + AnnularCut.γ p * y) with hIL
  set IR : ℝ := ∫ y in (0:ℝ)..2 * π, (AnnularCut.rightHeight p J y + AnnularCut.γ p * y) with hIR
  have haesm (x : ℝ) (hx : x ∈ Ioo 0 m) : AEStronglyMeasurable
      (fun y : ℝ => R (x + y * Complex.I)) (volume.restrict (uIoc 0 (2 * π))) :=
    ((hscont R (fun z hz => (hreg.1 z hz).1.continuousAt.continuousWithinAt) x hx).def'
      ).aestronglyMeasurable
  have hL0 : Tendsto (fun x : ℝ => ∫ y in (0:ℝ)..2 * π, R (x + y * Complex.I)) (𝓝[>] 0)
      (𝓝 IL) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => C)
      ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [Ioo_mem_nhdsGT hm] with x hx using haesm x hx
    · filter_upwards [Ioo_mem_nhdsGT hm] with x hx
      exact Eventually.of_forall fun y _ => hRC _ (hsmem x hx y)
    · set E : Set ℝ := (range fun j : ℤ => J.driver + fullTurn * j) ∪
        (range fun j : ℤ => J.force + fullTurn * j) with hE
      have hEc : E.Countable := (countable_range _).union (countable_range _)
      filter_upwards [hEc.ae_notMem volume] with y hy _
      exact hreg.2.2.2.1 y fun j =>
        ⟨fun h => hy (Or.inl ⟨j, h.symm⟩), fun h => hy (Or.inr ⟨j, h.symm⟩)⟩
  have hRm' : Tendsto (fun x : ℝ => ∫ y in (0:ℝ)..2 * π, R (x + y * Complex.I)) (𝓝[<] m)
      (𝓝 IR) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => C)
      ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [Ioo_mem_nhdsLT hm] with x hx using haesm x hx
    · filter_upwards [Ioo_mem_nhdsLT hm] with x hx
      exact Eventually.of_forall fun y _ => hRC _ (hsmem x hx y)
    · set E : Set ℝ := ⋃ n : ℤ, (fun c : ℝ => c + 2 * π * n) '' (J.rightBank.changes : Set ℝ)
        with hE
      have hEc : E.Countable :=
        countable_iUnion fun _ => J.rightBank.changes.countable_toSet.image _
      filter_upwards [hEc.ae_notMem volume] with y hy _
      exact hreg.2.2.2.2 y fun h =>
        hy (mem_iUnion.2 ⟨⌊y / (2 * π)⌋, _, h, by simp only [fullTurn]; ring⟩)
  have hR0 : αR = IL := by
    have h : Tendsto (fun x : ℝ => αR + κR * x) (𝓝[>] 0) (𝓝 IL) := by
      refine hL0.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hm] with x hx using hRI x hx
    have h' : Tendsto (fun x : ℝ => αR + κR * x) (𝓝[>] 0) (𝓝 (αR + κR * 0)) := by
      have hc : Continuous fun x : ℝ => αR + κR * x := by fun_prop
      exact (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have := tendsto_nhds_unique h' h
    rwa [mul_zero, add_zero] at this
  have hR1 : αR + κR * m = IR := by
    have h : Tendsto (fun x : ℝ => αR + κR * x) (𝓝[<] m) (𝓝 IR) := by
      refine hRm'.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT hm] with x hx using hRI x hx
    have h' : Tendsto (fun x : ℝ => αR + κR * x) (𝓝[<] m) (𝓝 (αR + κR * m)) := by
      have hc : Continuous fun x : ℝ => αR + κR * x := by fun_prop
      exact (hc.tendsto m).mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique h' h
  have hslope : J.slope p = (IL / (2 * π) - IR / (2 * π)) / m := rfl
  have hκR : κR = -(2 * π) * J.slope p := by
    rw [hslope]
    have h : κR * m = IR - IL := by linear_combination hR1 - hR0
    have h2 : κR = (IR - IL) / m := by
      rw [eq_div_iff hm.ne']; exact h
    rw [h2]
    field_simp
    ring
  -- the value of the disk function
  obtain ⟨G, hGm, ⟨CG, hGC⟩, hGs⟩ := disk_data p (J := J)
  have hVG : αV = ∫ θ in (0:ℝ)..2 * π, G (cis θ) := by
    obtain ⟨ε, hε, hsurj⟩ := lift_surj hJ (x1 := x1) hx1
    have hev : ∀ᶠ t in 𝓝[<] (0:ℝ), t ∈ Ioo (max (Real.log a') (-ε)) 0 :=
      Ioo_mem_nhdsLT (max_lt hla (neg_lt_zero.2 hε))
    have hlim : Tendsto (fun t : ℝ => ∫ θ in (0:ℝ)..2 * π, V (t + θ * Complex.I)) (𝓝[<] 0)
        (𝓝 (∫ θ in (0:ℝ)..2 * π, G (cis θ))) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun _ => C + |AnnularCut.γ p| * B + |chi p.q| * B) ?_ ?_ intervalIntegrable_const ?_
      · filter_upwards [hev] with t ht
        have htm : t ∈ Ioo (Real.log a') 0 := ⟨(le_max_left _ _).trans_lt ht.1, ht.2⟩
        have hc : Continuous fun θ : ℝ => V (t + θ * Complex.I) := by
          have h : ContinuousOn V {z : ℂ | z.re ∈ Ioo (Real.log a') 0} :=
            fun z hz => (hVh z hz).1.continuousAt.continuousWithinAt
          refine h.comp_continuous (by fun_prop) fun θ => ?_
          show ((t:ℂ) + θ * Complex.I).re ∈ Ioo (Real.log a') 0
          simpa using htm
        exact hc.aestronglyMeasurable
      · filter_upwards [hev] with t ht
        refine Eventually.of_forall fun θ _ => ?_
        obtain ⟨w, hw, hx, hwv⟩ := hsurj (t + θ * Complex.I)
          (by simpa using (le_max_right _ _).trans_lt ht.1) (by simpa using ht.2)
        rw [← hwv, (hVM w hw hx).2, hMdef, Real.norm_eq_abs]
        obtain ⟨-, hb1, hb2⟩ := hcol w hw hx
        rw [← hturn w hw] at hb2
        refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
          (add_le_add (hRC w hw) ?_)) ?_)
        · rw [abs_mul]; exact mul_le_mul_of_nonneg_left hb1 (abs_nonneg _)
        · rw [abs_mul]; exact mul_le_mul_of_nonneg_left hb2 (abs_nonneg _)
      · set E : Set ℝ := J.edgeAngle '' (J.rightBank.changes : Set ℝ) with hE
        have hEc : E.Countable := J.rightBank.changes.countable_toSet.image _
        filter_upwards [ae_good J.outer, hEc.ae_notMem volume] with θ hθ hθE hmem
        obtain ⟨hθI, hθc⟩ := hθ hmem
        have hθI' : θ ∈ Ioo 0 (2 * π) := hθI
        obtain ⟨y, hy, hyθ⟩ := edge_onto hJ ⟨hθI'.1.le, hθI'.2.le⟩
        have hy0 : y ≠ 0 := by
          intro h; rw [h, he0] at hyθ; linarith [hθI'.1]
        have hy1 : y ≠ 2 * π := by
          intro h; rw [h, edge_two_pi J hJ] at hyθ; linarith [hθI'.2]
        have hyI : y ∈ Ioo 0 (2 * π) :=
          ⟨lt_of_le_of_ne hy.1 (Ne.symm hy0), lt_of_le_of_ne hy.2 hy1⟩
        have hfl : ⌊y / (2 * π)⌋ = 0 := by
          rw [Int.floor_eq_zero_iff]
          exact ⟨div_nonneg hy.1 h2π.le, (div_lt_one h2π).2 hyI.2⟩
        have hyc : y - 2 * π * (⌊y / (2 * π)⌋ : ℤ) ∉ J.rightBank.changes := by
          rw [hfl, Int.cast_zero, mul_zero, sub_zero]
          exact fun h => hθE ⟨y, h, hyθ⟩
        have hRlim := hright y hyI hyc
        rw [← hmdef] at hRlim
        have hrh : AnnularCut.rightHeight p J y = J.outer.boundary.value θ := by
          have h1 : AnnularCut.rightHeight p J y =
              J.rightBank.value (y - fullTurn * (⌊y / fullTurn⌋ : ℤ)) -
                (⌊y / fullTurn⌋ : ℤ) * p.r := rfl
          have h2 : J.rightBank.value y = if y ∈ Ioo 0 fullTurn then
              J.outer.boundary.value (J.edgeAngle y) else 0 := rfl
          rw [h1, show ⌊y / fullTurn⌋ = 0 from hfl, Int.cast_zero, mul_zero, sub_zero,
            zero_mul, sub_zero, h2, if_pos (show y ∈ Ioo 0 fullTurn from hyI), hyθ]
        obtain ⟨δ, hδ, F, hFd, hFq, hsign, hFc, -, hpos⟩ := edge_reflect J hJ y
        rw [← hmdef] at hFd hFq hsign hFc hpos
        set c : ℂ := (m:ℂ) + y * Complex.I with hc
        have han : AnalyticAt ℂ F c := hFd.analyticAt (ball_mem_nhds c hδ)
        have hne : deriv F c ≠ 0 := by
          intro h; rw [h] at hpos; simp at hpos
        have hstr := han.hasStrictDerivAt.hasStrictFDerivAt_equiv hne
        set e := hstr.toOpenPartialHomeomorph F with he
        have hec' : (e : ℂ → ℂ) = F := hstr.toOpenPartialHomeomorph_coe
        have hcs : c ∈ e.source := hstr.mem_toOpenPartialHomeomorph_source
        have hFcθ : F c = (θ:ℂ) * Complex.I := by rw [hFc, hyθ]
        have hct : (θ:ℂ) * Complex.I ∈ e.target := by
          have := e.map_source hcs
          rwa [hec', hFcθ] at this
        have hsymm : e.symm ((θ:ℂ) * Complex.I) = c := by
          have := e.left_inv hcs
          rwa [hec', hFcθ] at this
        have hpath : Tendsto (fun t : ℝ => (t:ℂ) + θ * Complex.I) (𝓝[<] 0)
            (𝓝 ((θ:ℂ) * Complex.I)) := by
          have hcp : Continuous fun t : ℝ => (t:ℂ) + θ * Complex.I := by fun_prop
          have h := hcp.tendsto 0
          rw [Complex.ofReal_zero, zero_add] at h
          exact h.mono_left nhdsWithin_le_nhds
        set ws : ℝ → ℂ := fun t => e.symm ((t:ℂ) + θ * Complex.I) with hws
        have hws0 : Tendsto ws (𝓝[<] 0) (𝓝 c) := by
          have h := (e.continuousAt_symm hct).tendsto
          rw [hsymm] at h
          exact h.comp hpath
        have hwsp : ∀ᶠ t in 𝓝[<] (0:ℝ), ws t ∈ strip m ∧
            J.diskLift (ws t) = (t:ℂ) + θ * Complex.I := by
          have h1 : ∀ᶠ t in 𝓝[<] (0:ℝ), ws t ∈ ball c (min δ m) :=
            hws0.eventually (ball_mem_nhds c (lt_min hδ hm))
          have h2 : ∀ᶠ t : ℝ in 𝓝[<] (0:ℝ), (t:ℂ) + θ * Complex.I ∈ e.target :=
            hpath.eventually (e.open_target.mem_nhds hct)
          filter_upwards [h1, h2, self_mem_nhdsWithin] with t h1 h2 h3
          have hF : F (ws t) = (t:ℂ) + θ * Complex.I := by
            have := e.right_inv h2
            rwa [hec'] at this
          have hδ' : ws t ∈ ball c δ := ball_subset_ball (min_le_left _ _) h1
          have hlt : (ws t).re < m := by
            by_contra h
            have := hsign _ hδ' (not_lt.1 h)
            rw [hF] at this
            have h3' : t < 0 := h3
            simp at this
            linarith
          have hgt : 0 < (ws t).re := by
            have h4 : |(ws t - c).re| < m := by
              refine (Complex.abs_re_le_norm _).trans_lt ?_
              rw [← dist_eq_norm]
              exact (mem_ball.1 h1).trans_le (min_le_right _ _)
            have h5 : (ws t - c).re = (ws t).re - m := by simp [hc]
            rw [h5] at h4
            linarith [(abs_lt.1 h4).1]
          have hs : ws t ∈ strip m := ⟨hgt, hlt⟩
          exact ⟨hs, (hFq ⟨hδ', hs⟩).symm.trans hF⟩
        have hwsw : Tendsto ws (𝓝[<] 0) (𝓝[strip m] c) :=
          tendsto_nhdsWithin_iff.2 ⟨hws0, hwsp.mono fun t h => h.1⟩
        have hA : Tendsto (fun t => R (ws t)) (𝓝[<] 0)
            (𝓝 (AnnularCut.rightHeight p J y + AnnularCut.γ p * y)) := hRlim.comp hwsw
        have hBt : Tendsto (fun t => (J.diskLift (ws t)).im - (ws t).im) (𝓝[<] 0)
            (𝓝 (θ - y)) := by
          have h := (tendsto_const_nhds (x := θ) (f := 𝓝[<] (0:ℝ))).sub
            ((Complex.continuous_im.tendsto c).comp hws0)
          have e1 : c.im = y := by simp [hc]
          rw [e1] at h
          refine h.congr' ?_
          filter_upwards [hwsp] with t ht
          simp only [Function.comp, ht.2]
          simp
        have hCt : Tendsto (fun t => J.diskTurn (ws t)) (𝓝[<] 0) (𝓝 0) := by
          obtain ⟨s, hs⟩ := hLt y
          have h := (Complex.continuous_im.tendsto _).comp (hs.comp hwsw)
          rw [Complex.ofReal_im] at h
          refine h.congr' ?_
          filter_upwards [hwsp] with t ht
          exact (hturn _ ht.1).symm
        have hAll := (hA.add (hBt.const_mul (AnnularCut.γ p))).add (hCt.const_mul (chi p.q))
        have hval : AnnularCut.rightHeight p J y + AnnularCut.γ p * y +
            AnnularCut.γ p * (θ - y) + chi p.q * 0 = G (cis θ) := by
          rw [(hGs θ hθI hθc).2, hrh]; ring
        rw [hval] at hAll
        refine hAll.congr' ?_
        filter_upwards [hwsp, hev] with t ht ht'
        have htm : t ∈ Ioo (Real.log a') 0 := ⟨(le_max_left _ _).trans_lt ht'.1, ht'.2⟩
        have h1 : V ((t:ℂ) + θ * Complex.I) = M (ws t) := by
          show H (Complex.exp ((t:ℂ) + θ * Complex.I)) = M (ws t)
          rw [← ht.2, hle _ ht.1]
          exact hHM _ ht.1
        rw [h1, hMdef]
    have h : Tendsto (fun t : ℝ => αV + κV * t) (𝓝[<] 0)
        (𝓝 (∫ θ in (0:ℝ)..2 * π, G (cis θ))) := by
      refine hlim.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT hla] with t ht using hVI t ht
    have h' : Tendsto (fun t : ℝ => αV + κV * t) (𝓝[<] 0) (𝓝 (αV + κV * 0)) := by
      have hc : Continuous fun t : ℝ => αV + κV * t := by fun_prop
      exact (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have := tendsto_nhds_unique h' h
    rwa [mul_zero, add_zero] at this
  have hcirc : ∫ θ in (0:ℝ)..2 * π, H (circleMap 0 a θ) = αV + κV * Real.log a := by
    rw [← hVI _ ⟨hlaa, hloga⟩]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [hV, circleMap, zero_add, Complex.exp_add, ← Complex.ofReal_exp,
      Real.exp_log ha.1]
  rw [Real.circleAverage_def, smul_eq_mul, hcirc, diskMean_eq p hGm hGC hGs, ← hVG, Real.log_inv,
    ← hκ1, hκ2, hκR]
  field_simp

end MeanEnd

/-! The piece (ig-general, 23 December 2026). Replace the last sorry; not a word of the statement changes. -/

theorem pieceMean : PieceMean := by
  intro p _ J hJ _ a ha htc
  exact pieceMean_aux p J hJ a ha htc

end IGBlueprint.Root802

#print axioms IGBlueprint.Root802.pieceMean
