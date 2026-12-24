import IGBlueprint.S77OrderedData
import IGBlueprint.S77SupportData
import IGBlueprint.S78AnnulusData
import IGBlueprint.S79GaussianData
import IGBlueprint.S80ClockData
import IGBlueprint.S80EntranceData
import IGBlueprint.S81EndsData
import IGBlueprint.Lib.N81_1FinRev
import IGBlueprint.Lib.N81_2FinTrunc
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.N73_1FinSym
import IGBlueprint.Lib.N20_0EntranceLaw
import IGBlueprint.Lib.N1_1Mirror
import IGBlueprint.Lib.N14_1RecordLimit
import IGBlueprint.Lib.N38_6FinAsm
import IGBlueprint.Lib.N26_1FinRead
import IGBlueprint.Lib.N22_1FinPathMeas
import IGBlueprint.S76LimitData
import IGBlueprint.S29ConesData
import IGBlueprint.S29BanksData
import IGBlueprint.S30AccessData
import IGBlueprint.S60ShoreData

/-!
# Node 81.2: the pieces and the root `n81_2_root`

Taken over from `81.2/Root81_2.lean` of the other group (lines 37 to 1012), text and names unchanged; what the library has already is left out.
-/

/-!
# Root of `Domination on two ends` (node 81.2)

The node is proved from the text of 81.1, the text of 78.1 at the levels `u + s`, `u + t` with one
added clause on its experiments (`ExperimentsEndWell`), and the pieces
`SingleLevel`, `EndsAe`, `StubMeasurability`, `Truncation`,
`InitialGivenObservation`, `TerminalFromObservation`, `ReversedEnds`.

The argument.  Only one side is read from experiments: at one early level `u + q`, at which the end
stubs are single almost surely, the two stubs have a law absolutely continuous with respect to
(canonical law for the first statistic) × (some law).  The same applied to the inverted reversed
pair gives that the second stub alone is dominated by the canonical law for the second statistic,
and two measure facts give the product.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Root812

-- the curve space keeps only the topology of its metric, as elsewhere in the library
attribute [-instance] curveTopology


/-! ### Node texts, word for word -/

def T81_1 : Prop := ∀ (p : PairParameters), p.good → ∀ (P : Measure DirectedPair),
    OrderedResampling p P →
    (∀ᵐ x ∂P, let j := windingStats p x.1
      x.1.windingEnds p j.1 j.2 ∧ x.2.windingEnds p j.1 j.2 ∧ windingStats p x.2 = j) ∧
    Recovers P Prod.fst (fun x => windingStats p x.1) ∧
    Recovers P Prod.snd (fun x => windingStats p x.1) ∧
    Conditional P (windingStats p ∘ Prod.fst) id (fun _ J => OrderedResampling p J) ∧
    (∀ β, ∀ᵐ x ∂canonicalPair p β, (windingStats p x.1).1 = β) ∧
    OrderedResampling p.swap (P.map directedReverse)

def T81_2 : Prop := ∀ (p : PairParameters), p.good → ∀ (j : ℝ × ℝ) (P : Measure DirectedPair),
    fixedEnds p j P →
    ∃ N : ℕ, ∃ E : ℕ → Set DirectedPair, Monotone E ∧ (∀ n, MeasurableSet (E n)) ∧
      P (⋃ n, E n)ᶜ = 0 ∧
      ∀ n ≥ N, ∀ m ≥ n, ((P.restrict (E n)).map (tailStubObservation m ∘ Prod.fst)) ≪
          stubReference p j (-(m : ℝ)) (-(m : ℝ))


/-! ### Pieces -/

/-- Almost surely both paths, the second read from its other end, have single tips at all levels `u + r`,
`r` rational. -/
def SingleTips (P : Measure DirectedPair) (u : ℝ) : Prop :=
  ∀ᵐ x ∂P, ∀ r : ℚ, singleTip x.1 (u + r) ∧ singleTip (invertedReverse x.1) (u + r)

/-- There is a level `u` with single tips at all `u + r`. -/
def SingleLevel : Prop := ∀ (p : PairParameters), p.good → ∀ (P : Measure DirectedPair),
  OrderedResampling p P → ∃ u : ℝ, SingleTips P u

/-- At such a level the deep end stubs are single and ordered, almost surely. -/
def EndsAe : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair), p.good → OrderedResampling p P →
  ∀ u : ℝ, SingleTips P u → ∀ s t : ℚ, u + s ≤ -2 → u + t ≤ -2 →
    ∀ᵐ x ∂P, singleEnds x.1 (u + s) (u + t)

/-- The retained data and the single-tip event are measurable up to null sets. -/
def StubMeasurability : Prop := ∀ (p : PairParameters), p.good → ∀ (P : Measure DirectedPair),
  OrderedResampling p P → ∀ s t : ℝ,
    AEMeasurable (fun x : DirectedPair => retainedPair x.1 s t) P ∧
    NullMeasurableSet {x : DirectedPair | singleEnds x.1 s t} P

/-- The canonical stub is the law of a measurable observation. -/
def CanonicalMeasurability : Prop := ∀ (p : PairParameters), p.good → ∀ (m : ℕ) (β : ℝ),
  AEMeasurable (fun a : PlaneRay => a.prefixTo (-(m : ℝ)))
    (wpLaw p.q p.ρ (-β/Real.sqrt p.q))

/-- An earlier stub is one measurable function of a later stub. -/
def Truncation : Prop := ∀ s t : ℝ, s ≤ t → ∃ f : Curve → Curve, Measurable f ∧
  (∀ (p : PairParameters), p.good → ∀ (P : Measure DirectedPair), OrderedResampling p P →
    ∀ᵐ x ∂P, orderedPrefix x.1 s = f (orderedPrefix x.1 t)) ∧
  (∀ (p : PairParameters), p.good → ∀ β : ℝ,
    ∀ᵐ e ∂wpLaw p.q p.ρ (-β/Real.sqrt p.q), e.prefixTo s = f (e.prefixTo t))

/-- An experiment of 78.1 over the single-tip event at the two levels. -/
def baseExperiment (p : PairParameters) (P : Measure DirectedPair) (s t : ℝ)
    (R : Measure OuterTrial) : Prop :=
  0 < P {x | singleEnds x.1 s t} ∧
  R.map OuterTrial.full = P.restrict {x | singleEnds x.1 s t} ∧
  OuterTrial.observationKernel p R ∧ ∀ D : ℝ, ∃ R', OuterTrial.deeper p R R' D

def onSuccess (R : Measure OuterTrial) : Measure OuterTrial := R.restrict {x | x.test = true}

/-- Given the outer observation, the initial stub at an early level is dominated by the canonical
law for the first winding statistic. -/
def InitialGivenObservation : Prop := ∀ (p : PairParameters), p.good → ∀ (j : ℝ × ℝ)
  (P : Measure DirectedPair), fixedEnds p j P →
  ∀ (s t : ℝ) (R : Measure OuterTrial), baseExperiment p P s t R →
  ∃ (D : ℕ → Set OuterTrial) (l : ℕ → ℕ), (∀ k, MeasurableSet (D k)) ∧
    onSuccess R (⋃ k, D k)ᶜ = 0 ∧
    ∀ k, ((onSuccess R).restrict (D k)).map
        (fun x => (orderedPrefix x.full.1 (-(l k : ℝ)), x.observation)) ≪
      (canonicalStub p j.1 (-(l k : ℝ))).prod
        (((onSuccess R).restrict (D k)).map OuterTrial.observation)

/-- On success the first observed line meets the end of the crossing path before it meets the
pole. The definitions of an experiment do not give this: they ask of an observed line only that it
ends at the pole. -/
def EndsBeforePole (R : Measure OuterTrial) : Prop :=
  ∀ᵐ x ∂onSuccess R,
    x.observation.paths.1.firstTime {(x.crossing.1.map (x.data.logPoint ∘ value)).finish} <
      x.observation.paths.1.firstTime {pole}

/-- The text of 78.1 at the levels `u + s`, `u + t`, with `EndsBeforePole (R n)` added for each of its
experiments. -/
def ExperimentsEndWell : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair),
    p.good → OrderedResampling p P → ∀ u : ℝ, SingleTips P u →
    ∃ N : ℕ,
      (∃ s t : ℚ, s ≤ -(N : ℚ) ∧ t ≤ -(N : ℚ) ∧ 0 < P {x | singleEnds x.1 (u + s) (u + t)}) ∧
      ∀ s t : ℚ, s ≤ -(N : ℚ) → t ≤ -(N : ℚ) →
      let F := fun x : DirectedPair => retainedPair x.1 (u + s) (u + t)
      let J := P.restrict {x | singleEnds x.1 (u + s) (u + t)}
      ∃ (R : ℕ → Measure OuterTrial) (L : ℕ → (Curve × Curve × ℤ) → Measure OuterTrial),
        (∀ n, (R n).map OuterTrial.full = J ∧ OuterTrial.observationKernel p (R n) ∧
          Given (R n) (fun x => F x.full) id (L n) ∧ (∀ D : ℝ, ∃ R', OuterTrial.deeper p (R n) R' D) ∧
          EndsBeforePole (R n)) ∧
        ∀ᵐ z ∂J.map F, ∃ n, 0 < L n z {x | x.test = true}

/-- The inverted terminal stub at an early level is read from the outer observation. -/
def TerminalFromObservation : Prop := ∀ (p : PairParameters), p.good →
  ∀ (P : Measure DirectedPair), OrderedResampling p P →
  ∀ (s t : ℝ) (R : Measure OuterTrial), baseExperiment p P s t R → EndsBeforePole R →
  ∃ g : ℕ → OuterObservation → Curve, (∀ l, Measurable (g l)) ∧
    ∀ᵐ x ∂onSuccess R, ∃ l₀ : ℕ, ∀ l ≥ l₀,
      orderedPrefix (invertedReverse x.full.1) (-(l : ℝ)) = g l x.observation

/-- Inversion with reversal exchanges the two winding statistics. -/
def ReversedEnds : Prop := ∀ (p : PairParameters) (A : Curve), A ∈ properCurves →
  ∀ j₀ j₁ : ℝ, A.windingEnds p j₀ j₁ → (invertedReverse A).windingEnds p.swap j₁ j₀

/-! ### Measure facts -/

/-- A product domination may take over the law of the second coordinate. -/
theorem prod_change {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ν : Measure (X × Y)) (α : Measure X) (lam β : Measure Y)
    [SFinite α] [SFinite lam] [SFinite β]
    (h₁ : ν ≪ α.prod lam) (h₂ : ν.map Prod.snd ≪ β) : ν ≪ α.prod β := by
  refine Measure.AbsolutelyContinuous.mk fun S hS h0 => ?_
  set B : Set Y := {y | α ((fun x => (x,y)) ⁻¹' S) ≠ 0} with hB
  have hBm : MeasurableSet B :=
    (measurable_measure_prodMk_right hS) (measurableSet_singleton 0).compl
  have hβ : β B = 0 := by
    rw [Measure.prod_apply_symm hS,
      lintegral_eq_zero_iff (measurable_measure_prodMk_right hS)] at h0
    exact ae_iff.1 h0
  have h1 : ν (Prod.snd ⁻¹' B) = 0 := by
    rw [← Measure.map_apply measurable_snd hBm]; exact h₂ hβ
  have h2 : ν (S \ Prod.snd ⁻¹' B) = 0 := by
    have hm : MeasurableSet (S \ Prod.snd ⁻¹' B) := hS.diff (measurable_snd hBm)
    apply h₁
    rw [Measure.prod_apply_symm hm,
      lintegral_eq_zero_iff (measurable_measure_prodMk_right hm)]
    filter_upwards with y
    by_cases hy : y ∈ B
    · have : (fun x => (x,y)) ⁻¹' (S \ Prod.snd ⁻¹' B) = ∅ :=
        eq_empty_of_forall_notMem fun x hx => hx.2 hy
      simp [this]
    · have h : α ((fun x => (x,y)) ⁻¹' S) = 0 := not_not.1 hy
      exact measure_mono_null (fun x hx => hx.1) h
  refine measure_mono_null (fun z hz => ?_) (measure_union_null h1 h2)
  by_cases h : z ∈ Prod.snd ⁻¹' B
  exacts [Or.inl h, Or.inr ⟨hz, h⟩]

/-- Countably many smaller measures which together see every set of `ν` see it on a cover. -/
theorem density_cover {X ι : Type*} [MeasurableSpace X] [Countable ι] (ν : Measure X)
    [IsFiniteMeasure ν] (ρ : ι → Measure X) (hle : ∀ i, ρ i ≤ ν)
    (hsee : ∀ A, MeasurableSet A → (∀ i, ρ i A = 0) → ν A = 0) :
    ∃ B : ι → Set X, (∀ i, MeasurableSet (B i)) ∧ ν (⋃ i, B i)ᶜ = 0 ∧
      ∀ i, ν.restrict (B i) ≪ ρ i := by
  have hfin : ∀ i, IsFiniteMeasure (ρ i) := fun i => isFiniteMeasure_of_le ν (hle i)
  have hwd : ∀ i, ν.withDensity ((ρ i).rnDeriv ν) = ρ i := fun i => by
    have := hfin i
    exact Measure.withDensity_rnDeriv_eq (ρ i) ν (Measure.absolutelyContinuous_of_le (hle i))
  have hm : ∀ i, Measurable ((ρ i).rnDeriv ν) := fun i => Measure.measurable_rnDeriv _ _
  set B : ι → Set X := fun i => {x | (ρ i).rnDeriv ν x ≠ 0} with hB
  have hBm : ∀ i, MeasurableSet (B i) := fun i => (hm i) (measurableSet_singleton 0).compl
  refine ⟨B, hBm, ?_, fun i => Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_⟩
  · refine hsee _ (MeasurableSet.iUnion hBm).compl fun i => ?_
    rw [← hwd i, withDensity_apply_eq_zero (hm i)]
    refine measure_mono_null (t := ∅) (fun x hx => ?_) measure_empty
    exact (hx.2 (mem_iUnion.2 ⟨i, hx.1⟩)).elim
  · rw [← hwd i, withDensity_apply_eq_zero (hm i)] at h0
    rw [Measure.restrict_apply hs, inter_comm]
    exact h0

/-! ### The integer costs nothing -/

theorem integer_total :
    weight Measure.count (fun j : ℤ => (1/2 : ℝ)^(j.natAbs+1)) univ ≠ ∞ := by
  have hs : Summable (fun j : ℤ => (1/2 : ℝ)^(j.natAbs+1)) := by
    have h : Summable (fun n : ℕ => (1/2 : ℝ)^(n+1)) :=
      (summable_nat_add_iff 1).2 summable_geometric_two
    exact Summable.of_nat_of_neg (by simpa using h) (by simpa using h)
  unfold weight
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_count,
    ← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs]
  exact ENNReal.ofReal_ne_top

theorem integer_atom (k : ℤ) : integerReference {k} ≠ 0 := by
  have h1 : weight Measure.count (fun j : ℤ => (1/2 : ℝ)^(j.natAbs+1)) {k} ≠ 0 := by
    unfold weight
    rw [withDensity_apply _ (measurableSet_singleton k), Measure.restrict_singleton,
      lintegral_smul_measure, lintegral_dirac]
    simp only [Measure.count_singleton, one_smul, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    positivity
  unfold integerReference normalize
  rw [Measure.smul_apply, smul_eq_mul]
  exact mul_ne_zero (ENNReal.inv_ne_zero.2 integer_total) h1

instance : SFinite integerReference := by
  unfold integerReference normalize weight; infer_instance

theorem integer_all {P : ℤ → Prop} (h : ∀ᵐ k ∂integerReference, P k) (k : ℤ) : P k := by
  by_contra hk
  exact integer_atom k (measure_mono_null (by rintro x rfl; exact hk) (ae_iff.1 h))

theorem add_integer (ρ : Measure (Curve × Curve × ℤ)) (l₁ l₂ : Measure Curve)
    [SFinite l₁] [SFinite l₂]
    (h : ρ.map (fun x => (x.1, x.2.1)) ≪ l₁.prod l₂) :
    ρ ≪ l₁.prod (l₂.prod integerReference) := by
  have hg : Measurable (fun x : Curve × Curve × ℤ => (x.1, x.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  refine Measure.AbsolutelyContinuous.mk fun S hS h0 => ?_
  have hsec : ∀ k : ℤ, MeasurableSet {ab : Curve × Curve | (ab.1, ab.2, k) ∈ S} := fun k =>
    (measurable_fst.prodMk (measurable_snd.prodMk measurable_const)) hS
  have h1 : ∀ᵐ a ∂l₁, ∀ᵐ b ∂l₂, ∀ k : ℤ, (a, b, k) ∉ S := by
    rw [Measure.prod_apply hS, lintegral_eq_zero_iff (measurable_measure_prodMk_left hS)] at h0
    filter_upwards [h0] with a ha
    have ha' : ∀ᵐ bk ∂l₂.prod integerReference, bk ∉ Prod.mk a ⁻¹' S :=
      measure_eq_zero_iff_ae_notMem.1 ha
    filter_upwards [Measure.ae_ae_of_ae_prod ha'] with b hb k
    exact integer_all hb k
  have h2 : ∀ k : ℤ, ρ {x | (x.1, x.2.1, k) ∈ S} = 0 := by
    intro k
    have h3 : l₁.prod l₂ {ab : Curve × Curve | (ab.1, ab.2, k) ∈ S} = 0 := by
      rw [Measure.prod_apply (hsec k),
        lintegral_eq_zero_iff (measurable_measure_prodMk_left (hsec k))]
      filter_upwards [h1] with a ha
      exact measure_eq_zero_iff_ae_notMem.2 (ha.mono fun b hb => hb k)
    have h4 := h h3
    rwa [Measure.map_apply hg (hsec k)] at h4
  refine measure_mono_null (t := ⋃ k : ℤ, {x : Curve × Curve × ℤ | (x.1, x.2.1, k) ∈ S})
    (fun x hx => ?_) (measure_iUnion_null h2)
  exact mem_iUnion.2 ⟨x.2.2, hx⟩

/-! ### Inversion with reversal is a measurable involution -/

theorem invert_twice : invert ∘ invert = (id : Sph → Sph) := by
  funext x
  induction x using OnePoint.rec with
  | infty =>
    show invert (pt 0) = pole
    exact if_pos rfl
  | coe w =>
    show invert (invert (pt w)) = pt w
    by_cases hw : w = 0
    · subst hw
      rw [show invert (pt 0) = pole from if_pos rfl]
      rfl
    · rw [show invert (pt w) = pt w⁻¹ from if_neg hw,
        show invert (pt w⁻¹) = pt w⁻¹⁻¹ from if_neg (inv_ne_zero hw), inv_inv]

theorem invertedReverse_twice (A : Curve) : invertedReverse (invertedReverse A) = A := by
  have hi := IGBlueprint.Lib.SphereTopology.continuous_invert
  unfold invertedReverse
  rw [IGBlueprint.Lib.N3_2.rev_map isCompact_univ (subset_univ _) hi.continuousOn,
    IGBlueprint.Lib.N73_1Fin.map_map_univ _ hi hi, invert_twice,
    IGBlueprint.Lib.N1_1.map_id, IGBlueprint.Lib.N14_1.rev_rev_curve]

theorem measurable_directedReverse : Measurable directedReverse := by
  have h : Measurable invertedReverse :=
    IGBlueprint.Lib.N73_1Fin.continuous_invertedReverse.measurable
  exact (h.comp measurable_fst).prodMk (h.comp measurable_snd)

def reverseEquiv : DirectedPair ≃ᵐ DirectedPair where
  toFun := directedReverse
  invFun := directedReverse
  left_inv x := Prod.ext (invertedReverse_twice x.1) (invertedReverse_twice x.2)
  right_inv x := Prod.ext (invertedReverse_twice x.1) (invertedReverse_twice x.2)
  measurable_toFun := measurable_directedReverse
  measurable_invFun := measurable_directedReverse

/-! ### Canonical stubs -/

theorem good_swap (p : PairParameters) (hp : p.good) : p.swap.good := by
  refine ⟨hp.1, ?_, ?_⟩
  · show 0 < p.r - p.d
    linarith [hp.2.2]
  · show p.r - p.d < p.r
    linarith [hp.2.1]

theorem wp_prob (p : PairParameters) (hp : p.good) (β : ℝ) :
    IsProbabilityMeasure (wpLaw p.q p.ρ (-β/Real.sqrt p.q)) := by
  have hρ : -2 < p.ρ := by
    have hl : 0 < lam p.q := by
      have : 0 < p.q := hp.1.1
      have : 0 < Real.sqrt p.q := Real.sqrt_pos.2 this
      unfold lam InteractingSLE.sleLambda
      exact div_pos Real.pi_pos this
    have e : p.ρ = p.r/lam p.q - 2 := by
      unfold PairParameters.ρ PairParameters.left PairParameters.right; ring
    have : 0 < p.r/lam p.q := div_pos (hp.2.1.trans hp.2.2) hl
    linarith
  exact (Classical.epsilon_spec (IGBlueprint.Lib.N20_0.exists_planeLaw hp.1.1 hρ)).1

theorem canonical_finite (p : PairParameters) (hp : p.good) (β t : ℝ) :
    IsFiniteMeasure (canonicalStub p β t) := by
  have := wp_prob p hp β
  unfold canonicalStub; infer_instance

/-- The two stubs at an integer level. -/
def Z (l : ℕ) (x : DirectedPair) : Curve × Curve :=
  (orderedPrefix x.1 (-(l : ℝ)), orderedPrefix (invertedReverse x.1) (-(l : ℝ)))

/-! ### One side -/

section

/-- The canonical stub is the law of a measurable observation. -/
theorem canonicalMeasurability : CanonicalMeasurability := by
  intro p hp m β
  have hq : 0 < p.q := hp.1.1
  have hρ : -2 < p.ρ := by
    have hl : 0 < lam p.q := div_pos Real.pi_pos (Real.sqrt_pos.2 hq)
    have e : p.ρ = p.r / lam p.q - 2 := by
      simp only [PairParameters.ρ, PairParameters.left, PairParameters.right]; ring
    have : 0 < p.r / lam p.q := div_pos (hp.2.1.trans hp.2.2) hl
    linarith
  refine ⟨_, IGBlueprint.Lib.N26_1Fin.measurable_prefCurve (T := fun _ => -(m : ℝ))
    measurable_const, ?_⟩
  filter_upwards [IGBlueprint.Lib.N38_6Fin.wp_reg (-β/Real.sqrt p.q) hq hρ,
    (IGBlueprint.Lib.N38_6Fin.wp_law' (-β/Real.sqrt p.q) hq hρ).2.1] with e he he'
  have hc := IGBlueprint.Lib.N20_0.continuous_of_generated he.1
  have h0 : Tendsto e.η atBot (𝓝 0) := (he.1 (-(m : ℝ))).1
  exact (IGBlueprint.Lib.N26_1Fin.prefCurve_eq (fun _ => -(m : ℝ))
    (IGBlueprint.Lib.N22_1Fin.starts_of ⟨hc.1, hc.2, he'.2.1⟩ h0)).symm

variable (h781 : ExperimentsEndWell) (h811 : T81_1) (hlev : SingleLevel) (hends : EndsAe)
  (hmeas : StubMeasurability) (hcan : CanonicalMeasurability) (htr : Truncation) (hfw : InitialGivenObservation)
  (hterm : TerminalFromObservation)

include hmeas in
theorem Z_meas (p : PairParameters) (hp : p.good) (P : Measure DirectedPair)
    (hP : OrderedResampling p P) (l : ℕ) : AEMeasurable (Z l) P := by
  have h := (hmeas p hp P hP (-(l : ℝ)) (-(l : ℝ))).1
  exact (measurable_fst.prodMk (measurable_fst.comp measurable_snd)).comp_aemeasurable h

include h811 htr in
/-- One function takes both stubs, and both canonical laws, to an earlier level. -/
theorem raise (p : PairParameters) (hp : p.good) (P : Measure DirectedPair)
    (hP : OrderedResampling p P) (s t u : ℝ) (hs : u ≤ s) (ht : u ≤ t) :
    ∃ f g : Curve → Curve, Measurable f ∧ Measurable g ∧
      (∀ᵐ x ∂P, orderedPrefix x.1 u = f (orderedPrefix x.1 s)) ∧
      (∀ᵐ x ∂P, orderedPrefix (invertedReverse x.1) u =
        g (orderedPrefix (invertedReverse x.1) t)) ∧
      (∀ β : ℝ, ∀ᵐ e ∂wpLaw p.q p.ρ (-β/Real.sqrt p.q), e.prefixTo u = f (e.prefixTo s)) := by
  obtain ⟨f, hf, hfP, hfc⟩ := htr u s hs
  obtain ⟨g, hg, hgP, -⟩ := htr u t ht
  have hP' : OrderedResampling p.swap (P.map directedReverse) := (h811 p hp P hP).2.2.2.2.2
  refine ⟨f, g, hf, hg, hfP p hp P hP, ?_, hfc p hp⟩
  exact ae_of_ae_map measurable_directedReverse.aemeasurable
    (hgP p.swap (good_swap p hp) _ hP')

include hcan in
theorem canonical_map (p : PairParameters) (hp : p.good) (β : ℝ) (a b : ℕ) (f : Curve → Curve)
    (hf : Measurable f)
    (h : ∀ᵐ e ∂wpLaw p.q p.ρ (-β/Real.sqrt p.q),
      e.prefixTo (-(b : ℝ)) = f (e.prefixTo (-(a : ℝ)))) :
    (canonicalStub p β (-(a : ℝ))).map f = canonicalStub p β (-(b : ℝ)) := by
  unfold canonicalStub
  rw [AEMeasurable.map_map_of_aemeasurable hf.aemeasurable (hcan p hp a β)]
  exact Measure.map_congr (h.mono fun e he => he.symm)

include h781 h811 hlev hends hmeas hcan htr hfw hterm in
theorem one_side (p : PairParameters) (hp : p.good) (j : ℝ × ℝ) (P : Measure DirectedPair)
    (hP : fixedEnds p j P) :
    ∃ (G : (ℚ × ℚ) × ℕ × ℕ × ℕ → Set DirectedPair) (M : (ℚ × ℚ) × ℕ × ℕ × ℕ → ℕ),
      (∀ i, MeasurableSet (G i)) ∧ P (⋃ i, G i)ᶜ = 0 ∧
      ∀ i, ∃ lam : Measure Curve, SFinite lam ∧
        (P.restrict (G i)).map (Z (M i)) ≪ (canonicalStub p j.1 (-(M i : ℝ))).prod lam := by
  have hR : OrderedResampling p P := hP.1
  have : IsProbabilityMeasure P := hR.1
  obtain ⟨u, hu⟩ := hlev p hp P hR
  obtain ⟨N, -, h78⟩ := h781 p P hp hR u hu
  -- one pair of base levels
  have base : ∀ st : ℚ × ℚ, st.1 ≤ -(N : ℚ) → st.2 ≤ -(N : ℚ) →
      0 < P {x | singleEnds x.1 (u + st.1) (u + st.2)} →
      ∃ (G : ℕ × ℕ × ℕ → Set DirectedPair), (∀ i, MeasurableSet (G i)) ∧
        (∀ᵐ x ∂P, singleEnds x.1 (u + st.1) (u + st.2) → x ∈ ⋃ i, G i) ∧
        ∀ i : ℕ × ℕ × ℕ, ∃ lam : Measure Curve, SFinite lam ∧
          (P.restrict (G i)).map (Z i.2.2) ≪ (canonicalStub p j.1 (-(i.2.2 : ℝ))).prod lam := by
    rintro ⟨s, t⟩ hs ht hpos
    simp only at hs ht hpos ⊢
    set Ev : Set DirectedPair := {x | singleEnds x.1 (u + s) (u + t)} with hEv
    set F : DirectedPair → Curve × Curve × ℤ := fun x => retainedPair x.1 (u + s) (u + t) with hF
    have hFm : AEMeasurable F P := (hmeas p hp P hR (u + s) (u + t)).1
    set F' := hFm.mk F with hF'
    have hF'm : Measurable F' := hFm.measurable_mk
    have hFF' : F =ᵐ[P] F' := hFm.ae_eq_mk
    obtain ⟨W, hWsub, hWm, hWae⟩ :=
      (hmeas p hp P hR (u + s) (u + t)).2.exists_measurable_subset_ae_eq
    set J := P.restrict Ev with hJ
    have hJW : J = P.restrict W := (Measure.restrict_congr_set hWae).symm
    have hJP : J ≪ P := Measure.absolutelyContinuous_of_le Measure.restrict_le_self
    have hJF : F =ᵐ[J] F' := hJP.ae_le hFF'
    set ν := J.map F' with hν
    have hJFν : J.map F = ν := Measure.map_congr hJF
    obtain ⟨R, L, hRL, hsome⟩ := h78 s t hs ht
    have hfullm : Measurable OuterTrial.full := by
      have h : Measurable (fun T : OuterTrial =>
          (T.observation, T.data, T.auxiliary, T.crossing, T.full, T.field, T.test)) :=
        comap_measurable _
      exact h.snd.snd.snd.snd.fst
    have hfull : ∀ n, AEMeasurable OuterTrial.full (R n) := fun _ => hfullm.aemeasurable
    have hbase : ∀ n, baseExperiment p P (u + s) (u + t) (R n) := fun n =>
      ⟨hpos, (hRL n).1, (hRL n).2.1, (hRL n).2.2.2.1⟩
    have hac : ∀ n, (R n).map OuterTrial.full ≪ P := fun n => by rw [(hRL n).1]; exact hJP
    have htrans : ∀ n (q : DirectedPair → Prop), (∀ᵐ x ∂P, q x) → ∀ᵐ x ∂R n, q x.full :=
      fun n q h => ae_of_ae_map (hfull n) ((hac n).ae_le h)
    have hRfin : ∀ n, IsFiniteMeasure (R n) := fun n => by
      have h1 : (R n).map OuterTrial.full univ = J univ := by rw [(hRL n).1]
      rw [Measure.map_apply_of_aemeasurable (hfull n) MeasurableSet.univ, preimage_univ] at h1
      exact ⟨by rw [h1]; exact measure_lt_top _ _⟩
    have hobs : Measurable (fun T : OuterTrial =>
        (T.observation,T.data,T.auxiliary,T.crossing,T.full,T.field,T.test)) :=
      comap_measurable _
    have hob : Measurable OuterTrial.observation := hobs.fst
    have htest : MeasurableSet {x : OuterTrial | x.test = true} :=
      hobs.snd.snd.snd.snd.snd.snd (measurableSet_singleton true)
    have hmapF : ∀ n, AEMeasurable (fun x : OuterTrial => F x.full) (R n) := fun n =>
      (hFm.mono_ac (hac n)).comp_aemeasurable (hfull n)
    have hmapF' : ∀ n, (R n).map (fun x => F' x.full) = ν := fun n => by
      show (R n).map (F' ∘ OuterTrial.full) = ν
      rw [← AEMeasurable.map_map_of_aemeasurable hF'm.aemeasurable (hfull n), (hRL n).1]
    have hFR : ∀ n, ∀ᵐ x ∂R n, F x.full = F' x.full := fun n => htrans n _ hFF'
    -- the covering sets of each experiment
    choose D lv hDm hD0 hDdom using fun n => hfw p hp j P hP (u + s) (u + t) (R n) (hbase n)
    choose g hgm hg using fun n => hterm p hp P hR (u + s) (u + t) (R n) (hbase n) (hRL n).2.2.2.2
    have hT : ∀ (n l : ℕ), AEMeasurable
        (fun x : OuterTrial => orderedPrefix (invertedReverse x.full.1) (-(l : ℝ))) (R n) :=
      fun n l => ((Z_meas hmeas p hp P hR l).snd.mono_ac (hac n)).comp_aemeasurable (hfull n)
    have hS : ∀ (n l : ℕ), AEMeasurable
        (fun x : OuterTrial => orderedPrefix x.full.1 (-(l : ℝ))) (R n) :=
      fun n l => ((Z_meas hmeas p hp P hR l).fst.mono_ac (hac n)).comp_aemeasurable (hfull n)
    set valid : ℕ × ℕ × ℕ → Prop := fun i =>
      lv i.1 i.2.1 ≤ i.2.2 ∧ -(i.2.2 : ℝ) ≤ u + s ∧ -(i.2.2 : ℝ) ≤ u + t with hvalid
    set E : ℕ × ℕ × ℕ → Set OuterTrial := fun i =>
      if valid i then D i.1 i.2.1 ∩
        {x | (hT i.1 i.2.2).mk _ x = g i.1 i.2.2 x.observation} else ∅ with hE
    have hEm : ∀ i, MeasurableSet (E i) := fun i => by
      rw [hE]; dsimp only
      split_ifs
      · exact (hDm _ _).inter
          (((hT i.1 i.2.2).measurable_mk.prodMk ((hgm _ _).comp hob)) measurableSet_diagonal)
      · exact MeasurableSet.empty
    set ρ : ℕ × ℕ × ℕ → Measure (Curve × Curve × ℤ) := fun i =>
      ((onSuccess (R i.1)).restrict (E i)).map (fun x => F' x.full) with hρ
    have hle : ∀ i, (onSuccess (R i.1)).restrict (E i) ≤ R i.1 := fun i =>
      Measure.restrict_le_self.trans Measure.restrict_le_self
    have hρle : ∀ i, ρ i ≤ ν := fun i => by
      rw [← hmapF' i.1]
      refine Measure.le_iff.2 fun A hA => ?_
      have hm : ∀ μ : Measure OuterTrial, μ ≤ R i.1 →
          AEMeasurable (fun x => F' x.full) μ := fun μ hμ =>
        hF'm.comp_aemeasurable ((hfull i.1).mono_ac (Measure.absolutelyContinuous_of_le hμ))
      rw [hρ]; dsimp only
      rw [Measure.map_apply_of_aemeasurable (hm _ (hle i)) hA,
        Measure.map_apply_of_aemeasurable (hm _ le_rfl) hA]
      exact hle i _
    have hsee : ∀ A, MeasurableSet A → (∀ i, ρ i A = 0) → ν A = 0 := by
      intro A hA h0
      have hzero : ∀ n, ∀ᵐ z ∂ν, z ∈ A → L n z {x | x.test = true} = 0 := by
        intro n
        have hfm : AEMeasurable OuterTrial.full (onSuccess (R n)) :=
          (hfull n).mono_ac (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
        have hsucc : ∀ᵐ x ∂onSuccess (R n), F' x.full ∉ A := by
          have h1 : ∀ i : ℕ × ℕ × ℕ, i.1 = n → ∀ᵐ x ∂onSuccess (R n), x ∈ E i → F' x.full ∉ A := by
            rintro i rfl
            refine (ae_restrict_iff' (hEm i)).1 ?_
            have h2 := h0 i
            rw [hρ] at h2; dsimp only at h2
            rw [Measure.map_apply_of_aemeasurable
              (show AEMeasurable (fun x : OuterTrial => F' x.full) ((onSuccess (R i.1)).restrict (E i)) from
                hF'm.comp_aemeasurable ((hfull i.1).mono_ac
                  (Measure.absolutelyContinuous_of_le (hle i)))) hA] at h2
            exact measure_eq_zero_iff_ae_notMem.1 h2
          have h3 : ∀ᵐ x ∂onSuccess (R n), ∀ i : ℕ × ℕ × ℕ, i.1 = n → x ∈ E i → F' x.full ∉ A := by
            rw [ae_all_iff]
            intro i
            by_cases hi : i.1 = n
            · exact (h1 i hi).mono fun x hx _ => hx
            · exact ae_of_all _ fun x h => (hi h).elim
          have h4 : ∀ᵐ x ∂onSuccess (R n), x ∈ ⋃ k, D n k :=
            mem_ae_iff.2 (hD0 n)
          have h5 : ∀ᵐ x ∂onSuccess (R n), ∀ l : ℕ,
              (hT n l).mk _ x = orderedPrefix (invertedReverse x.full.1) (-(l : ℝ)) := by
            rw [ae_all_iff]
            exact fun l => ae_restrict_of_ae ((hT n l).ae_eq_mk.mono fun x hx => hx.symm)
          filter_upwards [h3, h4, h5, hg n] with x hx hxD hxT hxg
          obtain ⟨k, hk⟩ := mem_iUnion.1 hxD
          obtain ⟨l₀, hl₀⟩ := hxg
          obtain ⟨a, ha⟩ := exists_nat_ge (-(u + s))
          obtain ⟨b, hb⟩ := exists_nat_ge (-(u + t))
          set l := max (max (lv n k) l₀) (max a b) with hl
          have hal : (a : ℝ) ≤ l := by exact_mod_cast (le_max_left a b).trans (le_max_right _ _)
          have hbl : (b : ℝ) ≤ l := by exact_mod_cast (le_max_right a b).trans (le_max_right _ _)
          have hv : valid (n, k, l) :=
            ⟨(le_max_left _ _).trans (le_max_left _ _), show -(l : ℝ) ≤ u + s by linarith,
              show -(l : ℝ) ≤ u + t by linarith⟩
          refine hx (n, k, l) rfl ?_
          rw [hE]; dsimp only
          rw [if_pos hv]
          refine ⟨hk, ?_⟩
          show (hT n l).mk _ x = g n l x.observation
          rw [hxT l]
          exact hl₀ l ((le_max_right _ _).trans (le_max_left _ _))
        have hsucc0 : R n {x | F x.full ∈ A ∧ x.test = true} = 0 := by
          rw [measure_eq_zero_iff_ae_notMem]
          have h1 := (ae_restrict_iff' htest).1 hsucc
          filter_upwards [h1, hFR n] with x hx hxF hmem
          exact hx hmem.2 (hxF ▸ hmem.1)
        obtain ⟨-, -, hK, -, hid⟩ := (hRL n).2.2.1
        have h6 := hid A {x | x.test = true} hA htest
        have h7 : {ω : OuterTrial | F ω.full ∈ A ∧ id ω ∈ {x : OuterTrial | x.test = true}}
            = {x | F x.full ∈ A ∧ x.test = true} := rfl
        rw [h7, hsucc0] at h6
        set Φ : OuterTrial → Curve × Curve × ℤ := (hmapF n).mk _ with hΦ
        have hΦm : Measurable Φ := (hmapF n).measurable_mk
        have hΦe : (fun x : OuterTrial => F x.full) =ᵐ[R n] Φ := (hmapF n).ae_eq_mk
        have hΦν : (R n).map Φ = ν := by
          rw [← Measure.map_congr hΦe, ← hJFν,
            show J = (R n).map OuterTrial.full from (hRL n).1.symm]
          exact (AEMeasurable.map_map_of_aemeasurable
            (hFm.mono_ac (hac n)) (hfull n)).symm
        have hKν : AEMeasurable (L n) ν := by
          rw [Measure.map_congr hΦe, hΦν] at hK; exact hK
        have hKe : AEMeasurable (fun z => L n z {x | x.test = true}) ν :=
          (Measure.measurable_coe htest).comp_aemeasurable hKν
        have h8 : ∫⁻ ω in (fun x : OuterTrial => F x.full) ⁻¹' A,
              L n (F ω.full) {x | x.test = true} ∂R n
            = ∫⁻ z in A, L n z {x | x.test = true} ∂ν := by
          have hset : (fun x : OuterTrial => F x.full) ⁻¹' A =ᵐ[R n] Φ ⁻¹' A :=
            hΦe.preimage A
          rw [Measure.restrict_congr_set hset, ← hΦν, Measure.restrict_map hΦm hA,
            lintegral_map' _ hΦm.aemeasurable]
          · exact lintegral_congr_ae (ae_restrict_of_ae (hΦe.mono fun x hx => by
              show L n (F x.full) _ = L n (Φ x) _
              rw [show F x.full = Φ x from hx]))
          · refine hKe.mono_ac (Measure.absolutelyContinuous_of_le ?_)
            rw [← Measure.restrict_map hΦm hA, hΦν]
            exact Measure.restrict_le_self
        rw [h8] at h6
        have h9 := (lintegral_eq_zero_iff' hKe.restrict).1 h6.symm
        exact (ae_restrict_iff' hA).1 h9
      rw [hJFν] at hsome
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hsome, ae_all_iff.2 hzero] with z hz hz0 hzA
      obtain ⟨n, hn⟩ := hz
      exact hn.ne' (hz0 n hzA)
    have hνfin : IsFiniteMeasure ν := by rw [hν]; infer_instance
    obtain ⟨B, hBm, hB0, hBac⟩ := density_cover ν ρ hρle hsee
    set G : ℕ × ℕ × ℕ → Set DirectedPair := fun i => if valid i then F' ⁻¹' B i ∩ W else ∅ with hG
    refine ⟨G, fun i => ?_, ?_, fun i => ?_⟩
    · rw [hG]; dsimp only
      split_ifs
      exacts [(hF'm (hBm i)).inter hWm, MeasurableSet.empty]
    · have h1 : ∀ᵐ x ∂J, F' x ∈ ⋃ i, B i := by
        refine ae_of_ae_map hF'm.aemeasurable ?_
        exact mem_ae_iff.2 hB0
      have h2 : ∀ᵐ x ∂P, x ∈ W → F' x ∈ ⋃ i, B i := by
        rw [hJW] at h1; exact (ae_restrict_iff' hWm).1 h1
      have hbad : ∀ᵐ y ∂P, y ∈ W → ∀ i, F' y ∈ B i → valid i := by
        have h3 : ∀ᵐ y ∂J, ∀ i, F' y ∈ B i → valid i := by
          rw [ae_all_iff]
          intro i
          by_cases hv : valid i
          · exact ae_of_all _ fun _ _ => hv
          have hρ0 : ρ i = 0 := by
            have : E i = ∅ := by rw [hE]; exact if_neg hv
            rw [hρ]; simp [this]
          have h4 : ν (B i) = 0 := by
            have := hBac i
            rw [hρ0, Measure.absolutelyContinuous_zero_iff, Measure.restrict_eq_zero] at this
            exact this
          refine ae_of_ae_map (p := fun z => z ∈ B i → valid i) hF'm.aemeasurable ?_
          exact (measure_eq_zero_iff_ae_notMem.1 h4).mono fun z hz h => (hz h).elim
        rw [hJW] at h3; exact (ae_restrict_iff' hWm).1 h3
      filter_upwards [h2, hbad, hWae.mem_iff] with x hx hxv hxW hxE
      have hxW' : x ∈ W := hxW.2 hxE
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hx hxW')
      refine mem_iUnion.2 ⟨i, ?_⟩
      rw [hG]; dsimp only
      rw [if_pos (hxv hxW' i hi)]
      exact ⟨hi, hxW'⟩
    · by_cases hv : valid i
      swap
      · refine ⟨0, inferInstance, ?_⟩
        have : G i = ∅ := by rw [hG]; exact if_neg hv
        rw [this, Measure.restrict_empty, Measure.map_zero]
        exact Measure.AbsolutelyContinuous.zero _
      obtain ⟨n, k, l⟩ := i
      obtain ⟨hlv, hls, hlt⟩ := hv
      simp only at hlv hls hlt
      set μk := (onSuccess (R n)).restrict (D n k) with hμk
      set μ := (onSuccess (R n)).restrict (E (n,k,l)) with hμ
      have hEsub : E (n,k,l) ⊆ D n k := by
        rw [hE]; dsimp only
        split_ifs
        exacts [inter_subset_left, empty_subset _]
      have hμμk : μ ≤ μk := Measure.restrict_mono hEsub le_rfl
      have hμR : μ ≤ R n := hle (n,k,l)
      have hμkR : μk ≤ R n := Measure.restrict_le_self.trans Measure.restrict_le_self
      have hμac := Measure.absolutelyContinuous_of_le hμR
      have hμkac := Measure.absolutelyContinuous_of_le hμkR
      have : IsFiniteMeasure (R n) := hRfin n
      have : IsFiniteMeasure μk := isFiniteMeasure_of_le _ hμkR
      have : IsFiniteMeasure μ := isFiniteMeasure_of_le _ hμR
      obtain ⟨f₁, f₂, hf₁, hf₂, hP₁, hP₂, hc⟩ :=
        raise h811 htr p hp P hR (u + s) (u + t) (-(l : ℝ)) hls hlt
      obtain ⟨f, hf, hfP, hfc⟩ := htr (-(l : ℝ)) (-(lv n k : ℝ))
        (neg_le_neg (by exact_mod_cast hlv))
      set α := canonicalStub p j.1 (-(l : ℝ)) with hα
      set αk := canonicalStub p j.1 (-(lv n k : ℝ)) with hαk
      have : IsFiniteMeasure α := canonical_finite p hp _ _
      have : IsFiniteMeasure αk := canonical_finite p hp _ _
      have hαf : αk.map f = α :=
        canonical_map hcan p hp j.1 _ _ f hf (hfc p hp j.1)
      set lam := (μk.map OuterTrial.observation).map (g n l) with hlam
      refine ⟨lam, by rw [hlam]; infer_instance, ?_⟩
      set S := fun x : OuterTrial => orderedPrefix x.full.1 (-(l : ℝ)) with hSd
      set Sk := fun x : OuterTrial => orderedPrefix x.full.1 (-(lv n k : ℝ)) with hSkd
      have hpair : AEMeasurable (fun x => (Sk x, x.observation)) μk :=
        ((hS n (lv n k)).mono_ac hμkac).prodMk hob.aemeasurable
      have hSkμ : AEMeasurable (fun x => (Sk x, x.observation)) μ :=
        ((hS n (lv n k)).mono_ac hμac).prodMk hob.aemeasurable
      have h1 : μ.map (fun x => (Sk x, x.observation)) ≪
          αk.prod (μk.map OuterTrial.observation) := by
        refine (Measure.absolutelyContinuous_of_le ?_).trans (hDdom n k)
        refine Measure.le_iff.2 fun A hA => ?_
        rw [Measure.map_apply_of_aemeasurable hSkμ hA, Measure.map_apply_of_aemeasurable hpair hA]
        exact hμμk _
      have h2 : μ.map (fun x => (S x, x.observation)) ≪
          α.prod (μk.map OuterTrial.observation) := by
        have e1 : μ.map (fun x => (S x, x.observation))
            = (μ.map (fun x => (Sk x, x.observation))).map (Prod.map f id) := by
          rw [AEMeasurable.map_map_of_aemeasurable (hf.prodMap measurable_id).aemeasurable hSkμ]
          refine Measure.map_congr (hμac.ae_le ((htrans n _ (hfP p hp P hR)).mono fun x hx => ?_))
          exact Prod.ext hx rfl
        have e2 : α.prod (μk.map OuterTrial.observation)
            = (αk.prod (μk.map OuterTrial.observation)).map (Prod.map f id) := by
          rw [← Measure.map_prod_map αk _ hf measurable_id, Measure.map_id, hαf]
        rw [e1, e2]
        exact h1.map (hf.prodMap measurable_id)
      have h3 : μ.map (fun x => (Z l x.full)) ≪ α.prod lam := by
        have hSμ : AEMeasurable (fun x => (S x, x.observation)) μ :=
          ((hS n l).mono_ac hμac).prodMk hob.aemeasurable
        have e1 : μ.map (fun x => Z l x.full)
            = (μ.map (fun x => (S x, x.observation))).map (Prod.map id (g n l)) := by
          rw [AEMeasurable.map_map_of_aemeasurable
            (measurable_id.prodMap (hgm n l)).aemeasurable hSμ]
          refine Measure.map_congr ?_
          have h4 : ∀ᵐ x ∂μ, x ∈ E (n,k,l) := ae_restrict_mem (hEm _)
          filter_upwards [h4, hμac.ae_le (hT n l).ae_eq_mk] with x hx hxT
          have hv : valid (n,k,l) := ⟨hlv, hls, hlt⟩
          rw [hE] at hx; dsimp only at hx
          rw [if_pos hv] at hx
          exact Prod.ext rfl (hxT.trans hx.2)
        have e2 : α.prod lam
            = (α.prod (μk.map OuterTrial.observation)).map (Prod.map id (g n l)) := by
          rw [← Measure.map_prod_map α _ measurable_id (hgm n l), Measure.map_id]
        rw [e1, e2]
        exact h2.map (measurable_id.prodMap (hgm n l))
      -- from the experiment to the pair
      set h : Curve × Curve × ℤ → Curve × Curve := fun z => (f₁ z.1, f₂ z.2.1) with hh
      have hhm : Measurable h :=
        (hf₁.comp measurable_fst).prodMk (hf₂.comp (measurable_fst.comp measurable_snd))
      have hZh : ∀ᵐ x ∂P, Z l x = h (F' x) := by
        filter_upwards [hP₁, hP₂, hFF'] with x h1 h2 h3
        rw [hh]; dsimp only
        rw [← h3]
        exact Prod.ext h1 h2
      have hGi : G (n,k,l) = F' ⁻¹' B (n,k,l) ∩ W := by
        rw [hG]; exact if_pos ⟨hlv, hls, hlt⟩
      have e1 : (P.restrict (G (n,k,l))).map (Z l) = (ν.restrict (B (n,k,l))).map h := by
        rw [hGi, ← Measure.restrict_restrict (hF'm (hBm _)), ← hJW, hν,
          Measure.restrict_map hF'm (hBm _), Measure.map_map hhm hF'm]
        exact Measure.map_congr (ae_restrict_of_ae (hJP.ae_le hZh))
      have e2 : (ρ (n,k,l)).map h = μ.map (fun x => Z l x.full) := by
        have hm : AEMeasurable (fun x : OuterTrial => F' x.full) μ :=
          hF'm.comp_aemeasurable ((hfull n).mono_ac hμac)
        show (μ.map (fun x => F' x.full)).map h = _
        rw [AEMeasurable.map_map_of_aemeasurable hhm.aemeasurable hm]
        exact Measure.map_congr (hμac.ae_le ((htrans n _ hZh).mono fun x hx => hx.symm))
      show (P.restrict (G (n,k,l))).map (Z l) ≪ α.prod lam
      rw [e1]
      exact ((hBac _).map hhm).trans (e2 ▸ h3)
  -- all pairs of base levels
  set good : ℚ × ℚ → Prop := fun st =>
    st.1 ≤ -(N : ℚ) ∧ st.2 ≤ -(N : ℚ) ∧ 0 < P {x | singleEnds x.1 (u + st.1) (u + st.2)} with hgood
  choose G hGm hGc hGd using fun (st : {st // good st}) => base st.1 st.2.1 st.2.2.1 st.2.2.2
  refine ⟨fun i => if h : good i.1 then G ⟨i.1,h⟩ i.2 else ∅, fun i => i.2.2.2,
    fun i => ?_, ?_, fun i => ?_⟩
  · dsimp only
    split_ifs
    exacts [hGm _ _, MeasurableSet.empty]
  · set M0 : ℕ := max N ⌈u + 2⌉₊ with hM0
    set q : ℚ := -(M0 : ℚ) with hq
    have hqN : q ≤ -(N : ℚ) := neg_le_neg (by exact_mod_cast le_max_left N ⌈u + 2⌉₊)
    have hq2 : u + (q : ℝ) ≤ -2 := by
      have h : u + 2 ≤ (M0 : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast le_max_right N ⌈u + 2⌉₊)
      rw [hq]; push_cast; linarith
    have hae := hends p P hp hR u hu q q hq2 hq2
    have hpos : 0 < P {x | singleEnds x.1 (u + q) (u + q)} := by
      refine pos_iff_ne_zero.2 fun h0 => ?_
      obtain ⟨x, hx, hx'⟩ := (hae.and (measure_eq_zero_iff_ae_notMem.1 h0)).exists
      exact hx' hx
    have hg : good (q, q) := ⟨hqN, hqN, hpos⟩
    have h2 := hGc ⟨(q, q), hg⟩
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [hae, h2] with x hx hxG hmem
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hxG hx)
    refine hmem (mem_iUnion.2 ⟨((q, q), i), ?_⟩)
    simp only [dif_pos hg]; exact hi
  · dsimp only
    split_ifs with h
    · exact hGd _ _
    · refine ⟨0, inferInstance, ?_⟩
      rw [Measure.restrict_empty, Measure.map_zero]
      exact Measure.AbsolutelyContinuous.zero _

end

/-- One success set of each side. -/
abbrev PairIndex := ((ℚ × ℚ) × ℕ × ℕ × ℕ) × ((ℚ × ℚ) × ℕ × ℕ × ℕ)

/-! ### The node -/

theorem n81_2_root (h781 : ExperimentsEndWell) (h811 : T81_1) (hlev : SingleLevel) (hends : EndsAe)
    (hmeas : StubMeasurability)
    (htr : Truncation) (hfw : InitialGivenObservation)
    (hterm : TerminalFromObservation) (hrev : ReversedEnds) : T81_2 := by
  intro p hp j P hP
  have hR : OrderedResampling p P := hP.1
  have : IsProbabilityMeasure P := hR.1
  have hps : p.swap.good := good_swap p hp
  set P' := P.map directedReverse with hP'd
  have hP'R : OrderedResampling p.swap P' := (h811 p hp P hR).2.2.2.2.2
  have hP' : fixedEnds p.swap (j.2, j.1) P' := by
    refine ⟨hP'R, ?_⟩
    have h : ∀ᵐ x ∂P,
        (directedReverse x).1.windingEnds p.swap j.2 j.1 ∧
        (directedReverse x).2.windingEnds p.swap j.2 j.1 := by
      filter_upwards [hP.2, hR.2.1] with x hx hprop
      exact ⟨hrev p _ hprop.1 _ _ hx.1, hrev p _ hprop.2 _ _ hx.2⟩
    exact (reverseEquiv.measurableEmbedding.ae_map_iff).2 h
  obtain ⟨G, M, hGm, hG0, hGd⟩ :=
    one_side h781 h811 hlev hends hmeas canonicalMeasurability htr hfw hterm p hp j P hP
  obtain ⟨G', M', hG'm, hG'0, hG'd⟩ :=
    one_side h781 h811 hlev hends hmeas canonicalMeasurability htr hfw hterm p.swap hps (j.2, j.1) P' hP'
  set α : ℕ → Measure Curve := fun m => canonicalStub p j.1 (-(m : ℝ)) with hα
  set β : ℕ → Measure Curve := fun m => canonicalStub p.swap j.2 (-(m : ℝ)) with hβ
  have hαf : ∀ m, IsFiniteMeasure (α m) := fun m => canonical_finite p hp _ _
  have hβf : ∀ m, IsFiniteMeasure (β m) := fun m => canonical_finite p.swap hps _ _
  -- a domination at one level holds at every earlier level
  have up : ∀ (q : PairParameters), q.good → ∀ (γ : ℝ) (Q : Measure DirectedPair),
      OrderedResampling q Q → ∀ (μ : Measure DirectedPair), μ ≤ Q →
      ∀ (a b : ℕ), a ≤ b → ∀ (lam : Measure Curve) [SFinite lam],
      μ.map (Z a) ≪ (canonicalStub q γ (-(a : ℝ))).prod lam →
      ∃ lam' : Measure Curve, SFinite lam' ∧
        μ.map (Z b) ≪ (canonicalStub q γ (-(b : ℝ))).prod lam' := by
    intro q hq γ Q hQ μ hμ a b hab lam _ h
    have : IsProbabilityMeasure Q := hQ.1
    have hab' : -(b : ℝ) ≤ -(a : ℝ) := neg_le_neg (by exact_mod_cast hab)
    obtain ⟨f, g, hf, hg, h1, h2, hc⟩ := raise h811 htr q hq Q hQ _ _ _ hab' hab'
    have : IsFiniteMeasure (canonicalStub q γ (-(a : ℝ))) := canonical_finite q hq _ _
    refine ⟨lam.map g, inferInstance, ?_⟩
    have hμac := Measure.absolutelyContinuous_of_le hμ
    have hZa : AEMeasurable (Z a) μ := (Z_meas hmeas q hq Q hQ a).mono_ac hμac
    have e1 : μ.map (Z b) = (μ.map (Z a)).map (Prod.map f g) := by
      rw [AEMeasurable.map_map_of_aemeasurable (hf.prodMap hg).aemeasurable hZa]
      refine Measure.map_congr (hμac.ae_le ?_)
      filter_upwards [h1, h2] with x hx1 hx2
      exact Prod.ext hx1 hx2
    have e2 : (canonicalStub q γ (-(b : ℝ))).prod (lam.map g)
        = ((canonicalStub q γ (-(a : ℝ))).prod lam).map (Prod.map f g) := by
      rw [← Measure.map_prod_map _ _ hf hg, canonical_map canonicalMeasurability q hq γ a b f hf (hc γ)]
    rw [e1, e2]
    exact h.map (hf.prodMap hg)
  -- the two sides together
  set H : PairIndex → Set DirectedPair := fun i => G i.1 ∩ directedReverse ⁻¹' G' i.2 with hH
  set K : PairIndex → ℕ := fun i => max (M i.1) (M' i.2) with hK
  have hHm : ∀ i, MeasurableSet (H i) := fun i =>
    (hGm _).inter (measurable_directedReverse (hG'm _))
  have both : ∀ i, ∀ m ≥ K i, (P.restrict (H i)).map (Z m) ≪ (α m).prod (β m) := by
    intro i m hm
    set μ := P.restrict (H i) with hμ
    obtain ⟨lam, hlam, h1⟩ := hGd i.1
    obtain ⟨lam', hlam', h2⟩ := hG'd i.2
    obtain ⟨lm, hlm, h3⟩ := up p hp j.1 P hR (P.restrict (G i.1)) Measure.restrict_le_self
      (M i.1) m ((le_max_left _ _).trans hm) lam h1
    have h4 : μ.map (Z m) ≪ (α m).prod lm := by
      refine (Measure.absolutelyContinuous_of_le ?_).trans h3
      have hm1 : AEMeasurable (Z m) (P.restrict (G i.1)) :=
        (Z_meas hmeas p hp P hR m).mono_ac
          (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
      have hm0 : AEMeasurable (Z m) μ :=
        (Z_meas hmeas p hp P hR m).mono_ac
          (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
      refine Measure.le_iff.2 fun A hA => ?_
      rw [Measure.map_apply_of_aemeasurable hm0 hA, Measure.map_apply_of_aemeasurable hm1 hA]
      exact Measure.restrict_mono inter_subset_left le_rfl _
    -- the second stub alone, from the reversed pair
    obtain ⟨lm', hlm', h5⟩ := up p.swap hps j.2 P' hP'R (P'.restrict (G' i.2))
      Measure.restrict_le_self (M' i.2) m ((le_max_right _ _).trans hm) lam' h2
    have h6 : (μ.map (Z m)).map Prod.snd ≪ β m := by
      have hP'p : IsProbabilityMeasure P' := hP'R.1
      have hZ' : AEMeasurable (Z m) (P'.restrict (G' i.2)) :=
        (Z_meas hmeas p.swap hps P' hP'R m).mono_ac
          (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
      have h7 : (P'.restrict (G' i.2)).map (fun x => (Z m x).1) ≪ β m := by
        have e : (P'.restrict (G' i.2)).map (fun x => (Z m x).1)
            = ((P'.restrict (G' i.2)).map (Z m)).map Prod.fst :=
          (AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hZ').symm
        rw [e]
        refine (h5.map measurable_fst).trans ?_
        show (((β m).prod lm').map Prod.fst) ≪ β m
        rw [Measure.map_fst_prod]
        exact Measure.smul_absolutelyContinuous
      have hZμ : AEMeasurable (Z m) μ :=
        (Z_meas hmeas p hp P hR m).mono_ac
          (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
      have e1 : (μ.map (Z m)).map Prod.snd = μ.map (fun x => (Z m x).2) :=
        AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hZμ
      rw [e1]
      refine (Measure.absolutelyContinuous_of_le ?_).trans h7
      have hmu : μ ≤ P.restrict (directedReverse ⁻¹' G' i.2) :=
        Measure.restrict_mono inter_subset_right le_rfl
      have hrm : (P.restrict (directedReverse ⁻¹' G' i.2)).map directedReverse
          = P'.restrict (G' i.2) :=
        (Measure.restrict_map measurable_directedReverse (hG'm _)).symm
      have hsnd : AEMeasurable (fun x => (Z m x).2) μ := hZμ.snd
      have hfst : AEMeasurable (fun x => (Z m x).1) (P'.restrict (G' i.2)) := hZ'.fst
      refine Measure.le_iff.2 fun A hA => ?_
      rw [Measure.map_apply_of_aemeasurable hsnd hA, Measure.map_apply_of_aemeasurable hfst hA,
        ← hrm]
      exact (hmu _).trans_eq (reverseEquiv.map_apply ((fun x => (Z m x).1) ⁻¹' A)).symm
    have : IsFiniteMeasure (α m) := hαf m
    have : IsFiniteMeasure (β m) := hβf m
    exact prod_change _ (α m) lm (β m) h4 h6
  -- the exhaustion
  obtain ⟨e, he⟩ := exists_surjective_nat PairIndex
  set E : ℕ → Set DirectedPair := fun n =>
    ⋃ k ∈ Finset.range (n+1), if K (e k) ≤ n then H (e k) else ∅ with hE
  have hEm : ∀ n, MeasurableSet (E n) := fun n => by
    refine MeasurableSet.biUnion (Finset.range (n+1)).countable_toSet fun k _ => ?_
    split_ifs
    exacts [hHm _, MeasurableSet.empty]
  have hEmono : Monotone E := by
    intro a b hab x hx
    obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.1 hx
    split_ifs at hxk with h
    · refine mem_iUnion₂.2 ⟨k, Finset.range_mono (Nat.succ_le_succ hab) hk, ?_⟩
      rw [if_pos (h.trans hab)]; exact hxk
    · exact absurd hxk (notMem_empty x)
  refine ⟨0, E, hEmono, hEm, ?_, fun n _ m hm => ?_⟩
  · have h1 : ∀ᵐ x ∂P, x ∈ ⋃ i, G i := mem_ae_iff.2 hG0
    have h2 : ∀ᵐ x ∂P, directedReverse x ∈ ⋃ i, G' i :=
      ae_of_ae_map measurable_directedReverse.aemeasurable (mem_ae_iff.2 hG'0)
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [h1, h2] with x hx hx' hmem
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    obtain ⟨i', hi'⟩ := mem_iUnion.1 hx'
    obtain ⟨k, hk⟩ := he (i, i')
    refine hmem (mem_iUnion.2 ⟨max k (K (e k)), mem_iUnion₂.2 ⟨k, ?_, ?_⟩⟩)
    · exact Finset.mem_range.2 (Nat.lt_succ_of_le (le_max_left _ _))
    · rw [if_pos (le_max_right _ _), hk]; exact ⟨hi, hi'⟩
  · have htail : AEMeasurable (fun x : DirectedPair => tailStubObservation m x.1) P :=
      by
        have h := (hmeas p hp P hR (-(m : ℚ)) (-(m : ℚ))).1
        simp only [Rat.cast_neg, Rat.cast_natCast] at h
        exact h
    have hZ : AEMeasurable (Z m) P := Z_meas hmeas p hp P hR m
    have hres : P.restrict (E n) ≤ P := Measure.restrict_le_self
    have hresac := Measure.absolutelyContinuous_of_le hres
    have h1 : (P.restrict (E n)).map (Z m) ≪ (α m).prod (β m) := by
      refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
      rw [Measure.map_apply_of_aemeasurable (hZ.mono_ac hresac) hA]
      have h2 : ∀ i, K i ≤ m → P (Z m ⁻¹' A ∩ H i) = 0 := fun i hi => by
        have h3 := both i m hi h0
        have hZi : AEMeasurable (Z m) (P.restrict (H i)) :=
          hZ.mono_ac (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
        rw [Measure.map_apply_of_aemeasurable hZi hA] at h3
        rwa [Measure.restrict_apply' (hHm i)] at h3
      rw [Measure.restrict_apply' (hEm n)]
      have hsub : Z m ⁻¹' A ∩ E n ⊆
          ⋃ k : ℕ, (if K (e k) ≤ m then Z m ⁻¹' A ∩ H (e k) else ∅) := by
        rintro x ⟨hxA, hxE⟩
        obtain ⟨k, -, hxk⟩ := mem_iUnion₂.1 hxE
        split_ifs at hxk with h
        · refine mem_iUnion.2 ⟨k, ?_⟩
          rw [if_pos (h.trans hm)]; exact ⟨hxA, hxk⟩
        · exact absurd hxk (notMem_empty x)
      refine measure_mono_null hsub (measure_iUnion_null fun k => ?_)
      split_ifs with h
      exacts [h2 _ h, measure_empty]
    have : IsFiniteMeasure (α m) := hαf m
    have : IsFiniteMeasure (β m) := hβf m
    have h2 : ((P.restrict (E n)).map (tailStubObservation m ∘ Prod.fst)).map
        (fun x => (x.1, x.2.1)) = (P.restrict (E n)).map (Z m) := by
      have hg : Measurable (fun x : Curve × Curve × ℤ => (x.1, x.2.1)) :=
        measurable_fst.prodMk (measurable_fst.comp measurable_snd)
      exact AEMeasurable.map_map_of_aemeasurable hg.aemeasurable (htail.mono_ac hresac)
    exact add_integer _ (α m) (β m) (h2 ▸ h1)


/-! ### Piece `ReversedEnds` -/

theorem reversedEnds : ReversedEnds := by
  intro p A hA j₀ j₁ ⟨θ, hθ, h0, h1⟩
  obtain ⟨θ', hθ', hv⟩ := IGBlueprint.Lib.N81_1Fin.lift_inverted hA hθ
  refine ⟨θ', hθ', (h1.comp tendsto_inv_nhdsGT_zero).congr' ?_,
    (h0.comp tendsto_inv_atTop_nhdsGT_zero).congr' ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with r (hr : (0 : ℝ) < r)
    show -(AnnularCut.γ p) * θ (A.lastRadius r⁻¹) / Real.log r⁻¹
      = -(AnnularCut.γ p.swap) * θ' ((invertedReverse A).firstRadius r) / Real.log r
    rw [(hv r hr).1, Real.log_inv, show AnnularCut.γ p.swap = AnnularCut.γ p from rfl]
    ring
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    show -(AnnularCut.γ p) * θ (A.firstRadius R⁻¹) / Real.log R⁻¹
      = -(AnnularCut.γ p.swap) * θ' ((invertedReverse A).lastRadius R) / Real.log R
    rw [(hv R hR).2, Real.log_inv, show AnnularCut.γ p.swap = AnnularCut.γ p from rfl]
    ring


/-! ### Piece `Truncation`, from the text of 77.2 -/

def T77_2 : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair), p.good →
    OrderedResampling p P →
    ∀ j : Bool, let J := if j then P.map directedReverse else P
      let v := if j then p.swap else p
      (∀ᵐ x ∂J, stubGeometry x.1 ∧ stubGeometry x.2) ∧
      ∀ τ : Curve → ℝ, Measurable τ →
        let N := J.restrict {x | singleTip x.1 (τ x.1)}
        Conditional N Prod.fst Prod.snd (fun A M => prefixProduct v A (τ A) M)

theorem truncation (h772 : T77_2) : Truncation := by
  intro s t hst
  obtain ⟨f, hf, h⟩ := IGBlueprint.Lib.N81_2Fin.prefix_of_prefix hst
  refine ⟨f, hf, fun p hp P hP => ?_, fun p hp β => ?_⟩
  · have h2 := (h772 p P hp hP false).1
    exact h2.mono fun x hx => h _ hx.1.2.1
  · have hq : 0 < p.q := hp.1.1
    have hρ : -2 < p.ρ := by
      have hl : 0 < lam p.q := div_pos Real.pi_pos (Real.sqrt_pos.2 hq)
      have e : p.ρ = p.r / lam p.q - 2 := by
        simp only [PairParameters.ρ, PairParameters.left, PairParameters.right]; ring
      have : 0 < p.r / lam p.q := div_pos (hp.2.1.trans hp.2.2) hl
      linarith
    filter_upwards [IGBlueprint.Lib.N38_6Fin.wp_reg (-β/Real.sqrt p.q) hq hρ] with e he
    exact h e he.1


end IGBlueprint.Root812
