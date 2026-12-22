import IGBlueprint.Lib.N30_3FinSplit

/-!
# Node 30.3: statements of separate steps, third part

`Kern P r r' 𝒱 K N`: the law `K` of the integers of `r` given the record of a prolongation `r'`, and
the mean `N` of the field given the record and the integers; `move` compares two integer vectors which
differ by a plate, `half` is the conditional expectation of the density of half a translation.
`StageGeo` lists the geometry of the observed sets. `CompactStep`, `LimitStep` and `JoinStep` are the
parts of node 30.3.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N30_3Fin

open IGBlueprint IGBlueprint.Lib.N25_1Fin LQGMetric LQGMetric.MarkovHarm LQGMetric.MarkovZB
  QuantumZipper.K3

variable {n m m' : ℕ} {Ω : Type} [MeasurableSpace Ω] {d : Survey n}

/-- All positive observed sets together. -/
def hole (r : SurveyRun d m Ω) (x : Ω) : Set ℂ := ⋃ l, r.pieces x l

/-- The exponent of the translation by `t • v`, for a field of mean `M`. -/
def expo (d : Survey n) (r' : SurveyRun d m' Ω) (x : Ω) (v : zsSub (d.b.U : Set ℂ)) (t : ℝ)
    (M : Fld d.b.U) : ℝ :=
  t * (M (cmTestOn v) - ∫ z, d.b.m z * cmTestOn v z) - t ^ 2 * plateQ d.b.U (hole r' x) v.1 / 2

/-- The law of the integers of `r` and the mean of the field, given the record of `r'`. -/
structure Kern (P : Measure Ω) (r : SurveyRun d m Ω) (r' : SurveyRun d m' Ω)
    (𝒱 : Set (zsSub (d.b.U : Set ℂ))) (K : Reports n → Measure (Charges m))
    (N : Reports n → Charges m → Fld d.b.U) : Prop where
  given : Given P r'.Z r.J K
  meas : Measurable K
  prob : ∀ z, IsProbabilityMeasure (K z)
  measN : ∀ k, Measurable fun z => N z k
  read : ∀ v ∈ 𝒱, ∀ a : Charges m, ∃ H : Set (Reports n), MeasurableSet H ∧
    ∀ᵐ x ∂P, r'.Z x ∈ H ↔ x ∈ Hit r r' v.1 a
  cost : ∀ v ∈ 𝒱, ∃ q : Reports n → ℝ, Measurable q ∧
    ∀ᵐ x ∂P, q (r'.Z x) = plateQ d.b.U (hole r' x) v.1
  mean : ∀ M : Ω → Fld d.b.U, r'.marked P M → ∀ᵐ x ∂P, M x = N (r'.Z x) (r.J x)
  move : ∀ᵐ x ∂P, ∀ v ∈ 𝒱, x ∈ Gd r' v.1 → ∀ k : Charges m,
    K (r'.Z x) {k + chg r v.1 x} =
        K (r'.Z x) {k} * ENNReal.ofReal (Real.exp (expo d r' x v (-d.p.r) (N (r'.Z x) k))) ∧
      (K (r'.Z x) {k} ≠ 0 → ∀ χ : Test d.b.U, N (r'.Z x) (k + chg r v.1 x) χ = N (r'.Z x) k χ +
        d.p.r * ((∫ z, v.1 z * χ z) - greenCov (points d.b.U \ hole r' x) (cmTestOn v) χ))
  half : ∀ v ∈ 𝒱, ∀ (k : Charges m) (B : Set (Reports n)), MeasurableSet B →
    ∫⁻ x in (Gd r' v.1 ∩ r'.Z ⁻¹' B) ∩ {x | r.J x = k},
        ENNReal.ofReal (N26_1Fin.dens d.b.m v (-(d.p.r / 2)) (r.h x)) ∂P =
      ∫⁻ x in Gd r' v.1 ∩ r'.Z ⁻¹' B, K (r'.Z x) {k} *
        ENNReal.ofReal (Real.exp (expo d r' x v (-(d.p.r / 2)) (N (r'.Z x) k))) ∂P

/-- **The kernel exists.** -/
def KernAll : Prop :=
  ∀ {n m m' : ℕ} {Ω : Type} [MeasurableSpace Ω] {d : Survey n} (P : Measure Ω) (r : SurveyRun d m Ω)
    (r' : SurveyRun d m' Ω), d.samples P r.h r.γ → (∀ᵐ x ∂P, x ∈ r.positive) → Ext P r r' →
    ∀ 𝒱 : Set (zsSub (d.b.U : Set ℂ)), 𝒱.Countable → (∀ v ∈ 𝒱, ∀ l, d.z l ∈ Flat v.1) →
    ∃ K N, Kern P r r' 𝒱 K N

/-- **Geometry of the observed sets** of a compact geometric run. -/
def StageGeo : Prop :=
  ∀ {n m : ℕ} {Ω : Type} [MeasurableSpace Ω] {d : Survey n} (P : Measure Ω) (r : SurveyRun d m Ω),
    d.samples P r.h r.γ → r.geometric P → r.compact P → (∀ᵐ x ∂P, x ∈ r.positive) →
    ∀ᵐ x ∂P, (∀ i, r.active x i → IsCompact (r.pieces x i) ∧ IsConnected (r.pieces x i) ∧
        r.anchor x i ∈ r.pieces x i ∧ r.pieces x i ⊆ points d.b.U ∧
        ∃ y ∈ r.pieces x i, y ≠ r.anchor x i) ∧
      (∀ i, ¬ r.active x i → r.pieces x i = ∅) ∧
      (∃ W : Window, points W = points d.b.U \ hole r x ∧ ZBAdmissible W) ∧
      ∀ v : zsSub (d.b.U : Set ℂ), (∀ l, d.z l ∈ Flat v.1) →
        (x ∈ Gd r v.1 ↔ hole r x ⊆ Flat v.1 ∧
          (d.b.U = ⊤ → ∀ i, r.active x i → (∀ j < i, ¬ r.active x j) → chg r v.1 x i = 0))

/-- **The law at a compact record**, first half of node 30.3. -/
def CompactStep : Prop :=
  ∀ {n m : ℕ} {Ω : Type} [MeasurableSpace Ω] {d : Survey n} (P : Measure Ω) (r : SurveyRun d m Ω),
    d.samples P r.h r.γ → r.geometric P → r.compact P → (∀ᵐ x ∂P, x ∈ r.positive) →
    r.relativeKnown P → ∀ M, r.marked P M → r.compactLaw P M

/-- **The law at a limit of records.** -/
def LimitStep : Prop :=
  ∀ {n m : ℕ} {Ω : Type} [MeasurableSpace Ω] {d : Survey n} (P : Measure Ω) (r : SurveyRun d m Ω),
    d.samples P r.h r.γ → r.geometric P → r.compact P → (∀ᵐ x ∂P, x ∈ r.positive) →
    r.relativeKnown P → ∀ g : Advances r, g.beforeJoin P →
    ∃ K, Given P g.records r.J K ∧ ∀ᵐ x ∂P,
      latticeLaw d.p.r (r.lattice x (g.plates x)) (limitingCost d.b.U (g.plates x))
        (r.J x) (K (g.records x))

/-- **Joined entries have a known difference**, from the law at the limit. -/
def JoinStep : Prop :=
  ∀ {n m : ℕ} {Ω : Type} [MeasurableSpace Ω] {d : Survey n} (P : Measure Ω) (r : SurveyRun d m Ω),
    d.samples P r.h r.γ → r.geometric P → r.compact P → (∀ᵐ x ∂P, x ∈ r.positive) →
    ∀ g : Advances r, g.beforeJoin P →
    (∃ K, Given P g.records r.J K ∧ ∀ᵐ x ∂P,
      latticeLaw d.p.r (r.lattice x (g.plates x)) (limitingCost d.b.U (g.plates x))
        (r.J x) (K (g.records x))) →
    Recovers P g.records (fun x => fun i j =>
      if g.joined x i j then some (r.J x i - r.J x j) else none)

/-- **The parts together** give the frozen statement. -/
theorem assemble (hC : CompactStep) (hL : LimitStep) (hJ : JoinStep) {n m : ℕ} {Ω : Type}
    [MeasurableSpace Ω] {d : Survey n} (P : Measure Ω) (r : SurveyRun d m Ω)
    (hM : (∃ M, r.marked P M) ∧ r.commonSeed P) (hf : d.samples P r.h r.γ)
    (ha : r.geometric P) (hc : r.compact P)
    (hp : ∀ᵐ x ∂P, x ∈ r.positive) (hr : r.relativeKnown P) :
    (∃ M, r.marked P M ∧ r.compactLaw P M) ∧
    ∀ g : Advances r, g.beforeJoin P → g.limitLaw P := by
  obtain ⟨⟨M, hM⟩, -⟩ := hM
  refine ⟨⟨M, hM, hC P r hf ha hc hp hr M hM⟩, fun g hg => ?_⟩
  have h := hL P r hf ha hc hp hr g hg
  exact ⟨h, hJ P r hf ha hc hp g hg h⟩

end IGBlueprint.Lib.N30_3Fin
