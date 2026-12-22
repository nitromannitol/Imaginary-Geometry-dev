import IGBlueprint.Lib.N30_3FinRun

/-!
# Node 30.3: statements of separate steps, second part

`Ext P r r'`: the run `r'` prolongs the run `r` and has no new positive label. `Hit r r' v a`: the
function `v` is a plate for the displacement `a` of `r` on all observed sets of `r'`. The definitions
of type `Prop` below are steps which are proved on their own.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N30_3Fin

open IGBlueprint IGBlueprint.Lib.N25_1Fin LQGMetric LQGMetric.MarkovHarm LQGMetric.MarkovZB
  QuantumZipper.K3

/-! ### Deterministic steps -/

/-- **Points have no energy**: without finitely many points a window has the same energy space. -/
def PointPolar : Prop :=
  ∀ (W W' : Window) (F : Set ℂ), F.Finite → points W' = points W \ F → rg W' = rg W

/-- **The energy left outside `W`** is the squared length of the orthogonal part. -/
def PlateForm : Prop :=
  ∀ (U W : Window) (K : Set ℂ), points W = points U \ K → ZBAdmissible W →
    ∀ v : zsSub (U : Set ℂ),
      plateQ U K v.1 = ‖gd (up v) - (rg W).starProjection (gd (up v))‖ ^ 2

/-- **The cost is the energy left**, and the increment does not depend on the plate. -/
def PlateMin : Prop :=
  ∀ {m : ℕ} (U W : Window) (E : Plates m) (a : Charges m) (v : zsSub (U : Set ℂ)),
    IsCompact (⋃ i, E i) → points W = points U \ ⋃ i, E i → ZBAdmissible W →
    plateValues U E a v.1 →
      plateCost U E a = plateQ U (⋃ i, E i) v.1 ∧
      ∀ w : zsSub (U : Set ℂ), plateValues U E a w.1 → ∀ φ : Test U,
        (∫ z, w.1 z * φ z) - greenCov (points W) (cmTestOn w) φ =
          (∫ z, v.1 z * φ z) - greenCov (points W) (cmTestOn v) φ

/-- **Countably many plates suffice.** -/
def PlateRich : Prop :=
  ∀ {n : ℕ} (U : Window) (z : Fin n → ℂ), (∀ l, z l ∈ points U) →
    ∃ 𝒱 : AddSubgroup (zsSub (U : Set ℂ)), (𝒱 : Set (zsSub (U : Set ℂ))).Countable ∧
      (∀ v ∈ 𝒱, ∀ l, z l ∈ Flat v.1) ∧
      ∀ (K : Set ℂ) (v : zsSub (U : Set ℂ)), IsCompact K → K ⊆ points U → K ⊆ Flat v.1 →
        ∃ w ∈ 𝒱, ∀ x ∈ K, ∀ᶠ y in 𝓝 x, w.1 y = v.1 y

/-- **Plates and components.** `S` is the set of positive entries and `c i` a point of `E i`. -/
def PlateTopo : Prop :=
  ∀ {m : ℕ} (U : Window) (E : Plates m) (c : Fin m → ℂ) (S : Fin m → Prop),
    (∀ i, S i → IsCompact (E i) ∧ IsConnected (E i) ∧ c i ∈ E i ∧ E i ⊆ points U) →
    (∀ i, ¬ S i → E i = ∅) →
    (∀ a : Charges m, (∃ g, plateValues U E a g) ↔
      ∀ i j, S i → S j → c i ∈ connectedComponentIn (⋃ l, E l) (c j) → a i = a j) ∧
    ∀ (v : zsSub (U : Set ℂ)) (a : Charges m), (⋃ i, E i) ⊆ Flat v.1 →
      (∀ i, S i → v.1 (c i) = a i) → plateValues U E a v.1

/-- **A limit of discrete Gaussian laws.** -/
def LimitAlg : Prop :=
  ∀ {m : ℕ} (B : AddSubgroup (Charges m)) (q : ℝ) (J : Charges m) (p : ℕ → Charges m → ℝ)
    (p' : Charges m → ℝ) (Q : ℕ → Charges m → ℝ),
    (∀ n, 0 < p n J) → (∀ n, ∀ a ∉ B, p n (J + a) = 0) →
    (∀ n, ∃ f : Charges m → ℝ, (∀ a ∈ B, ∀ b ∈ B, f (a + b) = f a + f b) ∧
      ∀ a ∈ B, p n (J + a) = p n J * Real.exp (f a - q ^ 2 * Q n a / 2)) →
    (∀ n, ∀ a ∈ B, ∀ b ∈ B, Q n (a + b) + Q n (a - b) = 2 * Q n a + 2 * Q n b) →
    (∀ n, ∀ a ∈ B, 0 ≤ Q n a) → (∀ a ∈ B, Monotone fun n => Q n a) →
    (∀ k, Tendsto (fun n => p n k) atTop (𝓝 (p' k))) → 0 < p' J →
    (∀ a ∈ B, 0 < p' (J + a) → BddAbove (range fun n => Q n a)) →
    (∀ a, 0 < p' (J + a) ↔ a ∈ B ∧ BddAbove (range fun n => Q n a)) ∧
    ∃ L : Fin m → ℝ, ∀ a ∈ B, BddAbove (range fun n => Q n a) →
      Real.log (p' (J + a) / p' J) =
        (∑ i, L i * a i) - q ^ 2 * sSup (range fun n => Q n a) / 2

/-- **The form of a discrete Gaussian law of finite mass is positive.** -/
def PositiveAlg : Prop :=
  ∀ {m : ℕ} (B : AddSubgroup (Charges m)) (q : ℝ) (J : Charges m) (p : Charges m → ℝ)
    (Q f : Charges m → ℝ), Summable p → (∀ k, 0 ≤ p k) → 0 < p J →
    (∀ a ∈ B, ∀ b ∈ B, f (a + b) = f a + f b) →
    (∀ a ∈ B, p (J + a) = p J * Real.exp (f a - q ^ 2 * Q a / 2)) →
    (∀ a ∈ B, ∀ b ∈ B, Q (a + b) + Q (a - b) = 2 * Q a + 2 * Q b) → (∀ a ∈ B, 0 ≤ Q a) →
    ∀ a ∈ B, a ≠ 0 → 0 < Q a

/-! ### The Gaussian weight -/

/-- **Laplace transform of a field with Green conditional law.** Nothing is assumed on `U`. -/
def GreenLap : Prop :=
  ∀ {Ω : Type} (G : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {U : Window} (φ M : Ω → Fld U) (A : Ω → Window), G ≤ mΩ →
    AEMeasurable φ P → GreenGiven P G φ M (fun x => points (A x)) →
    (∀ᵐ x ∂P, A x ≤ U ∧ ZBAdmissible (A x)) →
    ∀ (θ : Test U) (w : Ω → ℝ≥0∞), Measurable[G] w →
      ∫⁻ x, w x * ENNReal.ofReal (Real.exp (φ x θ)) ∂P =
        ∫⁻ x, w x * ENNReal.ofReal (Real.exp (M x θ + greenCov (points (A x)) θ θ / 2)) ∂P

/-! ### Prolonged runs -/

variable {n m m' : ℕ} {Ω : Type} [MeasurableSpace Ω] {d : Survey n}

/-- `r'` prolongs `r`, geometrically and compactly, without a new positive label. -/
structure Ext (P : Measure Ω) (r : SurveyRun d m Ω) (r' : SurveyRun d m' Ω) : Prop where
  h : r'.h = r.h
  γ : r'.γ = r.γ
  geo : r'.geometric P
  cpt : r'.compact P
  pre : ∀ᵐ x ∂P, (List.ofFn (r.s x)).IsPrefix (List.ofFn (r'.s x))
  lab : ∀ᵐ x ∂P, ∀ l, r'.active x l → ∃ i, r.active x i ∧ (r'.s x l).label = (r.s x i).label

/-- `v` is a plate on the observed sets of `r'`, and moves the integers of `r` by `a`. -/
def Hit (r : SurveyRun d m Ω) (r' : SurveyRun d m' Ω) (v : ℂ → ℝ) (a : Charges m) : Set Ω :=
  {x | x ∈ Gd r' v ∧ chg r v x = a}

/-- **Down along prolongations.** Let `D v` be weights, and let `S r'` be a function of the record of
`r'` which on each `Hit r r' v a` is the conditional expectation of `D v`, and which vanishes where
no `v` is a plate. Then the integrals of `S` over events read from the shorter record go down. -/
def TiltDown : Prop :=
  ∀ {n m : ℕ} {Ω : Type} [MeasurableSpace Ω] {d : Survey n} (P : Measure Ω) (r : SurveyRun d m Ω)
    (𝒱 : Set (zsSub (d.b.U : Set ℂ))) (a : Charges m) (D : zsSub (d.b.U : Set ℂ) → Ω → ℝ≥0∞)
    (S : ∀ {m' : ℕ}, SurveyRun d m' Ω → Reports n → ℝ≥0∞),
    d.samples P r.h r.γ → (∀ᵐ x ∂P, x ∈ r.positive) → 𝒱.Countable →
    (∀ v ∈ 𝒱, ∀ l, d.z l ∈ Flat v.1) → (∀ v ∈ 𝒱, AEMeasurable (D v) P) →
    (∀ {m' : ℕ} (r' : SurveyRun d m' Ω), Ext P r r' → Measurable (S r') ∧
      (∀ v ∈ 𝒱, ∀ B : Set (Reports n), MeasurableSet B →
        ∫⁻ x in Hit r r' v.1 a ∩ r'.Z ⁻¹' B, S r' (r'.Z x) ∂P =
          ∫⁻ x in Hit r r' v.1 a ∩ r'.Z ⁻¹' B, D v x ∂P) ∧
      ∀ᵐ x ∂P, (∀ v ∈ 𝒱, x ∉ Hit r r' v.1 a) → S r' (r'.Z x) = 0) →
    ∀ {m₁ m₂ : ℕ} (r₁ : SurveyRun d m₁ Ω) (r₂ : SurveyRun d m₂ Ω), Ext P r r₁ → Ext P r r₂ →
      (∀ᵐ x ∂P, (List.ofFn (r₁.s x)).IsPrefix (List.ofFn (r₂.s x))) →
      ∀ B : Set (Reports n), MeasurableSet B →
        ∫⁻ x in r₁.Z ⁻¹' B, S r₂ (r₂.Z x) ∂P ≤ ∫⁻ x in r₁.Z ⁻¹' B, S r₁ (r₁.Z x) ∂P

end IGBlueprint.Lib.N30_3Fin
