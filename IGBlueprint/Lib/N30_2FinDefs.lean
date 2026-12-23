import IGBlueprint.S30MarkedData
import IGBlueprint.Capacity
import IGBlueprint.Lib.N22_1FinMeas
import IGBlueprint.Lib.N30_2FinNear
import IGBlueprint.Lib.N30_2AmbientMean

/-!
# Node 30.2: the separate steps

Statements of the steps of the proof which can be proved on their own. Each is a `def … : Prop`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N30_2Fin
open IGBlueprint IGBlueprint.Lib.N22_1Fin

/-! ### One request -/

/-- The exit time from `W`, or the smaller of a constant and this exit time. -/
def stp (o : Option ℝ) (W : Window) (e : PlaneRay) : ℝ :=
  match o with
  | none => e.exitTime W
  | some q => min q (e.exitTime W)

/-- One request: the ray `i` is cut at `stp o W`, read at the stage `k`. -/
def oneCut {n : ℕ} (i : Fin n) (o : Option ℝ) (W : Window) (k : ℕ) (g : Fin n → Ray) : Schedule n 1 :=
  fun _ => ⟨i, .cut (stp o W (g i k)), true⟩

/-- The mean of one turn: the constant one in the plane, the plate increment in a proper window. -/
def turnMean (U : Window) (K : Set ℂ) (g : ℂ → ℝ) : Fld U :=
  open Classical in if U = ⊤ then regular U (fun _ => 1) else plateU U K g

/-- **The field given one request.** The request is adapted. The mean of the field given the record with its
integer is a function of the geometric record, plus the integer times the mean of one turn. -/
def OneRequest {n : ℕ} (d : Survey n) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → Fld d.b.U) (γ : Ω → Fin n → Ray),
    d.samples P h γ → ∀ (i : Fin n) (o : Option ℝ) (W : Window) (k : ℕ),
    exitWindow W (around d.b.U (d.z i)) → points W ⊆ points (exhauster (around d.b.U (d.z i)) k) →
    let s := fun x => oneCut i o W k (γ x)
    let A := fun x => Schedule.outside d.b.U d.z (γ x) (s x)
    let Z := fun x => Schedule.record d.b.U d.z (γ x) (s x) .geometric
    let R := fun x => Schedule.record d.b.U d.z (γ x) (s x) .all
    let j := fun x => (s x 0).index d.b.U d.z (γ x)
    Schedule.adapted d.b.U d.z P γ s .all ∧
    ∃ (M : Ω → Fld d.b.U) (f : Reports n → Fld d.b.U), Measurable f ∧
      SplitMean d.b P (readSigma P R) h A M ∧
      ∀ᵐ x ∂P, ∀ g, (d.b.U ≠ ⊤ → plateau (d.b.wall (A x)) d.b.U g 1) →
        M x = f (Z x) + ((j x : ℝ) * d.p.r) • turnMean d.b.U (d.b.wall (A x)) g

/-! ### A standard sample space -/

/-- **A run on a standard space.** -/
def Canonical {n : ℕ} (d : Survey n) (m : ℕ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (r : SurveyRun d m Ω), d.samples P r.h r.γ →
    Schedule.adapted d.b.U d.z P r.γ r.s .all → r.compact P →
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (r' : SurveyRun d m Ω') (Ψ : Ω → Ω'),
      StdAe P' ∧ AEMeasurable Ψ P ∧ P.map Ψ = P' ∧ d.samples P' r'.h r'.γ ∧
      Schedule.adapted d.b.U d.z P' r'.γ r'.s .all ∧ r'.compact P' ∧
      ∀ᵐ x ∂P, r'.h (Ψ x) = r.h x ∧ r'.γ (Ψ x) = r.γ x ∧ r'.s (Ψ x) = r.s x

/-- The conclusion of node 30.2 passes to a space which is mapped to the space of the run. -/
def PullBack {n : ℕ} (d : Survey n) (m : ℕ) : Prop :=
  ∀ {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] (P : Measure Ω) (P' : Measure Ω')
    (r : SurveyRun d m Ω) (r' : SurveyRun d m Ω') (Ψ : Ω → Ω'), AEMeasurable Ψ P → P.map Ψ = P' →
    (∀ᵐ x ∂P, r'.h (Ψ x) = r.h x ∧ r'.γ (Ψ x) = r.γ x ∧ r'.s (Ψ x) = r.s x) →
    ((∃ M, r'.marked P' M) ∧ r'.commonSeed P') → (∃ M, r.marked P M) ∧ r.commonSeed P

/-! ### The clauses of `marked` -/

/-- **The clauses of `marked` from the read-off of the mean.** -/
def MarkedOf {n : ℕ} (d : Survey n) (m : ℕ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (r : SurveyRun d m Ω), d.samples P r.h r.γ →
    Schedule.adapted d.b.U d.z P r.γ r.s .all → r.compact P →
    ((∀ᵐ x ∂P, x ∈ r.positive) → ∃ M : Ω → Fld d.b.U,
      SplitMean d.b P (readSigma P fun x => (r.R x, d.b.gauge.pin (M x))) r.h r.complement M ∧
      Recovers P r.R fun x => shift (M x) (-(r.origin x : ℝ) * d.p.r)) →
    ∃ M, r.marked P M

/-- **The relative integer of two requests at one seed.** -/
def CommonSeedOf {n : ℕ} (d : Survey n) (m : ℕ) : Prop :=
  OneRequest d → ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (r : SurveyRun d m Ω),
    d.samples P r.h r.γ → Schedule.adapted d.b.U d.z P r.γ r.s .all → r.compact P → r.commonSeed P

/-! ### Isolated seeds and the size of the observed set -/

/-- **Finite sets are removable for the mean.** -/
def SeedsRemovable : Prop :=
  ∀ {Ω : Type} (G : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (b : Background) (p : Seed) (h M : Ω → Fld b.U) (A : Ω → Window), p.good → b.fits p → G ≤ mΩ →
    HasLawOn P h b.law → (∀ᵐ x ∂P, A x ≤ b.U ∧ LQGMetric.ZBAdmissible (A x)) → SplitMean b P G h A M →
    ∀ F : Set ℂ, F.Finite → ∀ᵐ x ∂P, ∀ K : Set ℂ, IsClosed K → b.wall (A x) ⊆ K ∪ F →
      HarmonicDist (M x) (points b.U \ K)

/-- **The observed set is compact and thin.** -/
def ObservedThin {n : ℕ} (d : Survey n) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → Fld d.b.U) (γ : Ω → Fin n → Ray),
    d.samples P h γ → ∀ᵐ x ∂P, ∀ (m : ℕ) (s : Schedule n m), d.cutsFit (γ x) s → Schedule.noFull s →
      let K := ⋃ i, (s i).seen d.b.U d.z (γ x)
      IsCompact K ∧ K ⊆ points d.b.U ∧ Schedule.union d.b.U d.z (γ x) s = K ∧
        dimH K < ENNReal.ofReal (7/4 : ℝ) ∧
        ∀ i, (s i).atCut ≠ .seed → IsConnected ((s i).seen d.b.U d.z (γ x)) ∧
          d.z (s i).label ∈ (s i).seen d.b.U d.z (γ x) ∧
          ∃ w ∈ (s i).seen d.b.U d.z (γ x), w ≠ d.z (s i).label

/-! ### The plane -/

/-- What is used of a conditional mean in the plane: local regularity, logarithmic bounds in the bank charts,
and sublogarithmic growth along a sequence of circles. -/
structure PlaneGood (ζ : ℕ → PlaneTest) (K : Set ℂ) (M : PlaneField) : Prop where
  harm : HarmonicDist M Kᶜ
  reg : ∀ k, InteractingSLE.Sobolev.negSobolevSq (1/8) M (ζ k) < ⊤
  log : ∀ L, IsCompact L → ∀ g r, bankChart Kᶜ r g → MapsTo g (halfDisk r) L → chartBound (hvalue M ∘ g) r
  far : ∀ ε > 0, ∀ᶠ k : ℕ in atTop, ∀ z ∈ Metric.sphere (0 : ℂ) (2^(2^k)), |hvalue M z| ≤ ε * 2^k

/-- **The mean in the plane.** -/
def PlaneMean : Prop :=
  ∀ {Ω : Type} (G : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (r : ℝ) (h M : Ω → PlaneField) (A : Ω → Window) (K : Ω → Set ℂ), 0 < r → G ≤ mΩ →
    HasLawOn P h (Background.plane r).law → (∀ᵐ x ∂P, LQGMetric.ZBAdmissible (A x)) →
    SplitMean (.plane r) P G h A M → (∀ᵐ x ∂P, IsCompact (K x) ∧ HarmonicDist (M x) (K x)ᶜ) →
    ∀ ζ : ℕ → PlaneTest, ∀ᵐ x ∂P, PlaneGood ζ (K x) (M x)

/-- **Uniqueness in the plane.** -/
def PlaneUnique : Prop :=
  ∀ (ζ : ℕ → PlaneTest), (∀ k : ℕ, EqOn (ζ k) 1 (Metric.closedBall 0 k)) → ∀ (K : Set ℂ) (M₁ M₂ : PlaneField),
    IsCompact K → K.Nonempty → dimH K < ENNReal.ofReal (7/4 : ℝ) → PlaneGood ζ K M₁ → PlaneGood ζ K M₂ →
    (∀ x ∈ Kᶜ, ∀ a > 0, ∃ O, IsOpen O ∧ K ⊆ O ∧ ∀ z ∈ connectedComponentIn Kᶜ x ∩ O, |hvalue (M₁ - M₂) z| ≤ a) →
    M₁ = M₂

end IGBlueprint.Lib.N30_2Fin
