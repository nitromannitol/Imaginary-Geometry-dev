import IGBlueprint.Boundary
import IGBlueprint.DiskMean
import IGBlueprint.RayFamilies
import IGBlueprint.Traversals
import IGBlueprint.S43Landing
import IGBlueprint.S27Arrival
import IGBlueprint.Lib.N62_8FinDefs
import IGBlueprint.S30Observation
import IGBlueprint.Capacity
import IGBlueprint.GateLines
import IGBlueprint.Arrivals
import IGBlueprint.S24Coordinate
import IGBlueprint.Lib.N9_5FinField
import IGBlueprint.Lib.N21_1DiskCovTransport
import IGBlueprint.Lib.N27_1CapRepresent
import IGBlueprint.Lib.PrintedP4Domain

/-!
# IG IV, Theorem 1.8 in a simply connected domain: the conditional law

`commutation_domain` derives the statement in a domain from the half-plane statement `CommutationHalfPlane`, which
is a hypothesis here. The change of chart of the field is `chart_field`. The conditional mean on the domain is the
change of chart of the mean on the half-plane, and the Green covariance is conformally invariant.
`linePast`, `rayPast` and `BankedIn` are repeated word for word from the two statement files on the law of
the union; where those files are in the tree, import them and drop the copies.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical NNReal ENNReal Real
open SupercriticalConformalCovariance (IsConformalBijection confPushTest)
open IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N62_8Fin
namespace IGBlueprint.PrintedIV
variable {Ω : Type} [MeasurableSpace Ω]
/-- The boundary line up to time `t`: the lifetime if it is over by `t` (otherwise `⊤`), and the
path stopped at `t` and at the lifetime, at rational times. The path after `ζ` is never read. -/
def linePast (η : Ω → ℝ≥0 → ℂ) (ζ : Ω → ℝ≥0∞) (t : ℝ≥0∞) (ω : Ω) :
    ℝ≥0∞ × (ℚ≥0 → ℂ) :=
  (if ζ ω ≤ t then ζ ω else ⊤,
    fun q => η ω (min (min ((q : ℝ≥0) : ℝ≥0∞) t) (ζ ω)).toNNReal)

/-- The interior line up to ray time `t`: its lifted logarithm at rational times. -/
def rayPast (z : ℂ) (γ : Ω → Ray) (k θ : ℝ) (t : ℝ) (ω : Ω) : ℚ → ℂ := fun q =>
  if min (q : ℝ) t ∈ (Passage.ray hWin z (γ ω) k θ).I
  then Ray.logPath (around hWin z) (γ ω) (min (q : ℝ) t) else 0

/-- `Banked`, asked only of the side charts whose half disk lies in `V`. -/
def BankedIn (k : ℝ) {U : Window} (h : Fld U) (c : Passage) (V : Set ℂ) (τ : ℝ) : Prop :=
  ∀ σ r Φ L α ρ, SideChart c σ τ r Φ L α ρ → MapsTo Φ (halfDisk r) V →
    ∃ r' ∈ Ioc 0 r, ∀ x ∈ Ioo (-r') r', ∀ y ∈ Ioo (-r') r', x < y →
      boundaryValue (coordField (hCap r') Φ α (chi k) h) (Ioo (-r') r') (bankHeight k c σ L ρ x y)

section Half
variable {Ω : Type} [MeasurableSpace Ω]
/-- The closed trace of the boundary line up to `σ`. -/
def lineSeen (η : Ω → ℝ≥0 → ℂ) (σ : Ω → ℝ≥0∞) (ω : Ω) : Set ℂ :=
  closure (η ω '' {t : ℝ≥0 | (t : ℝ≥0∞) ≤ σ ω})

/-- The closed trace of the interior line up to ray time `τ`. -/
def raySeen (z : ℂ) (γ : Ω → Ray) (k θ : ℝ) (τ : Ω → ℝ) (ω : Ω) : Set ℂ :=
  let A := Passage.ray hWin z (γ ω) k θ
  closure (A.pos '' (A.I ∩ Iic (τ ω)))

/-- The interior line `γ` from `z` leaves its position at time `s` as the flow line of `h`, read in
the cap charts at that point: the cap domains lie in `Z` and the line stays off `T` meanwhile. -/
def tipGerm (z : ℂ) (γ : Ray) (k θ : ℝ) (h : HField) (T Z : Set ℂ) (s : ℝ) : Prop :=
  let V := around hWin z
  let p : Seed := .flow k 0 0
  let e := Ray.atClock V γ s
  let A := Passage.ray hWin z γ k θ
  ∀ᶠ j : ℕ in atTop,
    let R := (1/2 : ℝ)^j
    let o := e.tipChart p s R
    let a := e.capField p s R z θ h
    o.valid ∧ o.unforced ∧ o.calibration p.q p.b p.C = 0 ∧
    (∀ w ∈ halfDisk (2*R), e.capMap p s R w + z ∈ Z) ∧
    ∃ t > s, (∀ v ∈ Icc s t, v ∈ A.I ∧ A.pos v ∉ T) ∧
      let β := (Ray.atClock V γ t).inward s
      o.time β = (t-s).toNNReal ∧
      o.cut β = capGraph p.q (o.word, R, ⟨hCap (2*R), a⟩)

/-- `B` stays in `Z` until some time, and from that time runs along the curve `c`. -/
def joinedBy (B : Passage) (Z : Set ℂ) (c : Curve) : Prop :=
  ∃ s u : ℝ, s < u ∧ Icc s u ⊆ B.I ∧ (∀ v ∈ B.I, v ≤ s → B.pos v ∈ Z) ∧ B.piece s u = c

/-- The piece of the boundary line between the times `a` and `b`. -/
def linePiece (η : ℝ≥0 → ℂ) (a b : ℝ≥0) : Curve :=
  Curve.ofFun fun u => pt (η ((a : ℝ) + ((b : ℝ) - a) * u).toNNReal)

end Half

/-- Theorem 1.8 in the upper half plane, with starts of both kinds. -/
def CommutationHalfPlane : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (k : ℝ) (b : Steps) (h : Ω → HField), flowing k → b.valid →
    InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes → HasLawOn P h b.law →
  ∀ (p q : ℕ) (x φ : Fin p → ℝ) (z : Fin q → ℂ) (θ : Fin q → ℝ)
    (η : Fin p → Ω → ℝ≥0 → ℂ) (ζ : Fin p → Ω → ℝ≥0∞) (γ : Fin q → Ω → Ray),
    (∀ i, InteractingSLE.IsFlowLine k b.value b.changes (x i) (φ i) P h (η i) (ζ i)) →
    (∀ i, RaySample (.proper hWin b.mean) (.flow k 0 0) P (z i) (θ i) h (γ i)) →
    IndependentOver P h (fun ω i => γ i ω) →
  ∀ (N : ℕ) (ξ : Fin N → Fin p ⊕ Fin q) (σ : Fin N → Ω → ℝ≥0∞) (ρ : Fin N → Ω → ℝ),
    (∀ j, AEMeasurable (σ j) P ∧ AEMeasurable (ρ j) P) →
    (∀ j i, ξ j = .inl i → ∀ᵐ ω ∂P, σ j ω ≤ ζ i ω) →
    (∀ j l, j < l → ξ j = ξ l → ∀ᵐ ω ∂P, σ j ω ≤ σ l ω ∧ ρ j ω ≤ ρ l ω) →
    let rec₁ : Fin N → Ω → (ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))) ⊕ (ℝ × (ℚ → ℂ)) := fun j ω =>
      Sum.elim (fun i => .inl (σ j ω, linePast (η i) (ζ i) (σ j ω) ω))
        (fun i => .inr (ρ j ω, rayPast (z i) (γ i) k (θ i) (ρ j ω) ω)) (ξ j)
    let before : (j : Fin N) → Ω → {l : Fin N // l < j} →
        (ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))) ⊕ (ℝ × (ℚ → ℂ)) := fun _ ω l => rec₁ l.1 ω
    -- each stop is a stopping time of its line together with the pieces already drawn
    (∀ j i, ξ j = .inl i → ∀ t : ℝ≥0∞, Known P
      (observed (fun ω => (before j ω, linePast (η i) (ζ i) t ω))) {ω | σ j ω ≤ t}) →
    (∀ j i, ξ j = .inr i → ∀ t : ℝ, Known P
      (observed (fun ω => (before j ω, rayPast (z i) (γ i) k (θ i) t ω))) {ω | ρ j ω ≤ t}) →
  -- helpers: flow lines from a dense list of points, one family for each angle
  ∀ (zs : ℕ → ℂ) (C : Fin p ⊕ Fin q → ℕ → Ω → Ray), denseList hWin zs →
    (∀ l n, RaySample (.proper hWin b.mean) (.flow k 0 0) P (zs n) (Sum.elim φ θ l) h (C l n)) →
    let record := fun ω j => rec₁ j ω
    let seen : Fin N → Ω → Set ℂ := fun j ω =>
      Sum.elim (fun i => lineSeen (η i) (σ j) ω)
        (fun i => raySeen (z i) (γ i) k (θ i) (ρ j) ω) (ξ j)
    let rest : Ω → Set ℂ := fun ω => H \ ⋃ j, seen j ω
    let others : Fin N → Ω → Set ℂ := fun j ω => ⋃ (l) (_ : ξ l ≠ ξ j), seen l ω
    AEMeasurable record P ∧
    ∃ M : Ω → HField,
      (∀ᵐ ω ∂P, HarmonicDist (M ω) (rest ω)) ∧
      GreenGiven P (readSigma P record) h M rest ∧
      ∀ᵐ ω ∂P,
        -- flow line boundary values on every piece, and the given ones on the real line
        (∀ j i, ξ j = .inr i →
          let A := Passage.ray hWin (z i) (γ i ω) k (θ i)
          ∀ u ∈ A.I, u < ρ j ω → BankedIn k (M ω) A (rest ω) u) ∧
        (∀ j i, ξ j = .inl i →
          let B := boundaryPassage k (φ i) (completedTrace (η i ω) (ζ i ω))
          ∀ u ∈ B.I, B.pos u ∈ η i ω '' {t : ℝ≥0 | (t : ℝ≥0∞) < σ j ω} →
            BankedIn k (M ω) B (rest ω) u) ∧
        (∀ y : ℝ, (∀ j, (y : ℂ) ∉ seen j ω) → y ∉ b.changes →
          Tendsto (hvalue (M ω)) (𝓝[rest ω] (y : ℂ)) (𝓝 (b.value y))) ∧
        -- continuation from the tip at the last stop of a line
        (∀ j i, ξ j = .inr i → (∀ l, ξ l = ξ j → l ≤ j) →
          let A := Passage.ray hWin (z i) (γ i ω) k (θ i)
          ρ j ω ∈ A.I → A.pos (ρ j ω) ∉ others j ω →
            tipGerm (z i) (γ i ω) k (θ i) (h ω) (others j ω) (rest ω) (ρ j ω) ∧
            ∀ t, ρ j ω < t → (∀ v ∈ Ioc (ρ j ω) t, v ∈ A.I ∧ A.pos v ∉ others j ω) →
              ∃ n a c, ρ j ω < a ∧ a < t ∧ t < c ∧ Icc a c ⊆ A.I ∧
                (∀ v ∈ Icc a c, A.pos v ∉ others j ω) ∧
                joinedBy (Passage.ray hWin (zs n) (C (ξ j) n ω) k (θ i)) (rest ω)
                  (A.piece a c)) ∧
        (∀ j i, ξ j = .inl i → (∀ l, ξ l = ξ j → l ≤ j) →
          ∀ t : ℝ≥0, σ j ω < t → (t : ℝ≥0∞) < ζ i ω →
            (∀ v : ℝ≥0, σ j ω < v → v ≤ t → η i ω v ∈ H ∧ η i ω v ∉ others j ω) →
            ∃ n, ∃ a c : ℝ≥0, σ j ω < a ∧ a < t ∧ t < c ∧ (c : ℝ≥0∞) < ζ i ω ∧
              (∀ v ∈ Icc a c, η i ω v ∈ H ∧ η i ω v ∉ others j ω) ∧
              joinedBy (Passage.ray hWin (zs n) (C (ξ j) n ω) k (φ i)) (rest ω)
                (linePiece (η i ω) a c))

end IGBlueprint.PrintedIV
namespace IGBlueprint.PrintedIV.Domain

/-- Theorem 1.8 in a simply connected domain, with starts on the boundary and inside. The lines, their
times and the sets they cover are read in the chart. The conditional law is a statement on the domain:
given the pieces, the field is the field of the complement with mean `M`; the boundary values are those of
`c.pull k (M ω)`. -/
def CommutationDomain : Prop :=
  ∀ (c : Chart), c.good → ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (k : ℝ) (b : Steps) (h₀ : Ω → Fld c.D), flowing k → b.valid →
    Measurable h₀ → HasLawOn P h₀ (gffLaw c.D (c.mean k b)) →
    let h : Ω → HField := fun ω => c.pull k (h₀ ω)
  ∀ (p q : ℕ) (x φ : Fin p → ℝ) (z : Fin q → ℂ) (θ : Fin q → ℝ)
    (η : Fin p → Ω → ℝ≥0 → ℂ) (ζ : Fin p → Ω → ℝ≥0∞) (γ : Fin q → Ω → Ray),
    (∀ i, InteractingSLE.IsFlowLine k b.value b.changes (x i) (φ i) P h (η i) (ζ i)) →
    (∀ i, RaySample (.proper hWin b.mean) (.flow k 0 0) P (z i) (θ i) h (γ i)) →
    IndependentOver P h (fun ω i => γ i ω) →
  ∀ (N : ℕ) (ξ : Fin N → Fin p ⊕ Fin q) (σ : Fin N → Ω → ℝ≥0∞) (ρ : Fin N → Ω → ℝ),
    (∀ j, AEMeasurable (σ j) P ∧ AEMeasurable (ρ j) P) →
    (∀ j i, ξ j = .inl i → ∀ᵐ ω ∂P, σ j ω ≤ ζ i ω) →
    (∀ j l, j < l → ξ j = ξ l → ∀ᵐ ω ∂P, σ j ω ≤ σ l ω ∧ ρ j ω ≤ ρ l ω) →
    let rec₁ : Fin N → Ω → (ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))) ⊕ (ℝ × (ℚ → ℂ)) := fun j ω =>
      Sum.elim (fun i => .inl (σ j ω, linePast (η i) (ζ i) (σ j ω) ω))
        (fun i => .inr (ρ j ω, rayPast (z i) (γ i) k (θ i) (ρ j ω) ω)) (ξ j)
    let before : (j : Fin N) → Ω → {l : Fin N // l < j} →
        (ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))) ⊕ (ℝ × (ℚ → ℂ)) := fun _ ω l => rec₁ l.1 ω
    -- each stop is a stopping time of its line together with the pieces already drawn
    (∀ j i, ξ j = .inl i → ∀ t : ℝ≥0∞, Known P
      (observed (fun ω => (before j ω, linePast (η i) (ζ i) t ω))) {ω | σ j ω ≤ t}) →
    (∀ j i, ξ j = .inr i → ∀ t : ℝ, Known P
      (observed (fun ω => (before j ω, rayPast (z i) (γ i) k (θ i) t ω))) {ω | ρ j ω ≤ t}) →
  -- helpers: flow lines from a dense list of points, one family for each angle
  ∀ (zs : ℕ → ℂ) (C : Fin p ⊕ Fin q → ℕ → Ω → Ray), denseList hWin zs →
    (∀ l n, RaySample (.proper hWin b.mean) (.flow k 0 0) P (zs n) (Sum.elim φ θ l) h (C l n)) →
    let record := fun ω j => rec₁ j ω
    let seen : Fin N → Ω → Set ℂ := fun j ω =>
      Sum.elim (fun i => lineSeen (η i) (σ j) ω)
        (fun i => raySeen (z i) (γ i) k (θ i) (ρ j) ω) (ξ j)
    let rest : Ω → Set ℂ := fun ω => H \ ⋃ j, seen j ω
    let others : Fin N → Ω → Set ℂ := fun j ω => ⋃ (l) (_ : ξ l ≠ ξ j), seen l ω
    AEMeasurable record P ∧
    ∃ M : Ω → Fld c.D,
      (∀ᵐ ω ∂P, HarmonicDist (M ω) (c.f '' rest ω)) ∧
      GreenGiven P (readSigma P record) h₀ M (fun ω => c.f '' rest ω) ∧
      ∀ᵐ ω ∂P,
        -- flow line boundary values on every piece, and the given ones on the real line
        (∀ j i, ξ j = .inr i →
          let A := Passage.ray hWin (z i) (γ i ω) k (θ i)
          ∀ u ∈ A.I, u < ρ j ω → BankedIn k (c.pull k (M ω)) A (rest ω) u) ∧
        (∀ j i, ξ j = .inl i →
          let B := boundaryPassage k (φ i) (completedTrace (η i ω) (ζ i ω))
          ∀ u ∈ B.I, B.pos u ∈ η i ω '' {t : ℝ≥0 | (t : ℝ≥0∞) < σ j ω} →
            BankedIn k (c.pull k (M ω)) B (rest ω) u) ∧
        (∀ y : ℝ, (∀ j, (y : ℂ) ∉ seen j ω) → y ∉ b.changes →
          Tendsto (hvalue (c.pull k (M ω))) (𝓝[rest ω] (y : ℂ)) (𝓝 (b.value y))) ∧
        -- continuation from the tip at the last stop of a line
        (∀ j i, ξ j = .inr i → (∀ l, ξ l = ξ j → l ≤ j) →
          let A := Passage.ray hWin (z i) (γ i ω) k (θ i)
          ρ j ω ∈ A.I → A.pos (ρ j ω) ∉ others j ω →
            tipGerm (z i) (γ i ω) k (θ i) (h ω) (others j ω) (rest ω) (ρ j ω) ∧
            ∀ t, ρ j ω < t → (∀ v ∈ Ioc (ρ j ω) t, v ∈ A.I ∧ A.pos v ∉ others j ω) →
              ∃ n a c, ρ j ω < a ∧ a < t ∧ t < c ∧ Icc a c ⊆ A.I ∧
                (∀ v ∈ Icc a c, A.pos v ∉ others j ω) ∧
                joinedBy (Passage.ray hWin (zs n) (C (ξ j) n ω) k (θ i)) (rest ω)
                  (A.piece a c)) ∧
        (∀ j i, ξ j = .inl i → (∀ l, ξ l = ξ j → l ≤ j) →
          ∀ t : ℝ≥0, σ j ω < t → (t : ℝ≥0∞) < ζ i ω →
            (∀ v : ℝ≥0, σ j ω < v → v ≤ t → η i ω v ∈ H ∧ η i ω v ∉ others j ω) →
            ∃ n, ∃ a c : ℝ≥0, σ j ω < a ∧ a < t ∧ t < c ∧ (c : ℝ≥0∞) < ζ i ω ∧
              (∀ v ∈ Icc a c, η i ω v ∈ H ∧ η i ω v ∉ others j ω) ∧
              joinedBy (Passage.ray hWin (zs n) (C (ξ j) n ω) k (φ i)) (rest ω)
                (linePiece (η i ω) a c))

/-! ### The change of chart -/

section Transport
variable {U V : Window} {F G : ℂ → ℂ}
/-- The change of variables for the pushed test function. -/
private theorem int_push (hF : IsConformalBijection F V U) (u : ℂ → ℝ) (φ : Test V) :
    ∫ w, u w * confPushTest hF φ w = ∫ z, u (F z) * φ z := by
  obtain ⟨P, hPs, -, hPu, hPj⟩ := IGBlueprint.Lib.N4_6FieldCompose.pullAdd_rule (U := U)
    (b := fun _ => 0) hF.1 hF.2.injOn hF.2.mapsTo continuousOn_const
  have e : P φ = confPushTest hF φ := by
    refine IGBlueprint.Lib.N9_5.push_unique (fun z hz =>
      QuantumZipper.CA.deriv_ne_zero_of_injOn V.isOpen hF.1 hF.2.injOn hz) φ (hPs φ) ?_ (hPj φ)
      fun z hz => IGBlueprint.Lib.N9_5Fin.confPush_val hF φ hz
    rw [show F '' points V = points U from hF.2.image_eq]
    exact (confPushTest hF φ).tsupport_subset
  rw [← e]
  exact hPu u φ

/-- Pushing a test function there and back gives it again. -/
private theorem push_push (hF : IsConformalBijection F V U) (hG : IsConformalBijection G U V)
    (hFG : ∀ w ∈ points U, F (G w) = w) (φ : Test U) :
    confPushTest hF (confPushTest hG φ) = φ := by
  refine TestFunction.ext fun w => ?_
  by_cases hw : w ∈ points U
  swap
  · rw [image_eq_zero_of_notMem_tsupport fun h => hw ((confPushTest hF _).tsupport_subset h),
      image_eq_zero_of_notMem_tsupport fun h => hw (φ.tsupport_subset h)]
  have hz : G w ∈ points V := hG.2.mapsTo hw
  have h1 : HasDerivAt (F ∘ G) (deriv F (G w) * deriv G w) w :=
    (hF.1.differentiableAt (V.isOpen.mem_nhds hz)).hasDerivAt.comp w
      (hG.1.differentiableAt (U.isOpen.mem_nhds hw)).hasDerivAt
  have h2 : HasDerivAt (F ∘ G) 1 w := by
    refine (hasDerivAt_id w).congr_of_eventuallyEq ?_
    filter_upwards [U.isOpen.mem_nhds hw] with y hy
    exact hFG y hy
  have h3 : ‖deriv F (G w)‖ * ‖deriv G w‖ = 1 := by
    rw [← norm_mul, h1.unique h2, norm_one]
  have e1 := IGBlueprint.Lib.N9_5Fin.confPush_val hF (confPushTest hG φ) hz
  have e2 := IGBlueprint.Lib.N9_5Fin.confPush_val hG φ hw
  rw [hFG w hw] at e1
  rw [← e2, ← e1, mul_assoc, ← mul_pow, h3, one_pow, mul_one]

/-- A harmonic function composed with an analytic one. -/
private theorem harmonicAt_analytic {u : ℂ → ℝ} {g : ℂ → ℂ} {z : ℂ} {S : Set ℂ} (hS : IsOpen S)
    (hu : InnerProductSpace.HarmonicOnNhd u S) (hg : AnalyticAt ℂ g z) (hz : g z ∈ S) :
    InnerProductSpace.HarmonicAt (fun w => u (g w)) z := by
  obtain ⟨t, ht, hsub⟩ := Metric.isOpen_iff.1 hS _ hz
  have hvt : InnerProductSpace.HarmonicOnNhd u (Metric.ball (g z) t) := fun w hw => hu w (hsub hw)
  obtain ⟨F, hFa, hFe⟩ := hvt.exists_analyticOnNhd_ball_re_eq
  have ha : AnalyticAt ℂ (fun w => F (g w)) z :=
    AnalyticAt.comp (hFa _ (Metric.mem_ball_self ht)) hg
  refine (InnerProductSpace.harmonicAt_congr_nhds ?_).1 ha.harmonicAt_re
  filter_upwards [hg.continuousAt (Metric.ball_mem_nhds _ ht)] with w hw
  exact hFe hw

/-- A continuous argument of the derivative of a conformal map is harmonic. -/
private theorem lift_harmonic {S : Set ℂ} (hS : IsOpen S) {f : ℂ → ℂ} {a : ℂ → ℝ}
    (hf : DifferentiableOn ℂ f S) (hl : Lift S f a) : InnerProductSpace.HarmonicOnNhd a S := by
  intro z₀ hz₀
  have hd : AnalyticAt ℂ (deriv f) z₀ := (hf.analyticAt (hS.mem_nhds hz₀)).deriv
  have h0 : deriv f z₀ ≠ 0 := (hl.2 z₀ hz₀).1
  set g : ℂ → ℂ := fun z => deriv f z / deriv f z₀ with hg
  have hg1 : g z₀ = 1 := div_self h0
  have hga : AnalyticAt ℂ g z₀ := hd.div analyticAt_const h0
  have hL : AnalyticAt ℂ (fun z => Complex.log (g z)) z₀ :=
    hga.clog (by rw [hg1]; exact Complex.one_mem_slitPlane)
  have hF : AnalyticAt ℂ (fun z => (a z₀ : ℂ) * Complex.I + Complex.log (g z)) z₀ :=
    analyticAt_const.add hL
  refine (InnerProductSpace.harmonicAt_congr_nhds ?_).1 hF.harmonicAt_im
  have hac : ContinuousAt a z₀ := hl.1.continuousAt (hS.mem_nhds hz₀)
  set d : ℂ → ℝ := fun z => a z - a z₀ - (Complex.log (g z)).im with hdd
  have hdc : ContinuousAt d z₀ := (hac.sub continuousAt_const).sub
    (Complex.continuous_im.continuousAt.comp hL.continuousAt)
  have hd0 : d z₀ = 0 := by simp [hdd, hg1]
  have hsmall : ∀ᶠ z in 𝓝 z₀, d z ∈ Metric.ball (0 : ℝ) 1 := by
    exact hdc.preimage_mem_nhds (by rw [hd0]; exact Metric.ball_mem_nhds _ one_pos)
  filter_upwards [hsmall, hS.mem_nhds hz₀] with z hz hzS
  have hz0 : deriv f z ≠ 0 := (hl.2 z hzS).1
  have hgz : g z ≠ 0 := div_ne_zero hz0 h0
  have key : ∀ (x : ℝ) (w : ℂ), ArgOf x w → Complex.exp (x * Complex.I) = w / ‖w‖ := by
    intro x w hx
    have hn : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hx.1
    rw [eq_div_iff hn, mul_comm]
    exact hx.2.symm
  have k3 : Complex.exp ((Complex.log (g z)).im * Complex.I) = g z / ‖g z‖ := by
    refine key _ _ ⟨hgz, ?_⟩
    rw [Complex.log_im]
    exact (Complex.norm_mul_exp_arg_mul_I (g z)).symm
  have e1 : Complex.exp ((d z : ℂ) * Complex.I) = 1 := by
    have : (d z : ℂ) * Complex.I = a z * Complex.I - a z₀ * Complex.I
        - (Complex.log (g z)).im * Complex.I := by
      simp only [hdd]; push_cast; ring
    rw [this, Complex.exp_sub, Complex.exp_sub, key _ _ (hl.2 z hzS), key _ _ (hl.2 z₀ hz₀), k3]
    have n1 : (‖deriv f z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hz0
    have n2 : (‖deriv f z₀‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 h0
    simp only [hg, norm_div]
    push_cast
    field_simp
  have e2 : d z = 0 := by
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 e1
    have hn' : d z = n * (2 * Real.pi) := by
      have := congrArg Complex.im hn
      simpa using this
    have hlt : |d z| < 1 := by simpa [Real.norm_eq_abs] using hz
    by_contra hne
    have hn0 : n ≠ 0 := fun h => hne (by rw [hn', h]; simp)
    have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
    rw [hn', abs_mul, abs_of_pos Real.two_pi_pos] at hlt
    have := Real.pi_gt_three
    nlinarith
  simp only [hdd] at e2
  simp [Complex.log_im] at e2 ⊢
  linarith

end Transport
/-- The mean of the field on `D` which goes with the mean `M` on the half-plane. -/
def moved (c : Chart) (k : ℝ) (M : HField) : Fld c.D :=
  pullAdd c.D c.inv (fun w => chi k * c.a (c.inv w)) M

namespace Chart
variable {c : Chart}
theorem inv_conformal (hc : c.good) : IsConformalBijection c.inv (points c.D) (points hWin) :=
  SupercriticalConformalCovariance.Reversal.inverse_conformal hc.2.1
theorem inv_f (hc : c.good) : ∀ z ∈ points hWin, c.inv (c.f z) = z :=
  fun _ hz => hc.2.1.2.injOn.leftInvOn_invFunOn hz
theorem f_inv (hc : c.good) : ∀ w ∈ points c.D, c.f (c.inv w) = w :=
  fun _ hw => Function.invFunOn_eq (hc.2.1.2.surjOn hw)
theorem cont_shift (hc : c.good) (k : ℝ) :
    ContinuousOn (fun w => chi k * c.a (c.inv w)) (points c.D) :=
  continuousOn_const.mul
    (hc.2.2.1.comp (inv_conformal hc).1.continuousOn (inv_conformal hc).2.mapsTo)
theorem cont_back (hc : c.good) (k : ℝ) : ContinuousOn (fun z => -chi k * c.a z) (points hWin) :=
  continuousOn_const.mul hc.2.2.1

/-- The image of an open subset of the half-plane is open. -/
theorem isOpen_image (hc : c.good) {A : Set ℂ} (hA : IsOpen A) (hAH : A ⊆ points hWin) :
    IsOpen (c.f '' A) := by
  have e : c.f '' A = points c.D ∩ c.inv ⁻¹' A := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨hc.2.1.2.mapsTo (hAH hz), ?_⟩
      show c.inv (c.f z) ∈ A
      rwa [inv_f hc z (hAH hz)]
    · rintro ⟨hw, hA'⟩
      exact ⟨c.inv w, hA', f_inv hc w hw⟩
  rw [e]
  exact (inv_conformal hc).1.continuousOn.isOpen_inter_preimage c.D.isOpen hA

end Chart

theorem pull_moved {c : Chart} (hc : c.good) (k : ℝ) (M : HField) : c.pull k (moved c k M) = M := by
  refine IGBlueprint.Lib.N25_2.fld_ext fun φ => ?_
  show pullAdd hWin c.f (fun z => -chi k * c.a z) (moved c k M) φ = M φ
  rw [IGBlueprint.Lib.N9_5Fin.pull_eq hc.2.1 (Chart.cont_back hc k), moved,
    IGBlueprint.Lib.N9_5Fin.pull_eq (Chart.inv_conformal hc) (Chart.cont_shift hc k),
    push_push (Chart.inv_conformal hc) hc.2.1 (Chart.inv_f hc),
    int_push hc.2.1 (fun w => chi k * c.a (c.inv w)) φ]
  have e : (∫ z, chi k * c.a (c.inv (c.f z)) * φ z) = ∫ z, chi k * c.a z * φ z := by
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ points hWin
    · simp only [Chart.inv_f hc z hz]
    · simp only [image_eq_zero_of_notMem_tsupport fun h => hz (φ.tsupport_subset h), mul_zero]
  simp only [neg_mul, integral_neg]
  rw [e]
  ring

theorem harmonic_moved {c : Chart} (hc : c.good) (k : ℝ) {M : HField} {A : Set ℂ} (hA : IsOpen A)
    (hAH : A ⊆ points hWin) (hM : HarmonicDist M A) : HarmonicDist (moved c k M) (c.f '' A) := by
  obtain ⟨g, hg, hr⟩ := hM
  have hi := Chart.inv_conformal hc
  have hsub : c.f '' A ⊆ points c.D := (image_mono hAH).trans hc.2.1.2.mapsTo.image_subset
  have hmaps : MapsTo c.inv (c.f '' A) A := by
    rintro w ⟨z, hz, rfl⟩
    rwa [Chart.inv_f hc z (hAH hz)]
  refine ⟨fun w => g (c.inv w) + chi k * c.a (c.inv w), fun w hw => ?_, ?_⟩
  · have hia : AnalyticAt ℂ c.inv w := hi.1.analyticAt (c.D.isOpen.mem_nhds (hsub hw))
    have h1 := harmonicAt_analytic hA hg hia (hmaps hw)
    have ha := lift_harmonic (S := points hWin) hWin.isOpen hc.2.1.1 hc.2.2
    have h2 := harmonicAt_analytic (S := points hWin) hWin.isOpen ha hia (hAH (hmaps hw))
    exact h1.add (h2.const_smul (c := chi k))
  · refine IGBlueprint.Lib.N27_1.CapRepresent.represents_pullAdd hi.1 hi.2.injOn hi.2.mapsTo
      (fun z hz => QuantumZipper.CA.deriv_ne_zero_of_injOn c.D.isOpen hi.1 hi.2.injOn hz)
      (Chart.cont_shift hc k) (A := c.f '' A) (u := g) ?_ ?_
    · have e : c.inv '' (c.f '' A) = A := by
        refine Subset.antisymm hmaps.image_subset fun z hz => ?_
        exact ⟨c.f z, mem_image_of_mem _ hz, Chart.inv_f hc z (hAH hz)⟩
      rwa [e]
    · have hgc : ContinuousOn g A := fun z hz => (hg z hz).1.continuousAt.continuousWithinAt
      exact hgc.comp (hi.1.continuousOn.mono hsub) hmaps

theorem green_moved {c : Chart} (hc : c.good) (k : ℝ) {Ω : Type} {𝒢 : MeasurableSpace Ω}
    [MeasurableSpace Ω] {P : Measure Ω} {h₀ : Ω → Fld c.D} {M : Ω → HField} {A : Ω → Set ℂ}
    (hA : ∀ ω, IsOpen (A ω)) (hAH : ∀ ω, A ω ⊆ points hWin)
    (hG : GreenGiven P 𝒢 (fun ω => c.pull k (h₀ ω)) M A) :
    GreenGiven P 𝒢 h₀ (fun ω => moved c k (M ω)) (fun ω => c.f '' A ω) := by
  obtain ⟨hMm, hK, hce⟩ := hG
  have hi := Chart.inv_conformal hc
  have hmv : Measurable (moved c k) :=
    IGBlueprint.Lib.N9_5Fin.meas_pull hi (Chart.cont_shift hc k)
  refine ⟨hmv.comp_aemeasurable hMm, fun B hB => hK _ (hmv hB), fun φ => ?_⟩
  set ψ : Test hWin := confPushTest hi φ with hψ
  set c₀ : ℝ := ∫ z, chi k * c.a z * ψ z with hc₀
  have hfield : ∀ ω, h₀ ω φ = c.pull k (h₀ ω) ψ + c₀ := by
    intro ω
    have e : c.pull k (h₀ ω) ψ = h₀ ω φ + ∫ z, -chi k * c.a z * ψ z := by
      show pullAdd hWin c.f (fun z => -chi k * c.a z) (h₀ ω) ψ = _
      rw [IGBlueprint.Lib.N9_5Fin.pull_eq hc.2.1 (Chart.cont_back hc k), hψ,
        push_push hc.2.1 hi (Chart.f_inv hc)]
    rw [e, hc₀]
    simp only [neg_mul, integral_neg]
    ring
  have hmean : ∀ ω, moved c k (M ω) φ = M ω ψ + c₀ := by
    intro ω
    rw [moved, IGBlueprint.Lib.N9_5Fin.pull_eq hi (Chart.cont_shift hc k), hc₀, hψ,
      int_push hi (fun z => chi k * c.a z) φ]
  have hcov : ∀ ω, greenCov (c.f '' A ω) φ φ = greenCov (A ω) ψ ψ := by
    intro ω
    have hO := Chart.isOpen_image hc (hA ω) (hAH ω)
    have hsub : c.f '' A ω ⊆ points c.D := (image_mono (hAH ω)).trans hc.2.1.2.mapsTo.image_subset
    have hgo : IsConformalBijection c.inv (c.f '' A ω) (A ω) := by
      refine ⟨hi.1.mono hsub, ?_, hi.2.injOn.mono hsub, fun z hz => ?_⟩
      · rintro w ⟨z, hz, rfl⟩
        rwa [Chart.inv_f hc z (hAH ω hz)]
      · exact ⟨c.f z, mem_image_of_mem _ hz, Chart.inv_f hc z (hAH ω hz)⟩
    exact (IGBlueprint.Lib.N21_1Pair.covariance_conformal_subdomain (U := c.D) (V := hWin)
      (O := ⟨c.f '' A ω, hO⟩) (Q := ⟨A ω, hA ω⟩) hi hsub hgo φ φ).symm
  have e1 : (fun ω => cis (h₀ ω φ)) = cis c₀ • fun ω => cis (c.pull k (h₀ ω) ψ) := by
    funext ω
    simp only [Pi.smul_apply, smul_eq_mul, hfield ω, cis]
    push_cast
    rw [add_mul, Complex.exp_add, mul_comm]
  rw [e1]
  refine (condExp_smul (cis c₀) (fun ω => cis (c.pull k (h₀ ω) ψ)) 𝒢).trans ?_
  filter_upwards [hce ψ] with ω hω
  rw [Pi.smul_apply, hω, smul_eq_mul, hmean ω, hcov ω]
  simp only [charGaussian, cis, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- **Theorem 1.8 in the domain** follows from the half-plane statement. -/
theorem commutation_domain (hH : CommutationHalfPlane) : CommutationDomain := by
  intro c hc Ω _ P _ k b h₀ hk hb hm hlaw h p q x φ z θ η ζ γ hη hγ hind N ξ σ ρ hσ hζ hmono
    rec₁ before hs1 hs2 zs C hzs hC record seen rest others
  obtain ⟨hlaw', hh⟩ := chart_field c hc k b hb P h₀ hm hlaw
  obtain ⟨hrec, M, hharm, hgreen, hbank⟩ := hH Ω P k b h hk hb hh hlaw' p q x φ z θ η ζ γ hη hγ
    hind N ξ σ ρ hσ hζ hmono hs1 hs2 zs C hzs hC
  have hopen : ∀ ω, IsOpen (rest ω) := by
    intro ω
    have hcl : ∀ j, IsClosed (seen j ω) := by
      intro j
      show IsClosed (Sum.elim (fun i => lineSeen (η i) (σ j) ω)
        (fun i => raySeen (z i) (γ i) k (θ i) (ρ j) ω) (ξ j))
      cases ξ j with
      | inl i => exact isClosed_closure
      | inr i => exact isClosed_closure
    exact hWin.isOpen.sdiff (isClosed_iUnion_of_finite hcl)
  have hsub : ∀ ω, rest ω ⊆ points hWin := fun ω => sdiff_subset
  refine ⟨hrec, fun ω => moved c k (M ω), ?_, green_moved hc k hopen hsub hgreen, ?_⟩
  · filter_upwards [hharm] with ω hω
    exact harmonic_moved hc k (hopen ω) (hsub ω) hω
  · filter_upwards [hbank] with ω hω
    simp only [pull_moved hc]
    exact hω

end IGBlueprint.PrintedIV.Domain
