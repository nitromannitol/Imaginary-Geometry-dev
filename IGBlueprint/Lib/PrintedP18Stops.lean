import IGBlueprint.Lib.PrintedP4AnyOrder
import IGBlueprint.Lib.PrintedP4LastSentenceH
import IGBlueprint.Lib.PrintedP4Domain

/-!
# IG IV, Theorem 1.8: the given lines and their stops

Theorem 1.8, first part: "Fix points `z₁,…,zₙ ∈ closure D` and angles `θ₁,…,θₙ ∈ ℝ`. For each
`1 ≤ i ≤ n`, let `ηᵢ` be the flow line of `h` with angle `θᵢ` starting from `zᵢ`. Fix `N ∈ ℕ`. For
each `1 ≤ j ≤ N`, suppose that `ξⱼ` are non-random and that `τⱼ` is a stopping time for the
filtration `F_t^j = σ(η_{ξⱼ}(s) : s ≤ t, η_{ξ₁}|_{[0,τ₁]},…,η_{ξ_{j-1}}|_{[0,τ_{j-1}]})`."

The hypotheses of `CommutationHalfPlaneAnyOrderFor`, bundled: lines from the real line (`inl`) and from
inside (`inr`), the stops of one line in any order, an interior line drawn completely where its stop
is `⊤` and not at all where it is `⊥`. `Lines.legal` has these hypotheses word for word, so a
statement about `Lines` and one with the hypotheses written out say the same (`anyOrder_lines`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical NNReal ENNReal Real

namespace IGBlueprint.PrintedIV.P18

open IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N62_8Fin

/-- What one piece shows: its time and the path up to it, with the lifted logarithm for a line from
inside. -/
abbrev Piece := (ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))) ⊕ (EReal × (ℚ → ℂ))

/-- The field in the upper half plane, `p` lines from the real line, `q` lines from inside, `N` pieces
with their stops, and helper lines from a dense list of points. -/
structure Lines (p q N : ℕ) (Ω : Type) where
  k : ℝ
  b : Steps
  h : Ω → HField
  x : Fin p → ℝ
  φ : Fin p → ℝ
  z : Fin q → ℂ
  θ : Fin q → ℝ
  η : Fin p → Ω → ℝ≥0 → ℂ
  ζ : Fin p → Ω → ℝ≥0∞
  γ : Fin q → Ω → Ray
  ξ : Fin N → Fin p ⊕ Fin q
  σ : Fin N → Ω → ℝ≥0∞
  ρ : Fin N → Ω → EReal
  zs : ℕ → ℂ
  C : Fin p ⊕ Fin q → ℕ → Ω → Ray

namespace Lines

variable {p q N : ℕ} {Ω : Type} (S : Lines p q N Ω)

/-- What the piece `j` shows. -/
def shows (j : Fin N) (ω : Ω) : Piece :=
  Sum.elim (fun i => .inl (S.σ j ω, linePast (S.η i) (S.ζ i) (S.σ j ω) ω))
    (fun i => .inr (S.ρ j ω, if S.ρ j ω = ⊤ then rayWhole (S.z i) (S.γ i) S.k (S.θ i) ω
      else if S.ρ j ω = ⊥ then 0
      else rayPast (S.z i) (S.γ i) S.k (S.θ i) (S.ρ j ω).toReal ω)) (S.ξ j)

/-- The pieces before the piece `j`. -/
def before (j : Fin N) (ω : Ω) (l : {l : Fin N // l < j}) : Piece := S.shows l.1 ω

/-- All pieces. -/
def record (ω : Ω) (j : Fin N) : Piece := S.shows j ω

/-- All pieces, the positions alone. -/
def geo (ω : Ω) (j : Fin N) : Piece :=
  Sum.map id (Prod.map id (fun f q => Complex.exp (f q))) (S.shows j ω)

/-- The points of the piece `j`. -/
def seen (j : Fin N) (ω : Ω) : Set ℂ :=
  Sum.elim (fun i => lineSeen (S.η i) (S.σ j) ω)
    (fun i => if S.ρ j ω = ⊤ then rayAll (S.z i) (S.γ i) S.k (S.θ i) ω
      else if S.ρ j ω = ⊥ then ∅
      else raySeen (S.z i) (S.γ i) S.k (S.θ i) (fun ω => (S.ρ j ω).toReal) ω) (S.ξ j)

/-- The points of all pieces. -/
def all (ω : Ω) : Set ℂ := ⋃ j, S.seen j ω

/-- The domain `D_N` which is left. -/
def rest (ω : Ω) : Set ℂ := H \ S.all ω

/-- The points of the pieces of the lines other than the line `a`. -/
def others (a : Fin p ⊕ Fin q) (ω : Ω) : Set ℂ := ⋃ (l) (_ : S.ξ l ≠ a), S.seen l ω

/-- The line `i` from inside, as a passage. -/
def ray (i : Fin q) (ω : Ω) : Passage := Passage.ray hWin (S.z i) (S.γ i ω) S.k (S.θ i)

/-- The line `i` from the real line, as a passage with its winding. -/
def line (i : Fin p) (ω : Ω) : Passage :=
  boundaryPassage S.k (S.φ i) (completedTrace (S.η i ω) (S.ζ i ω))

/-- The helper line `n` of the line `a`. -/
def helper (a : Fin p ⊕ Fin q) (ω : Ω) (n : ℕ) : Passage :=
  Passage.ray hWin (S.zs n) (S.C a n ω) S.k (Sum.elim S.φ S.θ a)

/-- `tᵢ = s` for the line `i` from inside: some piece of it has the stop `s`, and none a later one. -/
def rayStop (i : Fin q) (ω : Ω) (s : ℝ) : Prop :=
  (∃ j, S.ξ j = .inr i ∧ S.ρ j ω = (s : EReal)) ∧ ∀ l, S.ξ l = .inr i → S.ρ l ω ≤ (s : EReal)

/-- `tᵢ = s` for the line `i` from the real line. -/
def lineStop (i : Fin p) (ω : Ω) (s : ℝ≥0) : Prop :=
  (∃ j, S.ξ j = .inl i ∧ S.σ j ω = (s : ℝ≥0∞)) ∧ ∀ l, S.ξ l = .inl i → S.σ l ω ≤ (s : ℝ≥0∞)

variable [MeasurableSpace Ω]

/-- The hypotheses of Theorem 1.8. `Gap` is the condition on the lines from the real line, if any. -/
def legal (Gap : (p : ℕ) → (Fin p → ℝ) → (Fin p → ℝ) → Prop) (P : Measure Ω) : Prop :=
  flowing S.k ∧ S.b.valid ∧
  InteractingSLE.IsGFFWithBoundaryData P S.h S.b.value S.b.changes ∧ HasLawOn P S.h S.b.law ∧
  (∀ i, InteractingSLE.IsFlowLine S.k S.b.value S.b.changes (S.x i) (S.φ i) P S.h (S.η i) (S.ζ i)) ∧
  (∀ i, RaySample (.proper hWin S.b.mean) (.flow S.k 0 0) P (S.z i) (S.θ i) S.h (S.γ i)) ∧
  IndependentOver P S.h (fun ω i => S.γ i ω) ∧
  Gap p S.x S.φ ∧
  (∀ j, AEMeasurable (S.σ j) P ∧ AEMeasurable (S.ρ j) P) ∧
  (∀ j i, S.ξ j = .inl i → ∀ᵐ ω ∂P, S.σ j ω ≤ S.ζ i ω) ∧
  -- whether nothing of an interior line is drawn is known to the earlier pieces
  (∀ j i, S.ξ j = .inr i → Known P (observed (S.before j)) {ω | S.ρ j ω = ⊥}) ∧
  -- each stop is a stopping time of its line together with the earlier pieces
  (∀ j i, S.ξ j = .inl i → ∀ t : ℝ≥0∞, Known P
    (observed (fun ω => (S.before j ω, linePast (S.η i) (S.ζ i) t ω))) {ω | S.σ j ω ≤ t}) ∧
  (∀ j i, S.ξ j = .inr i → ∀ t : ℝ, Known P
    (observed (fun ω => (S.before j ω, rayPast (S.z i) (S.γ i) S.k (S.θ i) t ω)))
      {ω | S.ρ j ω ≤ (t : EReal)}) ∧
  -- helpers: flow lines from a dense list of points, one family for each angle
  denseList hWin S.zs ∧
  ∀ l n, RaySample (.proper hWin S.b.mean) (.flow S.k 0 0) P (S.zs n) (Sum.elim S.φ S.θ l) S.h (S.C l n)

end Lines

/-- `T` holds for all lines and stops in the upper half plane. -/
def InHalfPlane (Gap : (p : ℕ) → (Fin p → ℝ) → (Fin p → ℝ) → Prop)
    (T : ∀ {p q N : ℕ} {Ω : Type} [MeasurableSpace Ω], Measure Ω → Lines p q N Ω → Prop) : Prop :=
  ∀ (p q N : ℕ) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (S : Lines p q N Ω), S.legal Gap P → T P S

/-- `T` holds for all lines and stops in every simply connected domain `c.D`, read in the chart `c`: the
field `h₀` lives on `c.D` and `S.h = c.pull S.k h₀` is the field in the chart. -/
def InDomain (Gap : (p : ℕ) → (Fin p → ℝ) → (Fin p → ℝ) → Prop)
    (T : ∀ {p q N : ℕ} {Ω : Type} [MeasurableSpace Ω], Measure Ω → Lines p q N Ω → Prop) : Prop :=
  ∀ (c : Domain.Chart), c.good →
  ∀ (p q N : ℕ) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (S : Lines p q N Ω) (h₀ : Ω → Fld c.D), Measurable h₀ →
    HasLawOn P h₀ (gffLaw c.D (c.mean S.k S.b)) → S.h = (fun ω => c.pull S.k (h₀ ω)) →
    S.legal Gap P → T P S

/-- A statement about the lines and the field in the chart passes from the half plane to every domain. -/
theorem inDomain_of_halfPlane {Gap : (p : ℕ) → (Fin p → ℝ) → (Fin p → ℝ) → Prop}
    {T : ∀ {p q N : ℕ} {Ω : Type} [MeasurableSpace Ω], Measure Ω → Lines p q N Ω → Prop}
    (hT : InHalfPlane Gap T) : InDomain Gap T :=
  fun _ _ p q N Ω _ P _ S _ _ _ _ hS => hT p q N Ω P S hS

/-- **The law**, in the upper half plane: the conclusion of `CommutationHalfPlaneAnyOrderFor`. -/
def LawH {p q N : ℕ} {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Lines p q N Ω) : Prop :=
  AEMeasurable S.record P ∧
  ∃ M : Ω → HField,
    (∀ᵐ ω ∂P, HarmonicDist (M ω) (S.rest ω)) ∧
    GreenGiven P (readSigma P S.record) S.h M S.rest ∧
    (∀ χ : HTest, ∃ F : (Fin N → Piece) → ℝ,
      Measurable F ∧ ∀ᵐ ω ∂P, M ω χ = F (S.record ω)) ∧
    (∀ᵐ ω ∂P,
      -- flow line boundary values on the pieces, the given values on the real line
      (∀ j i, S.ξ j = .inr i → ∀ u ∈ (S.ray i ω).I, (u : EReal) < S.ρ j ω →
        BankedIn S.k (M ω) (S.ray i ω) (S.rest ω) u) ∧
      (∀ j i, S.ξ j = .inl i → ∀ u ∈ (S.line i ω).I,
        (S.line i ω).pos u ∈ S.η i ω '' {t : ℝ≥0 | (t : ℝ≥0∞) < S.σ j ω} →
          BankedIn S.k (M ω) (S.line i ω) (S.rest ω) u) ∧
      ∀ y : ℝ, (∀ j, (y : ℂ) ∉ S.seen j ω) → y ∉ S.b.changes →
        Tendsto (hvalue (M ω)) (𝓝[S.rest ω] (y : ℂ)) (𝓝 (S.b.value y))) ∧
    -- given the positions alone, a mixture over the integers
    ∃ (J : Ω → (Fin N → ℤ)) (K : (Fin N → Piece) → Measure (Fin N → ℤ))
      (Mv : (Fin N → Piece) × (Fin N → ℤ) → HField),
      Given P S.geo J K ∧ Measurable Mv ∧ (∀ᵐ ω ∂P, M ω = Mv (S.geo ω, J ω)) ∧
      ∀ ψ : HTest, condExp (readSigma P S.geo) P (fun ω => cis (S.h ω ψ)) =ᵐ[P]
        fun ω => ∑' a : Fin N → ℤ,
          ((K (S.geo ω) {a}).toReal : ℂ) *
            charGaussian (Mv (S.geo ω, a) ψ) (greenCov (S.rest ω) ψ ψ)

/-- The statement with the hypotheses written out gives the one about `Lines`. -/
theorem anyOrder_lines {Gap : (p : ℕ) → (Fin p → ℝ) → (Fin p → ℝ) → Prop}
    (H₀ : CommutationHalfPlaneAnyOrderFor Gap) : InHalfPlane Gap LawH := by
  intro p q N Ω _ P _ S hS
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := hS
  obtain ⟨a1, M, a2, a3, a4, a5, J, K, Mv, a6, a7, a8, a9, -⟩ :=
    H₀ Ω P S.k S.b S.h h1 h2 h3 h4 p q S.x S.φ S.z S.θ S.η S.ζ S.γ h5 h6 h7 h8 N S.ξ S.σ S.ρ h9 h10
      h11 h12 h13 S.zs S.C h14 h15
  exact ⟨a1, M, a2, a3, a4, a5.mono fun ω hω => ⟨hω.1, hω.2.1, hω.2.2.1⟩, J, K, Mv, a6, a7, a8, a9⟩

end IGBlueprint.PrintedIV.P18
