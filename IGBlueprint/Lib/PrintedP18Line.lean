import IGBlueprint.Lib.PrintedP18Stops

/-!
# IG IV, Theorem 1.8, last sentence, for a line which starts on the real line

"For each `1 ≤ i ≤ n`, let `tᵢ = max_{j : ξⱼ = i} τⱼ`. On the event that `ηᵢ(tᵢ)` is disjoint from
`∂D_N ∖ ηᵢ([0,tᵢ))`, the continuation of `ηᵢ` stopped upon hitting `∂D_N ∖ ηᵢ([0,tᵢ))` is almost surely
equal to the flow line of the conditional GFF `h` given `F` starting at `ηᵢ(tᵢ)` with angle `θᵢ` stopped
upon hitting `∂D_N ∖ ηᵢ([0,tᵢ])`."

Three pieces. `LineGoesOn`: the line is a flow line of the conditional field from its tip (existence).
`LineOnly`: it is the only one. `LineToContact` (from `PrintedP4LastSentenceH`): two such lines reach the
rest of the boundary at the same point, by the same path. Together they are `LineLast`.

Reading. A flow line of the conditional field from the tip starts as the graph of the field in the chart
of the complement of its own past (`bdryTipGerm`) and is later run by helper lines (`Goes`): this is
`FromTipLine`. The set which stops the line is the real line and the pieces of the other lines. For
`k < 4` the line from the real line has no double point, so its own past needs no mention. A tip on the
real line, the start included, is not on the printed event. Statements only, and one proved assembly.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical NNReal ENNReal Real

namespace IGBlueprint.PrintedIV.P18

namespace Lines

variable {p q N : ℕ} {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Lines p q N Ω)

/-- `h'` is the field moved to the start of the line `i` with its angle added, `W` is the driving function
of the line. Both are the ones in the definition of a flow line from the real line. -/
def frame (i : Fin p) (h' : Ω → HField) (W : Ω → ℝ≥0 → ℝ) : Prop :=
  (∀ ω, InteractingSLE.IsTranslateAddConst (S.x i) (S.φ i * chi S.k) (S.h ω) (h' ω)) ∧
  ∀ᵐ ω ∂P, Continuous (W ω) ∧ W ω 0 = 0 ∧
    InteractingSLE.IsGeneratingTrace (W ω) (S.ζ i ω) (fun t => S.η i ω t - S.x i)

omit [MeasurableSpace Ω] in
/-- The printed event for the line `i` from the real line, with `tᵢ = s`: the line is alive, its tip is
off the real line and off the pieces of the other lines. -/
def lineTip (i : Fin p) (ω : Ω) (s : ℝ≥0) : Prop :=
  S.lineStop i ω s ∧ (s : ℝ≥0∞) < S.ζ i ω ∧ S.η i ω s ∈ H ∧ S.η i ω s ∉ S.others (.inl i) ω

omit [MeasurableSpace Ω] in
/-- `Y`, with driver `W'` and lifetime `ζ'`, is a flow line of the conditional field, with the angle of the
line `i`, from the tip of that line at time `s` up to time `t`. -/
def lineFrom (i : Fin p) (h' : Ω → HField) (W : Ω → ℝ≥0 → ℝ) (ω : Ω) (s : ℝ≥0)
    (W' : ℝ≥0 → ℝ) (Y : ℝ≥0 → ℂ) (ζ' : ℝ≥0∞) (t : ℝ≥0) : Prop :=
  FromTipLine S.k (S.x i) (h' ω) (S.helper (.inl i) ω) (S.others (.inl i) ω) (S.rest ω) (W ω) W'
    (S.η i ω) Y ζ' s t

omit [MeasurableSpace Ω] in
/-- The line `i` is off the rest of the boundary from its tip up to time `t`. -/
def lineFree (i : Fin p) (ω : Ω) (s t : ℝ≥0) : Prop :=
  ∀ v ∈ Icc s t, (v : ℝ≥0∞) < S.ζ i ω ∧ S.η i ω v ∈ H ∧ S.η i ω v ∉ S.others (.inl i) ω

end Lines

/-- **Existence**: from its tip the line is a flow line of the conditional field. -/
def LineGoesOn {p q N : ℕ} {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Lines p q N Ω) : Prop :=
  ∀ i : Fin p, ∃ (h' : Ω → HField) (W : Ω → ℝ≥0 → ℝ), S.frame P i h' W ∧
    ∀ᵐ ω ∂P, ∀ s, S.lineTip i ω s → ∀ t, s < t → S.lineFree i ω s t →
      S.lineFrom i h' W ω s (W ω) (S.η i ω) (S.ζ i ω) t

/-- **Uniqueness**: every flow line of the conditional field from the tip is the same curve as the line, up
to the first contact of either. -/
def LineOnly {p q N : ℕ} {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Lines p q N Ω) : Prop :=
  ∀ (i : Fin p) (h' : Ω → HField) (W : Ω → ℝ≥0 → ℝ), S.frame P i h' W →
    ∀ᵐ ω ∂P, ∀ s, S.lineTip i ω s → ∀ (W' : ℝ≥0 → ℝ) (Y : ℝ≥0 → ℂ) (ζ' : ℝ≥0∞) (t t₁ : ℝ≥0),
      S.lineFrom i h' W ω s W' Y ζ' t → s < t₁ → S.lineFree i ω s t₁ →
      SameUpTo (fun u => (linePassage (S.η i ω) (S.ζ i ω)).piece s u)
        (fun u => (linePassage Y ζ').piece s u) s t₁ t

/-- **The last sentence of Theorem 1.8 for a line from the real line**: at the tip, on the printed event,
the line is a flow line of the conditional field; every such flow line is the same curve up to the first
contact of either; and one which is followed up to its first contact with the rest of the boundary makes it
at the same point as the line, after the same curve. -/
def LineLast {p q N : ℕ} {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Lines p q N Ω) : Prop :=
  ∀ i : Fin p, ∃ (h' : Ω → HField) (W : Ω → ℝ≥0 → ℝ), S.frame P i h' W ∧
    ∀ᵐ ω ∂P, ∀ s, S.lineTip i ω s →
      let B := linePassage (S.η i ω) (S.ζ i ω)
      let T := S.others (.inl i) ω
      OnlyLine S.k (S.x i) (h' ω) (S.helper (.inl i) ω) T (S.rest ω) (W ω) (S.η i ω) (S.ζ i ω) s ∧
      ∀ (W' : ℝ≥0 → ℝ) (Y : ℝ≥0 → ℂ) (ζ' : ℝ≥0∞) (τ τ' : ℝ) (w w' : ℂ),
        Contacts B T s τ w → Contacts (linePassage Y ζ') T s τ' w' →
        (∀ t : ℝ≥0, s < t → (t : ℝ) < τ' → S.lineFrom i h' W ω s W' Y ζ' t) →
        w = w' ∧ SameToContact B (linePassage Y ζ') s τ τ'

/-- The three pieces give the last sentence for a line from the real line. -/
theorem lineLast_of_pieces {p q N : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {S : Lines p q N Ω} (hk : flowing S.k) (h1 : LineGoesOn P S) (h2 : LineOnly P S)
    (h3 : LineToContact) : LineLast P S := by
  intro i
  obtain ⟨h', W, hf, hg⟩ := h1 i
  refine ⟨h', W, hf, ?_⟩
  filter_upwards [hg, h2 i h' W hf] with ω a1 a2 s hs
  have ho : OnlyLine S.k (S.x i) (h' ω) (S.helper (.inl i) ω) (S.others (.inl i) ω) (S.rest ω) (W ω)
      (S.η i ω) (S.ζ i ω) s :=
    ⟨fun t ht hfr => a1 s hs t ht hfr, fun W' Y ζ' t t₁ hY ht hfr => a2 s hs W' Y ζ' t t₁ hY ht hfr⟩
  exact ⟨ho, fun W' Y ζ' τ τ' w w' hB hY hall =>
    h3 S.k (S.x i) (h' ω) (S.helper (.inl i) ω) (S.others (.inl i) ω) (S.rest ω) (W ω) (S.η i ω)
      (S.ζ i ω) s hk ho W' Y ζ' τ τ' w w' hB hY hall⟩

/-- **The last sentence of Theorem 1.8 for the lines from the real line**, in the upper half plane, for
stops in any order, other lines stopped or drawn completely. `Gap` restricts their angles. -/
def LastSentenceLineFor (Gap : (p : ℕ) → (Fin p → ℝ) → (Fin p → ℝ) → Prop) : Prop :=
  InHalfPlane Gap LineLast

/-- Under the gaps below `π` of the proved law: the form to prove. -/
def LastSentenceLineNarrow : Prop := LastSentenceLineFor fun _ x φ => BoundaryNarrow x φ

/-- Existence, uniqueness and the statement at the contact are enough. -/
theorem lastSentenceLineFor_of_pieces {Gap : (p : ℕ) → (Fin p → ℝ) → (Fin p → ℝ) → Prop}
    (h1 : InHalfPlane Gap LineGoesOn) (h2 : InHalfPlane Gap LineOnly) (h3 : LineToContact) :
    LastSentenceLineFor Gap :=
  fun p q N Ω _ P _ S hS =>
    lineLast_of_pieces hS.1 (h1 p q N Ω P S hS) (h2 p q N Ω P S hS) h3

/-- The same in every simply connected domain, read in its chart. -/
theorem lastSentenceLine_domain {Gap : (p : ℕ) → (Fin p → ℝ) → (Fin p → ℝ) → Prop}
    (H₀ : LastSentenceLineFor Gap) : InDomain Gap LineLast :=
  inDomain_of_halfPlane H₀

end IGBlueprint.PrintedIV.P18
