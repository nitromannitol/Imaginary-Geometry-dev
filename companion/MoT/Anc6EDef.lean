import MoT.Anc6Def
import MoT.LevRegenDef
import MoT.SrfCut

/-!
# Words for the numbered statement 6.3: explorations, gaps, prefixes of a Poisson sample (text §6.2)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Anc6

/-! ## Ordered families and samples (also used in Section 8) -/

/-- `J` is **an initial segment of the labelled family `r`, through the label `Λ`**: all entries with label
less than `Λ`, or all entries with label at most `Λ` (the text: "with possible choice about the atom
there"). -/
def Initial (r : RawChain HField) (Λ : ℝ≥0∞) (J : Set ℕ) : Prop :=
  J = {n | (r n).isSome ∧ ENNReal.ofReal (lab r n) < Λ} ∨
    J = {n | (r n).isSome ∧ ENNReal.ofReal (lab r n) ≤ Λ}

/-- The members `i : ι`, with the order `before` and the beads `mark i`, sit in the family `r` as the
entries `e i`, in the order of the labels. Beads are compared as marked surfaces: their fields agree up to
horizontal translation of the strip. -/
structure SitsIn {γ : ℝ} {ι : Type} (before : ι → ι → Prop) (mark : ι → Bead γ)
    (r : RawChain HField) (e : ι → ℕ) : Prop where
  inj : Function.Injective e
  some : ∀ i, (r (e i)).isSome
  order : ∀ i j, before i j ↔ lab r (e i) < lab r (e j)
  mark_eq : ∀ i, mark i = Bead.of γ (fieldAt r (e i))

/-- `c` lists the members `i : ι`, each once, with their beads and in their order. -/
def Lists {γ : ℝ} {ι : Type} (before : ι → ι → Prop) (mark : ι → Bead γ)
    (c : RawChain (Bead γ)) : Prop :=
  ∃ e : {n // (c n).isSome} ≃ ι, (∀ n : {n // (c n).isSome}, ((c n).get n.2).2 = mark (e n)) ∧
    ∀ n m : {n // (c n).isSome}, ((c n).get n.2).1 < ((c m).get m.2).1 ↔ before (e n) (e m)

/-- `C` is the ordered chain of the members. -/
def IsChainOf {γ : ℝ} {ι : Type} (before : ι → ι → Prop) (mark : ι → Bead γ)
    (C : Chain (Bead γ)) : Prop :=
  (∃ c, Lists before mark c) ∧ ∀ c, Lists before mark c → C = Chain.mk c

/-! ## Sizes of a bead (`eq:tails`) -/

/-- Area, the two bank lengths, and the lifetime of the Bessel clock `eq:clockBES`. -/
inductive Size
  | area
  | bank (s : Side)
  | life

/-- The size of a bead given in `(ℍ; 0, ∞)`. For the lifetime `dτ = (k v/4) e^{γ X} dx` with `v = 2`. -/
def Size.of (γ : ℝ) : Size → HField → ℝ≥0∞
  | .area, h => qArea γ h univ
  | .bank s, h => bankTotal γ h s
  | .life, h => ∫⁻ x : ℝ, ENNReal.ofReal (γ ^ 2 / 2 * Real.exp (γ * mode 0 (toStrip γ h) x))

/-! ## Gaps of a separation -/

section Gaps

variable {Ω : Type} (D : ℝ≥0 → Ω → ℝ) (S : ℕ → Ω → ℝ≥0) (ω : Ω)

/-- The gaps after the initial zero `S 0`: the maximal open intervals `(a, b)` of positive separation. -/
def Gap : Type := {g : ℝ≥0 × ℝ≥0 // Lev.IsGap {t | D t ω = 0} g.1 g.2 ∧ S 0 ω ≤ g.1}

/-- `s` and `t` are in one gap after `S 0`. -/
def Together (s t : ℝ≥0) : Prop := S 0 ω ≤ min s t ∧ ∀ r ∈ uIcc s t, 0 < D r ω

variable {D S ω}

/-- A time inside the gap. -/
def Gap.mid (g : Gap D S ω) : ℝ≥0 := (g.1.1 + g.1.2) / 2

/-- Exploration order. -/
def Gap.before (g g' : Gap D S ω) : Prop := g.1.1 < g'.1.1

/-- The component of the gap as a bead. -/
def Gap.bead (γ : ℝ) (H : ℝ≥0 → Ω → Fld quantumStrip) (g : Gap D S ω) : Bead γ :=
  Bead.of γ (ofStrip γ (H g.mid ω))

/-- The area of the component of the gap. -/
def Gap.area (γ : ℝ) (H : ℝ≥0 → Ω → Fld quantumStrip) (g : Gap D S ω) : ℝ≥0∞ :=
  qArea γ (H g.mid ω) univ

variable (D S ω)

/-- The gaps completed by time `t` whose component has size larger than `ε`. -/
def largeBy (γ : ℝ) (H : ℝ≥0 → Ω → Fld quantumStrip) (m : Size) (ε : ℝ) (t : ℝ≥0) :
    Set (Gap D S ω) :=
  {g | g.1.2 ≤ t ∧ ENNReal.ofReal ε < m.of γ (ofStrip γ (H g.mid ω))}

/-- `n_w(m > ε)`, the tail in `eq:tails`. -/
def tailOf (γ w : ℝ) (m : Size) (ε : ℝ) : ℝ≥0∞ :=
  beadMeasure γ (-wedgeDrift γ w) {h | ENNReal.ofReal ε < m.of γ h}

/-- **The clock recovered from counts** as in §4.3 (`#{s ≤ u : D(m_s) > ε} / n_w(D > ε) → u`): `ℓ` is
the locally uniform limit of these normalized counts, which are finite. -/
def CountClock (γ w : ℝ) (H : ℝ≥0 → Ω → Fld quantumStrip) (m : Size) (ℓ : ℝ≥0 → ℝ≥0) : Prop :=
  (∀ ε : ℝ, 0 < ε → ∀ t, (largeBy D S ω γ H m ε t).Finite) ∧
  TendstoLocallyUniformly
    (fun (ε : ℝ) t => ((largeBy D S ω γ H m ε t).ncard : ℝ) / (tailOf γ w m ε).toReal)
    (fun t => (ℓ t : ℝ)) (𝓝[>] 0)

end Gaps

/-! ## The hypotheses (i), (ii) -/

/-- Progressively measurable with values in any measurable space. -/
def Prog {Ω β : Type} {mΩ : MeasurableSpace Ω} [MeasurableSpace β] (𝒢 : Filtration ℝ≥0 mΩ)
    (u : ℝ≥0 → Ω → β) : Prop :=
  ∀ T, @Measurable (Iic T × Ω) β (@Prod.instMeasurableSpace _ _ inferInstance (𝒢 T)) _
    fun p => u p.1 p.2

/-- The same for a map of two times. -/
def Prog₂ {Ω β : Type} {mΩ : MeasurableSpace Ω} [MeasurableSpace β] (𝒢 : Filtration ℝ≥0 mΩ)
    (u : ℝ≥0 → ℝ≥0 → Ω → β) : Prop :=
  ∀ T, @Measurable ((Iic T × Iic T) × Ω) β
    (@Prod.instMeasurableSpace _ _ inferInstance (𝒢 T)) _ fun p => u p.1.1 p.1.2 p.2

/-- **The exploration of §6.2, hypotheses (i) and (ii).** `𝒢` is the filtration of the observations (it
contains the geometric information; not completed, not right continuous), `D` the separation, `S j` the
initial zero and the block ends, `H t` the field of the current component in the current strip chart, in
which the cut is at `x = 0`, and `pos t` the position of the cut in a fixed chart of the component.
`H t`, `pos t` have a meaning only for `t ≥ S 0` with `D t > 0`. -/
structure Exploration (γ w : ℝ) {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (𝒢 : Filtration ℝ≥0 mΩ) (D : ℝ≥0 → Ω → ℝ) (S : ℕ → Ω → ℝ≥0) (H : ℝ≥0 → Ω → Fld quantumStrip)
    (pos : ℝ≥0 → Ω → ℝ) : Prop where
  /-- "a continuous adapted nonnegative separation" -/
  adapted : ∀ t, Measurable[𝒢 t] (D t)
  cont : ∀ᵐ ω ∂P, Continuous fun t => D t ω
  nonneg : ∀ᵐ ω ∂P, ∀ t, 0 ≤ D t ω
  /-- "the initial zero and the successive block ends are finite stopping times at zeros, exhausting the
  exploration" -/
  stop : ∀ j, IsStoppingTime 𝒢 fun ω => (S j ω : WithTop ℝ≥0)
  mono : ∀ᵐ ω ∂P, Monotone fun j => S j ω
  zero : ∀ᵐ ω ∂P, ∀ j, D (S j ω) ω = 0
  exhaust : ∀ᵐ ω ∂P, ∀ t, ∃ j, t ≤ S j ω
  /-- "At any interior time they describe one and the same open strip field up to translation." -/
  chart : ∀ᵐ ω ∂P, ∀ s t, Together D S ω s t → H t ω = slide (pos t ω - pos s ω) (H s ω)
  /-- "The coordinate of the moving cut increases continuously and strictly from `-∞` to `+∞`." -/
  cut : ∀ᵐ ω ∂P, ∀ g : Gap D S ω, ContinuousOn (fun t => pos t ω) (Ioo g.1.1 g.1.2) ∧
    StrictMonoOn (fun t => pos t ω) (Ioo g.1.1 g.1.2) ∧
    (fun t => pos t ω) '' Ioo g.1.1 g.1.2 = univ
  /-- the observations contain the field on the open left half-strip, progressively -/
  left : Prog 𝒢 fun t ω => if S 0 ω ≤ t ∧ 0 < D t ω then
    some (restrictField leftStrip (H t ω)) else none
  /-- "Displacements between cuts are known by the later time", progressively -/
  shift : Prog₂ 𝒢 fun s t ω => if Together D S ω s t then some (pos t ω - pos s ω) else none
  /-- "The fixed-chart field has the simultaneous properties of Lemma 6.1." -/
  modes : ∀ᵐ ω ∂P, ∀ t, S 0 ω ≤ t → 0 < D t ω → GoodModes (H t ω)
  /-- "Its area is the actual strip area, diffuse with full support and zero on every vertical
  section." -/
  area : ∀ᵐ ω ∂P, ∀ t, S 0 ω ≤ t → 0 < D t ω →
    QuantumZipper.IsVagueLimitOn (points quantumStrip) (areaSeq γ (H t ω)) (qArea γ (H t ω)) ∧
    diffuseSupport (points quantumStrip) (qArea γ (H t ω)) ∧
    ∀ x : ℝ, qArea γ (H t ω) {z | z.re = x} = 0
  /-- "The total area of the components in any finite block is finite." -/
  finite : ∀ᵐ ω ∂P, ∀ j, (∑' g : Gap D S ω, if g.1.2 ≤ S j ω then g.area γ H else 0) < ⊤
  /-- (ii): at a deterministic time with positive separation, given the observations, the field on the
  right is `eq:future` with `d = w/γ - γ/2 = -c` -/
  future : ∀ t, AEMeasurable (fun ω => fresh (wedgeDrift γ w) (H t ω))
      (P.restrict {ω | S 0 ω ≤ t ∧ 0 < D t ω}) ∧
    ∀ A, MeasurableSet[𝒢 t] A → ∀ B, MeasurableSet B →
      P (A ∩ {ω | S 0 ω ≤ t ∧ 0 < D t ω} ∩ {ω | fresh (wedgeDrift γ w) (H t ω) ∈ B}) =
        P (A ∩ {ω | S 0 ω ≤ t ∧ 0 < D t ω}) * mixField B

end MoT.Anc6
