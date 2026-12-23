import IGBlueprint.Lib.N28_2FinPerDef
import IGBlueprint.Lib.N27_3K1One

/-!
# Node 28.2, persistence: the statements from which it is assembled

`Ahead`: the chart at a contact whose base contains the arc which is hit, AHEAD of the contact. `Banked`: the field has in
the chart the boundary values of one force `v > -2`. Gates: `GateLand` (P2), `GateSide` (P7), `GateAhead` (P9). Conical ray:
`SelfLand`, `ConeLand` (P3), `Recurs`, `ConeRecurs` (P10), `Ladders` (P4). Plane topology: `NestLand`, `Landings` (P5).
Two ordinary rays: `PairLand`, `OrdLand`. This file is not changed any more.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N28_2FinPer

open IGBlueprint IGBlueprint.Lib.N27_3Fin
open IGBlueprint.Lib.N27_5Fin (regions)
open IGBlueprint.Lib.N28_2Fin (IsPath ratC)

/-! ### Charts at a contact -/

/-- **The chart with the arc ahead.** Like `Lands`, but nothing is said about the path `p` after `τ`; instead the side
`e` of the base is, near `0`, the arc of `q` right after the time `σ` of the contact (`q σ = p τ` in the uses). -/
structure Ahead (D W : Set ℂ) (u : ℂ) (N : Nest) (e : Side) (p : ℝ → ℂ) (τ : ℝ) (χ : ℂ → ℂ) (q : ℝ → ℂ) (σ : ℝ) :
    Prop where
  holo : DifferentiableOn ℂ χ H
  bij : BijOn χ H (cellOf D W u)
  base : χ Complex.I = u
  cont : ContinuousOn χ (closure (points N.outer.inside))
  inj : InjOn χ (closure (points N.outer.inside))
  maps : MapsTo χ (closure (points N.outer.inside)) D
  wall : ∀ x ∈ N.outer.flat, χ x ∈ W
  back : ∃ x : ℝ → ℝ, Tendsto x (𝓝[<] τ) (𝓝 0) ∧ ∀ᶠ t in 𝓝[<] τ, x t ∈ e.opp.ray ∧ χ (x t) = p t
  ahead : ∃ x : ℝ → ℝ, Tendsto x (𝓝[>] σ) (𝓝 0) ∧ ∀ᶠ r in 𝓝[>] σ, x r ∈ e.ray ∧ χ (x r) = q r

/-- The field has in the chart, up to a constant, the boundary values of one force of weight `v > -2` on the side `e`. -/
def Banked (k : ℝ) (N : Nest) (e : Side) (χ : ℂ → ℂ) (α : ℂ → ℝ) {O : Window} (h : Fld O) : Prop :=
  ∃ v c : ℝ, -2 < v ∧ ∀ i : Side,
    BankVal N i (shift (coordField N.middle.inside χ α (chi k) h) c) ((Word.one e 0 v).heights k i.sign)

theorem LandRead.banked {k : ℝ} {N : Nest} {e : Side} {χ : ℂ → ℂ} {α : ℂ → ℝ} {O : Window} {h : Fld O} {p : ℝ → ℂ}
    {τ τ' : ℝ} (hr : LandRead k N e χ α h p τ τ') : Banked k N e χ α h := by
  obtain ⟨v, c, hv, hb, -⟩ := hr
  exact ⟨v, c, hv, hb⟩

/-! ### Gates -/

/-- Piece P2, `N28_2P2.gate_land`. -/
def GateLand (k : ℝ) : Prop :=
  ∀ {α β : ℝ} {e : Side}, (gateOf k 0 e.sign α β).ordered k e →
    ∀ {Y : Type} [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν] {D : Y → Set ℂ},
    (∀ y, IsOpen (D y) ∧ D y ⊆ H) → MeasurableSet {q : Y × ℂ | q.2 ∈ D q.1} → ∀ {u : Y → ℂ},
    Measurable u → ∀ {N : Nest}, N.valid →
    ∀ᵐ q ∂ν.prod (gateOf k 0 e.sign α β).steps.law,
      let a := (gateOf k 0 e.sign α β).first k q.2; let b := (gateOf k 0 e.sign α β).second k q.2
      ∀ τ ∈ Ioo (0 : ℝ) 1, b.pos τ ∈ a.earlier 1 → (∃ r ∈ Ioo 0 τ, ∀ v ∈ Ioo r τ, b.pos v ∉ a.earlier 1) →
        ∀ (χ : ℂ → ℂ) (ω : ℂ → ℝ), Lands (D q.1) (a.earlier 1 ∪ b.earlier τ) (u q.1) N e.opp b.pos τ χ →
          Lift H χ ω → ∃ τ' ∈ Ioo (0 : ℝ) 1, LandRead k N e.opp χ ω q.2 b.pos τ τ'

/-- The companion of `N28_2P7.GateFirst`: in an ordered gate every landing has the first line on the side `e.opp`. -/
def GateSide (k : ℝ) : Prop :=
  ∀ (α β : ℝ) (e : Side), (gateOf k 0 e.sign α β).ordered k e → ∀ᵐ h ∂(gateOf k 0 e.sign α β).steps.law,
    let a := (gateOf k 0 e.sign α β).first k h; let b := (gateOf k 0 e.sign α β).second k h
    ∀ τ ∈ Ioo (0 : ℝ) 1, b.pos τ ∈ a.earlier 1 → (∃ r ∈ Ioo 0 τ, ∀ v ∈ Ioo r τ, b.pos v ∉ a.earlier 1) →
      ∀ (D : Set ℂ) (u : ℂ) (N : Nest) (E : Side) (χ : ℂ → ℂ), IsOpen D → D ⊆ H → N.valid →
        Lands D (a.earlier 1 ∪ b.earlier τ) u N E b.pos τ χ → E = e.opp

/-- Piece P9. **At a first contact the boundary values decide.** The second line arrives from the side `e` at its first
contact with the first line. If the field has, in a chart with the first line ahead, the boundary values of one force
`v > -2`, then the second line lands in the cell of this chart. Any heights `α`, `β`. -/
def GateAhead (k : ℝ) : Prop :=
  ∀ (α β : ℝ) (e : Side) {Y : Type} [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν] {D : Y → Set ℂ},
    (∀ y, IsOpen (D y) ∧ D y ⊆ H) → MeasurableSet {q : Y × ℂ | q.2 ∈ D q.1} → ∀ {u : Y → ℂ},
    Measurable u → ∀ {N : Nest}, N.valid →
    ∀ᵐ q ∂ν.prod (gateOf k 0 e.sign α β).steps.law,
      let a := (gateOf k 0 e.sign α β).first k q.2; let b := (gateOf k 0 e.sign α β).second k q.2
      ∀ t ∈ Ioo (0 : ℝ) 1, ∀ τ ∈ Ioo (0 : ℝ) 1, a.pos t = b.pos τ →
        (∃ S ∈ Ioo t 1, ∀ v ∈ Ico 0 τ, ∀ s ∈ Icc 0 S, a.pos s ≠ b.pos v) →
        (∃ f : Flattening, f.straight a t ∧ f.fromSide e b τ) →
        ∀ (E : Side) (χ : ℂ → ℂ) (ω : ℂ → ℝ),
          Ahead (D q.1) (a.earlier 1 ∪ b.earlier τ) (u q.1) N E b.pos τ χ a.pos t → Lift H χ ω →
          Banked k N E χ ω q.2 → Lands (D q.1) (a.earlier 1 ∪ b.earlier τ) (u q.1) N E b.pos τ χ

/-! ### The conical ray -/

/-- The path after every return is read from the field. -/
def SelfLand (𝒩 : Set Nest) (k : ℝ) {O : Window} (h : Fld O) (a : Passage) : Prop :=
  ∀ D ∈ regions, Bornology.IsBounded D → closure D ⊆ points O → ∀ N ∈ 𝒩, ∀ (i : ℚ × ℚ) (e : Side) (τ : ℝ),
    Returns a τ → ∀ (χ : ℂ → ℂ) (α : ℂ → ℝ), Lands D (a.earlier τ) (ratC i) N e a.pos τ χ → Lift H χ α →
      ∃ τ' ∈ a.I, LandRead k N e χ α h a.pos τ τ'

/-- After every return the passage touches its past at times arbitrarily close to the return. -/
def Recurs (a : Passage) : Prop := ∀ τ, Returns a τ → ∃ᶠ v in 𝓝[>] τ, a.pos v ∈ a.earlier τ

/-- Piece P3, `N28_2P3.cone_land`. -/
def ConeLand (k : ℝ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {b : Background} {p : Seed} {θ : ℝ}
    {h : Ω → Fld b.U} {γ : Ω → Ray} {O : Window} {l : Sheet}, p.ρ < avoid k → l.z = 0 → OnSheet P k b p θ h γ O l →
    ∀ {D : Set ℂ}, IsOpen D → Bornology.IsBounded D → closure D ⊆ points O → ∀ (u : ℂ) {N : Nest}, N.valid → ∀ e : Side,
    ∀ᵐ x ∂P, ∀ m : ℤ, let a := Passage.fromRay b.U l.z (γ x) p θ m
      ∀ τ, Returns a τ → ∀ (χ : ℂ → ℂ) (α : ℂ → ℝ), Lands D (a.earlier τ) u N e a.pos τ χ → Lift H χ α →
        ∃ τ' ∈ a.I, LandRead k N e χ α (l.field O p (h x)) a.pos τ τ'

/-- Piece P10. **The charged side is hit at once.** -/
def ConeRecurs (k : ℝ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {b : Background} {p : Seed} {θ : ℝ}
    {h : Ω → Fld b.U} {γ : Ω → Ray} {O : Window} {l : Sheet}, p.ρ < avoid k → l.z = 0 → OnSheet P k b p θ h γ O l →
    ∀ᵐ x ∂P, ∀ m : ℤ, Recurs (Passage.fromRay b.U l.z (γ x) p θ m)

/-- Piece P4, `N28_2P4.ae_ladder`. -/
def Ladders (k : ℝ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {b : Background} {p : Seed} {θ : ℝ}
    {h : Ω → Fld b.U} {γ : Ω → Ray} {O : Window} {l : Sheet}, p.ρ < avoid k → l.z = 0 → OnSheet P k b p θ h γ O l →
    ∀ᵐ x ∂P, ∀ m : ℤ, let a := Passage.fromRay b.U l.z (γ x) p θ m
      ∀ r ∈ a.I, ∀ T ∈ a.I, r ≤ T → ∃ (w : ℝ) (n : ℕ) (u c : ℕ → ℝ), c 0 < r ∧ Ladder a w T n u c

/-! ### Landings near a contact -/

/-- The arcs which make up the wall near a contact `a.pos s = a.pos y`. -/
def arcs (a : Passage) (y s δ τ : ℝ) : Set ℂ := a.pos '' Icc (y - δ) (y + δ) ∪ a.pos '' Icc (s - δ) τ

/-- The nests of `𝒩` suffice for landings near every contact with the last loop. -/
def NestLand (𝒩 : Set Nest) : Prop :=
  ∀ (a : Passage) (u t S s y : ℝ), IsPath a → PastLoop a u t S → s ∈ Ico t S → y ∈ Ico u t → a.pos s = a.pos y →
    (s = t → y = u ∧ ∃ q ∈ Ioo u t, ∀ v ∈ Ioo q t, a.pos v ∉ a.earlier q) →
    ∀ B ∈ 𝓝 (a.pos s), ∀ δ > 0, y + δ < s - δ → Icc (y - δ) (y + δ) ⊆ a.I →
      ∃ D ∈ regions, D ⊆ B ∧ Bornology.IsBounded D ∧ ∃ N ∈ 𝒩, ∃ (i : ℚ × ℚ) (e : Side) (τ η : ℝ) (χ : ℂ → ℂ),
        t ≤ τ ∧ s - δ < τ ∧ τ ≤ s ∧ 0 < η ∧ Returns a τ ∧ (t < τ → ∃ r ∈ Ico t τ, ∀ v ∈ Ioo r τ, a.pos v ∉ a.pos '' Icc u t) ∧
        Lands D (a.earlier τ) (ratC i) N e a.pos τ χ ∧
        cellOf D (a.earlier τ) (ratC i) = cellOf D (arcs a y s δ τ) (ratC i) ∧
        (∀ x ∈ N.outer.flat, χ x ∈ arcs a y s δ τ) ∧
        (∀ v ∈ Icc τ (s + η), v ∈ a.I ∧
          ∃ w ∈ closure (points N.inner.inside), w ∉ value '' N.inner.edge.trace ∧ a.pos v = χ w)

/-- Piece P5, `N28_2P5.exists_landing`. -/
def Landings : Prop := ∃ 𝒩 : Set Nest, 𝒩.Countable ∧ (∀ N ∈ 𝒩, N.valid) ∧ NestLand 𝒩

/-! ### Two ordinary rays -/

/-- **The landing of the ordinary ray `c` on the ordinary arc `a`** in one sample. In a frame let `t'` be the first
contact of `c` with the cut arc of `a`. Near all contacts up to `T`, in charts of small regions:
* if the arc is ahead and the field has the boundary values of one force `v > -2`, then `c` is read after `t'`;
* if `c` lands at `t'` in some chart, then `c` is read after every later landing `τ` (and at `τ = t'`). -/
def PairLand (𝒩 : Set Nest) (k : ℝ) {U : Window} (h : Fld U) (a c : Passage) : Prop :=
  ∀ D₀ ∈ regions, Bornology.IsBounded D₀ → closure D₀ ⊆ points U → ∀ s₀ s₁ t₀ t₁ : ℚ, Frm D₀ a c s₀ s₁ t₀ t₁ →
    ∀ T ∈ Ioo (t₀ : ℝ) t₁, a.pos s₁ ∉ c.pos '' Icc t₀ T → ∀ s' ∈ Ioo (s₀ : ℝ) s₁, ∀ t' ∈ Ioc (t₀ : ℝ) T,
      a.pos s' = c.pos t' → (∀ v ∈ Ioo (t₀ : ℝ) t', c.pos v ∉ a.pos '' Icc s₀ s₁) →
      ∃ B : Set ℂ, IsOpen B ∧ a.pos '' Icc s₀ s₁ ∩ c.pos '' Icc t₀ T ⊆ B ∧
        (∀ D ∈ regions, D ⊆ B → ∀ N ∈ 𝒩, ∀ (i : ℚ × ℚ) (e : Side) (χ : ℂ → ℂ) (α : ℂ → ℝ),
          Ahead D (a.pos '' Ioc s₀ s₁ ∪ c.pos '' Ioc t₀ t') (ratC i) N e c.pos t' χ a.pos s' → Lift H χ α →
          Banked k N e χ α h → ∃ τ' ∈ Ioo t' t₁, LandRead k N e χ α h c.pos t' τ') ∧
        ((∃ D' ∈ regions, D' ⊆ B ∧ ∃ N' ∈ 𝒩, ∃ (i' : ℚ × ℚ) (e' : Side) (χ' : ℂ → ℂ),
            Lands D' (a.pos '' Ioc s₀ s₁ ∪ c.pos '' Ioc t₀ t') (ratC i') N' e' c.pos t' χ') →
          ∀ D ∈ regions, D ⊆ B → ∀ N ∈ 𝒩, ∀ (i : ℚ × ℚ) (e : Side), ∀ τ ∈ Icc t' T, c.pos τ ∈ a.pos '' Icc s₀ s₁ →
            (∃ r ∈ Ico (t₀ : ℝ) τ, ∀ v ∈ Ioo r τ, c.pos v ∉ a.pos '' Icc s₀ s₁) → ∀ (χ : ℂ → ℂ) (α : ℂ → ℝ),
            Lands D (a.pos '' Ioc s₀ s₁ ∪ c.pos '' Ioc t₀ τ) (ratC i) N e c.pos τ χ → Lift H χ α →
              ∃ τ' ∈ Ioo τ t₁, LandRead k N e χ α h c.pos τ τ')

/-- **The landing of ordinary rays**, almost surely, for all pairs and countably many nests. -/
def OrdLand (k : ℝ) : Prop :=
  ∀ 𝒩 : Set Nest, 𝒩.Countable → (∀ N ∈ 𝒩, N.valid) →
  ∀ {Ω : Type} [MeasurableSpace Ω] (U : Window) (m : ℂ → ℝ) (P : Measure Ω) (z : Fin 2 → ℂ) (θ : Fin 2 → ℝ)
    (h : Ω → Fld U) (γ : Ω → Fin 2 → Ray), N27_3K1.Dom U m → OrdinaryFamily (.proper U m) k P z θ h γ →
    ∀ᵐ x ∂P, PairLand 𝒩 k (h x) (Passage.ray U (z 0) (γ x 0) k (θ 0)) (Passage.ray U (z 1) (γ x 1) k (θ 1))

end IGBlueprint.Lib.N28_2FinPer
