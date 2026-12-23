import IGBlueprint.Lib.N14_1FinTrcRedB

/-!
# Node 11.4 for models without returns: the parts of the strokes of the backward comparison

The left curve is read in the picture of the lower window, `X = cen n .bottom x`. One stroke: `u`, up to the first hit of the
line `w` of the lower box; then `m`, up to the first hit of the line `v` of the upper box (`topV`); then the rest, read in the
upright picture of the upper window (`tailR`).

* `lowD w n y`: the chord of the left curve given the right curve `y`, in the lower picture; `upD`: a change to the upper one.
* `boxB`, `boxU`: the two box data. The outer tubes are the regions `lextS` of the exterior parts.
* `RecOK`: the conditions of the test `Short` on the record `(s, m)`.
* Parts for both comparisons: **`GateL`** (gates across a strip between two varying rails, one `δ`), **`MarkP`** (the chord
  after the first hits of two sets).
* Parts for the backward comparison: **`DictP`** (the test in terms of the stroke), **`DepP`** (departure and its room),
  **`MidP`** (middle), **`ArrP`** (arrival and its room).

In every part the numbers `δ`, `B`, `H`, `N` may be replaced by weaker ones, so the parts can be proved separately.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.N14_1FinTrc
open IGBlueprint IGBlueprint.Lib.N14_1FinTst
open IGBlueprint.Lib.N11_1Wid (Comparison.valid' Gate.clear')
open IGBlueprint.Lib.N11_3Wid (departure' arrival')

/-! ### A gate across a strip -/

/-- The closed strip in the coordinates of a gate: two ends `re = -1`, `re = 1`, and the heights from `0` to `3`. -/
def pan : Set ℂ := {z | |z.re| ≤ 1 ∧ z.im ∈ Icc 0 3}

/-- A rail: a simple curve from the end `re = -1` to the end `re = 1` between the heights `lo` and `hi`. -/
structure Rail (b : ℂ → Sph) (lo hi : ℝ) (s : Curve) : Prop where
  simple : s.Simple
  start : s.start ∈ b '' {z | z.re = -1 ∧ z.im ∈ Icc lo hi}
  finish : s.finish ∈ b '' {z | z.re = 1 ∧ z.im ∈ Icc lo hi}
  inside : s.openTrace ⊆ b '' {z | |z.re| < 1 ∧ z.im ∈ Icc lo hi}

/-- The region between two rails. -/
def between (b : ℂ → Sph) (s₀ s₁ : Curve) : Region :=
  connectedComponentIn (b '' {z | |z.re| < 1 ∧ z.im ∈ Ioo 0 3} \ (s₀.trace ∪ s₁.trace)) (b ⟨0, 3 / 2⟩)

/-- The lobe at the end `re = ε` (`ε = 1` or `ε = -1`): the part of the region between the rails which can be reached from that
end without passing the height line `re = ε / 2`. Other pieces of the path may enter the strip there. -/
def lobe (b : ℂ → Sph) (s₀ s₁ : Curve) (ε : ℝ) : Region :=
  {p | ∃ C : Set Sph, IsPreconnected C ∧ C ⊆ between b s₀ s₁ ∩ b '' {z ∈ pan | 1 / 2 < ε * z.re} ∧ p ∈ C ∧
    (closure C ∩ (b '' {z ∈ pan | z.re = ε} \ (s₀.trace ∪ s₁.trace))).Nonempty}

/-- Between the two lobes the strip between the rails is in the domain of `d`; the rails are on its boundary; the
distinguished points are not strictly between the two ends. -/
structure Beside (d : ChordData) (b : ℂ → Sph) (s₀ s₁ : Curve) : Prop where
  good : d.good
  sub : between b s₀ s₁ \ (lobe b s₀ s₁ 1 ∪ lobe b s₀ s₁ (-1)) ⊆ d.region
  off : Disjoint (s₀.trace ∪ s₁.trace) d.region
  plain : ∀ p ∈ b '' {z ∈ pan | |z.re| < 1}, p ≠ d.launch ∧ p ≠ d.goal ∧ ∀ x ∈ d.w.marks, p ≠ d.f (realPt x)

/-- **Gate lemma.** Between two rails there is a conformal rectangle `pl`, the same for all domains which contain the strip
between the rails and between the lobes, with one `δ` for all rails. It avoids the lobes and separates the two ends; the side
`re < 0` of the rectangle is on the side of the end `re = -1`. -/
def GateL : Prop := ∀ b : ℂ → Sph, ContinuousOn b pan → InjOn b pan → b '' pan ⊆ closure half → pt 0 ∉ b '' pan →
  pole ∉ b '' pan → ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ s₀ s₁ : Curve, Rail b 0 1 s₀ → Rail b 2 3 s₁ → ∃ pl : ℂ → Sph,
    pl '' rect ⊆ between b s₀ s₁ ∧ pl '' withRails ⊆ closure (between b s₀ s₁) ∩ b '' {z ∈ pan | |z.re| < 1} ∧
    (∀ ε, ε = 1 ∨ ε = -1 → Disjoint (pl '' withRails) (lobe b s₀ s₁ ε)) ∧
    (∀ C : Set Sph, IsPreconnected C → C ⊆ closure (between b s₀ s₁) → (C ∩ b '' {z ∈ pan | z.re = -1}).Nonempty →
      (C ∩ b '' {z ∈ pan | z.re = 1}).Nonempty → (C ∩ pl '' transverse).Nonempty) ∧
    (∀ z ∈ rect, z.re < 0 → ∃ C : Set Sph, IsPreconnected C ∧ C ⊆ closure (between b s₀ s₁) \ pl '' transverse ∧
      pl z ∈ C ∧ (C ∩ b '' {z ∈ pan | z.re = -1}).Nonempty) ∧
    ∀ d : ChordData, Beside d b s₀ s₁ → ∃ g : Gate, Gate.clear' g d δ₀ ∧ EqOn (d.f ∘ g) pl withRails

/-! ### The chord after the first hits of two sets -/

/-- The curves which meet `V`. -/
def hits (V : Set Sph) : Set Curve := {c | (c.trace ∩ V).Nonempty}

/-- `u` is the image of the slit of the stage `A` at the time `t`. -/
def SlitAt (d : ChordData) (u : Curve) (A : Stage) (t : ℝ≥0) : Prop := SlitMap A t ∧ (A.segment t).map d.f = u

/-- **The domain Markov property** at the first hit of `W` and at the next hit of `V`. -/
def MarkP (k : ℝ) : Prop := ∀ d : ChordData, d.good → d.w.legal → ∀ W V : Set Sph, IsClosed W → IsClosed V → Disjoint W V →
  d.launch ∉ W → d.goal ∉ W → d.goal ∉ V → ∃ (L₁ : Kernel Curve Curve) (L₂ : Kernel (Curve × Curve) Curve),
    IsFiniteKernel L₁ ∧ IsFiniteKernel L₂ ∧
    ((d.law k).restrict (hits W)).map (fun z => (z.through W, z.after (z.through W))) =
      ((d.law k).restrict (hits W)).map (fun z => z.through W) ⊗ₘ L₁ ∧
    ∀ᵐ u ∂((d.law k).restrict (hits W)).map (fun z => z.through W), ∃ A t, SlitAt d u A t ∧ L₁ u = (d.after A t).law k ∧
      ((L₁ u).restrict (hits V)).map (fun c => (c.through V, c.after (c.through V))) =
        ((L₁ u).restrict (hits V)).map (fun c => c.through V) ⊗ₘ L₂.comap (Prod.mk u) measurable_prodMk_left ∧
      ∀ᵐ m ∂((L₁ u).restrict (hits V)).map (fun c => c.through V), ∃ A' t', SlitAt (d.after A t) m A' t' ∧
        L₂ (u, m) = ((d.after A t).after A' t').law k

/-! ### The pieces of one stroke -/

/-- The chord of the left curve given `y`, in the picture of the lower window. -/
def lowD (w : Word) (n : ℕ) (y : Curve) : ChordData :=
  ⟨sw .left w (betweenChart (alongRay .left) y), dilation (Real.exp (-lev n .bottom)) ∘ betweenChart (alongRay .left) y⟩

/-- From the picture of the lower window to the upright picture of the upper one. -/
def upD (n : ℕ) (d : ChordData) : ChordData := ⟨d.w, dilation (Real.exp (-(2 * n))) ∘ d.f⟩

/-- The line `v` of the upper box in the picture of the lower window. -/
def topV (n : ℕ) (E : EndBox) : Set Sph := {p | antiExchange (dilation (Real.exp (-(2 * n))) p) ∈ E.v}

/-- The rest after the first hit of `V`, in the upright picture of the upper window. -/
def tailR (n : ℕ) (V : Set Sph) (c : Curve) : Curve := moveHeight (2 * n) (c.after (c.through V))

/-- The data of the lower box: the exterior part goes to the origin in the region `lextS`. -/
def boxB (a σ : ℝ) (Γ : Curve) (E : EndBox) (K : Set Curve) (sm : Tube) (fx : ChordData) : BoxData :=
  ⟨E, .bottom, ⟨1, fun _ => lextS σ a Γ E⟩, sm, K, fx⟩

/-- The data of the upper box, upright. -/
def boxU (a σ : ℝ) (Γ : Curve) (E : EndBox) (sm : Tube) (fx : ChordData) : BoxData :=
  ⟨⟨antiExchange ∘ E.F⟩, .top, ⟨1, fun _ => antiExchange ⁻¹' lextS σ a Γ E⟩, sm, ∅, fx⟩

/-- The observed parts up to the first hit of `w` of the lower box. -/
def Frt (a σ : ℝ) (Γ : Curve) (E : EndBox) (K : Set Curve) (u : Curve) : Prop :=
  (boxB a σ Γ E K default default).front u

/-- **The conditions of `Short` on the record**: the crossing `s` of the lower box and the part `m` up to the line `v` of the
upper box, in the picture of the lower window. The last four are read in the picture of the upper window. -/
structure RecOK (a σ : ℝ) (γ : End → Curve) (G : End → EndBox) (n : ℕ) (s m : Curve) : Prop where
  first : m.through (topV n (G .top)) = m
  finish : m.finish ∈ topV n (G .top)
  inn : Disjoint m.trace ((G .bottom).F '' {z ∈ EndBox.frame | z.re ≤ 3 / 2 ∧ |z.im| ≤ 2})
  off : Disjoint m.trace (G .bottom).v
  near : m.trace ⊆ lrec σ a (turn .bottom (γ .bottom)) (G .bottom)
  mid' : ((G .top).crossing (cen n .top (unc n .bottom (s.join m)))).trace ⊆
    (G .top).F '' {z ∈ EndBox.frame | |z.im| ≤ 1 / 2 ∧ z.re ∈ Icc 0 2}
  inn' : (G .top).center ((G .top).fromW (cen n .top (unc n .bottom (s.join m))))
  off' : Disjoint ((G .top).fromW (cen n .top (unc n .bottom (s.join m)))).trace (G .top).v
  near' : ((G .top).fromW (cen n .top (unc n .bottom (s.join m)))).trace ⊆ lrec σ a (turn .top (γ .top)) (G .top)

/-- The force at the departure: the force of the word at the origin. -/
def rB (w : Word) (s : Side) : ℝ := s.select (w.cum .left 0) 0
/-- The force at the arrival: the total force of the left side. -/
def rT (w : Word) (s : Side) : ℝ := s.select (w.total .left) 0

/-! ### The parts of the backward comparison -/

/-- For all models with their boxes and all small `σ`. -/
def AtS (P : ℝ → ℝ → (End → Curve) → (End → EndBox) → ℝ → Prop) : Prop :=
  ∀ a, 1 ≤ a → ∀ θ, 0 < θ → θ < Real.pi / 8 → ∀ γ : End → Curve, (∀ e, ModelIn a θ (γ e)) →
    ∀ G : End → EndBox, (∀ e, Fits a θ (G e) (turn e (γ e))) → ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ σ, 0 < σ → σ ≤ σ₀ → P a θ γ G σ

/-- For all numbers which are weak enough. -/
def ForWeak (P : ℝ → ℝ → ℝ → ℕ → Prop) : Prop := ∃ (δ₀ B₀ H₀ : ℝ) (N₀ : ℕ), 0 < δ₀ ∧
  ∀ δ B H N, 0 < δ → δ ≤ δ₀ → B₀ ≤ B → H₀ ≤ H → N₀ ≤ N → P δ B H N

/-- **Dictionary**: for a simple chord the test and the family `K` of crossings are conditions on the pieces of the stroke, and
the record is read from the crossing and the middle piece. -/
def DictP : Prop := AtS fun a _ γ G σ => ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ K : Set Curve, (∀ c ∈ K, Crs (G .bottom) c) →
  ∀ x : Curve, halfChord x → x.Simple →
    let X := cen n .bottom x
    let u := (G .bottom).toW X
    let c := (G .bottom).fromW X
    let V := topV n (G .top)
    (x ∈ Short a σ γ G n ∧ (G .bottom).crossing X ∈ K ↔ Frt a σ (turn .bottom (γ .bottom)) (G .bottom) K u ∧ c ∈ hits V ∧
      RecOK a σ γ G n ((G .bottom).crossing X) (c.through V) ∧ (tailR n V c).finish = pole ∧
      (tailR n V c).trace ⊆ antiExchange ⁻¹' lextS σ a (turn .top (γ .top)) (G .top)) ∧
    (x ∈ Short a σ γ G n → reading n G x = unc n .bottom (((G .bottom).crossing X).join (c.through V)))

/-- **Departure**, with room for the exterior part after every crossing. -/
def DepP (w : Word) : Prop := AtS fun a θ γ G σ => ∃ (sm : Tube) (fx : ChordData), fx.launch ∉ (G .bottom).w ∧ ∃ n₀ : ℕ,
  ForWeak fun δ B H N => ∀ K : Set Curve, compactCurves K → (∀ c ∈ K, Crs (G .bottom) c) →
    let F := boxB a σ (turn .bottom (γ .bottom)) (G .bottom) K sm fx
    F.valid N H ∧ ∀ n, n₀ ≤ n → ∀ y ∈ RightT a θ n, Rgt y →
      ∃ C : Comparison 1, departure' F C (rB w) N B δ H ∧ C.before.d = lowD w n y ∧ ∀ s ∈ K, F.openRoute C (rB w) δ s

/-- **Middle**: the chord after `u`, up to the upper box, against a completed domain. The law `R` of the middle piece in the
completed domain depends on the crossing and the record `ρ` of the right curve only. -/
def MidP (k : ℝ) (w : Word) : Prop := AtS fun a θ γ G σ => ∃ (m n₀ : ℕ), ForWeak fun δ B _ N => ∀ n, n₀ ≤ n →
  ∀ K : Set Curve, compactCurves K → (∀ c ∈ K, Crs (G .bottom) c) → ∀ ρ : Curve, ∃ R : Kernel Curve Curve, IsFiniteKernel R ∧
    ∀ y ∈ RightT a θ n, Rgt y → recR θ n y = ρ → ∀ u, Frt a σ (turn .bottom (γ .bottom)) (G .bottom) K u →
      ∀ A t, SlitAt (lowD w n y) u A t → ∃ (C : Comparison m) (ph : Curve → Curve), Comparison.valid' C N B δ ∧ Measurable ph ∧
        (C.law k false).map ph = (((((lowD w n y).after A t).law k).restrict (hits (topV n (G .top)))).map
          fun c => c.through (topV n (G .top))).restrict {m | RecOK a σ γ G n ((G .bottom).crossing u) m} ∧
        (C.law k true).map ph = R ((G .bottom).crossing u)

/-- **Arrival** at the upper end, with room for the rest. -/
def ArrP (w : Word) : Prop := AtS fun a θ γ G σ => ∃ (sm : Tube) (fx : ChordData) (n₀ : ℕ), ForWeak fun δ B H N =>
  let F := boxU a σ (turn .top (γ .top)) (G .top) sm fx
  F.valid N H ∧ ∀ n, n₀ ≤ n → ∀ y ∈ RightT a θ n, Rgt y →
    ∀ u, Frt a σ (turn .bottom (γ .bottom)) (G .bottom) {c | Crs (G .bottom) c} u → ∀ A t, SlitAt (lowD w n y) u A t →
      ∀ m, RecOK a σ γ G n ((G .bottom).crossing u) m → ∀ A' t', SlitAt ((lowD w n y).after A t) m A' t' →
        ∃ C : Comparison 2, arrival' F C (rT w) N B δ H ∧ C.before.d = upD n (((lowD w n y).after A t).after A' t') ∧
          F.outer.room C.alt.d (rT w) δ

end IGBlueprint.Lib.N14_1FinTrc
