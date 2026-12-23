import IGBlueprint.Lib.N27_3FinReaderB
import IGBlueprint.Lib.N27_3FinRefl
import IGBlueprint.Lib.N27_3FinBkB
import IGBlueprint.Lib.N27_3FinTipP
import IGBlueprint.Lib.N27_5FinLocal
import IGBlueprint.Lib.N27_5FinTail
import IGBlueprint.Lib.N27_5FinRegion

/-!
# Node 27.3: the vocabulary of the pieces

Records of two stopped rays in one field (`Rcd`, `hul`, `tipOf`, `bank`, `ownMean`, `rest`), charts at the
tips (`Anchored`, `Ported`), the reference gate (`gateOf`), two cut passages (`Frm`, the structure `Frame`
of node 27.5 without the separation of the pasts), and the statements which the pieces exchange:
`JointLaw`, `LateGap`, `FirstRule`, `Persist`. This file is not changed any more.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_3Fin

open IGBlueprint
open IGBlueprint.Lib.N24_3Fin (F E)
open IGBlueprint.Lib.N27_1Fin (FlatAt)

/-! ### Records of stopped rays -/

/-- A stopping time with the past of a ray at this time. -/
abbrev Rcd := ℝ × PlaneRay

/-- The record of a ray at the time `T`. -/
def rcdAt (T : PlaneRay → ℝ) (e : PlaneRay) : Rcd := (T e, e.absolute (T e))

/-- The recorded past in the plane, for a ray started from `z` (with the starting point). -/
def hul (z : ℂ) (r : Rcd) : Set ℂ := (fun w => w + z) '' r.2.trace r.1

/-- The tip of the recorded past. -/
def tipOf (z : ℂ) (r : Rcd) : ℂ := r.2.η r.1 + z

/-- The half-disc chart at the tip: the origin is the prime end of the tip. -/
def bank (z : ℂ) (r : Rcd) (u : ℂ) : ℂ := F (r.2.trace r.1) (E (u - (r.2.U r.1 : ℂ))) + z

/-- The mean of the field off the past of one ray of angle `θ` alone. -/
def ownMean (k θ : ℝ) (z : ℂ) (r : Rcd) (w : ℂ) : ℝ :=
  r.2.extMean (.flow k 0 0) r.1 (w - z) - θ * chi k

/-- The part of the window which the two pasts leave open. -/
def rest (U : Window) (z : Fin 2 → ℂ) (r : Fin 2 → Rcd) : Window :=
  win (points U \ (hul (z 0) (r 0) ∪ hul (z 1) (r 1)))

/-- The component of `q` in the part of `D` which the two pasts leave open. -/
def chamber (D : Set ℂ) (z : Fin 2 → ℂ) (r : Fin 2 → Rcd) (q : ℂ) : Set ℂ :=
  connectedComponentIn (D \ (hul (z 0) (r 0) ∪ hul (z 1) (r 1))) q

/-- Near the real point `x` the chart `Φ` is the half-disc chart at the tip, up to a flat change of
coordinates. -/
def Anchored (Φ : ℂ → ℂ) (z : ℂ) (r : Rcd) (x : ℝ) : Prop :=
  ∃ (κ : ℂ → ℂ) (δ : ℝ), 0 < δ ∧ FlatAt κ x δ ∧ κ x = 0 ∧ EqOn Φ (bank z r ∘ κ) (H ∩ ball (x : ℂ) δ)

/-- Both tips open into the chamber of `q`. -/
structure Ported (D : Set ℂ) (z : Fin 2 → ℂ) (r : Fin 2 → Rcd) (q : ℂ) : Prop where
  geo : ∀ i, (r i).2.geometricTo (r i).1
  mem : ∀ i, tipOf (z i) (r i) ∈ D
  off : ∀ i, tipOf (z i) (r i) ∉ hul (z i.rev) (r i.rev)
  reach : ∀ i, (hul (z i) (r i) \ D).Nonempty
  port : ∀ i, ∃ δ > 0, MapsTo (bank (z i) (r i)) (H ∩ ball 0 δ) (chamber D z r q)

/-! ### The reference gate -/

/-- The boundary heights of a flow line from `x` with offset `c`: `-λ + c` on the left, `λ + c` on the right. -/
def heights (k c x : ℝ) (u : ℂ) : ℝ := c + lam k - 2 * lam k / π * (u - (x : ℂ)).arg

/-- The gate pair with roots `x`, `y` and angles `α`, `β`, with the heights of the nearer root. -/
def gateOf (k x y α β : ℝ) : GatePair :=
  ⟨⟨fun u => if 0 < (u - (x + y) / 2) * (y - x) then (if u < y then -lam k else lam k) - β * chi k
      else (if u < x then -lam k else lam k) - α * chi k, {x, (x + y) / 2, y}⟩, x, y, α, β⟩

theorem gateOf_valid {k x y α β : ℝ} (hxy : x ≠ y) : (gateOf k x y α β).valid k := by
  have key : ∀ x y : ℝ, x ≠ y → ∃ r > 0, ∀ u ∈ Ioo (-r) r, (x + u - (x + y) / 2) * (y - x) < 0 := by
    intro x y hxy
    have h0 : 0 < (y - x) ^ 2 := by have : y - x ≠ 0 := sub_ne_zero.2 hxy.symm; positivity
    have h1 : ∀ᶠ u : ℝ in 𝓝 0, (x + u - (x + y) / 2) * (y - x) < 0 := by
      refine ContinuousAt.eventually_lt (by fun_prop) continuousAt_const ?_
      nlinarith
    obtain ⟨r, hr, h2⟩ := Metric.eventually_nhds_iff.1 h1
    refine ⟨r, hr, fun u hu => h2 ?_⟩
    rw [Real.dist_eq, sub_zero, abs_lt]; exact hu
  refine ⟨?_, hxy, ?_, ?_⟩
  · intro u hu
    simp only [gateOf, Finset.mem_insert, Finset.mem_singleton, not_or] at hu
    obtain ⟨h1, h2, h3⟩ := hu
    have hyx : y - x ≠ 0 := sub_ne_zero.2 hxy.symm
    have e1 : ∀ᶠ v in 𝓝 u, (v < x ↔ u < x) := by
      rcases lt_or_gt_of_ne h1 with h | h
      · filter_upwards [gt_mem_nhds h] with v hv using ⟨fun _ => h, fun _ => hv⟩
      · filter_upwards [lt_mem_nhds h] with v hv using ⟨fun h' => absurd h' hv.not_gt, fun h' => absurd h' h.not_gt⟩
    have e3 : ∀ᶠ v in 𝓝 u, (v < y ↔ u < y) := by
      rcases lt_or_gt_of_ne h3 with h | h
      · filter_upwards [gt_mem_nhds h] with v hv using ⟨fun _ => h, fun _ => hv⟩
      · filter_upwards [lt_mem_nhds h] with v hv using ⟨fun h' => absurd h' hv.not_gt, fun h' => absurd h' h.not_gt⟩
    have e2 : ∀ᶠ v in 𝓝 u, (0 < (v - (x + y) / 2) * (y - x) ↔ 0 < (u - (x + y) / 2) * (y - x)) := by
      have hne : (u - (x + y) / 2) * (y - x) ≠ 0 := mul_ne_zero (sub_ne_zero.2 h2) hyx
      have hc : ContinuousAt (fun v : ℝ => (v - (x + y) / 2) * (y - x)) u := by fun_prop
      rcases lt_or_gt_of_ne hne with h | h
      · filter_upwards [hc.eventually (gt_mem_nhds h)] with v hv
        exact ⟨fun h' => absurd h' hv.not_gt, fun h' => absurd h' h.not_gt⟩
      · filter_upwards [hc.eventually (lt_mem_nhds h)] with v hv using ⟨fun _ => h, fun _ => hv⟩
    filter_upwards [e1, e2, e3] with v h4 h5 h6
    simp only [gateOf, h4, h5, h6]
  · obtain ⟨r, hr, h⟩ := key x y hxy
    refine ⟨r, hr, fun u hu _ => ?_⟩
    have h1 := h u hu
    simp only [gateOf, not_lt.2 h1.le, ite_false]
    congr 1
    simp only [add_lt_iff_neg_left]
  · obtain ⟨r, hr, h⟩ := key y x hxy.symm
    refine ⟨r, hr, fun u hu _ => ?_⟩
    have h1 := h u hu
    have h2 : 0 < (y + u - (x + y) / 2) * (y - x) := by nlinarith
    simp only [gateOf, h2, ite_true]
    congr 1
    simp only [add_lt_iff_neg_left]

/-! ### Two cut passages -/

/-- Two passages cut at `s₀` and `t₀` inside the region `D`. The pasts may meet. -/
structure Frm (D : Set ℂ) (a b : Passage) (s₀ s₁ t₀ t₁ : ℝ) : Prop where
  lt : s₀ < s₁
  lt' : t₀ < t₁
  mem : s₁ ∈ a.I
  mem' : t₁ ∈ b.I
  inj : InjOn a.pos (Icc s₀ s₁)
  inj' : InjOn b.pos (Icc t₀ t₁)
  sub : a.pos '' Icc s₀ s₁ ⊆ D
  sub' : b.pos '' Icc t₀ t₁ ⊆ D
  off : Disjoint (a.pos '' Ioc s₀ s₁) (a.earlier s₀)
  off' : Disjoint (b.pos '' Ioc t₀ t₁) (b.earlier t₀)
  cross : Disjoint (a.pos '' Icc s₀ s₁) (b.earlier t₀)
  cross' : Disjoint (b.pos '' Icc t₀ t₁) (a.earlier s₀)
  reach : (a.earlier s₀ \ D).Nonempty
  reach' : (b.earlier t₀ \ D).Nonempty
  meet : ∃ s ∈ Ioo s₀ s₁, ∃ t ∈ Ioo t₀ t₁, a.pos s = b.pos t

theorem frm_of_frame {D : Set ℂ} {a b : Passage} {s₀ s₁ t₀ t₁ : ℝ} (h : N27_5Fin.Frame D a b s₀ s₁ t₀ t₁) :
    Frm D a b s₀ s₁ t₀ t₁ :=
  ⟨h.lt, h.lt', h.mem, h.mem', h.inj, h.inj', h.sub, h.sub', h.off, h.off', h.cross, h.cross', h.reach,
    h.reach', h.meet⟩

/-! ### The statements exchanged by the pieces -/

/-- **The joint conditional law.** Two rays of one family in a proper window are stopped before the exits
from the windows with number `n`. Given the two records the field is a free field in the open rest, and its
mean has at the tip of each ray the boundary behaviour of the mean of this ray alone, if the other past does
not add anything near the tip. -/
def JointLaw (k : ℝ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (U : Window) (m : ℂ → ℝ) (P : Measure Ω) (z : Fin 2 → ℂ) (θ : Fin 2 → ℝ)
    (h : Ω → Fld U) (γ : Ω → Fin 2 → Ray), properData U m → OrdinaryFamily (.proper U m) k P z θ h γ →
    ∀ (n : ℕ) (T : Fin 2 → PlaneRay → ℝ),
      (∀ i, exitStop (exhauster (around U (z i)) n)
        (P.map fun x => (γ x i n, moveField (around U (z i)) (z i) (θ i * chi k) (h x))) (T i)) →
      let R : Ω → Fin 2 → Rcd := fun x i => rcdAt (T i) (γ x i n)
      ∃ K : (Fin 2 → Rcd) → Measure (Fld U), Given P R h K ∧ ∀ᵐ x ∂P, ∃ g : ℂ → ℝ,
        Harmonic (points (rest U z (R x))) g ∧
        (K (R x)).map (restrictField (rest U z (R x))) = gffLaw (rest U z (R x)) g ∧
        ∀ i, tipOf (z i) (R x i) ∉ closure (hul (z i.rev) (R x i.rev) \ hul (z i) (R x i)) →
          ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, t ∈ Ioo (-δ) δ → Tendsto (fun u => g (bank (z i) (R x i) u) -
            ownMean k (θ i) (z i) (R x i) (bank (z i) (R x i) u)) (𝓝[H] (t : ℂ)) (𝓝 0)

open InteractingSLE in
/-- **No arrival from the right with a gap of at least a half turn.** The line `η₂` starts on the left. -/
def LateGap (k : ℝ) : Prop :=
  ∀ {b : ℝ → ℝ} {J : Finset ℝ}, IsPiecewiseConstantBoundaryData b J → ∀ {x₁ x₂ θ₁ θ₂ : ℝ}, x₂ < x₁ →
    θ₂ + π ≤ θ₁ → ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → LQGMetric.DistOn upperHalfPlaneOpens}, IsGFFWithBoundaryData P h b J →
    ∀ {η₁ η₂ : Ω → ℝ≥0 → ℂ} {ζ₁ ζ₂ : Ω → ℝ≥0∞}, IsFlowLine k b J x₁ θ₁ P h η₁ ζ₁ →
      IsFlowLine k b J x₂ θ₂ P h η₂ ζ₂ →
    ∀ᵐ ω ∂P, ∀ s t : ℝ≥0, IsInteriorAvailableContact (η₁ ω) (ζ₁ ω) (η₂ ω) (ζ₂ ω) s t →
      (∃ T > t, ∀ s' < s, ∀ t' ≤ T, η₁ ω s' ≠ η₂ ω t') →
      ∀ (f : Flattening) (d : ℝ), PairLift univ f.F f.L → Straight f.F (realTime (η₂ ω)) t d →
        ¬ ∀ᶠ v in 𝓝[<] (s : ℝ), (f.F (realTime (η₁ ω) v)).im < 0

/-- **The rule at first contacts** for pairs of rays in the background `b`. -/
def FirstRule (k : ℝ) (b : Background) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (z : Fin 2 → ℂ) (θ : Fin 2 → ℝ) (h : Ω → Fld b.U)
    (γ : Ω → Fin 2 → Ray), OrdinaryFamily b k P z θ h γ →
    ∀ᵐ x ∂P, let a := fun i => Passage.ray b.U (z i) (γ x i) k (θ i)
      ∀ T s t, (a 0).firstAt (a 1) T s t → (a 0).rule (a 1) k s t

/-- **Persistence** for pairs of rays in the background `b`. -/
def Persist (k : ℝ) (b : Background) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (z : Fin 2 → ℂ) (θ : Fin 2 → ℝ) (h : Ω → Fld b.U)
    (γ : Ω → Fin 2 → Ray), OrdinaryFamily b k P z θ h γ →
    ∀ᵐ x ∂P, let a := fun i => Passage.ray b.U (z i) (γ x i) k (θ i)
      ∀ s t, (a 0).freshAt (a 1) s t → (a 0).matchedIn (a 1) k s t → (a 0).matchedOut (a 1) k s t

end IGBlueprint.Lib.N27_3Fin
