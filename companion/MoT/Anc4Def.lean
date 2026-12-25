import MoT.Anc11Def
import MoT.AncLen

/-!
# Words for the statements of Section 4: recentering of the radial process, sizes of a bead

The radial processes are those of `SrfRad`: `condPos v d` is `R^{v,d}`, `firstHit v d` the first-hit chart (4.1), `hat v c` the excursion with
maximum `0` at time `0`. The sizes are those of `Gauge` (Anc11Def): the length of a bank (`λ = γ/2`), the area (`λ = γ`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Anc

/-! ## Recentering -/

/-- A function as an element of the space of continuous paths on the line; junk: the zero path. -/
def toR (f : ℝ → ℝ) : C(ℝ, ℝ) := if h : Continuous f then ⟨f, h⟩ else 0

/-- The first and the last time at which a path on the line has the value `a`. -/
def firstTime (f : ℝ → ℝ) (a : ℝ) : ℝ := sInf {x | f x = a}
def lastTime (f : ℝ → ℝ) (a : ℝ) : ℝ := sSup {x | f x = a}

/-- The two charts of the text: strip (half-plane, variance rate `2`) and cylinder (plane, variance rate `1`), each with the kernel of its
lateral field. -/
inductive Lat : Window → (ℂ → ℂ → ℝ) → ℝ → Prop
  | strip : Lat hWin latH 2
  | cylinder : Lat ⊤ latC 1

/-- The radial path `f` and the lateral field `Y` seen from the section `x = T`, with `a` subtracted: `f(T + ·) - a`, `Y(e^T ·)`. -/
def seenFrom {U : Window} (f : ℝ → ℝ) (Y : Fld U) (T a : ℝ) : C(ℝ, ℝ) × Fld U :=
  (toR fun x => f (T + x) - a, S03F1.comp U (mulChart (Real.exp T)) Y)

/-- The last-zero chart, `d > 0` (text after (4.2)): "the forward process is `R^{v,d}` and the negative half, in decreasing time, is an
independent `P^{-d}` from zero". -/
def lastZero (v d : ℝ) (b : TwoSided) (x : ℝ) : ℝ :=
  if 0 ≤ x then condPos v d b.2.1 x.toNNReal else √v * b.1 (-x).toNNReal + d * x

/-- (4.6) `eq:excursion`: `X(-t) = r - R^{v,c}_t`, `X(t) = r + √v B_t - c t`: the excursion given `H ≥ r`, seen from its first hit of `r`. -/
def firstDown (v c r : ℝ) (b : TwoSided) (x : ℝ) : ℝ :=
  if 0 ≤ x then r + √v * b.1 x.toNNReal - c * x else r - condPos v c b.2.1 (-x).toNNReal

/-! ## Sizes of beads -/

/-- The whole length of a bank, or the whole area. -/
def Gauge.total (γ : ℝ) (g : Gauge) (h : HField) : ℝ≥0∞ :=
  match g with
  | .len s => bankTotal γ h s
  | .area => qArea γ h univ

/-- The law of the bead with maximum `0`. -/
def maxZero (γ c : ℝ) : Measure HField := (fieldSample hWin latH).map fun p => beadOf γ c 2 (p, 0)

/-- The sphere with maximum `0`. -/
def maxZeroC (γ c : ℝ) : Measure PlaneField := (fieldSample ⊤ latC).map fun p => beadOf γ c 1 (p, 0)

/-- The lifetime `T` of the Bessel clock (4.5), `dτ = (k v/4) e^{γX} dx` with `v = 2`, of the excursion with maximum `m`. -/
def lifetime (γ c : ℝ) (q : TwoSided × ℝ) : ℝ≥0∞ :=
  ∫⁻ x : ℝ, ENNReal.ofReal (γ ^ 2 * 2 / 4 * Real.exp (γ * (q.2 + hat 2 c q.1 x)))

/-- The sum of the sizes of the beads with label at most `v`. -/
def cumul (γ : ℝ) (g : Gauge) (v : ℝ≥0) (r : RawChain HField) : ℝ :=
  (∑' i, if (r i).isSome ∧ lab r i ≤ v then g.total γ (fieldAt r i) else 0).toReal

/-- The position at which the bead `i` ends. -/
def endLen (γ : ℝ) (r : RawChain HField) (s : Side) (i : ℕ) : ℝ≥0∞ := prefixLen γ r s i + bankTotal γ (fieldAt r i) s

/-- The points of the bank `[0,∞)` which lie in no open bead side: "We call them pinches." -/
def pinches (γ : ℝ) (r : RawChain HField) (s : Side) : Set ℝ :=
  {x | 0 ≤ x ∧ ∀ i, (r i).isSome → ENNReal.ofReal x ∉ Ioo (prefixLen γ r s i) (endLen γ r s i)}

/-! ## The table (4.4) of the weights, and the two ordinary laws -/

/-- (4.4) `eq:weights`, wedge: `d = Q - α` for `W = k + 2 - γα`. -/
theorem wedgeDrift_alpha {γ : ℝ} (hγ : γ ≠ 0) (α : ℝ) : wedgeDrift γ (γ ^ 2 + 2 - γ * α) = Q γ - α := by
  unfold wedgeDrift Q QuantumZipper.Qc; field_simp; ring

/-- (4.4), cone: `d = Q - α` for `W = k + 4 - 2γα`. -/
theorem coneDrift_alpha {γ : ℝ} (hγ : γ ≠ 0) (α : ℝ) : coneDrift γ (γ ^ 2 + 4 - 2 * γ * α) = Q γ - α := by
  unfold coneDrift Q QuantumZipper.Qc; field_simp; ring

/-- "In the ordinary disk of weight two and the ordinary sphere of weight `4 - k`, `c = Q - γ`." -/
theorem drift_disk {γ : ℝ} (hγ : γ ≠ 0) : wedgeDrift γ 2 = Q γ - γ ∧ coneDrift γ (4 - γ ^ 2) = Q γ - γ := by
  constructor
  · unfold wedgeDrift Q QuantumZipper.Qc; field_simp; ring
  · unfold coneDrift Q QuantumZipper.Qc; field_simp; ring

/-- "In the forest range `2 < k < 4` the disk intensity is `n_{k-2}`": here even with the same normalization, since the maximum has the
density `c e^{-cm} dm` in both. -/
theorem disk_eq_bead (γ : ℝ) : diskField γ 2 = beadMeasure γ (-wedgeDrift γ (γ ^ 2 - 2)) := by
  unfold diskField; congr 1; unfold wedgeDrift; ring

end MoT.Anc
