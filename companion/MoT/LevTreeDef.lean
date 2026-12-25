import MoT.LevBasic

/-! # Definitions and lemmas for `LevTree` -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.Lev

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-! ## Coordinates -/

/-- `inf_{[s,t]} x` ("the infimum convention always includes limits from within the interval": automatic for an infimum of values). -/
def infOn (x : ℝ≥0 → ℝ) (s t : ℝ≥0) : ℝ := sInf (x '' Icc s t)

/-- The line coordinate `b_x(t) = - inf_{[0,t]} x`. -/
def lineCoord (x : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ := -infOn x 0 t

/-- `τ_y = inf {t : x_t < -y}`: the last contour time at the position `y ≥ 0` of the line. -/
def lineTime (x : ℝ≥0 → ℝ) (y : ℝ) : ℝ≥0 := sInf {t | x t < -y}

/-- The jump times: the circles of the looptree. The circle of `r` has length `jump x r`. -/
def jumps (x : ℝ≥0 → ℝ) : Set ℝ≥0 := {r | 0 < jump x r}

/-- The remaining height `H_r(t) = (inf_{[r,t]} x - x_{r-})⁺` for `t ≥ r`, and `0` for `t < r`: formula (stableproj). -/
def height (x : ℝ≥0 → ℝ) (r t : ℝ≥0) : ℝ := if t < r then 0 else max (infOn x r t - Function.leftLim x r) 0

/-- `τ_r(h) = inf {t ≥ r : x_t < x_{r-} + h}`: the contour time at height `h` of the circle of `r`. -/
def circleTime (x : ℝ≥0 → ℝ) (r : ℝ≥0) (h : ℝ) : ℝ≥0 := sInf {t | r ≤ t ∧ x t < Function.leftLim x r + h}

/-- Distance on the circle of length `l`: `min(|u-v|, l - |u-v|)`. -/
def circDist (l u v : ℝ) : ℝ := min |u - v| (l - |u - v|)

/-- Formula (dloop): `d_x(s,t) = |b(s) - b(t)| + ∑_r d_{l_r}(H_r(s), H_r(t))`. -/
def loopDist (x : ℝ≥0 → ℝ) (s t : ℝ≥0) : ℝ :=
  |lineCoord x s - lineCoord x t| + ∑' r : jumps x, circDist (jump x r) (height x r s) (height x r t)

/-! ## The space -/

/-- `d_x` is a pseudometric. -/
structure IsLoopDist (d : ℝ≥0 → ℝ≥0 → ℝ) : Prop where
  self : ∀ s, d s s = 0
  symm : ∀ s t, d s t = d t s
  tri : ∀ s t u, d s u ≤ d s t + d t u

theorem IsLoopDist.nonneg {d : ℝ≥0 → ℝ≥0 → ℝ} (h : IsLoopDist d) (s t : ℝ≥0) : 0 ≤ d s t := by
  have := h.tri s t s
  rw [h.self, h.symm t s] at this
  linarith

/-- The time axis with the pseudometric of the looptree (all distances zero if `d_x` is not a pseudometric). -/
def LoopTime (_x : ℝ≥0 → ℝ) : Type := ℝ≥0

instance (x : ℝ≥0 → ℝ) : PseudoMetricSpace (LoopTime x) where
  dist s t := if IsLoopDist (loopDist x) then loopDist x s t else 0
  dist_self s := by
    split_ifs with h
    · exact h.self s
    · rfl
  dist_comm s t := by
    split_ifs with h
    · exact h.symm s t
    · rfl
  dist_triangle s t u := by
    split_ifs with h
    · exact h.tri s t u
    · simp

/-- The looptree of `x` with its line: the quotient of the time axis by distance zero. A metric space. -/
abbrev Looptree (x : ℝ≥0 → ℝ) : Type := SeparationQuotient (LoopTime x)

/-- The outer contour `q_x : [0,∞) → Looptree x`. -/
def contour (x : ℝ≥0 → ℝ) (t : ℝ≥0) : Looptree x := SeparationQuotient.mk (X := LoopTime x) t

/-- The position `y ≥ 0` of the line in the looptree. The root is the position `0`. -/
def linePt (x : ℝ≥0 → ℝ) (y : ℝ) : Looptree x := contour x (lineTime x y)

/-- The point at height `h ∈ [0, l_r]` of the circle of `r`; the heights `0` and `l_r` are its root. -/
def circlePt (x : ℝ≥0 → ℝ) (r : ℝ≥0) (h : ℝ) : Looptree x := contour x (circleTime x r h)

/-- Any two points are joined by an isometric image of an interval. -/
def IsGeodesic (M : Type*) [MetricSpace M] : Prop :=
  ∀ a b : M, ∃ γ : ℝ → M, γ 0 = a ∧ γ (dist a b) = b ∧ ∀ s ∈ Icc 0 (dist a b), ∀ t ∈ Icc 0 (dist a b), dist (γ s) (γ t) = |s - t|

/-! ## Lemma 27.1 -/

/-- The conclusion of Lemma 27.1 for one path, without the geodesics (which no later number of the text uses). -/
structure IsLooptreeCore (x : ℝ≥0 → ℝ) : Prop where
  /-- (vertical): `x_t - inf_{[0,t]} x = ∑_r H_r(t)` -/
  vertical : ∀ t, HasSum (fun r : jumps x => height x r t) (x t - infOn x 0 t)
  /-- (dloop) is a finite continuous pseudometric -/
  finite : ∀ s t, Summable fun r : jumps x => circDist (jump x r) (height x r s) (height x r t)
  pseudo : IsLoopDist (loopDist x)
  cont : Continuous fun q : ℝ≥0 × ℝ≥0 => loopDist x q.1 q.2
  /-- (zeroX): distance zero iff `x_{s-} = x_{t-} = inf_{[s,t]} x` -/
  zero : ∀ s t, s < t →
    (loopDist x s t = 0 ↔ Function.leftLim x s = Function.leftLim x t ∧ Function.leftLim x t = infOn x s t)
  proper : ProperSpace (Looptree x)
  contour_cont : Continuous (contour x)
  contour_proper : Tendsto (contour x) (cocompact ℝ≥0) (cocompact (Looptree x))
  /-- the passage times exist and are exact -/
  line_passage : ∀ y, 0 ≤ y → {t | x t < -y}.Nonempty ∧ x (lineTime x y) = -y
  /-- the line is isometrically embedded -/
  line_isom : ∀ y y', 0 ≤ y → 0 ≤ y' → dist (linePt x y) (linePt x y') = |y - y'|
  circle_passage : ∀ r ∈ jumps x, ∀ h ∈ Icc 0 (jump x r),
    {t | r ≤ t ∧ x t < Function.leftLim x r + h}.Nonempty ∧ x (circleTime x r h) = Function.leftLim x r + h
  /-- the circles are isometrically embedded -/
  circle_isom : ∀ r ∈ jumps x, ∀ h ∈ Icc 0 (jump x r), ∀ h' ∈ Icc 0 (jump x r),
    dist (circlePt x r h) (circlePt x r h') = circDist (jump x r) h h'

/-- The conclusion of Lemma 27.1 for one path. -/
structure IsLooptreePath (x : ℝ≥0 → ℝ) : Prop extends IsLooptreeCore x where
  geodesic : IsGeodesic (Looptree x)

variable {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ} {X : ℝ≥0 → Ω → ℝ}

/-! ## Lemma 27.2 -/

/-- The equivalence relation of the compactified contour on `[0,∞]`: equal points of the looptree; `∞` alone. -/
def contourRel (x : ℝ≥0 → ℝ) : Setoid (OnePoint ℝ≥0) := Setoid.ker (OnePoint.map (contour x))

/-! ## Lemma 27.5: the stable part -/

/-- The enumeration without chronological order: `i = (m,k)` is the jump with line coordinate in `[m,m+1)` which has exactly `k`
larger jumps in this band. -/
def bandJump (x : ℝ≥0 → ℝ) (i : ℕ × ℕ) : ℝ≥0 :=
  let band : Set ℝ≥0 := {r | r ∈ jumps x ∧ (i.1 : ℝ) ≤ lineCoord x r ∧ lineCoord x r < i.1 + 1}
  sInf {r | r ∈ band ∧ {r' | r' ∈ band ∧ jump x r < jump x r'}.Finite ∧ {r' | r' ∈ band ∧ jump x r < jump x r'}.ncard = i.2}

/-- Representative in `[0,l)` of a height `u ∈ [0,l]` modulo `l`. -/
def modLen (l u : ℝ) : ℝ := if u < l then u else 0

/-- `M_{ij} = H_{r_i}(r_j)` modulo `l_{r_i}`: the position of the root of the circle `j` as seen on the circle `i`. -/
def rootPos (x : ℝ≥0 → ℝ) (i j : ℕ × ℕ) : ℝ :=
  modLen (jump x (bandJump x i)) (height x (bandJump x i) (bandJump x j))

/-- The negative of `M_{ij}` modulo `l_{r_i}`. -/
def rootNeg (x : ℝ≥0 → ℝ) (i j : ℕ × ℕ) : ℝ := modLen (jump x (bandJump x i)) (jump x (bandJump x i) - rootPos x i j)

end MoT.Lev
