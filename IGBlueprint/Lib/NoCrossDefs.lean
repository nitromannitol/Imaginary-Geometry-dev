import IGBlueprint.Meetings
import IGBlueprint.PlaneGrowth

/-!
# No crossing after a contact: the definitions of the proof

Everything is read in the logarithmic plane. A strand is a curve `a : ℝ → ℂ` near one time `s > 0`. `S : ℝ → ℝ → ℝ`
is a lift of the argument of its short secants. A flattening `f` of the plane is used through the map `f.F ∘ exp`.
The deck transformation `deck m` moves a strand, but its secant lift `S` stays the same.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.NoCross

/-- `a` is continuous and injective near `s`, and `S` is a continuous lift of its secants there. -/
def Sec (a : ℝ → ℂ) (S : ℝ → ℝ → ℝ) (s : ℝ) : Prop :=
  ∃ w : ℝ, 0 < w ∧ ContinuousOn a (Icc (s - w) (s + w)) ∧ InjOn a (Icc (s - w) (s + w)) ∧
    ContinuousOn (fun p : ℝ × ℝ => S p.1 p.2) {p | s - w ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ s + w} ∧
    ∀ u v, s - w ≤ u → u < v → v ≤ s + w → ArgOf (S u v) (a v - a u)

/-- The turning of the flattening `f`, read in the logarithmic plane. -/
def Lam (f : Flattening) (z w : ℂ) : ℝ := f.L (Complex.exp z) (Complex.exp w) + expTurn z w

/-- `f` maps the strand `a` near the time `s` to the real line, increasing, and `a s` to zero. -/
def Str (f : Flattening) (a : ℝ → ℂ) (s : ℝ) : Prop :=
  PairLift univ f.F f.L ∧ f.F (Complex.exp (a s)) = 0 ∧
    ∃ N ∈ 𝓝 s, StrictMonoOn (fun u => (f.F (Complex.exp (a u))).re) N ∧
      ∀ u ∈ N, (f.F (Complex.exp (a u))).im = 0

/-- The height of the point `b u` over the straightened strand, on the side `e`. -/
def ht (f : Flattening) (e : Side) (b : ℝ → ℂ) (u : ℝ) : ℝ := -e.sign * (f.F (Complex.exp (b u))).im

/-- In the chart `f` the strand `b` arrives at time `t` from the side `e` at the strand `a` at time `s`, and
`D` is the difference of the two counts of full turns. -/
def ArrIn (f : Flattening) (a b : ℝ → ℂ) (Sa Sb : ℝ → ℝ → ℝ) (s t : ℝ) (e : Side) (D : ℤ) : Prop :=
  Str f a s ∧ (∀ᶠ u in 𝓝[<] t, 0 ≤ ht f e b u) ∧ (∃ᶠ u in 𝓝[<] t, 0 < ht f e b u) ∧
    ∃ m n : ℤ, D = n - m ∧
      (∀ᶠ u in 𝓝[>] s, Sa s u + Lam f (a s) (a u) = fullTurn * m) ∧
      ∀ᶠ u in 𝓝[<] t, Sb u t + Lam f (b u) (b t) =
        Flattening.halfArg e (-f.F (Complex.exp (b u))) + fullTurn * n

/-- The strand `b` arrives from the side `e`, with the integer `D`. -/
def Arr (a b : ℝ → ℂ) (Sa Sb : ℝ → ℝ → ℝ) (s t : ℝ) (e : Side) (D : ℤ) : Prop :=
  ∃ f : Flattening, ArrIn f a b Sa Sb s t e D

/-- The strand `b` comes from the side `e` and is on the other side at times arbitrarily close after `t`. -/
def Crs (a b : ℝ → ℂ) (s t : ℝ) (e : Side) : Prop :=
  ∃ f : Flattening, Str f a s ∧ (∃ᶠ u in 𝓝[<] t, 0 < ht f e b u) ∧ ∃ᶠ u in 𝓝[>] t, 0 < ht f e.opp b u

/-- The strand `b` stays on the closed side `e` before and after `t`. -/
def OnS (a b : ℝ → ℂ) (s t : ℝ) (e : Side) : Prop :=
  ∃ f : Flattening, Str f a s ∧ ∀ᶠ u in 𝓝 t, 0 ≤ ht f e b u

/-- Just before `t` the strand `b` runs on `a`, up to the point at the times `s`, `t`; `D` is the difference of
the secant lifts on this common arc. -/
def BefD (a b : ℝ → ℂ) (Sa Sb : ℝ → ℝ → ℝ) (s t : ℝ) (D : ℤ) : Prop :=
  ∃ (w : ℝ) (τ : ℝ → ℝ), 0 < w ∧ ContinuousOn τ (Icc (t - w) t) ∧ StrictMonoOn τ (Icc (t - w) t) ∧ τ t = s ∧
    (∀ u ∈ Icc (t - w) t, b u = a (τ u)) ∧ ∀ u ∈ Ico (t - w) t, Sb u t = Sa (τ u) s + fullTurn * D

/-- Just before `t` the strand `b` runs on `a`. -/
def Bef (a b : ℝ → ℂ) (s t : ℝ) : Prop :=
  ∃ (w : ℝ) (τ : ℝ → ℝ), 0 < w ∧ ContinuousOn τ (Icc (t - w) t) ∧ StrictMonoOn τ (Icc (t - w) t) ∧ τ t = s ∧
    ∀ u ∈ Icc (t - w) t, b u = a (τ u)

/-- Just after `t` the strand `b` runs on `a`. -/
def Aft (a b : ℝ → ℂ) (s t : ℝ) : Prop :=
  ∃ (w : ℝ) (τ : ℝ → ℝ), 0 < w ∧ ContinuousOn τ (Icc t (t + w)) ∧ StrictMonoOn τ (Icc t (t + w)) ∧ τ t = s ∧
    ∀ u ∈ Icc t (t + w), b u = a (τ u)

/-- No common arc of the two strands begins near the times `s`, `t`. -/
def Free (a b : ℝ → ℂ) (s t : ℝ) : Prop :=
  ∃ w : ℝ, 0 < w ∧ ∀ u v, |u - s| < w → |v - t| < w → ¬Aft a b u v

/-- The meeting rule at one meeting without a common arc before it. The height gap is `g + P D`. -/
structure MeetRule (P : ℝ) (a b : ℝ → ℂ) (Sa Sb : ℝ → ℝ → ℝ) (g s t : ℝ) : Prop where
  ex : ∃ e D, Arr a b Sa Sb s t e D
  low : ∀ e D, Arr a b Sa Sb s t e D → -(P / 2) < e.sign * (g + P * D)
  neg : ∀ e D, Arr a b Sa Sb s t e D → e.sign * (g + P * D) < 0 → Crs a b s t e
  zero : ∀ e D, Arr a b Sa Sb s t e D → e.sign * (g + P * D) = 0 → Aft a b s t
  pos : ∀ e D, Arr a b Sa Sb s t e D → 0 < e.sign * (g + P * D) → OnS a b s t e ∧ Free a b s t
  crs : ∀ e, Crs a b s t e → ∃ D, Arr a b Sa Sb s t e D ∧ e.sign * (g + P * D) < 0

/-- One order of a meeting: after a common arc the two curves go on together, with gap zero on this arc; without a common
arc before the meeting the rule holds. -/
def OneWay (P : ℝ) (a b : ℝ → ℂ) (Sa Sb : ℝ → ℝ → ℝ) (g s t : ℝ) : Prop :=
  (Bef a b s t → Aft a b s t ∧ ∃ D : ℤ, BefD a b Sa Sb s t D ∧ g + P * D = 0) ∧
    (¬Bef a b s t → MeetRule P a b Sa Sb g s t)

/-- The meeting rule for all meetings of two curves at positive times, in both orders; and after a common arc the
two curves go on together, with gap zero on this arc. -/
def Obeys (P : ℝ) (a b : ℝ → ℂ) (Sa Sb : ℝ → ℝ → ℝ) (g : ℝ) : Prop :=
  ∀ s t : ℝ, 0 < s → 0 < t → a s = b t →
    (Bef a b s t → Aft a b s t ∧ ∃ D : ℤ, BefD a b Sa Sb s t D ∧ g + P * D = 0) ∧
    (¬Bef a b s t → MeetRule P a b Sa Sb g s t ∧ MeetRule P b a Sb Sa (-g) t s)

/-- The lifts for which something is claimed: all if `0 ≤ β`, only the lift zero if `β < 0`. -/
def Adm (β : ℝ) (m : ℤ) : Prop := m = 0 ∨ 0 ≤ β

/-- The curve moved by `m` full turns. -/
def up (m : ℤ) (x : ℝ → ℂ) : ℝ → ℂ := fun s => deck m (x s)

/-- One line of the logarithmic plane: it leaves every vertical strip, it obeys the meeting rule with its own admissible
lifts, and it does not cross them; a self crossing is a pair of times `s < t`. The gap between `up m x` and `x` is `m (P + β) + P D`. -/
structure Line (P β : ℝ) (x : ℝ → ℂ) (S : ℝ → ℝ → ℝ) : Prop where
  cont : Continuous x
  sec : ∀ s, 0 < s → Sec x S s
  esc : Tendsto (fun s => |(x s).re|) atTop atTop
  rule : ∀ m, Adm β m → Obeys P (up m x) x S S (m * (P + β))
  nocross : ∀ m, Adm β m → ∀ s t e, 0 < s → s < t → deck m (x s) = x t → ¬Crs (up m x) x s t e

/-- Two lines which obey the meeting rule with each other on all admissible lifts, and do not meet the start of each other.
The gap between `up m x` and `y` is `c + m (P + β) + P D`. -/
structure Lines (P β c : ℝ) (x y : ℝ → ℂ) (Sx Sy : ℝ → ℝ → ℝ) : Prop where
  pos : 0 < P
  lx : Line P β x Sx
  ly : Line P β y Sy
  rule : ∀ m, Adm β m → Obeys P (up m x) y Sx Sy (c + m * (P + β))
  startx : ∀ (m : ℤ) (t : ℝ), 0 ≤ t → deck m (x 0) ≠ y t
  starty : ∀ (m : ℤ) (s : ℝ), 0 ≤ s → deck m (x s) ≠ y 0

/-- `F` is a continuous lift of the argument of `a s - b t` on `Q`, off the meetings. -/
def LiftOn (Q : Set (ℝ × ℝ)) (a b : ℝ → ℂ) (F : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) {p | p ∈ Q ∧ a p.1 ≠ b p.2} ∧
    ∀ s t, (s, t) ∈ Q → a s ≠ b t → ArgOf (F s t) (a s - b t)

/-- Small rectangles which contain `(s, t)` stay connected without the meetings; the second time stays in `J`. -/
def Grid (a b : ℝ → ℂ) (s t w : ℝ) (J : Set ℝ) : Prop :=
  ∀ s1 s2 t1 t2, s - w ≤ s1 → s1 ≤ s → s ≤ s2 → s2 ≤ s + w → s1 < s2 → t - w ≤ t1 → t1 ≤ t → t ≤ t2 → t2 ≤ t + w →
    t1 < t2 → Icc t1 t2 ⊆ J → IsPreconnected {p : ℝ × ℝ | p ∈ Icc s1 s2 ×ˢ Icc t1 t2 ∧ a p.1 ≠ b p.2}

/-- The values of a lift of `a - b` near a meeting: on the row of the meeting the secants of `a`, on its column the
secants of `b`, with the jumps which belong to the side `e` and the integer `D`. -/
structure Form (a b : ℝ → ℂ) (Sa Sb : ℝ → ℝ → ℝ) (s t : ℝ) (e : Side) (D : ℤ) (w : ℝ) (J : Set ℝ)
    (F : ℝ → ℝ → ℝ) : Prop where
  lift : LiftOn (Icc (s - w) (s + w) ×ˢ (Icc (t - w) (t + w) ∩ J)) a b F
  right : ∀ u ∈ Ioc s (s + w), a u ≠ b t ∧ F u t = Sa s u
  left : ∀ u ∈ Ico (s - w) s, a u ≠ b t ∧ F u t = Sa u s + e.sign * π
  before : ∀ v ∈ Ico (t - w) t, a s ≠ b v ∧ F s v = Sb v t - fullTurn * D
  after : ∀ v ∈ Ioc t (t + w), v ∈ J → a s ≠ b v ∧ F s v = Sb t v + e.sign * π - fullTurn * D

/-- The form of an arrival: times of `b` up to `t` only. -/
def ArrF (a b : ℝ → ℂ) (Sa Sb : ℝ → ℝ → ℝ) (s t : ℝ) (e : Side) (D : ℤ) : Prop :=
  ∃ w : ℝ, 0 < w ∧ Grid a b s t w (Iic t) ∧ ∃ F, Form a b Sa Sb s t e D w (Iic t) F

/-- The form of a contact: times of `b` before and after `t`. -/
def TchF (a b : ℝ → ℂ) (Sa Sb : ℝ → ℝ → ℝ) (s t : ℝ) (e : Side) (D : ℤ) : Prop :=
  ∃ w : ℝ, 0 < w ∧ Grid a b s t w univ ∧ ∃ F, Form a b Sa Sb s t e D w univ F

/-- The first event after a contact of `x` and `y` at the times `s0`, `t0`: a meeting of `up m x` and `y` at the times `s1`,
`t1` which is no contact, while all meetings with times of `y` in `[t0, t1)` are contacts. -/
structure Event (P β c : ℝ) (x y : ℝ → ℂ) (Sx Sy : ℝ → ℝ → ℝ) (t0 : ℝ) (m : ℤ) (s1 t1 : ℝ) (e1 : Side) (D1 : ℤ) :
    Prop where
  adm : Adm β m
  hs : 0 < s1
  ht : t0 < t1
  meet : deck m (x s1) = y t1
  arr : Arr (up m x) y Sx Sy s1 t1 e1 D1
  low : -(P / 2) < e1.sign * (c + m * (P + β) + P * D1)
  high : e1.sign * (c + m * (P + β) + P * D1) ≤ 0
  contacts : ∀ n s t, Adm β n → 0 < s → t0 ≤ t → t < t1 → deck n (x s) = y t →
    ¬Bef (up n x) y s t ∧ ∀ e D, Arr (up n x) y Sx Sy s t e D → 0 < e.sign * (c + n * (P + β) + P * D)
  last : ∀ n s, Adm β n → 0 < s → deck n (x s) = y t1 → ¬Bef (up n x) y s t1

/-- The strands of two lines: `(false, n)` is `x` moved by `n` full turns, `(true, n)` is `y` moved by `n`. -/
def cv (x y : ℝ → ℂ) (i : Bool × ℤ) : ℝ → ℂ := up i.2 (if i.1 then y else x)

/-- The secant lift of a strand. -/
def sl (Sx Sy : ℝ → ℝ → ℝ) (i : Bool × ℤ) : ℝ → ℝ → ℝ := if i.1 then Sy else Sx

/-- The height of a strand; the gap from the strand `i` to the strand `j` is `hgt j - hgt i + P D`. -/
def hgt (P β c : ℝ) (i : Bool × ℤ) : ℝ := (if i.1 then c else 0) - i.2 * (P + β)

/-- Near the times `s`, `t` no common arc of `a` and `b` ends, as long as one of the two times is not later. -/
def Low (a b : ℝ → ℂ) (s t : ℝ) : Prop :=
  ∃ w : ℝ, 0 < w ∧ ∀ u v, |u - s| ≤ w → |v - t| ≤ w → u ≤ s ∨ v ≤ t → a u = b v → ¬Bef a b u v

/-- Two strands meet at the times `s`, `t` without a common arc before, seen from both: `b` comes from the side `e` with
the integer `D`, and `a` comes from the other side of `b` with the integer `-D`. -/
structure Meet (a b : ℝ → ℂ) (Sa Sb : ℝ → ℝ → ℝ) (s t : ℝ) (e : Side) (D : ℤ) : Prop where
  here : a s = b t
  arr : Arr a b Sa Sb s t e D
  back : Arr b a Sb Sa t s e.opp (-D)
  toF : ArrF a b Sa Sb s t e D
  backF : ArrF b a Sb Sa t s e.opp (-D)

/-- A contact, seen from both strands. -/
structure Touch (a b : ℝ → ℂ) (Sa Sb : ℝ → ℝ → ℝ) (s t : ℝ) (e : Side) (D : ℤ) : Prop
    extends Meet a b Sa Sb s t e D where
  tch : TchF a b Sa Sb s t e D
  tchb : TchF b a Sb Sa t s e.opp (-D)
  on : OnS a b s t e
  onb : OnS b a t s e.opp

/-- The contact with which the theorem begins: `x` and `y` at the times `s0`, `t0`, gap `c + P D0` at most `P / 2`. -/
structure Start (P c : ℝ) (x y : ℝ → ℂ) (Sx Sy : ℝ → ℝ → ℝ) (s0 t0 : ℝ) (e0 : Side) (D0 : ℤ) : Prop where
  hs : 0 < s0
  ht : 0 < t0
  meet : x s0 = y t0
  nb : ¬Bef x y s0 t0
  arr : Arr x y Sx Sy s0 t0 e0 D0
  pos : 0 < e0.sign * (c + P * D0)
  small : e0.sign * (c + P * D0) ≤ P / 2

/-- The value at the time `u0` of a lift `ℓ` along the strand `c`, seen from the fixed point `p`. Off `p` it is `ℓ u0`. If `c` is at
`p`, then `ℓ` is a secant lift of `c` plus `k`, with a jump `σ π` at `u0`, and the value is the central value. -/
def Val (c : ℝ → ℂ) (S : ℝ → ℝ → ℝ) (Tc : ℝ) (I : Set ℝ) (ℓ : ℝ → ℝ) (σ : ℝ) (p : ℂ) (u0 v : ℝ) : Prop :=
  (c u0 ≠ p ∧ v = ℓ u0) ∨
    (c u0 = p ∧ ∃ w k : ℝ, 0 < w ∧ (∀ u ∈ I, u0 < u → u < u0 + w → c u ≠ p ∧ ℓ u = S u0 u + k) ∧
      (∀ u ∈ I, u0 - w < u → u < u0 → c u ≠ p ∧ ℓ u = S u u0 + σ * π + k) ∧ v = Tc + k + σ * π / 2)

/-- The argument of a vector which is not vertical: principal to the right, `π +` principal to the left. -/
def nrm (z : ℂ) : ℝ := if 0 < z.re then z.arg else π + (-z).arg

/-- The far time `T` of the line `x` after `a`: before `T` the line is on one side of the vertical through `x T`;
`d = true` if this is the left side (the line goes to the right). -/
def Far (x : ℝ → ℂ) (a T : ℝ) (d : Bool) : Prop :=
  a < T ∧ ∀ s ∈ Ico a T, if d then (x s).re < (x T).re else (x T).re < (x s).re

end IGBlueprint.NoCross
