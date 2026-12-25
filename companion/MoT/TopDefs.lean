import Mathlib.Probability.BrownianMotion.Basic

/-!
# Words for Section 1: the finite topological mating (DMS §1.3, items 1.6 to 1.8)

* `S2`, `IsTopSphere`: the unit sphere of `ℝ³` and "homeomorphic to it".
* `bridgeNorm`, `IsBrownianExcursion`: a Brownian excursion of duration `T` is a process with almost
  surely continuous paths whose finite dimensional laws are those of the Euclidean norm of a
  three-dimensional Brownian bridge from `0` to `0` of duration `T` (the text, proof of Lemma 1.2:
  "the usual definition").
* `Rect`, `vert`, `hseg`, `LowerHoriz`, `UpperHoriz`: the rectangle `[0,T] × [0,C]`, the verticals
  `V_t = {t} × [x t, C - y t]`, and the horizontal segments under `x` and above `C - y`.
* `matingSetoid`: the finest equivalence relation on the rectangle joining any two points of one
  vertical and any two points of one such horizontal segment.

Everything is in Mathlib's words; no library of ours is imported.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

noncomputable section

namespace MoT.Top

/-- The two-sphere: the unit sphere of Euclidean `ℝ³`, with the subspace topology. -/
abbrev S2 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- `X` is a topological sphere: it is homeomorphic to `S2`. -/
def IsTopSphere (X : Type*) [TopologicalSpace X] : Prop := Nonempty (X ≃ₜ S2)

section Excursion

variable {Ω : Type*} [MeasurableSpace Ω]

/-- At time `t ∈ [0,T]`, the norm of the bridge `B_t - (t/T) B_T` made from three real processes. -/
def bridgeNorm (T : ℝ) (B : Fin 3 → ℝ≥0 → Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  ‖(WithLp.toLp 2 fun i => B i t.toNNReal ω - t / T * B i T.toNNReal ω : EuclideanSpace ℝ (Fin 3))‖

/-- `X`, looked at on `[0,T]`, is a **Brownian excursion of duration `T`** under `P`: almost surely
continuous on `[0,T]`, with the finite dimensional laws of the norm of a three-dimensional Brownian
bridge from `0` to `0` of duration `T`. (The law of the latter does not depend on the choice of the
three independent Brownian motions, so "some" is the same as "all".) -/
structure IsBrownianExcursion (T : ℝ) (X : ℝ → Ω → ℝ) (P : Measure Ω) : Prop where
  continuousOn : ∀ᵐ ω ∂P, ContinuousOn (fun t => X t ω) (Icc 0 T)
  law : ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (B : Fin 3 → ℝ≥0 → Ω' → ℝ),
    (∀ i, IsBrownianReal (B i) P') ∧ iIndepFun (fun i ω t => B i t ω) P' ∧
    ∀ I : Finset (Icc (0 : ℝ) T),
      IdentDistrib (fun ω (t : I) => X t.1 ω) (fun ω (t : I) => bridgeNorm T B t.1 ω) P P'

/-- Two processes on `[0,T]` are independent (as random paths, product σ-algebra). -/
def IndepOn (T : ℝ) (X Y : ℝ → Ω → ℝ) (P : Measure Ω) : Prop :=
  IndepFun (fun ω (t : Icc (0 : ℝ) T) => X t ω) (fun ω (t : Icc (0 : ℝ) T) => Y t ω) P

end Excursion

section Relation

variable (T : ℝ) (x y : ℝ → ℝ) (C : ℝ)

/-- The closed rectangle `[0,T] × [0,C]`. -/
def Rect : Set (ℝ × ℝ) := Icc 0 T ×ˢ Icc 0 C

/-- The vertical `V_t = {t} × [x t, C - y t]`. -/
def vert (t : ℝ) : Set (ℝ × ℝ) := {t} ×ˢ Icc (x t) (C - y t)

/-- The horizontal segment `[a,b] × {h}`. -/
def hseg (a b h : ℝ) : Set (ℝ × ℝ) := Icc a b ×ˢ {h}

/-- `[a,b] × {h}` is a horizontal segment of the closed region below the graph of `x` in the
rectangle (one point is allowed). -/
def LowerHoriz (a b h : ℝ) : Prop :=
  0 ≤ a ∧ a ≤ b ∧ b ≤ T ∧ 0 ≤ h ∧ ∀ u ∈ Icc a b, h ≤ x u

/-- `[a,b] × {h}` is a horizontal segment of the closed region above the graph of `C - y` in the
rectangle (one point is allowed). -/
def UpperHoriz (a b h : ℝ) : Prop :=
  0 ≤ a ∧ a ≤ b ∧ b ≤ T ∧ h ≤ C ∧ ∀ u ∈ Icc a b, C - y u ≤ h

/-- `p` and `q` lie on one vertical, or on one horizontal segment below `x`, or on one horizontal
segment above `C - y`. -/
def Joined (p q : ℝ × ℝ) : Prop :=
  (∃ t ∈ Icc 0 T, p ∈ vert x y C t ∧ q ∈ vert x y C t) ∨
  ∃ a b h, (LowerHoriz T x a b h ∨ UpperHoriz T y C a b h) ∧ p ∈ hseg a b h ∧ q ∈ hseg a b h

/-- The relation `∼` of DMS §1.3: the finest equivalence relation on the rectangle which joins the
points of every vertical and of every horizontal segment below `x` or above `C - y`. -/
def matingSetoid : Setoid (Rect T C) :=
  Relation.EqvGen.setoid fun p q => Joined T x y C p q

/-- The quotient `R̃ = R/∼`, with the quotient topology. -/
abbrev Mating : Type := Quotient (matingSetoid T x y C)

end Relation

end MoT.Top
