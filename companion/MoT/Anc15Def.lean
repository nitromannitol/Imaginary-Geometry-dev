import MoT.LevRegenDef
import MoT.SrfCut

/-!
# Words for the numbered statements of Section 15

* `toContact x`: the change of target `z ↦ z/(x-z)` of Lemma 15.1, as a map of the sphere.
* `contactTimes`, `contactPoint`: the times at which the force point meets the driver, the contact at the inverse local time `s`.
* `LocAbsCont`: "locally absolutely continuous at its launch".
* `LenRealization`: a conformal realization of the length quotient of two ordered chains (Theorem 15.4), with no field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Anc

/-! ## Lemma 15.1 -/

/-- `z ↦ z/(x-z)` on the sphere: `0 ↦ 0`, `x ↦ ∞`, `∞ ↦ -1`. -/
def toContact (x : ℝ) : SphereMap := fun q =>
  q.elim (realPt (-1)) fun z => if z = (x : ℂ) then pole else pt (z / (x - z))

/-- The times (half-plane capacity) at which the right force point of the word `[(0,ρ)]` meets the driver: `{t : V_t = U_t}`. -/
def contactTimes (a : Stage) : Set ℝ≥0 := {t | a.V .right 0 t = a.W t}

/-- `x_s = η(T_s)`, where `T_s` is the right inverse of the clock `ℓ`. -/
def contactPoint (ℓ : ℝ≥0 → ℝ≥0) (a : Stage) (s : ℝ≥0) : ℝ := (a.η (Lev.invR ℓ s)).re

/-- `ν` is **locally absolutely continuous at the launch** with respect to `μ`. Text, Lemma 15.1: "Here local absolute continuity permits
exhaustion by subprobability laws on each of which it holds for some positive initial duration." The initial piece is the curve up to its
first exit from the spherical ball of radius `r j` around its starting point. -/
def LocAbsCont (ν μ : Measure Curve) : Prop :=
  ∃ (κ : ℕ → Measure Curve) (r : ℕ → ℝ), ν = Measure.sum κ ∧ ∀ j, 0 < r j ∧
    ∀ N : Set Curve, MeasurableSet N → μ {c | c.stub (r j) ∈ N} = 0 → κ j {c | c.stub (r j) ∈ N} = 0

/-! ## Theorem 15.4 -/

/-- A **conformal realization of the length quotient** of the ordered chains `e .left`, `e .right`. The inner bank of the left chain is its
right bank, the inner bank of the right chain its left bank (`s.opp`); the point at distance `x` on the inner bank of the bead `m` has the
length position `bankPos γ (e s) s.opp m x ∈ (0,∞)`, and points of the two inner banks at equal positions are identified.

Only lengths of the two chains are used, no ambient field and no sampled curve. The realization consists of
* target disks `(ℍ; 0, ∞)` with labels `i ∈ I`; the disk `i` takes the open interval `(a i, b i)` of length positions, these are disjoint;
* in the disk `i` a continuous path `p i` in the closed half-plane from `0` to `∞`, in the clock "length";
* conformal maps `G s m` of the open input disks onto distinct components of the complement of the path, in the disk `t s m`;
* at a dense set of positions the points of both inner banks land on the path at their position;
* the outer banks land on the boundary.
Every homeomorphism of the quotient onto a chain of closed marked disks which is conformal on the open input disks gives such data (`p i`
is then a simple chord). Neither simplicity of the path nor continuity on the seam is asked, so uniqueness in this class says more than
uniqueness among homeomorphisms. -/
structure LenRealization (γ : ℝ) (e : Side → RawChain HField) (I : Set ℕ) (a b : ℕ → ℝ≥0∞) (t : Side → ℕ → ℕ)
    (p : ℕ → ℝ≥0∞ → Sph) (G : Side → ℕ → SphereMap) : Prop where
  lt : ∀ i ∈ I, a i < b i
  disj : I.PairwiseDisjoint fun i => Ioo (a i) (b i)
  /-- each input disk goes into a target disk, each target disk receives one -/
  into : ∀ s m, (e s m).isSome → t s m ∈ I
  onto : ∀ i ∈ I, ∃ s m, (e s m).isSome ∧ t s m = i
  /-- the whole inner bank lies in the interval of the target disk -/
  arc : ∀ s m x, (e s m).isSome → 0 < x → bankPos γ (e s) s.opp m x ∈ Ioo (a (t s m)) (b (t s m))
  cont : ∀ i ∈ I, ContinuousOn (p i) (Icc (a i) (b i))
  start : ∀ i ∈ I, p i (a i) = pt 0
  finish : ∀ i ∈ I, p i (b i) = pole
  inside : ∀ i ∈ I, MapsTo (p i) (Icc (a i) (b i)) (closure half)
  conf : ∀ s m, (e s m).isSome →
    ∃ U, IsComp (half \ p (t s m) '' Icc (a (t s m)) (b (t s m))) U ∧ IsUniformization (G s m) half U
  distinct : ∀ s m s' m', (e s m).isSome → (e s' m').isSome → t s m = t s' m' → G s m '' half = G s' m' '' half →
    s = s' ∧ m = m'
  land : ∀ i ∈ I, ∃ T ⊆ Ioo (a i) (b i), Ioo (a i) (b i) ⊆ closure T ∧
    ∀ s m x, (e s m).isSome → t s m = i → 0 < x → bankPos γ (e s) s.opp m x ∈ T →
      Tendsto (G s m) (𝓝[half] realPt (s.opp.sign * x)) (𝓝 (p i (bankPos γ (e s) s.opp m x)))
  outer : ∀ s m x, (e s m).isSome → 0 < x → ∃ q ∈ frontier half, Tendsto (G s m) (𝓝[half] realPt (s.sign * x)) (𝓝 q)

/-- **The common length clock of the interface.** `ℓ n u` is the length position of the point `u ∈ [0,1]` of the interface in the ambient
bead `n`: a homeomorphism onto a closed interval in each bead, and the position read from the inner bank of either side. -/
def InterfaceClock {n : ℕ} (γ : ℝ) (r : RawChain (Dec hWin n)) (d : Side → CutData) (ℓ : ℕ → ℝ → ℝ≥0∞) : Prop :=
  (∀ i, (r i).isSome → StrictMonoOn (ℓ i) unitInterval ∧ ContinuousOn (ℓ i) unitInterval) ∧
  ∀ s m x, ((d s).out m).isSome → 0 < x → ℓ ((d s).idx m) (((d s).piece m).u s.opp x) = bankPos γ (d s).out s.opp m x

/-! ## Tests -/

theorem toContact_zero {x : ℝ} (hx : x ≠ 0) : toContact x (pt 0) = pt 0 := by
  have h : ¬ (0 : ℂ) = x := fun h => hx (by exact_mod_cast h.symm)
  show (if (0 : ℂ) = x then pole else pt (0 / (x - 0))) = _
  simp [h]

theorem toContact_self (x : ℝ) : toContact x (realPt x) = pole := by
  show (if (x : ℂ) = x then pole else _) = _
  simp

/-- The map `J_x(z) = 1 - x/z` of Lemma 15.1 is the change of target followed by the end exchange `z ↦ -1/z`. -/
theorem exchange_toContact {x : ℝ} {z : ℂ} (hz : z ≠ 0) (hx : z ≠ x) : exchange (toContact x (pt z)) = pt (1 - x / z) := by
  have h1 : (x : ℂ) - z ≠ 0 := sub_ne_zero.2 (Ne.symm hx)
  have h2 : toContact x (pt z) = pt (z / (x - z)) := by
    show (if z = (x : ℂ) then pole else pt (z / (x - z))) = _
    simp [hx]
  have h3 : invert (pt (z / (x - z))) = pt (z / (x - z))⁻¹ := by
    show (if z / (x - z) = 0 then pole else pt (z / (x - z))⁻¹) = _
    simp [hz, h1]
  rw [h2]
  show dilation (-1) (invert (pt (z / (x - z)))) = _
  rw [h3]
  show pt (((-1 : ℝ) : ℂ) * (z / (x - z))⁻¹) = _
  congr 1
  push_cast
  field_simp
  ring

/-- A law is locally absolutely continuous with respect to itself. -/
theorem LocAbsCont.refl (μ : Measure Curve) : LocAbsCont μ μ := by
  refine ⟨fun j => if j = 0 then μ else 0, fun _ => 1, ?_, fun j => ⟨one_pos, fun N _ h => ?_⟩⟩
  · ext A hA
    rw [Measure.sum_apply _ hA, tsum_eq_single 0 fun j hj => by simp [hj]]
    simp
  · by_cases hj : j = 0
    · simpa [hj] using h
    · simp [hj]

/-- With no input disk there is no target disk. -/
theorem LenRealization.empty {γ : ℝ} {I : Set ℕ} {a b : ℕ → ℝ≥0∞} {t : Side → ℕ → ℕ} {p : ℕ → ℝ≥0∞ → Sph} {G : Side → ℕ → SphereMap}
    (h : LenRealization γ (fun _ _ => none) I a b t p G) : I = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun i hi => ?_
  obtain ⟨s, m, h1, -⟩ := h.onto i hi
  simp at h1

end MoT.Anc
