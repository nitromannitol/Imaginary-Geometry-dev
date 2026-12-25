import MoTWeld.Dictionary

/-!
# A component of the slit plane as a bead of Section 76

`slitBead` makes a bead on the strip from a component of the complement of the curve with its chart and its two banks. The repeated
times of the curve, its projection from the logarithmic cover and the two walls of a bead are written in the terms of `MoT`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Weld

open MoT.Anc

/-- `z ↦ F (e^{z + τ})` on the finite points of the sphere. -/
def stripOf (F : SphereMap) (τ : ℝ) : SphereMap := fun p => F (pt (Complex.exp (value p + τ)))

/-- The bead of Section 76 which belongs to a piece `p` of the slit plane, with the field `h` on the plane; `τ` is the translation of the strip. -/
def slitBead (γ : ℝ) (p : Piece) (h : PlaneField) (τ : ℝ) : QuantumBead where
  openDisk := p.U
  strip := stripOf p.F τ
  field := chg γ quantumStrip (fun z => z + τ) (chg γ quantumStrip Complex.exp (chg γ hWin (localCoord p.F) h))
  bank s y := p.u s (Real.exp (τ + s.sign * y))

/-- The times visited more than once: the two words differ only at the two ends. -/
theorem repeatedTimes_eq (A : Curve) : repeatedTimes A = {t | t ∈ unitInterval ∧ ∃ t' ∈ unitInterval, t' ≠ t ∧ A.run t' = A.run t} := by
  ext t
  refine and_congr_right fun ht => ?_
  show 1 < A.visits (A.run t) ↔ _
  have e : A.visits (A.run t) = {s ∈ unitInterval | A.run s = A.run t}.encard := rfl
  rw [e, Set.one_lt_encard_iff]
  constructor
  · rintro ⟨a, b, ha, hb, hab⟩
    by_cases h : a = t
    · exact ⟨b, hb.1, fun h' => hab (h.trans h'.symm), hb.2⟩
    · exact ⟨a, ha.1, h, ha.2⟩
  · rintro ⟨t', h1, h2, h3⟩
    exact ⟨t', t, ⟨h1, h3⟩, ⟨ht, rfl⟩, h2⟩

theorem repeatedTimes_sub (A : Curve) : repeatedTimes A ⊆ multipleTimes A ∪ {0, 1} := fun t ht => by
  rw [repeatedTimes_eq] at ht
  rcases ht.1.1.eq_or_lt with h | h
  · exact .inr (.inl h.symm)
  rcases ht.1.2.eq_or_lt with h' | h'
  · exact .inr (.inr h')
  · exact .inl ⟨⟨h, h'⟩, ht.2⟩

/-- For a curve from `0` the projection of Section 76 is `exp`. -/
theorem beadProjection_zero {A : Curve} (h : A.start = pt 0) (w : ℂ) : beadProjection A w = pt (Complex.exp w) := by
  have : A.start ≠ pole := by rw [h]; exact OnePoint.coe_ne_infty 0
  simp [beadProjection, this]

theorem beadProjection_pole {A : Curve} (h : A.start = pole) (w : ℂ) : beadProjection A w = pt (Complex.exp (-w)) := by
  simp [beadProjection, h]

/-- Both walls lie over the curve. -/
theorem wall_run {A : Curve} (h : A.start = pt 0) {p : ℝ → ℂ} (hp : ∀ t ∈ Ioo (0 : ℝ) 1, beadProjection A (p t) = A.run t) (s : Side)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : pt (Complex.exp (beadWall p s t)) = A.run t := by
  rw [← hp t ht, beadProjection_zero h]
  have hf : (fullTurn : ℂ) * Complex.I = 2 * π * Complex.I := by simp [fullTurn]
  cases s
  · simp only [beadWall, ite_true, hf]
    rw [Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  · simp [beadWall]

end MoT.Weld
