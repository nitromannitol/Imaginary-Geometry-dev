import IGBlueprint.Arrivals
import IGBlueprint.Boundary
import IGBlueprint.Capacity
import IGBlueprint.GateLines

/-! IG IV, P4, statement (2): the interaction rule in the half plane, for an interior ray against a boundary flow
line, and for two boundary flow lines (from any starts).  Statements only; proofs to follow.

The rule is stated at each contact of `H` which ends an excursion of the arriving line: its stretch just before the
contact misses the other line up to a time after the contact.  Every first contact is of this kind.

Not covered: the start of either line itself; contacts which are limits of earlier contacts of the arriving line
with the other one; and points of the real line. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real unitInterval NNReal ENNReal

namespace IGBlueprint.Lib.P4K4

/-- `b` arrives at `a` at the times `t` and `s`: the point is new for both (for `a` in its history up to `T > s`),
and some stretch of `b` just before `t` misses `a` up to `T`. -/
def excursionEnd (a b : Passage) (T s t : ℝ) :=
  T ∈ a.I ∧ s < T ∧ a.isolatedIn (a.I ∩ Iic T) s ∧ b.fresh t ∧ a.pos s = b.pos t ∧
    ∃ r ∈ b.I, r < t ∧ Disjoint (b.pos '' (b.I ∩ Ico r t)) (a.pos '' (a.I ∩ Iic T))

theorem excursionEnd_of_firstAt {a b : Passage} {T s t : ℝ} (h : a.firstAt b T s t) :
    excursionEnd a b T s t := by
  obtain ⟨hT, hsT, hs, ht, hpos, hdis⟩ := h
  obtain ⟨d, hd, hI, -⟩ := ht.1
  exact ⟨hT, hsT, hs, ht, hpos, t - d, hI ⟨le_rfl, by linarith⟩, by linarith,
    hdis.mono_left (image_mono (inter_subset_inter_right _ Ico_subset_Iio_self))⟩

/-- The rule at every end of an excursion in `H`, in both orders of arrival; and two lines which have arrived
together at a fresh common point of `H` leave it together.  Every clause is local at a point of `H`: nothing is said
about what happens at a common point on the real line. -/
def RuleInH (k : ℝ) (a b : Passage) : Prop :=
  (∀ T s t, excursionEnd a b T s t → a.pos s ∈ H → a.rule b k s t) ∧
  (∀ T s t, excursionEnd b a T s t → b.pos s ∈ H → b.rule a k s t) ∧
  ∀ s t, a.freshAt b s t → a.pos s ∈ H → a.matchedIn b k s t → a.matchedOut b k s t

/-- In particular the rule holds at every first contact. -/
theorem RuleInH.of_firstAt {k : ℝ} {a b : Passage} (h : RuleInH k a b) :
    (∀ T s t, a.firstAt b T s t → a.pos s ∈ H → a.rule b k s t) ∧
      ∀ T s t, b.firstAt a T s t → b.pos s ∈ H → b.rule a k s t :=
  ⟨fun T s t h' => h.1 T s t (excursionEnd_of_firstAt h'),
    fun T s t h' => h.2.1 T s t (excursionEnd_of_firstAt h')⟩

/-- P4, statement (2), interior ray against boundary line: the ray from `z` at angle `θ` and the line from `x` at
angle `φ`, of one field. -/
theorem rule_ray_line {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (k x θ φ : ℝ) (z : ℂ) (hk : flowing k) (b : Steps) (hb : b.valid) (hr : (b.word k x φ).ready)
    (h : Ω → HField) (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes)
    (hlaw : HasLawOn P h b.law)
    (γ : Ω → Ray) (hγ : RaySample (Background.proper hWin b.mean) (.flow k 0 0) P z θ h γ)
    (X : Ω → Curve) (hX : BoundaryLine k b x φ P h X) :
    ∀ᵐ ω ∂P, RuleInH k (Passage.ray hWin z (γ ω) k θ) (boundaryPassage k φ (X ω)) := by
  sorry

/-- P4, statement (2), boundary line against boundary line: the lines of one field from `x` and `y`, which may be
equal, at any angles. -/
theorem rule_line_line {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (k x y θ φ : ℝ) (hk : flowing k) (b : Steps) (hb : b.valid)
    (hrx : (b.word k x θ).ready) (hry : (b.word k y φ).ready)
    (h : Ω → HField) (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes)
    (hlaw : HasLawOn P h b.law)
    (X : Ω → Curve) (hX : BoundaryLine k b x θ P h X)
    (Y : Ω → Curve) (hY : BoundaryLine k b y φ P h Y) :
    ∀ᵐ ω ∂P, RuleInH k (boundaryPassage k θ (X ω)) (boundaryPassage k φ (Y ω)) := by
  sorry

end IGBlueprint.Lib.P4K4
