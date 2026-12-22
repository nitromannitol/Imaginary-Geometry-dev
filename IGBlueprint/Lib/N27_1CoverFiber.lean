import IGBlueprint.Lib.N27_1CapChainBare
import IGBlueprint.Lib.N27_1TipRead
import IGBlueprint.Lib.N27_1StoppedRead

/-! Node 27.1 (board draft, igc-c2): **fibre uniqueness of the cover decoder data over the prefix.**

For the h1s step of `Route.positive_of_corridor` the cap-step decoder has to be read from the
decoded prefix. The data the decoder uses at a stop datum `x = (s, a)` are the template opening
(lifted word of `a` at `s` and the template), the selection index and the cap event. Here:

* `opening_congr`: the template opening at continuous data depends only on `U(s)` and `X(s)`;
* `opening_eq_of_prefix`: for regular data of normalized canonical generated rays with `s ≥ 0`, two
  data with the same path up to `s` have the same opening (`TipRead.U_eq_of_prefix`,
  `StoppedRead.X_eq_of_prefix_canonical`);
* `firstIdx`: the first index of a countable family as an explicit function (measurable, in the
  family when the union is hit), with `firstIdx_congr`: it depends only on the memberships;
* `mem_sel_congr`: membership in a selection set depends only on the prefix read, the opening,
  continuity of the ray and the word set.

Normalization is the precise extra input for exit-law rays (DESIGN 18:0xZ, option (i)). -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

namespace CoverFiber

/-- The template opening at continuous data depends only on the driver and the force angle at
the stop. -/
theorem opening_congr {ρ : ℝ} {T : CapOpening.Template} {x x' : ℝ × PlaneRay}
    (hx : x.2 ∈ N20_0.planeCont) (hx' : x'.2 ∈ N20_0.planeCont)
    (hU : x.2.U x.1 = x'.2.U x'.1) (hX : x.2.X x.1 = x'.2.X x'.1) :
    CapOpening.opening ρ T x = CapOpening.opening ρ T x' := by
  unfold CapOpening.opening
  rw [show N20_0.planeContinuous x.2 = x.2 from if_pos hx,
    show N20_0.planeContinuous x'.2 = x'.2 from if_pos hx']
  unfold PlaneRay.lifted PlaneRay.V
  rw [hU, hX]

/-- **At regular data of normalized canonical rays, the opening is read from the path.** -/
theorem opening_eq_of_prefix {ρ : ℝ} {T : CapOpening.Template} {x x' : ℝ × PlaneRay}
    (hx : x.2 ∈ N20_0.planeCont) (hx' : x'.2 ∈ N20_0.planeCont) {e e' : PlaneRay}
    (hg : e.generated) (hg' : e'.generated) (hn : e.normalized) (hn' : e'.normalized)
    (hce : e.canonicalTo x.1) (hce' : e'.canonicalTo x.1) (hUc : Continuous e.U)
    (hUc' : Continuous e'.U) (hXc : Continuous e.X) (hXc' : Continuous e'.X)
    (hex : x.2 = e.absolute x.1) (hex' : x'.2 = e'.absolute x'.1) (hs : x.1 = x'.1)
    (hs0 : 0 ≤ x.1) (h : EqOn e.η e'.η (Iic x.1)) :
    CapOpening.opening ρ T x = CapOpening.opening ρ T x' := by
  refine opening_congr hx hx' ?_ ?_
  · rw [hex, hex', ← hs, StopAgree.absolute_U_of_le le_rfl, StopAgree.absolute_U_of_le le_rfl]
    exact TipRead.U_eq_of_prefix hg hg' hn hn' hs0 h (mem_Iic.2 le_rfl)
  · rw [hex, hex', ← hs, StopAgree.absolute_X_of_le le_rfl, StopAgree.absolute_X_of_le le_rfl]
    exact StoppedRead.X_eq_of_prefix_canonical hce hce' hUc hUc' hXc hXc' h (mem_Iic.2 le_rfl)

/-- The predicate of the first index: in `B k`, or outside the union. -/
theorem firstIdx_ex {X : Type} (B : ℕ → Set X) (x : X) : ∃ k, x ∈ B k ∨ x ∉ ⋃ i, B i := by
  by_cases hx : x ∈ ⋃ i, B i
  · obtain ⟨k, hk⟩ := mem_iUnion.1 hx
    exact ⟨k, Or.inl hk⟩
  · exact ⟨0, Or.inr hx⟩

open Classical in
/-- The first index of a countable family, as an explicit function. -/
def firstIdx {X : Type} (B : ℕ → Set X) (x : X) : ℕ := Nat.find (firstIdx_ex B x)

theorem mem_firstIdx {X : Type} {B : ℕ → Set X} {x : X} (hx : x ∈ ⋃ i, B i) :
    x ∈ B (firstIdx B x) := by
  classical
  exact (Nat.find_spec (firstIdx_ex B x)).resolve_right (not_not.2 hx)

theorem measurable_firstIdx {X : Type} [MeasurableSpace X] {B : ℕ → Set X}
    (hB : ∀ i, MeasurableSet (B i)) : Measurable (firstIdx B) := by
  classical
  exact measurable_find (firstIdx_ex B) fun k => (hB k).union (MeasurableSet.iUnion hB).compl

/-- **The first index depends only on the memberships.** -/
theorem firstIdx_congr {X : Type} {B : ℕ → Set X} {x x' : X} (h : ∀ i, x ∈ B i ↔ x' ∈ B i) :
    firstIdx B x = firstIdx B x' := by
  classical
  have hu : x ∈ ⋃ i, B i ↔ x' ∈ ⋃ i, B i := by
    simp only [mem_iUnion]
    exact exists_congr h
  have hp : ∀ k, (x ∈ B k ∨ x ∉ ⋃ i, B i) ↔ (x' ∈ B k ∨ x' ∉ ⋃ i, B i) := fun k =>
    or_congr (h k) (not_congr hu)
  unfold firstIdx
  exact le_antisymm (Nat.find_min' _ ((hp _).2 (Nat.find_spec (firstIdx_ex B x'))))
    (Nat.find_min' _ ((hp _).1 (Nat.find_spec (firstIdx_ex B x))))

/-- **Selection membership depends only on the prefix read, the opening, continuity and the word
set.** -/
theorem mem_sel_congr {cv : CapSelect.Cover} {Gc : Curve × ℂ → Sph} {ρ : ℝ} {i : ℕ}
    {x x' : ℝ × PlaneRay} (hp : N22_1.prefixRead x = N22_1.prefixRead x')
    (ho : CapOpening.opening ρ (cv.T i) x = CapOpening.opening ρ (cv.T i) x')
    (hc : x.2 ∈ N20_0.planeCont ↔ x'.2 ∈ N20_0.planeCont) (hG : x ∈ cv.G i ↔ x' ∈ cv.G i) :
    x ∈ cv.sel Gc ρ i ↔ x' ∈ cv.sel Gc ρ i := by
  simp only [CapSelect.Cover.sel, CapSelect.test, mem_inter_iff, mem_iInter₂, mem_preimage,
    mem_setOf_eq, hp, ho, hc, hG]

end CoverFiber

end IGBlueprint.Lib.N27_1
