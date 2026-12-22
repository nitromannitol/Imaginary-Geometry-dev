import IGBlueprint.Lib.N27_1CoverFiber

/-! Node 27.1 (board draft, igc-c2): **the integer turn of the exit ray, and the opening read from
the path plus the turn.**

Option (i) of DESIGN 18:0xZ (exit-law rays normalized at their stops) fails for candidate laws:
a lift `liftRay e i` of a normalized ray is normalized only for `i = 0`
(`liftRay_normalized_eq_zero`). Its turn at `0` is exactly the sampled integer
(`index_liftRay_of_normalized`). What does hold (option (ii)) is:

* `U_eq_of_prefix_index`: for generated rays with the same path up to `T ≥ 0` and the same turn
  `index 0`, the drivers agree up to `T`;
* `index_absolute`: the turn at `0` survives stopping at `T ≥ 0`;
* `opening_eq_of_prefix_index`: so the template opening at regular data is read from the path and
  the turn.

The decoded state for `positive_of_corridor` therefore has to carry the turn; the chordal side
has to
read the same turn (the (G2) interface). -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

namespace TurnRead

theorem fullTurn_ne_zero : fullTurn ≠ 0 := by
  unfold fullTurn
  positivity

/-- **A lift of a normalized ray is normalized only when it is the trivial lift.** -/
theorem liftRay_normalized_eq_zero {e : PlaneRay} (hn : e.normalized) {i : ℤ}
    (hi : (N22_1.liftRay e i).normalized) : i = 0 := by
  have h1 : (N22_1.liftRay e i).U 0 = fracTurn ((N22_1.liftRay e i).U 0) := hi
  rw [N22_1.liftRay_frac] at h1
  have h0 : e.U 0 = fracTurn (e.U 0) := hn
  change e.U 0 + (i : ℝ) * fullTurn = _ at h1
  have h2 : (i : ℝ) * fullTurn = 0 := by linarith
  exact_mod_cast (mul_eq_zero.1 h2).resolve_right fullTurn_ne_zero

/-- A normalized ray has turn `0` at time `0`. -/
theorem index_zero_of_normalized {e : PlaneRay} (hn : e.normalized) : e.index 0 = 0 := by
  have h := N22_1.index_spec e 0
  have h0 : e.U 0 = fracTurn (e.U 0) := hn
  have h2 : ((e.index 0 : ℤ) : ℝ) * fullTurn = 0 := by linarith
  exact_mod_cast (mul_eq_zero.1 h2).resolve_right fullTurn_ne_zero

/-- **The turn of a lifted normalized ray is the lift integer.** -/
theorem index_liftRay_of_normalized {e : PlaneRay} (hn : e.normalized) (i : ℤ) :
    (N22_1.liftRay e i).index 0 = i := by
  rw [N22_1.liftRay_index, index_zero_of_normalized hn, zero_add]

/-- The turn at `0` survives stopping at a time `T ≥ 0`. -/
theorem index_absolute {e : PlaneRay} {T : ℝ} (hT : 0 ≤ T) :
    (e.absolute T).index 0 = e.index 0 := by
  unfold PlaneRay.index
  rw [StopAgree.absolute_U_of_le hT]

/-- **Same path up to `T ≥ 0` and same turn give the same driver up to `T`.** -/
theorem U_eq_of_prefix_index {e e' : PlaneRay} (hg : e.generated) (hg' : e'.generated) {T : ℝ}
    (hT : 0 ≤ T) (h : EqOn e.η e'.η (Iic T)) (hi : e.index 0 = e'.index 0) :
    EqOn e.U e'.U (Iic T) := by
  have hU := N24_5.continuous_U_of_generated hg
  have hU' := N24_5.continuous_U_of_generated hg'
  have hf : Continuous fun u => e.U (min u T) := hU.comp (continuous_id.min continuous_const)
  have hf' : Continuous fun u => e'.U (min u T) := hU'.comp (continuous_id.min continuous_const)
  have hc : ∀ u, cis (e.U (min u T)) = cis (e'.U (min u T)) := fun u =>
    TipRead.cis_U_eq_of_le hg hg' h (min_le_right u T)
  have h0 : e.U (min 0 T) = e'.U (min 0 T) := by
    rw [min_eq_left hT]
    have e0 := N22_1.index_spec e 0
    have e0' := N22_1.index_spec e' 0
    have hfr : fracTurn (e.U 0) = fracTurn (e'.U 0) :=
      N24_5Scale.fracTurn_congr (TipRead.cis_U_eq_of_le hg hg' h hT)
    rw [hi] at e0
    linarith
  have hfg := N24_5.eq_of_cis_comp hf hf' hc h0
  intro u hu
  have := congrFun hfg u
  simp only [min_eq_left (show u ≤ T from hu)] at this
  exact this

/-- **At regular data of canonical rays, the opening is read from the path and the turn.** -/
theorem opening_eq_of_prefix_index {ρ : ℝ} {T : CapOpening.Template} {x x' : ℝ × PlaneRay}
    (hx : x.2 ∈ N20_0.planeCont) (hx' : x'.2 ∈ N20_0.planeCont) {e e' : PlaneRay}
    (hg : e.generated) (hg' : e'.generated) (hi : e.index 0 = e'.index 0)
    (hce : e.canonicalTo x.1) (hce' : e'.canonicalTo x.1) (hUc : Continuous e.U)
    (hUc' : Continuous e'.U) (hXc : Continuous e.X) (hXc' : Continuous e'.X)
    (hex : x.2 = e.absolute x.1) (hex' : x'.2 = e'.absolute x'.1) (hs : x.1 = x'.1)
    (hs0 : 0 ≤ x.1) (h : EqOn e.η e'.η (Iic x.1)) :
    CapOpening.opening ρ T x = CapOpening.opening ρ T x' := by
  refine CoverFiber.opening_congr hx hx' ?_ ?_
  · rw [hex, hex', ← hs, StopAgree.absolute_U_of_le le_rfl, StopAgree.absolute_U_of_le le_rfl]
    exact U_eq_of_prefix_index hg hg' hs0 h hi (mem_Iic.2 le_rfl)
  · rw [hex, hex', ← hs, StopAgree.absolute_X_of_le le_rfl, StopAgree.absolute_X_of_le le_rfl]
    exact StoppedRead.X_eq_of_prefix_canonical hce hce' hUc hUc' hXc hXc' h (mem_Iic.2 le_rfl)

end TurnRead

end IGBlueprint.Lib.N27_1
