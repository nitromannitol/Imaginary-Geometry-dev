import IGBlueprint.Lib.N36_2FinReaUni
import IGBlueprint.Lib.N36_2FinWidDck

/-!
# Node 48.1: a lens is determined by its walls and its projection

`lens_code`: two lenses of the same two walls with the same projection have the same chart and the same argument, if the exponential map
is injective between the walls. The multiple of the full turn in the argument is fixed by the calibration at two points of a wall.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N48_1Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_7Fin

variable {l l' : Lens} {a c : Passage}

/-- The argument inside is read from the turn of the pairs of points. -/
theorem lens_diag (hv : l.valid) : ∃ Θ, Diag l.liftMap l.turn Θ := by
  obtain ⟨hd, hi⟩ := N34_5FinDsk.lift_conf hv
  obtain ⟨Θ, h1, h2, h3⟩ := turn_diag hd hi
    ⟨hv.2.2.2.2.1.mono fun p hp => ⟨H_sub hp.1, H_sub hp.2.1, hp.2.2⟩,
      fun z hz w hw h => hv.2.2.2.2.2 z (H_sub hz) w (H_sub hw) h⟩
  exact ⟨Θ, h1, h2, h3⟩

/-- The two points of the right wall, seen from above. -/
def up2 (n : ℕ) : ℂ × ℂ := (((1 : ℝ) : ℂ) + (1 / ((n : ℝ) + 1) : ℝ) * Complex.I, ((2 : ℝ) : ℂ) + (1 / ((n : ℝ) + 1) : ℝ) * Complex.I)

theorem up2_mem (n : ℕ) : (up2 n).1 ∈ H ∧ (up2 n).2 ∈ H ∧ (up2 n).1 ≠ (up2 n).2 := by
  have h : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have k : ∀ x y : ℝ, ((x : ℂ) + (y : ℂ) * Complex.I).im = y := fun x y => by simp
  refine ⟨?_, ?_, fun e => ?_⟩
  · show 0 < (((1 : ℝ) : ℂ) + (1 / ((n : ℝ) + 1) : ℝ) * Complex.I).im
    rw [k]; exact h
  · show 0 < (((2 : ℝ) : ℂ) + (1 / ((n : ℝ) + 1) : ℝ) * Complex.I).im
    rw [k]; exact h
  · have := add_right_cancel e
    have h2 : (1 : ℝ) = 2 := Complex.ofReal_injective this
    norm_num at h2

theorem up2_lim : Tendsto up2 atTop (𝓝 (((1 : ℝ) : ℂ), ((2 : ℝ) : ℂ))) := by
  have h3 : Tendsto (fun m : ℕ => (((1 / ((m : ℝ) + 1) : ℝ)) : ℂ) * Complex.I) atTop (𝓝 (((0 : ℝ) : ℂ) * Complex.I)) :=
    ((Complex.continuous_ofReal.tendsto _).comp tendsto_one_div_add_atTop_nhds_zero_nat).mul_const _
  rw [Complex.ofReal_zero, zero_mul] at h3
  have h4 := (h3.const_add ((1 : ℝ) : ℂ)).prodMk_nhds (h3.const_add ((2 : ℝ) : ℂ))
  rw [add_zero, add_zero] at h4
  exact h4

theorem pos_clH {x : ℝ} (hx : 0 < x) : (x : ℂ) ∈ closure H \ {0} :=
  ⟨mem_clH.2 (by simp), by simpa using hx.ne'⟩

/-- **A lens is determined by its walls and its projection.** -/
theorem lens_code (ha : ProperLine a.pos) (hc : ProperLine c.pos) (hI : a.I = univ) (h : l.incident a c) (h' : l'.incident a c)
    (hk : l.calibrated a c) (hk' : l'.calibrated a c) (hi : InjOn Complex.exp (a.gapRegion c)) (hp : EqOn l.project l'.project H) :
    l.dom = l'.dom ∧ EqOn l.chart l'.chart (closure half) ∧ EqOn l.liftMap l'.liftMap H ∧ EqOn l.argument l'.argument H := by
  obtain ⟨hv, hC, hw⟩ := h
  obtain ⟨hv', hC', hw'⟩ := h'
  obtain ⟨hL, τ, σ, W⟩ := exists_walls ha hc hv hw
  obtain ⟨hL', τ', σ', W'⟩ := exists_walls ha hc hv' hw'
  have sub : ∀ {m : Lens}, IsComp (a.gapRegion c) (points m.dom) → points m.dom ⊆ a.gapRegion c := by
    rintro m ⟨z, -, e⟩
    rw [e]; exact connectedComponentIn_subset _ _
  have hE : EqOn l.liftMap l'.liftMap H := fun z hz => hi (sub hC (hL.maps hz)) (sub hC' (hL'.maps hz)) (hp hz)
  have hdom : points l.dom = points l'.dom := by
    rw [← hL.maps.image_subset.antisymm hL.surj, ← hL'.maps.image_subset.antisymm hL'.surj]
    exact hE.image_eq
  have hcl : EqOn l.liftMap l'.liftMap (closure H \ {0}) :=
    hE.of_subset_closure hL.cont hL'.cont H_sub fun z hz => hz.1
  have hch : EqOn l.chart l'.chart half := by
    rintro _ ⟨z, hz, rfl⟩
    show l.chart (pt z) = l'.chart (pt z)
    rw [hL.chart z (H_sub hz), hL'.chart z (H_sub hz), hE hz]
  refine ⟨TopologicalSpace.Opens.ext hdom, hch.of_subset_closure hv.2.2.1 hv'.2.2.1 subset_closure subset_rfl, hE, ?_⟩
  obtain ⟨Θ, D⟩ := lens_diag hv
  obtain ⟨Θ', D'⟩ := lens_diag hv'
  have hds : ∀ p ∈ H ×ˢ H, dslope l.liftMap p.1 p.2 = dslope l'.liftMap p.1 p.2 := fun p hp => by
    by_cases e : p.2 = p.1
    · rw [e, dslope_same, dslope_same]
      refine Filter.EventuallyEq.deriv_eq ?_
      filter_upwards [H_open.mem_nhds hp.1] with y hy using hE hy
    · rw [dslope_of_ne _ e, dslope_of_ne _ e, slope_def_field, slope_def_field, hE hp.1, hE hp.2]
  obtain ⟨j, hj⟩ := arg_const (convex_H.prod convex_H).isPreconnected D.cont D'.cont D.arg fun p hp => by
    rw [hds p hp]; exact D'.arg p hp
  -- the two turns at the points `1`, `2`
  have hlim : ∀ {m : Lens}, m.valid → Tendsto (fun n => Function.uncurry m.turn (up2 n)) atTop (𝓝 (m.turn ((1 : ℝ) : ℂ) ((2 : ℝ) : ℂ))) :=
    fun {m} hm => by
      have h1 := hm.2.2.2.2.1 (((1 : ℝ) : ℂ), ((2 : ℝ) : ℂ)) ⟨pos_clH one_pos, pos_clH two_pos, fun e => by
        have : (1 : ℝ) = 2 := Complex.ofReal_injective e
        norm_num at this⟩
      exact h1.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨up2_lim, Eventually.of_forall fun n =>
        ⟨H_sub (up2_mem n).1, H_sub (up2_mem n).2.1, (up2_mem n).2.2⟩⟩)
  have e1 : l.turn ((1 : ℝ) : ℂ) ((2 : ℝ) : ℂ) = l'.turn ((1 : ℝ) : ℂ) ((2 : ℝ) : ℂ) + j * (2 * π) := by
    refine tendsto_nhds_unique (hlim hv) (((hlim hv').add_const _).congr fun n => ?_)
    obtain ⟨m1, m2, m3⟩ := up2_mem n
    show l'.turn _ _ + _ = l.turn _ _
    rw [D.eq _ ⟨m1, m2⟩ m3, D'.eq _ ⟨m1, m2⟩ m3, hj _ ⟨m1, m2⟩]
  have e2 : l.turn ((1 : ℝ) : ℂ) ((2 : ℝ) : ℂ) = l'.turn ((1 : ℝ) : ℂ) ((2 : ℝ) : ℂ) := by
    have r1 : (1 : ℝ) ∈ Side.right.ray := mem_ray.1.2 one_pos
    have r2 : (2 : ℝ) ∈ Side.right.ray := mem_ray.1.2 two_pos
    have ht : τ 1 < τ 2 := W.rm (mem_Ioi.2 one_pos) (mem_Ioi.2 two_pos) one_lt_two
    have i1 := W.right 1 one_pos
    have i2 := W.right 2 two_pos
    have q1 := hk.1 (τ 1) (hI ▸ mem_univ _) (τ 2) (hI ▸ mem_univ _) ht 1 r1 2 r2 i1 i2
    have q2 := hk'.1 (τ 1) (hI ▸ mem_univ _) (τ 2) (hI ▸ mem_univ _) ht 1 r1 2 r2 ((hcl (pos_clH one_pos)).symm.trans i1)
      ((hcl (pos_clH two_pos)).symm.trans i2)
    exact add_right_cancel (q1.symm.trans q2)
  have e3 : (j : ℝ) * (2 * π) = 0 := by linarith
  intro z hz
  rw [argument_eq rfl D hz, argument_eq rfl D' hz, hj (z, z) ⟨hz, hz⟩, e3, add_zero]

end IGBlueprint.Lib.N48_1Fin
