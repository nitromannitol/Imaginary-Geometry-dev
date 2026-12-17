import IGBlueprint.Lib.N29_1Aligned

set_option autoImplicit false
noncomputable section

open scoped Real

namespace IGBlueprint.Lib.N29_1

open IGBlueprint

/-- Removing a whole turn of the field and the opening preserves alignment. -/
theorem aligned_of_turn {e : PlaneRay} (hf : reciprocalDisk (e.trace 0) 0 (e.inv 0)) (p : Seed)
    (i : ℤ) (H : PlaneField) (h : (e.addIndex (i + 1)).aligned p (shift H p.r)) :
    (e.addIndex i).aligned p H := by
  let W := -(e.addIndex i).U 0
  let V := -(e.addIndex i).V 0
  have ha : (e.addIndex (i + 1)).lifted p.ρ 0 = CircleWord.reciprocal (W - 2 * π) (V - 2 * π) p.ρ :=
    PlaneTurn.lifted_addIndex_succ e p.ρ i
  have ha₀ : (e.addIndex i).lifted p.ρ 0 = CircleWord.reciprocal W V p.ρ := rfl
  dsimp only [PlaneRay.aligned] at h ⊢
  rw [PlaneTurn.exterior_shift (e := e.addIndex (i + 1)) hf p H p.r] at h
  obtain ⟨⟨o, ho, hv, hu⟩, hread⟩ := h
  refine ⟨?_, fun o₀ ho₀ hv₀ hu₀ => ?_⟩
  · obtain ⟨a, z, R, x⟩ := o
    rw [ha] at ho
    change a = _ at ho
    subst a
    exact ⟨PlaneTurn.before W V p.ρ z R x, ha₀.symm, (PlaneTurn.valid_turn W V p.ρ z R x).1 hv,
      (PlaneTurn.unforced_turn W V p.ρ z R x).1 hu⟩
  · obtain ⟨a, z, R, x⟩ := o₀
    rw [ha₀] at ho₀
    change a = _ at ho₀
    subst a
    have hv' := (PlaneTurn.valid_turn W V p.ρ z R x).2 hv₀
    have hu' := (PlaneTurn.unforced_turn W V p.ρ z R x).2 hu₀
    have hr := hread (PlaneTurn.after W V p.ρ z R x) ha.symm hv' hu'
    change (PlaneTurn.after W V p.ρ z R x).reads p.q
      (pullAdd (hCap (2 * R)) (PlaneTurn.after W V p.ρ z R x).f
        ((PlaneTurn.after W V p.ρ z R x).correction p.q p.b) (shift _ p.r)) at hr
    rw [PlaneTurn.r_eq p, PlaneTurn.opening_shift W V p.ρ z R x hv₀.2.1 hv₀.2.2.1,
      PlaneTurn.reads_turn] at hr
    exact hr

/-- Replacing the field representative by an integer period shift translates its unique
aligned lift by that same signed number of turns. -/
theorem aligned_add_int {e : PlaneRay} {p : Seed} (hf : reciprocalDisk (e.trace 0) 0 (e.inv 0))
    {i : ℤ} {H : PlaneField} (hi : (e.addIndex i).aligned p H) (j : ℤ) :
    (e.addIndex (i + j)).aligned p (shift H ((j : ℝ) * p.r)) := by
  induction j using Int.induction_on with
  | zero => simpa [N25_2Pin.shift_zero] using hi
  | succ n ih =>
    have ht := PlaneTurn.aligned_turn hf p _ _ ih
    rw [N25_2Pin.shift_shift] at ht
    push_cast
    convert ht using 2 <;> push_cast <;> ring
  | pred n ih =>
    have ht : (e.addIndex ((i + (-(n : ℤ) - 1)) + 1)).aligned p
        (shift (shift H (((-(n : ℤ) - 1 : ℤ) : ℝ) * p.r)) p.r) := by
      rw [N25_2Pin.shift_shift]
      convert ih using 2 <;> push_cast <;> ring
    exact aligned_of_turn hf p _ _ ht

/-- For a given integer shift of the field, the aligned index has exactly that shift. -/
theorem aligned_index_add {e : PlaneRay} {p : Seed} (hf : reciprocalDisk (e.trace 0) 0 (e.inv 0))
    (hr : 0 < p.r) {i j k : ℤ} {H : PlaneField} (hi : (e.addIndex i).aligned p H)
    (hj : (e.addIndex j).aligned p (shift H ((k : ℝ) * p.r))) : j = i + k := by
  have h := aligned_height_difference (PlaneTurn.aligned_turn hf p)
    (fun _ _ _ => eq_zero_of_aligned_reciprocal hf) hi hj
  have hreal : ((k : ℤ) : ℝ) = ((j - i : ℤ) : ℝ) := mul_right_cancel₀ hr.ne' h
  have hinteger : k = j - i := by exact_mod_cast hreal
  omega

end IGBlueprint.Lib.N29_1
