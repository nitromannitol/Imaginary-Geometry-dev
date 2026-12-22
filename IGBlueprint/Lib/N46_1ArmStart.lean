import IGBlueprint.S29Off
import IGBlueprint.RegularPair
import IGBlueprint.Lib.N28_3ReplicaFamily

/-! 46.1, the start of the two regular rays: at the representative of a field in its own section the integer of
`heightFrom` is zero, so each arm is the off-pole continuation of 29.12 itself; in particular it starts at the label. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set

namespace IGBlueprint.Lib.N46_1

open IGBlueprint

/-- The section integer of a representative is zero. -/
theorem heightFrom_rep {p : Seed} (hr : 0 < p.r) (x : WPField p.r) : heightFrom p x.rep = 0 := by
  have hred : (reduceField p.r x.rep).rep = x.rep := by rw [N21_2.reduce_rep hr]
  have h0 : ∃ j : ℤ, x.rep = shift (reduceField p.r x.rep).rep (j * p.r) :=
    ⟨0, by rw [hred, Int.cast_zero, zero_mul, N21_2.shift_zero]⟩
  have hs : x.rep = shift (reduceField p.r x.rep).rep ((heightFrom p x.rep : ℤ) * p.r) :=
    Classical.epsilon_spec h0
  rw [hred] at hs
  have h := congrArg (fun g : Fld ⊤ => g (unitTest ⊤)) hs
  simp only [N21_2.shift_apply, N21_2.mass_unitTest, mul_one] at h
  have hz : ((heightFrom p x.rep : ℤ) : ℝ) * p.r = 0 := by linarith
  rcases mul_eq_zero.1 hz with hz | hz
  · exact_mod_cast hz
  · exact absurd hz hr.ne'

theorem regularStart_rep {p : Seed} (hr : 0 < p.r) (x : WPField p.r) (u : ℂ) (v : ℝ) :
    regularStart p x.rep u v = offGraph (.plane p.r) p u v x.rep := by
  have hd : deck 0 = id := by
    funext w
    simp [deck]
  unfold regularStart
  dsimp only
  rw [heightFrom_rep hr x, neg_zero, hd, N21_2.reduce_rep hr]
  unfold OffRay.translated
  rw [hd]
  rfl

theorem ae_continuation_start (p : Seed) (hp : p.good) (hq : p.q < 4) (u : ℂ) (v : ℝ)
    (h29 : type_of% @IGBlueprint.n29_12) :
    ∀ᵐ x ∂wpField p.r, (regularStart p x.rep u v).continuation (U := ⊤) p u v x.rep := by
  have hr := N21_2.seed_r_pos hp
  have hfits : (Background.plane p.r).fits p := by
    refine ⟨Or.inr ⟨rfl, rfl, hr⟩, ?_, fun _ => rfl⟩
    change IsConnected (univ : Set ℂ)
    exact isConnected_univ
  have hG := (h29 (.plane p.r) p u v hp hq hfits trivial trivial).1.2
  rw [N28_3.plane_background_law hp] at hG
  have h' := ae_of_ae_map (N21_2.measurable_rep hr).aemeasurable hG
  filter_upwards [h'] with x hx
  rw [regularStart_rep hr x u v]
  exact hx.1

/-- Both arms are off-pole continuations from the label, at the two phases. -/
theorem ae_arms_continuation (p : Seed) (hp : p.good) (hq : p.q < 4) (u : ℂ)
    (h29 : type_of% @IGBlueprint.n29_12) :
    ∀ᵐ x ∂wpField p.r,
      (regularArms p x.rep u).1.continuation (U := ⊤) p u (period p.q / 4) x.rep ∧
      (regularArms p x.rep u).2.continuation (U := ⊤) p u (3 * period p.q / 4) x.rep := by
  filter_upwards [ae_continuation_start p hp hq u (period p.q / 4) h29,
    ae_continuation_start p hp hq u (3 * period p.q / 4) h29] with x h1 h2
  exact ⟨h1, h2⟩

end IGBlueprint.Lib.N46_1
