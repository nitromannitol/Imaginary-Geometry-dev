import IGBlueprint.Lib.N29_2Drift
import IGBlueprint.Lib.N29_1Dyadic

set_option autoImplicit false
noncomputable section

open Filter MeasureTheory Set Topology

namespace IGBlueprint.Lib.N29_2

open IGBlueprint N29_1

/-- The integer removed when adding a real constant in the canonical height section. -/
def angleOffset (p : Seed) (d : ℝ) (h : WPField p.r) : ℤ :=
  ⌊(shift h.rep d (unitTest ⊤)) / p.r⌋

theorem rep_raise_shift {p : Seed} (hp : p.good) (d : ℝ) (h : WPField p.r) :
    shift (h.raise d).rep ((angleOffset p d h : ℝ) * p.r) = shift h.rep d := by
  rw [ModField.raise, N21_2.rep_reduce (N21_2.seed_r_pos hp), N21_2.canon, N25_2Pin.shift_shift]
  change shift (shift h.rep d) (((-angleOffset p d h : ℤ) : ℝ) * p.r + (angleOffset p d h : ℝ) * p.r) = _
  rw [Int.cast_neg, neg_mul, neg_add_cancel, N25_2Pin.shift_zero]

theorem canonical_height_raise {p : Seed} (hp : p.good) (d : ℝ) (h : WPField p.r) :
    (h.raise d).rep (unitTest ⊤) / p.r = h.rep (unitTest ⊤) / p.r + d / p.r - (angleOffset p d h : ℝ) := by
  have he := congrArg (fun g : PlaneField => g (unitTest ⊤)) (rep_raise_shift hp d h)
  simp only [N21_2.shift_apply, N21_2.mass_unitTest, mul_one] at he
  field_simp [(N21_2.seed_r_pos hp).ne']
  linarith

theorem properLine_deck {f : ℝ → ℂ} (hf : ProperLine f) (j : ℤ) : ProperLine (deck j ∘ f) := by
  have hreal : Complex.re ∘ (deck j ∘ f) = Complex.re ∘ f := by
    funext s
    simp [Function.comp_def, deck, Complex.mul_re]
  refine ⟨hf.cont.add continuous_const, fun _ _ h => hf.inj (add_right_cancel h), ?_, ?_⟩
  · rw [hreal]; exact hf.lo
  · rw [hreal]; exact hf.hi

/-- The order of a fixed pair on the field quotient cannot be deterministically downward
when the actual height increment is positive. The canonical-section offset accounts for
which deck of the second normalized line is used. -/
theorem no_downward_order_of_positive_height {p : Seed} (hp : p.good) (d : ℝ) (hd : 0 < d)
    (L : WPField p.r → ℝ → ℂ) (hLm : ∀ q : ℚ, Measurable fun h => L h q)
    (hprop : ∀ᵐ h ∂wpField p.r, ProperLine (L h)) :
    ¬ (∀ᵐ h ∂wpField p.r, Above (deck (angleOffset p d h) ∘ L (h.raise d)) (L h)) := by
  have hr := N21_2.seed_r_pos hp
  have hwp : IsWPField (wpField p.r) := Classical.epsilon_spec (N21_2.existsUnique_isWPField_seed hp).exists
  haveI := hwp.1
  let T := fun h : WPField p.r => h.raise d
  have hT : MeasurePreserving T (wpField p.r) (wpField p.r) :=
    ⟨measurable_modField_raise hr d, wpField_map_raise hp d⟩
  let u := fun h : WPField p.r => h.rep (unitTest ⊤) / p.r
  have hu : Measurable u := ((LQGMetric.measurable_distOn_apply (unitTest ⊤)).comp
    (N21_2.measurable_rep hr)).div_const _
  let k := angleOffset p d
  let G := fun h => deck (k h) ∘ L (T h)
  have hpropT : ∀ᵐ h ∂wpField p.r, ProperLine (L (T h)) :=
    ae_of_ae_map hT.measurable.aemeasurable (by rwa [hT.map_eq])
  have hG : ∀ᵐ h ∂wpField p.r, ProperLine (G h) := hpropT.mono fun h hh => properLine_deck hh (k h)
  refine no_downward_order_of_height_class_shift hT (c := fullTurn) (d := d/p.r)
    (by unfold fullTurn; positivity) (div_pos hd hr) L G hLm u hu k
    (Eventually.of_forall (canonical_height_raise hp d)) hprop hG (Eventually.of_forall fun h => ?_)
  change range (deck (k h) ∘ L (T h)) = _
  rw [range_comp]
  congr 1
  funext z
  simp only [deck, Complex.ofReal_mul, Complex.ofReal_intCast]
  ring

end IGBlueprint.Lib.N29_2
