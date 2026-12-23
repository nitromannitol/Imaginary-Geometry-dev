import IGBlueprint.Lib.N30_3FinDefs

/-!
# Node 30.3: the translation of the background field

`turnF` is measurable, its integer `turnN` is measurable, and the translation by `-v` undoes the
translation by `v` on fields in their section.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N30_3Fin

open IGBlueprint IGBlueprint.Lib.N22_1Fin LQGMetric LQGMetric.MarkovHarm LQGMetric.MarkovZB
open IGBlueprint.Lib.N25_2Pin (shift_apply shift_zero shift_shift rep_reduce canon pin_turns
  pin_turns_shift measurable_pin_turns)

variable {b : Background} {p : Seed}

theorem ne_top (hf : b.fits p) : (points b.U).Nonempty := hf.2.1.nonempty

theorem gauge_top (hf : b.fits p) (hU : b.U = ⊤) : b.gauge = .turns p.r := hf.2.2 hU

theorem gauge_proper (hf : b.fits p) (hU : b.U ≠ ⊤) : b.gauge = .absolute := by
  rcases hf.1 with h | h
  · exact h.2.2.2
  · exact absurd h.1 hU

theorem mean_top (hf : b.fits p) (hU : b.U = ⊤) : b.m = 0 := by
  rcases hf.1 with h | h
  · exact absurd hU h.2.1
  · exact h.2.1

theorem fld_add_apply {U : Window} (g k : Fld U) (φ : Test U) : (g + k) φ = g φ + k φ := rfl

theorem fld_smul_apply {U : Window} (a : ℝ) (k : Fld U) (φ : Test U) : (a • k) φ = a * k φ := rfl

/-- The integer of the pinned field. -/
theorem turnN_spec (hp : p.good) (hf : b.fits p) (hU : b.U = ⊤) (v : zsSub (b.U : Set ℂ))
    (g : Fld b.U) : b.gauge.pin (g + p.r • regular b.U v.1) =
      shift (g + p.r • regular b.U v.1) (turnN b p.r v g * p.r) := by
  have h : ∃ j : ℤ, b.gauge.pin (g + p.r • regular b.U v.1) =
      shift (g + p.r • regular b.U v.1) (j * p.r) := by
    rw [gauge_top hf hU, pin_turns (ne_top hf) (N21_3Fin.r_pos hp)]
    exact ⟨_, rfl⟩
  unfold turnN
  rw [ite_eq_left hU]
  exact Classical.epsilon_spec h

theorem turnF_top (hp : p.good) (hf : b.fits p) (hU : b.U = ⊤) (v : zsSub (b.U : Set ℂ))
    (g : Fld b.U) : turnF b p.r v g = b.gauge.pin (g + p.r • regular b.U v.1) :=
  (turnN_spec hp hf hU v g).symm

theorem turnN_proper {r : ℝ} (hU : b.U ≠ ⊤) (v : zsSub (b.U : Set ℂ)) (g : Fld b.U) :
    turnN b r v g = 0 := ite_eq_right hU

theorem turnF_proper {r : ℝ} (hU : b.U ≠ ⊤) (v : zsSub (b.U : Set ℂ)) (g : Fld b.U) :
    turnF b r v g = g + r • regular b.U v.1 := by
  rw [turnF, turnN_proper hU, Int.cast_zero, zero_mul, shift_zero]

theorem measurable_add_const {U : Window} (k : Fld U) : Measurable fun g : Fld U => g + k := by
  refine InteractingSLE.Sobolev.measurable_distOn_iff.2 fun φ => ?_
  exact (InteractingSLE.Sobolev.measurable_distOn_apply φ).add_const _

theorem measurable_turnF (hp : p.good) (hf : b.fits p) (v : zsSub (b.U : Set ℂ)) :
    Measurable (turnF b p.r v) := by
  by_cases hU : b.U = ⊤
  · have h1 : Measurable (b.gauge.pin : Fld b.U → Fld b.U) := by
      rw [gauge_top hf hU]; exact measurable_pin_turns (ne_top hf) (N21_3Fin.r_pos hp)
    have h2 := h1.comp (measurable_add_const (p.r • regular b.U v.1))
    exact (funext fun g => turnF_top hp hf hU v g : turnF b p.r v = _) ▸ h2
  · exact (funext fun g => turnF_proper hU v g : turnF b p.r v = _) ▸ measurable_add_const _

theorem measurable_turnN (hp : p.good) (hf : b.fits p) (v : zsSub (b.U : Set ℂ)) :
    Measurable (turnN b p.r v) := by
  by_cases hU : b.U = ⊤
  · have hr := N21_3Fin.r_pos hp
    have hm := N25_2Pin.mass_unitTest (ne_top hf)
    have h : ∀ g, turnN b p.r v g = ⌊(turnF b p.r v g (unitTest b.U) -
        (g + p.r • regular b.U v.1) (unitTest b.U)) / p.r + 1 / 2⌋ := fun g => by
      have : (turnF b p.r v g (unitTest b.U) - (g + p.r • regular b.U v.1) (unitTest b.U)) / p.r =
          turnN b p.r v g := by
        rw [turnF, shift_apply, hm]; field_simp; ring
      rw [this, N30_2Rec.floor_int_add_half]
    rw [funext h]
    refine Int.measurable_floor.comp (Measurable.add_const (Measurable.div_const ?_ _) _)
    exact ((InteractingSLE.Sobolev.measurable_distOn_apply _).comp (measurable_turnF hp hf v)).sub
      ((InteractingSLE.Sobolev.measurable_distOn_apply _).comp (measurable_add_const _))
  · exact (funext fun g => turnN_proper hU v g : turnN b p.r v = _) ▸ measurable_const

/-- The field is in its section. -/
def Sec (b : Background) (g : Fld b.U) : Prop := b.U = ⊤ → b.gauge.pin g = g

theorem ae_sec (hp : p.good) (hf : b.fits p) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h : Ω → Fld b.U} (hh : Measurable h) (hl : P.map h = b.law) :
    ∀ᵐ x ∂P, Sec b (h x) := by
  by_cases hU : b.U = ⊤
  · obtain ⟨U, m, G⟩ := b
    obtain rfl : U = ⊤ := hU
    obtain rfl : m = 0 := mean_top hf rfl
    obtain rfl : G = .turns p.r := gauge_top hf rfl
    filter_upwards [N25_1Fin.pinned_of_law (N21_3Fin.r_pos hp) hh hl] with x hx _
    exact hx
  · exact ae_of_all _ fun x h => absurd h hU

theorem regular_neg {U : Window} (v : zsSub (U : Set ℂ)) :
    regular U (-v).1 = -regular U v.1 := by
  refine N25_2Pin.fld_ext fun φ => ?_
  show _ = -(regular U v.1 φ)
  rw [N26_1Fin.regular_zs ((-v).2.1.continuous), N26_1Fin.regular_zs v.2.1.continuous,
    ← integral_neg]
  exact integral_congr_ae (ae_of_all _ fun z => by
    show (-v.1 z) * φ z = -(v.1 z * φ z); ring)

/-- The translation by `-v` undoes the translation by `v`. -/
theorem turnF_neg (hp : p.good) (hf : b.fits p) (v : zsSub (b.U : Set ℂ)) {g : Fld b.U}
    (hg : Sec b g) : turnF b p.r (-v) (turnF b p.r v g) = g := by
  by_cases hU : b.U = ⊤
  · rw [turnF_top hp hf hU, regular_neg]
    have e : turnF b p.r v g + p.r • -regular b.U v.1 = shift g (turnN b p.r v g * p.r) := by
      refine N25_2Pin.fld_ext fun φ => ?_
      rw [turnF, fld_add_apply, shift_apply, shift_apply, fld_add_apply, fld_smul_apply,
        fld_smul_apply]
      show _ + p.r * -(regular b.U v.1 φ) = _
      ring
    rw [e]
    have h1 := hg hU
    rw [gauge_top hf hU] at h1 ⊢
    rw [pin_turns_shift (ne_top hf) (N21_3Fin.r_pos hp)]
    exact h1
  · rw [turnF_proper hU, turnF_proper hU, regular_neg, smul_neg, add_neg_cancel_right]

end IGBlueprint.Lib.N30_3Fin
