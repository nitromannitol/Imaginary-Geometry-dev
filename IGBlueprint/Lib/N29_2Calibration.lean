import IGBlueprint.Lib.N29_1AlignmentOrbit

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N29_1

open IGBlueprint

/-- The bank limit in any valid unforced opening of the base lift records the height of the
aligned deck index. -/
theorem bankLimit_of_aligned_index {e : PlaneRay} {p : Seed} {H : PlaneField} {o : Opening}
    (hf : reciprocalDisk (e.trace 0) 0 (e.inv 0)) (ho : o.a = e.lifted p.ρ 0)
    (hv : o.valid) (hu : o.unforced) {j : ℤ} (hj : (e.addIndex j).aligned p H) :
    Tendsto (fun n => openingPullback e p o H (bankTest _ (bumpIn o.interval) n))
      atTop (𝓝 (o.word.heights p.q o.x + (j : ℝ) * p.r)) := by
  let k := openingPullback e p o H
  have hz : e.addIndex 0 = e := by cases e; simp [PlaneRay.addIndex]
  have hal := aligned_add_int hf hj (-j)
  rw [add_neg_cancel, hz] at hal
  have hread := hal.2 o ho hv hu
  change o.reads p.q (openingPullback e p o (shift H (((-j : ℤ) : ℝ) * p.r))) at hread
  rw [openingPullback_shift H _ hf ho hv] at hread
  refine (hread.add_const ((j : ℝ) * p.r)).congr' ?_
  filter_upwards [BankTest.eventually_mass_bankTest hv] with n hn
  change (shift k (((-j : ℤ) : ℝ) * p.r)) (bankTest _ (bumpIn o.interval) n) + (j : ℝ) * p.r =
    k (bankTest _ (bumpIn o.interval) n)
  rw [N25_2Pin.shift_apply, hn, mul_one]
  push_cast
  ring

/-- Measurable bank evaluations in one measurable choice of valid opening suffice to select
an existing aligned integer. -/
theorem exists_measurable_index_of_bankTests {Ω : Type} [MeasurableSpace Ω] {p : Seed}
    (hr : 0 < p.r) (e : Ω → PlaneRay) (H : Ω → PlaneField) (o : Ω → Opening)
    (hmean : Measurable fun ω => (o ω).word.heights p.q (o ω).x)
    (htests : ∀ n : ℕ, Measurable fun ω =>
      openingPullback (e ω) p (o ω) (H ω) (bankTest _ (bumpIn (o ω).interval) n)) :
    ∃ J : Ω → ℤ, Measurable J ∧ ∀ ω, reciprocalDisk ((e ω).trace 0) 0 ((e ω).inv 0) →
      (o ω).a = (e ω).lifted p.ρ 0 → (o ω).valid → (o ω).unforced →
      ∀ j : ℤ, ((e ω).addIndex j).aligned p (H ω) → J ω = j := by
  let M := fun ω => limUnder atTop fun n : ℕ =>
    openingPullback (e ω) p (o ω) (H ω) (bankTest _ (bumpIn (o ω).interval) n)
  have hm : Measurable M := (StronglyMeasurable.limUnder fun n => (htests n).stronglyMeasurable).measurable
  refine ⟨fun ω => ⌊(M ω - (o ω).word.heights p.q (o ω).x) / p.r⌋,
    ((hm.sub hmean).div measurable_const).floor, ?_⟩
  intro ω hf ho hv hu j hj
  have he : M ω = (o ω).word.heights p.q (o ω).x + (j : ℝ) * p.r :=
    (bankLimit_of_aligned_index hf ho hv hu hj).limUnder_eq
  change ⌊(M ω - (o ω).word.heights p.q (o ω).x) / p.r⌋ = j
  rw [he, add_sub_cancel_left, mul_div_cancel_right₀ _ hr.ne', Int.floor_intCast]

end IGBlueprint.Lib.N29_1
