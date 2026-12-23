import IGBlueprint.Lib.N46_2FinLocG
import IGBlueprint.Lib.N29_16FinMap
import IGBlueprint.Lib.N40_3FinWall

/-!
# Node 53.1, `HitStep`: the arms of a raised field

`start_raise`: the regular ray of height `v` of a field raised by `c` is the regular ray of height `v + c` modulo the period, up to the clock.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N46_2Fin (Arcy ae_graph cont_deck start_shift front_translated arcy_translated arcy_of_cont deck_add' same_translated sample_eq)
open IGBlueprint.Lib.N29_16Fin (read_shift read_period cont_congr)

variable {p : Seed} {K : ℝ}

/-- A raised field moves the height. -/
theorem cont_raise {a : OffRay} {u : ℂ} {v v' c : ℝ} {h : PlaneField} (m : ℤ) (e : v + c = v' + m * (N28_4Fin.sd p.q).r)
    (ha : a.continuation p u v (shift h c)) : a.continuation p u v' h :=
  cont_congr (fun d hd z l => by rw [read_shift hd, e, read_period]) ha

/-- **The regular rays of a raised field.** -/
theorem start_raise (hp : p.good) (hk : p.q < 4) (u : ℂ) {v v' c : ℝ} (m : ℤ) (e : v + c = v' + m * (N28_4Fin.sd p.q).r) :
    ∀ᵐ h ∂wpField p.r, ∀ n : ℤ, Arcy (regularStart p (shift h.rep (n * p.r)) u v') ∧
      Arcy (regularStart p (shift (shift h.rep (n * p.r)) c) u v) ∧
      (regularStart p (shift (shift h.rep (n * p.r)) c) u v).sample = (regularStart p (shift h.rep (n * p.r)) u v').sample := by
  have hr := N21_2.seed_r_pos hp
  obtain ⟨F, hG, y, -, h1⟩ := ae_graph p hp hk u v'
  obtain ⟨F', hG', y', -, h2⟩ := ae_graph p hp hk u v
  rw [← N29_1.wpField_map_raise hp c] at h2
  have h3 := ae_of_ae_map (N29_1.measurable_modField_raise hr c).aemeasurable h2
  filter_upwards [h1, h3] with h x1 x2 n
  have a1 := x1.2
  have a2 := x2.2
  obtain ⟨m₀, hm⟩ : ∃ m : ℤ, shift h.rep c = shift (h.raise c).rep (m * p.r) :=
    N21_2.reduce_eq_iff.1 (N21_2.reduce_rep hr (h.raise c))
  have e1 : shift (shift h.rep (n * p.r)) c = shift (h.raise c).rep ((m₀ + n : ℤ) * p.r) := by
    have : shift (shift h.rep (n * p.r)) c = shift (shift h.rep c) (n * p.r) := by
      rw [N25_2Pin.shift_shift, N25_2Pin.shift_shift, add_comm]
    rw [this, hm, N25_2Pin.shift_shift]
    congr 1; push_cast; ring
  rw [e1, start_shift hr, start_shift hr]
  obtain ⟨b1, b2⟩ := a1 (-n)
  obtain ⟨c1, -⟩ := a2 (-(m₀ + n))
  set X := offGraph (.plane p.r) p (deck (-n) u) v' h.rep
  set Q := offGraph (.plane p.r) p (deck (-(m₀ + n)) u) v (h.raise c).rep
  have d1 := cont_deck (N29_12Fin.flowing_of hp hk) c1 m₀
  rw [← hm, deck_add', show m₀ + -(m₀ + n) = -n by ring] at d1
  have d2 := b2 _ (cont_raise m e d1)
  have hX : Arcy (X.translated n) := arcy_translated (arcy_of_cont b1) n
  have hQ : Arcy (Q.translated (m₀ + n)) := arcy_translated (arcy_of_cont c1) _
  refine ⟨hX, hQ, sample_eq hQ hX ?_ ?_⟩
  · show deck (m₀ + n) (Q.u 0) = deck n (X.u 0)
    rw [b1.1.2.1 0 le_rfl, c1.1.2.1 0 le_rfl, deck_add', deck_add', add_neg_cancel, add_neg_cancel]
  · have d3 : X.same Q := by
      unfold OffRay.same at d2 ⊢
      rw [front_translated] at d2; exact d2
    exact same_translated (Eq.symm d3) _ _

end IGBlueprint.Lib.N53_1Fin
