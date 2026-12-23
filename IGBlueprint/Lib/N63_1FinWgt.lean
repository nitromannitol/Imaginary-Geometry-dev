import IGBlueprint.Lib.N63_1FinLau
import IGBlueprint.Lib.N63_1FinJon
import IGBlueprint.Lib.N63_1FinArs

/-!
# Node 63.1: the weights of the launch word on the old shores

`cum_self`: on the old shore of its own side the arc has total weight zero. `cum_opp`: on the old shore of the other side it has total weight
`-k/2`. `old_real`: the points of an old shore.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N63_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N19_1Cor (outS outS_valid)

variable {K : ℝ} {e : Side → ℝ} {s : Side}

theorem sign_opp (s : Side) : s.opp.sign = -s.sign := by cases s <;> simp [Side.sign, Side.opp]

theorem sign_mul (s : Side) : s.sign * s.sign = 1 := by cases s <;> simp [Side.sign]

theorem abs_side {y : ℝ} (h : 0 < s.sign * y) : |y| = s.sign * y := by
  cases s
  · have h : 0 < (-1 : ℝ) * y := h
    show |y| = (-1 : ℝ) * y
    rw [abs_of_neg (by linarith)]; ring
  · have h : 0 < (1 : ℝ) * y := h
    show |y| = (1 : ℝ) * y
    rw [abs_of_pos (by linarith)]; ring

/-- **The weight on the old shore of the same side.** -/
theorem cum_self (hK : narrow K) (he : Dep e) (hs : ft e s ≠ pole) {y : ℝ} (h1 : 0 < s.opp.sign * y) (h2 : 0 < s.sign * (y + pos e s)) :
    (lau K e s).cum s.opp |y| = 0 := by
  have hk := dual_flow hK
  obtain ⟨l, hl, e1, e2, e3, hc, hc'⟩ := consts' hK
  have hp := pos_ray he hs
  have hso := sign_opp s
  rw [abs_side h1, lau_eq, cum_of (F := ∅) (A := l * (4 + crit K) / 2) hk.1 (moved_valid outS_valid _) finite_empty h1.le
    (t' := s.sign * pos e s) (by rw [hso]; linarith) fun x hx _ => ?_]
  · rw [e2, div_self (by nlinarith), sub_self]
  · show s.opp.sign * (vl K e (x + 0 + pos e s) + s.θ * chi (dual K)) = _
    have e4 : s.θ * chi (dual K) = -s.sign * (l * (crit K + 2) / 2) := by rw [← e3]; unfold Side.θ; ring
    have h3 : 0 < s.opp.sign * x := h1.trans hx.1
    have h4 := hx.2
    rw [hso] at h3 h4
    rw [add_zero, e4, vl, val_old hK he (s := s) (by rw [mul_add]; linarith) (fun _ => by rw [mul_add]; linarith), e1, hso]
    linear_combination (l + l * (crit K + 2) / 2) * sign_mul s

/-- **The weight on the old shore of the other side.** -/
theorem cum_opp (hK : narrow K) (he : Dep e) (hs : ft e s ≠ pole) {y : ℝ} (h1 : 0 < s.opp.sign * (y + pos e s))
    (h2 : ft e s.opp ≠ pole → s.opp.sign * (y + pos e s) < s.opp.sign * pos e s.opp) : (lau K e s).cum s.opp |y| = -(dual K / 2) := by
  have hk := dual_flow hK
  obtain ⟨l, hl, e1, e2, e3, hc, hc'⟩ := consts' hK
  have hp := pos_ray he hs
  have hso := sign_opp s
  have hy : 0 < s.opp.sign * y := by rw [mul_add] at h1; rw [hso] at h1 ⊢; linarith
  obtain ⟨t', ht', h3⟩ : ∃ t' > s.opp.sign * y, ft e s.opp ≠ pole → t' ≤ s.opp.sign * pos e s.opp - s.opp.sign * pos e s := by
    by_cases h : ft e s.opp = pole
    · exact ⟨_, lt_add_one _, fun h' => absurd h h'⟩
    · exact ⟨s.opp.sign * pos e s.opp - s.opp.sign * pos e s, by have := h2 h; rw [mul_add] at this; show _ < _; linarith, fun _ => le_rfl⟩
  rw [abs_side hy, lau_eq, cum_of (F := ∅) (A := l * crit K / 2) hk.1 (moved_valid outS_valid _) finite_empty hy.le ht' fun x hx _ => ?_]
  · have hK0 : 0 < K := by linarith [hK.1]
    rw [e2]; unfold dual crit; have := hl.ne'; have := hK0.ne'
    rw [show l * (4 + (K / 2 - 4)) / 2 = l * K / 4 by ring]
    field_simp; ring
  · show s.opp.sign * (vl K e (x + 0 + pos e s) + s.θ * chi (dual K)) = _
    have e4 : s.θ * chi (dual K) = -s.sign * (l * (crit K + 2) / 2) := by rw [← e3]; unfold Side.θ; ring
    rw [add_zero, e4, vl, val_old hK he (s := s.opp) (by rw [mul_add] at h1 ⊢; linarith [hx.1]) (fun h => by rw [mul_add]; linarith [hx.2, h3 h]), e1, hso]
    linear_combination (-l + l * (crit K + 2) / 2) * sign_mul s

theorem open_tr (c : Curve) : c.openTrace ⊆ c.trace := by
  rintro _ ⟨t, ht, rfl⟩; exact ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩

theorem sign_inj {x y : ℝ} (h : s.sign * x = s.sign * y) : x = y := mul_left_cancel₀ (N7_3Fin.sign_ne s) h

theorem rp_zero : realPt 0 = pt 0 := N7_3Fin.realPt_zero

/-- **The points of an old shore.** -/
theorem old_real (he : Dep e) {p : Sph} (hp : p ∈ (olS e s).openTrace) :
    ∃ x : ℝ, realPt x = p ∧ 0 < s.sign * x ∧ (ft e s ≠ pole → s.sign * x < s.sign * pos e s) := by
  by_cases hs : ft e s = pole
  · have h1 : olS e s = alongRay s := by unfold olS; rw [hs, through_pole]
    rw [h1] at hp
    obtain ⟨n1, n2⟩ := ends_not (N7_3Fin.alongRay_simple s)
    have h2 : p ∈ (alongRay s).trace := open_tr _ hp
    rw [N7_3Fin.alongRay_trace] at h2
    rcases h2 with rfl | ⟨x, hx, rfl⟩
    · exact absurd (N14_1.alongRay_finish s ▸ hp) n2
    · refine ⟨x, rfl, lt_of_le_of_ne hx fun h => n1 ?_, fun h => absurd hs h⟩
      have h3 : x = 0 := sign_inj (s := s) (by rw [mul_zero]; exact h.symm)
      rw [N7_4Fin.alongRay_start, ← rp_zero, ← h3]; exact hp
  · have hp' := pos_ray he hs
    obtain ⟨o1, o2, o3, o4⟩ := old_facts hp'
    have eo : olS e s = (alongRay s).through {realPt (pos e s)} := by unfold olS; rw [ft_eq hs]
    rw [eo] at hp
    obtain ⟨n1, n2⟩ := ends_not o1
    have h2 := open_tr _ hp
    rw [o4] at h2
    obtain ⟨x, ⟨h3, h4⟩, rfl⟩ := h2
    rw [o2] at n1; rw [o3] at n2
    refine ⟨x, rfl, lt_of_le_of_ne h3 fun h => n1 ?_, fun _ => lt_of_le_of_ne h4 fun h => n2 ?_⟩
    · have h5 : x = 0 := sign_inj (s := s) (by rw [mul_zero]; exact h.symm)
      rw [← rp_zero, ← h5]; exact hp
    · rw [show realPt x = realPt (pos e s) from congrArg _ (sign_inj h)] at hp; exact hp

end IGBlueprint.Lib.N63_1Fin
