import IGBlueprint.Lib.N63_1FinGo
import IGBlueprint.Lib.N63_1FinPth

/-!
# Node 63.1: the word of the arc of one side

`lau_legal`: the word of the piece launched at the switch of the side `s` is legal. `lau_miss`: its chord misses the fresh shore of the other
side together with its switch.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N63_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N19_1Cor (outS outS_valid half_angle lam_dual_eq)
open IGBlueprint.Lib.N17_1Fin (lam_pos chi_crit crit_gt crit_lt dual_pos')
open InteractingSLE (sleLambda)
open QuantumZipper (chiC)

variable {K : ℝ} {e : Side → ℝ}

theorem dual_flow (hK : narrow K) : flowing (dual K) := ⟨dual_pos' (by linarith [hK.1]), N15_1.dual_lt_four hK.1⟩

/-- The two values of the data. -/
theorem val_cases (hK : narrow K) (he : Dep e) {u : ℝ} (h0 : u ≠ 0) (h1 : ∀ s, u ≠ pos e s) : ∃ s : Side, 0 < s.sign * u ∧
    ((vl K e u = -(s.sign * sleLambda K) ∧ (ft e s ≠ pole → s.sign * u < s.sign * pos e s)) ∨
      (vl K e u = -(s.sign * (sleLambda K * (crit K + 1))) ∧ ft e s ≠ pole ∧ s.sign * pos e s < s.sign * u)) := by
  obtain ⟨s, hs⟩ : ∃ s : Side, 0 < s.sign * u := by
    rcases lt_or_gt_of_ne h0 with h | h
    · exact ⟨.left, show 0 < (-1 : ℝ) * u by linarith⟩
    · exact ⟨.right, show 0 < (1 : ℝ) * u by linarith⟩
  refine ⟨s, hs, ?_⟩
  by_cases hf : ft e s = pole
  · exact Or.inl ⟨val_old hK he hs fun h => absurd hf h, fun h => absurd hf h⟩
  · rcases lt_or_gt_of_ne (fun h => h1 s ((sign_ne' s).1 h) : s.sign * u ≠ s.sign * pos e s) with h2 | h2
    · exact Or.inl ⟨val_old hK he hs fun _ => h2, fun _ => h2⟩
    · exact Or.inr ⟨val_new hK he hf h2, hf, h2⟩

/-- The constants. -/
theorem consts' (hK : narrow K) : ∃ l > 0, sleLambda K = l ∧ lam (dual K) = l * (4 + crit K) / 2 ∧ π / 2 * chi (dual K) = l * (crit K + 2) / 2 ∧
    -2 < crit K ∧ crit K < 0 := by
  have hK0 : 0 < K := by linarith [hK.1]
  have h1 := lam_dual_eq hK0
  have h2 := half_angle hK0
  refine ⟨_, lam_pos hK0, rfl, ?_, ?_, crit_gt hK, crit_lt hK⟩
  · show sleLambda (dual K) = _; rw [h1]; ring
  · show π / 2 * chiC (dual K) = _; rw [h2]; ring

theorem moved_valid {b : Steps} (hb : b.valid) (y : ℝ) : (b.moved y).valid := InteractingSLE.Exist.isPiecewiseConstant_comp_add hb y

theorem lau_eq (s : Side) : lau K e s = ((outS K (wd K e)).moved (pos e s)).word (dual K) 0 s.θ := by
  unfold lau; rw [N47_2Fin.outS_eq]

/-- **The word of the arc is legal.** -/
theorem lau_legal (hK : narrow K) (he : Dep e) {s : Side} (hs : ft e s ≠ pole) : (lau K e s).legal := by
  have hk := dual_flow hK
  obtain ⟨l, hl, e1, e2, e3, hc, hc'⟩ := consts' hK
  rw [lau_eq]
  refine legal_of hk.1 (moved_valid outS_valid _) (F := {-pos e s} ∪ ({pos e .left - pos e s} ∪ {pos e .right - pos e s}))
    ((finite_singleton _).union ((finite_singleton _).union (finite_singleton _))) fun s' t ht hF => ?_
  simp only [mem_union, mem_singleton_iff, not_or] at hF
  obtain ⟨f1, f2, f3⟩ := hF
  have hp := pos_ray he hs
  obtain ⟨s'', h1, h2⟩ := val_cases hK he (u := t + pos e s) (fun h => f1 (by linarith)) (fun r => by
    cases r
    · exact fun h => f2 (by linarith)
    · exact fun h => f3 (by linarith))
  show -lam (dual K) < s'.sign * (vl K e (t + 0 + pos e s) + s.θ * chi (dual K))
  rw [add_zero]
  have e4 : s.θ * chi (dual K) = -s.sign * (l * (crit K + 2) / 2) := by rw [← e3]; unfold Side.θ; ring
  rw [e4, e2]
  rw [e1] at h2
  have n1 : 0 < l * (crit K + 2) := mul_pos hl (by linarith)
  have n2 : 0 < l * -crit K := mul_pos hl (by linarith)
  rcases h2 with ⟨h3, h4⟩ | ⟨h3, h4, h5⟩
  · rw [h3]
    cases s <;> cases s' <;> cases s'' <;> simp only [Side.sign] at hp ht h1 ⊢ <;> first
      | nlinarith
      | (exfalso; have h5 := h4 hs; simp only [Side.sign] at h5; linarith)
  · rw [h3]
    cases s <;> cases s' <;> cases s'' <;> simp only [Side.sign] at hp ht h1 h5 ⊢ <;> nlinarith

/-- **The chord of the arc misses the switch and the fresh shore of the other side.** -/
theorem lau_miss (hK : narrow K) (he : Dep e) {s : Side} (hs : ft e s ≠ pole) (hs' : ft e s.opp ≠ pole) :
    ∀ᵐ c ∂chordal (dual K) (lau K e s), ∀ x : ℝ, s.opp.sign * pos e s.opp ≤ s.opp.sign * x → realPt (x - pos e s) ∉ c.trace := by
  have hk := dual_flow hK
  obtain ⟨l, hl, e1, e2, e3, hc, hc'⟩ := consts' hK
  have hp := pos_ray he hs
  have hp' := pos_ray he hs'
  have ha : 0 < s.opp.sign * pos e s.opp - s.opp.sign * pos e s := by
    cases s <;> simp only [Side.sign, Side.opp] at hp hp' ⊢ <;> linarith
  have hs2 : ∀ r : Side, r.sign * r.sign = 1 := N7_3Fin.sign_sq
  have hlk : 0 < lam (dual K) := lam_pos hk.1
  have hcum : ∀ r, s.opp.sign * pos e s.opp - s.opp.sign * pos e s ≤ r → (lau K e s).cum s.opp r = avoid (dual K) := fun r hr => by
    rw [lau_eq, cum_of (F := ∅) (A := -(l * crit K / 2)) hk.1 (moved_valid outS_valid _) finite_empty (ha.le.trans hr) (lt_add_one r)
      fun y hy _ => ?_]
    · have hK0 : 0 < K := by linarith [hK.1]
      rw [e2]; unfold avoid dual crit; have := hl.ne'; have := hK0.ne'
      rw [show l * (4 + (K / 2 - 4)) / 2 = l * K / 4 by ring]
      field_simp; ring
    · show s.opp.sign * (vl K e (y + 0 + pos e s) + s.θ * chi (dual K)) = _
      have e4 : s.θ * chi (dual K) = -s.sign * (l * (crit K + 2) / 2) := by rw [← e3]; unfold Side.θ; ring
      rw [add_zero, e4, vl, val_new hK he hs' (by rw [mul_add]; linarith [hy.1]), e1]
      cases s <;> simp only [Side.sign, Side.opp] <;> ring
  filter_upwards [miss_from ⟨hk.1, hk.2.le⟩ (lau_legal hK he hs) ha le_rfl hcum] with c h x hx
  refine h _ ?_
  rw [mul_sub]; linarith

end IGBlueprint.Lib.N63_1Fin
