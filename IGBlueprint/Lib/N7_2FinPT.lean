import IGBlueprint.Lib.N7_2FinMap
import IGBlueprint.Lib.N7_2FinEnds

/-!
# Node 7.2: the turned profile

The protected word of `p.turned` is the exchanged word of the protected word of `p`, and the
logarithm of the density of `p.turned` on the exchanged curve is the one of `p` up to the powers
`resE` of the protected increments.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N7_2Fin

open IGBlueprint IGBlueprint.Lib

variable {p : Profile} {k : ℝ}

theorem turned_req (p : Profile) (t : Side) : p.turned.required t ↔ p.required t.opp := by
  unfold Profile.required Profile.turned
  rcases h : p.one with _ | s
  · simp
  · cases s <;> cases t <;> simp [Side.opp]

theorem turned_valid (hp : p.valid) : p.turned.valid := by
  refine ⟨fun s => valid_flip (hp.1 s.opp), fun h => hp.2 fun h' => h ?_⟩
  show p.one.map Side.opp = none
  rw [h']; rfl

theorem WP_turned {t : Side} (h : p.required t.opp) : WP p.turned t = (WP p t.opp).flip := by
  rw [WP_req ((turned_req p t).2 h), WP_req h]; rfl

theorem gP_turned (p : Profile) (k : ℝ) (t : Side) (x : ℝ) :
    gP p.turned k abs t (-x) = gP p k abs t.opp x := by
  unfold gP
  simp only [turned_req, abs_neg]
  rfl

theorem side_turned (hp : p.valid) (t : Side) :
    sideW (WP p.turned t) t (gP p.turned k abs t) =
      (shpP p hp).turn.side (turnV (valP p hp k abs)) t := by
  have h2 : turnV (valP p hp k abs) t 0 = gP p k abs t.opp (vW (WP p t.opp) (Fin.last _)) := by
    show valP p hp k abs t.opp (Fin.rev 0) = _
    rw [Fin.rev_zero]; rfl
  by_cases h : p.required t.opp
  · have h1 := sideW_flip (WP_valid hp t.opp) t.opp (gP p.turned k abs t)
    rw [opp_opp] at h1
    rw [WP_turned h, h1]
    unfold Shp.side
    rw [h2, gP_turned]
    congr 1
    refine congrArg List.ofFn (funext fun i => ?_)
    rw [gP_turned, gP_turned]
    rfl
  · have h3 : ¬ p.turned.required t := fun h' => h ((turned_req p t).1 h')
    have hE : IsEmpty (Fin ((shpP p hp).n t.opp)) := empty_of hp h
    have h0 : (shpP p hp).n t.opp = 0 := by
      rcases Nat.eq_zero_or_pos ((shpP p hp).n t.opp) with h' | h'
      · exact h'
      · exact hE.elim ⟨0, h'⟩
    have h4 : List.ofFn (fun i => ((shpP p hp).turn.x t i, jmp (turnV (valP p hp k abs) t) i)) = [] :=
      List.ofFn_eq_nil_iff.2 h0
    rw [WP_not h3]
    unfold Shp.side
    rw [h2, h4]
    have hr : p.turned.r = p.r := rfl
    simp [sideW, gP, h, h3, Wall.constant, hr]

/-- **The protected word of the turned profile.** -/
theorem protected_turned (hp : p.valid) :
    (shpP p.turned (turned_valid hp)).word (valP p.turned (turned_valid hp) k abs) =
      (shpP p hp).turn.word (turnV (valP p hp k abs)) := by
  unfold Shp.word
  rw [side_sideW, side_sideW, side_turned hp, side_turned hp]

theorem res_val (hp : p.valid) (c : Curve) (s : Side) :
    resE k c ((shpP p hp).x s) (valP p hp k abs s) =
      resE k c (xW (WP p s) s) (fun j => |vW (WP p s) j|) := by
  by_cases h : p.required s
  · refine Finset.sum_congr rfl fun i _ => ?_
    have : jmp (valP p hp k abs s) i = jmp (fun j => |vW (WP p s) j|) i := by
      simp only [jmp, valP, gP, h, ite_true]
      exact add_sub_add_left_eq_sub _ _ _
    rw [this]; rfl
  · have h1 : IsEmpty (Fin (WP p s).steps.length) := empty_of hp h
    have h2 := empty_of hp h
    unfold resE
    rw [Finset.sum_of_isEmpty, Finset.sum_of_isEmpty]

theorem facE_turned (hk : k ≠ 0) (hp : p.valid) {c : Curve} (hs : c.Simple) (hc : halfChord c)
    (t : Side) (hN : p.required t.opp → Nrm c t.opp) :
    facE k (changeEnds c) (WP p.turned t) t = facE k c (WP p t.opp) t.opp -
      resE k c ((shpP p hp).x t.opp) (valP p hp k abs t.opp) := by
  by_cases h : p.required t.opp
  · have hu := WP_valid hp t.opp
    rw [WP_turned h, res_val]
    set u := WP p t.opp
    have key : ∀ g : ℝ → ℝ, lamE k (changeEnds c) (xW u.flip t) (fun j => g (vW u.flip j)) =
        lamE k c (xW u t.opp) (fun j => g (-vW u j)) +
          resE k c (xW u t.opp) (fun j => g (-vW u j)) := fun g => by
      have h1 := lamE_flip hu k (changeEnds c) t.opp g
      rw [opp_opp] at h1
      rw [h1]
      exact raw_lam hk (hN h) hs hc (xW_mem hu t.opp) (fun j => g (-vW u j))
    have k1 := key id
    have k2 := key abs
    simp only [id, abs_neg] at k1 k2
    unfold facE
    rw [k2, show lamE k (changeEnds c) (xW u.flip t) (vW u.flip) = _ from k1, lam_neg hk, res_neg]
    ring
  · have h3 : ¬ p.turned.required t := fun h' => h ((turned_req p t).1 h')
    have h1 : IsEmpty (Fin (WP p t.opp).steps.length) := empty_of hp h
    have h2 : IsEmpty (Fin (WP p.turned t).steps.length) := empty_of (turned_valid hp) h3
    have h4 := empty_of hp h
    unfold facE resE
    rw [lamE_empty, lamE_empty, lamE_empty, lamE_empty, Finset.sum_of_isEmpty]
    ring

/-- The powers of both shores. -/
def resB (k : ℝ) (c : Curve) (S : Shp) (σ : Vals S) : ℝ :=
  resE k c (S.x .left) (σ .left) + resE k c (S.x .right) (σ .right)

/-- **The density of the turned profile.** -/
theorem denE_turned (hk : k ≠ 0) (hp : p.valid) {c : Curve} (hs : c.Simple) (hc : halfChord c)
    (hN : ∀ s, p.required s → Nrm c s) :
    denE k p.turned (changeEnds c) = denE k p c - resB k c (shpP p hp) (valP p hp k abs) := by
  unfold denE resB
  rw [facE_turned hk hp hs hc .left (hN _), facE_turned hk hp hs hc .right (hN _)]
  simp only [Side.opp]
  ring

/-- The exponents of the density after the exchange. -/
theorem dE_turned (hk : k ≠ 0) {S : Shp} (σ τ : Vals S) :
    ∃ κ : ℝ, ∀ c : Curve, c.Simple → halfChord c → (∀ s, Nrm c s ∨ σ s = τ s) →
      dE k (changeEnds c) S.turn (turnV σ) (turnV τ) =
        dE k c S σ τ + (resB k c S τ - resB k c S σ) + κ := by
  have key : ∀ t : Side, ∃ κ : ℝ, ∀ c : Curve, c.Simple → halfChord c →
      (Nrm c t.opp ∨ σ t.opp = τ t.opp) →
      tE k (changeEnds c) S.turn t (turnV τ) - tE k (changeEnds c) S.turn t (turnV σ) =
        (tE k c S t.opp τ - tE k c S t.opp σ) +
          (resE k c (S.x t.opp) (τ t.opp) - resE k c (S.x t.opp) (σ t.opp)) + κ := by
    intro t
    by_cases he : σ t.opp = τ t.opp
    · refine ⟨0, fun c _ _ _ => ?_⟩
      have h1 : turnV σ t = turnV τ t := funext fun j => congrFun he _
      simp only [tE, h1, he, sub_self, add_zero]
    · obtain ⟨κ₁, h1⟩ := tE_turn (t := t) hk σ
      obtain ⟨κ₂, h2⟩ := tE_turn (t := t) hk τ
      refine ⟨κ₂ - κ₁, fun c hs hc hN => ?_⟩
      have hN' : Nrm c t.opp := hN.resolve_right he
      rw [h1 c hN' hs hc, h2 c hN' hs hc]
      ring
  obtain ⟨κ₁, h1⟩ := key .left
  obtain ⟨κ₂, h2⟩ := key .right
  refine ⟨κ₁ + κ₂, fun c hs hc hN => ?_⟩
  unfold dE resB
  rw [h1 c hs hc (hN _), h2 c hs hc (hN _)]
  simp only [Side.opp]
  ring

end IGBlueprint.Lib.N7_2Fin
