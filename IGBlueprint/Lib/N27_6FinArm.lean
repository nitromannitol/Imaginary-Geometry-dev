import IGBlueprint.Lib.N27_6FinGap

/-!
# Node 27.6: the arm of a landing ray

The entries of `WallCollar.arm` for a ray of the domain, and `Cut.index`: the terminal index of the arm is the number of turns
at the wall of the corridor plus the deck index.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N27_6Fin

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N28_2Fin
open IGBlueprint.Lib.N24_3Fin hiding back
open IGBlueprint.Lib.N25_6Fin (Alive posAt)
open IGBlueprint.Lib.N27_3K4 (Arc log_read)
open IGBlueprint.Lib.N27_1Fin hiding argOf_diff argOf_arg argOf_im Wall nst mem_H Rig

variable {W : WallCollar} {U : Window} {γ : Ray} {p : Seed} {j : ℤ}

/-- The logarithm of the ray. -/
def lg (U : Window) (γ : Ray) : ℝ → ℂ := deck 0 ∘ Ray.logPath U γ

theorem fromRay_zero : Passage.fromRay U 0 γ p 0 j = (Passage.logLine U γ p 0 j).project 0 := by
  unfold Passage.fromRay; rw [N25_6Fin.around_zero]

theorem arm_I : (W.arm U p γ j).I = Alive U γ := by
  unfold WallCollar.arm; simp only [fromRay_zero]; rfl

theorem arm_offset : (W.arm U p γ j).offset = -0 * p.σ - j * p.r := by
  unfold WallCollar.arm; simp only [fromRay_zero]; rfl

theorem arm_pos (h : Fine U γ) {t : ℝ} (ht : t ∈ Alive U γ) : (W.arm U p γ j).pos t = W.inv (posAt U γ t) := by
  unfold WallCollar.arm; simp only [fromRay_zero, Function.comp]
  show W.inv (Complex.exp (deck j (Ray.logPath U γ t)) + 0) = _
  rw [N29_1.exp_deck, h.walks.exp_logPath ht (h.ne_zero ht), add_zero]

theorem arm_arg (h : Fine U γ) {t u : ℝ} (ht : t ∈ Alive U γ) (hu : u ∈ Alive U γ) :
    (W.arm U p γ j).arg t u = logSecants (Alive U γ) (lg U γ) t u + expTurn (lg U γ t) (lg U γ u) -
      W.turn (W.inv (posAt U γ t)) (W.inv (posAt U γ u)) + j * fullTurn := by
  rw [← arm_pos (W := W) (p := p) (j := j) h ht, ← arm_pos (W := W) (p := p) (j := j) h hu]
  unfold WallCollar.arm; simp only [fromRay_zero]
  show logSecants (Alive U γ) (deck j ∘ Ray.logPath U γ) t u +
    expTurn (deck j (Ray.logPath U γ t)) (deck j (Ray.logPath U γ u)) - _ = _
  rw [N27_5FinHR.secants_deck, N27_5FinHR.turn_deck]
  show _ + (expTurn (lg U γ t) (lg U γ u) + _) - _ = _
  unfold lg
  ring

variable {s x : ℝ} {o : Opening} {n₀ : ℕ} {A : Set ℂ} {G k₀ Q : ℂ → ℂ} {δ x₀ : ℝ}

/-- **The terminal index of the arm.** `n` is the number of turns at the wall, as in `exists_turn`. -/
theorem Cut.index (C : Cut W U γ s x) (h : Fine U γ)
    {v : ℝ → ℂ} {n : ℤ} {y₁ : ℝ} (hQ : Q y₁ = x)
    (hv : ∀ t ∈ Alive U γ, s < t → v t ∈ H ∧ phys ((γ n₀).trace s) o (G (v t)) = posAt U γ t)
    (hn : ∀ᶠ r in late (Alive U γ), rW ((γ n₀).trace s) o G W (v r) ∈ H ∧
      Tendsto (fun w => logSecants (Alive U γ) (lg U γ) r w + expTurn (lg U γ r) (lg U γ w) -
        W.turn (rW ((γ n₀).trace s) o G W (v r)) (rW ((γ n₀).trace s) o G W (v w))) (late (Alive U γ))
          (𝓝 ((Q y₁ - rW ((γ n₀).trace s) o G W (v r)).arg + n * fullTurn))) {j' : ℤ} :
    (W.arm U p γ j).terminalIndex x j' ↔ j' = n + j := by
  have hw := h.walks
  have ho := isOpen_alive hw
  have hNB : (late (Alive U γ)).NeBot := N43_2Fin.neBot_late ⟨s, C.mem⟩ ho
  have hR : ∀ t ∈ Alive U γ, s < t → rW ((γ n₀).trace s) o G W (v t) = W.inv (posAt U γ t) := fun t ht hst => by
    unfold rW; rw [(hv t ht hst).2]
  have hlt := N25_6Fin.late_mem C.mem
  have key : ∀ᶠ r in late (Alive U γ), (W.arm U p γ j).pos r ∈ H ∧ Tendsto ((W.arm U p γ j).arg r) (late (Alive U γ))
      (𝓝 (((x : ℂ) - (W.arm U p γ j).pos r).arg + ((n + j : ℤ) : ℝ) * fullTurn)) := by
    filter_upwards [hn, hlt] with r ⟨h1, h2⟩ hr
    rw [hR r hr.1 hr.2, hQ] at h2
    rw [hR r hr.1 hr.2] at h1
    rw [arm_pos h hr.1]
    refine ⟨h1, ?_⟩
    have h3 := h2.add_const (j * fullTurn)
    have e : ((x : ℂ) - W.inv (posAt U γ r)).arg + ((n + j : ℤ) : ℝ) * fullTurn =
        ((x : ℂ) - W.inv (posAt U γ r)).arg + n * fullTurn + j * fullTurn := by push_cast; ring
    rw [e]
    refine h3.congr' ?_
    filter_upwards [hlt] with w hw'
    rw [arm_arg h hr.1 hw'.1, hR w hw'.1 hw'.2]
  have hlim : Tendsto (W.arm U p γ j).pos (late (W.arm U p γ j).I) (𝓝 (x : ℂ)) := by
    rw [arm_I]
    refine C.lim.congr' ?_
    filter_upwards [hlt] with t ht using (arm_pos h ht.1).symm
  constructor
  · rintro ⟨-, h1⟩
    rw [arm_I] at h1
    obtain ⟨r, ⟨-, a1⟩, -, a2⟩ := (h1.and key).exists
    have h2 := tendsto_nhds_unique a1 a2
    have h3 : ((j' : ℝ) - ((n + j : ℤ) : ℝ)) * fullTurn = 0 := by linarith
    have h4 : fullTurn ≠ 0 := by unfold fullTurn; positivity
    have h5 := sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_right h4)
    exact_mod_cast h5
  · rintro rfl
    refine ⟨hlim, ?_⟩
    rw [arm_I]; exact key

end IGBlueprint.Lib.N27_6Fin
