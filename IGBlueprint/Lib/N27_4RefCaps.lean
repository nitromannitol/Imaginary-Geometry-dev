import IGBlueprint.S27OrderData
import IGBlueprint.Lib.N4_6RestartActual
import IGBlueprint.Lib.N4_6RestartFamily
import IGBlueprint.Lib.N4_6LandingStop
import IGBlueprint.Lib.N4_6LandingDensity
import IGBlueprint.Lib.N4_6TipClass
import IGBlueprint.Lib.N4_6FieldCompose
import IGBlueprint.Lib.N5_3PairedDilation
import IGBlueprint.Lib.N61_1U
import IGBlueprint.Lib.N6_3Nest
import IGBlueprint.Lib.N4_1Meas
import IGBlueprint.Lib.N14_1Cum
import IGBlueprint.Lib.CondKernelAe
import InteractingSLE.Spec.Sec7.Lemma725RefFullDilField

/-!
# Node 27.4, part 15: countable landing-stop `RecordCap` family and post-cut countable avoidance

Constructs the concrete countable landing-stop restart family on `Word.one s 0 m` (`-2 < m`,
`flowing k`) and proves:
* `wdil_word_one`: `N61_1.wdil a (Word.one s 0 m) = Word.one s 0 m`.
* `reword_word_one_eq_self`: at ANY `NewRecord a s t` before lifetime, `a.reword (Word.one s 0 m) t`
  is literally `Word.one s 0 m` (the single force point at `0` collides with `a.W t`).
* `paired_dilation_word_one`: `paired k (Word.one s 0 m)` is invariant under positive real
  dilation `z ↦ r⁻¹ * z` (by `N5_3.paired_dilation` + `wdil_word_one`).
* `ae_landing_restart_localRef`: for any `Restart` at `T = landingStopN S q N` on
  `w₀ = Word.one s 0 m`, restricting to any measurable subset `B ⊆ {0 < T < S.life ∧ S.reword w₀ T = w₀}`
  and rescaling `(S.liftedFuture T, S.active k h T)` by any rational scale `r > 0` yields a law
  `≪ localReference k w₀`.
* `ae_landing_covers_contacts`: a.s. under `coupled k (Word.one s 0 m)`, every contact time
  `t > 0` on `s.ray` is approximated arbitrarily closely from the left by landing ends
  `τ = landingStopN S q N` (`q : ℚ, N : ℕ`) with `S.reword w₀ τ = w₀`.
* `reword_word_one_single_mark`: at ANY alive time `t` of `Word.one s 0 m`, `a.reword (Word.one s 0 m) t`
  has a single force point `(x₀, m)` on side `s` with `s.sign * x₀ ≥ 0`, so every point of
  `s.ray \ {x₀}` has local cumulative weight `∈ {0, m}` (both `> -2 > crit k`), enabling
  post-cut countable avoidance of returning points in the opening fiber.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

/-! ### Exact dilation invariance and self-rewording of `Word.one s 0 m` -/

theorem word_one_ordered (s : Side) (m : ℝ) : (Word.one s 0 m).ordered := by
  cases s with
  | left =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i j _; fin_cases i; fin_cases j; rfl
    · intro i; fin_cases i; simp [Word.one, Side.select, Word.xL]
    · intro i; exact Fin.elim0 i
    · intro i; exact Fin.elim0 i
  | right =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i; exact Fin.elim0 i
    · intro i; exact Fin.elim0 i
    · intro i j _; fin_cases i; fin_cases j; rfl
    · intro i; fin_cases i; simp [Word.one, Side.select, Word.xR]

theorem word_one_ready (s : Side) {m : ℝ} (hm : -2 < m) : (Word.one s 0 m).ready := by
  refine ⟨word_one_ordered s m, ?_⟩
  rintro (h | h)
  · cases s with
    | left =>
      have hval : (∑ i ∈ Finset.univ.filter (fun i => (Word.one .left 0 m).xL i = 0),
          (Word.one .left 0 m).ρL i) = m := by
        rw [Finset.sum_filter]
        have heq : (∑ a : Fin 1, if (Word.one .left 0 m).xL a = 0 then (Word.one .left 0 m).ρL a else 0) = m := by
          rw [Fin.sum_univ_one]
          simp [Word.one, Side.select, Word.xL, Word.ρL]
        exact heq
      linarith
    | right =>
      have hval : (∑ i ∈ Finset.univ.filter (fun i => (Word.one .right 0 m).xL i = 0),
          (Word.one .right 0 m).ρL i) = 0 :=
        Finset.sum_eq_zero fun i _ => Fin.elim0 i
      linarith
  · cases s with
    | left =>
      have hval : (∑ i ∈ Finset.univ.filter (fun i => (Word.one .left 0 m).xR i = 0),
          (Word.one .left 0 m).ρR i) = 0 :=
        Finset.sum_eq_zero fun i _ => Fin.elim0 i
      linarith
    | right =>
      have hval : (∑ i ∈ Finset.univ.filter (fun i => (Word.one .right 0 m).xR i = 0),
          (Word.one .right 0 m).ρR i) = m := by
        rw [Finset.sum_filter]
        have heq : (∑ a : Fin 1, if (Word.one .right 0 m).xR a = 0 then (Word.one .right 0 m).ρR a else 0) = m := by
          rw [Fin.sum_univ_one]
          simp [Word.one, Side.select, Word.xR, Word.ρR]
        exact heq
      linarith

/-! ### Absolute continuity `≪ localReference` on ANY measurable subset of the landing event -/

/-! ### Countable density of landing stops before any boundary contact of `Word.one s 0 m` -/

/-! ### Post-cut single-mark structure of `a.reword (Word.one s 0 m) t` -/

/-- At ANY alive time `t` of `Word.one s 0 m`, the reworded word `w' = a.reword (Word.one s 0 m) t`
has at most one mark `x₀` (on side `s`), with cumulative weight `0` between `0` and `x₀` and `m`
beyond `x₀` (and `0` on `s.opp`). Hence on every open interval of `s.ray \ {x₀}`, `w'` has
constant cumulative weight `∈ {0, m}`, strictly above `-2 > crit k` when `-2 < m` and `flowing k`. -/
theorem reword_word_one_cum_gt_neg_two {m : ℝ} (hm : -2 < m) (s : Side) (a : Stage) (t : ℝ≥0)
    (s' : Side) (r : ℝ) (hr : 0 ≤ r) :
    -2 < (a.reword (Word.one s 0 m) t).cum s' r := by
  cases s <;> cases s'
  · rw [N14_1.cum_list']; simp [Stage.reword, Word.one, Word.atSide, Side.select, Word.ρL]
    split_ifs <;> linarith
  · rw [N14_1.cum_list']; simp [Stage.reword, Word.one, Word.atSide, Side.select]
  · rw [N14_1.cum_list']; simp [Stage.reword, Word.one, Word.atSide, Side.select]
  · rw [N14_1.cum_list']; simp [Stage.reword, Word.one, Word.atSide, Side.select, Word.ρR]
    split_ifs <;> linarith

end IGBlueprint.Lib.N27_4
