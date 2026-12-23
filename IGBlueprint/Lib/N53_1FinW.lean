import IGBlueprint.Lib.N53_1FinWArm

/-!
# Node 53.1: the step `LandStep`

`landStep`: for a label in the band between the two walls of a section, arm 1 runs from some time on along the lower wall and arm 2 along the upper
wall. No other step is used.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_5Fin (Below)
open IGBlueprint.Lib.N29_11Fin (sd1)
open IGBlueprint.Lib.N40_2Rep (sector_q_lt)
open IGBlueprint.Lib.N46_2Fin (start_shift deck_add')
open IGBlueprint.Lib.N48_4Fin (deck_neg')

variable {p : Seed}

/-- Two ordered lines, seen from the lower and from the upper one. -/
theorem bdp_of_below {f g : ℝ → ℂ} (hf : ProperLine f) (hg : ProperLine g) (h : Below f g) : Bdp f g .left ∧ Bdp g f .right :=
  ⟨⟨hf, hg, h.1, h.2⟩, ⟨hg, hf, h.2, h.1⟩⟩

/-- A tail on another sheet. -/
theorem Tl.sheet {x f : ℝ → ℂ} {t : ℝ} {σ : ℝ → ℝ} (h : Tl x f t σ) (n : ℤ) : Tl (deck n ∘ x) (deck n ∘ f) t σ :=
  ⟨h.cont, h.mono, h.top, fun s hs => congrArg (deck n) (h.eq s hs)⟩

/-- The two walls of the section of the representative. -/
theorem walls_ord {g : PlaneField} (L : Lns p g) : ProperLine (ln p (π / 2) g 0).pos ∧ ProperLine (ln p (3 * π / 2) g 0).pos ∧
    Below (ln p (π / 2) g 0).pos (ln p (3 * π / 2) g 0).pos := by
  have e1 : ang 0 = π / 2 := by unfold ang; simp
  have e2 : ang (0 + 1) = 3 * π / 2 := by unfold ang; push_cast; ring
  have h1 := L.line 0
  have h2 := L.line (0 + 1)
  have h3 := L.next 0
  rw [e1] at h1 h3
  rw [e2] at h2 h3
  exact ⟨h1, h2, h3⟩

/-- An arm in a section, from the ray in the section of the representative. -/
theorem arm_sheet (hr : 0 < p.r) (h : WPField p.r) (n j : ℤ) (u : ℂ) {c θ : ℝ} (hc : c = θ * p.σ) {f g : ℝ → ℂ} (hg : g = deck n ∘ f)
    (H : ∃ t ≥ 0, ∃ σ, Tl (offGraph (.plane p.r) p (deck (-n + j) u) (θ * p.σ) h.rep).u f t σ) :
    ∃ t ≥ 0, ∃ σ, Tl (regularStart p (shift h.rep (n * p.r)) (deck j u) c).u g t σ := by
  obtain ⟨t, h1, σ, T⟩ := H
  refine ⟨t, h1, σ, ?_⟩
  rw [start_shift hr, deck_add', hc, hg]
  exact T.sheet n

/-- **The arms of a label in the band end on its two walls.** -/
theorem landStep : LandStep := by
  intro K p v hK hp hv
  have hr := N21_2.seed_r_pos hp.2.2.1
  have hP : period p.q = 2 * π * p.σ := rfl
  filter_upwards [arm_lands hp (θ := π / 2) (θ' := 3 * π / 2) .left (by simp only [Side.sign]; ring) v.log,
    arm_lands hp (θ := 3 * π / 2) (θ' := π / 2) .right (by simp only [Side.sign]; ring) v.log,
    N48_6Fin.realStep K p hK hp, lns_ae hp] with h a1 a2 a3 a4 n j hj
  obtain ⟨s1, s2⟩ := a3.shf n
  have L := a4 0
  rw [Int.cast_zero, zero_mul, N25_2Pin.shift_zero] at L
  obtain ⟨l1, l2, hb⟩ := walls_ord L
  obtain ⟨B1, B2⟩ := bdp_of_below l1 l2 hb
  have hcpt := (a3.shape.2.2.2.2.2.2 hK.2).2
  -- the label in the section of the representative
  have hd : deck j v.log = deck n (deck (-n + j) v.log) := by rw [← deck_add', deck_neg']
  have hu : deck (-n + j) v.log ∈ upSet (ln p (π / 2) h.rep 0).pos ∩ downSet (ln p (3 * π / 2) h.rep 0).pos := by
    rw [hd] at hj
    exact ⟨((s1.sides l1 _).1).1 hj.1, ((s2.sides l2 _).2).1 hj.2⟩
  have hcpt' : ∀ U, IsComp (sd1 (ln p (3 * π / 2) h.rep 0).pos .right ∩ sd1 (ln p (π / 2) h.rep 0).pos Side.right.opp) U →
      IsCompact (closure U) := fun U hU => by
    rw [inter_comm] at hU
    exact hcpt U hU
  exact ⟨arm_sheet hr h n j v.log (by rw [hP]; ring) s1.pos (a1 B1 hcpt (-n + j) hu),
    arm_sheet hr h n j v.log (by rw [hP]; ring) s2.pos (a2 B2 hcpt' (-n + j) ⟨hu.2, hu.1⟩)⟩

end IGBlueprint.Lib.N53_1Fin
