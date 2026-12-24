import IGBlueprint.Lib.N69_3FinJmr
import IGBlueprint.Lib.N69_3FinJge
import IGBlueprint.Lib.N8_2FinCap
import IGBlueprint.Lib.N9_4FinMirB
import IGBlueprint.Lib.N42_1FinCum

/-!
# Node 69.3, `JunctStep`: the weights of a stage

**`far_weight`**: the total weight of a stage is the reading of the data far out. **`die`**: a strand whose total is at most `-2` on one side, and above `-2` on the
other side, does not live for ever. `held_die`: the same for a held stage.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N69_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin (Geo Fit turnW)
open QuantumZipper (Hbar)

variable {k : ℝ} {C : SphereMap} {f : ℂ → ℂ} {θ : ℂ → ℝ} {q : Curve}

theorem trace_bdd (hG : Geo C q) : ∃ B : ℝ, 0 < B ∧ ∀ z : ℂ, B < ‖z‖ → pt z ∉ q.trace := by
  have h1 : q.traceᶜ ∈ 𝓝 pole := (N9_8.isClosed_trace q).isOpen_compl.mem_nhds hG.fin
  obtain ⟨K, ⟨hK1, hK2⟩, hK3⟩ := (OnePoint.hasBasis_nhds_infty (X := ℂ)).mem_iff.1 h1
  obtain ⟨B, hB⟩ := hK2.isBounded.exists_norm_le
  refine ⟨max B 1, lt_max_of_lt_right one_pos, fun z hz h => ?_⟩
  refine hK3 (Or.inl ⟨z, fun h2 => ?_, rfl⟩) h
  exact absurd (hB z h2) (not_le.2 ((le_max_left _ _).trans_lt hz))

/-- Far real points go to far real points on the same side. -/
theorem FarC.real (h : FarC C f θ) (s : Side) (M : ℝ) : ∀ᶠ t in atTop, ∃ y : ℝ, C (realPt (s.sign * t)) = realPt y ∧ M < s.sign * y := by
  obtain ⟨R, h0, -, h2⟩ := h.far
  have h1 := h.plate.far.eventually (eventually_gt_atTop M)
  rw [eventually_inf_principal] at h1
  obtain ⟨R', hR'⟩ := (hasBasis_cobounded_norm.eventually_iff).1 h1
  have hs : s.sign * s.sign = 1 := by cases s <;> simp [Side.sign]
  filter_upwards [eventually_ge_atTop (max R R')] with t ht
  have ht0 : 0 < t := h0.trans_le ((le_max_left _ _).trans ht)
  obtain ⟨y, hy, h3⟩ := h2 s (s.sign * t) (by rw [← mul_assoc, hs, one_mul]; exact (le_max_left _ _).trans ht)
  refine ⟨y, h3.symm, ?_⟩
  have hz : ((s.sign * t : ℝ) : ℂ) ∈ Hbar := by show 0 ≤ ((s.sign * t : ℝ) : ℂ).im; simp
  have h4 := hR'.2 (show R' ≤ ‖((s.sign * t : ℝ) : ℂ)‖ by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, show |s.sign| = 1 by cases s <;> simp [Side.sign], one_mul, abs_of_pos ht0]
    exact (le_max_right _ _).trans ht) hz
  have h5 : f ((s.sign * t : ℝ) : ℂ) = (y : ℂ) := OnePoint.coe_injective ((h.eq _ hz).symm.trans h3.symm)
  rw [h5, Complex.norm_real] at h4
  have h6 : 0 < s.sign * y := hy
  have h7 : ‖y‖ = s.sign * y := by
    rw [← abs_of_pos h6, abs_mul, show |s.sign| = 1 by cases s <;> simp [Side.sign], one_mul]; rfl
  rwa [h7] at h4

theorem fin_far {S : Set ℝ} (hS : S.Finite) (s : Side) : ∀ᶠ t in atTop, s.sign * t ∉ S := by
  obtain ⟨M, hM⟩ := (hS.image fun x => s.sign * x).bddAbove
  filter_upwards [eventually_gt_atTop M] with t ht h
  have h1 := hM ⟨_, h, rfl⟩
  have hs : s.sign * s.sign = 1 := by cases s <;> simp [Side.sign]
  simp only [← mul_assoc, hs, one_mul] at h1
  exact absurd h1 (not_le.2 ht)

/-- **The total weight is the reading far out.** -/
theorem far_weight (hk : 0 < k) {b : Steps} {u : BoundaryPlan} {w : Word} {l : ℝ} (hF : Fit k b u C q w l) (hC : FarC C f θ) {s : Side} {ψ v : ℝ}
    (h : ∀ᶠ t in atTop, b.reading k ψ s (s.sign * t) = v) : (turnW k w (ψ - l)).total s = v := by
  obtain ⟨S, hS, h1⟩ := hF.vis
  obtain ⟨B, hB0, hB⟩ := trace_bdd hF.geo
  obtain ⟨M, hM⟩ := eventually_atTop.1 h
  have ho := N42_1Fin.turnW_ordered (k := k) hF.ord (ψ - l)
  have hs : s.sign * s.sign = 1 := by cases s <;> simp [Side.sign]
  have ha : |s.sign| = 1 := by cases s <;> simp [Side.sign]
  have hmk : (turnW k w (ψ - l)).marks.Finite := by rw [← N7_1H.coe_marksF]; exact Finset.finite_toSet _
  obtain ⟨t, ⟨y, hy, hy1⟩, h2, h3, h4, h5⟩ := ((hC.real s (max B M)).and ((fin_far hS s).and ((fin_far hmk s).and
    ((N8_4Fin.cum_total (turnW k w (ψ - l)) s).and (eventually_gt_atTop 0))))).exists
  have hx : s.sign * t ∈ s.ray := by show 0 < s.sign * (s.sign * t); rw [← mul_assoc, hs, one_mul]; exact h5
  have hy2 : B < ‖(y : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs, ← one_mul |y|, ← ha, ← abs_mul]
    exact ((le_max_left _ _).trans_lt hy1).trans_le (le_abs_self _)
  have h6 := h1 s _ hx h2 y hy (hB _ hy2)
  have h7 := N42_1Fin.cum_heights hk ho hx h3
  rw [abs_mul, ha, one_mul, abs_of_pos h5, h4, N42_1Fin.turnW_heights hk _ _ (N42_1Fin.ray_ne hx)] at h7
  have h8 := hM (s.sign * y) ((le_max_right _ _).trans hy1.le)
  rw [← mul_assoc, hs, one_mul] at h8
  rw [h7, ← h8]
  unfold Steps.reading
  rw [← h6]
  congr 3; ring

end IGBlueprint.Lib.N69_3Fin
