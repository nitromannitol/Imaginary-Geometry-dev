import IGBlueprint.Lib.N79_1FedSndPts
import IGBlueprint.Lib.N79_1CloChg

/-!
# Node 79.1: the second line may start at the force

`ready_force`: the word at the force, with the angle `pathAngle p true`, is ready. The data next to the force plus `p.d` are `p.d - λ` below it and `λ - (p.r - p.d)` above it.
So the clause at the time 0 of `FollowsEdgeAt true` can hold.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1FedSnd

open IGBlueprint IGBlueprint.QLines
open IGBlueprint.Lib.N79_1PosSta (edgeSteps_spec)

theorem angle_true {p : PairParameters} (hp : p.good) : AnnularCut.pathAngle p true * chi p.q = p.d := by
  have h : chi p.q ≠ 0 := (N28_4Fin.chi_pos' (show flowing p.q from hp.1)).ne'
  unfold AnnularCut.pathAngle; simp only [ite_true]; field_simp

/-- The data next to the force. -/
theorem height_force (p : PairParameters) {I : AnnularCut} (hI : I.driver < I.force ∧ I.force < I.driver + fullTurn) :
    (∀ᶠ y in 𝓝[<] I.force, I.leftHeight p y = -π * chi p.q / 2 - lam p.q) ∧
      ∀ᶠ y in 𝓝[>] I.force, I.leftHeight p y = -π * chi p.q / 2 + lam p.q - p.r := by
  have hft : (0:ℝ) < fullTurn := Real.two_pi_pos
  have h0 : ∀ y ∈ Ioo I.driver (I.driver + fullTurn), ⌊(y - I.driver) / fullTurn⌋ = 0 := fun y hy => by
    rw [Int.floor_eq_zero_iff]
    exact ⟨div_nonneg (by linarith [hy.1]) hft.le, by rw [div_lt_one hft]; linarith [hy.2]⟩
  have hN : ∀ᶠ y in 𝓝 I.force, y ∈ Ioo I.driver (I.driver + fullTurn) := Ioo_mem_nhds hI.1 hI.2
  constructor
  · filter_upwards [hN.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y h1 h2
    unfold AnnularCut.leftHeight
    simp only [h0 y h1, Int.cast_zero, mul_zero, sub_zero, zero_mul]
    rw [ite_eq_left (show y < I.force from h2)]; ring
  · filter_upwards [hN.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y h1 h2
    unfold AnnularCut.leftHeight
    simp only [h0 y h1, Int.cast_zero, mul_zero, sub_zero, zero_mul]
    rw [ite_eq_right (not_lt.2 (show I.force < y from h2).le)]; ring

/-- **The second line may start at the force**, in each half disc which contains it. -/
theorem ready_force {p : PairParameters} (hp : p.good) {I : AnnularCut} (hI : I.driver < I.force ∧ I.force < I.driver + fullTurn) {c ε : ℝ}
    (hc : |I.force - c| < ε) : ((I.edgeSteps p c ε).word p.q (-I.force) (AnnularCut.pathAngle p true)).ready := by
  obtain ⟨hv, hval⟩ := edgeSteps_spec p I c ε
  have hc' := abs_lt.1 hc
  obtain ⟨g1, g2⟩ := height_force p hI
  have hN : ∀ᶠ z in 𝓝 (-I.force), max (c-2*ε) (min (c+2*ε) (-z)) = -z := by
    filter_upwards [Ioo_mem_nhds (show -(c + 2 * ε) < -I.force by linarith) (show -I.force < -(c - 2 * ε) by linarith)] with z hz
    rw [min_eq_right (by linarith [hz.1]), max_eq_right (by linarith [hz.2])]
  have t1 : Tendsto (fun z : ℝ => -z) (𝓝[<] (-I.force)) (𝓝[>] I.force) := by
    have := tendsto_neg_nhdsLT (a := -I.force); rwa [neg_neg] at this
  have t2 : Tendsto (fun z : ℝ => -z) (𝓝[>] (-I.force)) (𝓝[<] I.force) := by
    have := tendsto_neg_nhdsGT (a := -I.force); rwa [neg_neg] at this
  have eL : N5_2Fin.limL (I.edgeSteps p c ε).value (-I.force) = lam p.q - p.r := by
    obtain ⟨z, ⟨a2, a1⟩, a3, a4⟩ := ((N5_2Fin.eventually_limL hv (-I.force)).and
      ((hN.filter_mono nhdsWithin_le_nhds).and (t1.eventually g2))).exists
    rw [← a1, hval z a2, a3, a4]; ring
  have eR : N5_2Fin.limR (I.edgeSteps p c ε).value (-I.force) = -lam p.q := by
    obtain ⟨z, ⟨a2, a1⟩, a3, a4⟩ := ((N5_2Fin.eventually_limR hv (-I.force)).and
      ((hN.filter_mono nhdsWithin_le_nhds).and (t2.eventually g1))).exists
    rw [← a1, hval z a2, a3, a4]; ring
  rw [N79_1Clo.ready_iff_lims hp.1.1 hv, eL, eR, angle_true hp]
  constructor <;> linarith [hp.2.1, hp.2.2]

end IGBlueprint.Lib.N79_1FedSnd
