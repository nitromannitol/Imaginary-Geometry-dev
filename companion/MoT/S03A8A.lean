import Mathlib

/-!
# 3.A8, part A: measures (text 05-field 380-389)

`indep_atoms`: two independent random finite measures on the line, one of them without fixed atoms, have no common atom.
`two_cells`: a set of positive mass has positive mass near two different points, if there are no atoms.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace MoT.S03A8

/-- The identity as a kernel, cut off where the mass is larger than `n`. -/
def cutK (n : ℕ) : Kernel (Measure ℝ) ℝ where
  toFun m := if m univ ≤ n then m else 0
  measurable' := Measurable.ite (measurableSet_le (Measure.measurable_coe MeasurableSet.univ) measurable_const) measurable_id measurable_const

theorem cutK_apply (n : ℕ) (m : Measure ℝ) : cutK n m = if m univ ≤ n then m else 0 := rfl

instance (n : ℕ) : IsFiniteKernel (cutK n) := ⟨⟨n, ENNReal.natCast_lt_top n, fun m => by
  rw [cutK_apply]; split_ifs with h
  · exact h
  · simp⟩⟩

/-- `m {c}` is Borel in `(m, c)` (after the cut). -/
theorem measurable_atom (n : ℕ) : Measurable fun p : Measure ℝ × ℝ => cutK n p.1 {p.2} := by
  have hs : MeasurableSet {q : (Measure ℝ × ℝ) × ℝ | q.2 = q.1.2} := measurableSet_eq_fun measurable_snd (measurable_snd.comp measurable_fst)
  exact Kernel.measurable_kernel_prodMk_left (κ := (cutK n).comap Prod.fst measurable_fst) hs

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **No common atom**: "these two countable sets are disjoint almost surely". -/
theorem indep_atoms {M N : Ω → Measure ℝ} (hM : Measurable M) (hN : Measurable N) (fM : ∀ ω, M ω univ < ⊤) (fN : ∀ ω, N ω univ < ⊤)
    (hi : IndepFun N M P) (h0 : ∀ c, ∀ᵐ ω ∂P, M ω {c} = 0) : ∀ᵐ ω ∂P, ∀ c, M ω {c} = 0 ∨ N ω {c} = 0 := by
  have key : ∀ n : ℕ, ∀ᵐ ω ∂P, ∫⁻ c, cutK n (M ω) {c} ∂(cutK n (N ω)) = 0 := by
    intro n
    have hG : Measurable fun p : Measure ℝ × Measure ℝ => ∫⁻ c, cutK n p.2 {c} ∂(cutK n p.1) := by
      have h1 : Measurable fun q : (Measure ℝ × Measure ℝ) × ℝ => cutK n q.1.2 {q.2} :=
        (measurable_atom n).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
      exact Measurable.lintegral_kernel_prod_right (κ := (cutK n).comap Prod.fst measurable_fst) (f := fun p c => cutK n p.2 {c}) h1
    have hS : MeasurableSet {p : Measure ℝ × Measure ℝ | ∫⁻ c, cutK n p.2 {c} ∂(cutK n p.1) = 0} := hG (measurableSet_singleton 0)
    have h2 : ∀ᵐ p ∂(P.map N).prod (P.map M), ∫⁻ c, cutK n p.2 {c} ∂(cutK n p.1) = 0 := by
      rw [ae_iff]
      refine (Measure.measure_prod_null hS.compl).2 (Eventually.of_forall fun ν => ?_)
      change ∀ᵐ m ∂(P.map M), ∫⁻ c, cutK n m {c} ∂(cutK n ν) = 0
      have hm : Measurable fun m : Measure ℝ => ∫⁻ c, cutK n m {c} ∂(cutK n ν) := (measurable_atom n).lintegral_prod_right'
      refine (lintegral_eq_zero_iff hm).1 ?_
      rw [lintegral_lintegral_swap (measurable_atom n).aemeasurable]
      refine (lintegral_congr fun c => ?_).trans lintegral_zero
      have hc : Measurable fun m : Measure ℝ => cutK n m {c} := (measurable_atom n).comp (measurable_id.prodMk measurable_const)
      rw [lintegral_map hc hM]
      refine lintegral_eq_zero_of_ae_eq_zero ?_
      filter_upwards [h0 c] with ω hω
      rw [cutK_apply]; split_ifs
      · exact hω
      · rfl
    rw [← (indepFun_iff_map_prod_eq_prod_map_map hN.aemeasurable hM.aemeasurable).1 hi] at h2
    exact ae_of_ae_map (hN.prodMk hM).aemeasurable h2
  filter_upwards [ae_all_iff.2 key] with ω hω c
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt (max_lt (fM ω) (fN ω)).ne
  have h1 := hω n
  have e1 : cutK n (M ω) = M ω := by rw [cutK_apply, ite_eq_left ((le_max_left _ _).trans hn.le)]
  have e2 : cutK n (N ω) = N ω := by rw [cutK_apply, ite_eq_left ((le_max_right _ _).trans hn.le)]
  rw [e1, e2] at h1
  have h2 : M ω {c} * N ω {c} ≤ 0 := by
    rw [← h1, ← lintegral_singleton (fun c => M ω {c}) c]
    exact setLIntegral_le_lintegral _ _
  exact mul_eq_zero.1 (le_antisymm h2 bot_le)

/-- "If a section has positive mass, atomlessness gives two disjoint rational disks [...] in which it has positive mass." -/
theorem two_cells {m : Measure ℂ} (h0 : ∀ x, m {x} = 0) {L : Set ℂ} (hL : m L ≠ 0) {D : Set ℂ} (hD : Dense D) :
    ∃ p ∈ D, ∃ q ∈ D, ∃ n : ℕ, Disjoint (Metric.ball p ((n : ℝ) + 1)⁻¹) (Metric.ball q ((n : ℝ) + 1)⁻¹) ∧
      m (Metric.closedBall p (((n : ℝ) + 1)⁻¹ / 2) ∩ L) ≠ 0 ∧ m (Metric.closedBall q (((n : ℝ) + 1)⁻¹ / 2) ∩ L) ≠ 0 := by
  obtain ⟨x, -, hx⟩ := exists_mem_forall_mem_nhdsWithin_pos_measure hL
  have hL' : m (L \ {x}) ≠ 0 := by rwa [measure_sdiff_null (h0 x)]
  obtain ⟨y, hy, hy'⟩ := exists_mem_forall_mem_nhdsWithin_pos_measure hL'
  have hxy : 0 < dist x y := dist_pos.2 fun h => hy.2 h.symm
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < dist x y / 4 by positivity)
  rw [one_div] at hn
  set r := ((n : ℝ) + 1)⁻¹ with hr
  have hr0 : 0 < r := by positivity
  obtain ⟨p, hp, hpD⟩ := Metric.dense_iff.1 hD x (r / 4) (by positivity)
  obtain ⟨q, hq, hqD⟩ := Metric.dense_iff.1 hD y (r / 4) (by positivity)
  rw [Metric.mem_ball] at hp hq
  have hb : ∀ {a b : ℂ}, dist a b < r / 4 → Metric.ball b (r / 4) ⊆ Metric.closedBall a (r / 2) := fun {a b} hab w hw => by
    rw [Metric.mem_ball] at hw
    rw [Metric.mem_closedBall]
    linarith [dist_triangle w b a, dist_comm a b]
  refine ⟨p, hpD, q, hqD, n, Metric.ball_disjoint_ball ?_, ?_, ?_⟩
  · linarith [dist_triangle4 x p q y, dist_comm x p]
  · refine ((hx (Metric.ball x (r / 4) ∩ L) (inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x (by positivity))) self_mem_nhdsWithin)).trans_le
      (measure_mono (inter_subset_inter_left _ (hb hp)))).ne'
  · refine ((hy' (Metric.ball y (r / 4) ∩ (L \ {x})) (inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds y (by positivity))) self_mem_nhdsWithin)).trans_le
      (measure_mono (inter_subset_inter (hb hq) sdiff_subset))).ne'

/-- Vertical lines have Lebesgue measure zero. -/
theorem vol_line (c : ℝ) : volume {z : ℂ | z.re = c} = 0 := by
  have h : {z : ℂ | z.re = c} = Complex.measurableEquivRealProd ⁻¹' ({c} ×ˢ univ) := by
    ext z; simp [Complex.measurableEquivRealProd]
  rw [h, Complex.volume_preserving_equiv_real_prod.measure_preimage ((measurableSet_singleton c).prod MeasurableSet.univ).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod]
  simp

end MoT.S03A8
