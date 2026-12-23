import IGBlueprint.Lib.N4_1GapCollar

/-! # Node 4.1, fact 6 (j): the difference of the means away from the real line

`Pair.high`: the difference of the means is bounded on the points of the middle cap which are at a
height bounded below. `Pair.side`: a point of the middle cap which is not over the seen interval is
at a height bounded below. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal Real
open QuantumZipper (fwdMap fwdHull logDerivFwd)

namespace IGBlueprint.Lib.N4_1Gap

open IGBlueprint IGBlueprint.Lib.N4_1 IGBlueprint.Lib.N4_1Parts IGBlueprint.Lib.N4_1Image

/-- A bound of the mean by the weights only. -/
def meanC (q : ℝ) (w : Word) : ℝ := |lam q| * (3 + (∑ i, |w.ρL i|) + ∑ i, |w.ρR i|)

theorem abs_mean_le (q : ℝ) {w : Word} {a : Stage} {t : ℝ≥0} (hw : (a.reword w t).ordered) {z : ℂ}
    (hz : z ∈ QuantumZipper.H) : |(a.reword w t).mean q z| ≤ meanC q w := by
  have hz0 : 0 < z.im := hz
  have hang : ∀ x : ℝ, 0 ≤ Complex.arg (z - x) / π ∧ Complex.arg (z - x) / π ≤ 1 := fun x => by
    have h : 0 ≤ (z - x).im := by simpa using hz0.le
    exact ⟨div_nonneg (Complex.arg_nonneg_iff.2 h) Real.pi_pos.le,
      (div_le_one Real.pi_pos).2 (Complex.arg_le_pi _)⟩
  have hsum : ∀ {n : ℕ} (ρ c : Fin n → ℝ), (∀ i, 0 ≤ c i ∧ c i ≤ 1) →
      |∑ i, ρ i * c i| ≤ ∑ i, |ρ i| := fun ρ c hc => by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul, abs_of_nonneg (hc i).1]
    exact mul_le_of_le_one_right (abs_nonneg _) (hc i).2
  have eL : (∑ i, |(a.reword w t).ρL i|) = ∑ i, |w.ρL i| := by
    simp_rw [N15_1M.ρL_rw]
    exact Fin.sum_congr' (fun i => |w.ρL i|) N15_1M.length_left_rw
  have eR : (∑ i, |(a.reword w t).ρR i|) = ∑ i, |w.ρR i| := by
    simp_rw [N15_1M.ρR_rw]
    exact Fin.sum_congr' (fun i => |w.ρR i|) N15_1M.length_right_rw
  have h1 := hsum (a.reword w t).ρL (fun i => Complex.arg (z - (a.reword w t).xL i) / π)
    fun i => hang _
  have h2 := hsum (a.reword w t).ρR (fun i => 1 - Complex.arg (z - (a.reword w t).xR i) / π)
    fun i => ⟨by linarith [(hang ((a.reword w t).xR i)).2],
      by linarith [(hang ((a.reword w t).xR i)).1]⟩
  have h0 := hang 0
  rw [Complex.ofReal_zero, sub_zero] at h0
  rw [eL] at h1
  rw [eR] at h2
  rw [mean_expansion _ q hw hz, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2]

variable {N : Nest} {A B : Launch} {l r K : ℝ} {a b : Stage} {S : ℝ≥0} {s : ℝ≥0 → ℝ≥0}
  {f : ℝ≥0 → ℂ → ℂ}

/-- The logarithm of the derivative at a point which ends at a height bounded below. -/
theorem log_bound {A : Launch} {a : Stage} (hA : A.valid N)
    (hW : Continuous a.toDrive.realDriver) {t R : ℝ≥0} (ht : t ≤ R) {c : ℝ} (hc : 0 < c) {z : ℂ}
    (hz : z ∈ alivePts N A a t) (h : c ≤ (a.toDrive.centered t (localCoord A.embed z)).im) :
    |(logDerivFwd a.toDrive.realDriver t (localCoord A.embed z)).im| ≤ 2 / c ^ 2 * R := by
  have h1 := InteractingSLE.Exist.StagedLaw.norm_logDerivFwd_le (w := a.toDrive.realDriver)
    (T := t) (z := localCoord A.embed z) hc
    (fun u hu => h.trans (QuantumZipper.RS.im_fwdMap_le_of_le hW hu.1 hu.2 (alive_mem hA hz)).1)
    ⟨t.coe_nonneg, le_rfl⟩
  refine (Complex.abs_im_le_norm _).trans (h1.trans ?_)
  exact mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 ht) (by positivity)

section
variable (P : Pair N A B l r K a b S s f)
include P

theorem Pair.high {q : ℝ} (hAB : A.matchesOn N q B) {c : ℝ} (hc : 0 < c) :
    ∃ M : ℝ, ∀ t ≤ S, ∀ z ∈ points N.middle.inside, localCoord A.embed z ∉ a.toDrive.hull t →
      c ≤ (a.toDrive.centered t (localCoord A.embed z)).im →
      |pulledMean q B b (s t) z - pulledMean q A a t z| ≤ M := by
  obtain ⟨c', hc', hlow⟩ := height_transfer P.hN P.hA P.hB P.ta.frozen.1 P.tb.frozen.1 P.chart.cont
    P.chart.hull hc
  obtain ⟨M₀, hM₀⟩ := args_bounded P.hN P.hA P.hB hAB
  refine ⟨meanC q B.word + meanC q A.word +
    |chi q| * (M₀ + 2 / c' ^ 2 * (s S : ℝ) + 2 / c ^ 2 * (S : ℝ)), fun t ht z hz hK hh => ?_⟩
  have hzA : z ∈ alivePts N A a t := ⟨middle_subset_outer P.hN hz, hK⟩
  have hzB : z ∈ alivePts N B b (s t) := P.alive_iff_pts ht ▸ hzA
  have hsS : s t ≤ s S := P.chart.mono.monotoneOn ht (mem_Iic.2 le_rfl) ht
  have hL := P.life_le ht
  have g1 := abs_mean_le q (reword_ordered P.tb P.hB.1.1 hL.2) (flow_im_pos P.hB P.wb hzB).2
  have g2 := abs_mean_le q (reword_ordered P.ta P.hA.1.1 hL.1) (flow_im_pos P.hA P.wa hzA).2
  have g3 := log_bound P.hB P.wb hsS hc' hzB (hlow t ht z hz hK hh)
  have g4 := log_bound P.hA P.wa ht hc hzA hh
  have g5 := hM₀ z hz
  have g6 : |total B b (s t) z - total A a t z| ≤
      M₀ + 2 / c' ^ 2 * (s S : ℝ) + 2 / c ^ 2 * (S : ℝ) := by
    unfold total
    rw [abs_le] at g3 g4 g5 ⊢
    constructor <;> linarith [g3.1, g3.2, g4.1, g4.2, g5.1, g5.2]
  rw [pulled_eq, pulled_eq, sub_sub_sub_comm, ← mul_sub]
  refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add g1 g2)) ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left g6 (abs_nonneg _)

theorem Pair.side : ∃ c > 0, ∀ t ≤ S, ∀ z ∈ points N.middle.inside,
    localCoord A.embed z ∉ a.toDrive.hull t →
    (flow a t (localCoord A.embed z)).re ∉
      Icc (flow a t (A.wall l)).re (flow a t (A.wall r)).re →
    c ≤ (a.toDrive.centered t (localCoord A.embed z)).im := by
  obtain ⟨c, hc, hside⟩ := side_height P.hN P.hA P.out
  have hKi : 0 < K⁻¹ := inv_pos.2 P.K_pos
  have hl := (P.wall_neg P.lr_mem.1 P.zero_mem.1).1
  have hr := (P.wall_pos P.lr_mem.2 P.zero_mem.2).1
  refine ⟨c * Real.exp (-2 * S / K⁻¹ ^ 2), mul_pos hc (Real.exp_pos _), fun t ht z hz hK hre => ?_⟩
  have hzA : z ∈ alivePts N A a t := ⟨middle_subset_outer P.hN hz, hK⟩
  obtain ⟨e1, e2⟩ := P.ends_exposed ht
  have hgap : ∀ u ∈ Icc (0 : ℝ) t,
      (fwdMap a.toDrive.realDriver u (A.wall l)).re ≤ -K⁻¹ ∧
      K⁻¹ ≤ (fwdMap a.toDrive.realDriver u (A.wall r)).re := fun u hu => by
    have hu' : ((u.toNNReal : ℝ≥0) : ℝ) = u := Real.coe_toNNReal _ hu.1
    have huS : u.toNNReal ≤ S := (Real.toNNReal_le_iff_le_coe.2 hu.2).trans ht
    have h := P.chart.gap _ huS
    simp only [flow_re, hu'] at h
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hexp : Real.exp (-2 * S / K⁻¹ ^ 2) ≤ Real.exp (-2 * t / K⁻¹ ^ 2) := by
    refine Real.exp_le_exp.2 (div_le_div_of_nonneg_right ?_ (by positivity))
    have : (t : ℝ) ≤ S := NNReal.coe_le_coe.2 ht
    linarith
  have hfin : c ≤ (localCoord A.embed z).im →
      (localCoord A.embed z).im * Real.exp (-2 * t / K⁻¹ ^ 2) ≤
        (a.toDrive.centered t (localCoord A.embed z)).im →
      c * Real.exp (-2 * S / K⁻¹ ^ 2) ≤ (a.toDrive.centered t (localCoord A.embed z)).im :=
    fun h1 h2 => (mul_le_mul h1 hexp (Real.exp_pos _).le (hc.le.trans h1)).trans h2
  rw [mem_Icc, not_and_or, not_le, not_le] at hre
  simp only [flow_re] at hre
  rcases hre with h | h
  · obtain ⟨k1, k2⟩ := height_left P.wa P.wa0 t.coe_nonneg hl e1 hKi (fun u hu => (hgap u hu).1)
      (alive_mem P.hA hzA) (by linarith)
    exact hfin (hside z hz (Or.inl k1.le)) k2
  · obtain ⟨k1, k2⟩ := height_right P.wa P.wa0 t.coe_nonneg hr e2 hKi (fun u hu => (hgap u hu).2)
      (alive_mem P.hA hzA) (by linarith)
    exact hfin (hside z hz (Or.inr k1.le)) k2

end

end IGBlueprint.Lib.N4_1Gap
