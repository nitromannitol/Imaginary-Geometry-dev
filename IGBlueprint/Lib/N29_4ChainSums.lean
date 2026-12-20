import IGBlueprint.Lib.N29_4ArgChain
import IGBlueprint.Lib.N29_4PartitionVariation
import InteractingSLE.Spec.Ito.GenCvQuadratic

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric Finset
open scoped NNReal Real

namespace IGBlueprint.Lib.N29_4
open MathFin MathFin.LevyQuadraticSums

/-- A first-order covariation chain rule along a deterministic refining
partition sequence. Only the finite variation of the supplementary
coordinates and convergence of the martingale quadratic sums are used. -/
theorem force_chain_sums {P : ℝ≥0 → ℂ} {B U Y θ : ℝ≥0 → ℝ}
    {c d δ CP CB : ℝ} (hcd : c*d = 1) (hδ : 0 < δ) (hCP : 0 ≤ CP) (hCB : 0 ≤ CB)
    (hcP : Continuous P) (hcU : Continuous U)
    {s t : ℝ≥0} (hst : s ≤ t)
    (hP : PartitionVariationBound P t CP) (hB : PartitionVariationBound B t CB)
    (hN : ∀ u ≤ t, δ ≤ ‖P u+(d*U u : ℝ)‖)
    (hH : ∀ u ≤ t, 0 < (P u+(d*U u : ℝ)).im)
    (hY : ∀ u ≤ t, Y u = B u-c*(P u+(d*U u : ℝ)).arg)
    (hθ : ∀ u ≤ t, θ u = -((P u+(d*U u : ℝ))⁻¹).im)
    {l : ℕ → ℕ} (hl : Tendsto l atTop atTop) {L : ℝ}
    (hQ : Tendsto (fun n => ∑ k ∈ range (l n),
      (U (unifPartIcc s t (l n) (k+1))-U (unifPartIcc s t (l n) k))^2) atTop (𝓝 L)) :
    Tendsto (fun n => (∑ k ∈ range (l n),
      (U (unifPartIcc s t (l n) (k+1))-U (unifPartIcc s t (l n) k))*
      (Y (unifPartIcc s t (l n) (k+1))-Y (unifPartIcc s t (l n) k)))-
      ∑ k ∈ range (l n), θ (unifPartIcc s t (l n) k)*
        (U (unifPartIcc s t (l n) (k+1))-U (unifPartIcc s t (l n) k))^2) atTop (𝓝 0) := by
  let p := unifPartIcc s t
  let dU := fun n k => U (p n (k+1))-U (p n k)
  let dY := fun n k => Y (p n (k+1))-Y (p n k)
  let dP := fun n k => P (p n (k+1))-P (p n k)
  let dB := fun n k => B (p n (k+1))-B (p n k)
  let C := fun n => ∑ k ∈ range n, (dU n k*dY n k-θ (p n k)*(dU n k)^2)
  let z := fun u => P u+(d*U u : ℝ)
  have hz : Continuous z := hcP.add (continuous_ofReal.comp (continuous_const.mul hcU))
  obtain ⟨ε,hε,hosc⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hz.continuousOn) (δ/2) (by positivity)
  have hmesh : ∀ᶠ n : ℕ in atTop, ((t : ℝ)-s)/n < ε := (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).eventually_lt_const hε
  have hpart : ∀ᶠ n : ℕ in atTop, ∀ k < n, p n k ∈ Icc s t ∧ p n (k+1) ∈ Icc s t ∧
      2*‖z (p n (k+1))-z (p n k)‖ ≤ ‖z (p n k)‖ := by
    filter_upwards [eventually_ne_atTop 0,hmesh] with n hn hm k hk
    have hp (j : ℕ) (hj : j ≤ n) : p n j ∈ Icc s t :=
      ⟨(unifPartIcc_zero s t n) ▸ unifPartIcc_mono s t n (Nat.zero_le j),
        (unifPartIcc_mono s t n hj).trans_eq (unifPartIcc_self hst hn)⟩
    have hd : dist (p n (k+1)) (p n k) < ε := by
      rw [NNReal.dist_eq,abs_of_nonneg (sub_nonneg.2 (by exact_mod_cast unifPartIcc_mono s t n (Nat.le_succ k))),
        unifPartIcc_succ_sub hst]
      exact hm
    have h := hosc _ (hp _ hk) _ (hp _ hk.le) hd
    have h' : ‖z (p n (k+1))-z (p n k)‖ < δ/2 := by rwa [dist_eq_norm] at h
    exact ⟨hp _ hk.le,hp _ hk,by linarith [hN _ (hp _ hk.le).2]⟩
  let maxU := fun n => maxIncr (fun t (_ : Unit) => U t) s t n ()
  have hmax : Tendsto maxU atTop (𝓝 0) := tendsto_maxIncr (fun _ => hcU) s t ()
  have hmax0 (n : ℕ) : 0 ≤ maxU n := maxIncr_nonneg s t n ()
  have he : ∀ᶠ n : ℕ in atTop, |C n| ≤ maxU n*(CB+|c| *CP/δ+
      |c| *(2*CP^2+2*d^2*(∑ k ∈ range n, (dU n k)^2))/δ^2) := by
    filter_upwards [hpart,eventually_ne_atTop 0] with n hn hne
    have hlast : p n n = t := unifPartIcc_self hst hne
    have hPsum := hP (p n) n (unifPartIcc_mono _ _ _) hlast.le
    have hBsum := hB (p n) n (unifPartIcc_mono _ _ _) hlast.le
    have hPsq : (∑ k ∈ range n, ‖dP n k‖^2) ≤ CP^2 := by
      have hcell (k : ℕ) (hk : k ∈ range n) : ‖dP n k‖ ≤ CP :=
        (single_le_sum (f := fun k => ‖dP n k‖) (fun _ _ => norm_nonneg _) hk).trans hPsum
      calc
        ∑ k ∈ range n, ‖dP n k‖^2 ≤ ∑ k ∈ range n, CP*‖dP n k‖ :=
          sum_le_sum fun k hk => by nlinarith [mul_le_mul_of_nonneg_right (hcell k hk) (norm_nonneg (dP n k))]
        _ ≤ CP^2 := by rw [←mul_sum,pow_two]; exact mul_le_mul_of_nonneg_left hPsum hCP
    have hcell (k : ℕ) (hk : k ∈ range n) : |dY n k-θ (p n k)*dU n k| ≤
        |dB n k|+|c| *‖dP n k‖/δ+|c| *(2*‖dP n k‖^2+2*d^2*(dU n k)^2)/δ^2 := by
      obtain ⟨hs,ht,hsmall⟩ := hn k (mem_range.1 hk)
      dsimp [dY,dB,dP,dU]
      rw [hY _ hs.2,hY _ ht.2,hθ _ hs.2]
      exact force_arg_chain_increment hcd hδ (hH _ hs.2) (hH _ ht.2) (hN _ hs.2) hsmall
    have hCsum : ∑ k ∈ range n, |dY n k-θ (p n k)*dU n k| ≤
        CB+|c| *CP/δ+|c| *(2*CP^2+2*d^2*(∑ k ∈ range n, (dU n k)^2))/δ^2 := by
      calc
        ∑ k ∈ range n, |dY n k-θ (p n k)*dU n k| ≤
          ∑ k ∈ range n, (|dB n k|+|c| *‖dP n k‖/δ+|c| *(2*‖dP n k‖^2+2*d^2*(dU n k)^2)/δ^2) :=
            sum_le_sum hcell
        _ = (∑ k ∈ range n, |dB n k|)+|c| *(∑ k ∈ range n, ‖dP n k‖)/δ+
            |c| *(2*(∑ k ∈ range n, ‖dP n k‖^2)+2*d^2*(∑ k ∈ range n, (dU n k)^2))/δ^2 := by
          rw [sum_add_distrib,sum_add_distrib,←sum_div,←mul_sum,←sum_div,←mul_sum,
            sum_add_distrib,←mul_sum,←mul_sum]
        _ ≤ _ := by
          have hB' : (∑ k ∈ range n, |dB n k|) ≤ CB := by simpa [dB,Real.norm_eq_abs] using hBsum
          refine add_le_add (add_le_add hB' (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hPsum (abs_nonneg c)) hδ.le)) ?_
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
            (add_le_add (mul_le_mul_of_nonneg_left hPsq (by norm_num)) le_rfl) (abs_nonneg c)) (sq_nonneg δ)
    have hrewrite : C n = ∑ k ∈ range n, dU n k*(dY n k-θ (p n k)*dU n k) := by
      dsimp [C]
      apply sum_congr rfl
      intro k _
      ring
    rw [hrewrite]
    calc
      |∑ k ∈ range n, dU n k*(dY n k-θ (p n k)*dU n k)| ≤
          ∑ k ∈ range n, |dU n k*(dY n k-θ (p n k)*dU n k)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ range n, maxU n*|dY n k-θ (p n k)*dU n k| := by
        apply sum_le_sum
        intro k hk
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (abs_le_maxIncr (M := fun t (_ : Unit) => U t) s t hk ()) (abs_nonneg _)
      _ ≤ _ := by rw [←mul_sum]; exact mul_le_mul_of_nonneg_left hCsum (hmax0 n)
  have hlim := (hmax.comp hl).mul
    (((((hQ.const_mul (2*d^2)).const_add (2*CP^2)).const_mul |c|).div_const (δ^2)).const_add (CB+|c| *CP/δ))
  have hzero : Tendsto (fun n => C (l n)) atTop (𝓝 0) := by
    apply squeeze_zero_norm'
    · filter_upwards [hl.eventually he] with n hn
      simpa only [Real.norm_eq_abs] using hn
    · simpa [Function.comp_def,dU,p] using hlim
  refine hzero.congr fun n => ?_
  dsimp [C,dU,dY,p]
  rw [sum_sub_distrib]

end IGBlueprint.Lib.N29_4
