import IGBlueprint.Lib.N21_1PairMarkedUniformHorizon
import IGBlueprint.Lib.N21_1PairMarkedSegment
import IGBlueprint.Lib.N21_1PairMarkedCost
import IGBlueprint.Lib.N21_1PairMeshEvent

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Real NNReal

namespace IGBlueprint.Lib.N21_1Pair

/-- On each continuous Brownian sample, sufficiently fine subdivisions
remain within the relative separation window at every common clock time.
The upper localization bounds can grow with the mesh index, since the
neighboring pathwise Lipschitz bounds also give one uniform samplewise
bound for the states of every fine subdivision. -/
theorem marked_mesh_eventually_inside {ι : Type*} [Fintype ι] {q μ l r m δ' : ℝ} (hq : 0 < q) (hl : -2 < l) (hr : -2 < r)
    (hm : 0 < m) (hδ' : 0 < δ') {R : ℝ → ℝ} (dr : MarkedPairDrifts ι) (hR : LipschitzWith 51 R)
    (hRb : ∀ x, |R x| ≤ 5) (hRp : ∀ x > 0, 1/x ≤ 2/x+R x)
    {B : ℝ≥0 → ℝ} (hBc : Continuous B) (T : ℝ≥0) {J : ℕ}
    {z₀ z₁ : MarkedPairState ι} (hz₀ : m ≤ z₀.1+z₀.2.1) (hz₁ : m ≤ z₁.1+z₁.2.1)
    {V : ℕ → ℕ → ℝ≥0 → MarkedPairState ι}
    (hc : ∀ n j, Continuous (V n j))
    (hstart : ∀ n j, j ≤ n+J+1 →
      V n j 0 = (1-(j:ℝ)/(n+J+1:ℕ)) • z₀+((j:ℝ)/(n+J+1:ℕ)) • z₁)
    (hsol : ∀ n j, j ≤ n+J+1 →
      MarkedPairPath q μ l r R dr B (V n j) T) {Ncut : ℕ → ℝ} (hNcut : Tendsto Ncut atTop atTop) :
    ∀ᶠ n in atTop, ∀ j < n+J+1, ∀ t ≤ T,
      (Real.sqrt q*B t,(V n j t,V n (j+1) t)) ∈ markedRegO δ' (m/2) (Ncut n) := by
  let N (n : ℕ) := n+J+1
  let d₀ := ‖z₀-z₁‖
  have hNpos (n : ℕ) : 0 < (N n:ℝ) := by dsimp [N]; positivity
  have hNn (n : ℕ) : 0 < N n := by dsimp [N]; omega
  have hinit (n j : ℕ) (hj : j ≤ N n) :
      m ≤ (V n j 0).1+(V n j 0).2.1 := by
    rw [hstart n j hj]
    simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    let θ := (j:ℝ)/(N n:ℝ)
    have hθ₀ : 0 ≤ θ := by dsimp [θ]; positivity
    have hθ₁ : θ ≤ 1 := (div_le_one (hNpos n)).2 (Nat.cast_le.2 hj)
    change m ≤ (1-θ)*z₀.1+θ*z₁.1+((1-θ)*z₀.2.1+θ*z₁.2.1)
    have h0 := mul_le_mul_of_nonneg_left hz₀ (sub_nonneg.2 hθ₁)
    have h1 := mul_le_mul_of_nonneg_left hz₁ hθ₀
    nlinarith
  have hd0 (n j : ℕ) (hj : j < N n) :
      ‖V n j 0-V n (j+1) 0‖ = d₀/(N n:ℝ) := by
    rw [hstart n j hj.le,hstart n (j+1) (Nat.succ_le_of_lt hj)]
    rw [← subdivisionState_of_le (hNn n) hj.le z₀ z₁,
      ← subdivisionState_of_le (hNn n) (Nat.succ_le_of_lt hj) z₀ z₁]
    exact subdivisionState_dist hj z₀ z₁
  obtain ⟨C,δ,hC,hδ,hcmp⟩ := exists_uniform_marked_comparison (μ := μ) hq hl hr hm dr hR hRb hRp hBc T
  have hlim : Tendsto (fun n => d₀/(N n:ℝ)) atTop (𝓝 0) := by
    apply tendsto_const_nhds.div_atTop
    simpa [N,Nat.cast_add,add_assoc] using
      (tendsto_atTop_add_const_right atTop ((J:ℝ)+1) tendsto_natCast_atTop_atTop)
  have hsmall := hlim.eventually_le_const hδ
  have hl' : Tendsto (fun n => 2*C*(d₀/(N n:ℝ))) atTop (𝓝 0) := by simpa only [mul_zero] using hlim.const_mul (2*C)
  have hsmall' := hl'.eventually_lt_const (show 0 < δ'*m by positivity)
  have hmesh (n : ℕ) (hn : d₀/(N n:ℝ) ≤ δ) (j : ℕ) (hj : j < N n) (t : ℝ≥0) (ht : t ≤ T) :
      ‖V n j t-V n (j+1) t‖ ≤ C*(d₀/(N n:ℝ)) := by
    have hh := hcmp (hsol n j hj.le) (hsol n (j+1) (Nat.succ_le_of_lt hj))
      (hc n j) (hc n (j+1)) (hinit n j hj.le) (hinit n (j+1) (Nat.succ_le_of_lt hj))
      (by simpa only [hd0 n j hj] using hn) t ht
    simpa only [hd0 n j hj] using hh
  have hend (n : ℕ) (t : ℝ≥0) (ht : t ≤ T) : V n 0 t = V 0 0 t := by
    have hz : V n 0 0 = V 0 0 0 := by rw [hstart n 0 (zero_le),hstart 0 0 (zero_le)]; simp
    exact marked_pair_uniqueness hq hl hr dr hR hRb hRp (hsol n 0 zero_le) (hsol 0 0 zero_le)
      (hc n 0) (hc 0 0) hz (hm.trans_le (hinit n 0 zero_le)) t ht
  obtain ⟨A,hA⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0:ℝ≥0) T) (hc 0 0).continuousOn
  obtain ⟨A',hA'⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0:ℝ≥0) T)
    ((continuous_const (y := Real.sqrt q)).mul hBc).continuousOn
  have hAbs (n : ℕ) (hn : d₀/(N n:ℝ) ≤ δ) (j : ℕ) (hj : j ≤ N n) (t : ℝ≥0) (ht : t ≤ T) :
      ‖V n j t‖ ≤ A+C*d₀ := by
    have htelescope := norm_telescope (fun k => V n k t) j
    have hsum : (∑ k ∈ Finset.range j, ‖V n (k+1) t-V n k t‖) ≤ C*d₀ := by
      have hle : (∑ k ∈ Finset.range j, ‖V n (k+1) t-V n k t‖) ≤
          ∑ _k ∈ Finset.range j, C*(d₀/(N n:ℝ)) := by
        apply Finset.sum_le_sum
        intro k hk
        rw [norm_sub_rev]
        exact hmesh n hn k ((Finset.mem_range.1 hk).trans_le hj) t ht
      apply hle.trans
      rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      have hjr : (j:ℝ) ≤ (N n:ℝ) := Nat.cast_le.2 hj
      have hcoef : 0 ≤ C*(d₀/(N n:ℝ)) := by dsimp [d₀]; positivity
      calc
        _ ≤ (N n:ℝ)*(C*(d₀/(N n:ℝ))) := mul_le_mul_of_nonneg_right hjr hcoef
        _ = C*d₀ := by field_simp [(hNpos n).ne'] <;> ring
    have hh := htelescope.trans hsum
    rw [hend n t ht] at hh
    calc
      ‖V n j t‖ = ‖V 0 0 t+(V n j t-V 0 0 t)‖ := by rw [show V 0 0 t+(V n j t-V 0 0 t) = V n j t by abel]
      _ ≤ ‖V 0 0 t‖+‖V n j t-V 0 0 t‖ := norm_add_le _ _
      _ ≤ _ := add_le_add (hA t ⟨zero_le,ht⟩) hh
  filter_upwards [hsmall,hsmall',hNcut.eventually_gt_atTop (2*(1+(Fintype.card ι:ℝ))*(A+C*d₀)+A'+1)] with n hn hn' hbound j hj t ht
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0 ⟨zero_le,zero_le⟩)
  have hA'0 : 0 ≤ A' := (norm_nonneg _).trans (hA' 0 ⟨zero_le,zero_le⟩)
  have hD0 : 0 ≤ d₀ := norm_nonneg _
  have hVj := hAbs n hn j hj.le t ht
  have hVj' := hAbs n hn (j+1) (Nat.succ_le_of_lt hj) t ht
  have hvBound (v : MarkedPairState ι) (hv : ‖v‖ ≤ A+C*d₀) :
      |v.1| ≤ A+C*d₀ ∧ |v.2.1| ≤ A+C*d₀ := by
    exact ⟨(norm_prod_le_iff.1 hv).1,(norm_prod_le_iff.1 (norm_prod_le_iff.1 hv).2).1⟩
  obtain ⟨b1,b2⟩ := hvBound _ hVj
  obtain ⟨c1,c2⟩ := hvBound _ hVj'
  have hfactor : 0 ≤ (Fintype.card ι:ℝ) := Nat.cast_nonneg _
  have hZ := (markedLz_le_norm (V n j t) (V n (j+1) t)).trans
    (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add hVj hVj')) (by positivity))
  have hS₁ := (hinit n j hj.le).trans ((hsol n j hj.le).width_growth hq (hc n j) hR.continuous hRp t ht).2
  have hS₂ := (hinit n (j+1) (Nat.succ_le_of_lt hj)).trans ((hsol n (j+1) (Nat.succ_le_of_lt hj)).width_growth
    hq (hc n (j+1)) hR.continuous hRp t ht).2
  have hsep := hmesh n hn j hj t ht
  simp only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,max_le_iff,Real.norm_eq_abs] at hsep
  have hmNoise := hA' t ⟨zero_le,ht⟩
  rw [Real.norm_eq_abs] at hmNoise
  have hlarge : 2*(A+C*d₀)+A'+1 < Ncut n := by
    have hn0 : 0 ≤ A+C*d₀ := by positivity
    exact (by nlinarith [mul_nonneg hfactor hn0] : 2*(A+C*d₀)+A'+1 ≤ 2*(1+(Fintype.card ι:ℝ))*(A+C*d₀)+A'+1).trans_lt hbound
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · linarith [le_abs_self (V n j t).1,b1,mul_nonneg hC.le hD0]
  · linarith [le_abs_self (V n (j+1) t).1,c1,mul_nonneg hC.le hD0]
  · linarith [le_abs_self (V n j t).2.1,b2,mul_nonneg hC.le hD0]
  · linarith [le_abs_self (V n (j+1) t).2.1,c2,mul_nonneg hC.le hD0]
  · change |(V n j t).1-(V n (j+1) t).1|+|(V n j t).2.1-(V n (j+1) t).2.1| <
      δ'*pS (V n j t).1 (V n (j+1) t).1 (V n j t).2.1 (V n (j+1) t).2.1
    have hs : m ≤ pS (V n j t).1 (V n (j+1) t).1 (V n j t).2.1 (V n (j+1) t).2.1 := by unfold pS; linarith
    calc
      _ ≤ 2*C*(d₀/(N n:ℝ)) := by linarith [hsep.1,hsep.2.1]
      _ < δ'*m := hn'
      _ ≤ _ := mul_le_mul_of_nonneg_left hs hδ'.le
  · change m/2 < pS (V n j t).1 (V n (j+1) t).1 (V n j t).2.1 (V n (j+1) t).2.1
    unfold pS
    linarith
  · exact hmNoise.trans_lt (by linarith [mul_nonneg hC.le hD0])
  · exact hZ.trans_lt (by nlinarith)

end IGBlueprint.Lib.N21_1Pair
