import IGBlueprint.Lib.N21_1PairSegment
import IGBlueprint.Lib.N21_1PairMeshEvent
import IGBlueprint.Lib.N21_1PairTestCost
import IGBlueprint.Lib.N21_1PairCornerLimit

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal Real

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.StrongW

/-- The expected subdivision comparison for two random starts whose widths
are bounded below and whose initial states are bounded. The estimate's
constant depends only on the weights, the time horizon, and the selected
bounded-width test. In particular the two localization bounds disappear
from the right-hand side. -/
theorem extended_subdivision_expectation {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {q μ l r : ℝ} (hq : 0 < q) (hl : -2 < l) (hr : -2 < r) (w : Wts r l)
    {R : ℝ → ℝ} (hR : LipschitzWith 51 R) (hRb : ∀ x, |R x| ≤ 5)
    (hRp : ∀ x > 0, 1/x ≤ 2/x+R x)
    {K : ℝ} (hK : 0 ≤ K) (hgen : w.GenBound (extendedK q μ l r) K)
    {ψ : ℝ × (ℝ × ℝ) → ℝ} {Lip : ℝ≥0} (hψ : LipschitzWith Lip ψ)
    {Mb A : ℝ} (hMb : 0 ≤ Mb) (hA : 1 ≤ A) (hψb : ∀ v, |ψ v| ≤ Mb)
    (hψsupp : ∀ v : ℝ × (ℝ × ℝ), A < v.1+v.2.1 → ψ v = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {F : Filtration ℝ≥0 mΩ} {m A₀ : ℝ} (hm : 0 < m) (hA₀ : 0 ≤ A₀)
      {z₀ z₁ : Ω → ℝ × (ℝ × ℝ)} (hzm₀ : Measurable[F 0] z₀) (hzm₁ : Measurable[F 0] z₁)
      (hz₀ : ∀ ω, 0 ≤ (z₀ ω).1 ∧ 0 ≤ (z₀ ω).2.1) (hz₁ : ∀ ω, 0 ≤ (z₁ ω).1 ∧ 0 ≤ (z₁ ω).2.1)
      (hw₀ : ∀ ω, m ≤ (z₀ ω).1+(z₀ ω).2.1) (hw₁ : ∀ ω, m ≤ (z₁ ω).1+(z₁ ω).2.1)
      (hb₀ : ∀ ω, ‖z₀ ω‖ ≤ A₀) (hb₁ : ∀ ω, ‖z₁ ω‖ ≤ A₀)
      (hnull : ∀ S : Set Ω, MeasurableSet S → P S = 0 → MeasurableSet[F 0] S)
      {B : ℝ≥0 → Ω → ℝ} (hB : IsFilteredBrownianReal F B P)
      (hBc : ∀ ω, Continuous (B · ω)) (hB₀ : ∀ ω, B 0 ω = 0)
      (hmart : Martingale (fun t ω => Real.sqrt q*B t ω) F P)
      {T : ℝ≥0} {ξ : Ω → ℝ≥0} (hξ : IsStoppingTime F fun ω => (ξ ω : WithTop ℝ≥0))
      (hξT : ∀ ω, ξ ω ≤ T)
      (U₀ : IterPaths F z₀) (U₁ : IterPaths F z₁)
      (hU₀ : ∀ᵐ ω ∂P, ExtendedPairPath q μ l r R (B · ω) (fun t => (U₀.1 t ω).1)
        (fun t => (U₀.1 t ω).2.1) (fun t => (U₀.1 t ω).2.2) T)
      (hU₁ : ∀ᵐ ω ∂P, ExtendedPairPath q μ l r R (B · ω) (fun t => (U₁.1 t ω).1)
        (fun t => (U₁.1 t ω).2.1) (fun t => (U₁.1 t ω).2.2) T),
      (∫ ω, |ψ (U₀.1 (ξ ω) ω)-ψ (U₁.1 (ξ ω) ω)| ∂P) ≤
      C*Real.exp (K*T)*∫ ω,
        (|(z₀ ω).1-(z₁ ω).1|+|(z₀ ω).2.1-(z₁ ω).2.1|+|(z₀ ω).2.2-(z₁ ω).2.2|)*
        ((max ((z₀ ω).1+(z₀ ω).2.1) ((z₁ ω).1+(z₁ ω).2.1)/2)^(-w.α)*(2/(1-w.α))) ∂P := by
  obtain ⟨Cψ,hCψ,hψcost⟩ := test_difference_le_cost hl hr w hψ hMb hA hψb hψsupp
  let Cw := max w.Mw w.η
  have hCw : 0 ≤ Cw := w.hη.le.trans (le_max_right _ _)
  refine ⟨Cψ*Cw,mul_nonneg hCψ hCw,?_⟩
  intro F m A₀ hm hA₀ z₀ z₁ hzm₀ hzm₁ hz₀ hz₁ hw₀ hw₁ hb₀ hb₁ hnull B hB hBc hB₀ hmart T ξ hξ hξT U₀ U₁ hU₀ hU₁
  classical
  obtain ⟨δ,hδ,hcond⟩ := cond_extended_pair (q := q) (μ := μ) w hRb hR
  have hδm : 0 < δ*m := mul_pos hδ hm
  obtain ⟨J,hJ⟩ := exists_nat_gt (4*A₀/(δ*m))
  let N (n : ℕ) := n+J+1
  have hN (n : ℕ) : 0 < N n := by dsimp [N]; omega
  have hNr (n : ℕ) : 0 < (N n:ℝ) := by exact_mod_cast hN n
  let Ncut (n : ℕ) : ℝ := 2*A₀+n+1
  have hNcut (n : ℕ) : 0 ≤ Ncut n := by dsimp [Ncut]; positivity
  have hNcut_lim : Tendsto Ncut atTop atTop := by
    simpa [Ncut,add_comm,add_left_comm,add_assoc] using
      (tendsto_atTop_add_const_right atTop (2*A₀+1) tendsto_natCast_atTop_atTop)
  have hsep₀ (n : ℕ) : 4*A₀/(N n:ℝ) < δ*m := by
    apply (div_lt_iff₀ (hNr n)).2
    have h' : 4*A₀ < (J:ℝ)*(δ*m) := (div_lt_iff₀ hδm).1 hJ
    have hN' : (J:ℝ) ≤ (N n:ℝ) := Nat.cast_le.2 (by dsimp [N]; omega)
    exact h'.trans_le (by nlinarith [mul_le_mul_of_nonneg_right hN' hδm.le])
  obtain ⟨U,hU⟩ := exists_extended_subdivision hq hl hr hm hzm₀ hzm₁ hz₀ hz₁ hw₀ hw₁ hnull hB hBc hB₀ hR hRb hRp T N
  let X (n j : ℕ) (t : ℝ≥0) (ω : Ω) := ((U n j).1 t ω).1
  let Y (n j : ℕ) (t : ℝ≥0) (ω : Ω) := ((U n j).1 t ω).2.1
  let W (n j : ℕ) (t : ℝ≥0) (ω : Ω) := ((U n j).1 t ω).2.2
  let M (t : ℝ≥0) (ω : Ω) := Real.sqrt q*B t ω
  let τ (n j : ℕ) := extendedPairExit M (X n j) (X n (j+1)) (Y n j) (Y n (j+1)) (W n j) (W n (j+1)) δ (m/2) (Ncut n) T ξ
  let baseCost (n j : ℕ) (ω : Ω) := pairCost w (X n j) (X n (j+1)) (Y n j) (Y n (j+1)) (W n j) (W n (j+1)) 0 ω
  let cost (n j : ℕ) (ω : Ω) := if j < N n then Cψ*pairCost w (X n j) (X n (j+1)) (Y n j) (Y n (j+1)) (W n j) (W n (j+1)) (min T (τ n j ω)) ω else 0
  have hxm (n j : ℕ) : StronglyAdapted F (X n j) := fun t => ((U n j).2.1 t).fst.stronglyMeasurable
  have hym (n j : ℕ) : StronglyAdapted F (Y n j) := fun t => ((U n j).2.1 t).snd.fst.stronglyMeasurable
  have hwm (n j : ℕ) : StronglyAdapted F (W n j) := fun t => ((U n j).2.1 t).snd.snd.stronglyMeasurable
  have hxc (n j : ℕ) (ω : Ω) : Continuous (X n j · ω) := ((U n j).2.2.1 ω).fst
  have hyc (n j : ℕ) (ω : Ω) : Continuous (Y n j · ω) := ((U n j).2.2.1 ω).snd.fst
  have hwc (n j : ℕ) (ω : Ω) : Continuous (W n j · ω) := ((U n j).2.2.1 ω).snd.snd
  have hinit (n j : ℕ) (ω : Ω) :
      0 ≤ X n j 0 ω ∧ 0 ≤ Y n j 0 ω ∧ m ≤ X n j 0 ω+Y n j 0 ω := by
    change 0 ≤ ((U n j).1 0 ω).1 ∧ 0 ≤ ((U n j).1 0 ω).2.1 ∧ m ≤ ((U n j).1 0 ω).1+((U n j).1 0 ω).2.1
    rw [(U n j).2.2.2]
    exact subdivisionState_nonneg_width (hz₀ ω) (hz₁ ω) (hw₀ ω) (hw₁ ω)
  have hnb (n j : ℕ) (ω : Ω) : ‖(U n j).1 0 ω‖ ≤ A₀ := by
    rw [(U n j).2.2.2]
    exact subdivisionState_norm_le (hb₀ ω) (hb₁ ω)
  have hinitReg (n j : ℕ) (hj : j < N n) (ω : Ω) :
      pairSt M (X n j) (X n (j+1)) (Y n j) (Y n (j+1)) (W n j) (W n (j+1)) 0 ω ∈
        extendedRegO δ (m/2) (Ncut n) := by
    have hnorm := hnb n j ω
    have hnorm' := hnb n (j+1) ω
    have hi := hinit n j ω
    have hi' := hinit n (j+1) ω
    have hdist : ‖(U n j).1 0 ω-(U n (j+1)).1 0 ω‖ ≤ (2*A₀)/(N n:ℝ) := by
      rw [(U n j).2.2.2,(U n (j+1)).2.2.2,subdivisionState_dist hj]
      exact div_le_div_of_nonneg_right ((norm_sub_le _ _).trans (by linarith [hb₀ ω,hb₁ ω])) (hNr n).le
    simp only [Prod.norm_def,max_le_iff,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs] at hdist
    rw [Prod.norm_def,Prod.norm_def,max_le_iff,max_le_iff,Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs] at hnorm hnorm'
    change X n j 0 ω < Ncut n ∧ X n (j+1) 0 ω < Ncut n ∧ Y n j 0 ω < Ncut n ∧ Y n (j+1) 0 ω < Ncut n ∧ _ ∧ _ ∧ _ ∧ _
    have hcut : 2*A₀ < Ncut n := by dsimp [Ncut]; linarith [Nat.cast_nonneg (α := ℝ) n]
    simp only [pairSt]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
    · exact ((le_abs_self _).trans hnorm.1).trans_lt (by linarith)
    · exact ((le_abs_self _).trans hnorm'.1).trans_lt (by linarith)
    · exact ((le_abs_self _).trans hnorm.2.1).trans_lt (by linarith)
    · exact ((le_abs_self _).trans hnorm'.2.1).trans_lt (by linarith)
    · have hS : m ≤ pS (X n j 0 ω) (X n (j+1) 0 ω) (Y n j 0 ω) (Y n (j+1) 0 ω) := by unfold pS; linarith [hi.2.2,hi'.2.2]
      calc
        _ ≤ 4*A₀/(N n:ℝ) := by
          change |((U n j).1 0 ω).1-((U n (j+1)).1 0 ω).1|+|((U n j).1 0 ω).2.1-((U n (j+1)).1 0 ω).2.1| ≤ _
          have hb := add_le_add hdist.1 hdist.2.1
          exact hb.trans_eq (by ring)
        _ < δ*m := hsep₀ n
        _ ≤ _ := mul_le_mul_of_nonneg_left hS hδ.le
    · unfold pS
      linarith [hi.2.2,hi'.2.2]
    · change |Real.sqrt q*B 0 ω| < Ncut n
      rw [hB₀,mul_zero,abs_zero]
      exact (by linarith : 0 ≤ 2*A₀).trans_lt hcut
    · exact (abs_sub _ _).trans_lt (by linarith [hnorm.2.2,hnorm'.2.2])
  have hpair (n j : ℕ) (hj : j < N n) (t : ℝ≥0) :=
    extended_pair_integral_cost_le hl hr w hRb hR.continuous hK hgen hcond
      (B := B) (M := M) (x₁ := X n j) (x₂ := X n (j+1)) (y₁ := Y n j) (y₂ := Y n (j+1))
      (W₁ := W n j) (W₂ := W n (j+1)) (fun _ _ => rfl) hB₀ hmart
      ⟨hxm n j,hxm n (j+1),hym n j,hym n (j+1),hwm n j,hwm n (j+1)⟩
      (fun ω => ⟨continuous_const.mul (hBc ω),hxc n j ω,hxc n (j+1) ω,hyc n j ω,hyc n (j+1) ω,hwc n j ω,hwc n (j+1) ω⟩)
      hnull (show 0 < m/2 by positivity) (hNcut n) hξ (hinitReg n j hj)
      (fun ω => ⟨(hinit n j ω).1,(hinit n (j+1) ω).1,(hinit n j ω).2.1,(hinit n (j+1) ω).2.1⟩)
      (hU.mono fun ω hw => ⟨hw n j,hw n (j+1)⟩) t
  have hCi (n j : ℕ) : Integrable (cost n j) P := by
    by_cases hj : j < N n
    · simpa only [cost,hj,if_true,τ] using (hpair n j hj T).1.const_mul Cψ
    · simp only [cost,hj,if_false]
      exact integrable_zero _ _ _
  have hCi₀ (n j : ℕ) (hj : j < N n) : Integrable (baseCost n j) P := by
    simpa only [baseCost,min_eq_left (zero_le : (0:ℝ≥0) ≤ _)] using (hpair n j hj 0).1
  let d (ω : Ω) := Cw*(|(z₀ ω).1-(z₁ ω).1|+|(z₀ ω).2.1-(z₁ ω).2.1|+|(z₀ ω).2.2-(z₁ ω).2.2|)
  let s₀ (ω : Ω) := (z₀ ω).1+(z₀ ω).2.1
  let s₁ (ω : Ω) := (z₁ ω).1+(z₁ ω).2.1
  let G (ω : Ω) := d ω*((max (s₀ ω) (s₁ ω)/2)^(-w.α)*(2/(1-w.α)))
  have hG₀ (ω : Ω) : 0 ≤ G ω := by
    have hs : 0 ≤ max (s₀ ω) (s₁ ω)/2 := div_nonneg ((hm.le.trans (hw₀ ω)).trans (le_max_left _ _)) (by norm_num)
    exact mul_nonneg (mul_nonneg hCw (by positivity))
      (mul_nonneg (Real.rpow_nonneg hs _) (div_nonneg (by norm_num) (sub_nonneg.2 w.hα1.le)))
  have hG : Integrable G P := by
    have hzm₀' := hzm₀.mono (F.le 0) le_rfl
    have hzm₁' := hzm₁.mono (F.le 0) le_rfl
    have hGm : Measurable G := by
      unfold G d s₀ s₁
      fun_prop
    have hα : 0 < w.α := by linarith [w.hc,w.hcα]
    have hGbound (ω : Ω) : G ω ≤ (Cw*(6*A₀))*((m/2)^(-w.α)*(2/(1-w.α))) := by
      have hh₀ := hb₀ ω
      have hh₁ := hb₁ ω
      rw [Prod.norm_def,Prod.norm_def,max_le_iff,max_le_iff,Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs] at hh₀ hh₁
      have hdiff : |(z₀ ω).1-(z₁ ω).1|+|(z₀ ω).2.1-(z₁ ω).2.1|+|(z₀ ω).2.2-(z₁ ω).2.2| ≤ 6*A₀ := by
        have h₁ := abs_sub (z₀ ω).1 (z₁ ω).1
        have h₂ := abs_sub (z₀ ω).2.1 (z₁ ω).2.1
        have h₃ := abs_sub (z₀ ω).2.2 (z₁ ω).2.2
        linarith [hh₀.1,hh₀.2.1,hh₀.2.2,hh₁.1,hh₁.2.1,hh₁.2.2]
      have hp : (max (s₀ ω) (s₁ ω)/2)^(-w.α) ≤ (m/2)^(-w.α) :=
        Real.rpow_le_rpow_of_nonpos (show 0 < m/2 by positivity)
          (div_le_div_of_nonneg_right ((hw₀ ω).trans (le_max_left _ _)) (by norm_num)) (neg_nonpos.2 hα.le)
      have hspos : 0 ≤ max (s₀ ω) (s₁ ω)/2 := div_nonneg ((hm.le.trans (hw₀ ω)).trans (le_max_left _ _)) (by norm_num)
      have hden : 0 ≤ 2/(1-w.α) := div_nonneg (by norm_num) (sub_nonneg.2 w.hα1.le)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hdiff hCw)
        (mul_le_mul_of_nonneg_right hp hden) (mul_nonneg (Real.rpow_nonneg hspos _) hden)
        (mul_nonneg hCw (mul_nonneg (by norm_num) hA₀))
    exact (integrable_const _).mono' hGm.aestronglyMeasurable (ae_of_all _ fun ω => by rw [Real.norm_eq_abs,abs_of_nonneg (hG₀ ω)]; exact hGbound ω)
  have hbase (n : ℕ) : (∑ j ∈ Finset.range (N n), ∫ ω, baseCost n j ω ∂P) ≤ ∫ ω, G ω ∂P := by
    apply integral_mesh_cost_bound (fun ω => hm.trans_le (hw₀ ω)) (fun ω => hm.trans_le (hw₁ ω))
      (fun ω => mul_nonneg hCw (by positivity)) (by linarith [w.hc,w.hcα]) w.hα1 (hN n) (hCi₀ n) ?_ hG
    intro j hj ω
    have hh := initial_subdivision_cost hl hr w (W₀ := (z₀ ω).2.2) (W₁ := (z₁ ω).2.2)
      (hz₀ ω).1 (hz₁ ω).1 (hz₀ ω).2 (hz₁ ω).2
      (hm.trans_le (hw₀ ω)) (hm.trans_le (hw₁ ω)) hj
    change w.D _ _ _ _ _ ≤ _ at hh
    unfold baseCost pairCost X Y W
    rw [(U n j).2.2.2,(U n (j+1)).2.2.2]
    dsimp only
    rw [subdivisionState_of_le (hN n) hj.le,subdivisionState_of_le (hN n) (Nat.succ_le_of_lt hj)]
    simpa only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,d,Cw,s₀,s₁] using hh
  have hmean (n : ℕ) : (∑ j ∈ Finset.range (N n), ∫ ω, cost n j ω ∂P) ≤
      Cψ*Real.exp (K*T)*∫ ω, G ω ∂P := by
    have he : (∑ j ∈ Finset.range (N n), ∫ ω, cost n j ω ∂P) ≤
        ∑ j ∈ Finset.range (N n), Cψ*Real.exp (K*T)*(∫ ω, baseCost n j ω ∂P) := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' := Finset.mem_range.1 hj
      simp only [cost,hj',if_true,intervalIntegral.integral_const_mul,integral_const_mul]
      refine (mul_le_mul_of_nonneg_left (hpair n j hj' T).2 hCψ).trans_eq ?_
      simp only [baseCost]
      ring
    refine he.trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hbase n) (by positivity)
  -- On each good sample, all sufficiently fine subdivision cells remain
  -- inside the common localization region until the requested stop.
  have hmesh : ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      |ψ (U₀.1 (ξ ω) ω)-ψ (U₁.1 (ξ ω) ω)| ≤ ∑ j ∈ Finset.range (N n), cost n j ω := by
    filter_upwards [hU,hU₀,hU₁] with ω hu hu₀ hu₁
    have hinside := mesh_eventually_inside (q := q) (μ := μ) hl hr hm hδ hR hRb hRp (hBc ω) T
      (J := J) (z₀ := z₀ ω) (z₁ := z₁ ω) (hw₀ ω) (hw₁ ω)
      (V := fun n j t => (U n j).1 t ω) (fun n j => (U n j).2.2.1 ω)
      (fun n j hj => ((U n j).2.2.2 ω).trans (subdivisionState_of_le (hN n) hj _ _))
      (fun n j _ => hu n j) hNcut_lim
    filter_upwards [hinside] with n hn
    have hleft : (U n 0).1 (ξ ω) ω = U₀.1 (ξ ω) ω := by
      have he : (U n 0).1 0 ω = U₀.1 0 ω := by
        rw [(U n 0).2.2.2,U₀.2.2.2]
        exact subdivisionState_zero _ _
      have hc₁ := (U n 0).2.2.1 ω
      have hc₂ := U₀.2.2.1 ω
      have hh := extended_pair_uniqueness hl hr hR hRb hRp (hu n 0) hu₀ hc₁.fst hc₂.fst hc₁.snd.fst hc₂.snd.fst
        hc₁.snd.snd hc₂.snd.snd (congrArg Prod.fst he) (congrArg (fun v => v.2.1) he) (congrArg (fun v => v.2.2) he)
        (hm.trans_le (hinit n 0 ω).2.2) (ξ ω) (hξT ω)
      exact Prod.ext hh.1 (Prod.ext hh.2.1 hh.2.2)
    have hright : (U n (N n)).1 (ξ ω) ω = U₁.1 (ξ ω) ω := by
      have he : (U n (N n)).1 0 ω = U₁.1 0 ω := by
        rw [(U n (N n)).2.2.2,U₁.2.2.2]
        exact subdivisionState_last (hN n) _ _
      have hc₁ := (U n (N n)).2.2.1 ω
      have hc₂ := U₁.2.2.1 ω
      have hh := extended_pair_uniqueness hl hr hR hRb hRp (hu n (N n)) hu₁ hc₁.fst hc₂.fst hc₁.snd.fst hc₂.snd.fst
        hc₁.snd.snd hc₂.snd.snd (congrArg Prod.fst he) (congrArg (fun v => v.2.1) he) (congrArg (fun v => v.2.2) he)
        (hm.trans_le (hinit n (N n) ω).2.2) (ξ ω) (hξT ω)
      exact Prod.ext hh.1 (Prod.ext hh.2.1 hh.2.2)
    rw [← hleft,← hright,abs_sub_comm]
    refine (abs_telescope_le (fun j => ψ ((U n j).1 (ξ ω) ω)) (N n)).trans (Finset.sum_le_sum fun j hj => ?_)
    have hj' := Finset.mem_range.1 hj
    have hno : ¬ ∃ s ∈ Icc 0 T, pairSt M (X n j) (X n (j+1)) (Y n j) (Y n (j+1)) (W n j) (W n (j+1)) s ω ∈
        (extendedRegO δ (m/2) (Ncut n))ᶜ := by
      rintro ⟨s,hs,hbad⟩
      exact hbad (hn j hj' s hs.2)
    have hτeq : τ n j ω = ξ ω := by simp only [τ,extendedPairExit,hittingBtwn,hno,if_false,min_eq_right (hξT ω)]
    simp only [cost,hj',if_true,hτeq,min_eq_right (hξT ω)]
    rw [abs_sub_comm]
    have hwidth : 0 < pS (X n j (ξ ω) ω) (X n (j+1) (ξ ω) ω) (Y n j (ξ ω) ω) (Y n (j+1) (ξ ω) ω) :=
      (show 0 < m/2 by positivity).trans (hn j hj' (ξ ω) (hξT ω)).2.2.2.2.2.1
    obtain ⟨hx,hy⟩ := (hu n j).nonneg _ (hξT ω)
    obtain ⟨hx',hy'⟩ := (hu n (j+1)).nonneg _ (hξT ω)
    exact hψcost _ _ _ _ _ _ hx hx' hy hy' hwidth
  let f (ω : Ω) := |ψ (U₀.1 (ξ ω) ω)-ψ (U₁.1 (ξ ω) ω)|
  have hfm : Measurable f := by
    have hRead (U : IterPaths F z₀) : Measurable (fun ω => ψ (U.1 (ξ ω) ω)) := by
      have hh := adapted_stop (Y := fun t ω => ψ (U.1 t ω))
        (fun t => (hψ.continuous.measurable.comp (U.2.1 t)).stronglyMeasurable)
        (fun ω => hψ.continuous.comp (U.2.2.1 ω)) hξ T
      simpa only [min_eq_right (hξT _)] using hh.measurable.mono (F.le T) le_rfl
    have hRead' : Measurable (fun ω => ψ (U₁.1 (ξ ω) ω)) := by
      have hh := adapted_stop (Y := fun t ω => ψ (U₁.1 t ω))
        (fun t => (hψ.continuous.measurable.comp (U₁.2.1 t)).stronglyMeasurable)
        (fun ω => hψ.continuous.comp (U₁.2.2.1 ω)) hξ T
      simpa only [min_eq_right (hξT _)] using hh.measurable.mono (F.le T) le_rfl
    exact ((hRead U₀).sub hRead').abs
  have hfi : Integrable f P := (integrable_const (2*Mb)).mono' hfm.aestronglyMeasurable
    (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs,abs_of_nonneg (abs_nonneg _)]
      exact (abs_sub _ _).trans (by linarith [hψb (U₀.1 (ξ ω) ω),hψb (U₁.1 (ξ ω) ω)]))
  -- The costs are nonnegative because the good paths stay nonnegative;
  -- changing their values on exceptional samples does not affect any integral.
  let cost' (n j : ℕ) (ω : Ω) := max 0 (cost n j ω)
  have hcost' (n j : ℕ) : cost' n j =ᵐ[P] cost n j := by
    filter_upwards [hU] with ω hw
    by_cases hj : j < N n
    · simp only [cost',cost,hj,if_true]
      apply max_eq_right
      apply mul_nonneg hCψ
      unfold pairCost Wts.D Wts.Lw
      let s := min T (τ n j ω)
      have hS₁ := (hinit n j ω).2.2.trans ((hw n j).width_growth (hxc n j ω) (hyc n j ω) hR.continuous hRp s (min_le_left _ _)).2
      have hS₂ := (hinit n (j+1) ω).2.2.trans ((hw n (j+1)).width_growth (hxc n (j+1) ω) (hyc n (j+1) ω) hR.continuous hRp s (min_le_left _ _)).2
      have hS : 0 < pS (X n j s ω) (X n (j+1) s ω) (Y n j s ω) (Y n (j+1) s ω) := by unfold pS; linarith
      have hn₁ := (hw n j).nonneg s (min_le_left _ _)
      have hn₂ := (hw n (j+1)).nonneg s (min_le_left _ _)
      have hu' : ((X n j s ω+X n (j+1) s ω)/2)/pS (X n j s ω) (X n (j+1) s ω) (Y n j s ω) (Y n (j+1) s ω) ∈ Icc 0 1 := by
        refine ⟨div_nonneg (div_nonneg (add_nonneg hn₁.1 hn₂.1) (by norm_num)) hS.le,(div_le_one hS).2 ?_⟩
        unfold pS
        linarith [hn₁.2,hn₂.2]
      have hmin := w.mw_pos hr hl
      exact mul_nonneg (Real.rpow_nonneg hS.le _) (by
        have hff := hmin.le.trans (w.mw_le_f hu')
        have hgg := hmin.le.trans (w.mw_le_g hu')
        exact add_nonneg (add_nonneg (mul_nonneg hff (abs_nonneg _)) (mul_nonneg hgg (abs_nonneg _)))
          (mul_nonneg w.hη.le (abs_nonneg _)))
    · simp [cost',cost,hj]
  have hmean' (n : ℕ) : (∑ j ∈ Finset.range (N n), ∫ ω, cost' n j ω ∂P) ≤
      Cψ*Real.exp (K*T)*∫ ω, G ω ∂P := by
    rw [Finset.sum_congr rfl (fun j _ => integral_congr_ae (hcost' n j))]
    exact hmean n
  have hK' : 0 ≤ Cψ*Real.exp (K*T)*∫ ω, G ω ∂P := by
    have hg₀ : 0 ≤ ∫ ω, G ω ∂P := integral_nonneg hG₀
    positivity
  have hfin := integral_telescope_bound hfi (fun ω => abs_nonneg _)
    (fun n j => (hCi n j).congr (hcost' n j).symm) (fun n j ω => le_max_left _ _) hK' hmean'
    (hmesh.mono fun ω hw => hw.mono fun n hn => hn.trans (Finset.sum_le_sum fun j _ => le_max_right _ _))
  change (∫ ω, f ω ∂P) ≤ _
  refine hfin.trans_eq ?_
  have he : G = fun ω => Cw*((|(z₀ ω).1-(z₁ ω).1|+|(z₀ ω).2.1-(z₁ ω).2.1|+|(z₀ ω).2.2-(z₁ ω).2.2|)*
    ((max ((z₀ ω).1+(z₀ ω).2.1) ((z₁ ω).1+(z₁ ω).2.1)/2)^(-w.α)*(2/(1-w.α)))) := by
    funext ω; dsimp [G,d,s₀,s₁]; ring
  rw [he,integral_const_mul]
  ring

end IGBlueprint.Lib.N21_1Pair
