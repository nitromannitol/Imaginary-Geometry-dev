import IGBlueprint.Lib.N3_2ZhanRetargetAxis
import InteractingSLE.Spec.Zhan.TargetChangeProcessBrownianGood

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N3_2
open InteractingSLE.Zhan.Retarget

/-- A finite retargeted capacity horizon with its old-target gap in a
compact positive interval forces the original target gap to stay in
a compact positive interval, and the original capacity horizon to be
finite. This is the deterministic obstruction to a premature finite
retargeted lifetime. -/
theorem original_gap_compact_of_finite_retarget {d m M : ℝ} (hd : 0<d) (hm : 0<m) (hM : 0<M)
    {W V : ℝ≥0 → ℝ} {T : ℝ≥0∞} (hT : 0<T) (hsep : SepUpTo W V T)
    (hbound : ∀ t : ℝ≥0,(t:ℝ≥0∞)<T  →  m≤alpha d W V t/gap W V t ∧ alpha d W V t/gap W V t≤M)
    (hfin : newHorizon d W V T≠⊤) :
    T≠⊤ ∧ ∃ l L : ℝ,0<l ∧ ∀ t : ℝ≥0,(t:ℝ≥0∞)<T  →  l≤gap W V t ∧ gap W V t≤L := by
  let S := (newHorizon d W V T).toReal
  have hS : 0≤S := ENNReal.toReal_nonneg
  have hclk (t : ℝ≥0) (ht : (t:ℝ≥0∞)<T) : clk (rate d W V) t≤S := by
    have he : ENNReal.ofReal (clk (rate d W V) t)≤newHorizon d W V T :=
      le_iSup_of_le t (le_iSup_of_le ht le_rfl)
    exact (ENNReal.ofReal_le_iff_le_toReal hfin).1 he
  have hI (t : ℝ≥0) (ht : (t:ℝ≥0∞)<T) : IntervalIntegrable (fun u=>(gap W V u^2)⁻¹) volume 0 t := by
    have h := hsep.isSep_of_lt ht
    exact ((h.cont_vk.sub h.cont_w).pow 2 |>.inv₀ (fun u hu=>pow_ne_zero 2 (h.pos u hu).ne')).intervalIntegrable_of_Icc t.2
  have hα (t : ℝ≥0) (ht : (t:ℝ≥0∞)<T) :
      d*Real.exp (-2*(S/m^2))≤alpha d W V t ∧ alpha d W V t≤d := by
    have h := hsep.isSep_of_lt ht
    have hR := h.isRate hd
    have hineq (u : ℝ) (hu : u∈Icc (0:ℝ) t) : m^2*(gap W V u^2)⁻¹≤rate d W V u := by
      have hut : u.toNNReal≤t := Real.toNNReal_le_iff_le_coe.2 hu.2
      have hb := (hbound _ ((ENNReal.coe_le_coe.2 hut).trans_lt ht)).1
      rw [Real.coe_toNNReal _ hu.1] at hb
      have hq := h.pos u hu
      have hαp := alpha_pos hd W V u
      have h2 : m^2≤(alpha d W V u/gap W V u)^2 := pow_le_pow_left₀ hm.le hb _
      unfold rate
      rw [div_pow] at h2
      exact (mul_le_mul_of_nonneg_right h2 (inv_nonneg.mpr (sq_nonneg _))).trans_eq (by field_simp [hq.ne'] <;> ring)
    have hi := intervalIntegral.integral_mono_on t.2 ((hI t ht).const_mul _) (hR.intervalIntegrable ⟨le_rfl,t.2⟩ ⟨t.2,le_rfl⟩) hineq
    rw [intervalIntegral.integral_const_mul] at hi
    have hIle : (∫ u in (0:ℝ)..t,(gap W V u^2)⁻¹)≤S/m^2 := (le_div_iff₀ (sq_pos_of_pos hm)).2 (by simpa [mul_comm,clk] using hi.trans (hclk t ht))
    have hIn : 0≤∫ u in (0:ℝ)..t,(gap W V u^2)⁻¹ :=
      intervalIntegral.integral_nonneg t.2 (fun u _=>inv_nonneg.mpr (sq_nonneg _))
    unfold alpha
    exact ⟨mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hd.le,
      mul_le_of_le_one_right hd.le (Real.exp_le_one_iff.2 (by linarith))⟩
  let l := d*Real.exp (-2*(S/m^2))/M
  let L := d/m
  have hl : 0<l := by dsimp [l]; positivity
  have hL : 0<L := by dsimp [L]; positivity
  have hgap (t : ℝ≥0) (ht : (t:ℝ≥0∞)<T) : l≤gap W V t ∧ gap W V t≤L := by
    have hq := (hsep.isSep_of_lt ht).pos t ⟨t.2,le_rfl⟩
    obtain ⟨hlo,hhi⟩ := hbound t ht
    obtain ⟨hαlo,hαhi⟩ := hα t ht
    dsimp [l,L]
    exact ⟨(div_le_iff₀ hM).2 (by linarith [(div_le_iff₀ hq).1 hhi]),
      (le_div_iff₀ hm).2 (by linarith [(le_div_iff₀ hq).1 hlo])⟩
  refine ⟨?_,l,L,hl,hgap⟩
  intro htop
  let c := m^2/L^2
  have hc : 0<c := by dsimp [c]; positivity
  let t : ℝ≥0 := (S/c+1).toNNReal
  have ht : (t:ℝ≥0∞)<T := by rw [htop]; exact ENNReal.coe_lt_top
  have hrate (u : ℝ) (hu : u∈Icc (0:ℝ) t) : c≤rate d W V u := by
    have hut : u.toNNReal≤t := Real.toNNReal_le_iff_le_coe.2 hu.2
    have huT := (ENNReal.coe_le_coe.2 hut).trans_lt ht
    have hb := (hbound _ huT).1
    have hq := (hgap _ huT).2
    rw [Real.coe_toNNReal _ hu.1] at hb hq
    have hp := (hsep.isSep_of_lt ht).pos u hu
    have hsq := pow_le_pow_left₀ hm.le hb 2
    have hsq' := pow_le_pow_left₀ hp.le hq 2
    calc
      c≤m^2/(gap W V u)^2 :=
        div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hp) hsq'
      _≤(alpha d W V u/gap W V u)^2/(gap W V u)^2 :=
        div_le_div_of_nonneg_right hsq (sq_nonneg _)
      _=rate d W V u := by unfold rate; field_simp [hp.ne'] <;> ring
  have h := (hsep.isSep_of_lt ht).isRate hd
  have hi := intervalIntegral.integral_mono_on t.2 (continuous_const.intervalIntegrable _ _) (h.intervalIntegrable ⟨le_rfl,t.2⟩ ⟨t.2,le_rfl⟩) hrate
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hi
  have hh := hi.trans (hclk t ht)
  dsimp [t] at hh
  rw [max_eq_left (show 0≤S/c+1 by positivity),add_mul,div_mul_cancel₀ _ hc.ne',one_mul] at hh
  linarith

end IGBlueprint.Lib.N3_2
