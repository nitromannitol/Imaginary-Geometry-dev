import IGBlueprint.Lib.N21_3CanonicalContract

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Real NNReal
namespace IGBlueprint.Lib.N21_3
open IGBlueprint IGBlueprint.Lib

/-- Coherent passive separators with a common driver have the same
whole-plane history. On short windows a surviving old point always exists,
and the exponential contraction then extends to the entire real clock. -/
theorem canonical_separator_unique {e f : PlaneRay} (he : e.canonical) (hf : f.canonical)
    (hU : e.U=f.U) : e.X=f.X := by
  have hea : e.admissible := ⟨he.1,fun T=>⟨(he.2 T).1,(he.2 T).2.1⟩⟩
  have hfa : f.admissible := ⟨hf.1,fun T=>⟨(hf.2 T).1,(hf.2 T).2.1⟩⟩
  have hUc : Continuous e.U := continuous_iff_continuousAt.2 fun u=>
    ((he.2 (u+1)).1.2.1).continuousAt (Iic_mem_nhds (by linarith))
  let F (u : ℝ) := Real.exp u*(f.cut u-e.cut u)^2
  have hF : Continuous F := Real.continuous_exp.mul
    (((continuous_const.sub (continuous_X_of_admissible hfa)).sub
      (continuous_const.sub (continuous_X_of_admissible hea))).pow 2)
  have hloc (a : ℝ) : ∃ δ>0,∀ u v, u∈Icc (a-δ) (a+δ)→v∈Icc (a-δ) (a+δ)→u<v→F v≤F u := by
    obtain ⟨δ,hδ,g,_,hg⟩ := exists_local_old_path hUc a π
      (show π∈Ioo 0 fullTurn by unfold fullTurn;exact ⟨Real.pi_pos,by linarith [Real.pi_pos]⟩) (η:=1) zero_lt_one
    refine ⟨δ,hδ,fun u v hu hv huv=>?_⟩
    have hsub : Icc u v⊆Icc (a-δ) (a+δ) := Icc_subset_Icc hu.1 hv.2
    have hos : e.oldPoint u v (g u+e.U u) (g v+e.U v) :=
      ⟨g,rfl,rfl,fun w hw=>⟨(hg w (hsub hw)).1,(hg w (hsub hw)).2.mono hsub⟩⟩
    exact canonical_cut_contract he hf hU hUc huv ⟨_,_,hos⟩
  have hanti : Antitone F := by
    intro s t hst
    apply image_le_of_liminf_slope_right_le_deriv_boundary (f:=F) (B:=fun _=>F s) (B':=fun _=>0)
      hF.continuousOn le_rfl continuousOn_const (fun x _=>(hasDerivAt_const x (F s)).hasDerivWithinAt) _ ⟨hst,le_rfl⟩
    intro x hx r hr
    obtain ⟨δ,hδ,hδeq⟩ := hloc x
    have hN : ∀ᶠ z in 𝓝[>] x, z∈Ioo x (x+δ) := by
      exact mem_nhdsWithin_iff_exists_mem_nhds_inter.2
        ⟨Iio (x+δ),Iio_mem_nhds (by linarith),fun z hz=>⟨hz.2,hz.1⟩⟩
    apply Eventually.frequently
    filter_upwards [hN] with z hz
    have hle := hδeq x z ⟨by linarith,by linarith⟩ ⟨by linarith [hz.1],hz.2.le⟩ hz.1
    rw [slope_def_field]
    exact (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hle) (sub_nonneg.2 hz.1.le)).trans_lt hr
  funext t
  have hBound (n : ℕ) : F t≤Real.exp (t-(n:ℝ))*(2*π)^2 := by
    have h := hanti (show t-(n:ℝ)≤t from sub_le_self _ (Nat.cast_nonneg n))
    let u := t-(n:ℝ)
    have h1 : e.cut u∈Icc 0 (2*π) := by
      have hh := ((hea.2 u).1.2.2.2 u le_rfl).1
      unfold PlaneRay.cut fullTurn at *
      exact ⟨by linarith [hh.2],by linarith [hh.1]⟩
    have h2 : f.cut u∈Icc 0 (2*π) := by
      have hh := ((hfa.2 u).1.2.2.2 u le_rfl).1
      unfold PlaneRay.cut fullTurn at *
      exact ⟨by linarith [hh.2],by linarith [hh.1]⟩
    have hab : |f.cut u-e.cut u|≤2*π := abs_le.2 ⟨by linarith [h1.2,h2.1],by linarith [h2.2,h1.1]⟩
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hab 2
    rw [sq_abs] at hsq
    exact h.trans (mul_le_mul_of_nonneg_left hsq (Real.exp_nonneg _))
  have hLim : Tendsto (fun n : ℕ=>Real.exp (t-(n:ℝ))*(2*π)^2) atTop (𝓝 0) := by
    have hn := tendsto_natCast_atTop_atTop (R:=ℝ)
    have h0 := tendsto_neg_atTop_atBot.comp (tendsto_atTop_add_const_left atTop (-t) (tendsto_natCast_atTop_atTop (R:=ℝ)))
    have h1 : Tendsto (fun n : ℕ=>t-(n:ℝ)) atTop atBot := by
      exact h0.congr (fun n=>by simp [Function.comp_apply];ring)
    have h : Tendsto (fun n : ℕ=>Real.exp (t-(n:ℝ))) atTop (𝓝 0) := Real.tendsto_exp_atBot.comp h1
    simpa only [zero_mul] using h.mul_const ((2*π)^2)
  have hzero : F t≤0 := le_of_tendsto_of_tendsto tendsto_const_nhds hLim (Eventually.of_forall hBound)
  have hd : f.cut t-e.cut t=0 := by
    have hsq : (f.cut t-e.cut t)^2≤0 := by
      by_contra hn
      exact (not_le_of_gt (mul_pos (Real.exp_pos t) (lt_of_not_ge hn))) hzero
    nlinarith
  unfold PlaneRay.cut at hd
  linarith

end IGBlueprint.Lib.N21_3
