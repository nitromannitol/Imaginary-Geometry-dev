import IGBlueprint.Lib.N3_2ActualRetargetMarks

set_option autoImplicit false
noncomputable section
open Set Topology MeasureTheory
namespace IGBlueprint.Lib.N3_2

/-- The moving target normalization has uniform bounds on the
protected rectangle, with its conformal scale bounded away from
zero. All constants depend only on the prior enclosure estimates. -/
theorem combined_retarget_bounds {A J O : ℝ→ℝ} {T N m M L : ℝ}
    (hT : 0≤T) (hN : T≤N) (hm : 0<m) (hM : 0<M) (hL : 0<L)
    (hA : ContinuousOn A (Icc 0 T)) (hO : ContinuousOn O (Icc 0 T)) (hJ : ContinuousOn J (Icc 0 T))
    (hgap : ∀ t∈Icc 0 T,m≤O t-A t ∧ O t-A t≤M)
    (hJb : ∀ t∈Icc 0 T,|J t|≤L) :
    let α := combinedRetargetAlpha A J O
    let β := combinedRetargetBeta A J O
    ∀ t∈Icc 0 T,
      m*Real.exp (-2*N*L^2/m^2)≤α t ∧ α t≤M ∧ |β t|≤1+2*N*M*L^2/m^3 := by
  intro α β t ht
  let f s := J s^2/(O s-A s)^2
  have hgap' (s : ℝ) (hs : s∈Icc 0 T) : 0<O s-A s := hm.trans_le (hgap s hs).1
  have hf : ContinuousOn f (Icc 0 T) := (hJ.pow 2).div ((hO.sub hA).pow 2) fun s hs=>pow_ne_zero 2 (hgap' s hs).ne'
  have hf0 (s : ℝ) : 0≤f s := by dsimp [f];positivity
  have hfB (s : ℝ) (hs : s∈Icc 0 T) : f s≤L^2/m^2 := by
    dsimp [f]
    apply div_le_div₀ (sq_nonneg _) ?_ (pow_pos hm 2) (pow_le_pow_left₀ hm.le (hgap s hs).1 2)
    rw [←sq_abs (J s)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hJb s hs) 2
  have hInt (s : ℝ) (hs : s∈Icc 0 T) : IntervalIntegrable f volume 0 s := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hs.1];exact hf.mono (Icc_subset_Icc_right hs.2)
  have hfi (s : ℝ) (hs : s∈Icc 0 T) : 0≤(∫ u in (0:ℝ)..s,f u) ∧
      (∫ u in (0:ℝ)..s,f u)≤N*L^2/m^2 := by
    refine ⟨intervalIntegral.integral_nonneg hs.1 (fun u _=>hf0 u),?_⟩
    calc (∫ u in (0:ℝ)..s,f u)≤∫ u in (0:ℝ)..s,L^2/m^2 :=
      intervalIntegral.integral_mono_on hs.1 (hInt s hs) intervalIntegrable_const
        (fun u hu=>hfB u ⟨hu.1,hu.2.trans hs.2⟩)
      _=s* (L^2/m^2) := by simp
      _≤N*L^2/m^2 := by rw [mul_div_assoc];exact mul_le_mul_of_nonneg_right (hs.2.trans hN) (by positivity)
  have hα (s : ℝ) (hs : s∈Icc 0 T) : m*Real.exp (-2*N*L^2/m^2)≤α s ∧ α s≤M := by
    have h0 := hgap 0 ⟨le_rfl,hT⟩
    have hh := hfi s hs
    have hl : Real.exp (-2*N*L^2/m^2)≤Real.exp (-2*∫ u in (0:ℝ)..s,f u) := by
      apply Real.exp_le_exp.2;rw [show -2*N*L^2/m^2=(-2)*(N*L^2/m^2) by ring];linarith [hh.2]
    have hu : Real.exp (-2*∫ u in (0:ℝ)..s,f u)≤1 := Real.exp_le_one_iff.2 (by linarith [hh.1])
    dsimp [α,combinedRetargetAlpha,f] at *
    exact ⟨mul_le_mul h0.1 hl (Real.exp_pos _).le (hm.le.trans h0.1),
      (mul_le_mul_of_nonneg_left hu (hm.le.trans h0.1)).trans (by simpa using h0.2)⟩
  let q s := α s*J s^2/(O s-A s)^3
  obtain ⟨hαp,hαc,-⟩ := combined_retarget_coefficients hT hA hJ hO (fun s hs=>sub_pos.1 (hgap' s hs))
  have hq : ContinuousOn q (Icc 0 T) := (hαc.mul (hJ.pow 2)).div ((hO.sub hA).pow 3)
    fun s hs=>pow_ne_zero 3 (hgap' s hs).ne'
  have hqB (s : ℝ) (hs : s∈Icc 0 T) : |q s|≤M*L^2/m^3 := by
    dsimp [q]
    rw [abs_of_nonneg (div_nonneg (mul_nonneg (hαp s).le (sq_nonneg _)) (pow_nonneg (hgap' s hs).le 3))]
    apply div_le_div₀ (by positivity) ?_ (pow_pos hm 3) (pow_le_pow_left₀ hm.le (hgap s hs).1 3)
    apply mul_le_mul (hα s hs).2 _ (sq_nonneg _) hM.le
    rw [←sq_abs (J s)];exact pow_le_pow_left₀ (abs_nonneg _) (hJb s hs) 2
  have hqInt := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=t)
    (f:=q) (C:=M*L^2/m^3) (fun s hs=>by rw [Real.norm_eq_abs];rw [uIcc_of_le ht.1] at hs;exact hqB s ⟨hs.1,hs.2.trans ht.2⟩)
  rw [Real.norm_eq_abs,sub_zero,abs_of_nonneg ht.1] at hqInt
  refine ⟨(hα t ht).1,(hα t ht).2,?_⟩
  unfold β combinedRetargetBeta
  calc |-1-2*∫ u in (0:ℝ)..t,q u|≤|-1|+|2*∫ u in (0:ℝ)..t,q u| := abs_sub _ _
    _≤1+2*(M*L^2/m^3*t) := by rw [abs_mul];norm_num;linarith
    _≤1+2*N*M*L^2/m^3 := by
      have h := mul_le_mul_of_nonneg_left (ht.2.trans hN) (show 0≤M*L^2/m^3 by positivity)
      linarith only [h,show 2*N*M*L^2/m^3=2*(M*L^2/m^3*N) by ring]

end IGBlueprint.Lib.N3_2
