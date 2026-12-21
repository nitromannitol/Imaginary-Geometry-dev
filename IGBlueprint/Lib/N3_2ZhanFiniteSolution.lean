import IGBlueprint.Lib.N3_2ZhanClip
import IGBlueprint.Lib.N3_2ZhanFirstExit
import IGBlueprint.Lib.N3_2ZhanGapDifference
import IGBlueprint.Lib.N3_2ZhanUniform

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal

namespace IGBlueprint.Lib.N3_2

/-- For separated positive initial gaps and a continuous driving noise
with a positive ordinary Bessel reference, the intermediate evolution
exists throughout every finite interval. The clipping is never active,
by comparison and exponential separation of the two force points. -/
theorem exists_intermediate_finite_solution_of_lower_reference {k ρ T x d : ℝ} (hk : 0<k) (hk4 : k<4) (hρ : 0≤ρ)
    (hT : 0≤T) (hx : 0<x) (hd : 0<d) {B Z : ℝ → ℝ} (hB : Continuous B) (hB0 : B 0=0)
    (hZ : ContinuousOn Z (Icc 0 T)) (hZpos : ∀ t∈Icc (0:ℝ) T,0<Z t) (hZ0 : Z 0≤x)
    (hZeq : ∀ t∈Icc (0:ℝ) T,Z t=Z 0-Real.sqrt k*B t+∫ s in (0:ℝ)..t,2/Z s) :
    ∃ X D : ℝ → ℝ,ContinuousOn X (Icc 0 T) ∧ ContinuousOn D (Icc 0 T) ∧
      (∀ t∈Icc (0:ℝ) T,0<X t ∧ 0<D t) ∧
      (∀ t∈Icc (0:ℝ) T,X t=x-Real.sqrt k*B t+∫ s in (0:ℝ)..t,2/X s-intermediateJ k ρ (X s) (X s+D s)) ∧
      (∀ t∈Icc (0:ℝ) T,D t=d+∫ s in (0:ℝ)..t,-2*D s/(X s*(X s+D s))) := by
  obtain ⟨t₀,ht₀,hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0,le_rfl,hT⟩ hZ
  let m := Z t₀
  have hm : 0<m := hZpos t₀ ht₀
  have hmZ (t : ℝ) (ht : t∈Icc (0:ℝ) T) : m≤Z t := hmin ht
  obtain ⟨C,hC,hCG⟩ := intermediateG_uniform hk hk4 hρ
  obtain ⟨t₁,ht₁,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0,le_rfl,hT⟩
    (continuous_abs.comp (continuous_const.mul hB)).continuousOn
  let K := |Real.sqrt k*B t₁|
  have hK : 0≤K := abs_nonneg _
  have hKB (t : ℝ) (ht : t∈Icc (0:ℝ) T) : |Real.sqrt k*B t|≤K := hmax ht
  let c := (2+C)/m
  have hc : 0≤c := by dsimp [c]; positivity
  let M := x+K+T*c+1
  let N := d+1
  let δ := d*Real.exp (-(2/m^2)*T)
  let ε := min (m/2) (δ/2)
  have hδ : 0<δ := by dsimp [δ]; positivity
  have hε : 0<ε := lt_min (by linarith) (by linarith)
  have hεm : ε<m := (min_le_left _ _).trans_lt (by linarith)
  have hεδ : ε<δ := (min_le_right _ _).trans_lt (by linarith)
  have hmx : m≤x := (hmZ 0 ⟨le_rfl,hT⟩).trans hZ0
  have hδd : δ≤d := by
    dsimp [δ]
    exact mul_le_of_le_one_right hd.le (Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (show 0≤2/m^2 by positivity)) hT))
  have hM : x<M := by dsimp [M]; linarith [mul_nonneg hT hc]
  have hN : d<N := by dsimp [N]; linarith
  obtain ⟨⟨L,hLip⟩,⟨A,hA⟩⟩ := intermediateClippedDrift_lipschitz_bounded hk hk4 hρ hε
    (hεm.le.trans (hmx.trans hM.le)) (hεδ.le.trans (hδd.trans hN.le))
  let F := intermediateGapDrift k ρ ∘ intermediateClip ε M N
  let w : ℝ → ℝ × ℝ := fun t=>(-Real.sqrt k*B t,0)
  have hw : Continuous w := (continuous_const.mul hB).prodMk continuous_const
  obtain ⟨S,hSc,hSeq⟩ := exists_vector_lipSol (f:=F) (w:=w) hLip hA hw hT (x,d)
  let X := fun t=>(S t).1
  let D := fun t=>(S t).2
  have hX : ContinuousOn X (Icc 0 T) := continuous_fst.comp_continuousOn hSc
  have hD : ContinuousOn D (Icc 0 T) := continuous_snd.comp_continuousOn hSc
  have hS0 : S 0=(x,d) := by rw [hSeq 0 ⟨le_rfl,hT⟩,intervalIntegral.integral_same]; simp [w,hB0]
  have hX0 : X 0=x := congrArg Prod.fst hS0
  have hD0 : D 0=d := congrArg Prod.snd hS0
  let Cset : Set (ℝ × ℝ) := Icc ε M ×ˢ Icc ε N
  have hclosed : IsClosed Cset := isClosed_Icc.prod isClosed_Icc
  have hS0mem : S 0∈interior Cset := by
    rw [hS0,show Cset=Icc ε M ×ˢ Icc ε N from rfl,interior_prod_eq,interior_Icc,interior_Icc]
    exact ⟨⟨hεm.trans_le hmx,hM⟩,⟨hεδ.trans_le hδd,hN⟩⟩
  have hprefix {t : ℝ} (ht : t∈Icc (0:ℝ) T) (hS : MapsTo S (Icc 0 t) Cset) :
      (∀ s∈Icc (0:ℝ) t,0<X s ∧ 0<D s) ∧
      (∀ s∈Icc (0:ℝ) t,X s=x-Real.sqrt k*B s+∫ u in (0:ℝ)..s,2/X u-intermediateJ k ρ (X u) (X u+D u)) ∧
      (∀ s∈Icc (0:ℝ) t,D s=d+∫ u in (0:ℝ)..s,-2*D u/(X u*(X u+D u))) := by
    have he (u : ℝ) (hu : u∈Icc (0:ℝ) t) : F (S u)=intermediateGapDrift k ρ (S u) := by
      have h := hS hu
      simp [F,intermediateClip,min_eq_right h.1.2,max_eq_right h.1.1,min_eq_right h.2.2,max_eq_right h.2.1]
    have hint (s : ℝ) (hs : s∈Icc (0:ℝ) t) : IntervalIntegrable (fun u=>F (S u)) volume 0 s :=
      (hLip.continuous.comp_continuousOn (hSc.mono (Icc_subset_Icc_right (hs.2.trans ht.2)))).intervalIntegrable_of_Icc hs.1
    refine ⟨fun s hs=>⟨hε.trans_le (hS hs).1.1,hε.trans_le (hS hs).2.1⟩,?_,?_⟩
    · intro s hs
      have h := congrArg (ContinuousLinearMap.fst ℝ ℝ ℝ) (hSeq s ⟨hs.1,hs.2.trans ht.2⟩)
      rw [(ContinuousLinearMap.fst ℝ ℝ ℝ).map_add,(ContinuousLinearMap.fst ℝ ℝ ℝ).map_add,
        ←(ContinuousLinearMap.fst ℝ ℝ ℝ).intervalIntegral_comp_comm (hint s hs)] at h
      change X s=x+-Real.sqrt k*B s+∫ u in (0:ℝ)..s,(F (S u)).1 at h
      rw [h,show x+-Real.sqrt k*B s=x-Real.sqrt k*B s by ring]
      congr 1
      apply intervalIntegral.integral_congr; intro u hu; rw [uIcc_of_le hs.1] at hu
      change (F (S u)).1=_
      rw [he u ⟨hu.1,hu.2.trans hs.2⟩]; rfl
    · intro s hs
      have h := congrArg (ContinuousLinearMap.snd ℝ ℝ ℝ) (hSeq s ⟨hs.1,hs.2.trans ht.2⟩)
      rw [(ContinuousLinearMap.snd ℝ ℝ ℝ).map_add,(ContinuousLinearMap.snd ℝ ℝ ℝ).map_add,
        ←(ContinuousLinearMap.snd ℝ ℝ ℝ).intervalIntegral_comp_comm (hint s hs)] at h
      change D s=d+0+∫ u in (0:ℝ)..s,(F (S u)).2 at h
      rw [h,add_zero]
      congr 1
      apply intervalIntegral.integral_congr; intro u hu; rw [uIcc_of_le hs.1] at hu
      change (F (S u)).2=_
      rw [he u ⟨hu.1,hu.2.trans hs.2⟩]; rfl
  have hall : MapsTo S (Icc 0 T) (interior Cset) := by
    apply stays_interior_of_prefix hT hSc hclosed hS0mem
    intro t ht hs
    obtain ⟨hpos,hxe,hde⟩ := hprefix ht hs
    have hsub : Icc (0:ℝ) t⊆Icc 0 T := Icc_subset_Icc_right ht.2
    have hgc : ContinuousOn (fun u=>2/X u-intermediateJ k ρ (X u) (X u+D u)) (Icc 0 t) := by
      have hf := (intermediateGapDrift_contDiffOn hk hk4 hρ (M:=M) (N:=N) hε).continuousOn
      exact continuous_fst.comp_continuousOn (hf.comp (hSc.mono hsub) hs)
    have hzint : IntervalIntegrable (fun u=>2/Z u) volume 0 t :=
      (continuousOn_const.div (hZ.mono hsub) (fun u hu=>(hZpos u (hsub hu)).ne')).intervalIntegrable_of_Icc ht.1
    have hcmp := intermediate_gap_comparison hk hk4 hρ (hX.mono hsub) (hZ.mono hsub)
      (fun u hu=>⟨(hpos u hu).1,by linarith [(hpos u hu).2]⟩) (fun u hu=>hZpos u (hsub hu))
      (by rw [hX0]; exact hZ0) hzint (hgc.intervalIntegrable_of_Icc ht.1)
      (by simpa only [hX0] using hxe) (fun u hu=>hZeq u (hsub hu))
    have hxm (u : ℝ) (hu : u∈Icc (0:ℝ) t) : m≤X u := (hmZ u (hsub hu)).trans (hcmp u hu)
    have hdup := intermediate_gap_difference_upper ht.1 (hX.mono hsub) (hD.mono hsub)
      (fun u hu=>(hpos u hu).1) (fun u hu=>(hpos u hu).2.le) (by simpa only [hD0] using hde)
    have hdlo := intermediate_gap_difference_bound hm ht.1 (hX.mono hsub) (hD.mono hsub) hxm
      (fun u hu=>(hpos u hu).2.le) (by simpa only [hD0] using hde)
    have hδlo : δ≤D t := by
      calc δ ≤ d*Real.exp (-(2/m^2)*t) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [ht.2,show 0≤2/m^2 by positivity])) hd.le
        _ ≤ D t := by simpa only [hD0] using hdlo t ⟨ht.1,le_rfl⟩
    have hbound (u : ℝ) (hu : u∈Icc (0:ℝ) t) : 2/X u-intermediateJ k ρ (X u) (X u+D u)≤c := by
      have hp := hpos u hu
      have hxy : X u<X u+D u := by linarith [hp.2]
      have hrat : X u/(X u+D u)∈Ico (0:ℝ) 1 := ⟨div_nonneg hp.1.le (hp.1.trans hxy).le,(div_lt_one (hp.1.trans hxy)).2 hxy⟩
      have hGle := (le_abs_self _).trans (hCG _ hrat)
      have hGpos := intermediateG_nonneg hk hk4 hρ hrat
      have hgap := sub_nonneg.mpr (one_div_le_one_div_of_le hp.1 hxy.le)
      have hgap' : 1/X u-1/(X u+D u)≤1/m := by
        have hh := one_div_le_one_div_of_le hm (hxm u hu)
        linarith [div_nonneg zero_le_one (add_pos hp.1 hp.2).le]
      unfold intermediateJ c
      rw [add_div]
      have hJ := mul_le_mul hgap' hGle hGpos (one_div_nonneg.mpr hm.le)
      have hJ' : (1/X u-1/(X u+D u))*intermediateG k ρ (X u/(X u+D u))≤C/m := hJ.trans_eq (by ring)
      have h2 := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤2) hm (hxm u hu)
      nlinarith only [hJ',h2]
    have hi := intervalIntegral.integral_mono_on (μ:=volume) ht.1 (hgc.intervalIntegrable_of_Icc ht.1) (continuous_const.intervalIntegrable _ _) hbound
    rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hi
    change S t∈interior Cset
    rw [show Cset=Icc ε M ×ˢ Icc ε N from rfl,interior_prod_eq,interior_Icc,interior_Icc]
    refine ⟨⟨hεm.trans_le (hxm t ⟨ht.1,le_rfl⟩),?_⟩,⟨hεδ.trans_le hδlo,?_⟩⟩
    · change X t<M
      rw [hxe t ⟨ht.1,le_rfl⟩]
      dsimp [M]
      linarith [neg_abs_le (Real.sqrt k*B t),hKB t ht,mul_le_mul_of_nonneg_right ht.2 hc]
    · change D t<N
      rw [←hD0] at hN
      exact (hdup t ⟨ht.1,le_rfl⟩).trans_lt hN
  exact ⟨X,D,hX,hD,hprefix ⟨hT,le_rfl⟩ (fun t ht=>interior_subset (hall ht))⟩

/-- The same-gap reference is the special case of a lower positive reference. -/
theorem exists_intermediate_finite_solution {k ρ T x d : ℝ} (hk : 0<k) (hk4 : k<4) (hρ : 0≤ρ)
    (hT : 0≤T) (hx : 0<x) (hd : 0<d) {B Z : ℝ → ℝ} (hB : Continuous B) (hB0 : B 0=0)
    (hZ : ContinuousOn Z (Icc 0 T)) (hZpos : ∀ t∈Icc (0:ℝ) T,0<Z t) (hZ0 : Z 0=x)
    (hZeq : ∀ t∈Icc (0:ℝ) T,Z t=x-Real.sqrt k*B t+∫ s in (0:ℝ)..t,2/Z s) :
    ∃ X D : ℝ → ℝ,ContinuousOn X (Icc 0 T) ∧ ContinuousOn D (Icc 0 T) ∧
      (∀ t∈Icc (0:ℝ) T,0<X t ∧ 0<D t) ∧
      (∀ t∈Icc (0:ℝ) T,X t=x-Real.sqrt k*B t+∫ s in (0:ℝ)..t,2/X s-intermediateJ k ρ (X s) (X s+D s)) ∧
      (∀ t∈Icc (0:ℝ) T,D t=d+∫ s in (0:ℝ)..t,-2*D s/(X s*(X s+D s))) := by
  exact exists_intermediate_finite_solution_of_lower_reference hk hk4 hρ hT hx hd hB hB0 hZ hZpos hZ0.le
    (fun t ht=>by rw [hZ0]; exact hZeq t ht)

end IGBlueprint.Lib.N3_2
