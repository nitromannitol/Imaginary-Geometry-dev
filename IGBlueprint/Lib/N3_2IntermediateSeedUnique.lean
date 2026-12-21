import IGBlueprint.Lib.N3_2SeedDifferenceEnergy
import IGBlueprint.Lib.N3_2ZhanGapGlobalDrift

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal
namespace IGBlueprint.Lib.N3_2
open InteractingSLE.Zhan.Retarget

/-- Pathwise uniqueness of the actual intermediate gap equations
also at the degenerate zero seed. The singular first drift is
dissipative, and a linear change of the second gap cancels its
singularity exactly. -/
theorem IntermediateGapOn.seed_unique {k ρ T : ℝ} (hk : 0<k) (hk4 : k<4) (hρ : 0≤ρ)
    (hT : 0≤T) {B X D U V : ℝ→ℝ}
    (h : IntermediateGapOn k ρ T B X D) (h' : IntermediateGapOn k ρ T B U V)
    (hx : X 0=U 0) (hd : D 0=V 0) :
    EqOn X U (Icc 0 T) ∧ EqOn D V (Icc 0 T) := by
  let λ := 2/(ρ+2)
  have hλ : 0≤λ := div_nonneg (by norm_num) (by linarith)
  let e t := X t-U t
  let f t := D t-V t+λ*e t
  let R t := intermediateSeedRegular k ρ (X t,D t)-intermediateSeedRegular k ρ (U t,V t)
  let Q t := (2/(X t+D t)+λ*intermediateSeedRegular k ρ (X t,D t))-
    (2/(U t+V t)+λ*intermediateSeedRegular k ρ (U t,V t))
  have hE := h.contX.sub h'.contX
  have hF := (h.contD.sub h'.contD).add (continuousOn_const.mul hE)
  have he0 : e 0=0 := sub_eq_zero.2 hx
  have hf0 : f 0=0 := by simp [f,hd,he0]
  let F₁ := fun t=>2/X t-intermediateJ k ρ (X t) (X t+D t)
  let F₂ := fun t=>2/U t-intermediateJ k ρ (U t) (U t+V t)
  let G₁ := fun t=>-2*D t/(X t*(X t+D t))
  let G₂ := fun t=>-2*V t/(U t*(U t+V t))
  have hFi : IntervalIntegrable (F₁-F₂) volume 0 T := h.intX.sub h'.intX
  have hGi : IntervalIntegrable (G₁-G₂) volume 0 T := h.intD.sub h'.intD
  have hFc : ContinuousOn (F₁-F₂) (Ioo 0 T) := by
    have h₁ : ContinuousOn (fun t=>intermediateGapDrift k ρ (X t,D t)) (Ioo 0 T) :=
      fun t ht=>(intermediateGapDrift_continuousAt hk hk4 hρ (h.strictX t ⟨ht.1,ht.2.le⟩)
        (h.posD t (Ioo_subset_Icc_self ht))).comp_continuousWithinAt
          (((h.contX.prodMk h.contD).mono Ioo_subset_Icc_self) t ht)
    have h₂ : ContinuousOn (fun t=>intermediateGapDrift k ρ (U t,V t)) (Ioo 0 T) :=
      fun t ht=>(intermediateGapDrift_continuousAt hk hk4 hρ (h'.strictX t ⟨ht.1,ht.2.le⟩)
        (h'.posD t (Ioo_subset_Icc_self ht))).comp_continuousWithinAt
          (((h'.contX.prodMk h'.contD).mono Ioo_subset_Icc_self) t ht)
    exact (continuous_fst.comp_continuousOn h₁).sub (continuous_fst.comp_continuousOn h₂)
  have hGc : ContinuousOn (G₁-G₂) (Ioo 0 T) := by
    have h₁ : ContinuousOn (fun t=>intermediateGapDrift k ρ (X t,D t)) (Ioo 0 T) :=
      fun t ht=>(intermediateGapDrift_continuousAt hk hk4 hρ (h.strictX t ⟨ht.1,ht.2.le⟩)
        (h.posD t (Ioo_subset_Icc_self ht))).comp_continuousWithinAt
          (((h.contX.prodMk h.contD).mono Ioo_subset_Icc_self) t ht)
    have h₂ : ContinuousOn (fun t=>intermediateGapDrift k ρ (U t,V t)) (Ioo 0 T) :=
      fun t ht=>(intermediateGapDrift_continuousAt hk hk4 hρ (h'.strictX t ⟨ht.1,ht.2.le⟩)
        (h'.posD t (Ioo_subset_Icc_self ht))).comp_continuousWithinAt
          (((h'.contX.prodMk h'.contD).mono Ioo_subset_Icc_self) t ht)
    exact (continuous_snd.comp_continuousOn h₁).sub (continuous_snd.comp_continuousOn h₂)
  have hInt (g : ℝ→ℝ) (hi : IntervalIntegrable g volume 0 T) {t : ℝ} (ht : t∈Icc 0 T) :
      IntervalIntegrable g volume 0 t := hi.mono_set (by rw [uIcc_of_le ht.1,uIcc_of_le hT];exact Icc_subset_Icc_right ht.2)
  have hde (t : ℝ) (ht : t∈Ioo 0 T) : HasDerivAt e (F₁ t-F₂ t) t := by
    apply hasDerivAt_of_eq_add_integral (x:=e 0) _ ht
      (intervalIntegral.integral_hasDerivAt_right (hInt _ hFi (Ioo_subset_Icc_self ht))
        (hFc.stronglyMeasurableAtFilter isOpen_Ioo t ht) (hFc.continuousAt (isOpen_Ioo.mem_nhds ht)))
    intro s hs
    rw [intervalIntegral.integral_sub (hInt _ h.intX hs) (hInt _ h'.intX hs)]
    dsimp [e,F₁,F₂]
    rw [h.eqX s hs,h'.eqX s hs,hx]
    ring
  have hdd (t : ℝ) (ht : t∈Ioo 0 T) : HasDerivAt (fun t=>D t-V t) (G₁ t-G₂ t) t := by
    apply hasDerivAt_of_eq_add_integral (x:=D 0-V 0) _ ht
      (intervalIntegral.integral_hasDerivAt_right (hInt _ hGi (Ioo_subset_Icc_self ht))
        (hGc.stronglyMeasurableAtFilter isOpen_Ioo t ht) (hGc.continuousAt (isOpen_Ioo.mem_nhds ht)))
    intro s hs
    rw [intervalIntegral.integral_sub (hInt _ h.intD hs) (hInt _ h'.intD hs)]
    dsimp [G₁,G₂]
    rw [h.eqD s hs,h'.eqD s hs]
    ring
  let c t := (ρ+2)/(X t*U t)
  have hc (t : ℝ) (ht : t∈Ioo 0 T) : 0≤c t :=
    div_nonneg (by linarith) (mul_nonneg (h.strictX t ⟨ht.1,ht.2.le⟩).le (h'.strictX t ⟨ht.1,ht.2.le⟩).le)
  have hder (t : ℝ) (ht : t∈Ioo 0 T) :
      HasDerivAt e (-c t*e t+R t) t ∧ HasDerivAt f (Q t) t := by
    have ha := intermediate_seed_drift_decompose (k:=k) hρ (h.strictX t ⟨ht.1,ht.2.le⟩) (h.posD t (Ioo_subset_Icc_self ht))
    have hb := intermediate_seed_drift_decompose (k:=k) hρ (h'.strictX t ⟨ht.1,ht.2.le⟩) (h'.posD t (Ioo_subset_Icc_self ht))
    constructor
    · apply (hde t ht).congr_deriv
      dsimp [F₁,F₂,c,e,R]
      rw [ha.1,hb.1]
      field_simp [(h.strictX t ⟨ht.1,ht.2.le⟩).ne',(h'.strictX t ⟨ht.1,ht.2.le⟩).ne']
      ring
    · apply ((hdd t ht).add ((hde t ht).const_mul λ)).congr_deriv
      dsimp [F₁,F₂,G₁,G₂,Q,λ]
      linarith only [ha.2,hb.2]
  let lo t := min (D t) (V t)
  let hi t := max (max (X t) (U t)) (max (D t) (V t))
  have hlo := continuous_min.comp_continuousOn (h.contD.prodMk h'.contD)
  have hhi := continuous_max.comp_continuousOn
    ((continuous_max.comp_continuousOn (h.contX.prodMk h'.contX)).prodMk
      (continuous_max.comp_continuousOn (h.contD.prodMk h'.contD)))
  obtain ⟨a,ha,ham⟩ := isCompact_Icc.exists_isMinOn ⟨0,le_rfl,hT⟩ hlo
  obtain ⟨b,hb,hbm⟩ := isCompact_Icc.exists_isMaxOn ⟨0,le_rfl,hT⟩ hhi
  have hε : 0<lo a := lt_min (h.posD a ha) (h'.posD a ha)
  obtain ⟨C,hC⟩ := intermediate_seed_regular_lipschitz (M:=hi b) (N:=hi b) hk hk4 hρ hε
  let L := (C:ℝ)*(1+λ)
  have hL : 0≤L := mul_nonneg C.coe_nonneg (by linarith)
  have hbounds (t : ℝ) (ht : t∈Ioo 0 T) : |R t|≤L*(|e t|+|f t|) ∧ |Q t|≤L*(|e t|+|f t|) := by
    have hiT := Ioo_subset_Icc_self ht
    have hmin := ham hiT
    have hmax := hbm hiT
    have hm₁ : (X t,D t)∈Icc 0 (hi b)×ˢIcc (lo a) (hi b) :=
      ⟨⟨h.posX t hiT,(le_max_left _ _).trans ((le_max_left _ _).trans hmax)⟩,
        ⟨hmin.trans (min_le_left _ _),(le_max_left _ _).trans ((le_max_right _ _).trans hmax)⟩⟩
    have hm₂ : (U t,V t)∈Icc 0 (hi b)×ˢIcc (lo a) (hi b) :=
      ⟨⟨h'.posX t hiT,(le_max_right _ _).trans ((le_max_left _ _).trans hmax)⟩,
        ⟨hmin.trans (min_le_right _ _),(le_max_right _ _).trans ((le_max_right _ _).trans hmax)⟩⟩
    have hh := hC.dist_le_mul hm₁ hm₂
    change max |R t| |Q t|≤(C:ℝ)*max |e t| |D t-V t| at hh
    have hδ : |D t-V t|≤|f t|+λ*|e t| := by
      rw [show D t-V t=f t-λ*e t by dsimp [f];ring]
      simpa [abs_mul,abs_of_nonneg hλ] using abs_sub (f t) (λ*e t)
    have hmax' : max |e t| |D t-V t|≤(1+λ)*(|e t|+|f t|) := by
      apply max_le
      · nlinarith [abs_nonneg (e t),abs_nonneg (f t),mul_nonneg hλ (abs_nonneg (e t)),mul_nonneg hλ (abs_nonneg (f t))]
      · nlinarith [abs_nonneg (e t),abs_nonneg (f t),mul_nonneg hλ (abs_nonneg (f t))]
    have he := hh.trans (mul_le_mul_of_nonneg_left hmax' C.coe_nonneg)
    rw [←mul_assoc] at he
    exact ⟨(le_max_left _ _).trans he,(le_max_right _ _).trans he⟩
  have hu := seed_difference_energy hT hL hE hF he0 hf0 hc
    (fun t ht=>(hder t ht).1) (fun t ht=>(hder t ht).2)
    (fun t ht=>(hbounds t ht).1) (fun t ht=>(hbounds t ht).2)
  exact ⟨fun t ht=>sub_eq_zero.1 (hu t ht).1,fun t ht=>by
    have he := (hu t ht).2
    dsimp [f] at he
    rw [(hu t ht).1,mul_zero,add_zero] at he
    exact sub_eq_zero.1 he⟩

end IGBlueprint.Lib.N3_2
