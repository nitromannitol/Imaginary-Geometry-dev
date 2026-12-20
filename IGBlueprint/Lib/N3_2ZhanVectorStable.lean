import IGBlueprint.Lib.N3_2ZhanODEVector
import InteractingSLE.Spec.Supplement.GW2BjLip

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Classical
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N3_2
open InteractingSLE
section Vector
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- A finite-time chosen solution of the shifted vector equation. -/
def vectorLipUnc {f : E→E} {K : ℝ≥0} {M : ℝ} (hf : LipschitzWith K f) (hM : ∀ y,‖f y‖≤M)
    (T : ℝ≥0) (x : E) (w : ℝ→E) : ℝ→E :=
  if hw : Continuous w then (exists_vector_lipUnc_sol hf hM hw T.2 x).choose else fun _=>x

theorem vectorLipUnc_spec {f : E→E} {K : ℝ≥0} {M : ℝ} (hf : LipschitzWith K f) (hM : ∀ y,‖f y‖≤M)
    (T : ℝ≥0) (x : E) {w : ℝ→E} (hw : Continuous w) :
    vectorLipUnc hf hM T x w 0=x ∧ ∀ t∈Icc (0:ℝ) T,
    HasDerivWithinAt (vectorLipUnc hf hM T x w) (f (vectorLipUnc hf hM T x w t+w t)) (Icc 0 T) t := by
  unfold vectorLipUnc
  rw [dif_pos hw]
  exact (exists_vector_lipUnc_sol hf hM hw T.2 x).choose_spec

/-- Stability of the vector equation with respect to the continuous
additive forcing, by the approximate-trajectories Grönwall estimate. -/
theorem norm_vectorLipUnc_sub_le {f : E→E} {K : ℝ≥0} {M : ℝ} (hf : LipschitzWith K f) (hM : ∀ y,‖f y‖≤M)
    {w w' : ℝ→E} (hw : Continuous w) (hw' : Continuous w') {T : ℝ≥0} {δ : ℝ} (hδ0 : 0≤δ)
    (hδ : ∀ t∈Icc (0:ℝ) T,‖w t-w' t‖≤δ) (x : E) :
    ∀ t∈Icc (0:ℝ) T,‖vectorLipUnc hf hM T x w t-vectorLipUnc hf hM T x w' t‖≤δ*Real.exp (K*t) := by
  let v := vectorLipUnc hf hM T x w
  let v' := vectorLipUnc hf hM T x w'
  obtain ⟨h0,hd⟩ := vectorLipUnc_spec hf hM T x hw
  obtain ⟨h0',hd'⟩ := vectorLipUnc_spec hf hM T x hw'
  have key := dist_le_of_approx_trajectories_ODE (v:=fun t y=>f (y+w t)) (K:=K)
    (f:=v) (g:=v') (f':=fun t=>f (v t+w t)) (g':=fun t=>f (v' t+w' t))
    (a:=0) (b:=T) (εf:=0) (εg:=K*δ) (δ:=0)
    (fun t=>LipschitzWith.of_dist_le_mul fun a b=>by simpa only [dist_add_right] using hf.dist_le_mul (a+w t) (b+w t))
    (fun t ht=>(hd t ht).continuousWithinAt)
    (fun t ht=>(hd t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1)))
    (fun t _=>by simp)
    (fun t ht=>(hd' t ht).continuousWithinAt)
    (fun t ht=>(hd' t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1)))
    (fun t ht=>by
      have h := hf.dist_le_mul (v' t+w' t) (v' t+w t)
      have hdist : dist (v' t+w' t) (v' t+w t)≤δ := by
        rw [dist_add_left,dist_comm (w' t),dist_eq_norm]
        exact hδ t (Ico_subset_Icc_self ht)
      exact h.trans (mul_le_mul_of_nonneg_left hdist K.2))
    (by change dist (v 0) (v' 0)≤0; simp [v,v',h0,h0'])
  intro t ht
  have h := key t ht
  rw [zero_add,sub_zero,dist_eq_norm] at h
  exact h.trans (Theorem14.GW2Bh.gronwallBound_zero_le hδ0)

/-- The shifted integral equation's physical two-vector solution. -/
def vectorLipSol {f : E→E} {K : ℝ≥0} {M : ℝ} (hf : LipschitzWith K f) (hM : ∀ y,‖f y‖≤M)
    (T : ℝ≥0) (x : E) (w : ℝ→E) (t : ℝ) : E := vectorLipUnc hf hM T x w t+w t

theorem norm_vectorLipSol_sub_le {f : E→E} {K : ℝ≥0} {M : ℝ} (hf : LipschitzWith K f) (hM : ∀ y,‖f y‖≤M)
    {w w' : ℝ→E} (hw : Continuous w) (hw' : Continuous w') {T : ℝ≥0} {δ : ℝ} (hδ0 : 0≤δ)
    (hδ : ∀ t∈Icc (0:ℝ) T,‖w t-w' t‖≤δ) (x : E) :
    ∀ t∈Icc (0:ℝ) T,‖vectorLipSol hf hM T x w t-vectorLipSol hf hM T x w' t‖≤δ*(1+Real.exp (K*t)) := by
  intro t ht
  unfold vectorLipSol
  rw [show vectorLipUnc hf hM T x w t+w t-(vectorLipUnc hf hM T x w' t+w' t)=
    (vectorLipUnc hf hM T x w t-vectorLipUnc hf hM T x w' t)+(w t-w' t) by abel]
  calc ‖(vectorLipUnc hf hM T x w t-vectorLipUnc hf hM T x w' t)+(w t-w' t)‖ ≤
      ‖vectorLipUnc hf hM T x w t-vectorLipUnc hf hM T x w' t‖+‖w t-w' t‖ := norm_add_le _ _
    _ ≤ δ*Real.exp (K*t)+δ := add_le_add (norm_vectorLipUnc_sub_le hf hM hw hw' hδ0 hδ x t ht) (hδ t ht)
    _ = _ := by ring

/-- The chosen vector readout solves the integral equation on its whole
finite horizon. -/
theorem vectorLipSol_spec {f : E→E} {K : ℝ≥0} {M : ℝ} (hf : LipschitzWith K f) (hM : ∀ y,‖f y‖≤M)
    {T : ℝ≥0} (x : E) {w : ℝ→E} (hw : Continuous w) :
    ContinuousOn (vectorLipSol hf hM T x w) (Icc (0:ℝ) T) ∧
    ∀ t∈Icc (0:ℝ) T,vectorLipSol hf hM T x w t=x+w t+∫ s in (0:ℝ)..t,f (vectorLipSol hf hM T x w s) := by
  obtain ⟨hv0,hv⟩ := vectorLipUnc_spec hf hM T x hw
  have hvc : ContinuousOn (vectorLipUnc hf hM T x w) (Icc (0:ℝ) T) := fun t ht=>(hv t ht).continuousWithinAt
  have hXc : ContinuousOn (vectorLipSol hf hM T x w) (Icc (0:ℝ) T) := hvc.add hw.continuousOn
  refine ⟨hXc,fun t ht=>?_⟩
  have hderiv : ∀ s∈Ioo (0:ℝ) t,HasDerivAt (vectorLipUnc hf hM T x w) (f (vectorLipSol hf hM T x w s)) s := fun s hs=>
    (hv s ⟨hs.1.le,hs.2.le.trans ht.2⟩).hasDerivAt (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2))
  have hint : IntervalIntegrable (fun s=>f (vectorLipSol hf hM T x w s)) volume 0 t :=
    (hf.continuous.comp_continuousOn (hXc.mono (Icc_subset_Icc_right ht.2))).intervalIntegrable_of_Icc ht.1
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 (hvc.mono (Icc_subset_Icc_right ht.2)) hderiv hint
  rw [hv0] at he
  rw [he]
  unfold vectorLipSol
  abel

/-- Enlarging the time horizon or changing the continuous noise outside
the smaller horizon does not change its solution there. -/
theorem vectorLipSol_congr {f : E→E} {K : ℝ≥0} {M : ℝ} (hf : LipschitzWith K f) (hM : ∀ y,‖f y‖≤M)
    {T U : ℝ≥0} (hTU : T≤U) (x : E) {w w' : ℝ→E} (hw : Continuous w) (hw' : Continuous w')
    (he : EqOn w w' (Icc (0:ℝ) T)) :
    EqOn (vectorLipSol hf hM T x w) (vectorLipSol hf hM U x w') (Icc (0:ℝ) T) := by
  obtain ⟨h0,hd⟩ := vectorLipUnc_spec hf hM T x hw
  obtain ⟨h0',hd'⟩ := vectorLipUnc_spec hf hM U x hw'
  have hderiv : ∀ t∈Icc (0:ℝ) T,HasDerivWithinAt (vectorLipUnc hf hM U x w')
      (f (vectorLipUnc hf hM U x w' t+w t)) (Icc 0 T) t := by
    intro t ht
    rw [he ht]
    exact (hd' t ⟨ht.1,ht.2.trans (by exact_mod_cast hTU)⟩).mono (Icc_subset_Icc_right (by exact_mod_cast hTU))
  have hEq := vector_lipUnc_unique hf (h0.trans h0'.symm) hd hderiv
  intro t ht
  unfold vectorLipSol
  rw [hEq ht,he ht]

/-- Every continuous solution of the clipped integral equation coincides
with the chosen finite vector solution. -/
theorem vectorLipSol_eqOn {f : E→E} {K : ℝ≥0} {M : ℝ} (hf : LipschitzWith K f) (hM : ∀ y,‖f y‖≤M)
    {T : ℝ≥0} (x : E) {w : ℝ→E} (hw : Continuous w) {Z : ℝ→E}
    (hZc : ContinuousOn Z (Icc (0:ℝ) T))
    (hZ : ∀ t∈Icc (0:ℝ) T,Z t=x+w t+∫ r in (0:ℝ)..t,f (Z r)) :
    EqOn (vectorLipSol hf hM T x w) Z (Icc (0:ℝ) T) := by
  let T' : ℝ := T
  have hT' : 0≤T' := T.2
  let g : ℝ→E := fun r=>f (Z (projIcc (0:ℝ) T' hT' r : ℝ))
  have hg : Continuous g := hf.continuous.comp (hZc.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun r=>(projIcc (0:ℝ) T' hT' r).2)
  have hgZ (r : ℝ) (hr : r∈Icc (0:ℝ) T) : g r=f (Z r) := by
    have he : (projIcc (0:ℝ) T' hT' r : ℝ)=r := congrArg Subtype.val (projIcc_of_mem hT' hr)
    change f (Z (projIcc (0:ℝ) T' hT' r : ℝ))=f (Z r)
    rw [he]
  have hint (s : ℝ) (hs : s∈Icc (0:ℝ) T) : (∫ r in (0:ℝ)..s,f (Z r))=∫ r in (0:ℝ)..s,g r := by
    apply intervalIntegral.integral_congr
    intro r hr; rw [uIcc_of_le hs.1] at hr
    exact (hgZ r ⟨hr.1,hr.2.trans hs.2⟩).symm
  let V : ℝ→E := fun t=>Z t-w t
  have hv0 : V 0=x := by simp only [V,hZ 0 ⟨le_rfl,T.2⟩,intervalIntegral.integral_same]; abel
  have hvd : ∀ t∈Icc (0:ℝ) T,HasDerivWithinAt V (f (V t+w t)) (Icc 0 T) t := by
    intro t ht
    have hd : HasDerivWithinAt (fun s=>x+∫ r in (0:ℝ)..s,g r) (g t) (Icc 0 T) t :=
      ((hg.integral_hasStrictDerivAt 0 t).hasDerivAt.hasDerivWithinAt).const_add x
    rw [show V t+w t=Z t by simp [V],←hgZ t ht]
    refine hd.congr_of_mem (fun s hs=>?_) ht
    simp only [V,hZ s hs,hint s hs]
    abel
  obtain ⟨h0,hd⟩ := vectorLipUnc_spec hf hM T x hw
  have heq := vector_lipUnc_unique hf (h0.trans hv0.symm) hd hvd
  intro t ht
  rw [vectorLipSol,heq ht]
  simp [V]

end Vector
end IGBlueprint.Lib.N3_2
