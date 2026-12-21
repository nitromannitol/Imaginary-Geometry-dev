import IGBlueprint.Lib.N3_2RetargetBounds
import IGBlueprint.Lib.N3_2ZhanVDeriv

set_option autoImplicit false
noncomputable section
open Set Topology MeasureTheory
namespace IGBlueprint.Lib.N3_2

/-- The intermediate coefficient is continuous at the collapsed
own seed, so only the original seed reciprocal can be singular. -/
theorem intermediateG_continuousOn_Ico {k ρ : ℝ} (hk : 0<k) (hk4 : k<4) (hρ : 0≤ρ) :
    ContinuousOn (intermediateG k ρ) (Ico 0 1) := by
  simp_rw [intermediateG_eq_U]
  obtain ⟨hU,hUp⟩:=intermediateU_smooth_positive hk hk4 hρ
  have hU' := hU.continuousOn_deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hsub : Ico (0:ℝ) 1⊆Ioo (-1:ℝ) 1 := fun _ ht=>⟨by linarith [ht.1],ht.2⟩
  exact continuousOn_const.add (((continuousOn_const.mul continuousOn_id).mul (hU'.mono hsub)).div
    (hU.continuousOn.mono hsub) fun x hx=>(hUp x (hsub hx)).ne')

/-- Integrability of the exact retargeted reciprocal gaps and
intermediate drift follows from the original own seed reciprocal.
The first gap has its genuine continuous strictly positive ratio to
the source seed gap, including at their common zero. -/
theorem retarget_entrance_integrable {k ρ T : ℝ} (hk : 0<k) (hk4 : k<4) (hρ : 0≤ρ) (hT : 0≤T)
    {v X Y d L : ℝ→ℝ} (hv : ContinuousOn v (Icc 0 T))
    (hX : ContinuousOn X (Icc 0 T)) (hY : ContinuousOn Y (Icc 0 T))
    (hL : ContinuousOn L (Icc 0 T)) (hLpos : ∀ t∈Icc 0 T,0<L t)
    (hXY : ∀ t∈Icc 0 T,0≤X t ∧ X t<Y t)
    (hEq : ∀ t∈Icc 0 T,X t=d t*L t)
    (hd : IntervalIntegrable (fun s=>(d s)⁻¹) volume 0 T) :
    IntervalIntegrable (fun s=>v s*(X s)⁻¹) volume 0 T ∧
    IntervalIntegrable (fun s=>v s*(Y s)⁻¹) volume 0 T ∧
    IntervalIntegrable (fun s=>v s*intermediateJ k ρ (X s) (Y s)) volume 0 T := by
  have hYpos (s : ℝ) (hs : s∈Icc 0 T) : 0<Y s := (hXY s hs).1.trans_lt (hXY s hs).2
  have hRatio : ContinuousOn (fun s=>X s/Y s) (Icc 0 T) := hX.div hY fun s hs=>(hYpos s hs).ne'
  have hrange (s : ℝ) (hs : s∈Icc 0 T) : X s/Y s∈Ico (0:ℝ) 1 :=
    ⟨div_nonneg (hXY s hs).1 (hYpos s hs).le,(div_lt_one (hYpos s hs)).2 (hXY s hs).2⟩
  have hGc : ContinuousOn (fun s=>intermediateG k ρ (X s/Y s)) (Icc 0 T) :=
    (intermediateG_continuousOn_Ico hk hk4 hρ).comp hRatio hrange
  have hcoef : ContinuousOn (fun s=>v s/L s) (uIcc 0 T) := by
    rw [uIcc_of_le hT];exact hv.div hL fun s hs=>(hLpos s hs).ne'
  have hXi : IntervalIntegrable (fun s=>v s*(X s)⁻¹) volume 0 T := by
    apply (hd.continuousOn_mul hcoef).congr
    intro s hs
    have hi : s∈Icc 0 T := by rw [uIoc_of_le hT] at hs;exact Ioc_subset_Icc_self hs
    rw [hEq s hi,mul_inv_rev₀,div_eq_mul_inv]
    ring
  have hYi : IntervalIntegrable (fun s=>v s*(Y s)⁻¹) volume 0 T := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hT]
    exact hv.mul (hY.inv₀ fun s hs=>(hYpos s hs).ne')
  have hGc' : ContinuousOn (fun s=>intermediateG k ρ (X s/Y s)) (uIcc 0 T) := by rwa [uIcc_of_le hT]
  have hJi : IntervalIntegrable (fun s=>v s*intermediateJ k ρ (X s) (Y s)) volume 0 T := by
    apply ((hYi.sub hXi).continuousOn_mul hGc').congr
    intro s hs
    unfold intermediateJ
    simp only [one_div]
    ring
  exact ⟨hXi,hYi,hJi⟩

end IGBlueprint.Lib.N3_2
