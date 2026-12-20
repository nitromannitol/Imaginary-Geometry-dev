import InteractingSLE.Spec.Supplement.SBLwPath

set_option autoImplicit false
noncomputable section
open Set Filter Topology

namespace IGBlueprint.Lib.N15_4
open InteractingSLE.Theorem14.SB.Lw

/-- Join two simple accesses to their first common point. Both boundary
endpoints stay distinct, and all proper traversal times lie in the
prescribed region. -/
theorem connect_accesses {P Q : ℝ→ℂ} {U : Set ℂ}
    (hP : ContinuousOn P unitInterval) (hQ : ContinuousOn Q unitInterval)
    (hiP : InjOn P unitInterval) (hiQ : InjOn Q unitInterval)
    (hPU : ∀ t∈Ioc (0:ℝ) 1,P t∈U) (hQU : ∀ t∈Ioc (0:ℝ) 1,Q t∈U)
    (hP0 : P 0∉U) (hQ0 : Q 0∉U) (hne : P 0≠Q 0) (hend : P 1=Q 1) :
    ∃ γ : ℝ→ℂ,ContinuousOn γ unitInterval ∧ InjOn γ unitInterval ∧
      γ 0=P 0 ∧ γ 1=Q 0 ∧ MapsTo γ (Ioo 0 1) U := by
  let S := {s∈unitInterval | Q s∈P '' unitInterval}
  have hPc : IsCompact (P '' unitInterval) := isCompact_Icc.image_of_continuousOn hP
  have hSc : IsCompact S := isCompact_Icc.of_isClosed_subset
    (hQ.preimage_isClosed_of_isClosed isClosed_Icc hPc.isClosed) (fun _ h=>h.1)
  have hSn : S.Nonempty := ⟨1,unitInterval.one_mem,⟨1,unitInterval.one_mem,hend⟩⟩
  let v := sInf S
  have hv : v∈S := hSc.sInf_mem hSn
  obtain ⟨u,hu,huv⟩ := hv.2
  have hvpos : 0<v := by
    refine lt_of_le_of_ne hv.1.1 ?_
    intro he
    have hQ := huv
    rw [←he] at hQ
    rcases eq_or_lt_of_le hu.1 with hzero|hpos
    · exact hne (by rwa [←hzero] at hQ)
    · exact hQ0 (hQ ▸ hPU u ⟨hpos,hu.2⟩)
  have hupos : 0<u := by
    refine lt_of_le_of_ne hu.1 ?_
    intro he
    rw [←he] at huv
    exact hP0 (huv.symm ▸ hQU v ⟨hvpos,hv.1.2⟩)
  let P₁ : ℝ→ℂ := fun s=>P (u*s)
  let Q₁ : ℝ→ℂ := fun s=>Q (v*(1-s))
  have hPm : MapsTo (fun s : ℝ=>u*s) unitInterval unitInterval :=
    fun s hs=>unitInterval.mul_mem hu hs
  have hQm : MapsTo (fun s : ℝ=>v*(1-s)) unitInterval unitInterval :=
    fun s hs=>unitInterval.mul_mem hv.1 ⟨by linarith [hs.2],by linarith [hs.1]⟩
  have hP₁ : ContinuousOn P₁ unitInterval := hP.comp (continuous_const.mul continuous_id).continuousOn hPm
  have hQ₁ : ContinuousOn Q₁ unitInterval := hQ.comp (continuous_const.mul (continuous_const.sub continuous_id)).continuousOn hQm
  have hI₁ : InjOn P₁ unitInterval := by
    intro s hs t ht he
    exact mul_left_cancel₀ hupos.ne' (hiP (hPm hs) (hPm ht) he)
  have hI₂ : InjOn Q₁ unitInterval := by
    intro s hs t ht he
    have h := mul_left_cancel₀ hvpos.ne' (hiQ (hQm hs) (hQm ht) he)
    linarith
  have hj : P₁ 1=Q₁ 0 := by simpa only [P₁,Q₁,mul_one,sub_zero] using huv
  have hmeet : ∀ r∈unitInterval,Q₁ r∈P₁ '' unitInterval → r=0 := by
    rintro r hr ⟨s,hs,he⟩
    have hm : v*(1-r)∈S := ⟨hQm hr,⟨u*s,hPm hs,he⟩⟩
    have hmin := csInf_le ⟨0,fun t ht=>ht.1.1⟩ hm
    rcases eq_or_lt_of_le hr.1 with hzero|hpos
    · exact hzero.symm
    · have hvlt : v*(1-r)<v := by nlinarith
      exact (hvlt.not_ge hmin).elim
  refine ⟨concatPath P₁ Q₁,continuousOn_concatPath hP₁ hQ₁ hj,injOn_concatPath hj hI₁ hI₂ hmeet,
    by simp [concatPath,P₁],by norm_num [concatPath,Q₁],?_⟩
  intro s hs
  by_cases hhalf : s≤1/2
  · rw [concatPath_eqOn_left _ _ ⟨hs.1.le,hhalf⟩]
    exact hPU _ ⟨mul_pos hupos (by linarith [hs.1]),(hPm ⟨by linarith [hs.1],by linarith⟩).2⟩
  · rw [concatPath_eqOn_right hj ⟨le_of_not_ge hhalf,hs.2.le⟩]
    exact hQU _ ⟨mul_pos hvpos (by linarith [hs.2]),(hQm ⟨by linarith,by linarith [hs.2]⟩).2⟩

end IGBlueprint.Lib.N15_4
