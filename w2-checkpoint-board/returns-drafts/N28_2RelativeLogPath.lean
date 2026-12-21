import IGBlueprint.Lib.N28_2PastChartEstimate
import IGBlueprint.Lib.RadialLog
import QuantumZipper.Proofs.Complex.KoebeBasic

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- The centered coordinate quotient of a univalent chart has a
holomorphic logarithm at the original seed as well as away from it.
The correction includes the actual derivative on the diagonal. -/
theorem centered_chart_log {U : Set ℂ} (hU : IsOpen U) (hConn : IsSimplyConnected U)
    {F : ℂ→ℂ} (hF : DifferentiableOn ℂ F U) (hi : InjOn F U) {x : ℂ} (hx : x∈U) :
    ∃ K : ℂ→ℂ,DifferentiableOn ℂ K U ∧ ∀ z∈U,
      Complex.exp (K z)=N4_2.dd F z x := by
  let q := fun z=>N4_2.dd F z x
  have hqC : ContinuousOn q U := (N4_2.continuousOn_dd hU hF).comp
    (continuous_id.prodMk continuous_const).continuousOn (fun z hz=>⟨hz,hx⟩)
  have hqN (z : ℂ) (hz : z∈U) : q z≠0 := by
    unfold q N4_2.dd
    split_ifs with he
    · exact QuantumZipper.CA.Koebe.deriv_ne_zero_of_injOn hU hF hi hx
    · exact div_ne_zero (sub_ne_zero.2 (hi.ne hz hx he)) (sub_ne_zero.2 he)
  have hqD : DifferentiableOn ℂ q U := by
    intro z hz
    by_cases he : z=x
    · subst z
      obtain ⟨p,hp⟩ := hF.analyticAt (hU.mem_nhds hx)
      have hEq : q=dslope F x := by
        funext w
        by_cases hw : w=x
        · simp [q,N4_2.dd,hw,dslope_same]
        · rw [q,N4_2.dd,if_neg hw,dslope_of_ne F hw]
          simp [slope,div_eq_mul_inv,mul_comm]
      rw [hEq]
      exact (hp.has_fpower_series_dslope_fslope.analyticAt.differentiableAt).differentiableWithinAt
    · have hEq : q=ᶠ[𝓝 z] fun w=>(F w-F x)/(w-x) := by
        filter_upwards [(isOpen_ne_fun continuous_id continuous_const).mem_nhds he] with w hw
        simp [q,N4_2.dd,hw]
      exact ((((hF.differentiableAt (hU.mem_nhds hz)).sub_const (F x)).div
        (differentiableAt_id.sub_const x) (sub_ne_zero.2 he)).congr_of_eventuallyEq hEq).differentiableWithinAt
  obtain ⟨K,hK,hExp⟩ := Complex.exists_continuousOn_eqOn_exp_comp hConn hU hqC
    (by rintro ⟨z,hz,he⟩;exact hqN z hz he)
  exact ⟨K,fun z hz=>(differentiableAt_of_exp_eq hU hqD hK (fun w hw=>hExp hw) hz).differentiableWithinAt,
    fun z hz=>hExp hz⟩

/-- The actual two carried logarithmic paths under a centered
chart differ by its holomorphic correction and one fixed deck.
The integer is fixed by the given marks at any one live time. -/
theorem actual_relative_log_path {I : Set ℝ} (hI : IsPreconnected I) (hIn : I.Nonempty)
    {f g : ℝ→ℂ} (hf : ContinuousOn f I) (hg : ContinuousOn g I)
    {U : Set ℂ} {F K : ℂ→ℂ} {x : ℂ}
    (hK : ContinuousOn K U) (hU : MapsTo (fun t=>Complex.exp (f t)+x) I U)
    (hExpK : ∀ z∈U,Complex.exp (K z)=N4_2.dd F z x)
    (hPos : ∀ t∈I,Complex.exp (g t)=F (Complex.exp (f t)+x)-F x) :
    ∃ n : ℤ,∀ t∈I,g t=f t+K (Complex.exp (f t)+x)+(n:ℂ)*(2*Real.pi)*Complex.I := by
  let k := fun t=>f t+K (Complex.exp (f t)+x)
  have hk : ContinuousOn k I := hf.add (hK.comp ((Complex.continuous_exp.comp_continuousOn hf).add continuousOn_const) hU)
  have he (t : ℝ) (ht : t∈I) : Complex.exp (g t)=Complex.exp (k t) := by
    rw [hPos t ht,k,Complex.exp_add,hExpK _ (hU ht),N4_2.dd]
    have hn : Complex.exp (f t)+x≠x := by
      intro h
      exact Complex.exp_ne_zero _ (add_right_cancel (h.trans (zero_add x).symm))
    rw [if_neg hn,add_sub_cancel_right,mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]
  obtain ⟨s,hs⟩ := hIn
  obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (he s hs)
  let nK := fun t=>k t+(n:ℂ)*(2*Real.pi)*Complex.I
  have hnc : ContinuousOn nK I := hk.add continuousOn_const
  have hAt : g s=nK s := by
    dsimp [nK]
    rw [hn]
    ring
  have hSame (t : ℝ) (ht : t∈I) : Complex.exp (g t)=Complex.exp (nK t) := by
    rw [he t ht,nK,Complex.exp_add,mul_assoc,Complex.exp_int_mul_two_pi_mul_I,mul_one]
  letI : PreconnectedSpace I := Subtype.preconnectedSpace hI
  have hLift := Complex.isCoveringMap_exp.eq_of_comp_eq
    (continuousOn_iff_continuous_restrict.1 hg) (continuousOn_iff_continuous_restrict.1 hnc)
    (funext fun t=>Subtype.ext (hSame t t.2)) ⟨s,hs⟩ hAt
  exact ⟨n,fun t ht=>congrFun hLift ⟨t,ht⟩⟩

end IGBlueprint.Lib.N28_2
