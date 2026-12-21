import IGBlueprint.Lib.N27_5BankEligibility
import IGBlueprint.Lib.N27_5CommonAccess

/-! Countable earlier-record collars cover any actual finite
prime-end access, even when its marked angle is irrational. The
selection is made only after the simultaneous bank comparisons. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric Complex
open scoped Classical
open QuantumZipper

namespace IGBlueprint.Lib.N27_5BankCoverAccess
open N27_5BankCharts N27_5BankEligibility

/-- Any actual boundary access of the continuous exterior map,
whose physical value is inside the ambient window, is covered by a
fixed rational-angle, dyadic-radius collar and a rational compact
buffer in that window. -/
theorem exists_cover_access {e : PlaneRay} {q : ℝ} {U : Window}
    (z : ℂ) (hf : reciprocalDisk (e.trace q) q (e.inv q))
    {ξ y : ℂ} (hξ : ‖ξ‖=1) (hy : e.inv q (pt ξ)=pt y)
    (hU : y+z∈points U) :
    ∃ (α : ℚ) (n : ℕ) (j : ℚ×ℚ×ℚ) (t : ℝ),
      buffer j⊆points U ∧ MapsTo (actual e q z α) (halfDisk (radius n)) (buffer j) ∧
      t∈Ioo (-radius n) (radius n) ∧ diskBank α (t:ℂ)=ξ := by
  obtain ⟨j,hrj,hj,hyj⟩ := N14_1.exists_rat_ball U.isOpen hU
  let β := (-ξ).arg
  have hβ : cis β=-ξ := by
    have hn : ‖-ξ‖=1 := by simpa using hξ
    have he := N1_4.cpt_arg hn
    exact OnePoint.coe_injective he
  have hZero : diskBank β 0=ξ := by simp [diskBank,CA.cayley,hβ]
  let L (p : ℝ×ℂ) := pt (diskBank p.1 p.2)
  let S : Set (ℝ×ℂ) := univ×ˢ Hbar
  have hLmap : MapsTo L S (closure disc) := by
    rintro ⟨a,w⟩ ⟨-,hw⟩
    change pt (diskBank a w)∈closure disc
    rw [N20_0.closure_disc_eq_image,closure_ball _ one_ne_zero]
    refine mem_image_of_mem pt ?_
    rw [mem_closedBall_zero_iff,diskBank,norm_mul,IGBlueprint.Lib.norm_cis,one_mul]
    exact mem_closedBall_zero_iff.1 (CA.bijOn_cayley_Hbar.mapsTo hw).1
  have hLc : ContinuousWithinAt L S (β,0) := by
    apply OnePoint.continuous_coe.continuousAt.comp_continuousWithinAt
    have harg : ContinuousAt (fun p : ℝ×ℂ=>cis p.1) (β,0) :=
      (show Continuous cis from by unfold cis;fun_prop).continuousAt.comp continuous_fst.continuousAt
    have hc := (CA.differentiableAt_cayley (by simp : (0:ℂ)+I≠0)).continuousAt.comp continuous_snd.continuousAt
    exact (harg.mul hc).continuousWithinAt
  have hL0 : L (β,0)=pt ξ := congrArg pt hZero
  have hExt : ContinuousWithinAt (e.inv q) (closure disc) (L (β,0)) := by
    apply hf.1.2
    exact hLmap ⟨mem_univ _,by simp [Hbar]⟩
  have hVal : ContinuousAt value (e.inv q (L (β,0))) := by
    rw [hL0,hy]
    exact SphereRiemann.continuousAt_value y
  have hC := (hVal.comp_continuousWithinAt (hExt.comp hLc hLmap)).add continuousWithinAt_const
  have hC' : Tendsto (fun p : ℝ×ℂ=>actual e q z p.1 p.2) (𝓝[S] (β,0)) (𝓝 (y+z)) := by
    simpa [actual,N21_3.chart,L,hL0,hy,Function.comp_def] using hC
  obtain ⟨ε,hε,hεMap⟩ := Metric.mem_nhdsWithin_iff.1
    (hC'.eventually (isOpen_ball.mem_nhds hyj))
  obtain ⟨n,hn⟩ := exists_nat_gt ε⁻¹
  have hn' : (1:ℝ)*ε⁻¹<(n:ℝ) := by simpa using hn
  have hn'' := (mul_inv_lt_iff₀ hε).1 hn'
  have hnR : radius n<ε := by
    unfold radius
    apply (div_lt_iff₀ (by positivity)).2
    nlinarith [mul_pos hε (show (0:ℝ)<2 by norm_num)]
  let V (a : ℝ) := (cis a)⁻¹*ξ
  have hV : Continuous V := (show Continuous cis from by unfold cis;fun_prop).inv₀
      (fun _=>Complex.exp_ne_zero _) |>.mul continuous_const
  have hVβ : V β=-1 := by
    dsimp [V]
    rw [hβ,inv_neg,neg_mul,inv_mul_cancel₀ (norm_ne_zero_iff.2 (by rw [hξ];norm_num))]
  have hVne : V β≠1 := by rw [hVβ];norm_num
  let T (a : ℝ) := CA.cayleyInv (V a)
  have hT : ContinuousAt T β := (CA.differentiableAt_cayleyInv hVne).continuousAt.comp hV.continuousAt
  have hTβ : T β=0 := by simp [T,hVβ,CA.cayleyInv]
  have hEvent : ∀ᶠ a in 𝓝 β,‖T a‖<radius n ∧ V a≠1 ∧ dist a β<ε := by
    refine Filter.Eventually.and ?_ (Filter.Eventually.and ?_ ?_)
    · apply hT.preimage_mem_nhds
      rw [hTβ]
      exact (isOpen_lt continuous_norm continuous_const).mem_nhds (by simp [radius_pos n])
    · exact hV.continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds hVne)
    · exact ball_mem_nhds _ hε
  obtain ⟨δ,hδ,hδsub⟩ := Metric.eventually_nhds_iff.1 hEvent
  obtain ⟨α,hα₁,hα₂⟩ := exists_rat_btwn (show β-δ<β+δ by linarith)
  obtain ⟨hTα,hVα,hDist⟩ := hδsub (by rw [Real.dist_eq,abs_lt];constructor <;> linarith)
  have hVnorm : ‖V (α:ℝ)‖=1 := by rw [V,norm_mul,norm_inv,IGBlueprint.Lib.norm_cis,inv_one,hξ,one_mul]
  have hReal : (T (α:ℝ)).im=0 := by
    rw [T,CA.im_cayleyInv,hVnorm]
    norm_num
  let t := (T (α:ℝ)).re
  have ht : (t:ℂ)=T (α:ℝ) := Complex.ext (by simp [t]) (by simp [hReal])
  refine ⟨α,n,j,t,hj,?_,?_,?_⟩
  · intro w hw
    apply ball_subset_closedBall
    apply hεMap
    refine ⟨?_,mem_univ _,hw.1.le⟩
    rw [mem_ball,Prod.dist_eq,dist_zero_right,max_lt_iff]
    exact ⟨hDist,(mem_ball_zero_iff.1 hw.2).trans hnR⟩
  · have hAbs : |t|<radius n := by rw [←Real.norm_eq_abs,←Complex.norm_real,ht];exact hTα
    exact abs_lt.1 hAbs
  · rw [ht,diskBank,T,CA.cayley_cayleyInv hVα,V,←mul_assoc,mul_inv_cancel₀ (Complex.exp_ne_zero _),one_mul]

end IGBlueprint.Lib.N27_5BankCoverAccess

#print axioms IGBlueprint.Lib.N27_5BankCoverAccess.exists_cover_access
