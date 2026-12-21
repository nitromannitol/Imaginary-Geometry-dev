import IGBlueprint.Lib.N28_2LateBankFilter
import IGBlueprint.Lib.N28_2ActualLogLine
import IGBlueprint.Lib.N29_1Secants

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric

namespace IGBlueprint.Lib.N28_2
open IGBlueprint N29_1

/-- The original landing predicate gives convergence in the actual
late filter, without assuming a finite maximal capacity clock. -/
theorem landed_live_tendsto {V : Window} {z x : ℂ} {a : Ray}
    (hLand : Ray.lands V z a (pt x)) :
    Tendsto (fun t=>Ray.atPoint V z a t) (late {t|Ray.live (around V z) a t}) (𝓝 x) := by
  let I := {t|Ray.live (around V z) a t}
  letI := CurveBorel.sphMetric
  have hI : I.Nonempty := ⟨Ray.endTime (around V z) a 0,⟨0,le_rfl⟩⟩
  have h : Tendsto (fun t=>pt (Ray.atPoint V z a t)) (late I) (𝓝 (pt x)) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    obtain ⟨n,hn⟩ := hLand ε hε
    apply (eventually_late_iff hI).2
    exact ⟨Ray.endTime (around V z) a n,⟨n,le_rfl⟩,fun t ht hlt=>
      (CurveBorel.dist_le_sdist _ _).trans_lt (hn t ht hlt)⟩
  exact OnePoint.isOpenEmbedding_coe.isEmbedding.tendsto_nhds_iff.2 h

/-- A continuous lifted path landing at a nonzero finite point has
one finite actual log limit on its final connected live interval.
A single deck integer persists on that interval; no arbitrary
reset of the carried lift is made at the landing. -/
theorem late_log_lift_limit {I : Set ℝ} (hI : I.Nonempty) (hConn : OrdConnected I)
    (hNext : ∀ s∈I,∃ t∈I,s<t)
    {g : ℝ→ℂ} (hg : ContinuousOn g I) {x : ℂ} (hx : x≠0)
    (hExp : Tendsto (fun t=>Complex.exp (g t)) (late I) (𝓝 x)) :
    ∃ w : ℂ,Tendsto g (late I) (𝓝 w) ∧ Complex.exp w=x := by
  letI := late_neBot hI hNext
  let q := fun t=>Complex.exp (g t)/x
  have hq : Tendsto q (late I) (𝓝 1) := by
    simpa [q,hx] using hExp.div_const x
  have hQ : ∀ᶠ t in late I,0<(q t).re :=
    (Complex.continuous_re.continuousAt.tendsto.comp hq).eventually (lt_mem_nhds (by norm_num))
  obtain ⟨s,hs,hTail⟩ := (eventually_late_iff hI).1 hQ
  let J := I∩Ioi s
  let l := fun t=>Complex.log (q t)+Complex.log x
  have hQc : ContinuousOn q J := ((Complex.continuous_exp.comp_continuousOn (hg.mono inter_subset_left)).div_const x)
  have hLc : ContinuousOn l J := ((Complex.continuousOn_log.comp hQc (fun t ht=>
    Complex.mem_slitPlane_iff.2 (Or.inl (hTail t ht.1 ht.2)))).add continuousOn_const)
  have hExpEq (t : ℝ) : Complex.exp (l t)=Complex.exp (g t) := by
    rw [l,Complex.exp_add,Complex.exp_log (div_ne_zero (Complex.exp_ne_zero _) hx),Complex.exp_log hx]
    exact div_mul_cancel₀ _ hx
  let Δ := fun t=>(g t-l t).im
  have hΔc : ContinuousOn Δ J := Complex.continuous_im.comp_continuousOn ((hg.mono inter_subset_left).sub hLc)
  have hInt (t : ℝ) : ∃ n : ℤ,g t-l t=(n:ℂ)*(2*Real.pi)*Complex.I := by
    obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 ((hExpEq t).symm)
    exact ⟨n,by rw [hn];ring⟩
  have hΔint (t : ℝ) (ht : t∈J) : ∃ n : ℤ,Δ t=n*fullTurn := by
    obtain ⟨n,hn⟩ := hInt t
    exact ⟨n,by simpa [Δ,fullTurn,Complex.mul_im] using congrArg Complex.im hn⟩
  have hJ : IsPreconnected J := ((convex_iff_ordConnected.2 hConn).inter (convex_Ioi _)).isPreconnected
  obtain ⟨t₀,ht₀,hst₀⟩ := hNext s hs
  obtain ⟨n,hn⟩ := hInt t₀
  have hDelta (t : ℝ) (ht : t∈J) : g t-l t=(n:ℂ)*(2*Real.pi)*Complex.I := by
    obtain ⟨m,hm⟩ := hInt t
    have he := connected_turn_constant hJ hΔc hΔint ht (show t₀∈J from ⟨ht₀,hst₀⟩)
    have h₁ : Δ t=(m:ℝ)*fullTurn := by simpa [Δ,fullTurn,Complex.mul_im] using congrArg Complex.im hm
    have h₂ : Δ t₀=(n:ℝ)*fullTurn := by simpa [Δ,fullTurn,Complex.mul_im] using congrArg Complex.im hn
    rw [h₁,h₂] at he
    have hmn : m=n := by
      have hne : fullTurn≠0 := by unfold fullTurn;positivity
      exact_mod_cast mul_right_cancel₀ hne he
    rwa [hmn] at hm
  have hl : Tendsto l (late I) (𝓝 (Complex.log x)) := by
    have hLog := (Complex.continuousAt_log (by norm_num [Complex.mem_slitPlane_iff] : (1:ℂ)∈Complex.slitPlane)).tendsto
    simpa [l,Complex.log_one] using (hLog.comp hq).add_const (Complex.log x)
  let w := Complex.log x+(n:ℂ)*(2*Real.pi)*Complex.I
  have hG : Tendsto g (late I) (𝓝 w) := by
    refine (hl.add_const ((n:ℂ)*(2*Real.pi)*Complex.I)).congr' ?_
    filter_upwards [(eventually_late_iff hI).2 ⟨s,hs,fun u hu hsu=>show u∈J from ⟨hu,hsu⟩⟩] with u hu
    simpa [add_comm] using (sub_eq_iff_eq_add.1 (hDelta u hu)).symm
  refine ⟨w,hG,?_⟩
  have h := Complex.continuous_exp.continuousAt.tendsto.comp hG
  exact tendsto_nhds_unique h hExp

end IGBlueprint.Lib.N28_2
