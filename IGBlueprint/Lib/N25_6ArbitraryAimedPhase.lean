import IGBlueprint.Lib.N25_6OldPhaseTransport
import IGBlueprint.Lib.N25_6LaunchReflection
import IGBlueprint.Lib.N25_6ActualTailArc

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped Real
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib InteractingSLE QuantumZipper N21_3

/-- The compact subdisks of the genuine exterior map avoid the old
trace. A path approaching the old trace therefore approaches the
unit circle in its actual reciprocal coordinate. -/
theorem reciprocal_norm_limit {e : PlaneRay} {s : ℝ}
    (hf : reciprocalDisk (e.trace s) s (e.inv s))
    {L : Filter ℂ} {f : ℂ→ℂ} {y : Sph}
    (hy : y∈pt '' e.trace s) (hExt : ∀ᶠ w in L,f w∈e.exterior s)
    (hlim : Tendsto (pt∘f) L (𝓝 y)) :
    Tendsto (fun w=>‖e.jCoord s (f w)‖) L (𝓝 1) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    by_cases hneg : a<0
    · exact Eventually.of_forall fun w=>hneg.trans_le (norm_nonneg _)
    let K := pt '' closedBall (0:ℂ) a
    have hKD : K⊆disc := by
      rintro _ ⟨w,hw,rfl⟩
      exact ⟨w,mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hw).trans_lt ha),rfl⟩
    have hKc : IsCompact K := (isCompact_closedBall 0 a).image OnePoint.continuous_coe
    have hImage : IsCompact ((e.inv s) '' K) := hKc.image_of_continuousOn (hf.1.2.mono (hKD.trans subset_closure))
    have hyNo : y∉e.inv s '' K := by
      rintro ⟨q,hq,rfl⟩
      have hh:=hf.1.1.2.2.1.mapsTo (hKD hq)
      exact unboundedComp_subset _ hh hy
    filter_upwards [hExt,hlim.eventually (hImage.isClosed.isOpen_compl.mem_nhds hyNo)] with w hw hn
    by_contra! h
    have hj := jCoord_mem hf hw
    apply hn
    refine ⟨pt (e.jCoord s (f w)),⟨_,mem_closedBall_zero_iff.2 h,rfl⟩,?_⟩
    rw [chart_spec hf hj,chart_jCoord hf hw]
    try rfl
  · intro a ha
    filter_upwards [hExt] with w hw
    exact (mem_ball_zero_iff.1 (jCoord_mem hf hw).1).trans ha

/-- Equality at one matched bank fixes the absolute derivative branch
throughout the connected chart. The difference of the two corrected
means has a limit, even if their separate uncorrected terms diverge. -/
theorem lift_eq_of_matched_bank {F : ℂ→ℂ} {α β m : ℂ→ℝ} {χ : ℝ}
    (hχ : χ≠0) (hα : Lift H F α) (hβ : Lift H F β)
    {u c : ℝ}
    (hA : Tendsto (fun w=>m w-χ*α w) (𝓝[H] (u:ℂ)) (𝓝 c))
    (hB : Tendsto (fun w=>m w-χ*β w) (𝓝[H] (u:ℂ)) (𝓝 c)) :
    EqOn α β H := by
  have hu : (u:ℂ)∈closure H:=by
    show (u:ℂ)∈closure {z:ℂ | 0<z.im}; rw [Complex.closure_setOfPred_lt_im];simp
  haveI : NeBot (𝓝[H] (u:ℂ)) := mem_closure_iff_nhdsWithin_neBot.1 hu
  have hlim := hB.sub hA
  rw [sub_self] at hlim
  have hlim' : Tendsto (fun w=>α w-β w) (𝓝[H] (u:ℂ)) (𝓝 0) := by
    have h := hlim.div_const χ
    simp only [zero_div] at h
    refine h.congr fun w=>?_
    field_simp [hχ];ring
  haveI : NeBot (𝓝[QuantumZipper.H] (u:ℂ)) := mem_closure_iff_nhdsWithin_neBot.1 hu
  exact phase_eq_of_boundary_cancel convex_H.isPreconnected self_mem_nhdsWithin hα.1 hβ.1
    (fun w hw=>⟨hα.2 w hw,hβ.2 w hw⟩) hlim'

end IGBlueprint.Lib.N25_6
