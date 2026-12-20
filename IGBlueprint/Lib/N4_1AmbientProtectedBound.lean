import IGBlueprint.Lib.N4_1AmbientChartDomain
import IGBlueprint.Lib.N4_1AmbientLocalCorrection
import IGBlueprint.Lib.N4_1ProtectedChartClock

/-! Compactness of a full protected stopped record gives one spatial
Poisson discrepancy bound, uniformly over all active points. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open scoped NNReal ENNReal
open InteractingSLE QuantumZipper ConformalImage Zhan.Retarget
namespace IGBlueprint.Lib.N4_1
variable {W : ℝ → ℝ} {T : ℝ≥0} {a l r : ℝ} {K : Set ℂ} {φ : ℂ → ℂ}

set_option maxHeartbeats 700000 in
theorem ProtectedChartGeometry.ambient_uniform_correction (hW : Continuous W) (hW0 : W 0=0)
    (p : ProtectedChartGeometry W T a l r K φ) (hl : l<0) (hr : 0<r) (hra : r<a)
    (hK : IsHPHull K) (hφ : IsMapOut K φ) :
    let E := fun t => obstacle p.V K (p.C t)
    let F := fun t => reflectMapOut (mapOut (E t)) ∘ mobC a (fun u => W u) p.vk t
    let D := fun t => H ∩ (mobC a (fun u => W u) p.vk t) ⁻¹' (E t)ᶜ
    ∃ M>0, ∀ t∈Icc 0 (T:ℝ), ∀ z∈D t, ‖driverCorrection (F t) (W t) z‖≤M := by
  intro E F D
  let I := Icc (0:ℝ) (T:ℝ)
  let B := fun t => (deriv (F t) (W t:ℂ)).re
  obtain ⟨hc,_,_,_,_⟩ := p.clock_read hW hW0 hl hr hra hK hφ
  have hBc : ContinuousOn B I := by
    refine hc.congr (fun t ht => ?_)
    have he := p.canonical_eq hW hK (Real.toNNReal_le_iff_le_coe.2 ht.2)
    simpa only [B,F,E,ProtectedChartGeometry.C,Real.coe_toNNReal _ ht.1] using congrArg (fun f => (deriv f (W t:ℂ)).re) he.symm
  have hb (t : ℝ) (ht : t∈I) : 0<B t ∧ deriv (F t) (W t:ℂ)=(B t:ℂ) := (p.driver t ht).2
  obtain ⟨u,hu,hmin⟩ := isCompact_Icc.exists_isMinOn (show I.Nonempty from ⟨0,le_rfl,T.coe_nonneg⟩) hBc
  let b := B u
  have hbpos : 0<b := (hb u hu).1
  obtain ⟨A,hA⟩ := isCompact_Icc.exists_bound_of_continuousOn hBc
  have hAw : ∀ t∈I, |B t|≤|A| := fun t ht => (by simpa only [Real.norm_eq_abs] using hA t ht : |B t|≤A).trans (le_abs_self _)
  have hw : Continuous (fun t => (W t:ℂ)) := Complex.continuous_ofReal.comp hW
  have hwI := (canonical_force_bounds hW hW0 T.coe_nonneg hl hr p.leftFlow p.rightFlow).1
  apply ambient_compact_local_bound (I:=I) isCompact_Icc (D:=D) (F:=F) (w:=fun t => (W t:ℂ))
  intro t ht
  obtain ⟨ε,hε,η,hη,hO,hOc,hint,hhol,hFc,hFd,hFdd,hcl⟩ :=
    actual_local_composite_chart hW p.Vcont p.Vzero p.Ucont (hl.trans hr) hra p.hTS p.pull p.Veq p.Vhull
      p.leftFlow p.rightFlow p.anchorFlow p.targetLeft p.targetRight hK hφ p.disjoint p.scont p.s_nonneg
      p.imageHull p.conjugation p.δpos p.clearance (Real.toNNReal_le_iff_le_coe.2 ht.2)
  simp only [Real.coe_toNNReal _ ht.1] at hO hOc hint hhol hFc hFd hFdd hcl
  let O := thickening η (Complex.ofReal '' Icc (gmap W t l).re (gmap W t r).re)
  have hwO : (W t:ℂ)∈O := hint ⟨W t,Ioo_subset_Icc_self (hwI t ht),rfl⟩
  obtain ⟨ρ,hρ,hρO⟩ := Metric.isOpen_iff.1 hO _ hwO
  let J := (I ∩ closedBall t ε) ∩ (fun v => (W v:ℂ)) ⁻¹' closedBall (W t:ℂ) (ρ/4)
  let L := closedBall (W t:ℂ) (ρ/2)
  have hJc : IsCompact J := (isCompact_Icc.inter_right isClosed_closedBall).inter_right (isClosed_closedBall.preimage hw)
  have hJI : J⊆I := fun v hv => hv.1.1
  have hLO : L⊆O := (closedBall_subset_ball (half_lt_self hρ)).trans hρO
  have hball (v : ℝ) (hv : v∈J) : ball (W v:ℂ) (ρ/4)⊆L := by
    intro z hz
    change dist z (W t:ℂ)≤ρ/2
    have h₁ : dist z (W v:ℂ)<ρ/4 := hz
    have h₂ : dist (W v:ℂ) (W t:ℂ)≤ρ/4 := hv.2
    exact (dist_triangle _ (W v:ℂ) _).trans (by linarith)
  have hWJ (v : ℝ) (hv : v∈J) : (W v:ℂ)∈O :=
    hLO (hball v hv (mem_ball_self (by positivity)))
  have hJF : ∀ v∈J, DifferentiableOn ℂ (F v) O ∧ InjOn (F v) O := fun v hv => hhol v hv.1
  obtain ⟨M,hM,hMb⟩ := ambient_rectangle_correction hJc (isCompact_closedBall _ _) hLO hO hOc hw hWJ hJF
    (fun v hv => by rw [(hb v (hJI hv)).2]; exact Complex.ofReal_ne_zero.2 (hb v (hJI hv)).1.ne')
    (hFd.mono (prod_mono inter_subset_left subset_rfl)) (hFdd.mono (prod_mono inter_subset_left subset_rfl))
  have hJn : J∈𝓝[I] t := inter_mem (inter_mem self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds _ hε)))
      (mem_nhdsWithin_of_mem_nhds (hw.continuousAt (closedBall_mem_nhds _ (by positivity))))
  refine ⟨M+(|A|/((ρ/4)*b/4)+1/(ρ/4)),?_⟩
  filter_upwards [hJn] with v hv z hz
  have hclear : ∀ z∈ball (W v:ℂ) (ρ/4), mobC a (fun u => W u) p.vk v z∉E v :=
    fun z hz => hcl v hv.1 z (hLO (hball v hv hz))
  have hsub := (hball v hv).trans hLO
  exact (ambient_composite_ball_bound p.pull.pos (p.obstacleHull _ (p.clock_mem (hJI hv)))
    (show 0<ρ/4 by positivity) hbpos hM.le (abs_nonneg A) hclear
    ((hJF v hv).1.mono hsub) ((hJF v hv).2.mono hsub) (hmin (hJI hv)) (hAw v (hJI hv))
    (hb v (hJI hv)).2 (fun z hz => hMb v hv z (hball v hv hz)) z hz).2

end IGBlueprint.Lib.N4_1
