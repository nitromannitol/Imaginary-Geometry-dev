import InteractingSLE.Spec.Sec7.Lemma71PTrace
import InteractingSLE.Foundations.Loewner.TraceClose

/-! The boundary of a closed stopped hull. The half-disc argument for an
alive real inverse value works at the closed lifetime using the actual
closed filling and boundary limits. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open Complex
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N42_1ClosedBoundary

open InteractingSLE QuantumZipper

/-- A boundary value off the compact generating trace has a neighborhood
missing the filled hull, since it is approached from the unbounded
component. This uses the filling of the closed trace. -/
theorem disjoint_ball_of_off_trace {W : ℝ → ℝ} {T : ℝ} {A : Set ℂ}
    (hA : IsCompact A) (hne : A.Nonempty) (hfill : fwdHull W T = fillH A)
    {p : ℂ} (hp : p ∈ closure (H \ fwdHull W T)) (hnot : p ∉ A) :
    ∃ r > 0, Disjoint (ball p r) (fwdHull W T) := by
  set r := infDist p A with hr
  have hr0 : 0 < r := (hA.isClosed.notMem_iff_infDist_pos hne).1 hnot
  obtain ⟨z₀,hz₀,hz₀b⟩ := Metric.mem_closure_iff.1 hp r hr0
  let B := ball p r ∩ H
  have hBc : IsPreconnected B := ((convex_ball p r).inter convex_H).isPreconnected
  have hBA : B ⊆ H \ A := fun w hw => ⟨hw.2,fun hwA => by
    have h1 := infDist_le_dist_of_mem hwA (x := p)
    have h2 := mem_ball.1 hw.1
    rw [dist_comm] at h2
    linarith⟩
  have hz₀B : z₀ ∈ B := ⟨mem_ball.2 (by rwa [dist_comm]),hz₀.1⟩
  have hBsub : B ⊆ connectedComponentIn (H \ A) z₀ := hBc.subset_connectedComponentIn hz₀B hBA
  have hunb : ¬ IsBounded (connectedComponentIn (H \ A) z₀) := by
    intro hb
    apply hz₀.2
    rw [hfill]
    exact ⟨hz₀.1,Or.inr (by rwa [hA.isClosed.closure_eq])⟩
  refine ⟨r,hr0,Set.disjoint_left.2 ?_⟩
  intro w hw hwK
  rw [hfill] at hwK
  have hwB : w ∈ B := ⟨hw,hwK.1⟩
  rcases hwK.2 with hc | hbd
  · rw [hA.isClosed.closure_eq] at hc
    exact (hBA hwB).2 hc
  · rw [hA.isClosed.closure_eq] at hbd
    change IsBounded (connectedComponentIn (H \ A) w) at hbd
    rw [← connectedComponentIn_eq (hBsub hwB)] at hbd
    exact hunb hbd

/-- A real input to the closed inverse can never map to an interior point
of the active domain. -/
theorem boundary_not_active {W : ℝ → ℝ} {T : ℝ}
    (hW : Continuous W) (hz : W 0 = 0) (hT : 0 ≤ T)
    (hb : HasBdryLimits (fwdMapInv W T)) (x : ℝ) :
    extendFrom H (fwdMapInv W T) (x:ℂ) ∉ H \ fwdHull W T := by
  let F := extendFrom H (fwdMapInv W T)
  intro hp
  have hxH : (x:ℂ) ∈ Hbar := by simp [Hbar]
  have hlim := hb.tendsto hxH
  have hlim' : Tendsto (fwdMapInv W T) (𝓝[H] (x:ℂ)) (𝓝[H \ fwdHull W T] (F x)) :=
    tendsto_nhdsWithin_iff.2 ⟨hlim,eventually_nhdsWithin_of_forall fun w hw =>
      QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull hW hz hT hw⟩
  have hf : Tendsto (fwdMap W T) (𝓝[H \ fwdHull W T] (F x)) (𝓝 (fwdMap W T (F x))) :=
    (QuantumZipper.FwdHolo.differentiableOn_fwdMap hW hT).continuousOn _ hp
  have h1 := hf.comp hlim'
  have h2 : Tendsto (fun y => fwdMap W T (fwdMapInv W T y)) (𝓝[H] (x:ℂ)) (𝓝 (x:ℂ)) :=
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).congr'
      (eventually_nhdsWithin_of_forall fun y hy => (QuantumZipper.RS.fwdMap_fwdMapInv hW hz hT hy).symm)
  haveI : (𝓝[H] (x:ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by change (x:ℂ) ∈ closure QuantumZipper.H; rw [closure_H]; exact hxH)
  have he := tendsto_nhds_unique h1 h2
  have hmem := QuantumZipper.FwdHolo.mapsTo_fwdMap hW hT hp
  rw [he] at hmem
  change 0 < (x:ℂ).im at hmem
  simp at hmem

/-- The exact terminal inverse has just two kinds of boundary values:
points of the closed trace, or nonzero real points with a surviving
forward solution that ends at the original coordinate. -/
theorem inverse_real_cases {W : ℝ → ℝ} {η : ℝ → ℂ} {T : ℝ}
    (hW : Continuous W) (hz : W 0 = 0) (hT : 0 < T)
    (hη : IsLoewnerTraceLT W T η) (hc : ContinuousOn η (Icc 0 T)) (x : ℝ) :
    let p := extendFrom H (fwdMapInv W T) (x:ℂ)
    p ∈ η '' Icc 0 T ∨ (p.im = 0 ∧ p.re ≠ 0 ∧ ∃ u : ℝ → ℂ,
      IsForwardSol W (p.re:ℂ) T u ∧ u T = (x:ℂ)) := by
  intro p
  by_cases hmem : p ∈ η '' Icc 0 T
  · exact Or.inl hmem
  right
  have hb := TraceClose.hasBdryLimits_of_isLoewnerTraceLT hη hW hz hT hc
  have hfill := TraceClose.fwdHull_eq_fillH_of_isLoewnerTraceLT hη hW hz hT hc
  have hxH : (x:ℂ) ∈ Hbar := by simp [Hbar]
  haveI : (𝓝[H] (x:ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by change (x:ℂ) ∈ closure QuantumZipper.H; rw [closure_H]; exact hxH)
  have hlim : Tendsto (fwdMapInv W T) (𝓝[H] (x:ℂ)) (𝓝 p) := hb.tendsto hxH
  have hpcl : p ∈ closure (H \ fwdHull W T) := mem_closure_of_tendsto hlim
    (eventually_nhdsWithin_of_forall fun y hy => QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull hW hz hT.le hy)
  have hηne : (η '' Icc 0 T).Nonempty := ⟨η 0,0,⟨le_rfl,hT.le⟩,rfl⟩
  obtain ⟨r,hr,hball⟩ := disjoint_ball_of_off_trace (isCompact_Icc.image_of_continuousOn hc)
    hηne hfill hpcl hmem
  have hpK : p ∉ fwdHull W T := fun hk => Set.disjoint_left.1 hball (mem_ball_self hr) hk
  have hpH : p ∈ Hbar := by
    have hs : closure (H \ fwdHull W T) ⊆ closure H := closure_mono diff_subset
    change closure (H \ fwdHull W T) ⊆ closure QuantumZipper.H at hs
    rw [closure_H] at hs
    exact hs hpcl
  have hpnot := boundary_not_active hW hz hT.le hb x
  have hzero : p.im = 0 := le_antisymm (le_of_not_gt fun hp' => hpnot ⟨hp',hpK⟩) hpH
  have hpr : p = (p.re:ℂ) := Complex.ext (by simp) (by simp [hzero])
  have hp0 : p.re ≠ 0 := fun h => hmem ⟨0,⟨le_rfl,hT.le⟩,by rw [hη.1,hpr,h]; simp⟩
  have hb' : Disjoint (ball (p.re:ℂ) r) (fwdHull W T) := by rwa [← hpr]
  obtain ⟨u,hu⟩ := ZhanGT4.exists_isForwardSol_of_disjoint_ball hW hz hp0 hT.le hr hb'
  refine ⟨hzero,hp0,u,hu,?_⟩
  have h1 : Tendsto (fwdMap W T) (𝓝[H] (p.re:ℂ)) (𝓝 (u T)) :=
    tendsto_fwdMap_of_isForwardSol hW hT.le hu
  have h2 : Tendsto (fwdMapInv W T) (𝓝[H] (x:ℂ)) (𝓝[H] (p.re:ℂ)) :=
    tendsto_nhdsWithin_iff.2 ⟨by rw [← hpr]; exact hlim,
      eventually_nhdsWithin_of_forall fun y hy => QuantumZipper.RS.fwdMapInv_mem_H hW hz hT.le hy⟩
  have h3 : Tendsto (fun y => fwdMap W T (fwdMapInv W T y)) (𝓝[H] (x:ℂ)) (𝓝 (x:ℂ)) :=
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).congr'
      (eventually_nhdsWithin_of_forall fun y hy => (QuantumZipper.RS.fwdMap_fwdMapInv hW hz hT.le hy).symm)
  exact tendsto_nhds_unique (h1.comp h2) h3

end IGBlueprint.Lib.N42_1ClosedBoundary

#print axioms IGBlueprint.Lib.N42_1ClosedBoundary.disjoint_ball_of_off_trace
#print axioms IGBlueprint.Lib.N42_1ClosedBoundary.boundary_not_active
#print axioms IGBlueprint.Lib.N42_1ClosedBoundary.inverse_real_cases
