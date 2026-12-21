import IGBlueprint.Lib.N27_5CommonLaunchMean
import IGBlueprint.Lib.N27_5OpeningBoundaryRead
import IGBlueprint.Lib.N27_5CorridorShape

/-! Boundary escape must hold in the original full conditional
field survivor, including points outside the smaller common chart
component. The actual physical real bank is on the complete old
history, which is removed from that survivor. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped Classical

namespace IGBlueprint.Lib.N27_5CommonBoundaryEscape
open N27_5GateFlankTransfer N4_6PositiveReal N27_5OpeningBoundaryRead N27_5PhysicalOpening

/-- A genuine reflected transition transfers every real source
boundary value to a full interval of real target approaches,
including the launch itself. -/
theorem target_boundary {F f T : ℂ→ℂ} {r x : ℝ} {K : Set ℂ} (hr : 0<r)
    (hT : DifferentiableOn ℂ T (ball (0:ℂ) r))
    (hReal : ∀ w∈ball (0:ℂ) r,w.im=0→(T w).im=0)
    (hMap : MapsTo T (halfDisk r) H) (hInj : InjOn T (halfDisk r))
    (hBase : T 0=(x:ℂ)) (hEq : EqOn (F∘T) f (halfDisk r))
    (hLim : ∀ t∈Ioo (-r) r,∃ y∈K,Tendsto f (𝓝[H] (t:ℂ)) (𝓝 y)) :
    ∃ δ>0,∀ t∈Ioo (x-δ) (x+δ),∃ y∈K,Tendsto F (𝓝[H] (t:ℂ)) (𝓝 y) := by
  have hUpper : MapsTo T (ball (0:ℂ) r∩H) H := fun _ hz=>hMap ⟨hz.2,hz.1⟩
  have hUpperInj : InjOn T (ball (0:ℂ) r∩H) := hInj.mono fun _ hz=>⟨hz.2,hz.1⟩
  obtain ⟨s,hs,hsr,hMono⟩ := reflected_real_mono_near hr hT hReal hUpper hUpperInj
  let f₀ (u : ℝ) := (T u).re
  have hBall (u : ℝ) (hu : u∈Icc (-s) s) : (u:ℂ)∈ball (0:ℂ) r := by
    rw [mem_ball_zero_iff,norm_real,Real.norm_eq_abs]
    exact (abs_le.2 hu).trans_lt hsr
  have hfc : ContinuousOn f₀ (Icc (-s) s) :=
    continuous_re.comp_continuousOn (hT.continuousOn.comp continuous_ofReal.continuousOn hBall)
  have h0 : f₀ 0=x := by simp [f₀,hBase]
  have hLeft : f₀ (-s)<x := by rw [←h0];exact hMono ⟨le_rfl,by linarith⟩ ⟨by linarith,hs.le⟩ (by linarith)
  have hRight : x<f₀ s := by rw [←h0];exact hMono ⟨by linarith,hs.le⟩ ⟨by linarith,le_rfl⟩ hs
  let δ := min (x-f₀ (-s)) (f₀ s-x)/2
  have hδ : 0<δ := half_pos (lt_min (sub_pos.2 hLeft) (sub_pos.2 hRight))
  have hδL : δ<x-f₀ (-s) := (half_lt_self (lt_min (sub_pos.2 hLeft) (sub_pos.2 hRight))).trans_le (min_le_left _ _)
  have hδR : δ<f₀ s-x := (half_lt_self (lt_min (sub_pos.2 hLeft) (sub_pos.2 hRight))).trans_le (min_le_right _ _)
  refine ⟨δ,hδ,fun t ht=>?_⟩
  have ht' : t∈Ioo (f₀ (-s)) (f₀ s) := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  obtain ⟨u,hu,he⟩ := intermediate_value_Icc (show -s≤s by linarith) hfc (Ioo_subset_Icc_self ht')
  have huR : u∈Ioo (-r) r := ⟨by linarith [hu.1],by linarith [hu.2]⟩
  have huB := hBall u hu
  have hTu : T u=(t:ℂ) := Complex.ext (by simpa [f₀] using he) (hReal _ huB (by simp))
  obtain ⟨ε,hε,hεB⟩ := Metric.isOpen_iff.1 isOpen_ball (u:ℂ) huB
  have hDiff := hT.mono hεB
  have hR : ∀ w∈ball (u:ℂ) ε,w.im=0→(T w).im=0 := fun w hw=>hReal w (hεB hw)
  have hM : MapsTo T (ball (u:ℂ) ε∩H) H := fun w hw=>hMap ⟨hw.2,hεB hw.1⟩
  have hI := hInj.mono (show ball (u:ℂ) ε∩H⊆halfDisk r from fun w hw=>⟨hw.2,hεB hw.1⟩)
  obtain ⟨d,hd,hD⟩ := reflected_deriv_positive hε hDiff hR hM hI
  obtain ⟨y,hy,hY⟩ := hLim u huR
  have hFY : Tendsto (F∘T) (𝓝[H] (u:ℂ)) (𝓝 y) := by
    refine hY.congr' ?_
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds huB)] with w hwH hwB
    exact (hEq ⟨hwH,hwB⟩).symm
  exact ⟨y,hy,tendsto_of_comp hε hDiff hR hM hTu hd hD hFY⟩

/-- The actual protected physical bank limits remain outside the
full original field survivor, so the common map escapes every
compact subset of that survivor near the real launch. -/
theorem actual_escape {B : Window} {e : PlaneRay} {q ρ : ℝ} {z : ℂ} {S : Set ℂ}
    (hf : reciprocalDisk (e.trace q) q (e.inv q)) (hK : IsCompact (e.trace q))
    (P : Protected e q z ρ S)
    (hClear : Disjoint ((fun w : ℂ=>w+z) '' e.trace q) (points B))
    {F T : ℂ→ℂ} {r x : ℝ} (hr : 0<r) (hrR : r<3*P.o.R)
    (hT : DifferentiableOn ℂ T (ball (0:ℂ) r))
    (hReal : ∀ w∈ball (0:ℂ) r,w.im=0→(T w).im=0)
    (hMap : MapsTo T (halfDisk r) H) (hInj : InjOn T (halfDisk r))
    (hBase : T 0=(x:ℂ)) (hEq : EqOn (F∘T) (physical e q z P.o) (halfDisk r)) :
    ∃ δ>0,∀ t∈Ioo (x-δ) (x+δ),∀ L⊆points B,IsCompact L→
      ∀ᶠ w in 𝓝[H] (t:ℂ),F w∉L := by
  have hz : 0<P.target.im := by
    rcases P.target_mem with h|h
    · rw [h];simp
    · rw [mem_singleton_iff] at h;rw [h];simp
  have hLim (t : ℝ) (_ : t∈Ioo (-r) r) :
      ∃ y∈(fun w : ℂ=>w+z) '' e.trace q,Tendsto (physical e q z P.o) (𝓝[H] (t:ℂ)) (𝓝 y) := by
    rw [P.o_eq]
    exact physical_real_limit hf hK z (-e.U q) (-(e.U q+e.X q)) ρ P.target
      (N27_5SmallOpening.radius P.index) P.anchor t hz
  obtain ⟨δ,hδ,hEscape⟩ := target_boundary hr hT hReal hMap hInj hBase hEq hLim
  refine ⟨δ,hδ,fun t ht L hL hKL=>?_⟩
  obtain ⟨y,hy,hY⟩ := hEscape t ht
  have hyL : y∉L := fun h=>Set.disjoint_left.1 hClear hy (hL h)
  exact hY.eventually (hKL.isClosed.isOpen_compl.mem_nhds hyL)

end IGBlueprint.Lib.N27_5CommonBoundaryEscape

#print axioms IGBlueprint.Lib.N27_5CommonBoundaryEscape.target_boundary
#print axioms IGBlueprint.Lib.N27_5CommonBoundaryEscape.actual_escape
