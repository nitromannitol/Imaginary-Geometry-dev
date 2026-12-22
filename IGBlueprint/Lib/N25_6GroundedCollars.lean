import IGBlueprint.Lib.N25_6GroundedTerminalMatch
import IGBlueprint.Lib.N22_1SeamPlateau

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped N25Bank
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N22_1 LQGMetric

/-- A genuine continuous boundary collar gives exactly the escape
condition in the existing bank chart predicate. -/
theorem bank_chart_of_boundary {A : Window} {f : ℂ→ℂ} {r : ℝ}
    (hr : 0<r) (hd : DifferentiableOn ℂ f (halfDisk r))
    (hi : InjOn f (halfDisk r)) (hm : MapsTo f (halfDisk r) (points A))
    (hc : ∀ t∈Ioo (-r) r,Tendsto f (𝓝[halfDisk r] (t:ℂ)) (𝓝 (f t)))
    (hb : ∀ t∈Ioo (-r) r,f t∉points A) : BankChartHyp[points A,r,f] := by
  refine ⟨hr,hd,hi,hm,?_⟩
  intro t ht L hL hLc
  exact (hc t ht).eventually (hLc.isClosed.isOpen_compl.mem_nhds (fun h=>hb t ht (hL h)))

/-- One cutoff is simultaneously one near the old compact trace and
zero near the actual original receiving boundary. Both images admit
shrunk genuine collars lying in these open plateau regions. -/
theorem terminal_common_plateau {U : Window} {K : Set ℂ} (hK : IsCompact K)
    (hKU : K⊆points U) {f : ℂ→ℂ} (h₀ : f 0∈K) (h₁ : f 1∉points U)
    (hc₀ : Tendsto f (𝓝[H] (0:ℂ)) (𝓝 (f 0)))
    (hc₁ : Tendsto f (𝓝[H] (1:ℂ)) (𝓝 (f 1))) :
    ∃ ψ : ℂ→ℝ,plateau K U ψ 1 ∧
      ∃ r₀>0,∃ r₁>0,
      (∀ z∈halfDisk r₀,ψ (f z)=1) ∧
      (∀ z∈halfDisk r₁,ψ (f (z+1))=0) := by
  obtain ⟨b,hb,hbU⟩:=hK.exists_thickening_subset_open U.isOpen hKU
  let a:=b/4
  let B:=b/2
  have ha : 0<a:=by dsimp [a];positivity
  have haB : a<B:=by dsimp [a,B];linarith
  have hBb : B<b:=by dsimp [B];linarith
  obtain ⟨ψ,hψ,hψ₁,hψ₀⟩:=exists_seam_plateau hK (subset_rfl : K⊆K) ha haB
    (show thickening B K⊆points U from (thickening_mono hBb.le K).trans hbU)
  have hZero : f 1∉cthickening B K :=
    fun h=>h₁ (hbU (cthickening_subset_thickening' (show 0<b from (ha.trans haB).trans hBb) hBb K h))
  have hOne : f 0∈thickening a K:=self_subset_thickening ha K h₀
  have hNear₀:=hc₀.eventually (isOpen_thickening.mem_nhds hOne)
  have hNear₁:=hc₁.eventually (isClosed_cthickening.isOpen_compl.mem_nhds hZero)
  obtain ⟨r₀,hr₀,hcol₀⟩:=Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hNear₀)
  obtain ⟨r₁,hr₁,hcol₁⟩:=Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hNear₁)
  refine ⟨ψ,hψ,r₀,hr₀,r₁,hr₁,?_,?_⟩
  · intro z hz
    exact hψ₁ (hcol₀ hz.2 hz.1)
  · intro z hz
    apply hψ₀
    apply hcol₁
    · simpa [mem_ball,dist_eq_norm] using hz.2
    · change 0<(z+1).im
      simpa using (show 0<z.im from hz.1)

end IGBlueprint.Lib.N25_6
