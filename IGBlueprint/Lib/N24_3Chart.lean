import IGBlueprint.S22
import IGBlueprint.S24Data
import IGBlueprint.Lib.N14_1LocalField
import IGBlueprint.Lib.N4_1CorrA
import InteractingSLE.Foundations.Loewner.HullKernel
import SupercriticalConformalCovariance.ZBConformal.Covariance

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
namespace IGBlueprint.Lib.N24_3
open IGBlueprint SupercriticalConformalCovariance InteractingSLE

/-- Both coordinate maps in the frozen interior chart are genuine
conformal bijections on the actual open windows. -/
theorem chart_bijections {c : InteriorChart} (hc : c.good) :
    IsConformalBijection c.f (points c.U) (points c.V) ∧
    IsConformalBijection c.g (points c.V) (points c.U) := by
  obtain ⟨_,_,_,hf,hbij,hinv,_⟩ := hc
  have hF : IsConformalBijection c.f (points c.U) (points c.V) := ⟨hf,hbij⟩
  let g := Function.invFunOn c.f (points c.U)
  have hG := InteractingSLE.isConformalBijection_invFunOn c.U.isOpen hF
  have he : EqOn g c.g (points c.V) := by
    rintro z hz
    obtain ⟨x,hx,rfl⟩ := hbij.surjOn hz
    exact (hbij.injOn.leftInvOn_invFunOn hx).trans (hinv.1 hx).symm
  refine ⟨hF,hG.1.congr (fun z hz=>(he hz).symm),?_⟩
  exact hG.2.congr he

/-- The image windows and the inverse chart agree on every open
subwindow of the original chart. -/
theorem image_points {c : InteriorChart} (hc : c.good) {O : Window}
    (hO : O ≤ c.U) :
    points (c.image O)=c.f '' points O ∧
    IsConformalBijection c.g (points (c.image O)) (points O) ∧
    c.image O ≤ c.V := by
  obtain ⟨hf,hg⟩ := chart_bijections hc
  have hfo := hf.1.mono hO
  have hfi := hf.2.injOn.mono hO
  have hOpen : IsOpen (c.f '' points O) :=
    SmallGammaGeodesics.CC.isOpen_image_conf O.isOpen hfo hfi
  have he : points (c.image O)=c.f '' points O := by
    unfold InteriorChart.image
    exact interior_eq_iff_isOpen.2 hOpen
  have hsub : c.image O ≤ c.V := by
    intro z hz
    change z∈points (c.image O) at hz
    rw [he] at hz
    obtain ⟨x,hx,rfl⟩ := hz
    exact hf.2.mapsTo (hO hx)
  refine ⟨he,⟨hg.1.mono hsub,?_,hg.2.injOn.mono hsub,?_⟩,hsub⟩
  · intro z hz
    change z∈points (c.image O) at hz
    rw [he] at hz
    obtain ⟨x,hx,rfl⟩ := hz
    rw [hc.2.2.2.2.2.1.1 (hO hx)]
    exact hx
  · intro z hz
    refine ⟨c.f z,he.symm ▸ mem_image_of_mem _ hz,?_⟩
    exact hc.2.2.2.2.2.1.1 (hO hz)

/-- The image of a compactly enclosed connected exit window is again a
compactly enclosed connected exit window. -/
theorem image_exitWindow {c : InteriorChart} (hc : c.good) {B : Window}
    (hB : exitWindow B c.U) : exitWindow (c.image B) c.V := by
  obtain ⟨hB0,hBc,hK,hKU⟩ := hB
  have hBU : B≤c.U := subset_closure.trans hKU
  obtain ⟨he,_,hsub⟩ := image_points hc hBU
  have hf := (chart_bijections hc).1
  have hcont := hf.1.continuousOn
  have hK' : IsCompact (c.f '' closure (points B)) := hK.image_of_continuousOn (hcont.mono hKU)
  have hclosed : IsClosed (c.f '' closure (points B)) := hK'.isClosed
  have hcl : closure (points (c.image B))⊆c.f '' closure (points B) := by
    apply closure_minimal _ hclosed
    rw [he]
    exact image_mono subset_closure
  refine ⟨?_,?_,hK'.of_isClosed_subset isClosed_closure hcl,hcl.trans (image_subset_iff.2 fun z hz=>hf.2.mapsTo (hKU hz))⟩
  · rw [he,←hc.2.2.1]
    exact mem_image_of_mem _ hB0
  · rw [he]
    exact hBc.image _ (hcont.mono hBU)

/-- Harmonic regular means are carried to harmonic regular means by the
actual inverse conformal chart and its continuous derivative lift. -/
theorem image_mean_harmonic {c : InteriorChart} (hc : c.good) {m : ℂ → ℝ}
    (hm : Harmonic (points c.U) m) (k : ℝ) : Harmonic (points c.V) (c.imageMean k m) := by
  have hg := (chart_bijections hc).2
  have ha := N4_1.harmonicOnNhd_lift c.V.isOpen hg.1 hc.2.2.2.2.2.2
  have hmg : InnerProductSpace.HarmonicOnNhd (m ∘ c.g) (points c.V) := by
    intro z hz
    exact N4_1.harmonicAt_comp (hm _ (hg.2.mapsTo hz)) (hg.1.analyticAt (c.V.isOpen.mem_nhds hz))
  intro z hz
  exact (hmg z hz).sub ((ha z hz).const_smul (c:=chi k))

end IGBlueprint.Lib.N24_3
