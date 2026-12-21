import IGBlueprint.Lib.N28_2AnnularDeckCalibration
import IGBlueprint.Lib.N28_2CalibratedSeedLogs
import IGBlueprint.Lib.N28_2SeedAnnulusGeometry
import IGBlueprint.Lib.N21_2DiscLogSmall

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.Lib.N28_2
open IGBlueprint N21_2 N21_3

/-- The normalized source and target exterior logarithms are small
on a physical seed annulus as both capacity clocks tend to the
remote past. Only a fixed seed neighborhood is needed. -/
theorem relative_annulus_inner_small {e y : PlaneRay} {s t δ c : ℝ}
    (he : reciprocalDisk (e.trace s) s (e.inv s))
    (hy : reciprocalDisk (y.trace t) t (y.inv t))
    (hδ : 0<δ) (hc : 0<c) (hSmall : 5*Real.exp s<δ/2)
    (hSmall' : 5*Real.exp t≤c/2)
    {η : ℝ} (hη : 0<η) (hη1 : η<1)
    (hLog : ∀ {e : PlaneRay} {u : ℝ},reciprocalDisk (e.trace u) u (e.inv u)→
      ∀ w∈ball (0:ℂ) η,‖extQ e u w‖<π/8 ∧ ‖extL e u w‖<π/8)
    (hS : Real.exp s/δ<η) (hT : 2*Real.exp t/c<η)
    {F A D K : ℂ→ℂ}
    (hD : ∀ z∈closedBall (0:ℂ) (2*δ),|(D z-K z).im|≤π/2)
    (hDist : ∀ z∈closedBall (0:ℂ) (2*δ),δ/2≤‖z‖→c≤‖F z‖)
    (hA : ∀ q∈sphere (0:ℂ) (Real.exp s/δ),A q∈(puncDisc:Set ℂ) ∧
      chart (y.inv t) (A q)=F (chart (e.inv s) q)) :
    ∀ q∈sphere (0:ℂ) (Real.exp s/δ),
      |(extL y t (A q)-extL e s q-(extQ y t (A q)-extQ e s q)+
        D (chart (e.inv s) q)-K (chart (e.inv s) q)).im|≤π := by
  intro q hq
  let r := Real.exp s/δ
  obtain ⟨hr,hr1,hUpper,hLower⟩ := seed_annulus_geometry he hδ hSmall
  have hqN : ‖q‖=r := mem_sphere_zero_iff_norm.1 hq
  have hqP : q∈(puncDisc:Set ℂ) := ⟨mem_ball_zero_iff.2 (by rw [hqN];exact hr1),norm_pos_iff.1 (hqN.symm ▸ hr)⟩
  have hqU : q∈closedBall (0:ℂ) 1 \ ball 0 r :=
    ⟨mem_closedBall_zero_iff.2 (by rw [hqN];exact hr1.le),by rw [mem_ball_zero_iff,hqN];exact lt_irrefl _⟩
  have hW : chart (e.inv s) q∈closedBall (0:ℂ) (2*δ) := mem_closedBall_zero_iff.2 (hUpper q hqU).le
  have hWLower : δ/2≤‖chart (e.inv s) q‖ := (hLower q hq).le
  obtain ⟨hAq,hChart⟩ := hA q hq
  have hTarget : c≤‖chart (y.inv t) (A q)‖ := by rw [hChart];exact hDist _ hW hWLower
  have hTargetSmall := (small_reciprocal_for_fixed_distance hy hc hSmall' hAq hTarget).trans_lt hT
  obtain ⟨hQs,hLs⟩ := hLog he q (mem_ball_zero_iff.2 (by rw [hqN];exact hS))
  obtain ⟨hQt,hLt⟩ := hLog hy (A q) (mem_ball_zero_iff.2 hTargetSmall)
  have h1 := (Complex.abs_im_le_norm (extL y t (A q))).trans_lt hLt
  have h2 := (Complex.abs_im_le_norm (extL e s q)).trans_lt hLs
  have h3 := (Complex.abs_im_le_norm (extQ y t (A q))).trans_lt hQt
  have h4 := (Complex.abs_im_le_norm (extQ e s q)).trans_lt hQs
  have h5 := hD _ hW
  simp only [Complex.add_im,Complex.sub_im] at h5 ⊢
  rw [abs_lt] at h1 h2 h3 h4
  rw [abs_le] at h5 ⊢
  constructor <;> linarith

end IGBlueprint.Lib.N28_2
