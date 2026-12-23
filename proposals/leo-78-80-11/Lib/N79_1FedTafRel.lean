import IGBlueprint.Lib.N79_1FedTafMap
import IGBlueprint.Lib.N79_1FedTrnRay

/-!
# `follows_edge` of node 79.1: the field in the cover after a time `s`

`Chr.field`: the disk field which is read after the time `s` in the logarithmic coordinate is the angular field of the strip read by `cmap`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N79_1Fed.Taf

open IGBlueprint IGBlueprint.QLines IGBlueprint.Lib.N79_1Fed.Cha
open IGBlueprint.AnnularCut (halfDisc)
open IGBlueprint.Lib.N23_1 (radialCoverInv radialCoverInv_spec radialCoverLog)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N25_2Pin (shift_zero)

variable {p : PairParameters} {I : AnnularCut} {J : ℂ → ℂ} {ξ ρ c ε c' η : ℝ} {r : Radial} {s : ℝ≥0} {T : ℂ → ℂ → ℝ}

theorem Chr.field (hI : I.marked) (ht : TipRead I) (h : Chr I J r s ξ ρ T) (hA : AllGen r.W) {V : Window} (hV : points V ⊆ Dh ξ ρ) (hV' : V ≤ halfDisc c ε)
    (hε : ε ≤ π) {w : ℂ} {η : ℝ} (hη : 2 * η < π) (hO : ball w η ⊆ I.openStrip) (hm : MapsTo (cmap J r s) (points V) (ball w η)) (φ : DiskField) :
    restrictField V (logRead p.q ((refWord p I).strength p.q) c ε (r.rechart ((refWord p I).strength p.q) (chi p.q) 0 s φ)) =
      shift (coordField V (cmap J r s) (cturn I J r s) (chi p.q) (pullAdd (win (ball w η)) (stubMap I) (stripArg p I) φ)) 0 := by
  have hW := RadSew.contW hA.cont s
  -- the inverse radial map
  obtain ⟨l1, -, -⟩ := N21_1Pair.radialInv_logDeriv_spec hW
  obtain ⟨m1, -, -⟩ := logRatio_radialInv hW
  have h1 : DifferentiableOn ℂ (r.inv s) (points dWin) := by rw [disk_pts]; exact radialInv_differentiableOn hW
  have h2 : InjOn (r.inv s) (points dWin) := by rw [disk_pts]; exact RadGen.injOn_radialInv hW
  have h3 : MapsTo (r.inv s) (points dWin) (points dWin) := by
    rw [disk_pts]
    intro z hz
    have h5 := (hA.gen0 s).2.2.1.mapsTo hz
    rw [(hA.gen0 s).2.2.2.2.2] at h5
    exact (connectedComponentIn_subset _ _ h5).1
  have h4 : ContinuousOn (fun z => (refWord p I).strength p.q * (logRatio D (r.inv s) (-(s : ℝ)) z).im -
      chi p.q * (logDeriv D (r.inv s) (-(s : ℝ)) z).im + 0 * (logRatio D (r.inv s) (-(s : ℝ)) z).re) (points dWin) := by
    rw [disk_pts]
    exact ((continuousOn_const.mul (Complex.continuous_im.comp_continuousOn m1.continuousOn)).sub
      (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn l1.continuousOn))).add
      (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn m1.continuousOn))
  -- the exponential
  have g1 : DifferentiableOn ℂ (fun ζ : ℂ => Complex.exp (Complex.I * ζ)) (points V) := by fun_prop
  have g2 : InjOn (fun ζ : ℂ => Complex.exp (Complex.I * ζ)) (points V) := (exp_inj hε).mono hV'
  have g3 : MapsTo (fun ζ : ℂ => Complex.exp (Complex.I * ζ)) (points V) (points dWin) := exp_maps.mono_left hV'
  have g4 : ContinuousOn (fun ζ : ℂ => (refWord p I).strength p.q * ζ.re - chi p.q * (ζ.re + π / 2)) (points V) := by fun_prop
  -- the strip
  have hpt : points (win (ball w η)) = ball w η := N79_1.points_disc _ _
  obtain ⟨b1, b2, b3, b4⟩ := disc_chart p hI ht hη hO
  have k1 : DifferentiableOn ℂ (cmap J r s) (points V) := h.diff.mono hV
  have k2 : InjOn (cmap J r s) (points V) := h.inj.mono hV
  have k3 : MapsTo (cmap J r s) (points V) (points (win (ball w η))) := by rw [hpt]; exact hm
  have k4 : ContinuousOn (fun ζ => -chi p.q * cturn I J r s ζ) (points V) := continuousOn_const.mul (h.tcont.mono hV)
  have e1 := N4_6FieldCompose.pullAdd_comp h1 h2 h3 h4 g1 g2 g3 g4 φ
  have e2 := N4_6FieldCompose.pullAdd_comp (by rwa [hpt]) (by rwa [hpt]) (by rwa [hpt]) (by rw [hpt]; exact fun z hz => (b4 z hz).1.continuousAt.continuousWithinAt) k1 k2 k3 k4 φ
  rw [shift_zero]
  unfold logRead coordField Radial.rechart
  rw [N21_2.restrictField_pullAdd hV' (by fun_prop) (exp_inj hε) exp_maps (by fun_prop)]
  simp only at e1 e2 ⊢
  rw [e1, e2]
  refine N79_1PosSta.pull_congr (fun ζ hζ => ((h.read ζ (hV hζ)).1).symm) (fun ζ hζ => ?_) φ
  have hζ' := hV hζ
  have h7 : (radialCoverInv r.W s ζ).re = ζ.re + (logRatio D (r.inv s) (-(s : ℝ)) (Complex.exp (Complex.I * ζ))).im := by
    have h8 : logRatio D (r.inv s) (-(s : ℝ)) (Complex.exp (Complex.I * ζ)) = radialCoverLog r.W s (Complex.exp (Complex.I * ζ)) :=
      N45_1Fin.logRatio_cover hA s (exp_disc hζ'.1)
    rw [h8]
    unfold radialCoverInv
    simp
  have h9 : (logDeriv D (r.inv s) (-(s : ℝ)) (Complex.exp (Complex.I * ζ))).im =
    (logDeriv D (radialInv r.W s) (-(s : ℝ)) (Complex.exp (Complex.I * ζ))).im := rfl
  show _ = stripArg p I (cmap J r s ζ) + -chi p.q * cturn I J r s ζ
  unfold stripArg cturn
  rw [(h.read ζ hζ').2, h7]
  simp only [h9]
  ring

end IGBlueprint.Lib.N79_1Fed.Taf
