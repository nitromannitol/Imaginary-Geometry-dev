import IGBlueprint.Lib.N79_1FedChaTrn
import IGBlueprint.Lib.N79_1FedChaBac
import IGBlueprint.Lib.N79_1PosStaPul

/-!
# `ChartStep`: the field in the chart

`Lk.field`: the disk field of the reference, read in the half disc of the edge, is the field of the cap read through the inverse of `Υ`.
Both sides are pullbacks of the disk field; the maps agree by `Lk.read` and the angle terms by `Lk.turning`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N79_1Fed.Cha

open IGBlueprint IGBlueprint.Lib IGBlueprint.QLines
open IGBlueprint.AnnularCut (halfDisc)
open IGBlueprint.Lib.N23_1 (radialCoverInv radialCoverInv_spec radialCoverLog)

variable {p : PairParameters} {I : AnnularCut} {J : ℂ → ℂ} {N : Set ℂ} {α : ℝ → ℝ} {d : ℝ} {o : Opening} {r : Radial} {s : ℝ≥0} {Υ : ℂ → ℂ}
  {x₁ δ c ε : ℝ} {A : ℂ → ℝ}

theorem disk_pts : points dWin = D := isOpen_ball.interior_eq

theorem cap_pts {ρ : ℝ} {z : ℂ} : z ∈ points (hCap ρ) ↔ 0 < z.im ∧ ‖z‖ < ρ := by
  have ho : IsOpen (halfDisk ρ) := N47_2FinLaw.isOpen_H.inter isOpen_ball
  show z ∈ interior (halfDisk ρ) ↔ _
  rw [ho.interior_eq]
  show 0 < z.im ∧ z ∈ ball (0 : ℂ) ρ ↔ _
  rw [mem_ball_zero_iff]

theorem Lk.field (L : Lk I J N α d o r.W s Υ x₁ δ) (hs : o.a.strength p.q = (refWord p I).strength p.q)
    (hcal : o.calibration p.q 0 (refC p) = 0) (a1 : ContinuousOn A (ball (x₁ : ℂ) δ)) (a2 : ∀ z ∈ ball (x₁ : ℂ) δ, ArgOf (A z) (deriv Υ z))
    (a3 : ∀ t : ℝ, |t - x₁| < δ → A t = 0) (hε : 0 < ε) (hc : ∀ ζ : ℂ, ‖ζ + c‖ < 2 * ε → ζ ∈ Υ '' ball (x₁ : ℂ) δ) (φ : DiskField) :
    readHalf p I c ε φ = coordField (halfDisc c ε) (bk Υ x₁ δ) (fun ζ => -A (bk Υ x₁ δ ζ)) (chi p.q)
      (o.localField p.q 0 (refC p) (r.rechart ((refWord p I).strength p.q) (chi p.q) 0 s φ)) := by
  have hR := L.val.2.1
  have hW := RadSew.contW L.gen.cont s
  have hlt : ∀ ζ ∈ points (halfDisc c ε), 0 < ζ.im ∧ ‖ζ + c‖ < 2 * ε := fun ζ hζ => ⟨(mem_hd.1 hζ).1, by linarith [(mem_hd.1 hζ).2]⟩
  have hin : ∀ ζ ∈ points (halfDisc c ε), bk Υ x₁ δ ζ ∈ ball (x₁ : ℂ) δ ∧ 0 < (bk Υ x₁ δ ζ).im ∧ Υ (bk Υ x₁ δ ζ) = ζ := fun ζ hζ => by
    obtain ⟨h1, h2, -⟩ := bk_spec L.good hc (hlt ζ hζ).2
    exact ⟨h1, L.good.low _ h1 (by rw [h2]; exact (hlt ζ hζ).1), h2⟩
  -- the inverse of the chart
  have f1 : DifferentiableOn ℂ (bk Υ x₁ δ) (points (halfDisc c ε)) := fun ζ hζ =>
    (bk_spec L.good hc (hlt ζ hζ).2).2.2.differentiableAt.differentiableWithinAt
  have f2 : InjOn (bk Υ x₁ δ) (points (halfDisc c ε)) := fun a ha b hb e => by rw [← (hin a ha).2.2, ← (hin b hb).2.2, e]
  have f3 : MapsTo (bk Υ x₁ δ) (points (halfDisc c ε)) (points (hCap (2 * o.R))) := fun ζ hζ =>
    cap_pts.2 ⟨(hin ζ hζ).2.1, by linarith [L.sub _ (hin ζ hζ).1]⟩
  have f4 : ContinuousOn (fun ζ => -chi p.q * -A (bk Υ x₁ δ ζ)) (points (halfDisc c ε)) :=
    continuousOn_const.mul (a1.comp f1.continuousOn fun ζ hζ => (hin ζ hζ).1).neg
  -- the opening
  have hcapB : points (hCap (2 * o.R)) ⊆ ball (0 : ℂ) (3 * o.R) := fun z hz => mem_ball_zero_iff.2 (by linarith [(cap_pts.1 hz).2])
  have hconf := N24_1.opening_full_disk o (im_pos L.val)
  have hcapH : points (hCap (2 * o.R)) ⊆ points hWin := fun z hz => (cap_pts.1 hz).1
  have g1 : DifferentiableOn ℂ o.f (points (hCap (2 * o.R))) := hconf.1.mono hcapH
  have g2 : InjOn o.f (points (hCap (2 * o.R))) := hconf.2.injOn.mono hcapH
  have g3 : MapsTo o.f (points (hCap (2 * o.R))) (points dWin) := hconf.2.mapsTo.mono_left hcapH
  have g4 : ContinuousOn (fun z => o.correction p.q 0 z - o.calibration p.q 0 (refC p)) (points (hCap (2 * o.R))) :=
    ((N24_1.continuousOn_correction o hR L.val.2.2.1 p.q 0).mono hcapB).sub continuousOn_const
  -- the inverse radial map
  obtain ⟨l1, -, -⟩ := N21_1Pair.radialInv_logDeriv_spec hW
  obtain ⟨m1, -, -⟩ := logRatio_radialInv hW
  have h1 : DifferentiableOn ℂ (r.inv s) (points dWin) := by rw [disk_pts]; exact radialInv_differentiableOn hW
  have h2 : InjOn (r.inv s) (points dWin) := by rw [disk_pts]; exact RadGen.injOn_radialInv hW
  have h3 : MapsTo (r.inv s) (points dWin) (points dWin) := by
    rw [disk_pts]
    intro z hz
    have h5 := (L.gen.gen0 s).2.2.1.mapsTo hz
    rw [(L.gen.gen0 s).2.2.2.2.2] at h5
    exact (connectedComponentIn_subset _ _ h5).1
  have h4 : ContinuousOn (fun z => (refWord p I).strength p.q * (logRatio D (r.inv s) (-(s : ℝ)) z).im -
      chi p.q * (logDeriv D (r.inv s) (-(s : ℝ)) z).im + 0 * (logRatio D (r.inv s) (-(s : ℝ)) z).re) (points dWin) := by
    rw [disk_pts]
    exact ((continuousOn_const.mul (Complex.continuous_im.comp_continuousOn m1.continuousOn)).sub
      (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn l1.continuousOn))).add
      (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn m1.continuousOn))
  have e1 := N4_6FieldCompose.pullAdd_comp h1 h2 h3 h4 g1 g2 g3 g4 φ
  have e2 := N4_6FieldCompose.pullAdd_comp (h1.comp g1 g3) (h2.comp g2 g3) (h3.comp g3)
    ((h4.comp g1.continuousOn g3).add g4) f1 f2 f3 f4 φ
  unfold readHalf coordField Opening.localField Radial.rechart
  simp only at e1 e2 ⊢
  rw [e1]
  refine Eq.trans ?_ e2.symm
  refine N79_1PosSta.pull_congr (fun ζ hζ => ?_) (fun ζ hζ => ?_) φ
  · obtain ⟨b1, b2, b3⟩ := hin ζ hζ
    have h5 := (L.read b1 b2).2.2.1
    rw [b3] at h5; exact h5
  · obtain ⟨b1, b2, b3⟩ := hin ζ hζ
    have h5 := (L.read b1 b2).2.2.2
    have h6 := L.turning a1 a2 (a3 x₁ (by simpa using L.good.cht.pos)) b1 b2
    rw [b3] at h5 h6
    set z := bk Υ x₁ δ ζ with hz
    have hfD := f_disc L.val b2
    have h7 : (radialCoverInv r.W s (capT o z)).re = (o.lift z).im + (logRatio D (r.inv s) (-(s : ℝ)) (o.f z)).im := by
      have h8 : logRatio D (r.inv s) (-(s : ℝ)) (o.f z) = radialCoverLog r.W s (o.f z) := N45_1Fin.logRatio_cover L.gen s hfD
      rw [h8, ← cap_re]
      unfold radialCoverInv
      rw [cap_exp L.val (L.ball3 b1)]
      simp
    have h9 : (logDeriv D (r.inv s) (-(s : ℝ)) (o.f z)).im = (logDeriv D (radialInv r.W s) (-(s : ℝ)) (o.f z)).im := rfl
    show (refWord p I).strength p.q * refArg I (-Complex.I * ζ) - chi p.q * refTurn I (-Complex.I * ζ) + π * chi p.q / 2 =
      ((refWord p I).strength p.q * (logRatio D (r.inv s) (-(s : ℝ)) (o.f z)).im -
        chi p.q * (logDeriv D (r.inv s) (-(s : ℝ)) (o.f z)).im + 0 * (logRatio D (r.inv s) (-(s : ℝ)) (o.f z)).re +
        (o.correction p.q 0 z - o.calibration p.q 0 (refC p))) + -chi p.q * -A z
    rw [hcal, h5, h7, h9]
    unfold Opening.correction
    rw [hs]
    linear_combination (-chi p.q) * h6

end IGBlueprint.Lib.N79_1Fed.Cha
