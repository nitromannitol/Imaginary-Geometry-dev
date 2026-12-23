import IGBlueprint.Lib.N79_1PosShoWrd
import IGBlueprint.Lib.N79_1PosStaFld

/-!
# Step 1a of 79.1, `ShortStep`: the field of the band in the half disc around `y`

`root_field`: read in the common coordinate, the field of the band is the local field of the launch from `x₀`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N79_1PosSho

open IGBlueprint IGBlueprint.AnnularCut
open IGBlueprint.Lib.N6_3Nest (semiNest)
open IGBlueprint.Lib.N79_1PosSta
open IGBlueprint.Lib.N79_1Pos (turn bandWin mark goal)

theorem inv_seen {f : SphereMap} {B : Set ℂ} {x y' : Sph} (h : ChordChart f (pt '' B) x y') (x₀ : ℝ) {w : ℂ} (hw : w ∈ B) :
    inv f w = inv (seen f x₀) w + x₀ := by
  obtain ⟨h1, h2⟩ := inv_spec (chord_move h x₀) hw
  obtain ⟨h3, h4⟩ := inv_spec h hw
  refine chart_inj h h3 ?_ (h4.trans h2.symm)
  show 0 < (inv (seen f x₀) w + (x₀ : ℂ)).im
  rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact h1

variable {I : AnnularCut} {p : PairParameters} {m : Bool → ℝ} {η : ℝ} {j : Bool} {T : N79_1Pos.Tube} {r y x₀ : ℝ} {G : ℂ → ℂ} {α : ℂ → ℝ}

theorem chart_at (hT : T.fits p I m η j) : ChordChart T.chart (pt '' N79_1Pos.band I m j (2 * η)) (pt (mark I j * Complex.I))
    (pt ((I.modulus : ℂ) + goal I m j * Complex.I)) := by
  have hc := hT.1
  have hst : I.start j = pt (mark I j * Complex.I) := by cases j <;> rfl
  rwa [hst] at hc

theorem root_field (hT : T.fits p I m η j) (hI : 0 < I.modulus) (hη : 0 < η) (hr : 0 < r) (hx : T.chart (realPt x₀) = pt (y * Complex.I))
    (hy : |y - mark I j| < 2 * η * I.modulus) (hG : Flat (seen T.chart x₀) r y G)
    (hin : ∀ z ∈ halfDisk 4, spin r y z ∈ N79_1Pos.band I m j (3 / 2 * η))
    (hα : Lift (ball 0 4) G α) (hα0 : α 0 = 0) (w : Word) (h : HField) :
    bandTo p r y (T.read p (bandWin I m η j) h) = (flatB w G α).localField (semiNest 1) p.q (N79Transfer.shift p.q x₀ 0 h) := by
  have hsub : N79_1Pos.band I m j (3 / 2 * η) ⊆ N79_1Pos.band I m j (2 * η) := N79_1PosSta.band_mono (by linarith) hI
  have h24 : halfDisk 2 ⊆ halfDisk 4 := fun z hz => ⟨hz.1, ball_subset_ball (by norm_num) hz.2⟩
  have hc := chart_at hT
  have hc' := chord_move hc x₀
  rw [hx] at hc'
  have harg := hG.argument hc' hr (fun z hz => hsub (hin z hz)) (lift_move hT.2.1 x₀) (lim_move (arg_left hI hη hT hx hy)) hα hα0
  have hmaps : MapsTo (inv T.chart) (N79_1Pos.band I m j (3 / 2 * η)) H := fun w hw => (inv_spec hc (hsub hw)).1
  have hGH : MapsTo G (points Dw) (points hWin) := by
    rw [middle_points]; exact fun z hz => hG.maps (h24 hz)
  have hGd : DifferentiableOn ℂ G (points Dw) := by
    rw [middle_points]; exact hG.diff.mono fun z hz => (h24 hz).2
  have hGi : InjOn G (points Dw) := by
    rw [middle_points]; exact hG.inj.mono fun z hz => (h24 hz).2
  have hαc : ContinuousOn (fun z => -chi p.q * α z) (points Dw) := by
    rw [middle_points]; exact continuousOn_const.mul (hα.1.mono fun z hz => (h24 hz).2)
  show pullAdd Dw (spin r y) (fun _ => π * chi p.q / 2) (pullAdd (bandWin I m η j) (inv T.chart) (fun w => chi p.q * T.arg (inv T.chart w)) h) =
    pullAdd Dw G (fun z => -chi p.q * α z) (pullAdd hWin (fun z => z + (x₀ : ℂ)) (fun _ => 0 * chi p.q) h)
  rw [N4_6FieldCompose.pullAdd_comp (U := hWin) (f := inv T.chart)
    (by rw [points_band]; exact (inv_diff hc).mono hsub) (by rw [points_band]; exact (inv_inj hc).mono hsub)
    (by rw [points_band]; exact hmaps)
    (by rw [points_band]; exact continuousOn_const.mul (hT.2.1.1.comp ((inv_diff hc).continuousOn.mono hsub) hmaps))
    (spin_diff _ _).differentiableOn (spin_inj hr.ne' _).injOn (by rw [points_band, middle_points]; exact fun z hz => hin z (h24 hz)) continuousOn_const,
    N4_6FieldCompose.pullAdd_comp (f := fun z => z + (x₀ : ℂ)) (g := G) (differentiable_id.add_const _).differentiableOn (add_left_injective _).injOn
      (N79Transfer.mapsTo_shift _) continuousOn_const hGd hGi hGH hαc]
  have key : ∀ z ∈ points Dw, inv T.chart (spin r y z) = G z + x₀ := fun z hz => by
    rw [middle_points] at hz
    rw [hG.eq z (h24 hz)]; exact inv_seen hc x₀ (hsub (hin z (h24 hz)))
  refine pull_congr (fun z hz => key z hz) (fun z hz => ?_) h
  have e := harg z (h24 (by rwa [middle_points] at hz))
  show chi p.q * T.arg (inv T.chart (spin r y z)) + π * chi p.q / 2 = 0 * chi p.q + -chi p.q * α z
  rw [key z hz]
  have e' : T.arg (G z + x₀) = -(π / 2) - α z := by linarith
  rw [e']; ring

end IGBlueprint.Lib.N79_1PosSho
