import IGBlueprint.Lib.N36_3CutRead
import IGBlueprint.Lib.N35_3TurnPath
import IGBlueprint.Lib.N59_2CoverLocalInjection
import IGBlueprint.Lib.N59_2CoverNeighborhood

/-!
# Node 36.3: the map which carries the bare branches to the branches after the cut
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric
open scoped Real NNReal ENNReal Classical

namespace IGBlueprint.Lib.N36_3

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N33_1Fin IGBlueprint.Lib.N35_3
  IGBlueprint.Lib.N21_1Pair

/-- The disk point of a point of the closed half plane, for the target `u`. -/
def backDisk (u : ℂ) (x : Sph) : ℂ := x.elim 1 (fun v => (v - u)/(v - star u))

section Back

variable {u : ℂ} (hu : u ∈ H)
include hu

private theorem sub_star_closed {v : ℂ} (hv : 0 ≤ v.im) : v - star u ≠ 0 := by
  intro h
  have h1 := congrArg Complex.im h
  have h2 : (0 : ℝ) < u.im := hu
  simp at h1
  linarith

theorem backDisk_eq {x : Sph} (hx : x ∈ closure half) :
    backDisk u x = ((Complex.I - u) + toDisk x*(Complex.I + u)) /
      ((Complex.I - star u) + toDisk x*(Complex.I + star u)) := by
  have h2I : (2 : ℂ)*Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  induction x using OnePoint.rec with
  | infty =>
    show (1 : ℂ) = _
    rw [show toDisk (OnePoint.infty : Sph) = 1 from rfl]
    rw [one_mul, one_mul, show (Complex.I - u) + (Complex.I + u) = 2*Complex.I by ring,
      show (Complex.I - star u) + (Complex.I + star u) = 2*Complex.I by ring, div_self h2I]
  | coe v =>
    have hv := im_of_mem_closure_half hx
    have h0 := add_I_ne hv
    have h1 := sub_star_closed hu hv
    show (v - u)/(v - star u) = _
    rw [show toDisk (OnePoint.some v : Sph) = (v - Complex.I)/(v + Complex.I) from rfl]
    have e1 : (Complex.I - u) + (v - Complex.I)/(v + Complex.I)*(Complex.I + u) =
        2*Complex.I*(v - u)/(v + Complex.I) := by
      field_simp
      ring
    have e2 : (Complex.I - star u) + (v - Complex.I)/(v + Complex.I)*(Complex.I + star u) =
        2*Complex.I*(v - star u)/(v + Complex.I) := by
      field_simp
      ring
    rw [e1, e2, div_div_div_cancel_right₀ h0, mul_div_mul_left _ _ h2I]

private theorem back_den {w : ℂ} (hw : ‖w‖ ≤ 1) :
    (Complex.I - star u) + w*(Complex.I + star u) ≠ 0 := by
  intro h
  have h1 : ‖Complex.I - star u‖ ≤ ‖Complex.I + star u‖ := by
    rw [show Complex.I - star u = -(w*(Complex.I + star u)) by linear_combination h, norm_neg,
      norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) hw
  have h2 : (0 : ℝ) < u.im := hu
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply] at h1
  simp at h1
  nlinarith

theorem continuousOn_backDisk : ContinuousOn (backDisk u) (closure half) := by
  have hm : ∀ x ∈ closure half, ‖toDisk x‖ ≤ 1 := fun x hx => by
    simpa using toDisk_mem hx
  have h : ContinuousOn (fun x => ((Complex.I - u) + toDisk x*(Complex.I + u)) /
      ((Complex.I - star u) + toDisk x*(Complex.I + star u))) (closure half) :=
    (continuousOn_const.add (continuousOn_toDisk.mul continuousOn_const)).div
      (continuousOn_const.add (continuousOn_toDisk.mul continuousOn_const))
      fun x hx => back_den hu (hm x hx)
  exact h.congr fun x hx => backDisk_eq hu hx

theorem diskToHalf_backDisk {x : Sph} (hx : x ∈ closure half) :
    diskToHalf u (pt (backDisk u x)) = x := by
  induction x using OnePoint.rec with
  | infty => exact if_pos rfl
  | coe v =>
    have hv := im_of_mem_closure_half hx
    have h1 := sub_star_closed hu hv
    have h2 : (v - u)/(v - star u) ≠ 1 := by
      rw [Ne, div_eq_one_iff_eq h1]
      intro h
      exact sub_star_ne hu (by linear_combination (-1 : ℂ) * h)
    show (if (v - u)/(v - star u) = 1 then pole else
      pt ((u - (v - u)/(v - star u)*star u)/(1 - (v - u)/(v - star u)))) = _
    rw [if_neg h2]
    exact congrArg pt (dh_hd hu h1)

theorem backDisk_diskToHalf {z : ℂ} (hz : ‖z‖ ≤ 1) : backDisk u (diskToHalf u (pt z)) = z := by
  show backDisk u (if z = 1 then pole else pt ((u - z*star u)/(1-z))) = z
  split_ifs with h1
  · exact h1.symm
  · exact hd_dh hu (sub_ne_zero.2 (Ne.symm h1))

theorem norm_backDisk_lt {x : Sph} (hx : x ∈ half) : ‖backDisk u x‖ < 1 := by
  obtain ⟨v, hv, rfl⟩ := hx
  have hv' : 0 < v.im := hv
  have h1 := sub_star_closed hu hv'.le
  show ‖(v - u)/(v - star u)‖ < 1
  rw [norm_div, div_lt_one (norm_pos_iff.2 h1),
    ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
  have h2 : (0 : ℝ) < u.im := hu
  simp
  nlinarith [mul_pos h2 hv']

theorem norm_backDisk_of_boundary {x : Sph} (hx : x ∈ closure half \ half) :
    ‖backDisk u x‖ = 1 := by
  obtain ⟨hx, hn⟩ := hx
  induction x using OnePoint.rec with
  | infty => exact norm_one
  | coe v =>
    have hv := im_of_mem_closure_half hx
    have hv0 : v.im = 0 := le_antisymm (not_lt.1 fun h => hn ⟨v, h, rfl⟩) hv
    have h1 := sub_star_closed hu hv
    have e : v - star u = star (v - u) := by
      rw [star_sub]
      congr 1
      exact (Complex.conj_eq_iff_im.2 hv0).symm
    show ‖(v - u)/(v - star u)‖ = 1
    have h2 : v - u ≠ 0 := fun h => h1 (by rw [e, h, star_zero])
    rw [norm_div, e, norm_star, div_self (norm_ne_zero_iff.2 h2)]

theorem norm_backDisk_le {x : Sph} (hx : x ∈ closure half) : ‖backDisk u x‖ ≤ 1 := by
  by_cases h : x ∈ half
  · exact (norm_backDisk_lt hu h).le
  · exact (norm_backDisk_of_boundary hu ⟨hx, h⟩).le

end Back

/-- A generated radial map takes no circle point to the image of an interior point. -/
theorem radialInv_circle_ne {W : Angle} {t : ℝ≥0} (hg : diskGenerated W t) {v w : ℂ}
    (hv : ‖v‖ = 1) (hw : w ∈ D) : radialInv W t v ≠ radialInv W t w := by
  intro h
  have hinj : InjOn (radialInv W t) D := hg.2.2.1.injOn
  have han : AnalyticOnNhd ℂ (radialInv W t) D := hg.2.1.analyticOnNhd isOpen_ball
  have hopen : ∀ s ⊆ D, IsOpen s → IsOpen (radialInv W t '' s) := by
    rcases han.is_constant_or_isOpen (convex_ball (0 : ℂ) 1).isPreconnected with ⟨c, hc⟩ | h
    · have h0 : (0 : ℂ) ∈ D := mem_ball_self one_pos
      have h1 : (1/2 : ℂ) ∈ D := by
        rw [D, mem_ball_zero_iff]
        norm_num
      have := hinj h0 h1 ((hc _ h0).trans (hc _ h1).symm)
      norm_num at this
    · exact h
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.1 hw
  set ε := (1 - ‖w‖)/2 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  have hsub : ball w ε ⊆ D := by
    intro y hy
    rw [D, mem_ball_zero_iff]
    rw [mem_ball, dist_eq_norm] at hy
    have h1 := norm_le_norm_add_norm_sub' y w
    rw [hε] at hy
    linarith
  have hnb : radialInv W t '' ball w ε ∈ 𝓝 (radialInv W t v) := by
    rw [h]
    exact (hopen _ hsub isOpen_ball).mem_nhds (mem_image_of_mem _ (mem_ball_self hε0))
  have hvcl : v ∈ closure D := by
    rw [D, closure_ball (0 : ℂ) one_ne_zero, mem_closedBall_zero_iff]
    exact hv.le
  have : (𝓝[D] v).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hvcl
  have ht : Tendsto (radialInv W t) (𝓝[D] v) (𝓝 (radialInv W t v)) :=
    (hg.1 v hvcl).mono_left (nhdsWithin_mono _ subset_closure)
  have hfar : (closedBall w ε)ᶜ ∈ 𝓝 v := by
    refine isClosed_closedBall.isOpen_compl.mem_nhds fun hmem => ?_
    rw [mem_closedBall, dist_eq_norm] at hmem
    have h1 := norm_le_norm_add_norm_sub' v w
    rw [hv] at h1
    rw [hε] at hmem
    linarith
  obtain ⟨y, ⟨hy1, hy2⟩, hy3⟩ := ((ht.eventually_mem hnb).and
    (mem_nhdsWithin_of_mem_nhds hfar) |>.and self_mem_nhdsWithin).exists
  obtain ⟨y', hy', e⟩ := hy1
  have := hinj (hsub hy') hy3 e
  exact hy2 (this ▸ ball_subset_closedBall hy')

theorem radialInv_congr {W W' : Angle} {t : ℝ≥0} (h : ∀ s ≤ t, W s = W' s) :
    radialInv W t = radialInv W' t := by
  have hs : ∀ z, DiskSol W t z = DiskSol W' t z := by
    intro z
    funext y
    unfold DiskSol
    refine propext (and_congr_right fun _ => and_congr_right fun _ => ?_)
    refine forall₂_congr fun u hu => ?_
    have e : W u.toNNReal = W' u.toNNReal := h _ (Real.toNNReal_le_iff_le_coe.2 hu.2)
    rw [e]
  have hd : radialDomain W t = radialDomain W' t := by
    unfold radialDomain
    simp only [hs]
  have hm : radialMap W t = radialMap W' t := by
    funext z
    unfold radialMap
    rw [hs]
  funext v
  unfold radialInv
  rw [hd, hm]

/-- The map read from a record at the cut. -/
def cutMap (b : ℝ) (u0 : ℂ) (e : ℝ≥0 × ((ℝ≥0 → ℝ) × (ℕ → ℝ≥0 → ℝ) × ℝ≥0∞) × CircleWord)
    (x : Sph) : Sph :=
  diskToHalf u0 (pt (radialInv e.2.1.1 e.1 (cis (e.2.1.1 e.1 - b) * backDisk (cis (b/2)) x)))

theorem cutMap_record (b : ℝ) (u0 : ℂ) (a : CircleWord) (j : ℕ) (x : DiskPair) :
    cutMap b u0 (cutRecord a j b x) = fun y => diskToHalf u0 (pt (radialInv x.1.W
      (hitTime j b x.1) (cis (x.1.W (hitTime j b x.1) - b) * backDisk (cis (b/2)) y))) := by
  funext y
  unfold cutMap cutRecord Radial.record
  dsimp only [Radial.past]
  have e : ∀ s ≤ hitTime j b x.1, x.1.W (min (hitTime j b x.1) s) = x.1.W s := fun s hs => by
    rw [min_eq_right hs]
  rw [radialInv_congr e, min_self]

/-- The properties of the map at a cut of a generated branch. -/
theorem cutMap_props {u0 u : ℂ} (hu0 : u0 ∈ H) (hu : u ∈ H) {W : Angle} {t : ℝ≥0}
    (hg : diskGenerated W t) (c : ℝ) :
    let Φ := fun x => diskToHalf u0 (pt (radialInv W t (cis c * backDisk u x)))
    ContinuousOn Φ (closure half) ∧ MapsTo Φ (closure half) (closure half) ∧ InjOn Φ half ∧
      ∀ x ∈ closure half \ half, Φ x ∉ Φ '' half := by
  intro Φ
  have hhalf : half ⊆ closure half := subset_closure
  have hn : ∀ y : ℂ, ‖cis c * y‖ = ‖y‖ := fun y => by rw [norm_mul, norm_cis, one_mul]
  have hclD : ∀ y : ℂ, ‖y‖ ≤ 1 → y ∈ closure D := fun y hy => by
    rw [D, closure_ball (0 : ℂ) one_ne_zero, mem_closedBall_zero_iff]
    exact hy
  have hD : ∀ x ∈ half, cis c * backDisk u x ∈ D := fun x hx => by
    rw [D, mem_ball_zero_iff, hn]
    exact norm_backDisk_lt hu hx
  have hrot : MapsTo (fun x => cis c * backDisk u x) (closure half) (closure D) := fun x hx =>
    hclD _ (by rw [hn]; exact norm_backDisk_le hu hx)
  have hmaps : MapsTo (radialInv W t) (closure D) (closure D) := by
    have h1 : MapsTo (radialInv W t) D D := by
      intro y hy
      have h2 : radialInv W t y ∈ radialDomain W t := hg.2.2.1.mapsTo hy
      obtain ⟨z, hz0, hzD, -⟩ := h2
      rw [← hz0]
      exact hzD ⟨le_rfl, t.coe_nonneg⟩
    exact fun y hy => h1.closure_of_continuousOn hg.1 hy
  have hrad : ∀ x ∈ half, ∀ y ∈ half, radialInv W t (cis c * backDisk u x) =
      radialInv W t (cis c * backDisk u y) → x = y := by
    intro x hx y hy h
    have h1 := hg.2.2.1.injOn (hD x hx) (hD y hy) h
    have h2 : backDisk u x = backDisk u y := by
      have h3 := congrArg (fun z => cis (-c) * z) h1
      have h4 : ∀ z, cis (-c) * (cis c * z) = z := fun z => by
        have h5 := cis_mul_neg (-c) z
        rwa [neg_neg] at h5
      simpa only [h4] using h3
    rw [← diskToHalf_backDisk hu (hhalf hx), ← diskToHalf_backDisk hu (hhalf hy), h2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : ContinuousOn (fun x => radialInv W t (cis c * backDisk u x)) (closure half) :=
      hg.1.comp (continuousOn_const.mul (continuousOn_backDisk hu)) hrot
    exact ((N59_2.diskToHalf_continuous hu0).comp OnePoint.continuous_coe).comp_continuousOn h1
  · intro x hx
    have h1 := hmaps (hrot hx)
    rw [D, closure_ball (0 : ℂ) one_ne_zero, mem_closedBall_zero_iff] at h1
    exact diskToHalf_mem hu0 h1
  · intro x hx y hy h
    exact hrad x hx y hy (OnePoint.coe_injective (N59_2.diskToHalf_injective hu0 h))
  · rintro x hx ⟨y, hy, h⟩
    have h1 := OnePoint.coe_injective (N59_2.diskToHalf_injective hu0 h)
    refine radialInv_circle_ne hg ?_ (hD y hy) h1.symm
    rw [hn]
    exact norm_backDisk_of_boundary hu hx

end IGBlueprint.Lib.N36_3
