import IGBlueprint.Lib.N31_1FinN1Turn

/-!
# Node 31.1, piece N1: the turned field near the seed

`turn_ac`: the half-plane field with a constant mean, read through a small rotation about `i` in a half-disc, is
absolutely continuous with respect to the same field, because the rotation keeps the boundary value near `0`.
`ac_turn`: the converse for the half-disc of radius 2, from `turn_ac` for the inverse rotation.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N31_1FinN1

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_1Q3 (points_hCap)

variable {s : ℝ}

theorem cap_le (r : ℝ) : hCap r ≤ hWin := fun v hv => (points_hCap r ▸ hv : v ∈ halfDisk r).1

theorem rot_bank (hs : |s| ≤ 1 / 8) : bankChart (points hWin) 4 (rot s) := by
  refine ⟨by norm_num, rot_diff hs le_rfl, rot_inj hs le_rfl, fun z hz => rot_H hs (halfDisk_norm hz) hz.1,
    fun x hx L hL hLc => ?_⟩
  have hx4 : ‖(x : ℂ)‖ < 4 := by rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_lt.2 hx
  have h1 : rot s (x : ℂ) ∉ L := fun h => by
    have h2 : (0 : ℝ) < (rot s (x : ℂ)).im := hL h
    rw [rot_real, Complex.ofReal_im] at h2
    exact lt_irrefl _ h2
  exact ((rot_deriv (den_ne hs hx4)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
    (hLc.isClosed.isOpen_compl.mem_nhds h1)

/-- **The turned field is absolutely continuous near the base.** -/
theorem turn_ac (hs : |s| ≤ 1 / 8) (c σ : ℝ) {r : ℝ} (h0 : 0 < r) (hr : r < 4) :
    (gffLaw hWin fun _ => c).map (coordField (hCap r) (rot s) (lft s) σ) ≪
      (gffLaw hWin fun _ => c).map (restrictField (hCap r)) := by
  refine N27_1Q3.bank_ac (LQGMetric.zbAdmissible_of_subset_H subset_rfl) (fun _ _ => InnerProductSpace.harmonicAt_const _) (rot_bank hs)
    (lft_lift hs le_rfl) (fun x hx => ?_) h0 hr
  have hx4 : ‖(x : ℂ)‖ < 4 := by rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_lt.2 hx
  have h1 : Tendsto (lft s) (𝓝[halfDisk 4] (x : ℂ)) (𝓝 0) := by
    have := (lft_cont hs hx4).tendsto
    rw [lft_real hs (abs_lt.2 hx)] at this
    exact this.mono_left nhdsWithin_le_nhds
  simpa using (h1.const_mul σ).const_sub c

/-- **The field is absolutely continuous with respect to the turned field.** -/
theorem ac_turn (hs : |s| ≤ 1 / 8) (c σ : ℝ) :
    (gffLaw hWin fun _ => c).map (restrictField (hCap 2)) ≪
      (gffLaw hWin fun _ => c).map (coordField (hCap 2) (rot s) (lft s) σ) := by
  have hs' : |-s| ≤ 1 / 8 := by rwa [abs_neg]
  have p2 := points_hCap 2
  have p3 := points_hCap 3
  have d1 : DifferentiableOn ℂ (rot s) (points (hCap 2)) := p2 ▸ rot_diff hs (by norm_num)
  have i1 : InjOn (rot s) (points (hCap 2)) := p2 ▸ rot_inj hs (by norm_num)
  have l1 : ContinuousOn (lft s) (points (hCap 2)) := p2 ▸ (lft_lift hs (by norm_num)).1
  have d2 : DifferentiableOn ℂ (rot (-s)) (points (hCap 3)) := p3 ▸ rot_diff hs' (by norm_num)
  have i2 : InjOn (rot (-s)) (points (hCap 3)) := p3 ▸ rot_inj hs' (by norm_num)
  have l2 : ContinuousOn (lft (-s)) (points (hCap 3)) := p3 ▸ (lft_lift hs' (by norm_num)).1
  have hn : ∀ z ∈ points (hCap 2), ‖z‖ < 2 := fun z hz => halfDisk_norm (p2 ▸ hz)
  have m1 : MapsTo (rot s) (points (hCap 2)) (points (hCap 3)) := fun z hz => by
    rw [p3]
    exact ⟨rot_H hs ((hn z hz).trans (by norm_num)) (cap_le 2 hz), mem_ball_zero_iff.2 (rot_norm hs (hn z hz))⟩
  have m2 : MapsTo (rot (-s)) (points (hCap 3)) (points hWin) := fun z hz =>
    rot_H hs' ((halfDisk_norm (p3 ▸ hz)).trans (by norm_num)) (cap_le 3 hz)
  have hΨ : Measurable (coordField (hCap 2) (rot s) (lft s) σ : Fld (hCap 3) → Fld (hCap 2)) :=
    N27_1Fin.coord_meas σ d1 i1 m1 l1
  have h1 := (turn_ac hs' c σ (r := 3) (by norm_num) (by norm_num)).map hΨ
  rw [Measure.map_map hΨ (N27_1Fin.coord_meas σ d2 i2 m2 l2),
    Measure.map_map hΨ (N2_3R.measurable_restrictField (cap_le 3))] at h1
  have e1 : (coordField (hCap 2) (rot s) (lft s) σ : Fld (hCap 3) → Fld (hCap 2)) ∘
      (coordField (hCap 3) (rot (-s)) (lft (-s)) σ : Fld hWin → Fld (hCap 3)) = restrictField (hCap 2) := by
    funext h
    refine (N14_1.coordField_comp_on (j := fun z => z) (c := fun _ => 0) σ d2 i2 m2 l2 d1 i1 m1 l1
      (fun z hz => ?_) (fun z hz => ?_) h).trans ?_
    · exact (rot_rot (den_ne hs ((hn z hz).trans (by norm_num)))).2
    · exact lft_rot hs ((hn z hz).trans (by norm_num))
    · rw [← N27_3Fin.pullAdd_self (cap_le 2)]
      exact N14_1.pullAdd_congrOn (fun _ _ => rfl) (fun _ _ => by simp) h
  have e2 : (coordField (hCap 2) (rot s) (lft s) σ : Fld (hCap 3) → Fld (hCap 2)) ∘
      (restrictField (hCap 3) : Fld hWin → Fld (hCap 3)) = coordField (hCap 2) (rot s) (lft s) σ := by
    funext h
    exact N27_1Fin.coord_cut (cap_le 3) σ d1 i1 m1 l1 h
  rwa [e1, e2] at h1

end IGBlueprint.Lib.N31_1FinN1
