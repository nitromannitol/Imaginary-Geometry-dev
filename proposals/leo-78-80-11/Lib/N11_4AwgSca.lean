import IGBlueprint.Lib.N11_4AvgUni

/-!
# Node 11.4, the arrival gates: a pair of sets about a mark, brought to the scale `1`

`scale`: as in `N11_4Avg.scaled₂`, for any two sets `T` (with `0` and `∞`) and `W` (of the size `l` about `β`) at a relative distance `κ`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric

namespace IGBlueprint.Lib.N11_4Awg

open IGBlueprint.Lib.N11_4
open IGBlueprint.Lib.N11_4Rga (Apart Serves lsph im_cl mem_cl)
open IGBlueprint.Lib.N11_4Avg (aff)

theorem scale {T W : Set Sph} (hT : IsPreconnected T) (hTp : pole ∈ T) (hT0 : pt 0 ∈ T) (hTh : T ⊆ closure half)
    (hW : IsPreconnected W) (hWh : W ⊆ closure half) (hWp : pole ∉ W) {β l κ : ℝ} (hl : 0 < l) (hβ : pt (β : ℂ) ∈ W)
    (hsize : ∀ w : ℂ, pt w ∈ W → ‖w - β‖ ≤ l) (hdist : ∀ v w : ℂ, pt v ∈ W → pt w ∈ T → κ * l ≤ ‖v - w‖) :
    ∃ (T' : Set ℂ) (W' : Set Sph), Apart κ T' W' ∧ ∀ (L : ℂ → ℂ) (R : ℝ), Serves L R T' W' →
      Disjoint T (lsph (aff β l L) '' ball 0 1) ∧ ∀ p ∈ W, ∃ w ∈ N11_4Avg.hd R, lsph (aff β l L) w = p := by
  have hWr : W ⊆ range (fun w : ℂ => (w : Sph)) := fun p hp => by
    induction p using OnePoint.rec with
    | infty => exact absurd hp hWp
    | coe w => exact ⟨w, rfl⟩
  have hWpre : IsPreconnected (pt ⁻¹' W) := hW.preimage_of_isOpenMap OnePoint.coe_injective OnePoint.isOpenMap_coe hWr
  have hlc : (l : ℂ) ≠ 0 := ofReal_ne_zero.2 hl.ne'
  set h : Sph ≃ₜ Sph := (dilationHomeo hl.ne').trans (SphereRiemann.shiftH (β : ℂ)) with hh
  have hback : ∀ v : ℂ, (l : ℂ) * ((l : ℂ)⁻¹ * (v - β)) + β = v := fun v => by rw [mul_inv_cancel_left₀ hlc, sub_add_cancel]
  have him : ∀ v : ℂ, ((l : ℂ) * v + β).im = l * v.im := fun v => by rw [add_im, ofReal_im, add_zero, im_ofReal_mul]
  refine ⟨{v | pt (l * v + β) ∈ W}, h ⁻¹' T, ?_, fun L R hs => ⟨?_, fun p hp => ?_⟩⟩
  · refine ⟨?_, ?_, fun v hv => ?_, fun v hv => ?_, h.isPreconnected_preimage.2 hT, hTp, fun p hp => ?_, ⟨(l : ℂ)⁻¹ * (0 - β), ?_⟩,
      fun v hv w hw => ?_⟩
    · have e : {v : ℂ | pt (l * v + β) ∈ W} = (fun w : ℂ => (l : ℂ)⁻¹ * (w - β)) '' (pt ⁻¹' W) := by
        ext v
        constructor
        · exact fun hv => ⟨l * v + β, hv, by show (l : ℂ)⁻¹ * (l * v + β - β) = v; rw [add_sub_cancel_right, inv_mul_cancel_left₀ hlc]⟩
        · rintro ⟨w, hw, rfl⟩
          show pt (l * ((l : ℂ)⁻¹ * (w - β)) + β) ∈ W
          rw [hback]; exact hw
      rw [e]
      exact hWpre.image _ (by fun_prop)
    · show pt ((l : ℂ) * 0 + β) ∈ W
      rw [mul_zero, zero_add]; exact hβ
    · have h3 := im_cl (hWh hv)
      rw [him] at h3
      exact nonneg_of_mul_nonneg_right h3 hl
    · have h3 : ‖(l : ℂ) * v + β - β‖ ≤ l := hsize _ hv
      rw [add_sub_cancel_right, norm_mul, norm_real, Real.norm_of_nonneg hl.le] at h3
      exact le_of_mul_le_mul_left (by rwa [mul_one]) hl
    · have h3 := hTh hp
      induction p using OnePoint.rec with
      | infty => exact N17_2Chart.pole_mem
      | coe v =>
        have h4 := im_cl (z := l * v + β) h3
        rw [him] at h4
        exact mem_cl (nonneg_of_mul_nonneg_right h4 hl)
    · show pt ((l : ℂ) * ((l : ℂ)⁻¹ * (0 - β)) + β) ∈ T
      rw [hback]; exact hT0
    · have h3 : κ * l ≤ ‖((l : ℂ) * v + β) - ((l : ℂ) * w + β)‖ := hdist _ _ hv hw
      rw [add_sub_add_right_eq_sub, ← mul_sub, norm_mul, norm_real, Real.norm_of_nonneg hl.le, mul_comm κ] at h3
      exact le_of_mul_le_mul_left h3 hl
  · refine disjoint_left.2 ?_
    rintro _ hp ⟨w, hw, rfl⟩
    refine disjoint_left.1 hs.off (show lsph L w ∈ h ⁻¹' T from ?_) ⟨w, hw, rfl⟩
    show pt ((l : ℂ) * L w + β) ∈ T
    rw [add_comm]; exact hp
  · obtain ⟨v, rfl⟩ := hWr hp
    obtain ⟨w, w1, w2, w3⟩ := hs.hold ((l : ℂ)⁻¹ * (v - β)) (by
      show pt ((l : ℂ) * ((l : ℂ)⁻¹ * (v - β)) + β) ∈ W
      rw [hback]; exact hp)
    refine ⟨w, ⟨w1, w2⟩, ?_⟩
    show pt ((β : ℂ) + (l : ℂ) * L w) = pt v
    rw [w3, add_comm, hback]

/-- The farthest point of a compact set from a point. -/
theorem farthest {W : Set Sph} (hW : IsClosed W) (hWp : pole ∉ W) {β : ℂ} (hβ : pt β ∈ W) {v : ℂ} (hv : pt v ∈ W) (hne : v ≠ β) :
    ∃ m : ℂ, pt m ∈ W ∧ 0 < ‖m - β‖ ∧ ∀ w : ℂ, pt w ∈ W → ‖w - β‖ ≤ ‖m - β‖ := by
  have hWr : W ⊆ range (fun w : ℂ => (w : Sph)) := fun p hp => by
    induction p using OnePoint.rec with
    | infty => exact absurd hp hWp
    | coe w => exact ⟨w, rfl⟩
  have hWC : IsCompact (pt ⁻¹' W) := (OnePoint.isOpenEmbedding_coe.isEmbedding.isCompact_preimage_iff hWr).2 hW.isCompact
  obtain ⟨m, hm, hmax⟩ := hWC.exists_isMaxOn ⟨_, hβ⟩ (f := fun v : ℂ => ‖v - β‖) (by fun_prop)
  exact ⟨m, hm, (norm_pos_iff.2 (sub_ne_zero.2 hne)).trans_le (hmax hv), fun w hw => hmax hw⟩

end IGBlueprint.Lib.N11_4Awg
