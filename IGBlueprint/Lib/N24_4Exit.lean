import IGBlueprint.Lib.N24_4Loss

/-! Time of disconnection under a capacity translation. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace IGBlueprint.Lib.N24_4
open N21_3

theorem outside_view (e : PlaneRay) (d s : ℝ) (z : ℂ) :
    z ∈ (e.viewedAt d).outside s ↔ (Real.exp d : ℂ)*z ∈ e.outside (s+d) := by
  have h : (Real.exp d : ℂ) ≠ 0 := by simp
  unfold PlaneRay.outside
  rw [N24_5Scale.trace_viewedAt, mem_compl_iff, mem_compl_iff,
    Real.exp_neg,Complex.ofReal_inv]
  apply not_congr
  constructor
  · rintro ⟨x,hx,rfl⟩
    rwa [mul_inv_cancel_left₀ h]
  · intro hz
    exact ⟨_,hz,inv_mul_cancel_left₀ h z⟩

variable {e : PlaneRay} (he : e.generated) {s : ℝ} {z : ℂ}
include he

theorem loss_view (d : ℝ) (hz : z ≠ 0) (hx : z ∉ (e.viewedAt d).exterior s) :
    (e.viewedAt d).loss z + d = e.loss ((Real.exp d : ℂ)*z) := by
  let y := (Real.exp d : ℂ)*z
  have hy : y ≠ 0 := mul_ne_zero (by simp) hz
  have h₁ : {t | z ∈ (e.viewedAt d).exterior t}.Nonempty :=
    starts_exterior (N24_5Scale.viewedAt_generated d he) hz
  have h₂ : {t | y ∈ e.exterior t}.Nonempty := starts_exterior he hy
  have b₁ := before_loss hx
  have b₂ := before_loss (mt (exterior_view he d s z).mpr hx)
  apply le_antisymm
  · apply le_sub_iff_add_le.mp
    refine csSup_le h₁ fun t ht => le_sub_iff_add_le.mpr ?_
    exact le_csSup b₂ ((exterior_view he d t z).mp ht)
  · refine csSup_le h₂ fun t ht => sub_le_iff_le_add.mp (le_csSup b₁ ?_)
    apply (exterior_view he d (t-d) z).mpr
    rwa [sub_add_cancel]

theorem exterior_before {t : ℝ} (ht : t < e.loss z) (hz : z ≠ 0) :
    z ∈ e.exterior t := by
  obtain ⟨u,hu,htu⟩ := exists_lt_of_lt_csSup
    (show {u | z ∈ e.exterior u}.Nonempty from starts_exterior he hz) ht
  exact unboundedComp_anti (trace_mono e htu.le) hu

end IGBlueprint.Lib.N24_4
