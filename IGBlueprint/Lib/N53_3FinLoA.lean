import IGBlueprint.Lib.N53_2Fin
import IGBlueprint.Lib.N29_8FinPos
import InteractingSLE.Spec.Sec7.R5LfReflect

/-!
# Node 53.3: the fresh flank does not run along a wall

`flank_free`: between two points of the fresh flank there is a point which is not on the real line. `off_wall`: such a point is not on the walls.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N53_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N53_2Fin (CCut Cell Contacts Raw Flank Fl lo up hyd_cl exch_H)
open IGBlueprint.Lib.N48_2Fin (Fc Fc_eq Ex)
open IGBlueprint.Lib.N29_5Fin (pk pk_injective)
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)

theorem Fc_nonneg {A : Curve} {W : ℝ} (C : CCut A W) (y : ℝ) : 0 ≤ (Fc A y).im := by
  have := N29_3R.neBot y
  refine ge_of_tendsto ((Complex.continuous_im.tendsto _).comp (C.cut.lim y)) ?_
  filter_upwards [self_mem_nhdsWithin] with z hz using le_of_lt (N48_2Fin.Fc_mem C.cut hz)

/-- **The flank leaves the real line.** -/
theorem flank_free {A : Curve} {W : ℝ} (C : CCut A W) {α β : ℝ} (hαβ : α < β) (hl : A.endImage .left ≤ α) (hr : β ≤ A.endImage .right) :
    ∃ t ∈ Ioo α β, Fc A t ∈ H := by
  by_contra hn
  push Not at hn
  have hv := C.cut.valid
  set x := (α + β) / 2 with hx
  set r := (β - α) / 2 with hrr
  have hr0 : 0 < r := by rw [hrr]; linarith
  have hreal : ∀ z ∈ ball (x : ℂ) r, z.im = 0 → (Fc A z).im = 0 := fun z hz h0 => by
    have hz' : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl (by simpa using h0)
    rw [hz'] at hz ⊢
    rw [mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt] at hz
    have h1 := hn z.re ⟨by rw [hx, hrr] at hz; linarith [hz.1], by rw [hx, hrr] at hz; linarith [hz.2]⟩
    exact le_antisymm (not_lt.1 h1) (Fc_nonneg C _)
  have hc : ContinuousOn (Fc A) {z : ℂ | 0 ≤ z.im} := by rw [Fc_eq]; exact (N29_8Fin.Fi_nearId hv 1).cont
  have hF := C.cut.conf
  obtain ⟨ρ, hρ, hsub⟩ := InteractingSLE.Sec7.R5Lift.exists_halfBall_subset_image_of_reflect hr0 (hF.1.mono inter_subset_left) (hc.mono inter_subset_left) hreal
    (fun z hz => N48_2Fin.Fc_mem C.cut hz.1) (hF.2.injOn.mono inter_subset_left)
  have hmid : pt (Fc A x) ∈ A.trace := C.mid x ⟨by rw [hx]; linarith, by rw [hx]; linarith⟩
  obtain ⟨τ, hτ, e⟩ := hmid
  have hO : IsOpen (pt '' ball (Fc A x) ρ) := OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball
  have h1 : ∀ᶠ t in 𝓝 τ, A.run t ∈ pt '' ball (Fc A x) ρ :=
    (N17_2Window.continuous_run A).continuousAt.preimage_mem_nhds (hO.mem_nhds ⟨_, mem_ball_self hρ, e.symm⟩)
  obtain ⟨t, ht1, ht2, ht3⟩ := mem_closure_iff_nhds.1 (C.cut.dns hτ) _ h1
  obtain ⟨w, hw, e1⟩ := ht1
  obtain ⟨w', hw', e2⟩ := ht3
  have e3 : w = w' := OnePoint.coe_injective (e1.trans e2.symm)
  obtain ⟨y, hy, e4⟩ := hsub ⟨e3 ▸ hw', hw⟩
  have h2 : w ∈ Ex A := e4 ▸ hF.2.mapsTo hy.1
  rw [C.cut.ex] at h2
  exact N29_8Fin.exterior_track h2 (C.cut.mem_track.2 ⟨t, ht2, e1.symm⟩)

variable {c : ThinCut} {G : HGraph} {U : Window} {T : Set ℂ} {l h : ℝ}

/-- **A point off the real line is not on the walls.** -/
theorem off_wall (C : Cell c U T l h) (hv : N53_1Fin.valid G c) {t : ℝ} (ht : Fc c.cut t ∈ H) :
    Fl c.l c.cut t ∈ upSet (lo c) ∩ downSet (up c) := by
  obtain ⟨h1, -⟩ := hv
  have hl := h1.1
  obtain ⟨h2, h3⟩ := exch_H ht
  obtain ⟨w, hw, e⟩ := hl.1.2.1 (show pt (-(Fc c.cut t)⁻¹) ∈ half from ⟨_, h3, rfl⟩)
  have h4 := C.log t (by simp)
  rw [C.cut.chart t (by simp)] at h4
  have h5 : c.C (pt (Fc c.cut t)) = packed w := by
    show c.l.chart (exchange (pt (Fc c.cut t))) = _
    rw [h2]; exact e.symm
  rw [h5, N29_5Fin.packed_eq] at h4
  rw [← pk_injective (OnePoint.coe_injective h4)]
  obtain ⟨z₀, -, h6⟩ := hl.2.1
  exact (h6 ▸ connectedComponentIn_subset _ _ : points c.l.dom ⊆ upSet (lo c) ∩ downSet (up c)) hw

end IGBlueprint.Lib.N53_3Fin
