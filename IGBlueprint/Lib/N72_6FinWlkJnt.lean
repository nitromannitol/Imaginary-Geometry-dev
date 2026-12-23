import IGBlueprint.Lib.N66_1FinRFarL
import IGBlueprint.Lib.N66_1FinRFarC
import IGBlueprint.Lib.N66_1FinRInf
import IGBlueprint.Lib.N5_3LiftBase

/-!
# Node 72.6, `WalkStep`: the joint lift of the increments of a tip chart

`joint`: the argument of `(F w - F z)/(w - z)` for `z` in the closed half-plane and `w` in the open one, with the given argument of the derivative on the diagonal.
`joint_far`: for `z = 0` and `w → ∞` it is `arg F w - arg w`: no extra turn.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N72_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_4Fin (Plate FarTame)
open IGBlueprint.Lib.N4_2 (dd)
open IGBlueprint.Lib.N66_1Fin (Far farH far_plate far_lift slit_near)
open QuantumZipper (Hbar)

variable {F : ℂ → ℂ} {θ : ℂ → ℝ}

theorem dd_ne {g : ℂ → ℂ} {z w : ℂ} (h : z ≠ w) : dd g z w = (g w - g z) / (w - z) := by
  unfold dd
  rw [ite_eq_right h, ← neg_sub (g w), ← neg_sub w, neg_div_neg_eq]

theorem dd_same (g : ℂ → ℂ) (z : ℂ) : dd g z z = deriv g z := by unfold dd; exact ite_eq_left rfl

theorem dd_mul {g : ℂ → ℂ} {z w : ℂ} (h : z ≠ w) : (w - z) * dd g z w = g w - g z := by
  rw [dd_ne h, mul_div_cancel₀ _ (sub_ne_zero.2 h.symm)]

theorem up_sub {z : ℂ} (h : z ∈ H) : z ∈ Hbar := le_of_lt (show 0 < z.im from h)

/-- **A boundary value of the chart is no inner value.** -/
theorem plate_ne (h : Plate F θ) {z w : ℂ} (hz : z ∈ Hbar) (hw : w ∈ H) (hzw : z ≠ w) : F z ≠ F w := fun e => by
  obtain ⟨A, B, hA, hB, hzA, hwB, hAB⟩ := t2_separation hzw
  have hO : IsOpen (F '' (B ∩ H)) := N24_3Fin.isOpen_image (hB.inter N59_2Fin.isOpen_uh) (h.hol.mono inter_subset_right) (h.inj.mono inter_subset_right)
  have h1 : F ⁻¹' (F '' (B ∩ H)) ∈ 𝓝[H] z := (h.cont z hz).mono (fun _ => up_sub) (hO.mem_nhds (e ▸ ⟨w, ⟨hwB, hw⟩, rfl⟩))
  have hn : (𝓝[H] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by
    have : z ∈ closure QuantumZipper.H := by rw [N27_4Fin.closure_upper]; exact hz
    exact this)
  obtain ⟨y, ⟨h2, h3⟩, h4⟩ := hn.nonempty_of_mem (inter_mem (inter_mem h1 (mem_nhdsWithin_of_mem_nhds (hA.mem_nhds hzA))) self_mem_nhdsWithin)
  obtain ⟨y', ⟨h5, h6⟩, h7⟩ := h2
  have h8 : y' = y := h.inj h6 h4 h7
  exact Set.disjoint_left.1 hAB h3 (h8 ▸ h5)

theorem dd_nz (h : Plate F θ) {z w : ℂ} (hz : z ∈ Hbar) (hw : w ∈ H) : dd F z w ≠ 0 := by
  by_cases e : z = w
  · rw [e, dd_same]; exact (h.lift.2 w hw).1
  · rw [dd_ne e]; exact div_ne_zero (sub_ne_zero.2 (plate_ne h hz hw e).symm) (sub_ne_zero.2 (Ne.symm e))

theorem dd_cont (h : Plate F θ) : ContinuousOn (fun p : ℂ × ℂ => dd F p.1 p.2) (Hbar ×ˢ H) := fun p hp => by
  by_cases he : p.1 = p.2
  · have hm : p ∈ H ×ˢ H := ⟨he ▸ hp.2, hp.2⟩
    exact ((N4_2.continuousOn_dd N59_2Fin.isOpen_uh h.hol).continuousAt ((N59_2Fin.isOpen_uh.prod N59_2Fin.isOpen_uh).mem_nhds hm)).continuousWithinAt
  have c1 : ContinuousOn (fun z : ℂ × ℂ => F z.1) (Hbar ×ˢ H) := h.cont.comp continuousOn_fst fun _ h => h.1
  have c2 : ContinuousOn (fun z : ℂ × ℂ => F z.2) (Hbar ×ˢ H) := h.cont.comp continuousOn_snd fun _ h => up_sub h.2
  refine (((c2 p hp).sub (c1 p hp)).div (continuousWithinAt_snd.sub continuousWithinAt_fst) (sub_ne_zero.2 (Ne.symm he))).congr_of_eventuallyEq_of_mem ?_ hp
  filter_upwards [mem_nhdsWithin_of_mem_nhds ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds he)] with z hz using dd_ne hz

theorem conv_H : Convex ℝ H := convex_halfSpace_im_gt 0
theorem conv_Hbar : Convex ℝ Hbar := convex_halfSpace_im_ge 0

/-- **The joint lift of the increments.** -/
theorem joint (h : Plate F θ) : ∃ J : ℂ → ℂ → ℝ, ContinuousOn (Function.uncurry J) (Hbar ×ˢ H) ∧ (∀ z ∈ Hbar, ∀ w ∈ H, ArgOf (J z w) (dd F z w)) ∧
    ∀ w ∈ H, J w w = θ w := by
  have hI : Complex.I ∈ H := by show (0 : ℝ) < Complex.I.im; simp
  obtain ⟨a, a1, a2, a3⟩ := N5_3LiftBase.exists_arg_lift_convex (conv_Hbar.prod conv_H) (dd_cont h) (fun p hp => dd_nz h hp.1 hp.2)
    (z₀ := (Complex.I, Complex.I)) ⟨up_sub hI, hI⟩ (a₀ := θ Complex.I) (by dsimp only; rw [dd_same]; exact h.lift.2 _ hI)
  refine ⟨fun z w => a (z, w), a1, fun z hz w hw => a3 (z, w) ⟨hz, hw⟩, fun w hw => ?_⟩
  exact N5_3LiftBase.arg_lifts_eqOn (D := H) conv_H.isPreconnected (f := deriv F) (a := fun w => a (w, w)) (b := θ)
    (a1.comp (f := fun w : ℂ => (w, w)) (by fun_prop) fun w hw => ⟨up_sub hw, hw⟩) h.lift.1
    (fun z hz => by have := a3 (z, z) ⟨up_sub hz, hz⟩; dsimp only at this; rwa [dd_same] at this) h.lift.2 hI a2 hw

variable {J : ℂ → ℂ → ℝ}

/-- The joint lift is a lift of the increments on the open half-plane. -/
theorem joint_pair (j1 : ContinuousOn (Function.uncurry J) (Hbar ×ˢ H)) (j2 : ∀ z ∈ Hbar, ∀ w ∈ H, ArgOf (J z w) (dd F z w))
    (j3 : ∀ w ∈ H, J w w = θ w) : PairLift H F J ∧ ∀ z ∈ H, Tendsto (J z) (𝓝[≠] z) (𝓝 (θ z)) := by
  have hI : Complex.I ∈ H := by show (0 : ℝ) < Complex.I.im; simp
  have hs : H ×ˢ H ⊆ Hbar ×ˢ H := prod_mono_left fun _ => up_sub
  have hsw : ∀ p ∈ H ×ˢ H, J p.1 p.2 = J p.2 p.1 := fun p hp =>
    N5_3LiftBase.arg_lifts_eqOn (D := H ×ˢ H) (conv_H.prod conv_H).isPreconnected (f := fun p : ℂ × ℂ => dd F p.1 p.2) (a := fun p => J p.1 p.2) (b := fun p => J p.2 p.1)
      (j1.mono hs) (j1.comp (f := fun p : ℂ × ℂ => (p.2, p.1)) (by fun_prop) fun p hp => ⟨up_sub hp.2, hp.1⟩) (fun p hp => j2 _ (up_sub hp.1) _ hp.2)
      (fun p hp => by have := j2 _ (up_sub hp.2) _ hp.1; rwa [N27_6Fin.dd_symm] at this) (z₀ := (Complex.I, Complex.I)) ⟨hI, hI⟩ rfl hp
  refine ⟨⟨j1.mono fun p hp => ⟨up_sub hp.1, hp.2.1⟩, fun z hz w hw hzw => ⟨by rw [← dd_ne hzw]; exact j2 z (up_sub hz) w hw, hsw (z, w) ⟨hz, hw⟩⟩⟩, fun z hz => ?_⟩
  have h1 : ContinuousAt (Function.uncurry J) (z, z) := (j1.mono hs).continuousAt ((N59_2Fin.isOpen_uh.prod N59_2Fin.isOpen_uh).mem_nhds ⟨hz, hz⟩)
  have h2 : Tendsto (fun w => Function.uncurry J (z, w)) (𝓝 z) (𝓝 (J z z)) := h1.tendsto.comp (tendsto_const_nhds.prodMk_nhds tendsto_id)
  rw [j3 z hz] at h2
  exact h2.mono_left nhdsWithin_le_nhds

end IGBlueprint.Lib.N72_6Fin
