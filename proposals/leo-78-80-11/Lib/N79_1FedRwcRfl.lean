import IGBlueprint.Lib.N79_1FedRwfPts
import IGBlueprint.Lib.N27_4_DiskAtlas
import IGBlueprint.Lib.N5_2FinA
import IGBlueprint.Lib.N79_1Edge

/-!
# `ChartPart` of node 79.1: reflection

`exists_inner`: a conformal map of a half disc into the half-plane, continuous and injective up to the flat side and real there, is the restriction of a
chart `Inner`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N79_1FedRwc

open IGBlueprint IGBlueprint.Lib.N79_1FedRwf
open IGBlueprint.AnnularCut (halfDisc)

theorem points_half (c ε : ℝ) : points (halfDisc c ε) = {ζ : ℂ | 0 < ζ.im ∧ ‖ζ + c‖ < ε} :=
  IsOpen.interior_eq ((isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_lt (continuous_id.add continuous_const).norm continuous_const))

theorem mem_ball_neg {c r : ℝ} {ζ : ℂ} : ζ ∈ ball ((-c : ℝ) : ℂ) r ↔ ‖ζ + c‖ < r := by
  rw [mem_ball_iff_norm, Complex.ofReal_neg, sub_neg_eq_add]

theorem half_eq (c ε : ℝ) : points (halfDisc c ε) = ball ((-c : ℝ) : ℂ) ε ∩ QuantumZipper.H := by
  rw [points_half]; ext ζ
  exact and_comm.trans (and_congr_left' mem_ball_neg.symm)

theorem half_convex (c ε : ℝ) : Convex ℝ (points (halfDisc c ε)) := by
  rw [half_eq]; exact (convex_ball _ _).inter (convex_halfSpace_im_gt 0)

theorem half_nonempty (c : ℝ) {ε : ℝ} (hε : 0 < ε) : (points (halfDisc c ε)).Nonempty := by
  rw [half_eq]; exact N79_1Edge.nonempty_halfBall (-c) hε

/-- The half disc with its flat side. -/
def lw (c r : ℝ) : Set ℂ := {ζ | 0 ≤ ζ.im ∧ ‖ζ + c‖ < r}

theorem lw_closure (c r : ℝ) : lw c r ⊆ closure (points (halfDisc c r)) := by
  rintro ζ ⟨h1, h2⟩
  rcases h1.eq_or_lt with h | h
  · have e : ζ = ((ζ.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [← h])
    rw [half_eq, e]
    refine N79_1Edge.mem_closure_halfBall (x := -c) (ρ := r) ?_
    rw [e, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs] at h2
    rwa [sub_neg_eq_add]
  · exact subset_closure (by rw [points_half]; exact ⟨h, h2⟩)

/-- **Reflection.** -/
theorem exists_inner {Φ₀ : ℂ → ℂ} {c ε : ℝ} (hε : 0 < ε) (hc : ContinuousOn Φ₀ (lw c (2 * ε))) (hi : InjOn Φ₀ (lw c (2 * ε)))
    (hd : DifferentiableOn ℂ Φ₀ (points (halfDisc c (2 * ε)))) (hr : ∀ x : ℝ, |x + c| < 2 * ε → (Φ₀ x).im = 0)
    (hu : ∀ ζ ∈ points (halfDisc c (2 * ε)), 0 < (Φ₀ ζ).im) : ∃ (Φ : ℂ → ℂ) (a : ℂ → ℝ), Inner Φ a c ε ∧ EqOn Φ Φ₀ (lw c (2 * ε)) := by
  have h2 : 0 < 2 * ε := by linarith
  have hsub : points (halfDisc c (2 * ε)) ⊆ lw c (2 * ε) := by rw [points_half]; exact fun ζ h => ⟨h.1.le, h.2⟩
  have hx0 : ∀ {x : ℝ}, |x + c| < 2 * ε → (x : ℂ) ∈ lw c (2 * ε) := fun {x} h =>
    ⟨le_rfl, by rwa [← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs]⟩
  have hnear : ∀ {x : ℝ}, |x + c| < 2 * ε → ball ((-c : ℝ) : ℂ) (2 * ε) ∈ 𝓝 (x : ℂ) := fun {x} h =>
    isOpen_ball.mem_nhds (mem_ball_neg.2 (hx0 h).2)
  obtain ⟨Φ, hΦd, hΦe, hΦr, -, hΦi⟩ := N27_4.exists_schwarz_inj_extension_of_im_zero (Φ := Φ₀) (x₀ := -c) h2 (half_eq c _ ▸ hd) (half_eq c _ ▸ hu)
    (half_eq c _ ▸ hi.mono hsub) (fun t ht => by
      have ht' : |t + c| < 2 * ε := by rw [abs_lt]; constructor <;> linarith [ht.1, ht.2]
      have h3 : Tendsto (fun z => (Φ₀ z).im) (𝓝[lw c (2 * ε)] (t : ℂ)) (𝓝 0) := by
        have := (Complex.continuous_im.continuousAt.comp_continuousWithinAt (hc _ (hx0 ht'))).tendsto
        rwa [Function.comp, hr t ht'] at this
      refine h3.mono_left (nhdsWithin_le_iff.2 ?_)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hnear ht'), self_mem_nhdsWithin] with z h4 h5
      exact ⟨le_of_lt h5, mem_ball_neg.1 h4⟩)
  rw [← half_eq] at hΦe
  have hlb : lw c (2 * ε) ⊆ ball ((-c : ℝ) : ℂ) (2 * ε) := fun ζ h => mem_ball_neg.2 h.2
  have heq : EqOn Φ Φ₀ (lw c (2 * ε)) := hΦe.of_subset_closure (hΦd.continuousOn.mono hlb) hc hsub (lw_closure c _)
  -- the argument of the derivative, in the disc about 0
  set e : ℂ := ((-c : ℝ) : ℂ) with he
  have hsh : ∀ z ∈ ball (0 : ℂ) (2 * ε), z + e ∈ ball e (2 * ε) := fun z hz => by
    rw [mem_ball_iff_norm, add_sub_cancel_right]; exact mem_ball_zero_iff.1 hz
  have hS : N5_2Fin.Sym (2 * ε) fun z => Φ (z + e) - Φ e := by
    have h0 : (Φ e).im = 0 := hΦr e (mem_ball_self h2) (by rw [he]; exact Complex.ofReal_im _)
    refine ⟨h2, ?_, fun z hz w hw h => ?_, fun x hx => ?_, fun z hz h => ?_, by simp⟩
    · exact (hΦd.comp (by fun_prop) hsh).sub_const _
    · exact add_right_cancel (hΦi (hsh z hz) (hsh w hw) (sub_left_injective h))
    · rw [Complex.sub_im, h0, sub_zero]
      exact hΦr _ (hsh _ (N5_2Fin.Sym.mem_ball_real.2 hx)) (by simp [he])
    · have h5 : z + e ∈ points (halfDisc c (2 * ε)) := by rw [half_eq]; exact ⟨hsh z hz, show 0 < (z + e).im by simpa [he] using h⟩
      rw [Complex.sub_im, h0, sub_zero, hΦe h5]
      exact hu _ h5
  obtain ⟨b, hb, hb0⟩ := hS.exists_lift
  have hsh' : ∀ ζ ∈ ball e (2 * ε), ζ - e ∈ ball (0 : ℂ) (2 * ε) := fun ζ h => mem_ball_zero_iff.2 (mem_ball_iff_norm.1 h)
  have hbc : ContinuousOn (fun ζ => b (ζ - e)) (ball e (2 * ε)) := hb.1.comp (by fun_prop) hsh'
  refine ⟨Φ, fun ζ => b (ζ - e), ⟨hε, hΦd.mono fun ζ h => mem_ball_neg.2 h, hΦi.mono fun ζ h => mem_ball_neg.2 h, fun x hx => ?_, fun ζ h h' => ?_,
    ⟨hbc.mono (hsub.trans hlb), fun ζ h => ?_⟩, fun x hx => ?_⟩, heq⟩
  · rw [heq (hx0 hx)]; exact hr x hx
  · have h5 : ζ ∈ points (halfDisc c (2 * ε)) := by rw [points_half]; exact ⟨h', h⟩
    rw [hΦe h5]; exact hu ζ h5
  · have h5 := hb.2 _ (hsh' ζ (hlb (hsub h)))
    have h6 : deriv (fun z => Φ (z + e) - Φ e) (ζ - e) = deriv Φ ζ := by
      rw [deriv_sub_const, deriv_comp_add_const, sub_add_cancel]
    rwa [h6] at h5
  · have h5 := (hbc.continuousAt (hnear hx)).tendsto
    have h6 : b ((x : ℂ) - e) = 0 := by
      have := hb0 (x + c) hx
      rwa [he, Complex.ofReal_neg, sub_neg_eq_add, ← Complex.ofReal_add]
    rw [h6] at h5
    exact h5.mono_left nhdsWithin_le_nhds

end IGBlueprint.Lib.N79_1FedRwc
