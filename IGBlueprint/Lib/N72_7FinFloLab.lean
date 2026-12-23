import IGBlueprint.Lib.N72_7FinFloChr
import IGBlueprint.Lib.N58_1FinSkp
import IGBlueprint.Lib.N72_3FinRooLiv
import IGBlueprint.Lib.N38_3FinAsm

/-!
# Node 72.7, `OnceStep`: labels with their flow

`label_char`: an access between the mark and the driver has the value of a point of the past, or a characteristic back to the time `0`. `free_of_char`: in the second case its value is
free. `free_later`: a free point is free a little longer.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N72_7Fin.Flo

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N23_1 (radialCoverInv radialCoverInv_spec radialCoverTip radialCoverTip_exp)
open IGBlueprint.Lib.N23_1Fin (AllGen ForceEq coverStep continuousOn_backre gap_mono_right)
open IGBlueprint.Lib.N47_2Fin (IsChar cont_real)
open IGBlueprint.Lib.N64_7Fin (back_track real_ext value_at value_zero continuousOn_backim step_self)
open IGBlueprint.Lib.N72_7Fin.Flk (Free)

variable {r : Radial} {W X : Angle}

/-- `back_track` at all times: the conditions hold down to `0`, or `N` vanishes at a time with `J = 0`. -/
theorem track_all {t : ℝ} (ht : 0 ≤ t) {J D N : ℝ → ℝ} (hJ : ContinuousOn J (Icc 0 t)) (hD : ContinuousOn D (Icc 0 t)) (hN : ContinuousOn N (Icc 0 t))
    (j0 : J t = 0) (d0 : 0 < D t) (n0 : 0 < N t) (hm : ∀ a ∈ Icc 0 t, (∀ u ∈ Icc a t, J u = 0 ∧ 0 < D u ∧ 0 < N u) → D t ≤ D a)
    (he : ∀ a ∈ Ioc 0 t, J a = 0 → 0 < D a → 0 < N a → ∀ᶠ u in 𝓝[Iic a] a, J u = 0) :
    (∃ a ∈ Icc 0 t, J a = 0 ∧ N a = 0) ∨ ∀ u ∈ Icc 0 t, J u = 0 ∧ 0 < D u ∧ 0 < N u := by
  by_contra! hc
  obtain ⟨h1, v, hv, h2⟩ := hc
  have hmap : MapsTo (fun u => max u v) (Icc 0 t) (Icc 0 t) := fun u hu => ⟨hu.1.trans (le_max_left _ _), max_le hu.2 hv.2⟩
  have hcm : ContinuousOn (fun u : ℝ => max u v) (Icc 0 t) := (continuous_id.max continuous_const).continuousOn
  have et : max t v = t := max_eq_left hv.2
  obtain ⟨a, ha, a1, a2, a3⟩ := back_track ht (J := fun u => J (max u v)) (D := fun u => D (max u v)) (N := fun u => N (max u v))
    (hJ.comp hcm hmap) (hD.comp hcm hmap) (hN.comp hcm hmap) (by simp only [et]; exact j0) (by simp only [et]; exact d0) (by simp only [et]; exact n0)
    (fun a ha h => by
      simp only [et]
      refine hm _ (hmap ha) fun u hu => ?_
      have := h u ⟨(le_max_left _ _).trans hu.1, hu.2⟩
      rwa [max_eq_left ((le_max_right _ _).trans hu.1)] at this)
    (fun a ha b1 b2 b3 => by
      rcases le_or_gt a v with h | h
      · filter_upwards [self_mem_nhdsWithin] with u hu
        rw [max_eq_right (show u ≤ v from le_trans hu h)]
        rwa [max_eq_right h] at b1
      · rw [max_eq_left h.le] at b1 b2 b3
        filter_upwards [he a ha b1 b2 b3, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h)] with u h3 h4
        rwa [max_eq_left (show v ≤ u from le_of_lt h4)])
  rcases a3 with a3 | ⟨rfl, a3⟩
  · exact h1 _ (hmap ha) a1 a3
  · simp only [max_eq_right hv.1] at a1 a2 a3
    exact absurd a3 (not_lt.2 (h2 a1 a2))

/-- **The label of an access between the mark and the driver**: a point of the past, or a characteristic back to the time `0`. -/
theorem label_char (hA : AllGen W) (hF : ForceEq W X) {t : ℝ≥0} {y : ℝ} (h1 : W t + X t < y) (h2 : y < W t + 2 * π) :
    (∃ u ≤ t, radialCoverInv W t y = radialCoverTip W u + 2 * π) ∨ ∃ θ : ℝ → ℝ, IsChar W 0 t θ ∧ radialCoverInv W t y = θ 0 := by
  have hWc := cont_real hA.cont
  have hXc := cont_real hF.cont
  have hp := continuousOn_backre hA t y (a := 0) (b := t) le_rfl
  have et := step_self hA t y
  rcases track_all (t := t) t.2 (J := fun u => (coverStep W u.toNNReal t y).im)
    (D := fun u => (coverStep W u.toNNReal t y).re - W u.toNNReal - X u.toNNReal) (N := fun u => 2 * π - ((coverStep W u.toNNReal t y).re - W u.toNNReal))
    (continuousOn_backim hA t y le_rfl) ((hp.sub hWc.continuousOn).sub hXc.continuousOn) (continuousOn_const.sub (hp.sub hWc.continuousOn))
    (by simp only [Real.toNNReal_coe, et, Complex.ofReal_im]) (by simp only [Real.toNNReal_coe, et, Complex.ofReal_re]; linarith) (by simp only [Real.toNNReal_coe, et, Complex.ofReal_re]; linarith)
    (fun a ha h => gap_mono_right hA hF t y ha.1 ha.2 le_rfl (fun u hu => (h u hu).1) fun u hu => ⟨by linarith [(h u hu).2.1], by linarith [(h u hu).2.2]⟩)
    (fun a ha b1 b2 b3 => real_ext hA t y ha b1 ⟨by linarith [(hF.mem a.toNNReal).1], by linarith⟩) with ⟨a, ha, a1, a3⟩ | h
  · refine Or.inl ⟨a.toNNReal, Real.toNNReal_le_iff_le_coe.2 ha.2, ?_⟩
    have h3 := (radialCoverInv_spec hA.cont (hA.gen0 a.toNNReal)).2.2.2.2.2.2 (W a.toNNReal : ℂ) 1
    rw [value_at hA ha.2 a1, show (coverStep W a.toNNReal t y).re = W a.toNNReal + 2 * π by linarith]
    push_cast at h3 ⊢
    rw [mul_one] at h3
    exact h3
  · refine Or.inr ⟨_, char_back hA t y fun u hu => ⟨(h u hu).1, by linarith [(h u hu).2.1, (hF.mem u.toNNReal).1], by linarith [(h u hu).2.2]⟩, ?_⟩
    have := value_at hA (T := t) (y := y) (a := 0) t.2 (h 0 ⟨le_rfl, t.2⟩).1
    rw [this, Real.toNNReal_zero, value_zero hA]

/-- **The start of a characteristic is free.** -/
theorem free_of_char (hA : AllGen r.W) {t : ℝ≥0} {θ : ℝ → ℝ} (h : IsChar r.W 0 t θ) {φ : ℝ} (e : cis (r.W 0 + 2 * π * φ) = cis (θ 0)) : Free r t φ := by
  have h1 := N58_1Fin.free_of_mark hA (le_refl t) (fun u hu => (h u hu).1) fun u hu => (h u hu).2
  unfold Free
  rw [e]
  exact ⟨h1.2, fun ⟨u, hu, hu'⟩ => h1.1 u hu.2 hu'⟩

/-- A living point is free. -/
theorem free_of_live (hA : AllGen r.W) {t : ℝ≥0} {a φ : ℝ} (h : N38_3Fin.Live r.W a t) (e : cis (r.W 0 + 2 * π * φ) = cis a) : Free r t φ := by
  obtain ⟨θ, h0, h1, h2⟩ := h
  have c1 : ContinuousOn θ (Icc 0 (t : ℝ)) := fun x hx => (h1 x hx).continuousWithinAt
  obtain ⟨k, hk⟩ := N72_3Fin.Roo.sheet (g := fun x => θ x - r.W x.toNNReal) (c1.sub (cont_real hA.cont).continuousOn) h2
  refine free_of_char hA (θ := fun x => θ x + 2 * π * ((-k : ℤ) : ℝ)) (fun x hx => ⟨?_, ?_⟩) (by simp only [h0, cis_turn]; exact e)
  · rw [N38_3Fin.cot_shift]; exact (h1 x hx).add_const _
  · have h3 := hk x hx
    push_cast
    exact ⟨by linarith [h3.1], by linarith [h3.2]⟩

/-- **A free point is free a little longer.** -/
theorem free_later (hA : AllGen r.W) {t : ℝ≥0} {φ : ℝ} (h : Free r t φ) : ∃ t' > t, Free r t' φ := by
  have h1 := N38_3Fin.alive_of_closure hA (a := r.W 0 + 2 * π * φ) (fun u hu e => h.2 ⟨u, ⟨bot_le, hu⟩, e⟩) h.1
  obtain ⟨δ, hδ, h2⟩ := N38_3Fin.live_open hA.cont t.2 h1
  have h3 := h2 _ (by rw [sub_self, abs_zero]; exact hδ)
  exact ⟨t + ⟨δ, hδ.le⟩, lt_add_of_pos_right t (show (0 : ℝ≥0) < ⟨δ, hδ.le⟩ from hδ), free_of_live hA h3 rfl⟩

/-- At the start the point opposite to the root is free. -/
theorem free_start (hA : AllGen r.W) : Free r 0 (1 / 2) := by
  refine free_of_live hA (a := r.W 0 + π) ?_ (by congr 1; ring)
  have := N38_3Fin.live_zero r.W
  simpa using this

end IGBlueprint.Lib.N72_7Fin.Flo
