import IGBlueprint.Lib.N43_5FinOdd
import IGBlueprint.Lib.N43_5FinBnk
import IGBlueprint.Lib.N7_3FinFld
import IGBlueprint.Lib.N4_5

/-!
# Node 43.5: the transition between two half-plane charts at a bank

`G` maps the half-plane onto `W`, and `F` maps it into `W`. At a real point where `F` is a bank chart of `W`, the map
`trn G F = cay ∘ G⁻¹ ∘ F` has a boundary value on the unit circle (`exists_val`). Different points have different values (`val_inj`),
since the images of disjoint half disks are disjoint. So the points over a finite set are finitely many (`finite_over`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function
open SupercriticalConformalCovariance (IsConformalBijection)

namespace IGBlueprint.Lib.N43_5Fin

open IGBlueprint IGBlueprint.Lib.N30_2Fin

/-- `F` is a bank chart of `W` at the real point `x`. -/
def Bank (W : Set ℂ) (F : ℂ → ℂ) (x : ℝ) : Prop := ∃ r : ℝ, 0 < r ∧ bankChart W r (fun w => F (w + x))

/-- The transition map, read in the unit disk. -/
def trn (G F : ℂ → ℂ) (w : ℂ) : ℂ := cay (invFunOn G H (F w))

/-- The two charts. -/
structure Two (W : Set ℂ) (G F : ℂ → ℂ) : Prop where
  conf : IsConformalBijection G H W
  diff : DifferentiableOn ℂ F H
  inj : InjOn F H
  maps : MapsTo F H W

variable {W : Set ℂ} {G F : ℂ → ℂ}

namespace Two

theorem inv (t : Two W G F) : IsConformalBijection (invFunOn G H) W H :=
  InteractingSLE.isConformalBijection_invFunOn QuantumZipper.isOpen_H t.conf

/-- The transition map in the half-plane. -/
theorem back (t : Two W G F) {w : ℂ} (hw : w ∈ H) : invFunOn G H (F w) ∈ H := t.inv.2.mapsTo (t.maps hw)

theorem fwd (t : Two W G F) {w : ℂ} (hw : w ∈ H) : G (invFunOn G H (F w)) = F w := invFunOn_eq (t.conf.2.surjOn (t.maps hw))

theorem dback (t : Two W G F) : DifferentiableOn ℂ (fun w => invFunOn G H (F w)) H := t.inv.1.comp t.diff t.maps

theorem dtrn (t : Two W G F) : DifferentiableOn ℂ (trn G F) H := fun w hw =>
  ((differentiableAt_cay (le_of_lt (t.back hw))).comp_differentiableWithinAt w (t.dback w hw))

theorem itrn (t : Two W G F) : InjOn (trn G F) H := fun w hw v hv h => by
  have h1 := injOn_cay (t.back hw) (t.back hv) h
  exact t.inj hw hv (by rw [← t.fwd hw, ← t.fwd hv, h1])

theorem mtrn (t : Two W G F) : MapsTo (trn G F) H (ball 0 1) := fun _ hw => mem_ball_zero_iff.2 (norm_cay_lt (t.back hw))

/-- **The boundary value of the transition map.** -/
theorem exists_val (t : Two W G F) {x : ℝ} (hx : Bank W F x) : ∃ ω : ℂ, ‖ω‖ = 1 ∧ Tendsto (trn G F) (𝓝[H] (x : ℂ)) (𝓝 ω) ∧
    ∀ ρ > 0, ∃ δ > 0, ball ω δ ∩ ball 0 1 ⊆ trn G F '' (H ∩ ball (x : ℂ) ρ) := by
  obtain ⟨r, hr, -, hd, hi, hW, hL⟩ := hx
  have hsh : ∀ {w : ℂ}, w ∈ halfDisk r → w + x ∈ H := fun {w} hw => by
    have h : 0 < w.im := hw.1
    show 0 < (w + x).im
    simpa using h
  have h1 : ∀ y ∈ Ioo (-r) r, Tendsto (fun w => ‖trn G F (w + x)‖) (𝓝[H] (y : ℂ)) (𝓝 1) := fun y hy => by
    refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
    · have ha1 : max a 0 < 1 := max_lt ha one_pos
      have hsub : cayInv '' closedBall 0 (max a 0) ⊆ H := by
        rintro _ ⟨w, hw, rfl⟩
        exact cayInv_im (mem_ball_zero_iff.1 (closedBall_subset_ball ha1 hw))
      have hK : IsCompact (G '' (cayInv '' closedBall 0 (max a 0))) :=
        ((isCompact_closedBall _ _).image_of_continuousOn (continuousOn_cayInv.mono (closedBall_subset_ball ha1))).image_of_continuousOn
          (t.conf.1.continuousOn.mono hsub)
      have h2 := hL y hy _ (image_subset_iff.2 fun w hw => t.conf.2.mapsTo (hsub hw)) hK
      have h3 : halfDisk r ∈ 𝓝[H] (y : ℂ) := halfDisk_mem_nhdsWithin hy
      have h4 : ∀ᶠ w in 𝓝[H] (y : ℂ), F (w + x) ∉ G '' (cayInv '' closedBall 0 (max a 0)) :=
        (nhdsWithin_le_iff.2 h3) h2
      filter_upwards [h4, h3] with w hw hwr
      by_contra hcon
      refine hw ⟨_, ⟨trn G F (w + x), ?_, cayInv_cay (le_of_lt (t.back (hsh hwr)))⟩, t.fwd (hsh hwr)⟩
      rw [mem_closedBall_zero_iff]
      exact (not_lt.1 hcon).trans (le_max_left _ _)
    · filter_upwards [halfDisk_mem_nhdsWithin hy] with w hw
      exact (mem_ball_zero_iff.1 (t.mtrn (hsh hw))).trans ha
  obtain ⟨ω, hω, hT, hcov⟩ := boundary_value (Θ := fun w => trn G F (w + x)) hr
    (t.dtrn.comp (differentiableOn_id.add_const _) fun w hw => hsh hw) (fun w hw => t.mtrn (hsh hw)) h1
  refine ⟨ω, hω, ?_, fun ρ hρ => ?_⟩
  · have h2 := N30_4Fin.tendsto_add_real x (-x)
    rw [neg_add_cancel, Complex.ofReal_zero] at h2
    refine (hT.comp h2).congr fun w => ?_
    show trn G F (((-x : ℝ) : ℂ) + w + x) = _
    congr 1; push_cast; ring
  · obtain ⟨δ, hδ, h2⟩ := hcov ρ hρ
    refine ⟨δ, hδ, fun v hv => ?_⟩
    obtain ⟨w, hw, he⟩ := h2 hv
    exact ⟨w + x, ⟨hsh hw.2, by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_right]; exact (mem_halfDisk.1 hw.1).2⟩, he⟩

/-- The boundary value. -/
def val (_ : Two W G F) (x : ℝ) : ℂ := limUnder (𝓝[H] (x : ℂ)) (trn G F)

theorem neBot (x : ℝ) : (𝓝[H] (x : ℂ)).NeBot := IGBlueprint.Lib.N4_5X.nhdsWithin_QH_neBot x

theorem val_spec (t : Two W G F) {x : ℝ} (hx : Bank W F x) : ‖t.val x‖ = 1 ∧ Tendsto (trn G F) (𝓝[H] (x : ℂ)) (𝓝 (t.val x)) ∧
    ∀ ρ > 0, ∃ δ > 0, ball (t.val x) δ ∩ ball 0 1 ⊆ trn G F '' (H ∩ ball (x : ℂ) ρ) := by
  obtain ⟨ω, h1, h2, h3⟩ := t.exists_val hx
  have := neBot x
  have e : t.val x = ω := h2.limUnder_eq
  rw [e]
  exact ⟨h1, h2, h3⟩

/-- **Different points of the bank have different values.** -/
theorem val_inj (t : Two W G F) : InjOn t.val {x | Bank W F x} := by
  intro x hx y hy h
  by_contra hne
  have hd : 0 < |x - y| / 2 := half_pos (abs_pos.2 (sub_ne_zero.2 hne))
  obtain ⟨h1, -, h2⟩ := t.val_spec hx
  obtain ⟨-, -, h3⟩ := t.val_spec hy
  obtain ⟨δ, hδ, h2⟩ := h2 _ hd
  obtain ⟨δ', hδ', h3⟩ := h3 _ hd
  rw [← h] at h3
  have hcl : t.val x ∈ closure (ball (0 : ℂ) 1) := by
    rw [closure_ball _ one_ne_zero, mem_closedBall_zero_iff, h1]
  obtain ⟨v, hv, hv1⟩ := mem_closure_iff_nhds.1 hcl _ (ball_mem_nhds (t.val x) (lt_min hδ hδ'))
  obtain ⟨w, hw, he⟩ := h2 ⟨ball_subset_ball (min_le_left _ _) hv, hv1⟩
  obtain ⟨w', hw', he'⟩ := h3 ⟨ball_subset_ball (min_le_right _ _) hv, hv1⟩
  have e : w = w' := t.itrn hw.1 hw'.1 (he.trans he'.symm)
  subst e
  have h4 : dist (x : ℂ) y < |x - y| / 2 + |x - y| / 2 :=
    (dist_triangle_left _ _ w).trans_lt (add_lt_add (mem_ball.1 hw.2) (mem_ball.1 hw'.2))
  rw [add_halves, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h4
  exact lt_irrefl _ h4

theorem finite_over (t : Two W G F) {S : Set ℂ} (hS : S.Finite) : {x | Bank W F x ∧ t.val x ∈ S}.Finite :=
  Finite.of_finite_image (hS.subset (by rintro _ ⟨x, hx, rfl⟩; exact hx.2)) (t.val_inj.mono fun _ hx => hx.1)

end Two

/-- The points of a bank are an open set. -/
theorem isOpen_bank : IsOpen {x | Bank W F x} := by
  refine Metric.isOpen_iff.2 fun x hx => ?_
  obtain ⟨r, hr, -, hd, hi, hW, hL⟩ := hx
  refine ⟨r, hr, fun y hy => ?_⟩
  rw [mem_ball, Real.dist_eq] at hy
  have hs : 0 < r - |y - x| := by linarith
  have hsh : ∀ {w : ℂ}, w ∈ halfDisk (r - |y - x|) → w + ((y - x : ℝ) : ℂ) ∈ halfDisk r := fun {w} hw => by
    obtain ⟨h1, h2⟩ := mem_halfDisk.1 hw
    refine mem_halfDisk.2 ⟨by simpa using h1, (norm_add_le _ _).trans_lt ?_⟩
    rw [Complex.norm_real, Real.norm_eq_abs]; linarith
  have e : ∀ w : ℂ, w + ((y - x : ℝ) : ℂ) + x = w + y := fun w => by push_cast; ring
  refine ⟨_, hs, hs, ?_, ?_, ?_, ?_⟩
  · refine (hd.comp (differentiableOn_id.add_const ((y - x : ℝ) : ℂ)) fun w hw => hsh hw).congr fun w _ => ?_
    show F (w + y) = F (w + ((y - x : ℝ) : ℂ) + x)
    rw [e]
  · intro w hw v hv h
    have h' : F (w + ((y - x : ℝ) : ℂ) + x) = F (v + ((y - x : ℝ) : ℂ) + x) := by rw [e, e]; exact h
    exact add_right_cancel (hi (hsh hw) (hsh hv) h')
  · intro w hw
    have h := hW (hsh hw)
    show F (w + y) ∈ W
    rw [← e w]; exact h
  · intro v hv C hC hCc
    have hv' : v + (y - x) ∈ Ioo (-r) r := abs_lt.1 ((abs_add_le _ _).trans_lt (by linarith [abs_lt.2 hv]))
    have h1 := hL _ hv' C hC hCc
    have h2 : Tendsto (fun w : ℂ => w + ((y - x : ℝ) : ℂ)) (𝓝[halfDisk (r - |y - x|)] (v : ℂ)) (𝓝[halfDisk r] ((v + (y - x) : ℝ) : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h : Continuous fun w : ℂ => w + ((y - x : ℝ) : ℂ) := continuous_id.add continuous_const
        have h' := h.tendsto (v : ℂ)
        rw [← Complex.ofReal_add] at h'
        exact h'.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with w hw using hsh hw
    filter_upwards [h2.eventually h1] with w hw
    show F (w + y) ∉ C
    rw [← e w]; exact hw

end IGBlueprint.Lib.N43_5Fin
