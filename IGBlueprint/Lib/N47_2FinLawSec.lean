import IGBlueprint.Lib.N47_2FinLawBr
import IGBlueprint.Meetings

/-!
# Node 47.2, step `LawStep`: secants of a conformal map at a boundary point on a path

`Sec g a S`: the lift of the secants of `g` with the values `a` on the diagonal. `core`: if `g` tends at the real point `x₀` to `W t` and
the secants from near `x₀` to one point have the argument of `br` up to `3π/2`, then those to all points tend to it.
`far_turn`: this holds for a map which is near the identity at infinity (`Far`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open scoped Real

namespace IGBlueprint.Lib.N47_2FinLaw

open IGBlueprint

/-- The lift of the secants with the values `a` on the diagonal. -/
structure Sec (g : ℂ → ℂ) (a : ℂ → ℝ) (S : ℂ × ℂ → ℝ) : Prop where
  cont : ContinuousOn S (H ×ˢ H)
  arg : ∀ z ∈ H, ∀ w ∈ H, ArgOf (S (z, w)) (dslope g z w)
  diag : ∀ z ∈ H, S (z, z) = a z

theorem isOpen_H : IsOpen H := QuantumZipper.isOpen_H
theorem convex_H : Convex ℝ H := convex_halfSpace_im_gt 0

variable {g : ℂ → ℂ} {a : ℂ → ℝ} {S : ℂ × ℂ → ℝ} {W : ℝ → ℂ} {t : ℝ}

theorem exists_sec (hg : DifferentiableOn ℂ g H) (hi : InjOn g H) (ha : Lift H g a) : ∃ S, Sec g a S := by
  have hne : (H : Set ℂ).Nonempty := ⟨Complex.I, by show (0 : ℝ) < Complex.I.im; simp⟩
  obtain ⟨ℓ, hℓ, he⟩ := N29_5Fin.exists_log_convex (convex_H.prod convex_H) (isOpen_H.prod isOpen_H) (hne.prod hne)
    (N29_5Fin.continuousOn_dslope isOpen_H hg) (fun p hp => N29_5Fin.dslope_ne_zero isOpen_H hg hi hp.1 hp.2)
  have h1 : ∀ z ∈ H, ∀ w ∈ H, ArgOf (ℓ (z, w)).im (dslope g z w) := fun z hz w hw => N27_1Fin.argOf_im (he (z, w) ⟨hz, hw⟩)
  have hc : ContinuousOn (fun p => (ℓ p).im) (H ×ˢ H) := Complex.continuous_im.comp_continuousOn hℓ
  have hdc : ContinuousOn (fun z => (ℓ (z, z)).im - a z) H :=
    (hc.comp (continuous_id.prodMk continuous_id).continuousOn fun z hz => ⟨hz, hz⟩).sub ha.1
  have hd : ∀ z ∈ H, ∃ n : ℤ, (ℓ (z, z)).im - a z = n * fullTurn := fun z hz => by
    refine N27_1Fin.argOf_diff ?_ (ha.2 z hz)
    have := h1 z hz z hz
    rwa [dslope_same] at this
  have hI : Complex.I ∈ H := by show (0 : ℝ) < Complex.I.im; simp
  have hh := h1 _ hI _ hI
  rw [dslope_same] at hh
  refine ⟨fun p => (ℓ p).im - ((ℓ (Complex.I, Complex.I)).im - a Complex.I), hc.sub continuousOn_const, fun z hz w hw =>
    N27_4Fin.argOf_shift hh (ha.2 _ hI) (h1 z hz w hw), fun z hz => ?_⟩
  have h2 : (ℓ (z, z)).im - a z = (ℓ (Complex.I, Complex.I)).im - a Complex.I :=
    N29_1.connected_turn_constant convex_H.isPreconnected hdc hd hz hI
  show (ℓ (z, z)).im - ((ℓ (Complex.I, Complex.I)).im - a Complex.I) = a z
  linarith

/-- The quotient of the secants from `p.2`, with the value `p.1`, and from `x`, with the value `c`. -/
def quo (g : ℂ → ℂ) (c x : ℂ) (p : ℂ × ℂ) (v : ℂ) : ℂ := ((g v - p.1) / (v - p.2)) * ((v - x) / (g v - c))

theorem quo_one {c x v : ℂ} (h1 : v - x ≠ 0) (h2 : g v - c ≠ 0) : quo g c x (c, x) v = 1 := by
  show ((g v - c) / (v - x)) * ((v - x) / (g v - c)) = 1
  rw [div_mul_div_comm, mul_comm (g v - c)]
  exact div_self (mul_ne_zero h1 h2)

theorem quo_cont {c x v : ℂ} (hg : ContinuousAt g v) (h1 : v - x ≠ 0) (h2 : g v - c ≠ 0) :
    ContinuousAt (fun z : (ℂ × ℂ) × ℂ => quo g c x z.1 z.2) ((c, x), v) := by
  have hgv : ContinuousAt (fun z : (ℂ × ℂ) × ℂ => g z.2) ((c, x), v) :=
    ContinuousAt.comp (f := fun z : (ℂ × ℂ) × ℂ => z.2) hg continuousAt_snd
  exact ((hgv.sub (continuousAt_fst.fst)).div (continuousAt_snd.sub (continuousAt_fst.snd)) h1).mul
    ((continuousAt_snd.sub continuousAt_const).div (hgv.sub continuousAt_const) h2)

theorem quo_on {c x p q : ℂ} {T : Set ℂ} (hg : ∀ v ∈ T, ContinuousAt g v) (h1 : ∀ v ∈ T, v - q ≠ 0)
    (h2 : ∀ v ∈ T, g v - c ≠ 0) : ContinuousOn (fun v => quo g c x (p, q) v) T := fun v hv => by
  have h3 : ContinuousAt (fun v => (g v - p) / (v - q)) v := ((hg v hv).sub continuousAt_const).div (continuousAt_id.sub continuousAt_const) (h1 v hv)
  have h4 : ContinuousAt (fun v => (v - x) / (g v - c)) v := (continuousAt_id.sub continuousAt_const).div ((hg v hv).sub continuousAt_const) (h2 v hv)
  exact (h3.mul h4).continuousWithinAt

theorem quo_lim {c x v : ℂ} (hg : ContinuousAt g v) (h1 : v - x ≠ 0) (h2 : g v - c ≠ 0) {F : Filter ℂ}
    (hF : Tendsto (fun z => (g z, z)) F (𝓝 (c, x))) : Tendsto (fun z => (quo g c x (g z, z) v).arg) F (𝓝 0) := by
  have h3 : Tendsto (fun z : (ℂ × ℂ) × ℂ => quo g c x z.1 z.2) (𝓝 ((c, x), v)) (𝓝 1) := by
    have := (quo_cont hg h1 h2).tendsto
    rwa [show quo g c x ((c, x), v).1 ((c, x), v).2 = 1 from quo_one h1 h2] at this
  have h4 : Tendsto (fun z => ((g z, z), v)) F (𝓝 ((c, x), v)) := hF.prodMk_nhds tendsto_const_nhds
  have h5 := (Complex.continuousAt_arg Complex.one_mem_slitPlane).tendsto.comp (h3.comp h4)
  rw [Complex.arg_one] at h5
  exact h5

theorem quo_near {c x : ℂ} {T : Set ℂ} (hT : IsCompact T) (hg : ∀ v ∈ T, ContinuousAt g v) (h1 : ∀ v ∈ T, v - x ≠ 0)
    (h2 : ∀ v ∈ T, g v - c ≠ 0) : ∀ᶠ p in 𝓝 (c, x), ∀ v ∈ T, 0 < (quo g c x p v).re ∧ v ≠ p.2 := by
  refine hT.eventually_forall_of_forall_eventually fun v hv => ?_
  have h3 : ∀ᶠ z in 𝓝 ((c, x), v), 0 < (quo g c x z.1 z.2).re := by
    refine (Complex.continuous_re.continuousAt.comp (quo_cont (hg v hv) (h1 v hv) (h2 v hv))).eventually_const_lt ?_
    show 0 < (quo g c x (c, x) v).re
    rw [quo_one (h1 v hv) (h2 v hv)]; simp
  have h4 : ∀ᶠ z in 𝓝 ((c, x), v), z.2 - z.1.2 ≠ 0 :=
    (continuousAt_snd.sub continuousAt_fst.snd : ContinuousAt (fun z : (ℂ × ℂ) × ℂ => z.2 - z.1.2) ((c, x), v)).eventually_ne (h1 v hv)
  exact h3.and (h4.mono fun z hz h => hz (sub_eq_zero.2 h))

theorem off_real {v : ℂ} (hv : v ∈ H) (x : ℝ) : v - (x : ℂ) ≠ 0 := fun h => by
  have h1 : v = x := sub_eq_zero.1 h
  rw [h1] at hv
  exact lt_irrefl (0 : ℝ) (by simpa using (show (0 : ℝ) < (x : ℂ).im from hv))

/-- The error of the secants from `z` near `x`, as a function of the second point. -/
theorem err_cont (h0 : 0 ≤ t) (hW : ContinuousOn W (Icc 0 t)) (hW0 : (W 0).im = 0) (hS : Sec g a S) (hg : ContinuousOn g H)
    (hup : ∀ z ∈ H, 0 ≤ (g z).im) (hoff : ∀ z ∈ H, ∀ s ∈ Icc 0 t, W s ≠ g z) (x : ℝ) {z : ℂ} (hz : z ∈ H) :
    ContinuousOn (fun v => S (z, v) + ar0 (v - x) - br W t (g v)) H := by
  refine ContinuousOn.sub (ContinuousOn.add ?_ fun v hv => ?_) fun v hv => ?_
  · exact hS.cont.comp (continuousOn_const.prodMk continuousOn_id) fun v hv => ⟨hz, hv⟩
  · refine (ContinuousAt.comp (f := fun v : ℂ => v - x) (ar0_cont ?_ (off_real hv x)) (continuousAt_id.sub continuousAt_const)).continuousWithinAt
    simpa using (show (0 : ℝ) < v.im from hv).le
  · exact (ContinuousAt.comp (f := g) (br_cont h0 hW hW0 (hup v hv) (hoff v hv)) (hg.continuousAt (isOpen_H.mem_nhds hv))).continuousWithinAt

theorem quo_arg (h0 : 0 ≤ t) (hW : ContinuousOn W (Icc 0 t)) {A : ℝ} {x v z : ℂ} (h1 : ArgOf A ((g v - g z) / (v - z))) (h2 : v - x ≠ 0)
    (h3 : ∀ s ∈ Icc 0 t, W s ≠ g v) : ArgOf (A + ar0 (v - x) - br W t (g v)) (quo g (W t) x (g z, z) v) := by
  have h4 := argMul h1 (argDiv (ar0_argOf h2) (br_argOf h0 hW h3))
  rw [add_sub_assoc]
  exact h4

/-- **The secants to all points, from those to one point.** -/
theorem core (h0 : 0 ≤ t) (hW : ContinuousOn W (Icc 0 t)) (hW0 : (W 0).im = 0) (hS : Sec g a S) (hg : ContinuousOn g H)
    (hup : ∀ z ∈ H, 0 ≤ (g z).im) (hoff : ∀ z ∈ H, ∀ s ∈ Icc 0 t, W s ≠ g z) {x₀ : ℝ}
    (hx : Tendsto g (𝓝[H] (x₀ : ℂ)) (𝓝 (W t))) {w₁ : ℂ} (hw₁ : w₁ ∈ H)
    (hs : ∀ᶠ z in 𝓝[H] (x₀ : ℂ), |S (z, w₁) + ar0 (w₁ - x₀) - br W t (g w₁)| < 3 * π / 2) {w : ℂ} (hw : w ∈ H) :
    Tendsto (fun z => S (z, w) + ar0 (w - x₀) - br W t (g w)) (𝓝[H] (x₀ : ℂ)) (𝓝 0) := by
  have hTH : segment ℝ w₁ w ⊆ H := convex_H.segment_subset hw₁ hw
  have hTc : IsCompact (segment ℝ w₁ w) := by
    rw [segment_eq_image_lineMap]
    exact isCompact_Icc.image (AffineMap.lineMap_continuous)
  have hTp : IsPreconnected (segment ℝ w₁ w) := (convex_segment w₁ w).isPreconnected
  have hne' : ∀ v ∈ H, g v - W t ≠ 0 := fun v hv => sub_ne_zero.2 (hoff v hv t ⟨h0, le_rfl⟩).symm
  have hgc : ∀ v ∈ H, ContinuousAt g v := fun v hv => hg.continuousAt (isOpen_H.mem_nhds hv)
  have hev := quo_near hTc (fun v hv => hgc v (hTH hv)) (fun v hv => off_real (hTH hv) x₀) fun v hv => hne' v (hTH hv)
  have hpt : Tendsto (fun z => (g z, z)) (𝓝[H] (x₀ : ℂ)) (𝓝 (W t, (x₀ : ℂ))) :=
    hx.prodMk_nhds (tendsto_id.mono_left nhdsWithin_le_nhds)
  have harg : ∀ᶠ z in 𝓝[H] (x₀ : ℂ), S (z, w) + ar0 (w - x₀) - br W t (g w) = (quo g (W t) x₀ (g z, z) w).arg := by
    filter_upwards [hpt.eventually hev, hs, self_mem_nhdsWithin] with z h1 h2 hz
    have hds : ∀ v ∈ segment ℝ w₁ w, dslope g z v = (g v - g z) / (v - z) := fun v hv => by
      rw [dslope_of_ne _ (h1 v hv).2, slope_def_field]
    refine near (D := fun v => S (z, v) + ar0 (v - x₀) - br W t (g v)) hTp ?_ ?_ (fun v hv => ?_) (fun v hv => (h1 v hv).1)
      (left_mem_segment ℝ w₁ w) h2 w (right_mem_segment ℝ w₁ w)
    · exact (err_cont h0 hW hW0 hS hg hup hoff x₀ hz).mono hTH
    · exact quo_on (fun v hv => hgc v (hTH hv)) (fun v hv => sub_ne_zero.2 (h1 v hv).2) fun v hv => hne' v (hTH hv)
    · exact quo_arg h0 hW (hds v hv ▸ hS.arg z hz v (hTH hv)) (off_real (hTH hv) x₀) (hoff v (hTH hv))
  have hlim := quo_lim (hgc w hw) (off_real hw x₀) (hne' w hw) hpt
  exact hlim.congr' (harg.mono fun z hz => hz.symm)

end IGBlueprint.Lib.N47_2FinLaw
