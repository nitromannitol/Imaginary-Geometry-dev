import IGBlueprint.Lib.N72_7FinFnrEmb
import IGBlueprint.Lib.N53_3FinRlD
import IGBlueprint.Lib.N4_5X

/-!
# Node 72.7, `NearStep`: the turn of the bank on the lap

`Fm z = -1 / em z` is the lifted chart in the coordinate of the half-plane, `tA M` the joint argument of its increments: it tends to `π` when both points go to infinity.
`lap_turn`: a curve comes down from infinity to the real line and runs on it to the left, up to `y`. The argument of the secants of its image, normalised at its start, is
`tA - π` on the line.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N72_7Fin.Fnr

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1
open IGBlueprint.Lib.N4_2 (dd)
open IGBlueprint.Lib.N72_6Fin (dd_ne dd_same)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N72_3Fin.Lap (em em_cont em_diff em_near)
open QuantumZipper (H Hbar)

variable {W : Angle} {T : ℝ≥0}

/-- The lifted chart in the coordinate of the half-plane. -/
def Fm (W : Angle) (T : ℝ≥0) (z : ℂ) : ℂ := -(em W T z)⁻¹

/-- The joint argument of its increments. -/
def tA (W : Angle) (T : ℝ≥0) (M : ℂ × ℂ → ℝ) (p : ℂ × ℂ) : ℝ := (Fm W T p.1).arg + (Fm W T p.2).arg + M p

theorem amul {x y : ℝ} {w v : ℂ} (h1 : ArgOf x w) (h2 : ArgOf y v) : ArgOf (x + y) (w * v) := N4_5X.argOf_mul h1 h2

theorem aarg {z : ℂ} (hz : z ≠ 0) : ArgOf z.arg z := ⟨hz, by unfold cis; exact (Complex.norm_mul_exp_arg_mul_I z).symm⟩

theorem aneg {x : ℝ} {z : ℂ} (h : ArgOf x z) : ArgOf (x - π) (-z) := by
  have h1 : ArgOf (-π) (-1 : ℂ) := by
    refine ⟨by simp, ?_⟩
    rw [show cis (-π) = Complex.exp (((-π : ℝ) : ℂ) * Complex.I) from rfl]
    push_cast
    rw [neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
  have h2 := amul h h1
  rwa [mul_neg_one, ← sub_eq_add_neg] at h2

theorem arg_up {z : ℂ} (h : 0 ≤ z.im) : z.arg ∈ Icc 0 π := ⟨Complex.arg_nonneg_iff.2 h, Complex.arg_le_pi z⟩

/-- Two arguments in the same half turn are equal. -/
theorem arg_same {a b : ℝ} {z : ℂ} (ha : ArgOf a z) (hb : ArgOf b z) (h : |a - b| < 2 * π) : a = b := by
  obtain ⟨n, hn⟩ := N27_1Fin.argOf_diff ha hb
  unfold fullTurn at hn
  have hp := Real.pi_pos
  rw [hn, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at h
  have h1 : |(n : ℝ)| < 1 := by
    by_contra h2
    have := mul_le_mul_of_nonneg_right (not_lt.1 h2) (by positivity : (0 : ℝ) ≤ 2 * π)
    linarith
  have h3 : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
  rw [h3, Int.cast_zero, zero_mul] at hn; linarith

theorem fm_up (g : AllGen W) {z : ℂ} (hz : 0 ≤ z.im) : 0 ≤ (Fm W T z).im := by
  have h := (N23_1.radialCoverInv_spec g.cont (g.gen0 T)).2.2.1 (N72_3Fin.Lap.em_nonneg (θ := W) (T := T) hz)
  have h' : 0 ≤ (em W T z).im := h
  unfold Fm
  rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
  exact div_nonneg h' (Complex.normSq_nonneg _)

theorem fm_ne {z : ℂ} (h : em W T z ≠ 0) : Fm W T z ≠ 0 := neg_ne_zero.2 (inv_ne_zero h)

theorem fm_cont (g : AllGen W) : ContinuousOn (Fm W T) {z | 0 ≤ z.im ∧ em W T z ≠ 0} :=
  (((em_cont g).mono fun _ h => h.1).inv₀ fun _ h => h.2).neg

theorem fm_arg_cont (g : AllGen W) : ContinuousOn (fun z => (Fm W T z).arg) {z | 0 ≤ z.im ∧ em W T z ≠ 0} :=
  (N53_3Fin.Ba.argc_cont (S := {z | 0 ≤ z.im ∧ z ≠ 0}) (fun _ h => h.1) fun _ h => h.2).comp (fm_cont g) fun _ h => ⟨fm_up g h.1, fm_ne h.2⟩

theorem fm_dd {z w : ℂ} (hz : em W T z ≠ 0) (hw : em W T w ≠ 0) (hne : z ≠ w) :
    (Fm W T w - Fm W T z) / (w - z) = Fm W T z * Fm W T w * dd (em W T) z w := by
  rw [dd_ne hne]; unfold Fm
  have h : w - z ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
  field_simp
  ring

variable {M : ℂ × ℂ → ℝ}

theorem tA_arg (hM : ∀ p ∈ Pr, ArgOf (M p) (dd (em W T) p.1 p.2)) {p : ℂ × ℂ} (hp : p ∈ Pr) (h1 : em W T p.1 ≠ 0) (h2 : em W T p.2 ≠ 0) (hne : p.1 ≠ p.2) :
    ArgOf (tA W T M p) ((Fm W T p.2 - Fm W T p.1) / (p.2 - p.1)) := by
  rw [fm_dd h1 h2 hne]
  exact amul (amul (aarg (fm_ne h1)) (aarg (fm_ne h2))) (hM p hp)

theorem tA_cont (g : AllGen W) (hM : ContinuousOn M Pr) : ContinuousOn (tA W T M) (Pr ∩ {p | em W T p.1 ≠ 0 ∧ em W T p.2 ≠ 0}) :=
  (((fm_arg_cont g).comp continuousOn_fst fun _ h => ⟨h.1.1, h.2.1⟩).add ((fm_arg_cont g).comp continuousOn_snd fun _ h => ⟨h.1.2.1, h.2.2⟩)).add (hM.mono inter_subset_left)

/-- **The turn on the lap.** -/
theorem lap_turn (g : AllGen W) (m1 : ContinuousOn M Pr) (m2 : ∀ p ∈ Pr, ArgOf (M p) (dd (em W T) p.1 p.2))
    (m3 : ∀ w ∈ Hbar, Tendsto (fun z => M (z, w)) (cocompact ℂ ⊓ 𝓟 Hbar) (𝓝 0)) {y t : ℝ} (hy : em W T y ≠ 0) {γ : ℝ → ℂ} (hc : ContinuousOn γ (Ioo 0 t))
    (hu : ∀ s ∈ Ioo 0 t, 0 ≤ (γ s).im ∧ γ s ≠ y ∧ em W T (γ s) ≠ 0) (hinf : Tendsto γ (𝓝[>] 0) (cocompact ℂ)) {α : ℝ → ℝ} (ha : ContinuousOn α (Ico 0 t))
    (ha' : ∀ s ∈ Ioo 0 t, ArgOf (α s) (Fm W T y - Fm W T (γ s))) (h0 : α 0 ∈ Icc 0 π) (h0' : ArgOf (α 0) (Fm W T y)) :
    ∀ s ∈ Ioo 0 t, ∀ r : ℝ, γ s = r → y < r → α s = tA W T M (r, y) - π := by
  intro s hs r hr hyr
  have hp := Real.pi_pos
  have ht : 0 < t := hs.1.trans hs.2
  have hyH : (0 : ℝ) ≤ (y : ℂ).im := by simp
  have hyB : (y : ℂ) ∈ Hbar := hyH
  have hPr : ∀ s ∈ Ioo 0 t, (γ s, (y : ℂ)) ∈ Pr := fun s hs => ⟨(hu s hs).1, hyH, Or.inl (hu s hs).2.1⟩
  have hsub : ∀ s ∈ Ioo 0 t, 0 ≤ (γ s - y).im ∧ γ s - y ≠ 0 := fun s hs => ⟨by simpa using (hu s hs).1, sub_ne_zero.2 (hu s hs).2.1⟩
  set u : ℝ → ℝ := fun s => (Fm W T (γ s)).arg + (γ s - y).arg with hud
  set β : ℝ → ℝ := fun s => tA W T M (γ s, y) + ((γ s - y).arg - π) with hβ
  have hβc : ContinuousOn β (Ioo 0 t) :=
    ((tA_cont g m1).comp (f := fun s => (γ s, (y : ℂ))) (hc.prodMk continuousOn_const) fun s hs => ⟨hPr s hs, (hu s hs).2.2, hy⟩).add
      (((N53_3Fin.Ba.argc_cont (S := {z | 0 ≤ z.im ∧ z ≠ 0}) (fun _ h => h.1) fun _ h => h.2).comp (hc.sub continuousOn_const) hsub).sub continuousOn_const)
  have hβa : ∀ s ∈ Ioo 0 t, ArgOf (β s) (Fm W T y - Fm W T (γ s)) := fun s hs => by
    have h1 := amul (tA_arg m2 (hPr s hs) (hu s hs).2.2 hy (hu s hs).2.1) (aneg (aarg (hsub s hs).2))
    dsimp only at h1
    rwa [neg_sub, div_mul_cancel₀ _ (sub_ne_zero.2 (Ne.symm (hu s hs).2.1))] at h1
  -- the start
  have hin : Tendsto γ (𝓝[>] 0) (cocompact ℂ ⊓ 𝓟 Hbar) := by
    refine tendsto_inf.2 ⟨hinf, tendsto_principal.2 ?_⟩
    filter_upwards [Ioo_mem_nhdsGT ht] with s hs using (hu s hs).1
  have t1 : Tendsto (fun s => M (γ s, y)) (𝓝[>] 0) (𝓝 0) := (m3 y hyB).comp hin
  have t2 : Tendsto (fun s => em W T (γ s) / (γ s - y)) (𝓝[>] 0) (𝓝 (2 * π)) := by
    obtain ⟨C, hC⟩ := em_near (T := T) g
    have h1 : Tendsto (fun z : ℂ => ‖z - y‖) (cocompact ℂ) atTop := by
      refine tendsto_atTop_mono (fun z => ?_) (tendsto_atTop_add_const_right _ (-‖(y : ℂ)‖) (tendsto_norm_cocompact_atTop (E := ℂ)))
      linarith [norm_sub_norm_le z (y : ℂ)]
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ((h1.comp hinf).const_div_atTop (C + ‖(2 * π * y : ℂ)‖))
    filter_upwards [Ioo_mem_nhdsGT ht] with s hs
    have h2 := (hsub s hs).2
    have e : em W T (γ s) / (γ s - y) - 2 * π = ((em W T (γ s) - 2 * π * γ s) + 2 * π * y) / (γ s - y) := by field_simp; ring
    rw [e, norm_div]
    show _ / _ ≤ (C + _) / ‖γ s - y‖
    gcongr
    exact (norm_add_le _ _).trans (by linarith [hC (γ s) (hu s hs).1])
  have t3 : ∀ s ∈ Ioo 0 t, ArgOf (π - u s) (em W T (γ s) / (γ s - y)) := fun s hs => by
    have h1 := aneg (amul (aarg (fm_ne (hu s hs).2.2)) (aarg (hsub s hs).2))
    have h2 := N27_1Fin.argOf_div' (show ArgOf 0 (1 : ℂ) from ⟨one_ne_zero, by simp [cis]⟩) h1
    rw [show (0 : ℝ) - ((Fm W T (γ s)).arg + (γ s - y).arg - π) = π - u s by rw [hud]; ring] at h2
    convert h2 using 1
    unfold Fm
    have h3 := (hu s hs).2.2
    have h4 := (hsub s hs).2
    field_simp
  have h2p : (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) := by push_cast; ring
  have t4 : ∀ᶠ s in 𝓝[>] (0 : ℝ), |π - u s| < π / 2 := by
    have h1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < (em W T (γ s) / (γ s - y)).re := by
      refine (Complex.continuous_re.continuousAt.tendsto.comp t2).eventually (lt_mem_nhds ?_)
      rw [h2p, Complex.ofReal_re]; positivity
    filter_upwards [h1, Ioo_mem_nhdsGT ht] with s h2 hs
    rw [argOf_re (t3 s hs)] at h2
    have h3 := pos_of_mul_pos_right h2 (norm_nonneg _)
    have b1 := arg_up (fm_up (T := T) g (hu s hs).1)
    have b2 := arg_up (hsub s hs).1
    have b3 : |π - u s| ≤ π := abs_le.2 ⟨by rw [hud]; dsimp only; linarith [b1.2, b2.2], by rw [hud]; dsimp only; linarith [b1.1, b2.1]⟩
    by_contra h4
    rw [← Real.cos_abs] at h3
    exact absurd h3 (not_lt.2 (Real.cos_nonpos_of_pi_div_two_le_of_le (not_lt.1 h4) (by linarith)))
  have t5 : Tendsto (fun s => π - u s) (𝓝[>] 0) (𝓝 0) := by
    have h1 := (Complex.continuousAt_arg (x := (2 * π : ℂ)) (by rw [h2p]; exact Complex.ofReal_mem_slitPlane.2 Real.two_pi_pos)).tendsto.comp t2
    rw [h2p, Complex.arg_ofReal_of_nonneg Real.two_pi_pos.le] at h1
    refine h1.congr' ?_
    filter_upwards [t4, Ioo_mem_nhdsGT ht] with s h2 hs using (argOf_small (t3 s hs) h2).symm
  have t6 : Tendsto α (𝓝[>] 0) (𝓝 (α 0)) := (ha 0 ⟨le_rfl, ht⟩).mono_left (nhdsWithin_le_iff.2 (mem_of_superset (Ioo_mem_nhdsGT ht) Ioo_subset_Ico_self))
  have e0 : α 0 = (Fm W T y).arg := by
    have b := arg_up (fm_up (T := T) g hyH)
    refine arg_same h0' (aarg (fm_ne hy)) (abs_lt.2 ⟨by linarith [h0.1, b.2], by linarith [h0.2, b.1]⟩)
  have t7 : Tendsto (fun s => α s - β s) (𝓝[>] 0) (𝓝 0) := by
    have h1 := (t6.sub_const (Fm W T y).arg).add (t5.sub t1)
    rw [e0, sub_self, sub_zero, add_zero] at h1
    refine h1.congr fun s => ?_
    rw [hβ, hud]; unfold tA; ring
  obtain ⟨s₀, h1, h2⟩ := ((t7.eventually (Metric.ball_mem_nhds 0 (by positivity : (0 : ℝ) < 2 * π))).and (Ioo_mem_nhdsGT ht)).exists
  have h3 : α s₀ = β s₀ := arg_same (ha' s₀ h2) (hβa s₀ h2) (by simpa [Real.dist_eq] using h1)
  have h4 : α s = β s := N5_3LiftBase.arg_lifts_eqOn (D := Ioo 0 t) isPreconnected_Ioo (f := fun s => Fm W T y - Fm W T (γ s)) (ha.mono Ioo_subset_Ico_self) hβc ha' hβa h2 h3 hs
  rw [h4, hβ]
  dsimp only
  rw [hr, show ((r : ℂ) - y).arg = 0 by rw [← Complex.ofReal_sub]; exact Complex.arg_ofReal_of_nonneg (by linarith)]
  ring

end IGBlueprint.Lib.N72_7Fin.Fnr
