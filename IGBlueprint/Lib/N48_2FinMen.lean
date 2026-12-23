import IGBlueprint.Lib.N48_2FinCut
import IGBlueprint.Lib.N48_2FinOpn
import IGBlueprint.Lib.N48_2FinWrd
import IGBlueprint.Lib.N34_5FinDskLaw

/-!
# Node 48.2: the mean of the surviving field

`Bnd K S M`: the field `M` is harmonic off `S`, with logarithmic growth and with the boundary values of the plain word at the free points of
the line. `mean_fib`: the function `u`, which is `M₀` read in the chart of the exterior of a cut and also `M₁` read through a map `b` with
banks between the edges, is the mean of `twoNewBanks`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Function
open scoped Real

namespace IGBlueprint.Lib.N48_2Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N43_5Fin (Grows)

structure Bnd (K : ℝ) (S : Set ℂ) (M : HField) : Prop where
  opn : IsOpen (H \ S)
  harm : HarmonicDist M (H \ S)
  grow : Grows S M
  lim : ∀ (y r : ℝ), 0 < r → (∀ w ∈ halfDisk r, w + (y : ℂ) ∈ H \ S) →
    Tendsto (fun w => hvalue M w - (plainHeights K).mean w) (𝓝[H] (y : ℂ)) (𝓝 0)

theorem plain_lim (K : ℝ) {y : ℝ} (hy : y ≠ 0) :
    Tendsto (plainHeights K).mean (𝓝[H] (y : ℂ)) (𝓝 (if y < 0 then lam K else -lam K)) := by
  have hv : (plainHeights K).valid := fun x hx => by
    have hx0 : x ≠ 0 := by simpa [plainHeights] using hx
    rcases lt_or_gt_of_ne hx0 with h | h
    · filter_upwards [gt_mem_nhds h] with z hz; simp [plainHeights, h, hz]
    · filter_upwards [lt_mem_nhds h] with z hz; simp [plainHeights, not_lt.2 h.le, not_lt.2 (le_of_lt hz)]
  exact (N25_6Fin.mean_spec hv).2.2 y (by simpa [plainHeights] using hy)

theorem Bnd.at' {K : ℝ} {S : Set ℂ} {M : HField} (h : Bnd K S M) {y δ : ℝ} (hy : y ≠ 0) (hδ : 0 < δ)
    (hs : ∀ v ∈ H, ‖v - y‖ < δ → v ∈ H \ S) : Tendsto (hvalue M) (𝓝[H] (y : ℂ)) (𝓝 (if y < 0 then lam K else -lam K)) := by
  have h1 := h.lim y δ hδ fun w hw => hs _ (N43_5Fin.shift_mem hw.1 y) (by
    rw [add_sub_cancel_right]; exact (N30_2Fin.mem_halfDisk.1 hw).2)
  simpa using h1.add (plain_lim K hy)

/-- The exchanged chart of the exterior. -/
def Jc (A : Curve) (w : ℂ) : ℂ := -(Fc A w)⁻¹

theorem inv_H {w : ℂ} (hw : w ∈ H) : -w⁻¹ ∈ H := N43_5Fin.ivt_mem hw

theorem Jc_conf {A : Curve} (h : Cut A) : SupercriticalConformalCovariance.IsConformalBijection (Jc A) H (Jc A '' H) := by
  have hc := h.conf
  have hsub : MapsTo (Fc A) H H := fun w hw => (h.ex ▸ hc.2.mapsTo hw : Fc A w ∈ H \ _).1
  refine ⟨fun w hw => ((hc.1 w hw).inv (N43_5Fin.ne_zero_of_H (hsub hw))).neg, fun w hw => ⟨w, hw, rfl⟩, fun w hw v hv e => ?_, fun _ hv => hv⟩
  exact hc.2.injOn hw hv (inv_injective (neg_injective e))

theorem Fc_mem {A : Curve} (h : Cut A) {w : ℂ} (hw : w ∈ H) : Fc A w ∈ H :=
  (h.ex ▸ h.conf.2.mapsTo hw : Fc A w ∈ H \ _).1

theorem arg_cont : ContinuousOn Complex.arg H := fun w hw =>
  (Complex.continuousAt_arg (.inr (ne_of_gt (show 0 < w.im from hw)))).continuousWithinAt

/-- The argument of the derivative of the exchanged chart. -/
theorem Jc_lift {A : Curve} (h : Cut A) : Lift H (Jc A) fun w => Ac A w - 2 * (Fc A w).arg := by
  have hl := h.lift
  have hd := h.conf.1
  refine ⟨hl.1.sub (continuousOn_const.mul (arg_cont.comp hd.continuousOn fun w hw => Fc_mem h hw)), fun w hw => ?_⟩
  have h0 := N43_5Fin.ne_zero_of_H (Fc_mem h hw)
  have h1 : ArgOf (-(Fc A w).arg) (Fc A w)⁻¹ := N27_1Fin.argOf_inv' (N27_1Fin.argOf_arg h0)
  have h2 : deriv (Jc A) w = deriv (Fc A) w * ((Fc A w)⁻¹ * (Fc A w)⁻¹) := by
    have h3 := ((hd.differentiableAt (isOpen_H.mem_nhds hw)).hasDerivAt.inv h0).neg
    have h4 : HasDerivAt (Jc A) (-(-deriv (Fc A) w / Fc A w ^ 2)) w := h3
    rw [h4.deriv]; field_simp
  show ArgOf (Ac A w - 2 * (Fc A w).arg) _
  rw [h2, show Ac A w - 2 * (Fc A w).arg = Ac A w + (-(Fc A w).arg + -(Fc A w).arg) by ring]
  exact N4_5X.argOf_mul (hl.2 w hw) (N4_5X.argOf_mul h1 h1)

/-- The arguments near a negative and near a positive real point. -/
theorem arg_real {p : ℝ} (hp : p ≠ 0) : Tendsto Complex.arg (𝓝[H] (p : ℂ)) (𝓝 (if p < 0 then π else 0)) := by
  rcases lt_or_gt_of_ne hp with h | h
  · rw [ite_eq_left h]
    have h1 := Complex.tendsto_arg_nhdsWithin_im_nonneg_of_re_neg_of_im_zero (z := (p : ℂ)) (by simpa using h) (by simp)
    exact h1.mono_left (nhdsWithin_mono _ fun w (hw : 0 < w.im) => le_of_lt hw)
  · rw [ite_eq_right (not_lt.2 h.le)]
    have h1 := (Complex.continuousAt_arg (x := (p : ℂ)) (.inl (by simpa using h))).tendsto
    rw [Complex.arg_ofReal_of_nonneg h.le] at h1
    exact h1.mono_left nhdsWithin_le_nhds

theorem Ex_comp {A : Curve} (h : Cut A) : ∃ z, Ex A = connectedComponentIn (H \ (vp A).track 1) z := by
  have hK : IsCompact ((vp A).track 1) := N29_3.isCompact_image h.valid.1 1
  obtain ⟨R, hR, hAR⟩ := InteractingSLE.exists_closure_subset_ball hK.isBounded
  refine ⟨((R + 1 : ℝ) : ℂ) * Complex.I, h.ex.trans ((InteractingSLE.H_diff_fillH hR hAR).trans ?_)⟩
  rw [hK.isClosed.closure_eq]; rfl

/-- A free point of the line which is a limit of the exterior has a half disk in the exterior. -/
theorem free_half {A : Curve} (h : Cut A) {p : ℝ} (hp : pt p ∉ A.trace) (hc : (p : ℂ) ∈ closure (Ex A)) :
    ∃ ρ > 0, ∀ v ∈ H, ‖v - p‖ < ρ → v ∈ Ex A := by
  have hK : IsCompact ((vp A).track 1) := N29_3.isCompact_image h.valid.1 1
  rw [← h.mem_track] at hp
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hK.isClosed.isOpen_compl (p : ℂ) hp
  obtain ⟨w, hw, hwb⟩ := Metric.mem_closure_iff.1 hc ρ hρ
  obtain ⟨z, hz⟩ := Ex_comp h
  refine ⟨ρ, hρ, fun v hv hvp => ?_⟩
  have h1 : IsPreconnected (ball (p : ℂ) ρ ∩ H) := ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have h2 : w ∈ connectedComponentIn (H \ (vp A).track 1) z := hz ▸ hw
  rw [hz, connectedComponentIn_eq h2]
  have h4 : v ∈ ball (p : ℂ) ρ ∩ H := ⟨by rwa [mem_ball_iff_norm], hv⟩
  have h3 : w ∈ ball (p : ℂ) ρ ∩ H := ⟨by rw [mem_ball, dist_comm]; exact hwb, (connectedComponentIn_subset _ _ h2).1⟩
  have h5 : ball (p : ℂ) ρ ∩ H ⊆ H \ (vp A).track 1 := fun x hx => ⟨hx.2, hball hx.1⟩
  exact h1.subset_connectedComponentIn h3 h5 h4

theorem out_pos {A : Curve} (h : Cut A) {d : Side} {x : ℝ} (hx : d.sign * A.endImage d < d.sign * x) :
    ∃ p : ℝ, Fc A x = p ∧ pt p ∉ A.trace ∧ 0 < d.sign * p ∧ (p : ℂ) ∈ closure (Ex A) := by
  obtain ⟨⟨p, h1, h2⟩, -⟩ := h.out hx
  rw [← vp_edge] at hx
  obtain ⟨x', h3, h4, -⟩ := N29_8Fin.Fi_out h.valid hx
  have e : p = x' := Complex.ofReal_injective (h1.symm.trans (by rw [Fc_eq, h4]))
  refine ⟨p, h1, h2, by rw [e]; exact (N29_4Fin.extent_nonneg h.valid d 1).trans_lt h3, ?_⟩
  have h5 := (N29_8Fin.Fi_bdry h.valid (t := 1) x).1
  rw [← Fc_eq, h1] at h5
  rw [h.ex]; exact h5

/-- The exchange near a real point. -/
theorem exch_tendsto {p : ℝ} (hp : p ≠ 0) : Tendsto (fun v : ℂ => -v⁻¹) (𝓝[H] (p : ℂ)) (𝓝[H] ((-p⁻¹ : ℝ) : ℂ)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, by filter_upwards [self_mem_nhdsWithin] with v hv using inv_H hv⟩
  have h1 : ContinuousAt (fun v : ℂ => -v⁻¹) (p : ℂ) := (continuousAt_inv₀ (by exact_mod_cast hp)).neg
  have h2 := h1.tendsto
  rw [show -(p : ℂ)⁻¹ = ((-p⁻¹ : ℝ) : ℂ) by push_cast; rfl] at h2
  exact h2.mono_left nhdsWithin_le_nhds

/-- **The outer banks.** -/
theorem outer {K : ℝ} {A : Curve} (h : Cut A) {M₀ : HField} {S₀ : Set ℂ} (B₀ : Bnd K S₀ M₀) (c₀ : IsComp (H \ S₀) (Jc A '' H))
    {d : Side} {x : ℝ} (hx : d.sign * A.endImage d < d.sign * x) :
    Tendsto (fun w => hvalue M₀ (Jc A w) - chi (dual K) * (Ac A w - 2 * (Fc A w).arg) - π * chi (dual K)) (𝓝[H] (x : ℂ))
      (𝓝 (-d.sign * (-lam K + π * chi (dual K)))) := by
  obtain ⟨p, h1, h2, h3, h4⟩ := out_pos h hx
  have h5 := (h.out hx).2
  have hp : p ≠ 0 := fun e => by rw [e, mul_zero] at h3; exact lt_irrefl _ h3
  have h6 : Tendsto (Fc A) (𝓝[H] (x : ℂ)) (𝓝[H] (p : ℂ)) := tendsto_nhdsWithin_iff.2
    ⟨h1 ▸ h.lim x, by filter_upwards [self_mem_nhdsWithin] with w hw using Fc_mem h hw⟩
  -- the free half disk at the exchanged point
  have hy : -p⁻¹ ≠ 0 := neg_ne_zero.2 (inv_ne_zero hp)
  obtain ⟨ρ, hρ, h7⟩ := free_half h h2 h4
  have h8 : ∃ δ > 0, ∀ v ∈ H, ‖v - ((-p⁻¹ : ℝ) : ℂ)‖ < δ → v ∈ H \ S₀ := by
    have e1 := exch_tendsto hy
    have e2 : -(-p⁻¹)⁻¹ = p := by rw [inv_neg, inv_inv, neg_neg]
    rw [e2] at e1
    have e3 : ∀ᶠ v in 𝓝[H] ((-p⁻¹ : ℝ) : ℂ), ‖-v⁻¹ - (p : ℂ)‖ < ρ := by
      have := (e1.mono_right nhdsWithin_le_nhds).eventually (ball_mem_nhds _ hρ)
      filter_upwards [this] with v hv
      exact mem_ball_iff_norm.1 hv
    obtain ⟨δ, hδ, h9⟩ := Metric.mem_nhdsWithin_iff.1 e3
    refine ⟨δ, hδ, fun v hv hvy => SphereTopology.isComp_subset c₀ ?_⟩
    obtain ⟨w, hw, he⟩ := h.conf.2.surjOn (h7 _ (inv_H hv) (h9 ⟨by rwa [mem_ball_iff_norm], hv⟩))
    refine ⟨w, hw, ?_⟩
    show -(Fc A w)⁻¹ = v
    rw [he, inv_neg, inv_inv, neg_neg]
  obtain ⟨δ, hδ, h9⟩ := h8
  have h10 := (B₀.at' hy hδ h9).comp ((exch_tendsto hp).comp h6)
  have h11 := (arg_real hp).comp h6
  have h12 := (h10.sub ((h5.sub (h11.const_mul 2)).const_mul (chi (dual K)))).sub_const (π * chi (dual K))
  refine (h12.congr fun w => rfl).trans_eq ?_
  congr 1
  cases d
  · simp only [Side.sign] at h3 ⊢
    have hp' : p < 0 := by linarith
    rw [ite_eq_left hp', ite_eq_right (by have := inv_lt_zero.2 hp'; linarith)]
    ring
  · simp only [Side.sign] at h3 ⊢
    have hp' : 0 < p := by linarith
    rw [ite_eq_right (not_lt.2 hp'.le), ite_eq_left (by have := inv_pos.2 hp'; linarith)]
    ring

/-- **The mean of the surviving field.** -/
theorem mean_fib {K : ℝ} {A : Curve} (h : Cut A) {M₀ M₁ : HField} {S₀ S₁ : Set ℂ} (B₀ : Bnd K S₀ M₀) (B₁ : Bnd K S₁ M₁)
    (c₀ : IsComp (H \ S₀) (Jc A '' H)) {b : ℂ → ℂ} {α : ℂ → ℝ} (hb : Along b (Ioo (A.endImage .left) (A.endImage .right)))
    (hα : Lift H b α) (hS : ∀ w ∈ H, b w ∈ H \ S₁) (i : ℤ)
    (heq : ∀ w ∈ H, hvalue M₀ (Jc A w) - chi (dual K) * (Ac A w - 2 * (Fc A w).arg) - π * chi (dual K) =
      hvalue M₁ (b w) - chi (dual K) * α w + i * period (dual K)) (hv : (1 + crit K) * lam K = -lam K + π * chi (dual K)) :
    ∃ (W : ℝ) (n : ℤ), W ∈ Icc (A.endImage .left) (A.endImage .right) ∧
      (∀ w ∈ H, hvalue M₀ (Jc A w) - chi (dual K) * (Ac A w - 2 * (Fc A w).arg) - π * chi (dual K) =
        (twoNewBanks K (A.endImage .left) (A.endImage .right) W n).mean w) ∧
      ∀ x ∈ Ioo (A.endImage .left) (A.endImage .right), ∀ y : ℝ, Tendsto b (𝓝[H] (x : ℂ)) (𝓝[H] (y : ℂ)) → (x < W → y < 0) ∧ (W < x → 0 < y) := by
  have hw : ∀ w, hvalue M₀ (Jc A w) - chi (dual K) * (Ac A w - 2 * (Fc A w).arg) - π * chi (dual K) =
      N43_5Fin.word (Jc A) (fun w => Ac A w - 2 * (Fc A w).arg) (chi (dual K)) M₀ w + -(π * chi (dual K)) := fun w => by
    unfold N43_5Fin.word; ring
  have hJ := Jc_conf h
  have hJl := Jc_lift h
  have bc : ∀ r, chartBound (fun _ => -(π * chi (dual K))) r := fun r => N43_5Fin.chartBound_bdd (C := |-(π * chi (dual K))|) fun z _ => le_rfl
  refine mean_core h.edges ?_ (fun x => ⟨1, one_pos, ?_⟩) ⟨1, one_pos, ?_⟩ hα hb i (fun x hx => ?_) (fun x hx => ?_) (fun x hx y hy hby => ?_)
  · simp only [hw]
    exact (N43_5Fin.word_harm B₀.opn sdiff_subset B₀.harm (SphereTopology.isComp_subset c₀) hJ hJl).add
      (fun z _ => InnerProductSpace.harmonicAt_const _)
  · simp only [hw]
    exact N43_5Fin.chartBound_add (N43_5Fin.word_growth B₀.opn c₀ hJ hJl B₀.grow x) (bc 1)
  · have h1 := N43_5Fin.chartBound_add (N43_5Fin.word_growth_inf (χ := chi (dual K)) B₀.opn c₀ hJ hJl B₀.grow) (bc 1)
    convert h1 using 2 with w
    exact hw _
  · have h1 := outer h B₀ c₀ (d := .left) (x := x) (by simp only [Side.sign]; linarith)
    rw [hv]
    simpa [Side.sign] using h1
  · have h1 := outer h B₀ c₀ (d := .right) (x := x) (by simp only [Side.sign]; linarith)
    rw [hv]
    simpa [Side.sign] using h1
  · obtain ⟨δ, hδ, h1⟩ := cover_fin hb.diff hb.inj hb.maps (hb.bank x hx) (hby.mono_right nhdsWithin_le_nhds) one_pos
    have h2 := (B₁.at' hy hδ fun v hv hvy => by
      obtain ⟨w, hw', -, he⟩ := h1 v hv hvy
      rw [← he]; exact hS w hw').comp hby
    refine (h2.add_const (i * period (dual K))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw'
    rw [heq w hw']
    simp only [comp_apply]; ring

end IGBlueprint.Lib.N48_2Fin
