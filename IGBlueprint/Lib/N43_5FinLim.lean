import IGBlueprint.Lib.N43_5FinTra
import IGBlueprint.Lib.N28_2FinPerPull
import IGBlueprint.Lib.N25_6FinRay

/-!
# Node 43.5: the boundary values of a Poisson word in another chart

`side_limit`: let `u` be a Poisson word in the chart `G` of `W` (with the winding of `G`), and let `F` be another chart into `W`. Off
the finitely many points of the bank which `trn G F` sends to `∞` or to a change of the word, the values of `u` in the chart `F` (with
the winding of `F`) have locally constant boundary limits.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function
open scoped Real
open SupercriticalConformalCovariance (IsConformalBijection)

namespace IGBlueprint.Lib.N43_5Fin

open IGBlueprint IGBlueprint.Lib.N30_2Fin

theorem cayInv_im_eq {v : ℂ} (h : ‖v‖ = 1) : (cayInv v).im = 0 := by
  rcases eq_or_ne (1 + v) 0 with h0 | h0
  · unfold cayInv
    rw [h0, div_zero, Complex.zero_im]
  by_contra hne
  have h1 := cay_cayInv h0
  rcases lt_or_gt_of_ne hne with h2 | h2
  · have h3 : ‖v⁻¹‖ < 1 := by
      have e : v⁻¹ = cay (-cayInv v) := by
        have hv : v ≠ 0 := by rintro rfl; simp at h
        have h4 : 1 + Complex.I * -cayInv v = 2 / (1 + v) := by
          unfold cayInv; field_simp; rw [Complex.I_sq]; ring
        have h5 : 1 - Complex.I * -cayInv v = 2 * v / (1 + v) := by
          unfold cayInv; field_simp; rw [Complex.I_sq]; ring
        rw [cay, h4, h5]
        field_simp
      rw [e]
      exact norm_cay_lt (by rw [Complex.neg_im]; linarith)
    rw [norm_inv, h, inv_one] at h3
    exact lt_irrefl _ h3
  · have h3 := norm_cay_lt h2
    rw [h1, h] at h3
    exact lt_irrefl _ h3

theorem continuousAt_cayInv {v : ℂ} (h : 1 + v ≠ 0) : ContinuousAt cayInv v := by
  unfold cayInv
  exact (continuousAt_const.mul (continuousAt_const.sub continuousAt_id)).div (continuousAt_const.add continuousAt_id) h

variable {W : Set ℂ} {G F : ℂ → ℂ}

/-- The exceptional values. -/
def bad (b : Steps) : Set ℂ := insert (-1) ((fun x : ℝ => cay x) '' (b.changes : Set ℝ))

theorem finite_bad (b : Steps) : (bad b).Finite := (b.changes.finite_toSet.image _).insert _

/-- The transition map with its boundary values. -/
def Two.full (_ : Two W G F) : ℂ → ℂ := extendFrom H (trn G F)

theorem Two.full_in (t : Two W G F) {w : ℂ} (hw : w ∈ H) : t.full w = trn G F w :=
  extendFrom_eq (subset_closure hw) ((t.dtrn.continuousOn w hw).tendsto)

theorem Two.full_bank (t : Two W G F) {x : ℝ} (hx : Bank W F x) : t.full x = t.val x := by
  have := Two.neBot x
  exact extendFrom_eq (mem_closure_iff_nhdsWithin_neBot.2 this) (t.val_spec hx).2.1

theorem Two.cont_full (t : Two W G F) : ContinuousOn t.full (H ∪ (fun r : ℝ => (r : ℂ)) '' {x | Bank W F x}) := by
  refine continuousOn_extendFrom ?_ ?_
  · rintro _ (h | ⟨x, -, rfl⟩)
    · exact subset_closure h
    · exact mem_closure_iff_nhdsWithin_neBot.2 (Two.neBot x)
  · rintro _ (h | ⟨x, hx, rfl⟩)
    · exact ⟨_, (t.dtrn.continuousOn _ h).tendsto⟩
    · exact ⟨_, (t.val_spec hx).2.1⟩

/-- **The boundary values in the second chart.** -/
theorem side_limit (t : Two W G F) {u : ℂ → ℝ} {αG α : ℂ → ℝ} {χ : ℝ} {b : Steps} (hb : b.valid) (hG : Lift H G αG)
    (hF : Lift H F α) (hu : ∀ v ∈ H, u (G v) - χ * αG v = b.mean v) {x : ℝ} (hx : Bank W F x) (hbad : t.val x ∉ bad b) :
    ∃ c : ℝ, ∀ᶠ y : ℝ in 𝓝 x, Tendsto (fun w => u (F w) - χ * α w) (𝓝[H] (y : ℂ)) (𝓝 c) := by
  classical
  -- the points of the bank with a good value
  have hreal : ContinuousOn (fun y : ℝ => t.full y) {x | Bank W F x} :=
    t.cont_full.comp Complex.continuous_ofReal.continuousOn fun y hy => .inr ⟨y, hy, rfl⟩
  have hca : ContinuousAt (fun y : ℝ => t.full y) x := hreal.continuousAt (isOpen_bank.mem_nhds hx)
  have hne1 : 1 + t.val x ≠ 0 := fun h => hbad (.inl (by linear_combination h))
  -- the finite point over `x`
  set p : ℝ → ℝ := fun y => (cayInv (t.full y)).re with hp
  have hpc : ContinuousAt p x := by
    have h1 : ContinuousAt cayInv (t.full x) := continuousAt_cayInv (by rw [t.full_bank hx]; exact hne1)
    exact Complex.continuous_re.continuousAt.comp (ContinuousAt.comp (f := fun y : ℝ => t.full y) h1 hca)
  have hpv : ∀ {y : ℝ}, Bank W F y → cayInv (t.full y) = p y := fun {y} hy => by
    apply Complex.ext
    · simp [hp]
    · rw [Complex.ofReal_im, t.full_bank hy]
      exact cayInv_im_eq (t.val_spec hy).1
  have hpx : p x ∉ b.changes := fun h => hbad (.inr ⟨p x, h, by
    show cay (p x) = _
    rw [← hpv hx, t.full_bank hx, cay_cayInv hne1]⟩)
  have hev : ∀ᶠ y : ℝ in 𝓝 x, Bank W F y ∧ t.full y ∉ bad b ∧ b.value (p y) = b.value (p x) := by
    refine Filter.Eventually.and (isOpen_bank.mem_nhds hx) (Filter.Eventually.and ?_ (hpc.eventually (hb _ hpx)))
    exact hca.eventually ((finite_bad b).isClosed.isOpen_compl.mem_nhds (show t.full (x : ℂ) ∈ (bad b)ᶜ by rw [t.full_bank hx]; exact hbad))
  obtain ⟨ε, hε, hI⟩ := Metric.eventually_nhds_iff_ball.1 hev
  set I : Set ℝ := ball x ε with hId
  have hIc : IsPreconnected I := (convex_ball x ε).isPreconnected
  have hgood : ∀ {y : ℝ}, y ∈ I → 1 + t.full y ≠ 0 := fun {y} hy h => (hI y hy).2.1 (.inl (by linear_combination h))
  have hin : ∀ {w : ℂ}, w ∈ H → ‖t.full w‖ < 1 := fun {w} hw => by
    rw [t.full_in hw]; exact mem_ball_zero_iff.1 (t.mtrn hw)
  have hin1 : ∀ {w : ℂ}, w ∈ H → 1 + t.full w ≠ 0 := fun {w} hw h => by
    have h1 := hin hw
    rw [show t.full w = -1 by linear_combination h, norm_neg, norm_one] at h1
    exact lt_irrefl _ h1
  -- the transition map in the half-plane
  set Ψ : ℂ → ℂ := fun w => cayInv (t.full w) with hΨ
  have hΨH : EqOn Ψ (fun w => invFunOn G H (F w)) H := fun w hw => by
    show cayInv (t.full w) = _
    rw [t.full_in hw, trn, cayInv_cay (le_of_lt (t.back hw))]
  have hsub : H ∪ (fun r : ℝ => (r : ℂ)) '' I ⊆ H ∪ (fun r : ℝ => (r : ℂ)) '' {x | Bank W F x} :=
    union_subset_union_right _ (image_mono fun y hy => (hI y hy).1)
  have hΨc : ContinuousOn Ψ (H ∪ (fun r : ℝ => (r : ℂ)) '' I) := by
    intro w hw
    refine ContinuousAt.comp_continuousWithinAt (g := cayInv) (f := t.full) ?_ ((t.cont_full.mono hsub) w hw)
    rcases hw with h | ⟨y, hy, rfl⟩
    · exact continuousAt_cayInv (hin1 h)
    · exact continuousAt_cayInv (hgood hy)
  have hfi : InjOn t.full (H ∪ (fun r : ℝ => (r : ℂ)) '' I) := by
    rintro w (hw | ⟨y, hy, rfl⟩) v (hv | ⟨y', hy', rfl⟩) h
    · rw [t.full_in hw, t.full_in hv] at h
      exact t.itrn hw hv h
    · have h1 := hin hw
      rw [h, t.full_bank (hI y' hy').1, (t.val_spec (hI y' hy').1).1] at h1
      exact absurd h1 (lt_irrefl _)
    · have h1 := hin hv
      rw [← h, t.full_bank (hI y hy).1, (t.val_spec (hI y hy).1).1] at h1
      exact absurd h1 (lt_irrefl _)
    · have h' : t.full (y : ℂ) = t.full (y' : ℂ) := h
      rw [t.full_bank (hI y hy).1, t.full_bank (hI y' hy').1] at h'
      show (y : ℂ) = y'
      rw [t.val_inj (hI y hy).1 (hI y' hy').1 h']
  have hne : ∀ w ∈ H ∪ (fun r : ℝ => (r : ℂ)) '' I, 1 + t.full w ≠ 0 := by
    rintro w (hw | ⟨y, hy, rfl⟩)
    · exact hin1 hw
    · exact hgood hy
  have hΨi : InjOn Ψ (H ∪ (fun r : ℝ => (r : ℂ)) '' I) := fun w hw v hv h => hfi hw hv (by
    rw [← cay_cayInv (hne w hw), ← cay_cayInv (hne v hv)]
    exact congrArg cay h)
  have hΨd : DifferentiableOn ℂ Ψ H := t.dback.congr hΨH
  have hΨm : MapsTo Ψ H H := fun w hw => by rw [hΨH hw]; exact t.back hw
  have hΨr : ∀ y ∈ I, (Ψ y).im = 0 := fun y hy => by
    show (cayInv (t.full y)).im = 0
    rw [hpv (hI y hy).1, Complex.ofReal_im]
  obtain ⟨a, ha, ha0⟩ := N4_5.exists_lift_calibrated hΨd hΨm isOpen_ball hIc hΨc hΨi hΨr
  -- the two arguments differ by a constant
  have hl : Lift H Ψ fun w => α w - αG (invFunOn G H (F w)) :=
    N6_4Fin.lift_congr (N28_2FinPer.lift_pull t.conf.1 t.conf.2.injOn hG t.diff (by rw [t.conf.2.image_eq]; exact t.maps) hF) hΨH
  have hcst : ∀ w ∈ H, α w - αG (invFunOn G H (F w)) - a w = α Complex.I - αG (invFunOn G H (F Complex.I)) - a Complex.I :=
    fun w hw => N7_3Fin.lift_diff (convex_halfSpace_im_gt 0).isPreconnected hl ha hw I_mem_H
  set n := α Complex.I - αG (invFunOn G H (F Complex.I)) - a Complex.I
  refine ⟨b.value (p x) - χ * 0 - χ * n, ?_⟩
  filter_upwards [hev, isOpen_ball.mem_nhds (mem_ball_self hε : x ∈ I)] with y hy hyI
  have h1 : Tendsto Ψ (𝓝[H] (y : ℂ)) (𝓝[H] (p y : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h := (hΨc (y : ℂ) (.inr ⟨y, hyI, rfl⟩)).mono_left (nhdsWithin_mono _ subset_union_left)
      rwa [show Ψ (y : ℂ) = (p y : ℂ) from hpv hy.1] at h
    · filter_upwards [self_mem_nhdsWithin] with w hw using hΨm hw
  have hpy : p y ∉ b.changes := fun h => hy.2.1 (.inr ⟨p y, h, by
    show cay (p y) = _
    rw [← hpv hy.1, cay_cayInv (hgood hyI)]⟩)
  have h2 := ((N25_6Fin.mean_spec hb).2.2 (p y) hpy).comp h1
  rw [hy.2.2] at h2
  refine ((h2.sub ((ha0 y hyI).const_mul χ)).sub_const (χ * n)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  have h3 := hu _ (t.back hw)
  rw [t.fwd hw] at h3
  show b.mean (Ψ w) - χ * a w - χ * n = _
  rw [hΨH hw]
  show b.mean (invFunOn G H (F w)) - _ - _ = _
  rw [← h3, ← hcst w hw]
  ring

end IGBlueprint.Lib.N43_5Fin
