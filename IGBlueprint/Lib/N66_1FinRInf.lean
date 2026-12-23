import IGBlueprint.Lib.N66_1FinRFarL
import IGBlueprint.Lib.N29_7FinArg

/-!
# Node 66.1, `ReadStep`: secants of a curve which goes to infinity

`Go X b`: the curve `X` starts at `0`, goes to infinity, and `b` are its secants with `b 0 t = arg (X t)`. `Go.lim`: from each time `t₁` the secant has
asymptotically the argument of the end. `go_eq`: two such curves with the same image under two charts of `Far` type have secants related by the two lifts,
without extra turns.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N66_1Fin

open IGBlueprint IGBlueprint.Lib

/-- A curve from `0` to infinity with its secants. -/
structure Go (X : ℝ → ℂ) (b : ℝ → ℝ → ℝ) : Prop where
  cont : ContinuousOn X (Ico 0 1)
  zero : X 0 = 0
  inf : Tendsto (fun t => ‖X t‖) (𝓝[<] 1) atTop
  sec : liftedSecants (Ico 0 1) X b
  one : ∀ t ∈ Ioo (0 : ℝ) 1, b 0 t = (X t).arg

theorem slit_near {q : ℂ} (h : ‖1 - q‖ < 1) : q ∈ Complex.slitPlane := by
  refine Complex.mem_slitPlane_iff.2 (Or.inl ?_)
  have := (Complex.re_le_norm (1 - q)).trans_lt h
  rw [Complex.sub_re, Complex.one_re] at this; linarith

/-- **The secants from a time `t₁`.** -/
theorem Go.lim {X : ℝ → ℂ} {b : ℝ → ℝ → ℝ} (h : Go X b) {t₁ : ℝ} (ht₁ : t₁ ∈ Ico (0 : ℝ) 1) : Tendsto (fun t => b t₁ t - (X t).arg) (𝓝[<] 1) (𝓝 0) := by
  have hs : Icc 0 t₁ ⊆ Ico (0 : ℝ) 1 := fun r hr => ⟨hr.1, hr.2.trans_lt ht₁.2⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (h.cont.mono hs)
  have hq : Tendsto (fun t => (X t - X t₁) / X t) (𝓝[<] 1) (𝓝 1) := by
    have h1 : Tendsto (fun t => ‖X t₁ / X t‖) (𝓝[<] 1) (𝓝 0) := by
      refine (h.inf.inv_tendsto_atTop.const_mul ‖X t₁‖).congr' (Eventually.of_forall fun t => ?_) |>.trans (le_of_eq (by rw [mul_zero]))
      rw [norm_div]; rfl
    have h2 := (tendsto_const_nhds (x := (1 : ℂ))).sub (tendsto_zero_iff_norm_tendsto_zero.2 h1)
    rw [sub_zero] at h2
    refine h2.congr' ?_
    filter_upwards [h.inf.eventually (eventually_gt_atTop 0)] with t ht
    rw [sub_div, div_self (norm_pos_iff.1 ht)]
  have ha : Tendsto (fun t => ((X t - X t₁) / X t).arg) (𝓝[<] 1) (𝓝 0) := by
    have := (Complex.continuousAt_arg Complex.one_mem_slitPlane).tendsto.comp hq
    rwa [Complex.arg_one] at this
  refine ha.congr' ?_
  filter_upwards [h.inf.eventually (eventually_gt_atTop (max M 0)), Ioo_mem_nhdsLT ht₁.2] with t h1 h2
  have ht : t ∈ Ico (0 : ℝ) 1 := ⟨ht₁.1.trans h2.1.le, h2.2⟩
  have hX : X t ≠ 0 := norm_pos_iff.1 ((le_max_right _ _).trans_lt h1)
  have hqr : ∀ r ∈ Icc 0 t₁, (X t - X r) / X t ∈ Complex.slitPlane := fun r hr => by
    refine slit_near ?_
    rw [show 1 - (X t - X r) / X t = X r / X t by field_simp; ring, norm_div, div_lt_one (norm_pos_iff.2 hX)]
    exact (hM r hr).trans_lt ((le_max_left _ _).trans_lt h1)
  have hcX : ContinuousOn (fun r => (X t - X r) / X t) (Icc 0 t₁) := (continuousOn_const.sub (h.cont.mono hs)).div_const _
  have hpr : ∀ r ∈ Icc 0 t₁, (r, t) ∈ secantDomain (Ico (0 : ℝ) 1) := fun r hr => ⟨hs hr, ht, hr.2.trans_lt h2.1⟩
  have h0 : (0 : ℝ) ∈ Icc 0 t₁ := ⟨le_rfl, ht₁.1⟩
  obtain ⟨j, hj⟩ := N29_7Fin.arg_const (S := Icc 0 t₁) (x := fun r => b r t - b 0 t) (y := fun r => ((X t - X r) / X t).arg) (z := fun r => (X t - X r) / X t)
    isPreconnected_Icc ((h.sec.1.comp (f := fun r : ℝ => (r, t)) (by fun_prop) hpr).sub continuousOn_const)
    (fun r hr => ContinuousAt.comp_continuousWithinAt (g := Complex.arg) (f := fun r => (X t - X r) / X t) (Complex.continuousAt_arg (hqr r hr)) (hcX r hr))
    (fun r hr => by
      have := N27_1Fin.argOf_div' (h.sec.2 _ (hpr r hr)) (h.sec.2 _ (hpr 0 h0))
      dsimp only at this
      rwa [h.zero, sub_zero] at this)
    fun r hr => N27_3Fin.argOf_arg (Complex.slitPlane_ne_zero (hqr r hr))
  have hj0 := hj 0 h0
  rw [sub_self, h.zero, sub_zero, div_self hX, Complex.arg_one, zero_add] at hj0
  have h3 := hj t₁ ⟨ht₁.1, le_rfl⟩
  rw [← hj0, add_zero] at h3
  rw [← h3, h.one t ⟨ht₁.1.trans_lt h2.1, h2.2⟩]

/-- The lift of the secants of the image. -/
theorem Go.img {X : ℝ → ℂ} {b : ℝ → ℝ → ℝ} (h : Go X b) {F : ℂ → ℂ} {T : ℂ → ℂ → ℝ} {V : Set ℂ} (hT : PairLift V F T) {t₁ : ℝ} (ht₁ : 0 ≤ t₁)
    (hV : ∀ t ∈ Ico t₁ 1, X t ∈ V) (hi : InjOn X (Ico 0 1)) :
    liftedSecants (Ico t₁ 1) (fun t => F (X t)) (fun r t => b r t + T (X r) (X t)) := by
  have hs : Ico t₁ 1 ⊆ Ico (0 : ℝ) 1 := Ico_subset_Ico_left ht₁
  have hD : ∀ q ∈ secantDomain (Ico t₁ 1), q ∈ secantDomain (Ico (0 : ℝ) 1) := fun q hq => ⟨hs hq.1, hs hq.2.1, hq.2.2⟩
  have hne : ∀ q ∈ secantDomain (Ico t₁ 1), X q.1 ≠ X q.2 := fun q hq e => hq.2.2.ne (hi (hs hq.1) (hs hq.2.1) e)
  refine ⟨(h.sec.1.mono hD).add (hT.1.comp (f := fun q : ℝ × ℝ => (X q.1, X q.2))
    ((h.cont.comp continuousOn_fst fun q hq => hs hq.1).prodMk (h.cont.comp continuousOn_snd fun q hq => hs hq.2.1))
    fun q hq => ⟨hV _ hq.1, hV _ hq.2.1, hne q hq⟩), fun q hq => ?_⟩
  have h1 := N27_3Fin.argOf_mul (h.sec.2 q (hD q hq)) (hT.2 _ (hV _ hq.1) _ (hV _ hq.2.1) (hne q hq)).1
  rwa [mul_div_cancel₀ _ (sub_ne_zero.2 (hne q hq).symm)] at h1

/-- The secants of the image from a time `t₁`. -/
theorem Go.img_lim {X : ℝ → ℂ} {b : ℝ → ℝ → ℝ} (h : Go X b) {F : ℂ → ℂ} {T : ℂ → ℂ → ℝ} {R : ℝ} {t₁ : ℝ} (ht₁ : t₁ ∈ Ico (0 : ℝ) 1)
    (hV : ∀ t ∈ Ico t₁ 1, X t ∈ farH R)
    (hT : ∀ z ∈ farH R, Tendsto (fun w => T z w - ((F w).arg - w.arg)) (Bornology.cobounded ℂ ⊓ 𝓟 H) (𝓝 0)) :
    Tendsto (fun t => b t₁ t + T (X t₁) (X t) - (F (X t)).arg) (𝓝[<] 1) (𝓝 0) := by
  have h1 : Tendsto X (𝓝[<] 1) (Bornology.cobounded ℂ ⊓ 𝓟 H) := by
    refine tendsto_inf.2 ⟨tendsto_norm_atTop_iff_cobounded.1 h.inf, tendsto_principal.2 ?_⟩
    filter_upwards [Ico_mem_nhdsLT ht₁.2] with t ht using (hV t ht).1
  have h2 := (h.lim ht₁).add ((hT _ (hV t₁ ⟨le_rfl, ht₁.2⟩)).comp h1)
  rw [add_zero] at h2
  refine h2.congr fun t => ?_
  show _ + (T _ _ - _) = _; ring

/-- **No extra turns.** -/
theorem go_eq {X Y : ℝ → ℂ} {b c : ℝ → ℝ → ℝ} (hX : Go X b) (hY : Go Y c) (iX : InjOn X (Ico 0 1)) (iY : InjOn Y (Ico 0 1)) {F G : ℂ → ℂ} {T U : ℂ → ℂ → ℝ}
    {R R' : ℝ} (hT : PairLift (farH R) F T) (hU : PairLift (farH R') G U)
    (lT : ∀ z ∈ farH R, Tendsto (fun w => T z w - ((F w).arg - w.arg)) (Bornology.cobounded ℂ ⊓ 𝓟 H) (𝓝 0))
    (lU : ∀ z ∈ farH R', Tendsto (fun w => U z w - ((G w).arg - w.arg)) (Bornology.cobounded ℂ ⊓ 𝓟 H) (𝓝 0))
    {ρ : ℝ → ℝ} {t₁ : ℝ} (ht₁ : t₁ ∈ Ico (0 : ℝ) 1) (hρ0 : ∀ t ∈ Ico t₁ 1, ρ t ∈ Ico (0 : ℝ) 1) (hρm : StrictMonoOn ρ (Ico t₁ 1)) (hρc : ContinuousOn ρ (Ico t₁ 1))
    (hρ1 : Tendsto ρ (𝓝[<] 1) (𝓝[<] 1)) (hXV : ∀ t ∈ Ico t₁ 1, X t ∈ farH R) (hYV : ∀ t ∈ Ico t₁ 1, Y (ρ t) ∈ farH R')
    (e : ∀ t ∈ Ico t₁ 1, F (X t) = G (Y (ρ t))) :
    ∀ r ∈ Ico t₁ 1, ∀ t ∈ Ico t₁ 1, r < t → b r t + T (X r) (X t) = c (ρ r) (ρ t) + U (Y (ρ r)) (Y (ρ t)) := by
  have hs : Ico t₁ 1 ⊆ Ico (0 : ℝ) 1 := Ico_subset_Ico_left ht₁.1
  have h11 : t₁ ∈ Ico t₁ 1 := ⟨le_rfl, ht₁.2⟩
  have hD : IsPreconnected (secantDomain (Ico t₁ 1)) := (N28_2Fin.convex_secant (convex_Ico _ _)).isPreconnected
  have a1 := hX.img hT ht₁.1 hXV iX
  have hYV' : ∀ t ∈ Ico (ρ t₁) 1, Y t ∈ farH R' := fun t ht => by
    obtain ⟨t₂, ht₂, h2⟩ : ∃ t₂ ∈ Ico t₁ 1, t ≤ ρ t₂ := by
      have h3 := (hρ1.eventually (nhdsWithin_le_nhds (Ioi_mem_nhds ht.2))).and (Ico_mem_nhdsLT ht₁.2)
      obtain ⟨t₂, h4, h5⟩ := h3.exists
      exact ⟨t₂, h5, le_of_lt h4⟩
    obtain ⟨t₃, ht₃, h3⟩ := intermediate_value_Icc ht₂.1 (hρc.mono fun r hr => ⟨hr.1, hr.2.trans_lt ht₂.2⟩) ⟨ht.1, h2⟩
    rw [← h3]; exact hYV t₃ ⟨ht₃.1, ht₃.2.trans_lt ht₂.2⟩
  have a2 := hY.img hU (hρ0 t₁ h11).1 hYV' iY
  have mρ : ∀ t ∈ Ico t₁ 1, ρ t ∈ Ico (ρ t₁) 1 := fun t ht => ⟨hρm.monotoneOn h11 ht ht.1, (hρ0 t ht).2⟩
  have mD : ∀ q ∈ secantDomain (Ico t₁ 1), (ρ q.1, ρ q.2) ∈ secantDomain (Ico (ρ t₁) 1) := fun q hq => ⟨mρ _ hq.1, mρ _ hq.2.1, hρm hq.1 hq.2.1 hq.2.2⟩
  obtain ⟨j, hj⟩ := N29_7Fin.arg_const (x := fun q : ℝ × ℝ => b q.1 q.2 + T (X q.1) (X q.2)) (y := fun q : ℝ × ℝ => c (ρ q.1) (ρ q.2) + U (Y (ρ q.1)) (Y (ρ q.2)))
    (z := fun q : ℝ × ℝ => F (X q.2) - F (X q.1)) hD a1.1
    (a2.1.comp (f := fun q : ℝ × ℝ => (ρ q.1, ρ q.2)) ((hρc.comp continuousOn_fst fun q hq => hq.1).prodMk (hρc.comp continuousOn_snd fun q hq => hq.2.1)) mD)
    a1.2 fun q hq => by
      have := a2.2 _ (mD q hq)
      dsimp only at this
      rwa [← e _ hq.1, ← e _ hq.2.1] at this
  have l1 := hX.img_lim ht₁ hXV lT
  have l2 := (hY.img_lim (mρ t₁ h11 |> fun h => ⟨(hρ0 t₁ h11).1, h.2⟩) hYV' lU).comp hρ1
  have l3 := l1.sub l2
  rw [sub_zero] at l3
  have l4 : Tendsto (fun _ : ℝ => (j : ℝ) * (2 * π)) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    refine l3.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT ht₁.2] with t ht
    have h1 := hj (t₁, t) ⟨h11, ⟨ht.1.le, ht.2⟩, ht.1⟩
    dsimp only at h1
    show _ - (_ + _ - (G (Y (ρ t))).arg) = _
    rw [← e t ⟨ht.1.le, ht.2⟩]; linarith
  have hj0 : (j : ℝ) * (2 * π) = 0 := tendsto_nhds_unique tendsto_const_nhds l4
  intro r hr t ht hrt
  have := hj (r, t) ⟨hr, ht, hrt⟩
  rw [hj0, add_zero] at this
  exact this

end IGBlueprint.Lib.N66_1Fin
