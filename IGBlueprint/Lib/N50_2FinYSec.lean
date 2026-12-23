import IGBlueprint.Lib.N50_2FinZSwg
import IGBlueprint.Lib.N36_2FinLwa
import IGBlueprint.Lib.N50_2FinYTrf

/-!
# Node 50.2, step `LowStep`: the arguments of moved lenses

`arl_mv`: the branch of the argument of the derivative does not change when a lens is seen from a close point. `Lk.turn`: the secants of two linked lines
differ by one integer number of full turns.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N50_2Fin.LowY

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_7Fin
open IGBlueprint.Lib.N50_2Fin.LastZ
open IGBlueprint.Lib.N36_2Fin (arl arg_tend)

variable {l : Lens} {δ : ℂ} {r₀ R : ℝ} {f h : ℝ → ℂ}

/-- The secant of the change of the logarithm. -/
def qt (δ a b : ℂ) : ℝ := ((LastZ.lam δ b - LastZ.lam δ a) / (b - a)).arg

theorem argument_of {l : Lens} (hv : l.valid) {z : ℂ} (hz : z ∈ H) {x : ℝ} (h : Tendsto (l.turn z) (𝓝[≠] z) (𝓝 x)) : l.argument z = x :=
  tendsto_nhds_unique (arg_tend hv hz) h

theorem slit_inv {x : ℂ} (h : x ∈ Complex.slitPlane) : x⁻¹ ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff_arg] at h ⊢
  refine ⟨?_, inv_ne_zero h.2⟩
  rw [Complex.arg_inv, ite_eq_right h.1]
  have := Complex.neg_pi_lt_arg x
  intro e; linarith

theorem arg_lam {ζ : ℂ} (h : ζ ∈ Far δ) : ((1 + δ * Complex.exp (-ζ))⁻¹).arg = -(cor δ ζ).im := by
  have h1 := slit h
  rw [Complex.arg_inv, ite_eq_right (Complex.slitPlane_arg_ne_pi h1)]
  show _ = -(Complex.log _).im
  rw [Complex.log_im]

theorem qt_tend {x : ℂ} {F : ℂ → ℂ} (hx : F x ∈ Far δ) (hF : ContinuousAt F x) (hi : ∀ᶠ y in 𝓝[≠] x, F y ≠ F x) :
    Tendsto (fun y => qt δ (F x) (F y)) (𝓝[≠] x) (𝓝 (-(cor δ (F x)).im)) := by
  have h1 := (hasDerivAt_lam hx).tendsto_slope
  have h2 : Tendsto F (𝓝[≠] x) (𝓝[≠] (F x)) := tendsto_nhdsWithin_iff.2 ⟨hF.tendsto.mono_left nhdsWithin_le_nhds, hi⟩
  have h3 := h1.comp h2
  have h4 : (1 + δ * Complex.exp (-F x))⁻¹ ∈ Complex.slitPlane := slit_inv (slit hx)
  have h5 := (Complex.continuousAt_arg h4).tendsto.comp h3
  rw [arg_lam hx] at h5
  refine h5.congr fun y => ?_
  show Complex.arg (slope (LastZ.lam δ) (F x) (F y)) = qt δ (F x) (F y)
  rw [slope_def_field]; rfl

/-- **The moved lens has the same branch of the argument.** -/
theorem arl_mv (hf : Frr l δ) {ζ : ℂ} (hζ : ζ ∈ H) : arl (mv l δ) ζ = arl l ζ := by
  have hm : l.liftMap ζ ∈ Far δ := hf.far (subset_closure (hf.ok.maps hζ))
  have ho : H ∈ 𝓝 ζ := hWin.isOpen.mem_nhds hζ
  have hne : ∀ᶠ y in 𝓝[≠] ζ, l.liftMap y ≠ l.liftMap ζ := by
    filter_upwards [nhdsWithin_le_nhds ho, self_mem_nhdsWithin] with y h1 h2 e
    exact h2 (hf.ok.inj (H_sub h1) (H_sub hζ) e)
  have h1 := (arg_tend hf.valid hζ).add (qt_tend hm ((hf.ok.diff ζ hζ).differentiableAt ho).continuousAt hne)
  have h2 := argument_of (l := mv l δ) hf.valid_mv hζ (h1.congr fun w => rfl)
  unfold arl
  rw [h2, lift_mv]
  show (l.liftMap ζ + cor δ (l.liftMap ζ)).im + _ = _
  rw [Complex.add_im]; ring

theorem arl_turnBy (hv : l.valid) (m : ℤ) {ζ : ℂ} (hζ : ζ ∈ H) : arl (turnBy l m) ζ = arl l ζ - m * (2 * π) := by
  have hv' : (turnBy l m).valid := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, pairLift_sub hv.2.2.2.2 m⟩
  have h2 := argument_of hv' hζ ((arg_tend hv hζ).sub_const (m * (2 * π)))
  unfold arl
  rw [h2]
  show (l.liftMap ζ).im + _ = _
  ring

theorem arl_dl (hL : LiftOK l) (j : ℤ) {ζ : ℂ} (hζ : ζ ∈ H) : arl (N36_2Fin.dl l j) ζ = arl l ζ + j * (2 * π) := by
  unfold arl
  rw [N36_2Fin.liftMap_dl hL (H_sub hζ)]
  show (deck j (l.liftMap ζ)).im + l.argument ζ = _
  unfold deck fullTurn
  simp; ring

theorem arl_dil (hv : l.valid) (hv' : (dil l r₀).valid) (hr : 0 < r₀) {ζ : ℂ} (hζ : ζ ∈ H) : arl (dil l r₀) ζ = arl l (r₀ * ζ) := by
  have hz : (r₀ : ℂ) * ζ ∈ H := N36_2Fin.Scl.smul_H hr hζ
  have hne : (r₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  have h1 : Tendsto (fun w : ℂ => (r₀ : ℂ) * w) (𝓝[≠] ζ) (𝓝[≠] (r₀ * ζ)) := tendsto_nhdsWithin_iff.2
    ⟨((continuous_const_mul (r₀ : ℂ)).tendsto ζ).mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun w hw e => hw (mul_left_cancel₀ hne e)⟩
  have h2 := argument_of hv' hζ ((arg_tend hv hz).comp h1)
  unfold arl
  rw [h2, liftMap_dil]

/-- **The secants of two linked lines** differ by one integer number of full turns. -/
theorem _root_.IGBlueprint.Lib.N50_2Fin.LastZ.Lk.turn (L : LastZ.Lk f h δ r₀ R) (hf : ProperLine f) (hh : ProperLine h) :
    ∃ M : ℤ, ∀ s t s' t', s < t → R ≤ (f s).re → R ≤ (f t).re → h s' = LastZ.lam δ (f s) → h t' = LastZ.lam δ (f t) →
      s' < t' ∧ logSecants univ h s' t' = logSecants univ f s t + qt δ (f s) (f t) + M * (2 * π) := by
  obtain ⟨h1, s₀, φ, h2, h3⟩ := L
  have cf := (logSecants_spec hf).1
  have ch := (logSecants_spec hh).1
  let S : Set (Ici r₀ × Ici r₀) := {p | p.1 < p.2}
  have hS : IsPreconnected S := by
    have hc : IsPreconnected {p : ℝ × ℝ | r₀ ≤ p.1 ∧ r₀ ≤ p.2 ∧ p.1 < p.2} := by
      refine (Convex.isPreconnected ?_)
      intro p hp q hq a b ha hb hab
      obtain ⟨p1, p2, p3⟩ := hp
      obtain ⟨q1, q2, q3⟩ := hq
      refine ⟨?_, ?_, ?_⟩
      · exact (convex_Ici r₀) p1 q1 ha hb hab
      · exact (convex_Ici r₀) p2 q2 ha hb hab
      · show a * p.1 + b * q.1 < a * p.2 + b * q.2
        rcases ha.eq_or_lt with h | h
        · have : b = 1 := by linarith
          subst h this; linarith
        · nlinarith [mul_lt_mul_of_pos_left p3 h, mul_le_mul_of_nonneg_left q3.le hb]
    have he : IsInducing fun p : Ici r₀ × Ici r₀ => ((p.1 : ℝ), (p.2 : ℝ)) := IsInducing.subtypeVal.prodMap IsInducing.subtypeVal
    refine (he.isPreconnected_image).1 ?_
    convert hc using 1
    ext ⟨x, y⟩
    constructor
    · rintro ⟨⟨a, b⟩, h, e⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exact ⟨a.2, b.2, h⟩
    · rintro ⟨a, b, h⟩
      exact ⟨(⟨x, a⟩, ⟨y, b⟩), h, rfl⟩
  have k1 : Continuous fun p : Ici r₀ × Ici r₀ => f p.1 := hf.cont.comp (continuous_subtype_val.comp continuous_fst)
  have k2 : Continuous fun p : Ici r₀ × Ici r₀ => f p.2 := hf.cont.comp (continuous_subtype_val.comp continuous_snd)
  have l1 : Continuous fun p : Ici r₀ × Ici r₀ => LastZ.lam δ (f p.1) :=
    (lam_cont δ).comp_continuous k1 fun p => (h3 p.1).1
  have l2 : Continuous fun p : Ici r₀ × Ici r₀ => LastZ.lam δ (f p.2) :=
    (lam_cont δ).comp_continuous k2 fun p => (h3 p.2).1
  have hne : ∀ p ∈ S, f p.2 - f p.1 ≠ 0 := fun p hp e => (ne_of_lt (show (p.1 : ℝ) < p.2 from hp)) (hf.inj (sub_eq_zero.1 e)).symm
  have hq : ∀ p ∈ S, ‖(LastZ.lam δ (f p.2) - LastZ.lam δ (f p.1)) / (f p.2 - f p.1) - 1‖ ≤ 1 / 3 := fun p hp =>
    lam_quot (h3 p.1).1 (h3 p.2).1 (sub_ne_zero.1 (hne p hp))
  have hx : ContinuousOn (fun p : Ici r₀ × Ici r₀ => logSecants univ h (φ p.1) (φ p.2)) S := by
    have g : Continuous fun p : Ici r₀ × Ici r₀ => ((φ p.1 : ℝ), (φ p.2 : ℝ)) :=
      ((continuous_subtype_val.comp φ.continuous).comp continuous_fst).prodMk ((continuous_subtype_val.comp φ.continuous).comp continuous_snd)
    exact ch.1.comp g.continuousOn fun p hp => ⟨trivial, trivial, φ.strictMono hp⟩
  have hy : ContinuousOn (fun p : Ici r₀ × Ici r₀ => logSecants univ f p.1 p.2 + qt δ (f p.1) (f p.2)) S := by
    have g : Continuous fun p : Ici r₀ × Ici r₀ => ((p.1 : ℝ), (p.2 : ℝ)) :=
      (continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)
    refine (cf.1.comp g.continuousOn fun p hp => ⟨trivial, trivial, hp⟩).add fun p hp => ?_
    exact ContinuousAt.comp_continuousWithinAt (g := Complex.arg) (f := fun p : Ici r₀ × Ici r₀ => (LastZ.lam δ (f p.2) - LastZ.lam δ (f p.1)) / (f p.2 - f p.1))
      (Complex.continuousAt_arg (LastZ.quot_arg (hq p hp)).1) (((l2.sub l1).continuousOn.div (k2.sub k1).continuousOn hne) p hp)
  obtain ⟨M, hM⟩ := arg_const hS hx hy (z := fun p => LastZ.lam δ (f p.2) - LastZ.lam δ (f p.1)) (fun p hp => by
    have := ch.2 (φ p.1, φ p.2) ⟨trivial, trivial, φ.strictMono hp⟩
    rwa [show h (φ p.1) = _ from (h3 p.1).2, show h (φ p.2) = _ from (h3 p.2).2] at this) fun p hp => by
      have h4 := cf.2 (p.1, p.2) ⟨trivial, trivial, hp⟩
      have h5 : (LastZ.lam δ (f p.2) - LastZ.lam δ (f p.1)) / (f p.2 - f p.1) ≠ 0 := Complex.slitPlane_ne_zero (LastZ.quot_arg (hq p hp)).1
      have h6 := N27_3Fin.argOf_mul h4 ⟨h5, (Complex.norm_mul_exp_arg_mul_I _).symm⟩
      rwa [mul_div_cancel₀ _ (hne p hp)] at h6
  refine ⟨M, fun s t s' t' hst hs ht es et => ?_⟩
  have big : ∀ s, R ≤ (f s).re → r₀ ≤ s := fun s hs => by
    by_contra hc
    exact absurd (h1 s (not_le.1 hc).le) (not_lt.2 hs)
  have a1 : s' = φ ⟨s, big s hs⟩ := hh.inj (es.trans (h3 ⟨s, big s hs⟩).2.symm)
  have a2 : t' = φ ⟨t, big t ht⟩ := hh.inj (et.trans (h3 ⟨t, big t ht⟩).2.symm)
  have hp : ((⟨s, big s hs⟩, ⟨t, big t ht⟩) : Ici r₀ × Ici r₀) ∈ S := hst
  exact ⟨by rw [a1, a2]; exact φ.strictMono hp, by rw [a1, a2]; exact hM _ hp⟩

end IGBlueprint.Lib.N50_2Fin.LowY
