import IGBlueprint.Lib.N72_7FinFnrLap

/-!
# Node 72.7, `NearStep`: the joint turn near the foot

`exists_loc`: a chart which is real near the real point `c`, with turn `0` there, has a joint argument of its increments near `c`; it is `0` on the real pairs.
`exists_A`: the joint argument of the lifted chart after such a change of coordinate.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N72_7Fin.Fnr

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1
open IGBlueprint.Lib.N4_2 (dd)
open IGBlueprint.Lib.N72_6Fin (dd_ne dd_same conv_H conv_Hbar)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N72_3Fin.Lap (em em_cont)
open QuantumZipper (H Hbar)

/-- The closed half disc. -/
def Bl (c ρ : ℝ) : Set ℂ := {z | 0 ≤ z.im ∧ ‖z - c‖ < ρ}

/-- Its pairs. -/
def Dl (c ρ : ℝ) : Set (ℂ × ℂ) := {z | z.1 ∈ Bl c ρ ∧ z.2 ∈ Bl c ρ ∧ (z.1 ≠ z.2 ∨ 0 < z.1.im)}

theorem bl_mono {c ρ ρ' : ℝ} (h : ρ ≤ ρ') : Bl c ρ ⊆ Bl c ρ' := fun _ hz => ⟨hz.1, hz.2.trans_le h⟩

theorem dl_mono {c ρ ρ' : ℝ} (h : ρ ≤ ρ') : Dl c ρ ⊆ Dl c ρ' := fun _ hz => ⟨bl_mono h hz.1, bl_mono h hz.2.1, hz.2.2⟩

theorem bl_conv (c ρ : ℝ) : Convex ℝ (Bl c ρ) := by
  have h : Bl c ρ = Hbar ∩ ball (c : ℂ) ρ := by
    ext z
    refine ⟨fun h => ⟨h.1, by rw [mem_ball, dist_eq_norm]; exact h.2⟩, fun h => ⟨h.1, by have := h.2; rwa [mem_ball, dist_eq_norm] at this⟩⟩
  rw [h]; exact conv_Hbar.inter (convex_ball _ _)

theorem bl_nhd {c ρ : ℝ} (h : 0 < ρ) : ∀ᶠ z in 𝓝[Hbar] (c : ℂ), z ∈ Bl c ρ := by
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (c : ℂ) h)] with z h1 h2
  exact ⟨h1, by rwa [mem_ball, dist_eq_norm] at h2⟩

structure Flt (ζ : ℂ → ℂ) (e : ℂ → ℝ) (c ρ : ℝ) : Prop where
  pos : 0 < ρ
  cont : ContinuousOn ζ (Bl c ρ)
  hol : DifferentiableOn ℂ ζ H
  inj : InjOn ζ (Bl c ρ)
  up : MapsTo ζ H H
  cl : MapsTo ζ (Bl c ρ) Hbar
  lift : Lift H ζ e
  real : ∀ y : ℝ, |y - c| < ρ → (ζ y).im = 0
  flat : Tendsto e (𝓝[H] (c : ℂ)) (𝓝 0)

variable {ζ : ℂ → ℂ} {e : ℂ → ℝ} {c ρ : ℝ}

/-- **The joint argument near a flat real point.** -/
theorem exists_loc (h : Flt ζ e c ρ) : ∃ ρ' ∈ Ioc 0 ρ, ∃ E : ℂ × ℂ → ℝ, ContinuousOn E (Dl c ρ') ∧ (∀ p ∈ Dl c ρ', ArgOf (E p) (dd ζ p.1 p.2)) ∧
    (∀ z ∈ H, z ∈ Bl c ρ' → E (z, z) = e z) ∧ ∀ y₁ y₂ : ℝ, |y₁ - c| < ρ' → |y₂ - c| < ρ' → y₂ < y₁ → E (y₁, y₂) = 0 ∧ (ζ y₂).re < (ζ y₁).re := by
  have hp := Real.pi_pos
  obtain ⟨δ, hδ, hN⟩ := Metric.mem_nhdsWithin_iff.1 (h.flat.eventually (Ioo_mem_nhds (show -(π / 2) < 0 by linarith) (show 0 < π / 2 by linarith)))
  set r := min δ ρ with hr
  have hr0 : 0 < r := lt_min hδ h.pos
  have hBr : Bl c r ⊆ Bl c ρ := bl_mono (min_le_right _ _)
  set N : Set ℂ := ball (c : ℂ) r ∩ H with hNd
  have hNc : Convex ℝ N := (convex_ball _ _).inter conv_H
  have hNo : IsOpen N := isOpen_ball.inter N59_2Fin.isOpen_uh
  have hNH : N ⊆ H := inter_subset_right
  have hNB : N ⊆ Bl c r := fun z hz => ⟨le_of_lt hz.2, by have := hz.1; rwa [mem_ball, dist_eq_norm] at this⟩
  have he : ∀ z ∈ N, |e z| < π / 2 := fun z hz => abs_lt.2 (hN ⟨ball_subset_ball (min_le_left _ _) hz.1, hz.2⟩)
  have hre : ∀ z ∈ N, 0 < (deriv ζ z).re := fun z hz => by
    rw [argOf_re (h.lift.2 z (hNH hz))]
    exact mul_pos (norm_pos_iff.2 (h.lift.2 z (hNH hz)).1) (Real.cos_pos_of_mem_Ioo (abs_lt.1 (he z hz)))
  -- the base point
  set z₀ : ℂ := (c : ℂ) + ((r / 2 : ℝ) : ℂ) * Complex.I with hz₀
  have z1 : z₀.im = r / 2 := by simp [hz₀]
  have z2 : ‖z₀ - c‖ < r := by
    rw [hz₀, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hr0)]; linarith
  have z3 : z₀ ∈ N := ⟨by rwa [mem_ball, dist_eq_norm], show (0 : ℝ) < z₀.im by rw [z1]; linarith⟩
  have hNN : N ×ˢ N ⊆ Dl c r := fun p hp => ⟨hNB hp.1, hNB hp.2, Or.inr (hNH hp.1)⟩
  have hst : ∀ p ∈ Dl c r, ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • (z₀, z₀) + s • p ∈ Dl c r := fun p hp s hs => by
    have k : ∀ u ∈ Bl c r, (1 - s) • z₀ + s • u ∈ Bl c r := fun u hu => bl_conv c r (hNB z3) hu (by linarith [hs.2]) hs.1 (by ring)
    exact ⟨k _ hp.1, k _ hp.2.1, (pr_star (show 0 < z₀.im by rw [z1]; linarith) p ⟨hp.1.1, hp.2.1.1, hp.2.2⟩ s hs).2.2⟩
  have hc : ContinuousOn (fun p : ℂ × ℂ => dd ζ p.1 p.2) (Dl c r) := fun p hp => by
    by_cases hq : p.1 = p.2
    · have h1 : 0 < p.1.im := hp.2.2.resolve_left fun h => h hq
      have hm : p ∈ H ×ˢ H := ⟨h1, hq ▸ h1⟩
      exact ((N4_2.continuousOn_dd N59_2Fin.isOpen_uh h.hol).continuousAt ((N59_2Fin.isOpen_uh.prod N59_2Fin.isOpen_uh).mem_nhds hm)).continuousWithinAt
    have c1 : ContinuousOn (fun z : ℂ × ℂ => ζ z.1) (Dl c r) := h.cont.comp continuousOn_fst fun _ h => hBr h.1
    have c2 : ContinuousOn (fun z : ℂ × ℂ => ζ z.2) (Dl c r) := h.cont.comp continuousOn_snd fun _ h => hBr h.2.1
    refine (((c2 p hp).sub (c1 p hp)).div (continuousWithinAt_snd.sub continuousWithinAt_fst) (sub_ne_zero.2 (Ne.symm hq))).congr_of_eventuallyEq_of_mem ?_ hp
    filter_upwards [mem_nhdsWithin_of_mem_nhds ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hq)] with z hz using dd_ne hz
  have hn : ∀ p ∈ Dl c r, dd ζ p.1 p.2 ≠ 0 := fun p hp => by
    by_cases hq : p.1 = p.2
    · rw [← hq, dd_same]; exact (h.lift.2 _ (hp.2.2.resolve_left fun h => h hq)).1
    · rw [dd_ne hq]; exact div_ne_zero (sub_ne_zero.2 fun h1 => hq (h.inj (hBr hp.1) (hBr hp.2.1) h1.symm)) (sub_ne_zero.2 (Ne.symm hq))
  obtain ⟨E, m1, m2, m3⟩ := exists_star (f := fun p : ℂ × ℂ => dd ζ p.1 p.2) hst hc hn (hNN ⟨z3, z3⟩) (a₀ := e z₀) (by
    dsimp only; rw [dd_same]; exact h.lift.2 _ (hNH z3))
  have small := small_on (hNc.prod hNc).isPreconnected (m1.mono hNN) (fun p hp => m3 p (hNN hp))
    (fun p hp => N72_7Fin.dd_pos hNc hNo (h.hol.mono hNH) hre hp.1 hp.2) (p₀ := (z₀, z₀)) ⟨z3, z3⟩ (by rw [m2]; exact he z₀ z3)
  refine ⟨r, ⟨hr0, min_le_right _ _⟩, E, m1, m3, fun z hz hzB => ?_, fun y₁ y₂ h1 h2 hlt => ?_⟩
  · have hzN : z ∈ N := ⟨by rw [mem_ball, dist_eq_norm]; exact hzB.2, hz⟩
    exact N5_3LiftBase.arg_lifts_eqOn (D := N) hNc.isPreconnected (f := deriv ζ) (a := fun w => E (w, w)) (b := e)
      (m1.comp (f := fun w : ℂ => (w, w)) (by fun_prop) fun w hw => hNN ⟨hw, hw⟩) (h.lift.1.mono hNH)
      (fun z hz => by have := m3 (z, z) (hNN ⟨hz, hz⟩); dsimp only at this; rwa [dd_same] at this) (fun z hz => h.lift.2 z (hNH hz)) z3 m2 hzN
  · have hb : ∀ y : ℝ, |y - c| < r → (y : ℂ) ∈ Bl c r := fun y hy => ⟨by simp, by rwa [← Complex.ofReal_sub, Complex.norm_real]⟩
    have hne : (y₁ : ℂ) ≠ y₂ := fun h3 => hlt.ne' (Complex.ofReal_injective h3)
    have hP : ((y₁ : ℂ), (y₂ : ℂ)) ∈ Dl c r := ⟨hb _ h1, hb _ h2, Or.inl hne⟩
    -- from above
    have hup : ∀ y : ℝ, |y - c| < r → ∀ᶠ τ : ℝ in 𝓝[>] 0, (y : ℂ) + (τ : ℂ) * Complex.I ∈ N := fun y hy => by
      have t1 : Tendsto (fun τ : ℝ => (y : ℂ) + (τ : ℂ) * Complex.I) (𝓝[>] 0) (𝓝 (y : ℂ)) := (N1_1.tendsto_up' y).mono_right nhdsWithin_le_nhds
      filter_upwards [t1.eventually (isOpen_ball.mem_nhds (show (y : ℂ) ∈ ball (c : ℂ) r by rw [mem_ball, dist_eq_norm]; exact (hb y hy).2)), self_mem_nhdsWithin] with τ h3 h4
      exact ⟨h3, by show 0 < ((y : ℂ) + (τ : ℂ) * Complex.I).im; simpa using h4⟩
    have hlim : Tendsto (fun τ : ℝ => ((y₁ : ℂ) + (τ : ℂ) * Complex.I, (y₂ : ℂ) + (τ : ℂ) * Complex.I)) (𝓝[>] 0) (𝓝[Dl c r] ((y₁ : ℂ), (y₂ : ℂ))) := by
      refine tendsto_nhdsWithin_iff.2 ⟨((N1_1.tendsto_up' y₁).mono_right nhdsWithin_le_nhds).prodMk_nhds ((N1_1.tendsto_up' y₂).mono_right nhdsWithin_le_nhds), ?_⟩
      filter_upwards [hup _ h1, hup _ h2] with τ h3 h4 using hNN ⟨h3, h4⟩
    have h3 : |E (y₁, y₂)| ≤ π / 2 := by
      refine le_of_tendsto ((m1 _ hP).tendsto.comp hlim).abs ?_
      filter_upwards [hup _ h1, hup _ h2] with τ h3 h4 using (small _ ⟨h3, h4⟩).le
    have h4 := m3 _ hP
    have hyr : ∀ y : ℝ, |y - c| < r → ζ y = ((ζ y).re : ℂ) := fun y hy => Complex.ext (by simp) (by simpa using h.real y (hy.trans_le (min_le_right _ _)))
    have h5 : dd ζ y₁ y₂ = ((((ζ y₂).re - (ζ y₁).re) / (y₂ - y₁) : ℝ) : ℂ) := by
      rw [dd_ne hne, hyr y₁ h1, hyr y₂ h2]; push_cast; simp
    have h6 : Real.sin (E (y₁, y₂)) = 0 := by
      have h7 := congrArg Complex.im h4.2
      rw [show (‖dd ζ y₁ y₂‖ : ℂ) * cis (E (y₁, y₂)) = ((‖dd ζ y₁ y₂‖ : ℝ) : ℂ) * Complex.exp ((E (y₁, y₂) : ℝ) * Complex.I) from rfl, Complex.im_ofReal_mul,
        Complex.exp_ofReal_mul_I_im] at h7
      have h8 : (dd ζ y₁ y₂).im = 0 := by rw [h5, Complex.ofReal_im]
      have h9 : ‖dd ζ y₁ y₂‖ ≠ 0 := norm_ne_zero_iff.2 h4.1
      exact (mul_eq_zero.1 (h7.symm.trans h8)).resolve_left h9
    have h7 := abs_le.1 h3
    have h8 : E (y₁, y₂) = 0 := (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith) (by linarith)).1 h6
    refine ⟨h8, ?_⟩
    have h9 := argOf_re h4
    dsimp only at h9
    rw [h8, Real.cos_zero, mul_one, h5, Complex.ofReal_re] at h9
    have h10 : 0 < ((ζ y₂).re - (ζ y₁).re) / (y₂ - y₁) := by rw [h9, ← h5]; exact norm_pos_iff.2 h4.1
    have h11 : ((ζ y₂).re - (ζ y₁).re) = ((ζ y₂).re - (ζ y₁).re) / (y₂ - y₁) * (y₂ - y₁) := (div_mul_cancel₀ _ (sub_ne_zero.2 hlt.ne)).symm
    have h12 := mul_neg_of_pos_of_neg h10 (by linarith : y₂ - y₁ < 0)
    linarith

variable {W : Angle} {T : ℝ≥0} {M : ℂ × ℂ → ℝ}

/-- **The joint argument in the coordinate at the foot.** -/
theorem exists_A (g : AllGen W) (m1 : ContinuousOn M Pr) (m2 : ∀ p ∈ Pr, ArgOf (M p) (dd (em W T) p.1 p.2)) (m3 : ∀ z ∈ H, M (z, z) = mm W T z)
    (h : Flt ζ e c ρ) (h0 : em W T (ζ c) ≠ 0) {G : ℂ → ℂ} (hG : ∀ z ∈ Bl c ρ, G z = Fm W T (ζ z)) {a : ℂ → ℝ}
    (ha : ∀ z ∈ H, a z = 2 * (Fm W T (ζ z)).arg + mm W T (ζ z) + e z) :
    ∃ r ∈ Ioc 0 ρ, ∃ A : ℂ × ℂ → ℝ, (∀ z ∈ H, A (z, z) = a z) ∧ ContinuousOn A (Dl c r) ∧
      (∀ p ∈ Dl c r, p.1 ≠ p.2 → ArgOf (A p) ((G p.2 - G p.1) / (p.2 - p.1))) ∧ (∀ z ∈ Bl c r, em W T (ζ z) ≠ 0) ∧
      ∀ y₁ y₂ : ℝ, |y₁ - c| < r → |y₂ - c| < r → y₂ < y₁ → A (y₁, y₂) = tA W T M (ζ y₁, ζ y₂) ∧ (ζ y₂).re < (ζ y₁).re := by
  obtain ⟨r₁, hr₁, E, e1, e2, e3, e4⟩ := exists_loc h
  have hcB : (c : ℂ) ∈ Bl c ρ := ⟨by simp, by simpa using h.pos⟩
  have k1 : ContinuousOn (fun z => em W T (ζ z)) (Bl c ρ) := (em_cont g).comp h.cont h.cl
  have k2 : ∀ᶠ z in 𝓝[Bl c ρ] (c : ℂ), em W T (ζ z) ≠ 0 := (k1 _ hcB).eventually (isOpen_ne.mem_nhds h0)
  obtain ⟨δ, hδ, k3⟩ := Metric.mem_nhdsWithin_iff.1 k2
  set r := min δ r₁ with hr
  have hr0 : 0 < r := lt_min hδ hr₁.1
  have b1 : Bl c r ⊆ Bl c r₁ := bl_mono (min_le_right _ _)
  have b2 : Bl c r₁ ⊆ Bl c ρ := bl_mono hr₁.2
  have k4 : ∀ z ∈ Bl c r, em W T (ζ z) ≠ 0 := fun z hz => k3 ⟨by rw [mem_ball, dist_eq_norm]; exact hz.2.trans_le (min_le_left _ _), b2 (b1 hz)⟩
  have k5 : ∀ p ∈ Dl c r, (ζ p.1, ζ p.2) ∈ Pr := fun p hp => ⟨h.cl (b2 (b1 hp.1)), h.cl (b2 (b1 hp.2.1)), by
    rcases hp.2.2 with h1 | h1
    · exact Or.inl fun h2 => h1 (h.inj (b2 (b1 hp.1)) (b2 (b1 hp.2.1)) h2)
    · exact Or.inr (h.up h1)⟩
  have b3 : Dl c r ⊆ Dl c r₁ := dl_mono (min_le_right _ _)
  classical
  set A₀ : ℂ × ℂ → ℝ := fun p => tA W T M (ζ p.1, ζ p.2) + E p with hA₀
  have c0 : ContinuousOn A₀ (Dl c r) := by
    refine ContinuousOn.add ((tA_cont g m1).comp (f := fun p : ℂ × ℂ => (ζ p.1, ζ p.2)) ?_ fun p hp => ⟨k5 p hp, k4 _ hp.1, k4 _ hp.2.1⟩) (e1.mono b3)
    exact (h.cont.comp continuousOn_fst fun _ h => b2 (b1 h.1)).prodMk (h.cont.comp continuousOn_snd fun _ h => b2 (b1 h.2.1))
  have c1 : EqOn (fun p => if p ∈ Dl c r then A₀ p else a p.1) A₀ (Dl c r) := fun p hp => ite_eq_left hp
  refine ⟨r, ⟨hr0, (min_le_right _ _).trans hr₁.2⟩, fun p => if p ∈ Dl c r then A₀ p else a p.1, fun z hz => ?_, c0.congr c1, fun p hp hne => ?_, k4, fun y₁ y₂ h1 h2 h3 => ?_⟩
  · by_cases hp : (z, z) ∈ Dl c r
    · refine (ite_eq_left hp).trans ?_
      show tA W T M (ζ z, ζ z) + E (z, z) = a z
      rw [e3 z hz (b1 hp.1), ha z hz]
      unfold tA
      rw [m3 _ (h.up hz)]; ring
    · exact ite_eq_right hp
  · have q0 : ζ p.1 ≠ ζ p.2 := fun h2 => hne (h.inj (b2 (b1 hp.1)) (b2 (b1 hp.2.1)) h2)
    have q1 := amul (tA_arg m2 (k5 p hp) (k4 _ hp.1) (k4 _ hp.2.1) q0) (e2 p (b3 hp))
    rw [dd_ne hne, div_mul_div_cancel₀ (sub_ne_zero.2 (Ne.symm q0)), ← hG _ (b2 (b1 hp.1)), ← hG _ (b2 (b1 hp.2.1))] at q1
    have := c1 hp
    dsimp only at this ⊢
    rw [this]; exact q1
  · have hb : ∀ y : ℝ, |y - c| < r → (y : ℂ) ∈ Bl c r := fun y hy => ⟨by simp, by rwa [← Complex.ofReal_sub, Complex.norm_real]⟩
    have hP : ((y₁ : ℂ), (y₂ : ℂ)) ∈ Dl c r := ⟨hb _ h1, hb _ h2, Or.inl fun h4 => h3.ne' (Complex.ofReal_injective h4)⟩
    obtain ⟨q1, q2⟩ := e4 y₁ y₂ (h1.trans_le (min_le_right _ _)) (h2.trans_le (min_le_right _ _)) h3
    refine ⟨(c1 hP).trans ?_, q2⟩
    show tA W T M _ + E _ = _
    rw [q1, add_zero]

end IGBlueprint.Lib.N72_7Fin.Fnr
