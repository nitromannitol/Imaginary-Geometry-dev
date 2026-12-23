import IGBlueprint.Lib.N37_4FinBnkTwD

/-!
# Node 37.4, `LensFit`: the boundary values of the logarithm of the chart

`Cix.lg`: the logarithm of the chart of an index. `Cix.Fits.banks`: its boundary values are on the two banks of the ray after the last contact,
and at the origin they are the last contact. `Cix.Fits.gap`: the logarithm maps into the gap of the two lines.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N28_1Fin IGBlueprint.Lib.N25_6Fin
open QuantumZipper (H)
open IGBlueprint.Lib.N29_7Fin (Fine Psi Vis)
open IGBlueprint.Lib.N27_1Fin (hat)

variable {e : PlaneRay} {T s₀ s₁ t₀ t₁ u₀ : ℝ} {f g k : ℝ → ℂ} {F : ℂ → ℂ} {J : Set ℝ} {i : Cix}

/-- The place of a time on the arc. -/
def al (v : ℝ) : ℝ := Classical.choose (N29_5Fin.exists_lt v)

theorem al_mem (v : ℝ) : al v ∈ Ioo (0 : ℝ) 1 := (Classical.choose_spec (N29_5Fin.exists_lt v)).1
theorem lt_al (v : ℝ) : lt (al v) = v := (Classical.choose_spec (N29_5Fin.exists_lt v)).2

/-- Boundary values at positive positions which are arbitrarily small and have no last one. -/
theorem bnk_mk {p : ℝ → ℝ} (hu : u₀ ∈ Ico (0 : ℝ) 1) (hp : ∀ x ∈ J, 0 < p x)
    (hlim : ∀ x ∈ J, Tendsto F (𝓝[H] (x : ℂ)) (𝓝 (k (ck u₀ (p x))))) (hlow : ∀ ε > 0, ∃ x ∈ J, p x < ε)
    (htop : ∀ x ∈ J, ∃ y ∈ J, p x < p y) : Bnk F k J u₀ fun x => al (ck u₀ (p x)) := by
  refine ⟨fun x hx => ⟨?_, (al_mem _).2⟩, fun x hx => by rw [lt_al]; exact hlim x hx, fun u hu' => ?_, fun x hx => ?_⟩
  · rcases hu.1.eq_or_lt with h | h
    · rw [← h]; exact (al_mem _).1
    · exact (lt_lt_iff ⟨h, hu.2⟩ (al_mem _)).1 (by rw [lt_al]; exact ck_low (hp x hx) h)
  · obtain ⟨v, hv1, hv2⟩ := exists_between (lt_min hu' hu.2)
    have hv : v ∈ Ioo (0 : ℝ) 1 := ⟨hu.1.trans_lt hv1, hv2.trans_le (min_le_right _ _)⟩
    have h1 : 0 < ik u₀ (lt v) := ik_pos hu.1 fun h => (lt_lt_iff ⟨h, hu.2⟩ hv).2 hv1
    obtain ⟨x, hx, hxp⟩ := hlow _ h1
    refine ⟨x, hx, lt_of_lt_of_le ?_ (hv2.le.trans (min_le_left _ _))⟩
    exact (lt_lt_iff (al_mem _) hv).1 (by rw [lt_al]; exact (ck_lt_iff (hp x hx)).2 hxp)
  · obtain ⟨y, hy, hxy⟩ := htop x hx
    exact ⟨y, hy, (lt_lt_iff (al_mem _) (al_mem _)).1 (by rw [lt_al, lt_al]; exact ck_mono _ (hp x hx) (hp y hy) hxy)⟩

namespace Cix

/-- **The logarithm of the chart.** -/
def lg (i : Cix) (e : PlaneRay) (z : ℂ) : ℂ := Psi e i.t (i.plc e z)

theorem exp_lg (z : ℂ) : cexp (i.lg e z) = i.phi e z := rfl

/-- The place of a point of the base. -/
def bs (i : Cix) (x : ℝ) : ℝ := (hat i.m i.k (x : ℂ)).re

theorem Ok.bs_zero (h : i.Ok) : i.bs 0 = 0 := by unfold bs; rw [ofReal_zero, h.chart.hat_zero, zero_re]
theorem Ok.bs_mono (h : i.Ok) : StrictMonoOn i.bs (Ioo (-1) 1) := h.chart.hat_mono

theorem Ok.hat_cont (h : i.Ok) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) : ContinuousAt (hat i.m i.k) (x : ℂ) :=
  (h.chart.analyticAt (Or.inr (h.chart.real_mem hx))).continuousAt

theorem Ok.bs_cont (h : i.Ok) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) : ContinuousAt i.bs x :=
  Complex.continuous_re.continuousAt.comp ((h.hat_cont hx).comp (f := fun x : ℝ => (x : ℂ)) Complex.continuous_ofReal.continuousAt)

theorem Ok.lg_diff (h : i.Ok) (hg : e.generated) : DifferentiableOn ℂ (i.lg e) H :=
  (N29_7Fin.Psi_diff hg _).comp ((h.chart.diff.congr fun _ hz => N27_1Fin.hat_up hz).const_add _) fun _ hz => h.plc_mem e hz

/-- The limit of the logarithm at a point of the base. -/
theorem Ok.lg_lim (h : i.Ok) (hg : e.generated) {x y : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) (hy : y = frc e i.t + 2 * π + i.bs x) (hv : Vis e i.t (y : ℂ)) :
    Tendsto (i.lg e) (𝓝[H] (x : ℂ)) (𝓝 (deck 1 (Psi e i.t (y : ℂ)))) := by
  have h1 : ∀ z, i.lg e z = deck 1 (Psi e i.t (i.plc e z + 2 * π)) := fun z => by
    have h2 := N29_7Fin.Psi_period e i.t (i.plc e z) 1
    rw [Int.cast_one, mul_one] at h2
    unfold lg deck fullTurn; rw [h2]; push_cast; ring
  have h3 : Tendsto (fun z => i.plc e z + 2 * π) (𝓝[H] (x : ℂ)) (𝓝[{z | 0 ≤ z.im}] (y : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h4 : Tendsto (fun z => i.plc e z + 2 * π) (𝓝 (x : ℂ)) (𝓝 (i.plc e x + 2 * π)) := by
        unfold plc; exact ((h.hat_cont hx).const_add _).add_const _
      have h5 : i.plc e (x : ℂ) + 2 * π = (y : ℂ) := by
        unfold plc; rw [h.chart.hat_real hx, hy]; unfold bs; push_cast; ring
      rw [h5] at h4; exact h4.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      have h4 : 0 < (i.plc e z).im := h.plc_mem e hz
      show 0 ≤ (i.plc e z + 2 * π).im
      have h5 : (i.plc e z + 2 * π).im = (i.plc e z).im := by simp
      rw [h5]; exact h4.le
  rw [show i.lg e = fun z => deck 1 (Psi e i.t (i.plc e z + 2 * π)) from funext h1]
  exact ((deck_cont 1).tendsto _).comp ((N29_7Fin.Psi_cont hg hv).tendsto.comp h3)

variable {Y : ℝ → ℝ}

theorem force' (C : Cht e i.t s₀ t₀ Y) : Y 0 = frc e i.t + 2 * π := by rw [C.force]; unfold frc; ring

/-- **The positions of the points of the base.** -/
theorem Fits.exists_pos (h : i.Fits e) (hk : i.Ok) (C : Cht e i.t s₀ t₀ Y) : ∃ P : ℝ → ℝ, (∀ x ∈ Ioo (-1 : ℝ) 1, P x ∈ pst s₀ t₀ i.t ∧
    Y (P x) = Y 0 + i.bs x) ∧ StrictMonoOn P (Ioo (-1) 1) ∧ P 0 = 0 ∧ ContinuousAt P 0 := by
  have h1 : ∀ x : ℝ, ∃ p, x ∈ Ioo (-1 : ℝ) 1 → p ∈ pst s₀ t₀ i.t ∧ Y p = Y 0 + i.bs x := fun x => by
    by_cases hx : x ∈ Ioo (-1 : ℝ) 1
    · have h2 := h.pos x hx
      have h3 : Y 0 + i.bs x ∈ Y '' pst s₀ t₀ i.t := by
        rw [C.img, C.force]; unfold bs; constructor <;> linarith [h2.1, h2.2]
      obtain ⟨p, hp, he⟩ := h3
      exact ⟨p, fun _ => ⟨hp, he⟩⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose P hP using h1
  have h0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by constructor <;> norm_num
  have hm : StrictMonoOn P (Ioo (-1) 1) := fun x hx y hy hxy =>
    (C.mono.lt_iff_lt (hP x hx).1 (hP y hy).1).1 (by rw [(hP x hx).2, (hP y hy).2]; linarith [hk.bs_mono hx hy hxy])
  have hz : P 0 = 0 := C.mono.injOn (hP 0 h0).1 C.zero_mem (by rw [(hP 0 h0).2, hk.bs_zero, add_zero])
  refine ⟨P, hP, hm, hz, ?_⟩
  have hb : Tendsto i.bs (𝓝 0) (𝓝 0) := by have := (hk.bs_cont h0).tendsto; rwa [hk.bs_zero] at this
  rw [ContinuousAt, hz, tendsto_order]
  constructor
  · intro a ha
    obtain ⟨q, hq1, hq2⟩ := exists_between (max_lt ha (show -ik t₀ i.t < 0 by linarith [C.k2]))
    have hq : q ∈ pst s₀ t₀ i.t := ⟨(le_max_right _ _).trans_lt hq1, hq2.trans C.k1⟩
    have h2 := C.mono hq C.zero_mem hq2
    filter_upwards [hb.eventually (Ioi_mem_nhds (show Y q - Y 0 < 0 by linarith)), Ioo_mem_nhds h0.1 h0.2] with x hx hx1
    refine ((le_max_left _ _).trans_lt hq1).trans ((C.mono.lt_iff_lt hq (hP x hx1).1).1 ?_)
    rw [(hP x hx1).2]; linarith
  · intro a ha
    obtain ⟨q, hq1, hq2⟩ := exists_between (lt_min ha C.k1)
    have hq : q ∈ pst s₀ t₀ i.t := ⟨by linarith [C.k2], hq2.trans_le (min_le_right _ _)⟩
    have h2 := C.mono C.zero_mem hq hq1
    filter_upwards [hb.eventually (Iio_mem_nhds (show 0 < Y q - Y 0 by linarith)), Ioo_mem_nhds h0.1 h0.2] with x hx hx1
    refine ((C.mono.lt_iff_lt (hP x hx1).1 hq).1 ?_).trans (hq2.trans_le (min_le_left _ _))
    rw [(hP x hx1).2]; linarith

/-- **The boundary values are on the two banks**, and at the origin they are the last contact. -/
theorem Fits.banks (h : i.Fits e) (hk : i.Ok) (hl : Ln e) (La : Lst e i.t s₀ t₀) :
    (∃ b, Bnk (i.lg e) e.tipLog (Ioo 0 1) s₀ b) ∧ (∃ b, Bnk (i.lg e) (deck 1 ∘ e.tipLog) (Ioo (-1) 0) t₀ b) ∧
      Tendsto (fun z => pk (i.lg e z)) (𝓝[H] ((0 : ℝ) : ℂ)) (𝓝 (lineArc e.tipLog s₀)) := by
  obtain ⟨Y, C⟩ := exists_cht hl h.fresh La
  obtain ⟨P, hP, hm, hz, hc⟩ := h.exists_pos hk C
  have h0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by constructor <;> norm_num
  have hg := hl.fine.gen
  have hy : ∀ x ∈ Ioo (-1 : ℝ) 1, Y (P x) = frc e i.t + 2 * π + i.bs x := fun x hx => by rw [(hP x hx).2, force' C]
  have sR : ∀ {x : ℝ}, x ∈ Ioo (0 : ℝ) 1 → x ∈ Ioo (-1 : ℝ) 1 := fun hx => ⟨by linarith [hx.1], hx.2⟩
  have sL : ∀ {x : ℝ}, x ∈ Ioo (-1 : ℝ) 0 → x ∈ Ioo (-1 : ℝ) 1 := fun hx => ⟨hx.1, by linarith [hx.2]⟩
  have pR : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < P x := fun x hx => by have := hm h0 (sR hx) hx.1; rwa [hz] at this
  have pL : ∀ x ∈ Ioo (-1 : ℝ) 0, 0 < -P x := fun x hx => by have := hm (sL hx) h0 hx.2; rw [hz] at this; linarith
  have d1 : ∀ w, deck 1 (deck (-1) w) = w := fun w => by rw [deck_add]; simp [deck]
  refine ⟨⟨_, bnk_mk (p := P) La.s0 pR ?_ ?_ ?_⟩, ⟨_, bnk_mk (p := fun x => -P x) La.t0 pL ?_ ?_ ?_⟩, ?_⟩
  · intro x hx
    have h1 := C.rgt (P x) ⟨pR x hx, (hP x (sR hx)).1.2⟩
    have h2 := hk.lg_lim hg (sR hx) (hy x (sR hx)) h1.1
    rwa [h1.2.1, d1] at h2
  · intro ε hε
    have h1 : ∀ᶠ x in 𝓝[>] (0 : ℝ), P x < ε := (hc.tendsto.mono_left nhdsWithin_le_nhds).eventually (Iio_mem_nhds (by rw [hz]; exact hε))
    obtain ⟨x, hx, hx'⟩ := (h1.and (Ioo_mem_nhdsGT (zero_lt_one (α := ℝ)))).exists
    exact ⟨x, hx', hx⟩
  · intro x hx
    have hy' : (x + 1) / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    exact ⟨_, hy', hm (sR hx) (sR hy') (by linarith [hx.2])⟩
  · intro x hx
    have h1 := C.lft (P x) ⟨(hP x (sL hx)).1.1, by linarith [pL x hx]⟩
    have h2 := hk.lg_lim hg (sL hx) (hy x (sL hx)) h1.1
    rwa [h1.2.1] at h2
  · intro ε hε
    have h1 : ∀ᶠ x in 𝓝[<] (0 : ℝ), -ε < P x := (hc.tendsto.mono_left nhdsWithin_le_nhds).eventually (Ioi_mem_nhds (by rw [hz]; linarith))
    obtain ⟨x, hx, hx'⟩ := (h1.and (Ioo_mem_nhdsLT (show (-1 : ℝ) < 0 by norm_num))).exists
    exact ⟨x, hx', by linarith⟩
  · intro x hx
    have hy' : (x - 1) / 2 ∈ Ioo (-1 : ℝ) 0 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    exact ⟨_, hy', neg_lt_neg (hm (sL hy') (sL hx) (by linarith [hx.1]))⟩
  · have hy0 : Y 0 = frc e i.t + 2 * π + i.bs 0 := by rw [hk.bs_zero, add_zero, force' C]
    rcases La.s0.1.eq_or_lt with h1 | h1
    · rw [← h1, lineArc_zero]
      refine tendsto_pk_left ?_
      have h2 := epsi_lim hg i.t (Y 0) (w := 0) (C.f0 h1.symm)
      have h3 : Tendsto (fun z => i.plc e z + 2 * π) (𝓝[H] ((0 : ℝ) : ℂ)) (𝓝[H] (Y 0 : ℂ)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have h4 : Tendsto (fun z => i.plc e z + 2 * π) (𝓝 ((0 : ℝ) : ℂ)) (𝓝 (i.plc e ((0 : ℝ) : ℂ) + 2 * π)) := by
            unfold plc; exact ((hk.hat_cont h0).const_add _).add_const _
          have h5 : i.plc e ((0 : ℝ) : ℂ) + 2 * π = (Y 0 : ℂ) := by
            unfold plc; rw [hk.chart.hat_real h0, hy0]; unfold bs; push_cast; ring
          rw [h5] at h4; exact h4.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with z hz
          have h4 : 0 < (i.plc e z).im := hk.plc_mem e hz
          show 0 < (i.plc e z + 2 * π).im
          have h5 : (i.plc e z + 2 * π).im = (i.plc e z).im := by simp
          rw [h5]; exact h4
      have h6 : Tendsto (fun z => ‖i.phi e z‖) (𝓝[H] ((0 : ℝ) : ℂ)) (𝓝 0) := by
        have h7 := (h2.comp h3).norm
        rw [norm_zero] at h7
        refine h7.congr fun z => ?_
        show ‖epsi e i.t (i.plc e z + 2 * π)‖ = _
        have := epsi_period e i.t (i.plc e z) 1
        rw [Int.cast_one, mul_one] at this
        rw [this]; rfl
      have h8 : ∀ z, ‖i.phi e z‖ = Real.exp (i.lg e z).re := fun z => by rw [← exp_lg, Complex.norm_exp]
      simp only [h8] at h6
      exact Real.tendsto_exp_comp_nhds_zero.1 h6
    · obtain ⟨a1, a2⟩ := C.f1 h1
      have h2 := hk.lg_lim hg h0 hy0 a1
      rw [a2, d1] at h2
      rw [lineArc_mid ⟨h1, La.s0.2⟩]
      exact (continuous_pk.tendsto _).comp h2

/-- **The logarithm of the chart is in the gap.** -/
theorem Fits.gap (h : i.Fits e) (hk : i.Ok) (hl : Ln e) (La : Lst e i.t s₀ t₀) : ∀ z ∈ H, i.lg e z ∈ Gap e.tipLog (deck 1 ∘ e.tipLog) := by
  obtain ⟨Y, C⟩ := exists_cht hl h.fresh La
  obtain ⟨⟨b, B⟩, ⟨b', B'⟩, -⟩ := h.banks hk hl La
  have hg := hl.fine.gen
  have hs : ∀ z ∈ H, cexp (i.lg e z) ∈ Slit e.tipLog := by
    intro z hz
    rw [← N29_7Fin.slit_eq hl.fine, exp_lg]
    have h1 := ext_sub e _ (hk.phi_ext hg hz)
    rintro (h2 | ⟨u, hu⟩)
    · exact h1 (h2 ▸ N29_7Fin.zero_mem_trace e _)
    · rcases le_or_gt u (i.t : ℝ) with h3 | h3
      · exact h1 (Or.inr ⟨u, h3, hu⟩)
      · exact h.tail u h3.le ⟨z, hz, hu.symm⟩
  obtain ⟨c, hc, hcT⟩ := N29_5Fin.exists_lt (i.t : ℝ)
  have hlow : ∀ {u : ℝ}, u ∈ Ico (0 : ℝ) 1 → 0 < ik u i.t → u ∈ Ico 0 c := fun {u} hu h1 => by
    refine ⟨hu.1, ?_⟩
    rcases hu.1.eq_or_lt with h2 | h2
    · rw [← h2]; exact hc.1
    · refine (lt_lt_iff ⟨h2, hu.2⟩ hc).1 ?_
      unfold ik at h1; rw [ite_eq_right h2.ne'] at h1; rw [hcT]; linarith
  have hs0 := hlow La.s0 C.k1
  have ht0 := hlow La.t0 C.k2
  have hle : ∀ {u : ℝ}, u ∈ Ioo (0 : ℝ) 1 → u ≤ c → lt u ≤ i.t := fun hu h1 => by rw [← hcT]; exact (lt_le_iff hu hc).2 h1
  refine gap_of_banks hl (hk.lg_diff hg).continuousOn hs La.s0.1 La.t0.1 B B' ?_ ?_
  · exact free_near hl.fine.line hl.line' hc hs0 ht0 La.hit fun s hs t ht h1 h2 h3 => (La.max s hs t ht (hle hs h1) (hle ht h2) h3).1
  · exact free_near hl.line' hl.fine.line hc ht0 hs0 La.hit.symm fun t ht s hs h1 h2 h3 => (La.max s hs t ht (hle hs h2) (hle ht h1) h3.symm).2

end Cix
end IGBlueprint.Lib.N37_4Fin
