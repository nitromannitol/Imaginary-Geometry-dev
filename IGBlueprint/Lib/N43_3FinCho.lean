import IGBlueprint.Lib.N43_3FinChoWrd
import IGBlueprint.Lib.N43_3FinChoRun

/-!
# Node 43.3: the chord of the outgoing word

`chordStep : ChordStep`. The steps of the slit chart are locally constant off the listed switches; the cumulatives of the word
are the values `l.cum a t` just outside; on the five intervals these are in `(-2, 0)`, `0`, `2 - k ≥ avoid k`, `(-2, 0)` and
`(crit k, avoid k)`. Then `ae_reaches`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Bornology
open scoped NNReal ENNReal Real Classical
open QuantumZipper (Hbar)

namespace IGBlueprint.Lib.N43_3Fin.Cho

open IGBlueprint IGBlueprint.Lib

variable {a : ArmInput} {l : ArmSlit} {Φ : ℂ → ℂ} {τ : ℂ → ℝ}

theorem cum2 {t : ℝ} (h0 : 0 < t) (ht : t < l.M l.seed) : l.cum a t = 0 := by
  simp only [ArmSlit.cum, ite_eq_right (not_lt.2 h0.le), ite_eq_left ht]

section Cum

variable (P : Pln a Φ τ l.opening l.seed l.other)
include P

theorem cum1 {t : ℝ} (ht : t < 0) : l.cum a t = -2 + a.k * (2 + a.w.cum .right |l.realAt t|) / 4 := by
  have := q_pos P
  simp only [ArmSlit.cum, ite_eq_left ht, ite_eq_right (show ¬ l.q < t by linarith)]

theorem cum3 {t : ℝ} (h0 : l.M l.seed < t) (ht : t < l.M l.other) : l.cum a t = 2 - a.k := by
  have := seed_pos P
  simp only [ArmSlit.cum, ite_eq_right (show ¬ t < 0 by linarith), ite_eq_right (not_lt.2 h0.le), ite_eq_left ht]

theorem cum4 {t : ℝ} (h0 : l.M l.other < t) (ht : t < l.q) :
    l.cum a t = -a.k * (2 + a.w.cum .right |l.realAt t|) / 4 := by
  have := seed_pos P
  have := seed_lt P
  simp only [ArmSlit.cum, ite_eq_right (show ¬ t < 0 by linarith), ite_eq_right (show ¬ t < l.M l.seed by linarith),
    ite_eq_right (not_lt.2 h0.le), ite_eq_left ht, ite_eq_right (not_lt.2 ht.le)]

theorem cum5 {t : ℝ} (ht : l.q < t) : l.cum a t = a.k - 4 + a.k * a.w.cum .left |l.realAt t| / 4 := by
  have := seed_pos P
  have := seed_lt P
  have := other_lt P
  simp only [ArmSlit.cum, ite_eq_right (show ¬ t < 0 by linarith), ite_eq_right (show ¬ t < l.M l.seed by linarith),
    ite_eq_right (show ¬ t < l.M l.other by linarith), ite_eq_right (not_lt.2 ht.le), ite_eq_left ht]

/-- **The steps are locally constant off the switches.** -/
theorem steps_valid (h : Arc a) (hw : a.w.ordered) (hf : ∀ z ∈ Hbar, l.f (pt z) = pt (Φ z)) : (l.steps a).valid := by
  have hM1 := seed_pos P
  have hM2 := seed_lt P
  have hM3 := other_lt P
  have hq := q_pos P
  intro t ht
  have ht' : t ∉ l.switches a := ht
  have hmem : ∀ s ∈ ({0, l.M l.seed, l.M l.other, l.q} : Finset ℝ), t ≠ s := fun s hs e =>
    ht' (Finset.mem_union_left _ (e ▸ hs))
  have t0 := hmem 0 (by simp)
  have t1 := hmem (l.M l.seed) (by simp)
  have t2 := hmem (l.M l.other) (by simp)
  have t3 := hmem l.q (by simp)
  suffices hs : ∀ᶠ z in 𝓝 t, (z < 0 ↔ t < 0) ∧ l.cum a z = l.cum a t by
    filter_upwards [hs] with z hz
    show (if z < 0 then (-1 : ℝ) else 1) * (1 + l.cum a z) * lam a.k = (if t < 0 then (-1 : ℝ) else 1) * (1 + l.cum a t) * lam a.k
    rw [hz.2]; simp only [hz.1]
  have near : ∀ e : Side, (pre l t < 0 ∨ l.other < pre l t) → 0 < e.sign * (Φ (pre l t)).re →
      ∀ᶠ z in 𝓝 t, a.w.cum e |l.realAt z| = a.w.cum e |l.realAt t| := fun e ho hr => by
    have h1 : l.realAt t ∈ e.ray := by rw [realAt_eq hf t3]; exact hr
    have h2 := off_break P h hf t3 ht' ho (fun h0 => by rw [h0, mul_zero] at hr; exact lt_irrefl _ hr)
    exact (tendsto_realAt P hf t3).eventually (cum_near hw h1 h2)
  rcases t0.lt_or_gt with h0 | h0
  · obtain ⟨p1, p2⟩ := pre_neg P h0
    filter_upwards [Iio_mem_nhds h0, near .right (.inl p2) (by simpa [Side.sign] using re_low P h.pos p1 p2)] with z hz hc
    exact ⟨⟨fun _ => h0, fun _ => hz⟩, by rw [cum1 P hz, cum1 P h0, hc]⟩
  have hn0 : ¬ t < 0 := not_lt.2 h0.le
  rcases t1.lt_or_gt with h1 | h1
  · filter_upwards [Ioo_mem_nhds h0 h1] with z hz
    exact ⟨⟨fun hh => absurd hh (not_lt.2 hz.1.le), fun hh => absurd hh hn0⟩, by rw [cum2 hz.1 hz.2, cum2 h0 h1]⟩
  rcases t2.lt_or_gt with h2 | h2
  · filter_upwards [Ioo_mem_nhds h1 h2, Ioi_mem_nhds h0] with z hz hz0
    exact ⟨⟨fun hh => absurd hh (not_lt.2 (le_of_lt hz0)), fun hh => absurd hh hn0⟩, by rw [cum3 P hz.1 hz.2, cum3 P h1 h2]⟩
  rcases t3.lt_or_gt with h3 | h3
  · have p1 := pre_far h2 h3
    filter_upwards [Ioo_mem_nhds h2 h3, Ioi_mem_nhds h0, near .right (.inr p1)
      (by simpa [Side.sign] using h.pos.trans_le (P.realR _ p1.le).2)] with z hz hz0 hc
    exact ⟨⟨fun hh => absurd hh (not_lt.2 (le_of_lt hz0)), fun hh => absurd hh hn0⟩,
      by rw [cum4 P hz.1 hz.2, cum4 P h2 h3, hc]⟩
  · have p1 := pre_top h3
    filter_upwards [Ioi_mem_nhds h3, Ioi_mem_nhds h0, near .left (.inl (p1.trans P.opn))
      (by simpa [Side.sign] using re_top P h.pos p1)] with z hz hz0 hc
    exact ⟨⟨fun hh => absurd hh (not_lt.2 (le_of_lt hz0)), fun hh => absurd hh hn0⟩, by rw [cum5 P hz, cum5 P h3, hc]⟩

end Cum

/-- The right cumulatives of the word are the values just outside. -/
theorem word_right (hk : 0 < a.k) (hv : (l.steps a).valid) {r : ℝ} (hr : 0 ≤ r) :
    ∀ᶠ t in 𝓝[>] r, (l.word a).cum .right r = l.cum a t := by
  have h1 := N5_2Fin.cum_right_lim hk hv 0 0 hr
  rw [add_zero, zero_mul, add_zero] at h1
  filter_upwards [N5_2Fin.eventually_limR hv r, self_mem_nhdsWithin] with t ht htr
  have h2 := ht.2
  rw [← h1] at h2
  have h3 : (l.steps a).value t = (if t < 0 then (-1 : ℝ) else 1) * (1 + l.cum a t) * lam a.k := rfl
  rw [h3, ite_eq_right (not_lt.2 (hr.trans (le_of_lt htr)))] at h2
  have h4 := (N42_1Fin.lam_pos hk).ne'
  have h5 : lam a.k * (l.cum a t) = lam a.k * ((l.word a).cum .right r) := by
    show _ = lam a.k * (((l.steps a).word a.k 0 0).cum .right r)
    linarith
  exact (mul_left_cancel₀ h4 h5).symm

/-- The left cumulatives of the word are the values just outside. -/
theorem word_left (hk : 0 < a.k) (hv : (l.steps a).valid) {r : ℝ} (hr : 0 ≤ r) :
    ∀ᶠ t in 𝓝[<] (-r), (l.word a).cum .left r = l.cum a t := by
  have h1 := N5_2Fin.cum_left_lim hk hv 0 0 hr
  rw [add_zero, zero_mul, add_zero] at h1
  filter_upwards [N5_2Fin.eventually_limL hv (-r), self_mem_nhdsWithin] with t ht htr
  have h2 := ht.2
  rw [← h1] at h2
  have h3 : (l.steps a).value t = (if t < 0 then (-1 : ℝ) else 1) * (1 + l.cum a t) * lam a.k := rfl
  have htr' : t < -r := htr
  rw [h3, ite_eq_left (show t < 0 by linarith)] at h2
  have h4 := (N42_1Fin.lam_pos hk).ne'
  have h5 : lam a.k * (l.cum a t) = lam a.k * ((l.word a).cum .left r) := by
    show _ = lam a.k * (((l.steps a).word a.k 0 0).cum .left r)
    linarith
  exact (mul_left_cancel₀ h4 h5).symm

end Cho

open Cho in
/-- **The chord of the outgoing word** reaches the matching interval at a regular first time. -/
theorem chordStep : ChordStep := by
  intro a l S hK hw h hl _
  obtain ⟨Φ, τ, P, hf⟩ := pln_of_valid h hl
  have hK0 : 0 < a.K := by linarith
  have hkK : a.k * a.K = 16 := div_mul_cancel₀ _ hK0.ne'
  have hk0 : 0 < a.k := div_pos (by norm_num) hK0
  have hk2 : a.k ≤ 2 := by
    by_contra hn
    nlinarith [not_le.1 hn]
  have hk : flowing a.k := ⟨hk0, by linarith⟩
  have hv := Cho.steps_valid P h hw.1.1 hf
  have hM1 := seed_pos P
  have hM2 := seed_lt P
  have hM3 := other_lt P
  have hq := q_pos P
  -- the readings of the physical word
  have hrd : ∀ e x, 0 < a.k * (2 + a.w.cum e |x|) ∧ a.k * (2 + a.w.cum e |x|) < 8 := fun e x => by
    have h1 := hw.1.2 e |x| (abs_nonneg x)
    have h2 := hw.2 e |x| (abs_nonneg x)
    unfold avoid at h2
    exact ⟨mul_pos hk0 (by linarith), by nlinarith⟩
  have hL : ∀ r, 0 ≤ r → -2 < (l.word a).cum .left r := fun r hr => by
    obtain ⟨t, h1, h2⟩ := ((word_left hk0 hv hr).and self_mem_nhdsWithin).exists
    have h2' : t < -r := h2
    have := hrd .right (l.realAt t)
    rw [h1, cum1 P (by linarith)]; linarith
  have hA : ∀ r, 0 ≤ r → r < l.M l.other → avoid a.k ≤ (l.word a).cum .right r := fun r hr hrm => by
    unfold avoid
    rcases lt_or_ge r (l.M l.seed) with h0 | h0
    · obtain ⟨t, h1, h2⟩ := ((word_right hk0 hv hr).and (Ioo_mem_nhdsGT h0)).exists
      rw [h1, cum2 (hr.trans_lt h2.1) h2.2]; linarith
    · obtain ⟨t, h1, h2⟩ := ((word_right hk0 hv hr).and (Ioo_mem_nhdsGT hrm)).exists
      rw [h1, cum3 P (h0.trans_lt h2.1) h2.2]; linarith
  have hB : ∀ r, 0 ≤ r → l.M l.other ≤ r → r < l.q → -2 < (l.word a).cum .right r := fun r hr h0 hrq => by
    obtain ⟨t, h1, h2⟩ := ((word_right hk0 hv hr).and (Ioo_mem_nhdsGT hrq)).exists
    have := hrd .right (l.realAt t)
    rw [h1, cum4 P (h0.trans_lt h2.1) h2.2]; linarith
  have hT : ∀ r, 0 ≤ r → l.q ≤ r → crit a.k < (l.word a).cum .right r ∧ (l.word a).cum .right r < avoid a.k := fun r hr h0 => by
    obtain ⟨t, h1, h2⟩ := ((word_right hk0 hv hr).and self_mem_nhdsWithin).exists
    have := hrd .left (l.realAt t)
    unfold crit avoid
    rw [h1, cum5 P (h0.trans_lt h2)]
    constructor <;> linarith
  have hR : ∀ r, 0 ≤ r → r < l.q → -2 < (l.word a).cum .right r := fun r hr hrq => by
    rcases lt_or_ge r (l.M l.other) with h0 | h0
    · have := hA r hr h0
      unfold avoid at this; linarith
    · exact hB r hr h0 hrq
  have hready : (l.word a).ready := N5_2Fin.ready_of_cum (N5_2.word_ordered _ _ _ _) fun e => by
    cases e
    · exact hL 0 le_rfl
    · exact hR 0 le_rfl hq
  have hcr : crit a.k < -2 := by unfold crit; linarith
  refine ⟨hv, hready, ae_reaches hk hready (fun e x _ => ?_) (hM1.trans hM2) hM3 hL hR hA ?_ S⟩
  · cases e
    · exact hcr.trans (hL _ (abs_nonneg x))
    · rcases lt_or_ge |x| l.q with h0 | h0
      · exact hcr.trans (hR _ (abs_nonneg x) h0)
      · exact (hT _ (abs_nonneg x) h0).1
  · obtain ⟨r, h1, h2⟩ := ((N8_4Fin.cum_total (l.word a) .right).and (eventually_ge_atTop l.q)).exists
    rw [← h1]; exact (hT r (hq.le.trans h2) h2).2

end IGBlueprint.Lib.N43_3Fin
