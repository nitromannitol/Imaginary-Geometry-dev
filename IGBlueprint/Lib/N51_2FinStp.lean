import IGBlueprint.Lib.N51_2FinRwd
import IGBlueprint.Lib.N51_2FinTrp
import IGBlueprint.Lib.N16_1FinRst
import IGBlueprint.Lib.N16_1FinMob

/-!
# Node 51.2: the first visit of a closed part of the negative axis

`tip_of_live`: the cut at the first visit of a closed set of negative points is a segment with a first visit of its tip.
`flat_tip`: the conformal map of the rest of the domain, seen through a chart in which the target is a boundary point, is flat.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N51_2Fin

open IGBlueprint IGBlueprint.Lib.StrongMarkov IGBlueprint.Lib.N15_4Fin
open IGBlueprint.Lib.N16_1Fin (First ell Mob)
open IGBlueprint.Lib.N17_3Fin (Clocked clocked_fun)

attribute [-instance] curveTopology

local notation "I" => unitInterval

/-! ### Clocks -/

theorem vb_fun {q : ℝ → Sph} (hq : ContinuousOn q I) {P Q : Set Sph} :
    Curve.ofFun q ∈ visitBefore P Q ↔ ∃ t ∈ I, (∀ s ∈ Icc 0 t, q s ∉ Q) ∧ q t ∈ P := by
  obtain ⟨φ, h⟩ := clocked_fun hq
  constructor
  · rintro ⟨t, ht, h1, h2⟩
    obtain ⟨u, hu, rfl⟩ := h.surj ht
    refine ⟨u, hu, fun s hs => ?_, by rw [← h.run u hu]; exact h2⟩
    have hsI : s ∈ I := ⟨hs.1, hs.2.trans hu.2⟩
    rw [← h.run s hsI]
    exact h1 _ ⟨(h.maps hsI).1, h.mono hsI hu hs.2⟩
  · rintro ⟨t, ht, h1, h2⟩
    refine ⟨φ t, h.maps ht, fun s hs => ?_, by rw [h.run t ht]; exact h2⟩
    obtain ⟨u, hu, rfl⟩ := h.surj ⟨hs.1, hs.2.trans (h.maps ht).2⟩
    rw [h.run u hu]
    rcases le_total u t with h3 | h3
    · exact h1 u ⟨hu.1, h3⟩
    · have h4 : φ u = φ t := le_antisymm hs.2 (h.mono ht hu h3)
      have h5 : q u = q t := by rw [← h.run u hu, h4, h.run t ht]
      rw [h5]
      exact h1 t ⟨ht.1, le_rfl⟩

theorem vb_map {f : SphereMap} (hf : ContinuousOn f (closure half)) {d : Curve} (hd : d.trace ⊆ closure half) {P Q : Set Sph} :
    d.map f ∈ visitBefore P Q ↔ ∃ t ∈ I, (∀ s ∈ Icc 0 t, f (d.run s) ∉ Q) ∧ f (d.run t) ∈ P :=
  vb_fun (q := f ∘ d.run) (hf.comp (N1_2.continuousOn_run d) fun t ht => hd ⟨t, ht, rfl⟩)

theorem vb_tail {c : Curve} (hc : 0 < N1_1.Lc c) {E : Set Sph} {P Q : Set Sph} :
    (setStop E).tail c ∈ visitBefore P Q ↔
      ∃ t ∈ Icc (c.firstTime E) 1, (∀ s ∈ Icc (c.firstTime E) t, c.run s ∉ Q) ∧ c.run t ∈ P := by
  set σ := c.firstTime E with hσ
  have hσI : σ ∈ I := ft_mem E c
  have e : (setStop E).tail c = c.part σ 1 := after_part hc hσI
  rw [e]
  have hcont : ContinuousOn (fun s : ℝ => c.run (σ + (1 - σ) * s)) I :=
    ((N17_2Window.continuous_run c).comp (by fun_prop)).continuousOn
  have h1 := vb_fun hcont (P := P) (Q := Q)
  refine h1.trans ?_
  constructor
  · rintro ⟨t, ht, h2, h3⟩
    have h1σ : 0 ≤ 1 - σ := by linarith [hσI.2]
    refine ⟨σ + (1 - σ) * t, ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩, fun s hs => ?_, h3⟩
    rcases h1σ.eq_or_lt with h4 | h4
    · have : s = σ := le_antisymm (by have := hs.2; rw [← h4, zero_mul, add_zero] at this; exact this) hs.1
      have h5 := h2 0 ⟨le_rfl, ht.1⟩
      simp only [mul_zero, add_zero] at h5
      rwa [this]
    · have h5 := h2 ((s - σ) / (1 - σ)) ⟨div_nonneg (by linarith [hs.1]) h4.le, by rw [div_le_iff₀ h4]; linarith [hs.2]⟩
      have h6 : σ + (1 - σ) * ((s - σ) / (1 - σ)) = s := by field_simp; ring
      simp only [h6] at h5
      exact h5
  · rintro ⟨t, ht, h2, h3⟩
    rcases hσI.2.eq_or_lt with h4 | h4
    · have h5 : t = 1 := le_antisymm ht.2 (h4 ▸ ht.1)
      refine ⟨0, ⟨le_rfl, zero_le_one⟩, fun s hs => ?_, ?_⟩
      · have : s = 0 := le_antisymm hs.2 hs.1
        simp only [this, mul_zero, add_zero]
        exact h2 _ ⟨le_rfl, ht.1⟩
      · simp only [mul_zero, add_zero]
        rw [h4, ← h5]; exact h3
    · have h1σ : 0 < 1 - σ := by linarith
      refine ⟨(t - σ) / (1 - σ), ⟨div_nonneg (by linarith [ht.1]) h1σ.le, by rw [div_le_one h1σ]; linarith [ht.2]⟩, fun s hs => ?_, ?_⟩
      · refine h2 _ ⟨by nlinarith [hs.1], ?_⟩
        have := mul_le_mul_of_nonneg_left hs.2 h1σ.le
        rw [mul_div_cancel₀ _ h1σ.ne'] at this
        linarith
      · have h6 : σ + (1 - σ) * ((t - σ) / (1 - σ)) = t := by field_simp; ring
        simp only [h6]
        exact h3

/-! ### The tip -/

theorem c0_not {E : Set Sph} (h0 : pt 0 ∉ E) : c0 ∉ (setStop E).hits := N6_5Fin.c0_notMem h0

theorem live_of_hits {E : Set Sph} (hE : IsClosed E) {c : Curve} (h : c ∈ (setStop E).hits) (hf : c.finish ∉ E) : c ∈ (setStop E).live := by
  refine ⟨h, fun e => ?_⟩
  have h2 : ((setStop E).cut c).finish ∈ E := finish_cut hE h
  rw [e] at h2
  exact hf h2

theorem tip_of_live {E : Set Sph} (hE : IsClosed E) (hneg : E ⊆ realPt '' Iic 0) (h0 : pt 0 ∉ E) {a : Stage} (ha : a ∈ GoodSt)
    (hp : a.path ∈ (setStop E).live) :
    ∃ t x, First a t x ∧ a.segment t = (setStop E).cut a.path ∧ realPt (-x) ∈ E := by
  have hS := setStop_valid hE
  have hpos := ENNReal.toNNReal_pos (hitE_ne_zero hS (c0_not h0) ha) (hitE_lt_top hS ha hp).ne
  have hseg := segment_hitE hS ha hp
  set t := (hitE (setStop E) a).toNNReal with ht
  have h1 : ((setStop E).cut a.path).finish ∈ E := finish_cut hE hp.1
  rw [← hseg, N6_4Fin.finish_segment ha hpos] at h1
  obtain ⟨u, hu, hu'⟩ := hneg h1
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [← hu'] at h1
    exact h0 (by simpa [realPt] using h1)
  have hx : 0 < -u := by
    have : u ≤ 0 := hu
    exact neg_pos.2 (lt_of_le_of_ne this hu0)
  refine ⟨t, -u, ⟨ha, hpos, hx, ?_, fun s hs he => ?_⟩, hseg, ?_⟩
  · rw [neg_neg]; exact (OnePoint.coe_injective hu').symm
  · rw [neg_neg] at he
    have hs0 : 0 < s := by
      refine pos_iff_ne_zero.2 fun h0 => ?_
      rw [h0, ha.1.1.1] at he
      exact hu0 (Complex.ofReal_eq_zero.1 he.symm)
    have hh : a.segment s ∈ (setStop E).hits := by
      refine ⟨1, ?_⟩
      have e1 : (a.segment s).rep 1 = (a.segment s).finish := (N17_2Chart.run_coe _ 1).symm
      rw [e1, N6_4Fin.finish_segment ha hs0, he]
      have h2 : realPt u = pt (a.η t) := hu'
      show realPt u ∈ E
      rw [h2]; exact h1
    have := (hitE_le_iff hS ha s).2 hh
    rw [← ENNReal.coe_toNNReal (hitE_lt_top hS ha hp).ne] at this
    exact absurd (ENNReal.coe_le_coe.1 this) (not_le.2 hs)
  · rw [neg_neg, hu']; exact h1

theorem seen_of_trace {a : Stage} (ha : a ∈ GoodSt) {t : ℝ≥0} (ht : 0 < t) {y : ℝ} (hy : 0 ≤ y) (h : realPt y ∈ (a.segment t).trace) :
    Seen a t y := by
  rcases hy.eq_or_lt with h0 | h0
  · exact Or.inl h0.symm
  rw [trace_segment ha ht] at h
  obtain ⟨_, ⟨s, hs, rfl⟩, h1⟩ := h
  exact Or.inr ⟨h0, s, hs.2, OnePoint.coe_injective h1⟩

end IGBlueprint.Lib.N51_2Fin
