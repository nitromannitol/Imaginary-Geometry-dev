import IGBlueprint.Lib.N49_5FinSiz
import IGBlueprint.Lib.N62_7FinCrv
import IGBlueprint.Lib.N49_3FinTop
import IGBlueprint.Lib.N1_1Lift

/-!
# Node 49.5: logarithms on a half-open interval, and curves which follow each other

`exists_log`: a path on `(0, 1]` without zeros has a continuous logarithm. `log_uniq`: it is unique. `Fol Φ c d r l e`: on `[l, e]` the curve
`d` runs through the `Φ`-image of `c`, with the change of clock `r`; `Fol.part`: then the parts correspond.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N49_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N49_3Fin (exists_lift lift_const)
open IGBlueprint.Lib.N62_7Fin (Clk ofFun_reparam ofFun_congr map_ofFun part_eq)

theorem log_uniq {θ θ' : ℝ → ℂ} {a : ℝ} (ha : a ≤ 1) (h : ContinuousOn θ (Icc a 1)) (h' : ContinuousOn θ' (Icc a 1))
    (he : ∀ t ∈ Icc a 1, Complex.exp (θ t) = Complex.exp (θ' t)) (h1 : θ 1 = θ' 1) : ∀ t ∈ Icc a 1, θ t = θ' t := by
  intro t ht
  have hm : MapsTo (fun s : ℝ => 1 - s) (Icc 0 (1 - a)) (Icc a 1) := fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hc : ContinuousOn (fun s : ℝ => 1 - s) (Icc 0 (1 - a)) := by fun_prop
  have h2 := lift_const (θ := fun s => θ (1 - s)) (θ' := fun s => θ' (1 - s)) (sub_nonneg.2 ha) (h.comp hc hm) (h'.comp hc hm)
    (fun s hs => he _ (hm hs)) (t := 1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  simp only [sub_sub_cancel, sub_zero, h1, sub_self] at h2
  exact (sub_eq_zero.1 h2).symm

/-- **A logarithm on `(0, 1]`.** -/
theorem exists_log {f : ℝ → ℂ} (hf : ContinuousOn f (Ioc 0 1)) (h0 : ∀ t ∈ Ioc (0 : ℝ) 1, f t ≠ 0) (h1 : f 1 = 1) :
    ∃ L : ℝ → ℂ, ContinuousOn L (Ioc 0 1) ∧ L 1 = 0 ∧ ∀ t ∈ Ioc (0 : ℝ) 1, Complex.exp (L t) = f t := by
  have step : ∀ n : ℕ, ∃ L : ℝ → ℂ, Continuous L ∧ L 1 = 0 ∧ ∀ t ∈ Icc (1 / ((n : ℝ) + 2)) 1, Complex.exp (L t) = f t := by
    intro n
    set a : ℝ := 1 / ((n : ℝ) + 2) with ha
    have ha0 : 0 < a := by positivity
    have ha1 : a < 1 := by rw [ha, div_lt_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hm : MapsTo (fun s : ℝ => a + (1 - a) * s) (Icc 0 1) (Ioc 0 1) := fun s hs =>
      ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
    obtain ⟨θ, hθ, he⟩ := exists_lift (hf.comp (f := fun s : ℝ => a + (1 - a) * s) (by fun_prop) hm) fun s hs => h0 _ (hm hs)
    have h2 : Complex.exp (θ 1) = 1 := by
      rw [he 1 ⟨zero_le_one, le_rfl⟩]; show f (a + (1 - a) * 1) = 1; rw [mul_one, add_sub_cancel, h1]
    refine ⟨fun t => θ ((t - a) / (1 - a)) - θ 1, (hθ.comp (by fun_prop)).sub continuous_const, ?_, fun t ht => ?_⟩
    · show θ ((1 - a) / (1 - a)) - θ 1 = 0
      rw [div_self (by linarith : (1 : ℝ) - a ≠ 0), sub_self]
    · have h3 : (t - a) / (1 - a) ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (by linarith [ht.1]) (by linarith), (div_le_one (by linarith)).2 (by linarith [ht.2])⟩
      rw [Complex.exp_sub, h2, div_one, he _ h3]
      show f _ = f t
      congr 1
      show a + (1 - a) * ((t - a) / (1 - a)) = t
      rw [mul_div_cancel₀ _ (by linarith : (1 : ℝ) - a ≠ 0)]; ring
  choose L hL hL1 hLe using step
  have hN : ∀ t : ℝ, 0 < t → 1 / ((⌈1 / t⌉₊ : ℝ) + 2) ≤ t := fun t ht => by
    rw [div_le_iff₀ (by positivity)]
    have h2 := Nat.le_ceil (1 / t)
    rw [div_le_iff₀ ht] at h2; nlinarith
  have key : ∀ n m : ℕ, ∀ t, 1 / ((n : ℝ) + 2) ≤ t → 1 / ((m : ℝ) + 2) ≤ t → t ≤ 1 → L n t = L m t := fun n m t h2 h3 h4 =>
    log_uniq (a := t) h4 (hL n).continuousOn (hL m).continuousOn
      (fun r hr => (hLe n r ⟨h2.trans hr.1, hr.2⟩).trans (hLe m r ⟨h3.trans hr.1, hr.2⟩).symm) ((hL1 n).trans (hL1 m).symm) t ⟨le_rfl, h4⟩
  refine ⟨fun t => L ⌈1 / t⌉₊ t, fun t ht => ?_, hL1 _, fun t ht => hLe _ t ⟨hN t ht.1, ht.2⟩⟩
  have h5 : ContinuousWithinAt (L ⌈1 / (t / 2)⌉₊) (Ioc 0 1) t := (hL _).continuousWithinAt
  refine h5.congr_of_eventuallyEq ?_ (key _ _ t (hN t ht.1) ((hN _ (half_pos ht.1)).trans (by linarith [ht.1])) ht.2)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (half_lt_self ht.1))] with r hr hr'
  exact key _ _ r (hN r hr.1) ((hN _ (half_pos ht.1)).trans (le_of_lt hr')) hr.2

/-- A curve which is not constant is constant on no interval. -/
theorem run_moves {c : Curve} (h : c.start ≠ c.finish) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) : ∃ r ∈ Icc a b, c.run r ≠ c.run a := by
  by_contra hn
  push Not at hn
  have hL : 0 < N1_1.Lc c := N1_1.Lc_pos_of_ne h
  have h1 := N1_1.clock_eq_of_const c.rep (a := ⟨a, ha, hab.le.trans hb⟩) (b := ⟨b, ha.trans hab.le, hb⟩) hab.le fun r h1 h2 => by
    have h2 := hn r ⟨h1, h2⟩
    rw [N17_2Chart.run_coe] at h2
    rw [h2]; exact N17_2Chart.run_coe c ⟨a, ha, hab.le.trans hb⟩
  have h3 : ∀ s : unitInterval, Curve.clock c.rep s = (s : ℝ) * Curve.clock c.rep 1 := CurveRepMeasurable.cs_iff.1 (CurveRepMeasurable.rep_mem c)
  have h4 : a * N1_1.Lc c = b * N1_1.Lc c := ((h3 _).symm.trans h1).trans (h3 _)
  exact hab.ne (mul_right_cancel₀ hL.ne' h4)

/-- The inverse of a change of clock. -/
theorem inv_clock {r : ℝ → ℝ} {l e : ℝ} (hle : l ≤ e) (hm : StrictMonoOn r (Icc l e)) (hc : ContinuousOn r (Icc l e)) :
    ∃ r' : ℝ → ℝ, StrictMonoOn r' (Icc (r l) (r e)) ∧ ContinuousOn r' (Icc (r l) (r e)) ∧ (∀ t ∈ Icc l e, r' (r t) = t) ∧
      ∀ x ∈ Icc (r l) (r e), r' x ∈ Icc l e ∧ r (r' x) = x := by
  have hi := hm.injOn
  have him : r '' Icc l e = Icc (r l) (r e) := Subset.antisymm (by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨hm.monotoneOn ⟨le_rfl, hle⟩ ht ht.1, hm.monotoneOn ht ⟨hle, le_rfl⟩ ht.2⟩) (intermediate_value_Icc hle hc)
  set r' := Function.invFunOn r (Icc l e) with hr'
  have h1 : ∀ t ∈ Icc l e, r' (r t) = t := fun t ht => hi.leftInvOn_invFunOn ht
  have h2 : ∀ x ∈ Icc (r l) (r e), r' x ∈ Icc l e ∧ r (r' x) = x := fun x hx => by
    rw [← him] at hx; obtain ⟨t, ht, rfl⟩ := hx; rw [h1 t ht]; exact ⟨ht, rfl⟩
  refine ⟨r', fun x hx y hy hxy => ?_, ?_, h1, h2⟩
  · have a := h2 x hx
    have b := h2 y hy
    by_contra hn
    have := hm.monotoneOn b.1 a.1 (not_lt.1 hn)
    rw [a.2, b.2] at this; exact absurd hxy (not_lt.2 this)
  · have hK : IsCompact (Icc l e) := isCompact_Icc
    rw [← him]
    rw [continuousOn_iff_isClosed]
    intro F hF
    refine ⟨r '' (Icc l e ∩ F), ((hK.inter_right hF).image_of_continuousOn (hc.mono inter_subset_left)).isClosed, ?_⟩
    ext x
    constructor
    · rintro ⟨h2, t, ht, rfl⟩
      have h2 : r' (r t) ∈ F := h2
      rw [h1 t ht] at h2
      exact ⟨⟨t, ⟨ht, h2⟩, rfl⟩, ⟨t, ht, rfl⟩⟩
    · rintro ⟨⟨t, ⟨ht, h2⟩, rfl⟩, -⟩
      exact ⟨show r' (r t) ∈ F by rw [h1 t ht]; exact h2, ⟨t, ht, rfl⟩⟩

/-- On `[l, e]` the curve `d` runs through the `Φ`-image of `c`. -/
structure Fol (Φ : SphereMap) (c d : Curve) (r : ℝ → ℝ) (l e : ℝ) : Prop where
  sub : Icc l e ⊆ Icc 0 1
  mono : StrictMonoOn r (Icc l e)
  cont : ContinuousOn r (Icc l e)
  maps : ∀ t ∈ Icc l e, r t ∈ Icc (0 : ℝ) 1
  run : ∀ t ∈ Icc l e, d.run (r t) = Φ (c.run t)

namespace Fol

variable {Φ : SphereMap} {c d : Curve} {r : ℝ → ℝ} {l e : ℝ}

theorem mono' (h : Fol Φ c d r l e) {l' e' : ℝ} (hl : l ≤ l') (he : e' ≤ e) : Fol Φ c d r l' e' :=
  have hs := Icc_subset_Icc hl he
  ⟨hs.trans h.sub, h.mono.mono hs, h.cont.mono hs, fun t ht => h.maps t (hs ht), fun t ht => h.run t (hs ht)⟩

theorem image (h : Fol Φ c d r l e) (hle : l ≤ e) : r '' Icc l e = Icc (r l) (r e) :=
  Subset.antisymm (by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨h.mono.monotoneOn ⟨le_rfl, hle⟩ ht ht.1, h.mono.monotoneOn ht ⟨hle, le_rfl⟩ ht.2⟩) (intermediate_value_Icc hle h.cont)

/-- **The parts correspond.** -/
theorem part (h : Fol Φ c d r l e) (hle : l < e) (hΦ : ContinuousOn Φ (c.run '' Icc l e)) : (c.part l e).map Φ = d.part (r l) (r e) := by
  have hm : ∀ s ∈ Icc (0 : ℝ) 1, l + (e - l) * s ∈ Icc l e := fun s hs => ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
  have hlt : r l < r e := h.mono ⟨le_rfl, hle.le⟩ ⟨hle.le, le_rfl⟩ hle
  have hF : ContinuousOn (fun s => c.run (l + (e - l) * s)) (Icc 0 1) :=
    ((N17_2Window.continuous_run c).comp (by fun_prop)).continuousOn
  have e1 : (c.part l e).map Φ = Curve.ofFun fun s => Φ (c.run (l + (e - l) * s)) := by
    refine map_ofFun hF ?_
    exact hΦ.comp hF fun s hs => mem_image_of_mem _ (hm s hs)
  rw [e1]
  have hr : ∀ s ∈ Icc (0 : ℝ) 1, r l ≤ r (l + (e - l) * s) ∧ r (l + (e - l) * s) ≤ r e := fun s hs =>
    ⟨h.mono.monotoneOn ⟨le_rfl, hle.le⟩ (hm s hs) (hm s hs).1, h.mono.monotoneOn (hm s hs) ⟨hle.le, le_rfl⟩ (hm s hs).2⟩
  refine ofFun_reparam (φ := fun s => (r (l + (e - l) * s) - r l) / (r e - r l)) ?_ ⟨?_, ?_, ?_⟩ fun s hs => ?_
  · exact ((N17_2Window.continuous_run d).comp (by fun_prop)).continuousOn
  · intro s hs s' hs' hss
    refine div_le_div_of_nonneg_right (sub_le_sub_right (h.mono.monotoneOn (hm s hs) (hm s' hs') ?_) _) (by linarith)
    nlinarith
  · intro s hs
    exact ⟨div_nonneg (by linarith [(hr s hs).1]) (by linarith), (div_le_one (by linarith)).2 (by linarith [(hr s hs).2])⟩
  · intro x hx
    have h3 : r l + (r e - r l) * x ∈ r '' Icc l e := by
      rw [h.image hle.le]; exact ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
    obtain ⟨t, ht, h4⟩ := h3
    refine ⟨(t - l) / (e - l), ⟨div_nonneg (by linarith [ht.1]) (by linarith), (div_le_one (by linarith)).2 (by linarith [ht.2])⟩, ?_⟩
    show (r (l + (e - l) * ((t - l) / (e - l))) - r l) / (r e - r l) = x
    rw [mul_div_cancel₀ _ (by linarith : e - l ≠ 0), add_sub_cancel, h4, add_sub_cancel_left, mul_div_cancel_left₀ _ (by linarith : r e - r l ≠ 0)]
  · show d.run (r l + (r e - r l) * ((r (l + (e - l) * s) - r l) / (r e - r l))) = _
    rw [mul_div_cancel₀ _ (by linarith : r e - r l ≠ 0), add_sub_cancel]
    exact h.run _ (hm s hs)

/-- The inverse change of clock. -/
theorem symm (h : Fol Φ c d r l e) (hle : l ≤ e) {Ψ : SphereMap} (hΨ : ∀ t ∈ Icc l e, Ψ (Φ (c.run t)) = c.run t) :
    ∃ r', Fol Ψ d c r' (r l) (r e) ∧ (∀ t ∈ Icc l e, r' (r t) = t) ∧ r' (r l) = l ∧ r' (r e) = e := by
  obtain ⟨r', h1, h2, h3, h4⟩ := inv_clock hle h.mono h.cont
  have hL : l ∈ Icc l e := ⟨le_rfl, hle⟩
  have hE : e ∈ Icc l e := ⟨hle, le_rfl⟩
  refine ⟨r', ⟨fun x hx => ⟨(h.maps _ hL).1.trans hx.1, hx.2.trans (h.maps _ hE).2⟩, h1, h2, fun x hx => h.sub (h4 x hx).1, fun x hx => ?_⟩,
    h3, h3 _ hL, h3 _ hE⟩
  have a := h4 x hx
  have := h.run _ a.1
  rw [a.2] at this
  rw [this, hΨ _ a.1]

end Fol

/-- A part of a curve, in the clock of the curve. -/
theorem fol_part {c : Curve} (h : c.start ≠ c.finish) {l e : ℝ} (hl : 0 ≤ l) (hle : l < e) (he : e ≤ 1) :
    ∃ g, Fol id c (c.part l e) g l e ∧ g l = 0 ∧ g e = 1 := by
  have hF : ContinuousOn (fun s => c.run (l + (e - l) * s)) (Icc 0 1) :=
    ((N17_2Window.continuous_run c).comp (by fun_prop)).continuousOn
  obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked hF
  have hs := hφ.strict fun a b ha hab hb => by
    obtain ⟨r, hr, hne⟩ := run_moves h (a := l + (e - l) * a) (b := l + (e - l) * b) (by nlinarith) (by nlinarith) (by nlinarith)
    refine ⟨(r - l) / (e - l), ⟨?_, ?_⟩, ?_⟩
    · rw [le_div_iff₀ (by linarith)]; linarith [hr.1]
    · rw [div_le_iff₀ (by linarith)]; linarith [hr.2]
    · show c.run (l + (e - l) * ((r - l) / (e - l))) ≠ _
      rw [mul_div_cancel₀ _ (by linarith : e - l ≠ 0), add_sub_cancel]; exact hne
  have hm : MapsTo (fun t => (t - l) / (e - l)) (Icc l e) (Icc 0 1) := fun t ht =>
    ⟨div_nonneg (by linarith [ht.1]) (by linarith), (div_le_one (by linarith)).2 (by linarith [ht.2])⟩
  refine ⟨fun t => φ ((t - l) / (e - l)), ⟨Icc_subset_Icc hl he, fun a ha b hb hab => hs (hm ha) (hm hb) ?_, ?_, fun t ht => hφ.maps (hm ht), fun t ht => ?_⟩, ?_, ?_⟩
  · exact div_lt_div_of_pos_right (by linarith) (by linarith)
  · exact hφ.toClk.cont.comp (by fun_prop) hm
  · have := hφ.run _ (hm ht)
    refine this.trans ?_
    show c.run (l + (e - l) * ((t - l) / (e - l))) = c.run t
    rw [mul_div_cancel₀ _ (by linarith : e - l ≠ 0), add_sub_cancel]
  · show φ _ = 0; rw [sub_self, zero_div]; exact hφ.toClk.zero
  · show φ _ = 1; rw [div_self (by linarith : e - l ≠ 0)]; exact hφ.toClk.one

end IGBlueprint.Lib.N49_5Fin
