import MoT.Sk09Def
import MoT.S08S1A
import MoT.S08S1B

/-!
# Piece 9h, part A: the clock of the inward curve

`inwardCurve a` runs from `0` to `∞`. For a ray `a` whose points visited once are dense in time there is a strictly decreasing clock `τ` from the line
onto `(0,1)`: the curve is at `1 / a.η s` at the time `τ s` (`Clock`, `exists_clock`). So the slit region is the slit plane (`slitReg_inward`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped Real

namespace MoT.S09H

open S08C S08S1 S13C0 Sk09

/-- `τ` is the clock of the inward curve: it is at `1 / a.η s` at the time `τ s`. -/
structure Clock (a : PlaneRay) (τ : ℝ → ℝ) : Prop where
  anti : StrictAnti τ
  cont : Continuous τ
  range : range τ = Ioo 0 1
  run : ∀ s, (inwardCurve a).run (τ s) = pt (a.η s)⁻¹
  zero : (inwardCurve a).run 0 = pt 0
  one : (inwardCurve a).run 1 = pole

/-- A path without pauses, and the curve which it represents. -/
theorem run_of_once {F : ℝ → Sph} (hF : ContinuousOn F unitInterval)
    (h : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ t ∈ Ioo a b, ∀ u ∈ Icc (0 : ℝ) 1, F u = F t → u = t) :
    ∃ φ : unitInterval ≃o unitInterval, ∀ t : unitInterval, (Curve.ofFun F).run t = F (φ t) :=
  N28_4.run_param_of_noPause hF fun x y hxy hc => by
    obtain ⟨t, ht, hu⟩ := h x y x.2.1 hxy y.2.2
    have h1 := hc ⟨t, x.2.1.trans ht.1.le, ht.2.le.trans y.2.2⟩ ⟨ht.1.le, ht.2.le⟩
    exact ht.1.ne (hu x x.2 h1.symm)

theorem continuous_sig : Continuous N24_5Ray.sig := by
  unfold N24_5Ray.sig
  exact Real.continuous_exp.div (continuous_const.add Real.continuous_exp) fun u => by positivity

theorem invert_injective : Function.Injective invert := by
  have : Function.Involutive invert := fun x => by
    induction x using OnePoint.rec with
    | infty => simp [invert, pole, pt]
    | coe z =>
      by_cases hz : z = 0
      · simp [invert, pole, pt, hz]
      · simp [invert, pole, pt, hz]
  exact this.injective

theorem invert_pt {z : ℂ} (hz : z ≠ 0) : invert (pt z) = pt z⁻¹ := by simp [invert, pt, hz]
theorem invert_zero : invert (pt 0) = pole := by simp [invert, pt]
theorem invert_pole : invert pole = pt 0 := by simp [invert, pole]

/-- The path in time `[0,1]` visits points once in each interval, if the ray does. -/
theorem once_pathFun {e : PlaneRay} (h : N37_4Fin.Ln e) (hO : ∀ a b : ℝ, a < b → ∃ t ∈ Ioo a b, ∀ u, e.η u = e.η t → u = t) :
    ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
      ∃ t ∈ Ioo a b, ∀ u ∈ Icc (0 : ℝ) 1, N24_5Ray.pathFun e u = N24_5Ray.pathFun e t → u = t := by
  have hs : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ v, N24_5Ray.sig v = t := fun t ht => by
    refine ⟨Real.log (t / (1 - t)), ?_⟩
    have h1 : 0 < 1 - t := by linarith [ht.2]
    unfold N24_5Ray.sig
    rw [Real.exp_log (div_pos ht.1 h1)]
    field_simp; ring
  intro a b ha hab hb
  obtain ⟨a', ha1, ha2⟩ := exists_between hab
  obtain ⟨b', hb1, hb2⟩ := exists_between ha2
  obtain ⟨p, hp⟩ := hs a' ⟨by linarith, by linarith⟩
  obtain ⟨q, hq⟩ := hs b' ⟨by linarith, by linarith⟩
  obtain ⟨v, hv, hu⟩ := hO p q (N24_5Ray.sig_strictMono.lt_iff_lt.1 (by rw [hp, hq]; exact hb1))
  have h3 : a' < N24_5Ray.sig v := hp ▸ N24_5Ray.sig_strictMono hv.1
  have h4 : N24_5Ray.sig v < b' := hq ▸ N24_5Ray.sig_strictMono hv.2
  refine ⟨N24_5Ray.sig v, ⟨ha1.trans h3, h4.trans hb2⟩, fun u hu' he => ?_⟩
  rw [N24_5Ray.pathFun_sig] at he
  rcases hu'.1.eq_or_lt with h5 | h5
  · rw [← h5, N24_5Ray.pathFun_zero] at he
    exact absurd (OnePoint.coe_injective he).symm (h.fine.ne v)
  rcases hu'.2.eq_or_lt with h6 | h6
  · rw [h6] at he
    simp only [N24_5Ray.pathFun, not_le.2 (zero_lt_one (α := ℝ)), lt_irrefl, ite_false] at he
    exact absurd he (OnePoint.infty_ne_coe _)
  · obtain ⟨r, rfl⟩ := hs u ⟨h5, h6⟩
    rw [N24_5Ray.pathFun_sig] at he
    rw [hu _ (OnePoint.coe_injective he)]

/-- **The clock exists.** -/
theorem exists_clock {e : PlaneRay} (h : N37_4Fin.Ln e) (hO : ∀ a b : ℝ, a < b → ∃ t ∈ Ioo a b, ∀ u, e.η u = e.η t → u = t) :
    OnceDense (inwardCurve e) ∧ ∃ τ, Clock e τ := by
  have hi := SphereTopology.continuous_invert
  have c1 : ContinuousOn (N24_5Ray.pathFun e) unitInterval :=
    (N24_5Ray.continuous_pathFun h.fine.gen (S12R4.tendsto_ray h)).continuousOn
  have o1 := once_pathFun h hO
  obtain ⟨φ₁, h1⟩ := run_of_once c1 o1
  have O1 : OnceDense e.path := onceDense_ofFun c1 o1
  have c2 : ContinuousOn (invert ∘ e.path.run) unitInterval := (hi.comp (N17_2Window.continuous_run _)).continuousOn
  have o2 : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ t ∈ Ioo a b, ∀ u ∈ Icc (0 : ℝ) 1,
      (invert ∘ e.path.run) u = (invert ∘ e.path.run) t → u = t := fun a b ha hab hb => by
    obtain ⟨t, ht, hu⟩ := O1 a b ha hab hb
    exact ⟨t, ht, fun u hu' he => hu u hu' (invert_injective he)⟩
  obtain ⟨φ₂, h2⟩ := run_of_once c2 o2
  have O2 : OnceDense (e.path.map invert) := onceDense_ofFun c2 o2
  set d := e.path.map invert with hd
  have c3 : ContinuousOn (fun s => d.run (1 + (0 - 1) * s)) unitInterval :=
    ((N17_2Window.continuous_run _).comp (by fun_prop)).continuousOn
  have o3 : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ t ∈ Ioo a b, ∀ u ∈ Icc (0 : ℝ) 1,
      d.run (1 + (0 - 1) * u) = d.run (1 + (0 - 1) * t) → u = t := fun a b ha hab hb => by
    obtain ⟨t, ht, hu⟩ := O2 (1 - b) (1 - a) (by linarith) (by linarith) (by linarith)
    refine ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, fun u hu' he => ?_⟩
    have h2 := hu (1 + (0 - 1) * u) ⟨by linarith [hu'.2], by linarith [hu'.1]⟩ (by
      have e : 1 + (0 - 1) * (1 - t) = t := by ring
      simpa only [e] using he)
    linarith
  obtain ⟨φ₃, h3⟩ := run_of_once c3 o3
  have O3 : OnceDense (inwardCurve e) := onceDense_ofFun c3 o3
  -- the time of the inward curve at which the path is at the time `t`
  let T : unitInterval → unitInterval := fun t => φ₃.symm (unitInterval.symm (φ₂.symm (φ₁.symm t)))
  have hT : ∀ t, (inwardCurve e).run (T t) = invert (N24_5Ray.pathFun e t) := fun t => by
    have e1 : (inwardCurve e).run (T t) = d.run (1 + (0 - 1) * (φ₃ (T t) : ℝ)) := h3 (T t)
    have e2 : 1 + (0 - 1) * (φ₃ (T t) : ℝ) = (φ₂.symm (φ₁.symm t) : unitInterval) := by
      show 1 + (0 - 1) * ((φ₃ (φ₃.symm (unitInterval.symm (φ₂.symm (φ₁.symm t)))) : unitInterval) : ℝ) = _
      rw [OrderIso.apply_symm_apply, unitInterval.coe_symm_eq]; ring
    have e3 : d.run (φ₂.symm (φ₁.symm t) : unitInterval) = invert (e.path.run (φ₂ (φ₂.symm (φ₁.symm t)) : unitInterval)) := h2 _
    have e4 : e.path.run (φ₁.symm t : unitInterval) = N24_5Ray.pathFun e (φ₁ (φ₁.symm t) : unitInterval) := h1 _
    rw [e1, e2, e3, OrderIso.apply_symm_apply, e4, OrderIso.apply_symm_apply]
  have aT : StrictAnti T := fun s t hst => φ₃.symm.lt_iff_lt.2 (unitInterval.strictAnti_symm (φ₂.symm.lt_iff_lt.2 (φ₁.symm.lt_iff_lt.2 hst)))
  have cT : Continuous T := φ₃.symm.continuous.comp (unitInterval.continuous_symm.comp (φ₂.symm.continuous.comp φ₁.symm.continuous))
  have sT : Function.Surjective T := fun t => ⟨φ₁ (φ₂ (unitInterval.symm (φ₃ t))), by simp [T]⟩
  have T0 : T 0 = 1 := by
    obtain ⟨t, ht⟩ := sT 1
    exact le_antisymm unitInterval.le_one' (ht ▸ aT.antitone unitInterval.nonneg')
  have T1 : T 1 = 0 := by
    obtain ⟨t, ht⟩ := sT 0
    exact le_antisymm (ht ▸ aT.antitone unitInterval.le_one') unitInterval.nonneg'
  refine ⟨O3, fun s => T ⟨N24_5Ray.sig s, N24_5Ray.sig_mem s⟩, ⟨fun s t hst => ?_, ?_, ?_, fun s => ?_, ?_, ?_⟩⟩
  · exact aT (Subtype.mk_lt_mk.2 (N24_5Ray.sig_strictMono hst))
  · exact continuous_subtype_val.comp (cT.comp (continuous_sig.subtype_mk _))
  · refine Subset.antisymm ?_ fun x hx => ?_
    · rintro _ ⟨s, rfl⟩
      constructor
      · have h5 := aT (show (⟨N24_5Ray.sig s, N24_5Ray.sig_mem s⟩ : unitInterval) < 1 from N24_5Ray.sig_lt_one s)
        rw [T1] at h5; exact h5
      · have h5 := aT (show (0 : unitInterval) < ⟨N24_5Ray.sig s, N24_5Ray.sig_mem s⟩ from N24_5Ray.sig_pos s)
        rw [T0] at h5; exact h5
    · obtain ⟨t, ht⟩ := sT ⟨x, hx.1.le, hx.2.le⟩
      have t0 : t ≠ 0 := fun h0 => by
        rw [h0, T0] at ht; exact hx.2.ne (congrArg Subtype.val ht).symm
      have t1 : t ≠ 1 := fun h0 => by
        rw [h0, T1] at ht; exact hx.1.ne (congrArg Subtype.val ht)
      have t0' : (0 : ℝ) < t := lt_of_le_of_ne t.2.1 fun h => t0 (Subtype.ext h.symm)
      have t1' : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 fun h => t1 (Subtype.ext h)
      refine ⟨Real.log (t / (1 - t)), ?_⟩
      have h5 : N24_5Ray.sig (Real.log (t / (1 - t))) = t := by
        have h1 : 0 < 1 - (t : ℝ) := by linarith
        unfold N24_5Ray.sig
        rw [Real.exp_log (div_pos t0' h1)]
        field_simp; ring
      have h6 : (⟨N24_5Ray.sig (Real.log (t / (1 - t))), N24_5Ray.sig_mem _⟩ : unitInterval) = t := Subtype.ext h5
      show ((T ⟨_, _⟩ : unitInterval) : ℝ) = x
      rw [h6, ht]
  · rw [hT]
    show invert (N24_5Ray.pathFun e (N24_5Ray.sig s)) = _
    rw [N24_5Ray.pathFun_sig, invert_pt (h.fine.ne s)]
  · have h5 := hT 1
    rw [T1] at h5
    have h6 : N24_5Ray.pathFun e ((1 : unitInterval) : ℝ) = pole := by
      simp [N24_5Ray.pathFun]
    rw [h6, invert_pole] at h5; exact h5
  · have h5 := hT 0
    rw [T0] at h5
    have h6 : N24_5Ray.pathFun e ((0 : unitInterval) : ℝ) = pt 0 := N24_5Ray.pathFun_zero e
    rw [h6, invert_zero] at h5; exact h5

/-- The slit region of the inward curve is the slit plane of 8g. -/
theorem slitReg_inward {e : PlaneRay} {τ : ℝ → ℝ} (c : Clock e τ) : slitReg (inwardCurve e) = pt '' S08G.slitPlane e := by
  have key : ∀ z : ℂ, pt z ∈ (inwardCurve e).trace ↔ z = 0 ∨ z⁻¹ ∈ range e.η := fun z => by
    constructor
    · rintro ⟨t, ht, he⟩
      rcases ht.1.eq_or_lt with h0 | h0
      · rw [← h0, c.zero] at he; exact Or.inl (OnePoint.coe_injective he).symm
      rcases ht.2.eq_or_lt with h1 | h1
      · rw [h1, c.one] at he; exact absurd he (OnePoint.infty_ne_coe _)
      · obtain ⟨s, rfl⟩ : t ∈ range τ := c.range ▸ ⟨h0, h1⟩
        rw [c.run] at he
        exact Or.inr ⟨s, by rw [← OnePoint.coe_injective he, inv_inv]⟩
    · rintro (rfl | ⟨s, hs⟩)
      · exact ⟨0, ⟨le_rfl, zero_le_one⟩, c.zero⟩
      · have h1 : τ s ∈ Ioo (0 : ℝ) 1 := c.range ▸ mem_range_self s
        exact ⟨τ s, ⟨h1.1.le, h1.2.le⟩, by rw [c.run, hs, inv_inv]⟩
  rw [slitReg_eq]
  congr 1
  ext z
  rw [mem_off, key]
  show ¬ _ ↔ z ≠ 0 ∧ _
  rw [not_or]

end MoT.S09H
