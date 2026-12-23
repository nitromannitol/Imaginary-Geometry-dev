import IGBlueprint.Lib.N14_1FinTrcFwdDom
import IGBlueprint.Lib.N14_1FinTrcFwdRdg
import IGBlueprint.Lib.N14_1FinTrcBweDefs
import IGBlueprint.Lib.N15_7FinGap
import IGBlueprint.Lib.N10_8FinSep

/-!
# Cuts in the region of an outward chord

* `pull_arc`: an arc in the closed region with ends on the two banks, read in the chart, is a crosscut (`Crs`).
* `tail`: in the chart of the inner side of a crosscut (`Cap`, `crosscut_chart`) the bank beyond a point is a connected set, and it goes to the segment
  between `0` and the image of the point.
* `OutS.dom`: an outward chord gives a `Dom` after the exchange of the ends. `wall_out`, `crv_out`: the order of the points of the two banks.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N14_1FinTrcFwd
open IGBlueprint
open IGBlueprint.Lib.N9_3Fin (Cht)
open IGBlueprint.Lib.N14_1FinTrc (OutS Cur)

local notation "I" => unitInterval

theorem value_real (r : ℝ) : value (realPt r) = (r : ℂ) := rfl

theorem realPt_inj {x y : ℝ} (h : realPt x = realPt y) : x = y := by exact_mod_cast OnePoint.coe_injective h

theorem realPt_zero : realPt 0 = pt 0 := by simp [realPt]

/-- **An arc of the region, read in the chart.** -/
theorem pull_arc {f : SphereMap} (hf : Cht f) {α : ℝ → Sph} (hα : ContinuousOn α I) (hi : InjOn α I)
    (hm : ∀ t ∈ Ioo (0 : ℝ) 1, α t ∈ f '' half) {y₁ y₀ : ℝ} (h0 : α 0 = f (realPt y₁)) (h1 : α 1 = f (realPt y₀)) (ho : y₁ * y₀ < 0) :
    ∃ κ : ℝ → ℂ, Crs κ y₁ y₀ ∧ ∀ t ∈ I, f (pt (κ t)) = α t := by
  obtain ⟨hI, hI'⟩ := Inv_spec hf
  have hA : ∀ t ∈ I, α t ∈ f '' closure half := fun t ht => by
    rcases ht.1.eq_or_lt with rfl | h2
    · exact ⟨_, real_closed y₁, h0.symm⟩
    rcases ht.2.eq_or_lt with rfl | h3
    · exact ⟨_, real_closed y₀, h1.symm⟩
    · exact image_mono subset_closure (hm t ⟨h2, h3⟩)
  set P : ℝ → Sph := fun t => InverseOn f (closure half) (α t) with hP
  have hPc : ContinuousOn P I := hI.comp hα hA
  have hPm : ∀ t ∈ I, P t ∈ closure half ∧ f (P t) = α t := fun t ht => hI' _ (hA t ht)
  have p0 : P 0 = realPt y₁ := hf.inj (hPm 0 ⟨le_rfl, zero_le_one⟩).1 (real_closed _) ((hPm 0 ⟨le_rfl, zero_le_one⟩).2.trans h0)
  have p1 : P 1 = realPt y₀ := hf.inj (hPm 1 ⟨zero_le_one, le_rfl⟩).1 (real_closed _) ((hPm 1 ⟨zero_le_one, le_rfl⟩).2.trans h1)
  have ph : ∀ t ∈ Ioo (0 : ℝ) 1, P t ∈ half := fun t ht => by
    obtain ⟨p, hp, e⟩ := hm t ht
    have h2 := hPm t ⟨ht.1.le, ht.2.le⟩
    rw [hf.inj h2.1 (subset_closure hp) (h2.2.trans e.symm)]; exact hp
  have pn : ∀ t ∈ I, P t ≠ pole := fun t ht => by
    rcases ht.1.eq_or_lt with rfl | h2
    · rw [p0]; exact OnePoint.coe_ne_infty _
    rcases ht.2.eq_or_lt with rfl | h3
    · rw [p1]; exact OnePoint.coe_ne_infty _
    · exact fun e => pole_not (e ▸ ph t ⟨h2, h3⟩)
  have pv : ∀ t ∈ I, pt (value (P t)) = P t := fun t ht => by
    obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 (pn t ht)
    rw [← hz]; rfl
  refine ⟨fun t => value (P t), ⟨?_, ?_, by simp only [p0, value_real], by simp only [p1, value_real], fun t ht => ?_, ho⟩, fun t ht => by
    simp only [pv t ht]; exact (hPm t ht).2⟩
  · exact (N10_8Fin.Wc.value_cont (K := {pole}ᶜ) (by simp)).comp hPc fun t ht => pn t ht
  · intro s hs t ht e
    have h2 : P s = P t := by rw [← pv s hs, ← pv t ht]; exact congrArg pt e
    exact hi hs ht (by rw [← (hPm s hs).2, ← (hPm t ht).2, h2])
  · have h2 := ph t ht
    rw [← pv t ⟨ht.1.le, ht.2.le⟩] at h2
    exact N17_2Chart.mem_half.1 h2

/-- **The bank beyond a point**, in the chart of the inner side of a crosscut. -/
theorem tail {m : SphereMap} (hm : Cap m) (h0 : m pole = pt 0) (hr : ∀ x : ℝ, 1 ≤ |x| → ∃ y : ℝ, m (realPt x) = realPt y) {x y : ℝ}
    (hx : 1 ≤ |x|) (hy : m (realPt x) = realPt y) : ∃ K : Set Sph, IsPreconnected K ∧ K ⊆ closure half ∧ pole ∈ K ∧ realPt x ∈ K ∧
      (∀ x' : ℝ, |x| ≤ |x'| → 0 < x * x' → realPt x' ∈ K) ∧ ∀ p ∈ K, ∃ r ∈ uIcc 0 y, m p = realPt r := by
  have hx0 : x ≠ 0 := fun e => by rw [e, abs_zero] at hx; linarith
  set q : ℝ → Sph := fun t => exchange (realPt (-(t / x))) with hq
  have hqc : ContinuousOn q I := N9_3Fin.cht_exchange.cont.comp
    (OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (by fun_prop))).continuousOn fun t _ => real_closed _
  have q0 : q 0 = pole := by simp only [hq, zero_div, neg_zero, realPt_zero]; exact N17_2Ends.exchange_pt_zero
  have qt : ∀ t : ℝ, t ≠ 0 → q t = realPt (x / t) := fun t ht => by
    have : -(t / x) ≠ 0 := neg_ne_zero.2 (div_ne_zero ht hx0)
    simp only [hq]; rw [N10_7Fin.exch_real this]; congr 1; field_simp
  have qi : InjOn q I := fun s _ t _ e => by
    have h1 := N9_3Fin.cht_exchange.inj (real_closed _) (real_closed _) e
    have h2 := realPt_inj h1
    field_simp at h2; linarith
  have qm : ∀ t ∈ I, q t ∈ closure half := fun t _ => N9_3Fin.cht_exchange.maps (real_closed _)
  have key : ∀ t ∈ I, ∃ r : ℝ, m (q t) = realPt r := fun t ht => by
    rcases ht.1.eq_or_lt with rfl | h1
    · exact ⟨0, by rw [q0, h0, realPt_zero]⟩
    · rw [qt t h1.ne']
      refine hr _ ?_
      rw [abs_div, abs_of_pos h1, le_div_iff₀ h1]; linarith [ht.2]
  set G : ℝ → ℝ := fun t => (value (m (q t))).re with hG
  have hGe : ∀ t ∈ I, m (q t) = realPt (G t) := fun t ht => by
    obtain ⟨r, hr⟩ := key t ht
    simp only [hG, hr, value_real, Complex.ofReal_re]
  have hGc : ContinuousOn G I := Complex.continuous_re.comp_continuousOn ((N10_8Fin.Wc.value_cont (K := {pole}ᶜ) (by simp)).comp
    (hm.cht.cont.comp hqc qm) fun t ht => by
      show m (q t) ≠ pole
      rw [hGe t ht]; exact OnePoint.coe_ne_infty _)
  have hGi : InjOn G I := fun s hs t ht e => qi hs ht (hm.cht.inj (qm s hs) (qm t ht) (by rw [hGe s hs, hGe t ht, e]))
  have i0 : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  have g0 : G 0 = 0 := by have := hGe 0 i0; rw [q0, h0, ← realPt_zero] at this; exact (realPt_inj this).symm
  have q1 : q 1 = realPt x := by rw [qt 1 one_ne_zero, div_one]
  have g1 : G 1 = y := by have := hGe 1 i1; rw [q1, hy] at this; exact (realPt_inj this).symm
  have hu : ∀ t ∈ I, G t ∈ uIcc 0 y := fun t ht => by
    rcases hGc.strictMonoOn_of_injOn_Icc' zero_le_one hGi with h1 | h1
    · have a := h1.monotoneOn i0 ht ht.1; have b := h1.monotoneOn ht i1 ht.2
      rw [g0] at a; rw [g1] at b; exact Icc_subset_uIcc ⟨a, b⟩
    · have a := h1.antitoneOn i0 ht ht.1; have b := h1.antitoneOn ht i1 ht.2
      rw [g0] at a; rw [g1] at b; exact Icc_subset_uIcc' ⟨b, a⟩
  refine ⟨q '' I, isPreconnected_Icc.image _ hqc, ?_, ⟨0, i0, q0⟩, ⟨1, i1, q1⟩, fun x' h1 h2 => ?_, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩; exact qm t ht
  · have hx' : x' ≠ 0 := fun e => by rw [e, mul_zero] at h2; exact lt_irrefl _ h2
    have h3 : 0 < x / x' := by rw [← mul_div_mul_right x x' hx']; exact div_pos h2 (mul_self_pos.2 hx')
    refine ⟨x / x', ⟨h3.le, ?_⟩, ?_⟩
    · rw [← abs_of_pos h3, abs_div]; exact div_le_one_of_le₀ h1 (abs_nonneg _)
    · rw [qt _ h3.ne']; congr 1; field_simp
  · rintro _ ⟨t, ht, rfl⟩; exact ⟨_, hu t ht, hGe t ht⟩

/-! ### Outward chords -/

variable {s : Side} {X : Curve} {d : ChordData}

/-- An outward chord after the exchange of its ends. -/
theorem outS_dom (hX : Cur s X) (h : OutS s X d) : Dom s X (d.f ∘ exchange) := by
  have hh : halfChord X ∧ X.Simple ∧ Disjoint X.openTrace s.physicalRay := by
    cases s
    · exact ⟨hX.chord, hX.simple, hX.off⟩
    · exact ⟨hX.chord, hX.simple, hX.off⟩
  obtain ⟨U, hU⟩ := h.strip
  have hb : ∀ i : Side, bank (d.f ∘ exchange) i = bank d.f i.opp := fun i => by
    show (d.f ∘ exchange) '' i.physicalRay = d.f '' i.opp.physicalRay
    rw [image_comp]
    refine congrArg _ ?_
    ext p
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      rw [N10_7Fin.exch_real (ray_ne hx)]
      refine ⟨_, ?_, rfl⟩
      cases i <;> simp only [Side.ray, Side.sign, Side.opp, mem_ofPred_eq] at hx ⊢ <;> simp_all
    · rintro ⟨x, hx, rfl⟩
      refine ⟨realPt (-x⁻¹), ⟨_, ?_, rfl⟩, ?_⟩
      · cases i <;> simp only [Side.ray, Side.sign, Side.opp, mem_ofPred_eq] at hx ⊢ <;> simp_all
      · rw [N10_7Fin.exch_real (neg_ne_zero.2 (inv_ne_zero (ray_ne hx)))]; congr 1; field_simp
  refine ⟨⟨U, N15_7Fin.chart_exchange hU⟩, fun p hp => h.up (N9_3Fin.cht_exchange.up hp), ?_, ?_, hh.1.1, hh.1.2.1, hh.1.2.2, hh.2.1, hh.2.2⟩
  · rw [hb, N9_3Fin.opp_opp]; exact h.ray
  · rw [hb]; exact h.crv

theorem exch_ray {i : Side} {y : ℝ} (hy : y ∈ i.ray) : -y⁻¹ ∈ i.opp.ray ∧ exchange (realPt (-y⁻¹)) = realPt y := by
  refine ⟨?_, ?_⟩
  · cases i <;> simp only [Side.ray, Side.sign, Side.opp, mem_ofPred_eq] at hy ⊢ <;> simp_all
  · rw [N10_7Fin.exch_real (neg_ne_zero.2 (inv_ne_zero (ray_ne hy)))]; congr 1; field_simp

theorem outS_cht (hX : Cur s X) (h : OutS s X d) : Cht d.f := by
  have h1 := (outS_dom hX h).cht.comp N9_3Fin.cht_exchange
  have e : (d.f ∘ exchange) ∘ exchange = d.f := funext fun p => congrArg d.f (N3_2.exchange_exchange p)
  rwa [e] at h1

/-- **The order on the ray.** -/
theorem wall_out (hX : Cur s X) (h : OutS s X d) {y y₁ b : ℝ} (hy : y ∈ s.ray) (hy₁ : y₁ ∈ s.ray) (hb : d.f (realPt y₁) = realPt b)
    (hle : |y| ≤ |y₁|) : ∃ r ∈ s.ray, d.f (realPt y) = realPt r ∧ |r| ≤ |b| := by
  have h1 : d.f (realPt y) ∈ s.physicalRay := h.ray ▸ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
  obtain ⟨r, hr, e⟩ := h1
  refine ⟨r, hr, e.symm, ?_⟩
  obtain ⟨a1, a2⟩ := exch_ray hy
  obtain ⟨b1, b2⟩ := exch_ray hy₁
  refine (outS_dom hX h).wall_order b1 a1 (r := b) (b := r) (by show d.f (exchange _) = _; rw [b2, hb]) (by show d.f (exchange _) = _; rw [a2, e]) ?_
  rw [abs_neg, abs_neg, abs_inv, abs_inv]
  exact inv_anti₀ (abs_pos.2 (ray_ne hy)) hle

/-- **The order on the curve.** -/
theorem crv_out (hX : Cur s X) (h : OutS s X d) {y y₀ t₀ : ℝ} (hy : y ∈ s.opp.ray) (hy₀ : y₀ ∈ s.opp.ray) (ht : t₀ ∈ I)
    (hb : d.f (realPt y₀) = X.run t₀) (hle : |y| ≤ |y₀|) : ∃ t ∈ Icc 0 t₀, d.f (realPt y) = X.run t := by
  have hD := outS_dom hX h
  have h1 : d.f (realPt y) ∈ X.openTrace := h.crv ▸ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
  obtain ⟨t, ht', e⟩ := open_sub X h1
  refine ⟨t, ⟨ht'.1, ?_⟩, e.symm⟩
  obtain ⟨a1, a2⟩ := exch_ray hy
  obtain ⟨b1, b2⟩ := exch_ray hy₀
  rw [N9_3Fin.opp_opp] at a1 b1
  have h2 := hD.crv_order b1 a1 ht' (by show d.f (exchange _) = _; rw [a2, e]) (by
    rw [abs_neg, abs_neg, abs_inv, abs_inv]; exact inv_anti₀ (abs_pos.2 (ray_ne hy)) hle)
  obtain ⟨r, hr, e2⟩ := h2
  have h3 : d.f (exchange (realPt (-y₀⁻¹))) = X.run r := e2.symm
  rw [b2, hb] at h3
  rw [hD.simple ht ⟨ht'.1.trans hr.1, hr.2⟩ h3]; exact hr.1

end IGBlueprint.Lib.N14_1FinTrcFwd
