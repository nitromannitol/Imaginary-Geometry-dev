import IGBlueprint.Arrivals
import IGBlueprint.Lib.N24_5I
import IGBlueprint.Lib.CurvePartClock
import IGBlueprint.Lib.RawPrefixMatch

/-! 27.3/05: a common outgoing piece is real in every straightening. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3

theorem real_after {a b : Passage} {s t : ℝ} (hp : a.pairedAt b s t)
    (ha : OrdConnected a.I) (ca : ContinuousOn a.pos a.I)
    (hb : OrdConnected b.I) (cb : ContinuousOn b.pos b.I)
    (he : a.sameOut b s t) {F : Flattening} (hf : F.straight a s) :
    ∀ᶠ v in 𝓝[>] t, (F.F (b.pos v)).im = 0 := by
  obtain ⟨hal, hbl, hpos⟩ := hp
  obtain ⟨u, hu, v, hv, hsu, htv, heq⟩ := he
  obtain ⟨d, hd, hdI, -, hinj, -⟩ := hal
  obtain ⟨d', hd', hdI', -, -, -⟩ := hbl
  have hs : s ∈ a.I := hdI ⟨by linarith, by linarith⟩
  have ht : t ∈ b.I := hdI' ⟨by linarith, by linarith⟩
  have hpt : Continuous pt := OnePoint.continuous_coe
  have mem : ∀ {s u : ℝ}, s < u → ∀ x : unitInterval, s + (u - s) * (x : ℝ) ∈ Icc s u := by
    intro s u h x
    have h0 := x.2.1
    have h1 := x.2.2
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.2 h.le) h0]
    · nlinarith [mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 h.le)]
  have raw : ∀ (c : Passage) (s u : ℝ), s < u → OrdConnected c.I → ContinuousOn c.pos c.I →
      s ∈ c.I → u ∈ c.I → ∃ p : RawCurve,
      (∀ x : unitInterval, p x = pt (c.pos (s + (u - s) * (x : ℝ)))) ∧
        c.piece s u = Curve.ofRaw p := by
    intro c s u h hI hc hs hu
    have hm : ∀ x : unitInterval, s + (u - s) * (x : ℝ) ∈ c.I := fun x =>
      hI.out hs hu (mem h x)
    let p : RawCurve := ⟨fun x => pt (c.pos (s + (u - s) * (x : ℝ))),
      hpt.comp (hc.comp_continuous (by fun_prop) hm)⟩
    refine ⟨p, fun _ => rfl, ?_⟩
    rw [← N5_2.ofFun_raw p]
    refine N5_2.ofFun_congr fun x hx => ?_
    rw [projIcc_of_mem zero_le_one hx]
    rfl
  obtain ⟨p, hp, hpa⟩ := raw a s u hsu ha ca hs hu
  obtain ⟨q, hq, hqb⟩ := raw b t v htv hb cb ht hv
  have hmc : matchCost p q = 0 :=
    N24_5.matchCost_zero_of_eq (by rw [← hpa, ← hqb, heq])
  obtain ⟨-, -, Nf, hNf, -, hfr⟩ := hf
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hNf
  set δ := min (u - s) (min d ε) / 2 with hδ
  have hδ0 : 0 < δ := by
    have : 0 < min (u - s) (min d ε) := lt_min (by linarith) (lt_min hd hε)
    rw [hδ]; linarith
  have hδu : δ < u - s := by
    have := min_le_left (u - s) (min d ε)
    rw [hδ] at hδ0 ⊢; linarith
  have hδd : δ < d := by
    have := (min_le_right (u - s) (min d ε)).trans (min_le_left _ _)
    rw [hδ] at hδ0 ⊢; linarith
  have hδe : δ < ε := by
    have := (min_le_right (u - s) (min d ε)).trans (min_le_right _ _)
    rw [hδ] at hδ0 ⊢; linarith
  have hus : 0 < u - s := by linarith
  have hvt : 0 < v - t := by linarith
  let i : unitInterval := ⟨δ / (u - s), div_nonneg hδ0.le hus.le,
    (div_le_one hus).2 hδu.le⟩
  have hi : s + (u - s) * (i : ℝ) = s + δ := by
    show s + (u - s) * (δ / (u - s)) = s + δ
    rw [mul_div_cancel₀ _ hus.ne']
  obtain ⟨j, hj, himg⟩ := N24_5.exists_match hmc i
  have hp0 : p 0 = pt (a.pos s) := by rw [hp]; simp
  have hq0 : q 0 = p 0 := by
    rw [hp0, hq, hpos]; simp
  have hj0 : j ≠ 0 := by
    intro h0
    rw [h0, hq0, hp i, hp0, hi] at hj
    have h1 : a.pos s = a.pos (s + δ) := OnePoint.coe_injective hj
    have := hinj ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ h1
    linarith
  have hj1 : 0 < (j : ℝ) :=
    lt_of_le_of_ne j.2.1 fun h => hj0 (Subtype.ext h.symm)
  have htj : t < t + (v - t) * (j : ℝ) := by
    have := mul_pos hvt hj1
    linarith
  filter_upwards [Ioo_mem_nhdsGT htj] with w hw
  have hy0 : 0 ≤ (w - t) / (v - t) := div_nonneg (by linarith [hw.1]) hvt.le
  have hyj : (w - t) / (v - t) ≤ (j : ℝ) := by
    rw [div_le_iff₀ hvt]
    have := hw.2
    linarith
  let y : unitInterval := ⟨(w - t) / (v - t), hy0, hyj.trans j.2.2⟩
  have hy : y ∈ Iic j := show y ≤ j from hyj
  have : q y ∈ p '' Iic i := himg ▸ mem_image_of_mem q hy
  obtain ⟨x, hx, hxe⟩ := this
  have hw' : t + (v - t) * (y : ℝ) = w := by
    show t + (v - t) * ((w - t) / (v - t)) = w
    rw [mul_div_cancel₀ _ hvt.ne']
    ring
  rw [hp, hq, hw'] at hxe
  have h1 : a.pos (s + (u - s) * (x : ℝ)) = b.pos w := OnePoint.coe_injective hxe
  rw [← h1]
  refine hfr _ (hball ?_)
  have hx1 : (u - s) * (x : ℝ) ≤ δ := by
    have := mul_le_mul_of_nonneg_left (show (x : ℝ) ≤ i from hx) hus.le
    linarith [hi]
  have hx0 : 0 ≤ (u - s) * (x : ℝ) := mul_nonneg hus.le x.2.1
  rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_nonneg hx0]
  linarith

end IGBlueprint.Lib.N27_3
