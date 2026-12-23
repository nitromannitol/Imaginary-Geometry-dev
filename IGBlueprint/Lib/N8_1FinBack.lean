import IGBlueprint.Lib.N8_1FinTop
import IGBlueprint.Lib.N8_1FinAlign
import IGBlueprint.Lib.N7_3FinFit

/-!
# Node 8.1: the images of the marks under a stopped chain

`Stop.back_opp`, `Stop.back_side`: the chart returns the images of the marks to the marks.
`CC.inv`: points converge when their images under converging injective charts converge.
`Stop.scale`: the charts of scaled stages are conjugate by dilations.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N8_1Fin

open IGBlueprint
open N17_2Chart (aff)
open IGBlueprint.Lib.N7_3Fin (Stop Drv loc Emb Trav Walk realPt_mem sign_ne sign_sq sign_opp realPt_inj realPt_zero)
open IGBlueprint.Lib.N6_4Fin (Al img)
open QuantumZipper (fwdMapInv)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable

theorem continuous_realPt : Continuous realPt :=
  OnePoint.continuous_coe.comp Complex.continuous_ofReal

theorem tendsto_realPt {ι : Type*} {l : Filter ι} {p : ι → ℝ} {q : ℝ}
    (h : Tendsto (fun n => realPt (p n)) l (𝓝 (realPt q))) : Tendsto p l (𝓝 q) := by
  have h1 := (N4_5.continuousAt_value (OnePoint.coe_ne_infty (q : ℂ))).tendsto.comp h
  exact (Complex.continuous_re.tendsto _).comp h1

theorem CC.inv {f : ℕ → SphereMap} {g : SphereMap} (h : CC f g) (hg : InjOn g (closure half))
    {p : ℕ → Sph} {q : Sph} (hp : ∀ n, p n ∈ closure half) (hq : q ∈ closure half)
    (hl : Tendsto (fun n => f n (p n)) atTop (𝓝 (g q))) : Tendsto p atTop (𝓝 q) := by
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨a, ha, φ, hφ, hlim⟩ := hK.tendsto_subseq fun n => hp (ns n)
  refine ⟨φ, ?_⟩
  have h1 : Tendsto (fun i => ns (φ i)) atTop atTop := hns.comp hφ.tendsto_atTop
  have h2 := (h.sub h1).at (p := fun i => p (ns (φ i))) hlim (fun i => hp _) ha
  have h3 := tendsto_nhds_unique h2 (hl.comp h1)
  rwa [hg ha hq h3] at hlim

section Back

variable {s : Side} {W : ℝ → ℝ} {t : ℝ} {A : Set ℂ} {Z : SphereMap} {x : ℝ} {c : Curve}

theorem back_side (h : Stop s W t A Z x c) {m : ℝ} (hm : s.sign * x ≤ s.sign * m) :
    Z (realPt (loc s W t m)) = realPt m := by
  rcases hm.eq_or_lt with e | hm
  · have e' : x = m := mul_left_cancel₀ (sign_ne s) e
    subst e'
    rw [(h.lnd.iff x).2 le_rfl, realPt_zero, h.zero]
  · have ha := h.lnd.beyond h.drv hm
    rw [h.drv.loc_self (h.lnd.pos.trans hm) ha]
    exact h.cut.zip ha

theorem back_opp (h : Stop s W t A Z x c) {m : ℝ} (hm : 0 ≤ s.opp.sign * m) :
    Z (realPt (loc s.opp W t m)) = realPt m := by
  have hal : ∀ {z : ℝ}, 0 < s.opp.sign * z → Al W t z := fun {z} hz => by
    rw [sign_opp] at hz
    exact h.opp_alive (by linarith)
  have hpos : ∀ {z : ℝ}, 0 < s.opp.sign * z → Z (realPt (loc s.opp W t z)) = realPt z := fun {z} hz => by
    rw [h.drv.loc_self hz (hal hz)]
    exact h.cut.zip (hal hz)
  rcases hm.eq_or_lt with e | hm
  swap
  · exact hpos hm
  have e' : m = 0 := (mul_eq_zero.1 e.symm).resolve_left (sign_ne _)
  subst e'
  set o := s.opp with ho
  set l := loc o W t 0 with hl
  have hs : ∀ n : ℕ, ∃ z, 0 < o.sign * z ∧ Al W t z ∧ img W t z = l + o.sign * (1 / ((n : ℝ) + 1)) := by
    intro n
    have h1 : 0 < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨z, h2, h3, h4⟩ := h.drv.surj (s := o) (m := 0)
      (y := l + o.sign * (1 / ((n : ℝ) + 1))) (by simp) (by
        rw [mul_add, ← mul_assoc, sign_sq, one_mul]
        linarith)
    exact ⟨z, by simpa using h2, h3, h4⟩
  choose z hz1 hz2 hz3 using hs
  have hy : Tendsto (fun n : ℕ => l + o.sign * (1 / ((n : ℝ) + 1))) atTop (𝓝 l) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul o.sign).const_add l
  -- the points converge to the start
  have hz0 : Tendsto (fun n => o.sign * z n) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hq : 0 < o.sign * (o.sign * ε) := by rw [← mul_assoc, sign_sq, one_mul]; exact hε
    have hq2 : 0 < o.sign * (o.sign * (ε / 2)) := by
      rw [← mul_assoc, sign_sq, one_mul]; exact half_pos hε
    have h1 : o.sign * l ≤ o.sign * img W t (o.sign * (ε / 2)) :=
      (h.drv.order hq2 (hal hq2) (by
        intro e; rw [← e] at hq2; simp at hq2)).2 (by simpa using hq2)
    have h2 := h.drv.mono hq2 (z' := o.sign * ε) (by
      rw [← mul_assoc, ← mul_assoc, sign_sq, one_mul, one_mul]; linarith) (hal hq2) (hal hq)
    have h3 := ((hy.const_mul o.sign).eventually (gt_mem_nhds (h1.trans_lt h2)))
    filter_upwards [h3] with n hn
    rw [Real.dist_0_eq_abs, abs_of_pos (hz1 n)]
    by_contra hle
    rcases (not_lt.1 hle).eq_or_lt with h4 | h4
    · have h5 : z n = o.sign * ε := by rw [h4, ← mul_assoc, sign_sq, one_mul]
      rw [← hz3 n, h5] at hn
      exact lt_irrefl _ hn
    · have h5 := h.drv.mono hq (z' := z n) (by
        rw [← mul_assoc, sign_sq, one_mul]; exact h4) (hal hq) (hz2 n)
      rw [hz3 n] at h5
      exact lt_asymm h5 hn
  have hz0' : Tendsto z atTop (𝓝 0) := by
    have := hz0.const_mul o.sign
    simpa [← mul_assoc, sign_sq] using this
  have h6 : Tendsto (fun n : ℕ => Z (realPt (l + o.sign * (1 / ((n : ℝ) + 1))))) atTop
      (𝓝 (Z (realPt l))) :=
    (h.cut.chart _ (realPt_mem l)).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨(continuous_realPt.tendsto l).comp hy, .of_forall fun n => realPt_mem _⟩)
  have h7 : ∀ n : ℕ, Z (realPt (l + o.sign * (1 / ((n : ℝ) + 1)))) = realPt (z n) := fun n => by
    rw [← hz3 n]
    exact h.cut.zip (hz2 n)
  simp_rw [h7] at h6
  exact tendsto_nhds_unique h6 ((continuous_realPt.tendsto 0).comp hz0')

/-- The image of a mark on the flank is not the new origin. -/
theorem opp_ne (h : Stop s W t A Z x c) {m : ℝ} (hm : 0 ≤ s.opp.sign * m) :
    loc s.opp W t m ≠ 0 := by
  intro e
  have h1 := back_opp h hm
  rw [e, realPt_zero, h.zero] at h1
  have h2 := realPt_inj h1
  have h3 := h.lnd.pos
  rw [h2] at h3
  rw [sign_opp] at hm
  linarith

end Back

/-! ### Scaled stages -/

theorem scaled_driver {d : ℝ≥0} (hd : 0 < d) {a b : Stage} (h : Scaled d a b) :
    b.toDrive.realDriver = fun r => a.toDrive.realDriver ((d : ℝ)⁻¹ ^ 2 * r) / (d : ℝ)⁻¹ := by
  funext r
  unfold Drive.realDriver
  have h1 : ((d : ℝ)⁻¹ ^ 2 * r).toNNReal = (d ^ 2)⁻¹ * r.toNNReal := by
    rw [Real.toNNReal_mul (by positivity)]
    congr 1
    apply NNReal.coe_injective
    rw [Real.coe_toNNReal _ (by positivity)]
    simp
  have hd2 : d ^ 2 ≠ 0 := pow_ne_zero 2 hd.ne'
  have h2 := h.W ((d ^ 2)⁻¹ * r.toNNReal)
  rw [← mul_assoc, mul_inv_cancel₀ hd2, one_mul] at h2
  rw [h1, div_inv_eq_mul, mul_comm]
  exact h2

theorem dilation_mem {d : ℝ} (hd : 0 < d) : MapsTo (dilation d) (closure half) (closure half) := by
  rw [N17_2Chart.dilation_eq]
  exact (N7_3Fin.Emb.aff hd 0).maps

theorem scale {s s' : Side} {d : ℝ≥0} (hd : 0 < d) {a b : Stage} (h : Scaled d a b)
    {A A' : Set ℂ} {x x' : ℝ} {c c' : Curve}
    (ha : Stop s a.toDrive.realDriver a.life.toNNReal A (a.zipChart a.life.toNNReal) x c)
    (hb : Stop s' b.toDrive.realDriver b.life.toNNReal A' (b.zipChart b.life.toNNReal) x' c') :
    EqOn (b.zipChart b.life.toNNReal)
      (dilation d ∘ a.zipChart a.life.toNNReal ∘ dilation (d : ℝ)⁻¹) (closure half) := by
  have hd' : (0 : ℝ) < d := NNReal.coe_pos.2 hd
  have hi : 0 < (d : ℝ)⁻¹ := inv_pos.2 hd'
  have hT : ((a.life.toNNReal : ℝ≥0) : ℝ) = (d : ℝ)⁻¹ ^ 2 * (b.life.toNNReal : ℝ≥0) := by
    rw [h.life, ENNReal.toNNReal_mul, ENNReal.toNNReal_pow, ENNReal.toNNReal_coe]
    push_cast
    field_simp
  refine EqOn.of_subset_closure ?_ hb.cut.chart ?_ subset_closure subset_rfl
  · rintro _ ⟨z, hz, rfl⟩
    have hz' : ((d : ℝ)⁻¹ : ℝ) * z ∈ H := by
      show 0 < (((((d : ℝ)⁻¹ : ℝ) : ℂ)) * z).im
      rw [Complex.im_ofReal_mul]
      exact mul_pos hi hz
    rw [hb.cut.inv z hz, scaled_driver hd h,
      QuantumZipper.RS.fwdMapInv_scale ha.cut.cont ha.cut.zero hi hb.cut.pos.le hz, ← hT]
    show _ = dilation d (a.zipChart _ (dilation (d : ℝ)⁻¹ (pt z)))
    have e1 : dilation (d : ℝ)⁻¹ (pt z) = pt (((d : ℝ)⁻¹ : ℝ) * z) := by
      rw [N17_2Chart.dilation_eq, N17_2Chart.aff_pt]
      simp
    rw [e1, ha.cut.inv _ hz', N17_2Chart.dilation_eq, N17_2Chart.aff_pt]
    congr 1
    push_cast
    field_simp
    simp
  · refine (N61_1.continuous_dilation hd'.ne').continuousOn.comp
      (t := univ) (ha.cut.chart.comp (N61_1.continuous_dilation hi.ne').continuousOn
        (dilation_mem hi)) fun _ _ => mem_univ _

end IGBlueprint.Lib.N8_1Fin
