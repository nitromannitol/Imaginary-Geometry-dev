import IGBlueprint.Lib.N80_3FinClkInn
import IGBlueprint.Lib.N25_6FinHar
import IGBlueprint.Lib.N77_4FinChtEnd

/-!
# Node 80.3: the gap of the two readings, and the middle line of the strip

`gap_clause`: the second half of `ClockStep`. `Uni.mid`: on the middle line of a strip of width `m ≥ 8π` the real part is at least `m / 6`
(Harnack and the mean). `Uni.mean_flip`: the mean of the map read from the other edge.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric Function
open scoped Real

namespace IGBlueprint.Lib.N80_3Fin.Clk

open N77_4Cht (openStrip Equiv' mean mean_le mean_nonneg)
open Edg

local notation "per" => N77_4Cht.period

theorem cis_eq {a b : ℝ} (h : exp (-((a : ℂ) * Complex.I)) = cis b) : ∃ n : ℤ, -a = b + n * (2 * π) := by
  have h1 : exp (-((a : ℂ) * Complex.I) - (b : ℂ) * Complex.I) = 1 := by
    rw [exp_sub, h]; exact div_self (exp_ne_zero _)
  obtain ⟨n, hn⟩ := exp_eq_one h1
  refine ⟨n, ?_⟩
  have := congrArg Complex.im hn
  simp [N77_4Cht.period_im, N77_4Cht.period_re] at this
  linarith

/-- **Second half of `ClockStep`**: the gap read in the exterior chart against the gap in the annulus. -/
theorem gap_clause {J : AnnularCut} (hJ : J.marked) {e : PlaneRay} (he : e.generated) (hst : J.stub = e.prefixTo J.time)
    (hm : 1 ≤ J.modulus) {x : ℝ} (ht : J.readsTip e) (hf : readsForce J e x) (hx : x ∈ Ioo 0 fullTurn) :
    edgeC⁻¹ * x ≤ J.force - J.driver ∧ edgeC⁻¹ * (fullTurn - x) ≤ fullTurn - (J.force - J.driver) := by
  obtain ⟨A, hA, hAe⟩ := inner_uni hJ he hst hm
  have hE := one_pos.trans_le one_le_edgeC
  have key : ∀ y b : ℝ, Tendsto (fun w => value (e.j J.time (J.logPoint w))) (𝓝[J.openStrip] ((y : ℂ) * Complex.I)) (𝓝 (cis b)) →
      ∃ n : ℤ, -bdry J.modulus A y = b + n * (2 * π) := by
    intro y b h
    have := near_edge hm y
    refine cis_eq (tendsto_nhds_unique ((continuous_exp.tendsto _).comp (hA.pre.tendsto hm y).neg) (h.congr' ?_))
    filter_upwards [self_mem_nhdsWithin] with w hw
    show _ = exp (-A w)
    rw [hAe w hw, gq, (pt_Pl hJ hw).1]
  obtain ⟨n₁, h1⟩ := key _ _ ht
  obtain ⟨n₂, h2⟩ := key _ _ hf
  obtain ⟨h3, h4⟩ := hJ.2.2.2.2.2.2.1
  have h5 := (hA.edge_lemma hm).1 J.driver J.force (by linarith)
  have h6 := (hA.edge_lemma hm).1 J.force (J.driver + 2 * π) (by unfold fullTurn at h4; linarith)
  rw [hA.bdry_add hm] at h6
  have h2π := Real.two_pi_pos
  unfold fullTurn at *
  have h7 : 0 ≤ (J.force - J.driver) / edgeC := by positivity
  have h8 : 0 ≤ (J.driver + 2 * π - J.force) / edgeC := div_nonneg (by linarith) hE.le
  set n : ℤ := n₁ - n₂ with hn
  have e1 : bdry J.modulus A J.force - bdry J.modulus A J.driver = x + n * (2 * π) := by rw [hn]; push_cast; linarith
  have hn0 : n = 0 := by
    have a1 : -1 < (n : ℝ) := by
      by_contra hc
      nlinarith [not_lt.1 hc, hx.1, hx.2]
    have a2 : (n : ℝ) < 1 := by
      by_contra hc
      nlinarith [not_lt.1 hc, hx.1, hx.2]
    have b1 : (-1 : ℤ) < n := by exact_mod_cast a1
    have b2 : n < (1 : ℤ) := by exact_mod_cast a2
    omega
  rw [hn0, Int.cast_zero, zero_mul, add_zero] at e1
  rw [inv_mul_le_iff₀ hE, inv_mul_le_iff₀ hE]
  constructor <;> linarith [h5.2, h6.2]

variable {m : ℝ} {F : ℂ → ℂ}

/-- **The middle line.** -/
theorem _root_.IGBlueprint.Lib.N80_3Fin.Edg.Uni.mid (h : Uni m F) (hm : 8 * π ≤ m) {v : ℂ} (hv : v.re = m / 2) : m / 6 ≤ (F v).re := by
  have hπ := Real.pi_gt_three
  have hm1 : 1 ≤ m := by linarith
  have hx : m / 2 ∈ Ioo 0 m := ⟨by linarith, by linarith⟩
  have hb : ∀ z : ℂ, z.re = m / 2 → ball z (m / 2) ⊆ openStrip m := fun z hz w hw => by
    have h1 := abs_re_le_norm (w - z)
    rw [mem_ball, dist_eq_norm] at hw
    rw [sub_re, hz] at h1
    have h2 := abs_lt.1 (h1.trans_lt hw)
    exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
  have key : ∀ z : ℂ, z.re = m / 2 → (F z).re ≤ 3 * (F v).re := by
    intro z hz
    obtain ⟨k, hk⟩ := N77_4Cht.exists_im (v - z)
    set u := z + (-k : ℤ) * per with hu
    have hur : u.re = m / 2 := by rw [hu, N77_4Cht.add_int_re, hz]
    have hFu : (F u).re = (F z).re := by
      rw [hu, N77_4Cht.equiv_int (N77_4Cht.col_strip m) h.equi (strip_line hx z hz), N77_4Cht.add_int_re]
    have hd : dist v u ≤ m / 2 / 2 := by
      have e : v - u = ((v - z + k * per).im : ℂ) * Complex.I := by
        apply Complex.ext
        · rw [sub_re, hv, hur]; simp
        · rw [hu]; simp [N77_4Cht.period_im, N77_4Cht.period_re]; ring
      rw [dist_eq_norm, e, norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg hk.1]
      linarith [hk.2]
    have := N25_6Fin.harnack_im (G := fun w => Complex.I * F w) (w := u) (r := m / 2) (by linarith)
      ((h.dif.mono (hb u hur)).const_mul _) (fun w hw => by simpa using (h.pos w (hb u hur hw)).le) hd
    simp only [mul_im, I_re, I_im, zero_mul, one_mul, zero_add] at this
    linarith
  have h1 := mean_le h.dif.continuousOn (strip_line hx) key
  rw [h.mean_eq hm1 hx] at h1
  have h2 := le_of_mul_le_mul_left h1 Real.two_pi_pos
  linarith

/-- The map read from the other edge commutes with the period too, and has the same means. -/
theorem _root_.IGBlueprint.Lib.N80_3Fin.Edg.Uni.mean_flip (h : Uni m F) (hm : 1 ≤ m) {x : ℝ} (hx : x ∈ Ioo 0 m) :
    mean (fun w => (m : ℂ) - F (m - w)) x = 2 * π * x := by
  have hx' : m - x ∈ Ioo 0 m := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hl := strip_line hx'
  set g : ℝ → ℝ := fun y => (F ((m - x : ℝ) + y * Complex.I)).re with hg
  have hgc : Continuous g := continuous_re.comp (N77_4Cht.col_cont h.dif.continuousOn hl)
  have hgp : Function.Periodic g (2 * π) := fun y => by
    have e : ((m - x : ℝ) : ℂ) + (y + 2 * π : ℝ) * Complex.I = ((m - x : ℝ) : ℂ) + y * Complex.I + per := by
      rw [per_eq]; push_cast; ring
    show (F _).re = (F _).re
    rw [e, h.equi _ (hl _ (by simp)), add_re, N77_4Cht.period_re, add_zero]
  have e1 : mean (fun w => (m : ℂ) - F (m - w)) x = ∫ y in (0 : ℝ)..(2 * π), (m - g (-y)) := by
    refine intervalIntegral.integral_congr fun y _ => ?_
    show ((m : ℂ) - F (m - (x + y * Complex.I))).re = m - (F _).re
    rw [sub_re, ofReal_re]; congr 3; push_cast; ring
  have e2 : ∫ y in (0 : ℝ)..(2 * π), g (-y) = mean F (m - x) := by
    rw [intervalIntegral.integral_comp_neg, neg_zero]
    have := hgp.intervalIntegral_add_eq (-(2 * π)) 0
    rw [neg_add_cancel, zero_add] at this
    rw [this]; rfl
  rw [e1, intervalIntegral.integral_sub intervalIntegrable_const ((show Continuous fun y => g (-y) from hgc.comp continuous_neg).intervalIntegrable _ _), e2,
    h.mean_eq hm hx', intervalIntegral.integral_const, smul_eq_mul]
  ring

end IGBlueprint.Lib.N80_3Fin.Clk
