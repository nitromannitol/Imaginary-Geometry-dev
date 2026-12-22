import IGBlueprint.Lib.N37_3Uniq
import IGBlueprint.Lib.N24_2_Prefix
import IGBlueprint.Lib.N24_1Assembly
import IGBlueprint.Lib.N21_1PairCoincidence
import IGBlueprint.Lib.N21_1PairCode
import IGBlueprint.Lib.N21_1DiskCovariance
import IGBlueprint.Lib.N23_1SmallCaps
import IGBlueprint.Lib.N22_1FiberUniqueRead
import Mathlib.Analysis.Complex.Schwarz
import IGBlueprint.Lib.N21_1PairCodeAtom
import Mathlib.Probability.Kernel.CompProdEqIff

import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.N24_2_Run
import IGBlueprint.Lib.N24_2_Clock
import IGBlueprint.Lib.N24_2_Drive

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N24_2
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_1Pair

private theorem tip_zero {r : Radial} (hg : diskGenerated r.W 0) : r.tip 0 = cis (r.W 0) := by
  refine dist_le_zero.1 (le_of_forall_pos_le_add fun δ hδ => ?_)
  rw [zero_add]
  refine (N23_1.radialTip_small_cap hg hδ (by rw [NNReal.coe_zero]; positivity)
    (fun u hu => ?_)).le
  have : u = 0 := le_antisymm (by simpa using hu.2) hu.1
  rw [this, Real.toNNReal_zero, dist_self]
  positivity

/-- The opening path of a clean run avoids the pole up to its exit, and is read back
by the inverse chart. -/
private theorem opening_path {q μ : ℝ} {o : Opening} (ho : o.valid) {r : Radial}
    (hr : clean q μ o.a r) :
    (∀ t ≤ o.time r, r.tip t ≠ o.poleImage) ∧
      ∃ p : RawCurve, (∀ u : unitInterval,
          p u = pt (o.inv (r.tip ((o.time r : ℝ)*u).toNNReal))) ∧ o.cut r = Curve.ofRaw p := by
  obtain ⟨hval, hlife, hW0, B, hsol⟩ := hr
  have hc : Continuous r.W := hsol.1.1
  have hRpos : 0 < o.R := ho.2.1
  have him : 0 < o.z.im := by linarith [ho.2.2.1]
  have hzne : o.z ≠ 0 := fun h => by
    rw [h] at him
    simp at him
  have hex := N24_1.opening_exit_norm hRpos ho.2.2.1 hval hlife hc hW0
  have htip : Continuous r.tip := by
    refine continuousOn_univ.1 ?_
    have hset : {t : ℝ≥0 | (t : ℝ≥0∞) < r.life} = univ := by ext t; simp [hlife]
    rw [← hset]
    exact hval.1
  have h0 : r.tip 0 = cis o.a.w := by
    rw [tip_zero (hval.2 0 (by rw [hlife]; exact ENNReal.coe_lt_top)), hW0]
  have hPz : o.poleImage * o.z = cis o.a.w * star o.z := by
    unfold Opening.poleImage
    rw [div_mul_cancel₀ _ hzne]
  have hstar : ‖star o.z - o.z‖ = 2 * o.z.im := by
    have : star o.z - o.z = -(((2 * o.z.im : ℝ)) * Complex.I) := by
      apply Complex.ext <;> simp [two_mul] <;> ring
    rw [this, norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  have hPne : cis o.a.w ≠ o.poleImage := fun h => by
    have h1 : cis o.a.w * o.z = cis o.a.w * star o.z := by rw [← hPz, ← h]
    have h2 := mul_left_cancel₀ (N24_2.Prefix.cis_ne_zero _) h1
    rw [← h2, sub_self, norm_zero] at hstar
    linarith
  have hPnorm : ‖o.poleImage‖ = 1 := by
    unfold Opening.poleImage
    rw [norm_div, norm_mul, norm_star, norm_cis, one_mul, div_self (norm_ne_zero_iff.2 hzne)]
  have hav : ∀ t ≤ o.time r, r.tip t ≠ o.poleImage := by
    intro t ht htP
    set g : ℝ≥0 → ℝ := fun s => ‖r.tip s * star o.z - o.poleImage * o.z‖
      - o.R * ‖r.tip s - o.poleImage‖ with hg
    have hgc : Continuous g :=
      ((htip.mul continuous_const).sub continuous_const).norm.sub
        (continuous_const.mul (htip.sub continuous_const).norm)
    have hgP : ∀ s, r.tip s = o.poleImage → 0 < g s := fun s hs => by
      simp only [hg, hs, sub_self, norm_zero, mul_zero, sub_zero]
      rw [← mul_sub, norm_mul, hPnorm, one_mul, hstar]
      positivity
    have hg0 : g 0 < 0 := by
      simp only [hg, h0, hPz, sub_self, norm_zero, zero_sub, neg_lt_zero]
      exact mul_pos hRpos (norm_pos_iff.2 (sub_ne_zero.2 hPne))
    obtain ⟨s, hs, hgs⟩ := intermediate_value_Icc (zero_le : (0 : ℝ≥0) ≤ t) hgc.continuousOn
      ⟨hg0.le, (hgP t htP).le⟩
    have hsP : r.tip s ≠ o.poleImage := fun h => (hgP s h).ne' hgs
    have hsR : ‖o.inv (r.tip s)‖ = o.R := by
      have hd : ‖r.tip s - o.poleImage‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hsP)
      unfold Opening.inv
      rw [norm_div, div_eq_iff hd]
      exact sub_eq_zero.1 hgs
    have hst : s < t := lt_of_le_of_ne hs.2 fun h => hsP (h ▸ htP)
    exact (hex.2 s (lt_of_lt_of_le hst ht)).ne hsR
  refine ⟨hav, ?_⟩
  have htime : ∀ u : unitInterval, ((o.time r : ℝ)*u).toNNReal ≤ o.time r := fun u =>
    Real.toNNReal_le_iff_le_coe.2 (mul_le_of_le_one_right (NNReal.coe_nonneg _) u.2.2)
  have hcont : Continuous fun u : unitInterval =>
      pt (o.inv (r.tip ((o.time r : ℝ)*u).toNNReal)) := by
    have h1 : Continuous fun u : unitInterval => r.tip ((o.time r : ℝ)*u).toNNReal :=
      htip.comp (continuous_real_toNNReal.comp (continuous_const.mul continuous_subtype_val))
    refine OnePoint.continuous_coe.comp ?_
    exact ((h1.mul continuous_const).sub continuous_const).div (h1.sub continuous_const)
      fun u => sub_ne_zero.2 (hav _ (htime u))
  exact ⟨⟨_, hcont⟩, fun _ => rfl, N1_2.ofFun_eq_ofRaw fun _ => rfl⟩

private theorem inv_inj {o : Opening} (him : 0 < o.z.im) {a b : ℂ} (ha : a ≠ o.poleImage)
    (hb : b ≠ o.poleImage) (h : o.inv a = o.inv b) : a = b := by
  have hzne : o.z ≠ 0 := fun h => by
    rw [h] at him
    simp at him
  have hP : o.poleImage ≠ 0 :=
    div_ne_zero (mul_ne_zero (N24_2.Prefix.cis_ne_zero _) (star_ne_zero.2 hzne)) hzne
  have hs : star o.z - o.z ≠ 0 := fun h => by
    have := congrArg Complex.im h
    simp at this
    linarith
  unfold Opening.inv at h
  rw [div_eq_div_iff (sub_ne_zero.2 ha) (sub_ne_zero.2 hb)] at h
  have h3 : o.poleImage * (star o.z - o.z) * (b - a) = 0 := by linear_combination h
  rcases mul_eq_zero.1 h3 with h4 | h4
  · exact absurd h4 (mul_ne_zero hP hs)
  · exact (sub_eq_zero.1 h4).symm

theorem match_cut {q μ : ℝ} {o : Opening} (ho : o.valid)
    {r R : Radial} (hr : clean q μ o.a r) (hR : clean q μ o.a R)
    (he : o.cut r = o.cut R) : EqOn r.W R.W (Iic (o.time r)) := by
  obtain ⟨hav, p, hp, hcut⟩ := opening_path ho hr
  obtain ⟨hav', p', hp', hcut'⟩ := opening_path ho hR
  have him : 0 < o.z.im := by linarith [ho.2.2.1, ho.2.1]
  have hm : matchCost p p' = 0 := by
    have e : Curve.ofRaw p = Curve.ofRaw p' := hcut.symm.trans (he.trans hcut')
    exact CurveBorel.matchCost_eq_zero_of_eqvGen (Quot.eqvGen_exact e)
  have hlt : ∀ (ρ : Radial), ρ.life = ⊤ → ∀ t : ℝ≥0, (t : ℝ≥0∞) < ρ.life := fun ρ h t => by
    rw [h]; exact ENNReal.coe_lt_top
  have htime : ∀ (ρ : Radial) (u : unitInterval),
      ((o.time ρ : ℝ)*u).toNNReal ≤ o.time ρ := fun ρ u =>
    Real.toNNReal_le_iff_le_coe.2 (mul_le_of_le_one_right (NNReal.coe_nonneg _) u.2.2)
  have key : ∀ s ≤ o.time r, s ≤ o.time R ∧ EqOn (radialInv r.W s) (radialInv R.W s) D := by
    intro s hs
    obtain ⟨u, -, hu⟩ := N24_2.Prefix.exists_time (o.time r) s 1 (by
      rw [Set.Icc.coe_one, mul_one]; exact NNReal.coe_le_coe.2 hs)
    obtain ⟨v, -, hback, hforth⟩ := N24_2.Prefix.exists_match2 hm u
    set s' : ℝ≥0 := ((o.time R : ℝ)*v).toNNReal with hs'
    have hsu : (s : ℝ) = (o.time r : ℝ) * u := by
      rw [← hu, Real.coe_toNNReal _ (mul_nonneg (NNReal.coe_nonneg _) u.2.1)]
    have hs'v : (s' : ℝ) = (o.time R : ℝ) * v :=
      Real.coe_toNNReal _ (mul_nonneg (NNReal.coe_nonneg _) v.2.1)
    have htips : radialTip r.W '' Icc 0 s = radialTip R.W '' Icc 0 s' := by
      apply Subset.antisymm
      · rintro _ ⟨w, hw, rfl⟩
        obtain ⟨u', hu', hw'⟩ := N24_2.Prefix.exists_time (o.time r) w u
          (hsu ▸ NNReal.coe_le_coe.2 hw.2)
        obtain ⟨v', hv', hq⟩ := hforth u' hu'
        rw [hp' v', hp u', hw'] at hq
        have h1 := inv_inj him (hav' _ (htime R v')) (hav _ (hw.2.trans hs))
          (OnePoint.coe_injective hq)
        exact ⟨((o.time R : ℝ)*v').toNNReal, ⟨zero_le, Real.toNNReal_le_toNNReal
          (mul_le_mul_of_nonneg_left (Subtype.coe_le_coe.2 hv') (NNReal.coe_nonneg _))⟩, h1⟩
      · rintro _ ⟨w, hw, rfl⟩
        obtain ⟨v', hv', hw'⟩ := N24_2.Prefix.exists_time (o.time R) w v
          (hs'v ▸ NNReal.coe_le_coe.2 hw.2)
        obtain ⟨u', hu', hq⟩ := hback v' hv'
        rw [hp' v', hp u', hw'] at hq
        have hwT : w ≤ o.time R := hw.2.trans (htime R v)
        have h1 := inv_inj him (hav _ (htime r u')) (hav' _ hwT) (OnePoint.coe_injective hq)
        refine ⟨((o.time r : ℝ)*u').toNNReal, ⟨zero_le, ?_⟩, h1⟩
        rw [← hu]
        exact Real.toNNReal_le_toNNReal
          (mul_le_mul_of_nonneg_left (Subtype.coe_le_coe.2 hu') (NNReal.coe_nonneg _))
    have hg := hr.1.2 s (hlt r hr.2.1 s)
    have hg' := hR.1.2 s' (hlt R hR.2.1 s')
    have hdom : radialDomain r.W s = radialDomain R.W s' := by
      rw [hg.2.2.2.2.2, hg'.2.2.2.2.2, htips]
    obtain ⟨⟨_, _, _, B, hsol⟩, ⟨_, _, _, B', hsol'⟩⟩ := And.intro hr hR
    obtain ⟨hss, heq⟩ := clock hsol.1.1 hsol'.1.1 hg hg' hdom
    refine ⟨?_, ?_⟩
    · rw [hss]; exact htime R v
    · rw [← hss] at heq; exact heq
  obtain ⟨hrv, hrl, hrW, B, hsol⟩ := hr
  obtain ⟨hRv, hRl, hRW, B', hsol'⟩ := hR
  exact drive hsol.1.1 hsol'.1.1 (hrW.trans hRW.symm)
    (fun t _ => hrv.2 t (hlt r hrl t)) (fun t _ => hRv.2 t (hlt R hRl t))
    (fun t ht => (key t ht).2)

end IGBlueprint.Lib.N24_2
