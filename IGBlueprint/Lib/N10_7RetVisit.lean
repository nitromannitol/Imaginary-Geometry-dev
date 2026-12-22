import IGBlueprint.Lib.N10_7RetStop
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.PathMeasurable

/-! Two successive visits of the curve of a stage are two successive times of its trace. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal unitInterval

namespace IGBlueprint.Lib.N10_7

open IGBlueprint

attribute [local instance] CurveBorel.sphMetric in
/-- A visit of the curve of a parametrization is a visit of the parametrization. -/
theorem visit_ofRaw (p : RawCurve) {s t : unitInterval} (hst : s ≤ t) :
    ∃ s' t' : unitInterval, s' ≤ t' ∧ p s' = (Curve.ofRaw p).run s ∧
      p t' = (Curve.ofRaw p).run t := by
  set c := Curve.ofRaw p with hc
  have hm : ∀ n : ℕ, matchCost c.rep p < 1 / ((n : ℝ) + 1) := by
    intro n
    have h : matchCost c.rep p = 0 := by
      rw [← CurveBorel.dist_ofRaw, N17_2Chart.ofRaw_rep, ← hc, dist_self]
    rw [h]
    positivity
  choose g hg using fun n => CurveBorel.exists_mc_lt (hm n)
  let U : ℕ → unitInterval × unitInterval := fun n => (g n s, g n t)
  obtain ⟨z, -, φ, hφ, hz⟩ := (isCompact_univ : IsCompact
    (univ : Set (unitInterval × unitInterval))).tendsto_subseq fun n => mem_univ (U n)
  have hle : z.1 ≤ z.2 :=
    le_of_tendsto_of_tendsto' (continuous_fst.tendsto z |>.comp hz)
      (continuous_snd.tendsto z |>.comp hz) fun n => (g (φ n)).monotone hst
  have hlim : ∀ (v x : unitInterval), Tendsto (fun n => g (φ n) v) atTop (𝓝 x) →
      p x = c.rep v := by
    intro v x hx
    have h1 : Tendsto (fun n => p (g (φ n) v)) atTop (𝓝 (p x)) := (p.continuous.tendsto x).comp hx
    have h2 : Tendsto (fun n => p (g (φ n) v)) atTop (𝓝 (c.rep v)) := by
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
        tendsto_one_div_add_atTop_nhds_zero_nat
      rw [dist_comm]
      refine (CurveBorel.dist_le_sdist _ _).trans ?_
      refine (CurveBorel.le_mc _ _ (g (φ n)) _).trans ((hg (φ n)).le.trans ?_)
      exact one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right (hφ.id_le n) 1)
    exact tendsto_nhds_unique h1 h2
  refine ⟨z.1, z.2, hle, ?_, ?_⟩
  · rw [N17_2Chart.run_coe]
    exact hlim s z.1 (continuous_fst.tendsto z |>.comp hz)
  · rw [N17_2Chart.run_coe]
    exact hlim t z.2 (continuous_snd.tendsto z |>.comp hz)

/-- A visit of the far set followed by a visit near `0` gives two times of the trace, both
before the lifetime. -/
theorem visit_times {a : Stage} (ha : a ∈ N4_6Gen.Gen) {R ρ : ℝ} (hρ : 0 < ρ) (hρR : 2 * ρ ≤ R)
    (h : ∃ s ∈ unitInterval, ∃ t ∈ unitInterval, s ≤ t ∧ a.path.run s ∈ farSet107 R ∧
      ∃ z : ℂ, a.path.run t = pt z ∧ ‖z‖ ≤ ρ) :
    ∃ v₁ v₂ : ℝ≥0, v₁ ≤ v₂ ∧ (v₂ : ℝ≥0∞) < a.life ∧ R ≤ ‖a.η v₁‖ ∧ ‖a.η v₂‖ < 2 * ρ := by
  obtain ⟨hg, -, -⟩ := gen_retGood ha
  have hgood : a ∈ PathMeasurable.good := PathMeasurable.good_of_generated hg
  have hη : Continuous a.η := IGBlueprint.Lib.N4_3Start.eta_continuous hg
  obtain ⟨s, hs, t, ht, hst, hsF, z, htz, hz⟩ := h
  rw [PathMeasurable.path_eq_raw hgood] at hsF htz
  obtain ⟨s', t', hst', es, et⟩ := visit_ofRaw (PathMeasurable.raw a)
    (s := ⟨s, hs⟩) (t := ⟨t, ht⟩) hst
  have hraw : ∀ u : unitInterval, PathMeasurable.raw a u = a.fromTime u := fun u => by
    rw [PathMeasurable.raw_apply, if_pos hgood]
  -- the time of the trace at a parameter
  let τ : ℝ → ℝ≥0 := fun u => (u / (1 - u)).toNNReal
  have hτ : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v → v < 1 → τ u ≤ τ v := by
    intro u v hu huv hv
    refine Real.toNNReal_le_toNNReal ?_
    exact div_le_div₀ (hu.trans huv) huv (by linarith) (by linarith)
  have hfin : a.fromTime t' = pt z := by rw [← hraw, et]; exact htz
  -- the second visit is before the end
  have hpole : ∀ u : ℝ, a.life ≤ (τ u : ℝ≥0∞) → u < 1 → a.fromTime u = a.endPoint := by
    intro u hu hu1
    have hl : a.life ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hu
    unfold Stage.fromTime
    rw [if_pos hu1, show (u / (1 - u)).toNNReal = τ u from rfl, hg.2.2.1 _ hu, Stage.endPoint,
      if_neg hl]
  have hR : 0 < R := by linarith
  have hfar : ∀ u : unitInterval, a.fromTime u ∈ farSet107 R → (u : ℝ) < 1 → R ≤ ‖a.η (τ u)‖ := by
    intro u hu hu1
    unfold Stage.fromTime at hu
    rw [if_pos hu1] at hu
    exact (pt_mem_farSet107 _ _).1 hu
  have hsF' : a.fromTime s' ∈ farSet107 R := by rw [← hraw, es]; exact hsF
  by_cases ht1 : (t' : ℝ) < 1 ∧ (τ t' : ℝ≥0∞) < a.life
  · have hs1 : (s' : ℝ) < 1 := lt_of_le_of_lt (show (s' : ℝ) ≤ t' from hst') ht1.1
    have hz' : a.η (τ t') = z := by
      have h := hfin
      unfold Stage.fromTime at h
      rw [if_pos ht1.1] at h
      exact OnePoint.coe_eq_coe.1 h
    refine ⟨τ s', τ t', hτ s'.2.1 hst' ht1.1, ht1.2, hfar s' hsF' hs1, ?_⟩
    rw [hz']
    linarith
  · have hend : a.endPoint = pt z := by
      rw [← hfin]
      by_cases h1 : (t' : ℝ) < 1
      · exact (hpole _ (not_lt.1 fun h => ht1 ⟨h1, h⟩) h1).symm
      · unfold Stage.fromTime
        rw [if_neg h1]
    have hl : a.life ≠ ⊤ := fun h => by
      rw [Stage.endPoint, if_pos h] at hend
      exact OnePoint.coe_ne_infty z hend.symm
    set L := a.life.toNNReal with hL
    have hLl : a.life = L := (ENNReal.coe_toNNReal hl).symm
    have hzL : a.η L = z := by
      rw [Stage.endPoint, if_neg hl] at hend
      exact OnePoint.coe_eq_coe.1 hend
    have hs1 : (s' : ℝ) < 1 ∧ (τ s' : ℝ≥0∞) < a.life := by
      by_contra hn
      have h : a.fromTime s' = pt z := by
        rw [← hend]
        by_cases h1 : (s' : ℝ) < 1
        · exact hpole _ (not_lt.1 fun h => hn ⟨h1, h⟩) h1
        · unfold Stage.fromTime
          rw [if_neg h1]
      rw [h, pt_mem_farSet107] at hsF'
      linarith
    have hv1 : τ s' < L := by
      have h := hs1.2
      rw [hLl, ENNReal.coe_lt_coe] at h
      exact h
    have hop : IsOpen {v : ℝ≥0 | ‖a.η v‖ < 2 * ρ} := isOpen_lt hη.norm continuous_const
    have hLm : L ∈ {v : ℝ≥0 | ‖a.η v‖ < 2 * ρ} := by
      show ‖a.η L‖ < 2 * ρ
      rw [hzL]
      linarith
    have hcl : L ∈ closure (Ioo (τ s') L) := by
      rw [closure_Ioo hv1.ne]
      exact right_mem_Icc.2 hv1.le
    obtain ⟨v, hv, hv'⟩ := mem_closure_iff.1 hcl _ hop hLm
    refine ⟨τ s', v, hv'.1.le, ?_, hfar s' hsF' hs1.1, hv⟩
    rw [hLl]
    exact ENNReal.coe_lt_coe.2 hv'.2

end IGBlueprint.Lib.N10_7
