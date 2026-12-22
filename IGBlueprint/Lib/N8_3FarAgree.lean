import IGBlueprint.Lib.N8_2FarSetup
import IGBlueprint.Lib.N8_3FarReady

/-!
# Node 8.3, piece P3: the far mark does not change the walk inside radius `2 √L`
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N8_3

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N8_2Up

theorem farAgree (k : ℝ) (hk : ordinary k) (w : Word) (v : ℕ → Word) (L : ℕ → ℝ)
    (hm : Moving w v) (hL : Tendsto L atTop atTop) (hb : ∀ n, Beyond (v n) (L n)) :
    ∃ J : ℕ → Measure (Stage × Stage),
      (∀ n, Coupling (J n) (stageLaw k (v n)) (stageLaw k ((v n).lastLeft (L n)))) ∧
      Tendsto (fun n => J n {p | ¬ AgreeWithin (v n) (2 * Real.sqrt (L n)) p.1 p.2}) atTop
        (𝓝 0) := by
  set c : ℝ := -2 - w.total .left with hc
  have htot : ∀ n, (v n).total .left = w.total .left := fun n => by
    have h : ∀ u : Word, u.total .left = ((u.atSide .left).map Prod.snd).sum := fun u => by
      unfold Word.total
      simp only [List.get_eq_getElem]
      rw [Fin.sum_univ_fun_getElem]
    rw [h, h, hm.2.2.1 n .left]
  have hfar : ∀ n, (v n).lastLeft (L n) = farLeft (v n) (-(L n)) c := fun n => by
    rw [hc, ← htot n]; rfl
  have hready : ∀ n, (farLeft (v n) (-(L n)) c).ready := fun n =>
    hfar n ▸ farWord_ready w v L hm hb n
  set R : ℕ → ℝ := fun n => 2 * Real.sqrt (L n) with hR
  set e : ℕ → ℝ := fun n => ((R n) ^ 2 / 2 + 2) * (c / (L n / 2)) ^ 2 / k with he
  have he0 : Tendsto e atTop (𝓝 0) := by
    have hinv : Tendsto (fun n => (L n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hL
    have h := (hinv.add (hinv.pow 2)).const_mul (8 * c ^ 2 / k)
    rw [show 8 * c ^ 2 / k * (0 + (0 : ℝ) ^ 2) = 0 by ring] at h
    refine h.congr' ?_
    filter_upwards [hL.eventually_gt_atTop 0] with n hn
    have hs : (R n) ^ 2 = 4 * L n := by
      rw [hR]; dsimp only; rw [mul_pow, Real.sq_sqrt hn.le]; ring
    have hk0 : k ≠ 0 := hk.1.ne'
    rw [he]; dsimp only; rw [hs]; field_simp; ring
  have hsetup : ∀ᶠ n in atTop,
      N8_2FarTilt.FarSetup k (v n) (farLeft (v n) (-(L n)) c) (R n) (e n) := by
    filter_upwards [hL.eventually_ge_atTop 900] with n hn
    have h0 : 0 ≤ L n := by linarith
    have hs : Real.sqrt (L n) * Real.sqrt (L n) = L n := Real.mul_self_sqrt h0
    have h30 : (30 : ℝ) ≤ Real.sqrt (L n) := by
      rw [show (30 : ℝ) = Real.sqrt 900 by
        rw [show (900 : ℝ) = 30 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt hn
    have h2 : 30 * Real.sqrt (L n) ≤ L n := by
      nlinarith [mul_le_mul_of_nonneg_right h30 (Real.sqrt_nonneg (L n))]
    refine N8_2FarSetup.farSetup hk.1 (hm.2.1 n) (hready n) (by linarith)
      (d := L n / 2) (by linarith) ?_ ?_
    · rw [hR]; dsimp only; linarith
    · rw [hR]; dsimp only; linarith
  haveI : ∀ n, IsProbabilityMeasure (stageLaw k (v n)) := fun n =>
    StageLaw.isProbabilityMeasure_stageLaw hk.1 (hm.2.1 n).1
  have hJ : ∀ n, ∃ J : Measure (Stage × Stage),
      Coupling J (stageLaw k (v n)) (stageLaw k (farLeft (v n) (-(L n)) c)) ∧
      (N8_2FarTilt.FarSetup k (v n) (farLeft (v n) (-(L n)) c) (R n) (e n) →
        J {p | ¬ AgreeWithin (v n) (R n) p.1 p.2} ≤
          ENNReal.ofReal (√(Real.exp (e n) - 1))) := by
    intro n
    by_cases hn : N8_2FarTilt.FarSetup k (v n) (farLeft (v n) (-(L n)) c) (R n) (e n)
    · obtain ⟨J, hJ, hbad⟩ :=
        N8_2AgreeMeas.exists_coupling_of_tiltData (N8_2FarTilt.tiltData_of_setup hn)
      exact ⟨J, hJ, fun _ => hbad⟩
    · haveI := StageLaw.isProbabilityMeasure_stageLaw hk.1 (hready n).1
      refine ⟨(stageLaw k (v n)).prod (stageLaw k (farLeft (v n) (-(L n)) c)), ⟨?_, ?_⟩,
        fun h => absurd h hn⟩
      · rw [Measure.map_fst_prod, measure_univ, one_smul]
      · rw [Measure.map_snd_prod, measure_univ, one_smul]
  choose J hJc hJb using hJ
  refine ⟨J, fun n => (hfar n).symm ▸ hJc n,
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (N8_2DensCoup.tendsto_sqrt_exp_sub_one he0) (Eventually.of_forall fun n => zero_le) ?_⟩
  filter_upwards [hsetup] with n hn
  exact hJb n hn

end IGBlueprint.Lib.N8_3
