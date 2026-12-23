import IGBlueprint.Lib.N50_2FinTyp
import IGBlueprint.Lib.N49_1FinLaw
import IGBlueprint.Lib.N49_1FinRml
import IGBlueprint.Lib.N40_2CorGen
import IGBlueprint.Lib.N24_1FinCrv

/-!
# Node 50.2: the radial path to the target of a clean host

`Rgd v r`: the path `r` to `v` exists for all times, is generated, starts at the image of `0` and runs to its target. The set of these paths contains
a measurable set (`rset`) which contains almost every path for each fixed target; hence the path to the target of each clean host has the property
(`rad_ae`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (Whole)
open IGBlueprint.Lib.N49_1Fin (RT RTm)
open IGBlueprint.Lib.N36_2Fin (J)

/-- The path to `v` is complete. -/
structure Rgd (v : ℂ) (r : Radial) : Prop where
  whole : Whole r
  gen : N23_1Fin.AllGen r.W
  start : r.W 0 = 2 * v.arg

/-- The tip goes to `0`, along the rational times. -/
def rlim (r : Radial) : Prop := ∀ n : ℕ, ∃ N : ℕ, ∀ t : ℚ, (N : ℝ) ≤ t → ‖N20_1T.tipM (t : ℝ).toNNReal r.W‖ ≤ 1 / ((n : ℝ) + 1)

theorem meas_rlim : Measurable rlim := by
  refine Measurable.forall fun n => Measurable.exists fun N => Measurable.forall fun t => ?_
  refine Measurable.imp measurable_const ?_
  exact (measurableSet_setOf).1 (measurableSet_le (N24_1Fin.measurable_tipW _).norm measurable_const)

/-- The measurable set of paths. -/
def rset : Set (ℂ × Radial) := {p | (p.2 ∈ N21_3.Cset ∧ p.2.life = ⊤) ∧ (N21_1Pair.radialValidityEvent 3 p.2 ∧ rlim p.2) ∧ p.2.W 0 = 2 * p.1.arg}

theorem meas_rset : MeasurableSet rset := by
  refine MeasurableSet.inter (MeasurableSet.inter (measurable_snd N21_3.measurableSet_Cset)
    ((N21_2Fin.measurable_radlife.comp measurable_snd) (measurableSet_singleton ⊤))) (MeasurableSet.inter (MeasurableSet.inter ?_ ?_) ?_)
  · exact measurable_snd (measurableSet_setOf.2 (N21_1Pair.measurable_radialValidityEvent 3))
  · exact measurable_snd (measurableSet_setOf.2 meas_rlim)
  · exact measurableSet_eq_fun ((N21_2Fin.measurable_radW 0).comp measurable_snd) ((Complex.measurable_arg.comp measurable_fst).const_mul 2)

theorem tip_rat {r : Radial} (hA : N23_1Fin.AllGen r.W) (t : ℝ≥0) : N20_1T.tipM t r.W = r.tip t := N20_1T.tipM_eq hA.cont (hA.gen0 t)

theorem cont_tip {r : Radial} (hA : N23_1Fin.AllGen r.W) : Continuous r.tip := by
  have h : ∀ t, Complex.exp (Complex.I * N23_1.radialCoverTip r.W t) = r.tip t := fun t => N23_1.radialCoverTip_exp hA.cont (hA.gen0 t)
  rw [show r.tip = fun t => Complex.exp (Complex.I * N23_1.radialCoverTip r.W t) from funext fun t => (h t).symm]
  exact Complex.continuous_exp.comp (continuous_const.mul (N23_1Fin.continuous_coverTip hA))

theorem rgd_of {v : ℂ} {r : Radial} (h : (v, r) ∈ rset) : Rgd v r := by
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ := h
  have hA := N40_2Cor.allGen_of_event h2 h1 h3
  have hv := N21_1Pair.radialValidityEvent_valid h1 h3
  refine ⟨⟨h2, hv, ?_, h1.1⟩, hA, h5⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := h4 n
  refine ⟨N + 1, fun t ht => ?_⟩
  rw [dist_zero_right]
  refine lt_of_le_of_lt ?_ hn
  have hc : ContinuousAt (fun s : ℝ => ‖r.tip s.toNNReal‖) t := ((cont_tip hA).comp continuous_real_toNNReal).norm.continuousAt
  by_contra hlt
  push Not at hlt
  have h6 : ∀ᶠ s : ℝ in 𝓝 (t : ℝ), 1 / ((n : ℝ) + 1) < ‖r.tip s.toNNReal‖ :=
    hc.eventually (lt_mem_nhds (by show _ < ‖r.tip (t : ℝ).toNNReal‖; rw [Real.toNNReal_coe]; exact hlt))
  have h7 : ∀ᶠ s : ℝ in 𝓝 (t : ℝ), (N : ℝ) < s := lt_mem_nhds (by
    have : ((N + 1 : ℝ≥0) : ℝ) ≤ t := NNReal.coe_le_coe.2 ht
    push_cast at this; linarith)
  obtain ⟨_, ⟨q, rfl⟩, s1, s2⟩ := (Rat.denseRange_cast (𝕜 := ℝ)).inter_nhds_nonempty (h6.and h7)
  have h8 := hN q s2.le
  rw [tip_rat hA] at h8
  exact absurd h8 (not_le.2 s1)

/-- For each fixed target almost every path is in the set. -/
theorem rset_ae (h35 : Open35_3) {K : ℝ} (hK : narrow K) {v : ℂ} (hv : v ∈ H) : ∀ᵐ g ∂J K, (v, RTm K (v, g)) ∈ rset := by
  have hK0 : 0 < K := by linarith [hK.1]
  obtain ⟨ε, -, h1⟩ := N49_1Fin.good_ae h35 hK.1 hv
  have h2 := N49_1Fin.of_radial h35 hK.1 hv (N21_1Pair.ae_radialValidityEvent (μ := 0 / Real.sqrt K) hK0
    (N36_2Fin.Rad.legal_cw hK.1 (N49_1Fin.arg_mem' hv)).1)
  filter_upwards [h1, h2, N49_1Fin.fineStep h35 K hK v hv, (N49_1Fin.wholeStep h35 K hK v hv).2] with g a b c e
  rw [N49_1Fin.RTm_eq hv]
  have hC : RT K v g ∈ N21_3.Cset := ⟨a.1.contW, a.1.contV⟩
  have hA := N40_2Cor.allGen_of_event a.1.life hC b
  refine ⟨⟨hC, a.1.life⟩, ⟨b, fun n => ?_⟩, c.start⟩
  have h3 := (Metric.tendsto_atTop.1 e.lim) (1 / ((n : ℝ) + 1)) (by positivity)
  obtain ⟨T, hT⟩ := h3
  obtain ⟨N, hN⟩ := exists_nat_ge (T : ℝ)
  refine ⟨N, fun t ht => ?_⟩
  have h4 := hT (t : ℝ).toNNReal (NNReal.coe_le_coe.1 (by rw [Real.coe_toNNReal _ ((Nat.cast_nonneg N).trans ht)]; exact hN.trans ht))
  rw [dist_zero_right] at h4
  rw [tip_rat hA]; exact h4.le

/-- **The path to the target of a clean host is complete.** -/
theorem rad_ae (I : Inp) : Every fun d => Rgd d.q (RT d.K d.q d.g) := by
  intro K z L R hK hR
  have hK0 : 0 < K := by linarith [hK.1]
  have hE : MeasurableSet {p : ℂ × HField | (p.1, RTm K p) ∈ rset} := (measurable_fst.prodMk (N49_1Fin.meas_RTm hK0)) meas_rset
  filter_upwards [tgt_ae I hK hE (fun v hv => rset_ae I.h353 hK hv) hR, siteStep I K z L R hK hR] with h h1 h2 i j hc
  have h3 := rgd_of (h1 i j hc)
  rw [show RTm K (_, _) = RT K _ _ from N49_1Fin.RTm_eq (h2 i j hc).q_mem _] at h3
  exact h3

end IGBlueprint.Lib.N50_2Fin
