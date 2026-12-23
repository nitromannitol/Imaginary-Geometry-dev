import IGBlueprint.Lib.N63_3FinACut
import IGBlueprint.Lib.N50_2FinRad
import IGBlueprint.Lib.N63_3FinDefs

/-!
# Node 63.3: the visits of the path to the target of a clean host

`vset`: the measurable form of `Vis`, with rational times. `vset_iff`: the two forms agree for a path which is generated. `vis_host`: the path to the target of
each clean host has the visits `Vis`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N63_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N49_1Fin (RT RTm)
open IGBlueprint.Lib.N57_2Fin (lc lc_zero lc_cont lc_im)

/-- The path stays away from `ζ` on each interval of rational ends. -/
def Far (r : Radial) (ζ : ℂ) : Prop := ∀ a b : ℚ, 0 < a → a < b → ∃ m : ℕ, ∀ t : ℚ, a ≤ t → t ≤ b →
  1 / ((m : ℝ) + 1) ≤ ‖N20_1T.tipM (t : ℝ).toNNReal r.W - ζ‖

/-- The path touches the circle on the side `s`. -/
def Tch (r : Radial) (s : Side) : Prop := ∃ (b : ℚ) (m : ℕ), ∀ n : ℕ, ∃ t : ℚ, 0 ≤ t ∧ t ≤ b ∧
  (N28_1Fin.liftZ (t : ℝ).toNNReal r.W).im ≤ 1 / ((n : ℝ) + 1) ∧ 1 / ((m : ℝ) + 1) ≤ s.sign * (N28_1Fin.liftZ (t : ℝ).toNNReal r.W).re

/-- The measurable form of `Vis`. -/
def vset : Set Radial := {r | Far r (cis (r.W 0)) ∧ (∀ θ : ℚ, Far r (cis θ)) ∧ ∀ s, Tch r s}

theorem meas_far {ζ : Radial → ℂ} (hζ : Measurable ζ) : Measurable fun r => Far r (ζ r) := by
  refine Measurable.forall fun a => Measurable.forall fun b => Measurable.imp measurable_const (Measurable.imp measurable_const ?_)
  refine Measurable.exists fun m => Measurable.forall fun t => Measurable.imp measurable_const (Measurable.imp measurable_const ?_)
  exact (measurableSet_setOfPred).1 (measurableSet_le measurable_const ((N24_1Fin.measurable_tipW _).sub hζ).norm)

theorem meas_tch (s : Side) : Measurable fun r => Tch r s := by
  have h : ∀ t : ℚ, Measurable fun r : Radial => N28_1Fin.liftZ (t : ℝ).toNNReal r.W := fun t => (N28_1Fin.measurable_liftZ _).comp N20_1R.measurable_W
  refine Measurable.exists fun b => Measurable.exists fun m => Measurable.forall fun n => Measurable.exists fun t => ?_
  refine Measurable.and measurable_const (Measurable.and measurable_const (Measurable.and ?_ ?_))
  · exact (measurableSet_setOfPred).1 (measurableSet_le (Complex.measurable_im.comp (h t)) measurable_const)
  · exact (measurableSet_setOfPred).1 (measurableSet_le measurable_const ((Complex.measurable_re.comp (h t)).const_mul _))

theorem meas_vset : MeasurableSet vset := by
  have hc : Measurable cis := by unfold cis; fun_prop
  refine measurableSet_setOfPred.2 (Measurable.and (meas_far (hc.comp (N21_2Fin.measurable_radW 0))) (Measurable.and ?_ ?_))
  · exact Measurable.forall fun θ => meas_far measurable_const
  · exact Measurable.forall fun s => meas_tch s

theorem rat_ge {f : ℝ → ℝ} (hf : Continuous f) {a b c t : ℝ} (h : ∀ q : ℚ, a ≤ q → q ≤ b → c ≤ f q) (ht : t ∈ Ioo a b) : c ≤ f t := by
  by_contra! hn
  obtain ⟨_, ⟨q, rfl⟩, h1, h2⟩ := (Rat.denseRange_cast (𝕜 := ℝ)).inter_nhds_nonempty
    ((hf.continuousAt.eventually (gt_mem_nhds hn)).and (Ioo_mem_nhds ht.1 ht.2))
  exact absurd (h q h2.1.le h2.2.le) (not_le.2 h1)

variable {r : Radial}

theorem far_iff (hA : AllGen r.W) {ζ : ℂ} : Far r ζ ↔ ∀ t : ℝ≥0, 0 < t → r.tip t ≠ ζ := by
  have hc : Continuous fun s : ℝ => ‖r.tip s.toNNReal - ζ‖ :=
    (((N50_2Fin.cont_tip hA).comp continuous_real_toNNReal).sub continuous_const).norm
  constructor
  · intro h t ht e
    have ht' : (0 : ℝ) < t := ht
    obtain ⟨a, a1, a2⟩ := exists_rat_btwn ht'
    obtain ⟨b, b1, -⟩ := exists_rat_btwn (lt_add_one (t : ℝ))
    obtain ⟨m, hm⟩ := h a b (by exact_mod_cast a1) (by exact_mod_cast a2.trans b1)
    have h1 := rat_ge hc (c := 1 / ((m : ℝ) + 1)) (t := t) (fun q q1 q2 => by
      have := hm q (by exact_mod_cast q1) (by exact_mod_cast q2)
      rwa [N50_2Fin.tip_rat hA] at this) ⟨a2, b1⟩
    rw [Real.toNNReal_coe, e, sub_self, norm_zero] at h1
    have : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    linarith
  · intro h a b ha hab
    have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab.le
    obtain ⟨t, ht, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hab') hc.continuousOn
    have h1 : 0 < ‖r.tip t.toNNReal - ζ‖ :=
      norm_pos_iff.2 (sub_ne_zero.2 (h _ (Real.toNNReal_pos.2 ((show (0 : ℝ) < a by exact_mod_cast ha).trans_le ht.1))))
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt h1
    refine ⟨m, fun q q1 q2 => ?_⟩
    rw [N50_2Fin.tip_rat hA]
    exact hm.le.trans (hmin ⟨by exact_mod_cast q1, by exact_mod_cast q2⟩)

theorem tch_iff (hA : AllGen r.W) (s : Side) : Tch r s ↔ ∃ t, (lc r t).im = 0 ∧ 0 < s.sign * (lc r t).re := by
  have hl : ∀ t, N28_1Fin.liftZ t r.W = lc r t := fun t => N28_1Fin.liftZ_eq hA t
  have hc : Continuous fun x : ℝ => lc r x.toNNReal := (lc_cont hA).comp continuous_real_toNNReal
  have hi : Continuous fun x : ℝ => (lc r x.toNNReal).im := Complex.continuous_im.comp hc
  have hr : Continuous fun x : ℝ => s.sign * (lc r x.toNNReal).re := continuous_const.mul (Complex.continuous_re.comp hc)
  constructor
  · rintro ⟨b, m, h⟩
    set A : Set ℝ := Icc 0 (b : ℝ) ∩ {x | 1 / ((m : ℝ) + 1) ≤ s.sign * (lc r x.toNNReal).re} with hAd
    have hAc : IsCompact A := isCompact_Icc.inter_right (isClosed_le continuous_const hr)
    have hin : ∀ n : ℕ, ∃ x ∈ A, (lc r x.toNNReal).im ≤ 1 / ((n : ℝ) + 1) := fun n => by
      obtain ⟨t, t1, t2, t3, t4⟩ := h n
      rw [hl] at t3 t4
      exact ⟨t, ⟨⟨by exact_mod_cast t1, by exact_mod_cast t2⟩, t4⟩, t3⟩
    obtain ⟨x₀, hx₀, -⟩ := hin 0
    obtain ⟨x, hx, hmin⟩ := hAc.exists_isMinOn ⟨x₀, hx₀⟩ hi.continuousOn
    refine ⟨x.toNNReal, le_antisymm ?_ (lc_im hA _), (by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 1)).trans_le hx.2⟩
    by_contra! hn
    obtain ⟨n, hn'⟩ := exists_nat_one_div_lt hn
    obtain ⟨y, hy, hy'⟩ := hin n
    exact absurd (hy'.trans_lt hn') (not_lt.2 (hmin hy))
  · rintro ⟨t, t1, t2⟩
    have ht : (0 : ℝ) < t := lt_of_le_of_ne t.coe_nonneg fun e => by
      rw [show t = 0 from (NNReal.coe_eq_zero.1 e.symm), lc_zero hA] at t2; simp at t2
    obtain ⟨b, b1, -⟩ := exists_rat_btwn (lt_add_one (t : ℝ))
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt t2
    refine ⟨b, m, fun n => ?_⟩
    have h1 : ∀ᶠ x : ℝ in 𝓝 (t : ℝ), (lc r x.toNNReal).im < 1 / ((n : ℝ) + 1) :=
      hi.continuousAt.eventually (gt_mem_nhds (by show (lc r (t : ℝ).toNNReal).im < _; rw [Real.toNNReal_coe, t1]; positivity))
    have h2 : ∀ᶠ x : ℝ in 𝓝 (t : ℝ), 1 / ((m : ℝ) + 1) < s.sign * (lc r x.toNNReal).re :=
      hr.continuousAt.eventually (lt_mem_nhds (by show _ < s.sign * (lc r (t : ℝ).toNNReal).re; rw [Real.toNNReal_coe]; exact hm))
    obtain ⟨_, ⟨q, rfl⟩, ⟨q1, q2⟩, q3⟩ := (Rat.denseRange_cast (𝕜 := ℝ)).inter_nhds_nonempty ((h1.and h2).and (Ioo_mem_nhds ht b1))
    refine ⟨q, by exact_mod_cast q3.1.le, by exact_mod_cast q3.2.le, ?_, ?_⟩
    · rw [hl]; exact q1.le
    · rw [hl]; exact q2.le

theorem vset_iff (hA : AllGen r.W) : r ∈ vset ↔ Vis r := by
  have e : cis (r.W 0) = r.tip 0 := by
    have := N57_2Fin.lc_zero hA
    have h1 := N23_1.radialCoverTip_exp hA.cont (hA.gen0 0)
    unfold lc at this
    rw [sub_eq_zero.1 this] at h1
    show _ = radialTip r.W 0
    rw [← h1]; unfold cis; rw [mul_comm]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun t ht h => (far_iff hA).1 h1 t ht (h.trans e.symm), fun θ => (far_iff hA).1 (h2 θ), fun s => (tch_iff hA s).1 (h3 s)⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨(far_iff hA).2 fun t ht h => h1 t ht (h.trans e), fun θ => (far_iff hA).2 (h2 θ), fun s => (tch_iff hA s).2 (h3 s)⟩

/-- **The visits of the path to the target of a clean host.** -/
theorem vis_host (I : Inp) : Every fun d => Vis (RT d.K d.q d.g) := by
  intro K z L R hK hR
  have hK0 : 0 < K := by linarith [hK.1]
  have hE : MeasurableSet {p : ℂ × HField | RTm K p ∈ vset} := (N49_1Fin.meas_RTm hK0) meas_vset
  have h0 : ∀ v ∈ H, ∀ᵐ g ∂N36_2Fin.J K, (v, g) ∈ {p : ℂ × HField | RTm K p ∈ vset} := fun v hv => by
    filter_upwards [vis_ae I.h353 hK hv, N60_2Fin.pathStep (N51_1Fin.diskLaw I.h353) K _ hK (N36_2Fin.bare_branching hK.1) v hv] with g a b
    show RTm K (v, g) ∈ vset
    rw [N49_1Fin.RTm_eq hv]
    exact (vset_iff b.1.gen).2 a
  filter_upwards [N50_2Fin.tgt_ae I hK hE h0 hR, N50_2Fin.rad_ae I K z L R hK hR, N50_2Fin.siteStep I K z L R hK hR] with h h1 h2 h3 i j hc
  have h4 : RTm K ((N50_2Fin.hst K z L R h i j).q, (N50_2Fin.hst K z L R h i j).g) ∈ vset := h1 i j hc
  rw [N49_1Fin.RTm_eq (h3 i j hc).q_mem] at h4
  exact (vset_iff (h2 i j hc).gen).1 h4

end IGBlueprint.Lib.N63_3Fin
