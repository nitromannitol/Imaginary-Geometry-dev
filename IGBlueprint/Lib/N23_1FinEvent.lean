import IGBlueprint.Lib.N20_1T
import Mathlib.Topology.UniformSpace.HeineCantor

/-! A measurable driver event which says exactly that the logarithmic lift
of the radial tip never returns. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped NNReal Real

namespace IGBlueprint.Lib.N23_1Fin
open IGBlueprint

/-- Total logarithmic increment along a path, as a limit of finite sums of
principal logarithms of successive ratios. -/
def logIncr (f : ℝ≥0 → ℂ) (t : ℝ≥0) : ℂ :=
  limUnder atTop fun k : ℕ => ∑ i ∈ Finset.range k,
    Complex.log (f (t*((i+1 : ℕ) : ℝ≥0)/k)/f (t*(i : ℝ≥0)/k))

/-- For a path with a continuous logarithm it is the increment of that
logarithm. -/
theorem logIncr_eq {L : ℝ≥0 → ℂ} (hL : Continuous L) {f : ℝ≥0 → ℂ} (hf : ∀ t, Complex.exp (L t) = f t)
    (t : ℝ≥0) : logIncr f t = L t-L 0 := by
  have huc := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).uniformContinuousOn_of_continuous hL.continuousOn
  obtain ⟨δ,hδ,hδc⟩ := Metric.uniformContinuousOn_iff.1 huc 1 one_pos
  apply Tendsto.limUnder_eq
  apply tendsto_const_nhds.congr'
  obtain ⟨N,hN⟩ := exists_nat_gt ((t : ℝ)/δ)
  filter_upwards [eventually_ge_atTop (N+1)] with k hk
  have hk0 : 0 < k := by omega
  have hk0' : (0 : ℝ) < k := by exact_mod_cast hk0
  have hkn : (k : ℝ≥0) ≠ 0 := by exact_mod_cast hk0.ne'
  have htk : (t : ℝ)/k < δ := by
    rw [div_lt_iff₀ hk0']
    have h1 := (div_lt_iff₀ hδ).1 hN
    have h2 : (N : ℝ) ≤ k := by exact_mod_cast (by omega : N ≤ k)
    nlinarith
  let g : ℕ → ℂ := fun i => L (t*(i : ℝ≥0)/k)
  have hle (i : ℕ) (hi : i ≤ k) : t*(i : ℝ≥0)/k ∈ Icc 0 t := by
    refine ⟨bot_le,?_⟩
    rw [div_le_iff₀ (pos_iff_ne_zero.2 hkn)]
    exact mul_le_mul_right (by exact_mod_cast hi) t
  have hterm (i : ℕ) (hi : i ∈ Finset.range k) :
      Complex.log (f (t*((i+1 : ℕ) : ℝ≥0)/k)/f (t*(i : ℝ≥0)/k)) = g (i+1)-g i := by
    have hik := Finset.mem_range.1 hi
    rw [←hf,←hf,←Complex.exp_sub]
    have hd := hδc _ (hle (i+1) hik) _ (hle i hik.le) (by
      rw [NNReal.dist_eq]
      push_cast
      rw [show (t : ℝ)*((i : ℝ)+1)/k-t*i/k = t/k by ring,abs_of_nonneg (by positivity)]
      exact htk)
    rw [dist_eq_norm] at hd
    obtain ⟨h1,h2⟩ := abs_lt.1 ((Complex.abs_im_le_norm _).trans_lt hd)
    exact Complex.log_exp (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three])
  rw [Finset.sum_congr rfl hterm,Finset.sum_range_sub]
  change L t-L 0 = L (t*(k : ℝ≥0)/k)-L (t*((0 : ℕ) : ℝ≥0)/k)
  rw [mul_div_cancel_right₀ _ hkn]
  simp

/-- The measurable readout of the logarithmic increment from the driver. -/
def liftM (t : ℝ≥0) (g : Angle) : ℂ := logIncr (fun s => N20_1T.tipM s g) t

theorem measurable_liftM (t : ℝ≥0) : Measurable (liftM t) := by
  refine (StronglyMeasurable.limUnder (l := atTop) fun k : ℕ => Measurable.stronglyMeasurable ?_).measurable
  exact Finset.measurable_sum _ fun i _ => Complex.measurable_log.comp
    ((N20_1T.measurable_tipM _).div (N20_1T.measurable_tipM _))

/-- Separated rational time blocks have separated logarithmic increments. -/
def SimpleLiftEvent : Set Angle :=
  {g | ∀ b c d : ℚ, 0 < b → b < c → c < d → ∃ n : ℕ, ∀ s t : ℚ, (s : ℝ) ∈ Icc (0 : ℝ) b → (t : ℝ) ∈ Icc (c : ℝ) d →
    1/((n : ℝ)+1) ≤ ‖liftM (s : ℝ).toNNReal g-liftM (t : ℝ).toNNReal g‖}

theorem measurableSet_simpleLiftEvent : MeasurableSet SimpleLiftEvent := by
  have he : SimpleLiftEvent = ⋂ b : ℚ, ⋂ c : ℚ, ⋂ d : ℚ, ⋂ (_ : 0 < b), ⋂ (_ : b < c), ⋂ (_ : c < d),
      ⋃ n : ℕ, ⋂ s : ℚ, ⋂ t : ℚ, ⋂ (_ : (s : ℝ) ∈ Icc (0 : ℝ) b), ⋂ (_ : (t : ℝ) ∈ Icc (c : ℝ) d),
        {g : Angle | 1/((n : ℝ)+1) ≤ ‖liftM (s : ℝ).toNNReal g-liftM (t : ℝ).toNNReal g‖} := by
    ext g
    simp only [SimpleLiftEvent,mem_ofPred_eq,mem_iInter,mem_iUnion]
  rw [he]
  refine MeasurableSet.iInter fun b => MeasurableSet.iInter fun c => MeasurableSet.iInter fun d =>
    MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    MeasurableSet.iUnion fun n => MeasurableSet.iInter fun s => MeasurableSet.iInter fun t =>
    MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => ?_
  exact measurableSet_le measurable_const ((measurable_liftM _).sub (measurable_liftM _)).norm

variable {g : Angle} {L : ℝ≥0 → ℂ}

theorem liftM_eq (hW : Continuous g) (hgen : ∀ t, diskGenerated g t) (hL : Continuous L)
    (he : ∀ t, Complex.exp (L t) = radialTip g t) (t : ℝ≥0) : liftM t g = L t-L 0 :=
  logIncr_eq hL (fun s => by rw [he s,N20_1T.tipM_eq hW (hgen s)]) t

theorem mem_simpleLiftEvent (hW : Continuous g) (hgen : ∀ t, diskGenerated g t) (hL : Continuous L)
    (he : ∀ t, Complex.exp (L t) = radialTip g t) (hi : Function.Injective L) : g ∈ SimpleLiftEvent := by
  intro b c d hb hbc hcd
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hbc' : (b : ℝ) < c := by exact_mod_cast hbc
  have hcd' : (c : ℝ) < d := by exact_mod_cast hcd
  let F : ℝ × ℝ → ℝ := fun x => ‖L x.1.toNNReal-L x.2.toNNReal‖
  have hF : Continuous F := ((hL.comp (continuous_real_toNNReal.comp continuous_fst)).sub
    (hL.comp (continuous_real_toNNReal.comp continuous_snd))).norm
  obtain ⟨x,hx,hmin⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (0 : ℝ) b ×ˢ Icc (c : ℝ) d)).exists_isMinOn
    ⟨(0,c),⟨⟨le_rfl,hb'.le⟩,⟨le_rfl,hcd'.le⟩⟩⟩ hF.continuousOn
  have hpos : 0 < F x := by
    apply norm_pos_iff.2
    rw [sub_ne_zero]
    intro h
    have h2 := congrArg NNReal.toReal (hi h)
    rw [Real.coe_toNNReal _ hx.1.1,Real.coe_toNNReal _ (by linarith [hx.2.1])] at h2
    linarith [hx.1.2,hx.2.1]
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hpos
  refine ⟨n,fun s t hs ht => ?_⟩
  rw [liftM_eq hW hgen hL he,liftM_eq hW hgen hL he,sub_sub_sub_cancel_right]
  exact hn.le.trans (hmin (show ((s : ℝ),(t : ℝ)) ∈ Icc (0 : ℝ) b ×ˢ Icc (c : ℝ) d from ⟨hs,ht⟩))

theorem injective_of_mem (hW : Continuous g) (hgen : ∀ t, diskGenerated g t) (hL : Continuous L)
    (he : ∀ t, Complex.exp (L t) = radialTip g t) (hm : g ∈ SimpleLiftEvent) : Function.Injective L := by
  have key (s t : ℝ≥0) (hst : s < t) : L s ≠ L t := by
    intro h
    have hst' : (s : ℝ) < t := NNReal.coe_lt_coe.2 hst
    obtain ⟨b,hb1,hb2⟩ := exists_rat_btwn (show (s : ℝ) < ((s : ℝ)+t)/2 by linarith)
    obtain ⟨c,hc1,hc2⟩ := exists_rat_btwn (show ((s : ℝ)+t)/2 < t by linarith)
    obtain ⟨d,hd1,hd2⟩ := exists_rat_btwn (show (t : ℝ) < t+1 by linarith)
    obtain ⟨n,hn⟩ := hm b c d (by exact_mod_cast s.coe_nonneg.trans_lt hb1)
      (by exact_mod_cast hb2.trans hc1) (by exact_mod_cast hc2.trans hd1)
    have hpos : (0 : ℝ) < 1/((n : ℝ)+1)/2 := by positivity
    obtain ⟨δ,hδ,hδs⟩ := Metric.continuous_iff.1 hL s _ hpos
    obtain ⟨ε,hε,hεt⟩ := Metric.continuous_iff.1 hL t _ hpos
    obtain ⟨u,hu1,hu2⟩ := exists_rat_btwn (show (s : ℝ) < min (b : ℝ) (s+δ) from lt_min hb1 (by linarith))
    obtain ⟨v,hv1,hv2⟩ := exists_rat_btwn (show (t : ℝ) < min (d : ℝ) (t+ε) from lt_min hd1 (by linarith))
    have hu0 : (0 : ℝ) ≤ u := s.coe_nonneg.trans hu1.le
    have hv0 : (0 : ℝ) ≤ v := t.coe_nonneg.trans hv1.le
    have h1 := hn u v ⟨hu0,hu2.le.trans (min_le_left _ _)⟩ ⟨hc2.le.trans hv1.le,hv2.le.trans (min_le_left _ _)⟩
    rw [liftM_eq hW hgen hL he,liftM_eq hW hgen hL he,sub_sub_sub_cancel_right] at h1
    have h2 := hδs (u : ℝ).toNNReal (by
      rw [NNReal.dist_eq,Real.coe_toNNReal _ hu0,abs_of_pos (sub_pos.2 hu1)]
      linarith [min_le_right (b : ℝ) (s+δ)])
    have h3 := hεt (v : ℝ).toNNReal (by
      rw [NNReal.dist_eq,Real.coe_toNNReal _ hv0,abs_of_pos (sub_pos.2 hv1)]
      linarith [min_le_right (d : ℝ) (t+ε)])
    rw [dist_eq_norm] at h2 h3
    have h4 := norm_sub_le (L (u : ℝ).toNNReal-L s) (L (v : ℝ).toNNReal-L t)
    rw [show L (u : ℝ).toNNReal-L s-(L (v : ℝ).toNNReal-L t) = L (u : ℝ).toNNReal-L (v : ℝ).toNNReal by
      rw [h]; ring] at h4
    linarith
  intro s t h
  rcases lt_trichotomy s t with h1 | h1 | h1
  · exact (key s t h1 h).elim
  · exact h1
  · exact (key t s h1 h.symm).elim

end IGBlueprint.Lib.N23_1Fin
