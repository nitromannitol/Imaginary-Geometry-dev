import IGBlueprint.Lib.N28_1_InteriorHistory
import IGBlueprint.Lib.N28_1AntipodalSlit
import IGBlueprint.Lib.N20_1ArcEvent

/-! Q011 A. Select one deterministic initial cut for which the entire
positive-time prefix remains inside the original disk, the tip is
interior and the force gap is separated. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N28_1StartInterior

open N20_1 N28_1InteriorHistory

theorem exists_pos_initial_history {q ρ μ w : ℝ} (hq : flowing q) (hρ : -2<ρ) :
    ∃ s : ℝ≥0,0 < s ∧ 0<OneRadial q ρ μ w Real.pi
      {r | r.past s∈interiorHistory s ∧ r.oneGap s∈Ioo 0 (2*Real.pi)} := by
  let P := OneRadial q ρ μ w Real.pi
  have hx : Real.pi∈Icc (0:ℝ) (2*Real.pi) := ⟨Real.pi_pos.le,by linarith [Real.pi_pos]⟩
  haveI : IsProbabilityMeasure P := N20_1G.prob hρ hx
  let s (n : ℕ) : ℝ≥0 := 1/((n:ℝ≥0)+1)
  have hs (n : ℕ) : 0 < s n := div_pos one_pos (by positivity)
  let E (n : ℕ) := {r : Radial | r.past (s n)∈interiorHistory (s n) ∧
    r.oneGap (s n)∈Ioo 0 (2*Real.pi)}
  have hall : ∀ᵐ r∂P,r∈⋃ n : ℕ,E n := by
    filter_upwards [N28_1AntipodalSlit.ae_antipodal_slit (μ:=μ) (w:=w) hq hρ,
      N28_1AntipodalSlit.ae_antipodal_gap_zero (μ:=μ) (w:=w) hq.1 hρ,
      N20_1G.good (μ:=μ) (w:=w) hq.1 hρ hx,
      ae_force_regularity (μ:=μ) (w:=w) hq.1 hρ hx] with r ⟨ε,hε,hI,hD⟩ h0 hgood hforce
    have hG : Continuous r.oneGap := hforce.2.1
    have hnear : r.oneGap ⁻¹' Ioo 0 (2*Real.pi)∈𝓝 (0:ℝ≥0) :=
      (hG.continuousAt (x:=0)) (Ioo_mem_nhds (by rw [h0];exact Real.pi_pos)
        (by rw [h0];linarith [Real.pi_pos]))
    obtain ⟨δ,hδ,hδball⟩ := Metric.mem_nhds_iff.1 hnear
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt (lt_min hδ (show (0:ℝ)<ε by exact_mod_cast hε))
    have hsn : (s n:ℝ) < min δ (ε:ℝ) := by simpa [s,one_div] using hn
    have hse : s n≤ε := NNReal.coe_le_coe.1 (hsn.le.trans (min_le_right _ _))
    have hsg : r.oneGap (s n)∈Ioo 0 (2*Real.pi) := hδball (by
      rw [mem_ball,NNReal.dist_eq,NNReal.coe_zero,sub_zero,abs_of_nonneg (s n).coe_nonneg]
      exact hsn.trans_le (min_le_left _ _))
    have hc : Continuous r.tip := continuousOn_univ.1 (by simpa [hgood.1] using hgood.2.1.1)
    have hgen (t : ℝ≥0) := hgood.2.1.2 t (by rw [hgood.1];exact ENNReal.coe_lt_top)
    refine mem_iUnion.2 ⟨n, (interiorHistory_iff (hs n) hgood.2.2.1 hc (fun t _=>hgen t)).2
      (hD.mono_left (Ioc_subset_Ioc_right hse)),hsg⟩
  obtain ⟨n,hpos⟩ : ∃ n,0<P (E n) := by
    by_contra! h
    have hz : P (⋃ n : ℕ,E n)=0 := measure_iUnion_null_iff.2 fun n=>le_antisymm (h n) bot_le
    have hfalse : ∀ᵐ _r∂P,False := by
      filter_upwards [hall,measure_eq_zero_iff_ae_notMem.1 hz] with r hr hr'
      exact hr' hr
    have hzero : P univ=0 := by simpa using ae_iff.1 hfalse
    exact one_ne_zero (measure_univ.symm.trans hzero)
  exact ⟨s n,hs n,hpos⟩

theorem exists_pos_startEvent_interior {q ρ μ w : ℝ} (hq : flowing q) (hρ : -2 < ρ) :
    ∃ s : ℝ≥0, 0 < s ∧ ∃ δ ∈ Ioo 0 π, ∃ c < 1,
      0 < OneRadial q ρ μ w Real.pi ((fun r => r.past s) ⁻¹' (startEvent s δ c ∩ interiorHistory s)) := by
  let P := OneRadial q ρ μ w Real.pi
  have hx : Real.pi∈Icc (0:ℝ) (2*Real.pi) := ⟨Real.pi_pos.le,by linarith [Real.pi_pos]⟩
  obtain ⟨s, hs, hp⟩ := exists_pos_initial_history (μ := μ) (w := w) hq hρ
  let E : Set Radial := {r | r.past s∈interiorHistory s ∧ r.oneGap s ∈ Ioo 0 (2 * π)}
  let δ (n : ℕ) : ℝ := 1 / ((n : ℝ) + 2)
  let F (n m : ℕ) : Set Radial := (fun r => r.past s) ⁻¹' (startEvent s (δ n) (1 - δ m) ∩ interiorHistory s)
  have hδpos (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  have hsmall {a : ℝ} (ha : 0 < a) : ∃ n, δ n < a := by
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / a)
    refine ⟨n, (div_lt_iff₀ (by positivity : 0 < (n : ℝ) + 2)).2 ?_⟩
    have h := (div_lt_iff₀ ha).1 hn
    nlinarith
  have hae : ∀ᵐ r ∂P, r ∈ E → r ∈ ⋃ n : ℕ, ⋃ m : ℕ, F n m := by
    filter_upwards [N20_1G.good hq.1 (μ := μ) (w := w) hρ hx] with r hr hE
    have hgen := hr.2.1.2 s (by rw [hr.1]; exact ENNReal.coe_lt_top)
    have hW := hr.2.2.1
    have hcTip : Continuous r.tip := continuousOn_univ.1 (by simpa [hr.1] using hr.2.1.1)
    have htip := (interiorHistory_iff hs hW hcTip (fun v _ => hr.2.1.2 v
      (by rw [hr.1];exact ENNReal.coe_lt_top))).1 hE.1 ⟨hs,le_rfl⟩
    have hv : cis (r.W s) ∈ closure D := RadSew.mem_closure_D_cis _
    let a := (1 + ‖r.tip s‖) / 2
    have ht : ‖r.tip s‖ < a := by dsimp [a]; linarith [mem_ball_zero_iff.1 htip]
    have ha : a < 1 := by dsimp [a]; linarith [mem_ball_zero_iff.1 htip]
    have hcont := (hgen.1.continuousWithinAt hv).norm
    have hmem : {v | ‖r.inv s v‖ < a} ∈ 𝓝[closure D] (cis (r.W s)) :=
      hcont (Iio_mem_nhds ht)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 hmem
    obtain ⟨n, hn⟩ := hsmall (lt_min hε (lt_min hE.2.1 (sub_pos.2 hE.2.2)))
    obtain ⟨m, hm⟩ := hsmall (sub_pos.2 ha)
    refine mem_iUnion.2 ⟨n, mem_iUnion.2 ⟨m, ?_⟩⟩
    change r.past s ∈ startEvent s (δ n) (1 - δ m) ∩ interiorHistory s
    refine ⟨?_,hE.1⟩
    have hg₁ : δ n < r.oneGap s := hn.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hg₂ : δ n < 2 * π - r.oneGap s :=
      hn.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    refine ⟨?_, fun z hz hdist => ?_⟩
    · simpa only [Radial.past, min_self, Radial.oneGap] using
        (show r.oneGap s ∈ Icc (δ n) (2 * π - δ n) from ⟨hg₁.le, by linarith⟩)
    · rw [inv_eq_past hW s hz.2]
      have hzdist : ‖z - cis (r.W s)‖ < δ n := by simpa [Radial.past] using hdist
      have hnε : δ n < ε := hn.trans_le (min_le_left _ _)
      have hb : ‖r.inv s z‖ < a := hball ⟨by simpa [dist_eq_norm] using hzdist.trans hnε,
        subset_closure hz.2⟩
      linarith
  obtain ⟨n, m, hpos⟩ : ∃ n m, 0 < P (F n m) := by
    by_contra! hn
    have hnull : P (⋃ n : ℕ, ⋃ m : ℕ, F n m) = 0 :=
      measure_iUnion_null_iff.2 fun n => measure_iUnion_null_iff.2 fun m =>
        le_antisymm (hn n m) bot_le
    have hz : P E = 0 := measure_eq_zero_iff_ae_notMem.2 (by
      filter_upwards [hae, measure_eq_zero_iff_ae_notMem.1 hnull] with r hr hn'
      exact fun h => hn' (hr h))
    exact (ne_of_gt hp) hz
  refine ⟨s, hs, δ n, ⟨hδpos n, ?_⟩, 1 - δ m, by linarith [hδpos m], hpos⟩
  have hn : (0 : ℝ) ≤ n := by positivity
  exact ((div_le_iff₀ (by positivity : 0 < (n : ℝ) + 2)).2
    (show 1 ≤ 1 * ((n : ℝ) + 2) by linarith)).trans_lt (by linarith [Real.pi_gt_three])


end IGBlueprint.Lib.N28_1StartInterior

#print axioms IGBlueprint.Lib.N28_1StartInterior.exists_pos_initial_history
#print axioms IGBlueprint.Lib.N28_1StartInterior.exists_pos_startEvent_interior
