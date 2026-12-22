import IGBlueprint.Lib.N34_2_PathTests
import IGBlueprint.Lib.N34_2_KernelMarginal
import IGBlueprint.Lib.RMkStop
import IGBlueprint.Lib.N20_0RecordWord

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_2
open IGBlueprint.Lib.N21_1Pair (RadialCode encodeRadial decodeRadial measurable_encodeRadial decodeRadial_encode)

variable {p : Seed} {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]

/-- 34.2/10. -/
theorem KernelPaths (hp : p.good) (P : Measure Ω) (d : InwardSurvey p Ω Y) (hd : d.valid P)
    (ht : d.tests P) (j : ℕ) (L : Kernel (ℝ × Y × CircleWord) DiskPair) [IsMarkovKernel L]
    (hL : Given (d.law P j) (d.Z j) (fun x => (d.tail j x,d.chart j x)) L) :
    ∀ᵐ z ∂(d.law P j).map (d.Z j), z.2.2.legal ∧
      (L z).map Prod.snd = gffLaw dWin (z.2.2.harmonic p.q (p.C+p.P)) ∧
      ∀ᵐ x ∂(L z), let r := x.1
        z.2.2 = CircleWord.reciprocal (r.W 0) (r.V 0 0) p.ρ ∧
        r.frozen z.2.2 ∧ r.life = ⊤ ∧
        separatorODE (Ici 0) (fun t : ℝ => r.W t.toNNReal) (fun t : ℝ => r.V 0 t.toNNReal) ∧
        LocallyBoundedVariationOn (fun t : ℝ => r.V 0 t.toNNReal) (Ici 0) := by
  have h09 := KernelMarginal hp P d hd ht j L hL
  have hfin : IsFiniteMeasure (d.law P j) := (SurveyProbability hp P d hd).2 j
  letI := upgradeStandardBorel DiskField
  haveI : Nonempty DiskField := ⟨0⟩
  haveI : Nonempty DiskPair := ⟨(default, 0)⟩
  obtain ⟨κ, hκ, hc, he⟩ := N1_1.map_pair_eq_compProd hL
  set cont : Set Radial := {r | Continuous r.W ∧ ∀ i, Continuous (r.V i)} with hcont
  have hcontm : MeasurableSet cont := by
    have h : Measurable (fun r : Radial =>
        (r.W,r.V,r.life,decide (Continuous r.W ∧ ∀ i, Continuous (r.V i)))) := comap_measurable _
    have h2 := h.snd.snd.snd (measurableSet_singleton true)
    have e : cont = (fun r : Radial => decide (Continuous r.W ∧ ∀ i, Continuous (r.V i))) ⁻¹' {true} := by
      ext r; simp [hcont]
    rw [e]; exact h2
  have hRm : Measurable (fun r : Radial => (r.W,r.V,r.life)) := by
    have h : Measurable (fun r : Radial =>
        (r.W,r.V,r.life,decide (Continuous r.W ∧ ∀ i, Continuous (r.V i)))) := comap_measurable _
    exact h.fst.prodMk (h.snd.fst.prodMk h.snd.snd.fst)
  set S : Set ((ℝ × Y × CircleWord) × DiskPair) :=
    {q | q.2.1 ∈ cont ∧ Tests (encodeRadial q.2.1) ∧ q.2.1.life = ⊤ ∧
      q.1.2.2 ∈ N20_0.reciprocalSet p.ρ ∧ q.1.2.2.w = q.2.1.W 0 ∧
      RMk.headV q.1.2.2 = q.2.1.V 0 0} with hS
  have hSm : MeasurableSet S := by
    have hr : Measurable (fun q : (ℝ × Y × CircleWord) × DiskPair => q.2.1) :=
      measurable_fst.comp measurable_snd
    have hw : Measurable (fun q : (ℝ × Y × CircleWord) × DiskPair => q.1.2.2) :=
      measurable_snd.comp (measurable_snd.comp measurable_fst)
    have h3 := hRm.comp hr
    refine (hr hcontm).inter (((measurable_encodeRadial.comp hr) measurableSet_tests).inter ?_)
    refine (measurableSet_eq_fun h3.snd.snd measurable_const).inter
      ((hw (N20_0.measurableSet_reciprocalSet p.ρ)).inter ?_)
    exact (measurableSet_eq_fun (RMk.measurable_cw.comp hw)
      ((measurable_pi_apply 0).comp h3.fst)).inter
      (measurableSet_eq_fun (RMk.measurable_headV.comp hw)
        ((measurable_pi_apply 0).comp ((measurable_pi_apply 0).comp h3.snd.fst)))
  have hpair : AEMeasurable (fun x => (d.Z j x, (d.tail j x, d.chart j x))) (d.law P j) :=
    hL.1.prodMk hL.2.1
  have hgood : ∀ᵐ x ∂d.law P j, (d.Z j x, (d.tail j x, d.chart j x)) ∈ S := by
    filter_upwards [ae_restrict_of_ae (s := d.active j) hd.2.1] with x hx
    have hc1 := hx.1
    set e := d.e x with he
    set s := d.s j x with hs
    set i := d.turn j x with hi
    have hw : Continuous e.w := continuousOn_univ.1 hc1.2.1.1
    have hv : Continuous e.v := continuousOn_univ.1 hc1.2.1.2.1
    have hW : (d.tail j x).W = fun t : ℝ≥0 => e.w (s+t) + i * fullTurn := rfl
    have hV : ∀ m, (d.tail j x).V m =
        fun t : ℝ≥0 => if m = 0 then e.v (s+t) + i * fullTurn else 0 := fun m => rfl
    have hV0 : (d.tail j x).V 0 = fun t : ℝ≥0 => e.v (s+t) + i * fullTurn := by
      rw [hV]; funext t; exact if_pos rfl
    have hsh : Continuous (fun t : ℝ≥0 => s + (t:ℝ)) := continuous_const.add NNReal.continuous_coe
    have hcx : (d.tail j x) ∈ cont := by
      refine ⟨?_, fun m => ?_⟩
      · rw [hW]; exact (hw.comp hsh).add continuous_const
      · rw [hV]
        by_cases hm : m = 0
        · simp only [if_pos hm]; exact (hv.comp hsh).add continuous_const
        · simp only [if_neg hm]; exact continuous_const
    have hdec : decodeRadial (encodeRadial (d.tail j x)) = d.tail j x := decodeRadial_encode hcx
    have hvC : ∀ u : ℝ, 0 ≤ u → vC (encodeRadial (d.tail j x)) u = e.v (s+u) + i * fullTurn := by
      intro u hu
      unfold vC
      rw [hdec, hV0]
      simp only [Real.coe_toNNReal u hu]
    have hgap : ∀ u : ℝ, 0 ≤ u → gapC (encodeRadial (d.tail j x)) u = e.w (s+u) - e.v (s+u) := by
      intro u hu
      unfold gapC
      rw [hdec, hV0, hW]
      simp only [Real.coe_toNNReal u hu]
      ring
    have hode := hc1.2.1.2.2
    refine ⟨hcx, ⟨fun q hq => ?_, fun a b ha hab hm => ?_, fun n => ?_, fun m hm q hq => ?_⟩, rfl,
      ⟨rfl, ⟨_, rfl, rfl⟩⟩, ?_, ?_⟩
    · rw [hgap q hq]; exact (hode _ (mem_univ _)).1
    · obtain ⟨m, hm⟩ := hm
      have hab' : (a:ℝ) < b := by exact_mod_cast hab
      have hm0 : (0:ℝ) < 1/((m:ℝ)+1) := by positivity
      have hall : ∀ u ∈ Icc (a:ℝ) b, e.w (s+u) - e.v (s+u) ∈ margin m := by
        intro u hu
        refine mem_of_rat (f := fun u => e.w (s+u) - e.v (s+u)) (C := margin m) ?_ isClosed_Icc hab'
          (fun q h1 h2 => ?_) hu
        · exact (hw.comp (continuous_const_add s)).sub (hv.comp (continuous_const_add s))
        · have := hm q (by exact_mod_cast h1.le) (by exact_mod_cast h2.le)
          rwa [hgap q (ha.trans h1.le)] at this
      have hderiv : ∀ u ∈ Icc (a:ℝ) b,
          HasDerivAt (fun u => e.v (s+u)) (-Real.cot ((e.w (s+u) - e.v (s+u))/2)) u := by
        intro u hu
        have h1 := hall u hu
        have h2 := (hode (s+u) (mem_univ _)).2 ⟨hm0.trans_le h1.1, by linarith [h1.2]⟩
        exact (hasDerivWithinAt_univ.1 h2).comp_const_add s u
      have hfc : ContinuousOn (fun u => -Real.cot ((e.w (s+u) - e.v (s+u))/2)) (Icc (a:ℝ) b) := by
        simp only [Real.cot_eq_cos_div_sin]
        have h1 : Continuous (fun u => (e.w (s+u) - e.v (s+u))/2) :=
          ((hw.comp (continuous_const_add s)).sub (hv.comp (continuous_const_add s))).div_const 2
        refine ((Real.continuous_cos.comp h1).continuousOn.div
          (Real.continuous_sin.comp h1).continuousOn fun u hu => ?_).neg
        have h2 := hall u hu
        have h3 : fullTurn = 2 * π := rfl
        refine (Real.sin_pos_of_pos_of_lt_pi ?_ ?_).ne'
        · change 0 < (e.w (s+u) - e.v (s+u))/2
          linarith [h2.1]
        · change (e.w (s+u) - e.v (s+u))/2 < π
          linarith [h2.2]
      have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u hu => hderiv u (by rwa [uIcc_of_le hab'.le] at hu))
        (hfc.intervalIntegrable_of_Icc hab'.le)
      rw [intervalIntegral.integral_of_le hab'.le] at hint
      have hb0 : (0:ℝ) ≤ b := ha.trans hab'.le
      rw [hvC b hb0, hvC a ha]
      have e2 : (∫ u in Ioc (a:ℝ) b, -Real.cot (gapC (encodeRadial (d.tail j x)) u / 2)) =
          ∫ u in Ioc (a:ℝ) b, -Real.cot ((e.w (s+u) - e.v (s+u))/2) :=
        setIntegral_congr_fun measurableSet_Ioc fun u hu => by
          rw [hgap u (ha.trans hu.1.le)]
      rw [e2, hint]
      ring
    · have hbv : BoundedVariationOn e.v (Icc s (s+n)) := by
        have h := hc1.2.2.1 s (s+n) (mem_univ _) (mem_univ _)
        rwa [univ_inter] at h
      obtain ⟨M, hM⟩ := ENNReal.exists_nat_gt hbv
      refine ⟨M, fun N => le_trans ?_ hM.le⟩
      have h1 : dyVar (vC (encodeRadial (d.tail j x))) n N =
          dyVar (fun u => e.v (s+u)) n N := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hvC _ (by positivity), hvC _ (by positivity), edist_add_right]
      rw [h1]
      refine (dyVar_le_eVariationOn _ n N).trans ?_
      refine eVariationOn.comp_le_of_monotoneOn e.v (fun u : ℝ => s + u) ?_ ?_
      · exact fun a _ b _ h => add_le_add_right h s
      · intro u hu
        exact ⟨le_add_of_nonneg_right hu.1, by linarith [hu.2]⟩
    · rw [hdec, hV]
      exact if_neg (by omega)
    · show e.w s + i * fullTurn = (d.tail j x).W 0
      rw [hW]; simp
    · show e.v s + i * fullTurn = (d.tail j x).V 0 0
      rw [hV0]; simp
  have hmap : ∀ᵐ q ∂(d.law P j).map (fun x => (d.Z j x, (d.tail j x, d.chart j x))), q ∈ S :=
    (ae_map_iff hpair hSm).2 hgood
  rw [he] at hmap
  have hsec := Measure.ae_ae_of_ae_compProd hmap
  filter_upwards [h09, hc, hsec] with z h1 h2 h3
  refine ⟨h1.1, h1.2, ?_⟩
  rw [h2] at h3
  filter_upwards [h3] with x hx
  obtain ⟨hcx, htests, hlife, hrec, hw0, hv0⟩ := hx
  intro r
  have hdec : decodeRadial (encodeRadial r) = r := decodeRadial_encode hcx
  have hword : z.2.2 = CircleWord.reciprocal (r.W 0) (r.V 0 0) p.ρ := by
    have h := N20_0.eq_reciprocal_of_mem hrec
    rwa [hw0, hv0] at h
  refine ⟨hword, ⟨hcx.1, hcx.2, fun m hm => ?_, fun t ht => ?_⟩, hlife, ?_, ?_⟩
  · rw [hword] at hm
    have hm1 : 1 ≤ m := hm
    refine Continuous.ext_on (dense_iff_closure_eq.2 ?_) (hcx.2 m) continuous_const
      (s := (fun q : ℚ => ((q:ℝ)).toNNReal) '' {q | (0:ℝ) ≤ q}) ?_
    · refine eq_univ_of_forall fun t => ?_
      have h1 : ∀ u : ℝ, u ∈ Icc (0:ℝ) (t+1) → u.toNNReal ∈
          closure ((fun q : ℚ => ((q:ℝ)).toNNReal) '' {q | (0:ℝ) ≤ q}) := by
        intro u hu
        have h2 : Ioo (0:ℝ) (t+1) ∩ range ((↑) : ℚ → ℝ) ⊆
            Real.toNNReal ⁻¹' closure ((fun q : ℚ => ((q:ℝ)).toNNReal) '' {q | (0:ℝ) ≤ q}) := by
          rintro y ⟨hy, q, rfl⟩
          exact subset_closure ⟨q, hy.1.le, rfl⟩
        have h3 : Ioo (0:ℝ) (t+1) ⊆ closure (Ioo (0:ℝ) (t+1) ∩ range ((↑) : ℚ → ℝ)) :=
          Rat.denseRange_cast.open_subset_closure_inter isOpen_Ioo
        have h4 := closure_minimal (h3.trans (closure_minimal h2
          (isClosed_closure.preimage continuous_real_toNNReal)))
          (isClosed_closure.preimage continuous_real_toNNReal)
        have h5 : (0:ℝ) ≠ (t:ℝ)+1 := by positivity
        rw [closure_Ioo h5] at h4
        exact h4 hu
      have := h1 t ⟨t.2, by linarith⟩
      rwa [Real.toNNReal_coe] at this
    · rintro _ ⟨q, hq, rfl⟩
      have h := htests.rest m hm1 q hq
      rwa [hdec] at h
  · rw [hlife] at ht
    exact absurd ht (not_le.2 ENNReal.coe_lt_top)
  · have h := separatorODE_of_tests htests
    simp only [hdec] at h
    have e : vC (encodeRadial r) = fun t : ℝ => r.V 0 t.toNNReal := by
      funext t; unfold vC; rw [hdec]
    have e2 : decodeRadial (encodeRadial x.1) = r := hdec
    try rw [e2] at h
    rwa [e] at h
  · have h := boundedVariation_of_tests htests
    have e : vC (encodeRadial r) = fun t : ℝ => r.V 0 t.toNNReal := by
      funext t; unfold vC; rw [hdec]
    have e2 : decodeRadial (encodeRadial x.1) = r := hdec
    try rw [e2] at h
    rwa [e] at h

end IGBlueprint.Lib.N34_2
