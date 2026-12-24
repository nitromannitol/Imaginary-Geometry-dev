import IGBlueprint.Lib.N76_4BridgeLimit

/-! Node 76.4: the bridge of the bead process ending at `(ℓ,ℓ)` exists. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Preorder
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N76_4Poisson

variable {γ : ℝ} {P : Measure BeadSequence} [IsProbabilityMeasure P]
  {N : Measure (Fld quantumStrip)} {q : ℝ → ℝ × ℝ → ℝ} {T : ℝ} {tgt : ℝ × ℝ} {Z : ℝ}

/-- The bridge of a wedge with densities exists. -/
theorem Wedge.bridge (hw : Wedge γ P N q) (hT : 0 < T) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hinj : ∀ᵐ D ∂P, Function.Injective fun n => (D n).1) :
    ∃ R, bridgeBeads γ T ℓ P q R := by
  set tgt : ℝ × ℝ := (ℓ, ℓ) with htgtdef
  have htgt : tgt ∈ quadrant := ⟨hℓ, hℓ⟩
  set Z := q T tgt with hZ
  have hZ0 : 0 < Z := hw.dens.2.2.2 T ℓ ℓ hT hℓ hℓ
  haveI : ∀ n, IsMarkovKernel (stepKernel γ P q T tgt n) := fun n => hw.markov hT tgt n
  haveI := hw.start_prob hT tgt
  haveI : IsProbabilityMeasure (chain γ P q T tgt) := by
    unfold chain
    infer_instance
  have hfin : ∀ᵐ x ∂chain γ P q T tgt, ∀ n σ, mass γ σ (comb T n x) ≠ ⊤ ∧
      (mass γ σ (comb T n x)).toReal < ℓ := by
    refine ae_all_iff.2 fun n => ?_
    set B : Set (Measure (ℝ × Fld quantumStrip)) :=
      {c | ∀ σ, mass γ σ c ≠ ⊤ ∧ (mass γ σ c).toReal < ℓ} with hB
    have hBm : MeasurableSet B := by
      have e : B = ⋂ σ, ({c | mass γ σ c = ⊤}ᶜ ∩ {c | (mass γ σ c).toReal < ℓ}) := by
        ext c
        simp [hB]
      haveI := countable_side
      rw [e]
      exact MeasurableSet.iInter fun σ =>
        ((measurable_mass γ σ) (measurableSet_singleton ⊤)).compl.inter
          (measurableSet_lt (measurable_mass γ σ).ennreal_toReal measurable_const)
    refine hw.ae_comb (B := B) hT hZ hZ0 htgt n hBm ?_
    filter_upwards [hw.ae_mass_Ioo (cut_succ_pos hT n)] with D hD h0 σ
    refine ⟨hD σ, ?_⟩
    have hb : 0 < T - cut T (n + 1) := sub_pos.2 (cut_lt hT _)
    set y := tgt - totals γ (part (Ioo 0 (cut T (n + 1))) D) with hy
    have h1 : 0 < y.1 ∧ 0 < y.2 := by
      refine ⟨lt_of_not_ge fun h => h0 ?_, lt_of_not_ge fun h => h0 ?_⟩
      · rw [rest, ← hy, hw.zero hb (Or.inl h), zero_div, ENNReal.ofReal_zero]
      · rw [rest, ← hy, hw.zero hb (Or.inr h), zero_div, ENNReal.ofReal_zero]
    rw [← side_totals]
    cases σ
    · exact sub_pos.1 h1.1
    · exact sub_pos.1 h1.2
  have hfull : ∀ σ, ∀ k : ℕ, ∀ᵐ x ∂chain γ P q T tgt,
      ∃ n, ℓ - 1 / ((k : ℝ) + 1) < side σ (totals γ (comb T n x)) := by
    intro σ k
    rw [ae_iff]
    have h := hw.tendsto_short hT hℓ hZ hZ0 σ (ε := 1 / ((k : ℝ) + 1)) (by positivity)
    refine le_antisymm (ge_of_tendsto' h fun n => measure_mono fun x hx => ?_) zero_le
    exact not_lt.1 (not_exists.1 hx n)
  have hmarks : ∀ᵐ x ∂chain γ P q T tgt, ∀ i, Function.Injective fun k => (x i k).1 := by
    have hS : MeasurableSet {D : BeadSequence | Function.Injective fun n => (D n).1} := by
      have e : {D : BeadSequence | Function.Injective fun n => (D n).1} =
          ⋂ a, ⋂ b, {D | (D a).1 = (D b).1 → a = b} := by
        ext D
        simp [Function.Injective]
      rw [e]
      refine MeasurableSet.iInter fun a => MeasurableSet.iInter fun b => ?_
      by_cases h : a = b
      · simp [h]
      · simp only [h, imp_false]
        exact (measurableSet_eq_fun (measurable_pi_apply a).fst (measurable_pi_apply b).fst).compl
    refine ae_all_iff.2 fun i => ?_
    cases i with
    | zero =>
      refine ae_of_ae_map (f := fun x : ℕ → BeadSequence => x 0)
        (p := fun D : BeadSequence => Function.Injective fun n => (D n).1)
        (measurable_pi_apply (X := fun _ : ℕ => BeadSequence) 0).aemeasurable ?_
      unfold chain
      rw [map_zero_trajMeasure]
      exact (withDensity_absolutelyContinuous _ _).ae_le hinj
    | succ n =>
      have hpair : Measurable fun x : ℕ → BeadSequence =>
          (frestrictLe (π := fun _ => BeadSequence) n x, x (n + 1)) :=
        (measurable_frestrictLe n).prodMk (measurable_pi_apply _)
      refine ae_of_ae_map (p := fun z : (Π _ : Finset.Iic n, BeadSequence) × BeadSequence =>
        Function.Injective fun k => (z.2 k).1) hpair.aemeasurable ?_
      unfold chain
      rw [← Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure]
      refine Measure.ae_compProd_of_ae_ae (measurable_snd hS) (ae_of_all _ fun p => ?_)
      rw [hw.stepKernel_apply hT]
      exact (withDensity_absolutelyContinuous _ _).ae_le hinj
  refine ⟨(chain γ P q T tgt).map (glue T),
    ⟨by rw [Measure.map_apply (measurable_glue T) MeasurableSet.univ, preimage_univ,
      measure_univ]⟩, ?_, ?_⟩
  · have hG : MeasurableSet {D : BeadSequence |
        (∀ σ, sideMass γ D σ (Ioo 0 T) = ENNReal.ofReal ℓ) ∧
          InjOn (fun n => (D n).1) {n | (D n).1 ∈ Ioo 0 T}} := by
      have e : {D : BeadSequence | (∀ σ, sideMass γ D σ (Ioo 0 T) = ENNReal.ofReal ℓ) ∧
          InjOn (fun n => (D n).1) {n | (D n).1 ∈ Ioo 0 T}} =
            (⋂ σ, {D | mass γ σ (part (Ioo 0 T) D) = ENNReal.ofReal ℓ}) ∩
              ⋂ a, ⋂ b, {D | (D a).1 ∈ Ioo 0 T → (D b).1 ∈ Ioo 0 T →
                (D a).1 = (D b).1 → a = b} := by
        ext D
        simp only [mem_setOf_eq, mem_inter_iff, mem_iInter, mass_part γ _ D measurableSet_Ioo]
        exact and_congr_right fun _ => ⟨fun h a b ha hb => h ha hb,
          fun h a ha b hb => h a b ha hb⟩
      haveI := countable_side
      rw [e]
      refine (MeasurableSet.iInter fun σ => ((measurable_mass γ σ).comp
        (measurable_part measurableSet_Ioo)) (measurableSet_singleton _)).inter
        (MeasurableSet.iInter fun a => MeasurableSet.iInter fun b => ?_)
      have hm : ∀ a : ℕ, MeasurableSet {D : BeadSequence | (D a).1 ∈ Ioo 0 T} := fun a =>
        (measurable_pi_apply a).fst measurableSet_Ioo
      by_cases h : a = b
      · simp [h]
      · simp only [h, imp_false]
        exact (hm a).himp ((hm b).himp
          (measurableSet_eq_fun (measurable_pi_apply a).fst (measurable_pi_apply b).fst).compl)
    refine (ae_map_iff (measurable_glue T).aemeasurable hG).2 ?_
    have hfull' : ∀ᵐ x ∂chain γ P q T tgt, ∀ σ, ∀ k : ℕ,
        ∃ n, ℓ - 1 / ((k : ℝ) + 1) < side σ (totals γ (comb T n x)) := by
      haveI := countable_side
      exact ae_all_iff.2 fun σ => ae_all_iff.2 (hfull σ)
    filter_upwards [hfin, hfull', hmarks] with x h1 h2 h3
    constructor
    · intro σ
      have hU : ⋃ n, Ioo 0 (cut T (n + 1)) = Ioo 0 T := by
        refine Subset.antisymm (iUnion_subset fun n => Ioo_subset_Ioo_right (cut_lt hT _).le)
          fun u hu => ?_
        obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos (sub_pos.2 hu.2) hT)
          (show (1 / 2 : ℝ) < 1 by norm_num)
        refine mem_iUnion.2 ⟨n, hu.1, ?_⟩
        have h4 : T / 2 ^ (n + 1) ≤ T * (1 / 2) ^ n := by
          rw [one_div, inv_pow, ← div_eq_mul_inv]
          exact div_le_div_of_nonneg_left hT.le (by positivity)
            (pow_le_pow_right₀ one_le_two (Nat.le_succ n))
        rw [lt_div_iff₀ hT, mul_comm] at hn
        unfold cut
        linarith
      have hmono : Monotone fun n => Ioo (0 : ℝ) (cut T (n + 1)) := fun a b hab =>
        Ioo_subset_Ioo_right ((cut_strictMono hT).monotone (Nat.succ_le_succ hab))
      have h5 : sideMass γ (glue T x) σ (Ioo 0 T) = ⨆ n, mass γ σ (comb T n x) := by
        rw [← mass_part γ σ _ measurableSet_Ioo, ← lenMeasure_apply γ σ _ measurableSet_Ioo, ← hU,
          hmono.measure_iUnion]
        exact iSup_congr fun n => by
          rw [lenMeasure_apply γ σ _ measurableSet_Ioo, part_glue hT]
      rw [h5]
      refine le_antisymm (iSup_le fun n => ?_) ?_
      · rw [← ENNReal.ofReal_toReal (h1 n σ).1]
        exact ENNReal.ofReal_le_ofReal (h1 n σ).2.le
      · have h6 : Tendsto (fun k : ℕ => ENNReal.ofReal (ℓ - 1 / ((k : ℝ) + 1))) atTop
            (𝓝 (ENNReal.ofReal ℓ)) := by
          refine ENNReal.tendsto_ofReal ?_
          have := (tendsto_const_nhds (x := ℓ)).sub tendsto_one_div_add_atTop_nhds_zero_nat
          rwa [sub_zero] at this
        refine le_of_tendsto' h6 fun k => ?_
        obtain ⟨n, hn⟩ := h2 σ k
        rw [side_totals] at hn
        refine le_iSup_of_le n ?_
        rw [← ENNReal.ofReal_toReal (h1 n σ).1]
        exact ENNReal.ofReal_le_ofReal hn.le
    · have h4 : ∀ a, (glue T x a).1 ∈ Ioo 0 T →
          (x a.unpair.1 a.unpair.2).1 ∈ win T a.unpair.1 ∧
            (glue T x a).1 = (x a.unpair.1 a.unpair.2).1 := by
        intro a ha
        by_cases h : (x a.unpair.1 a.unpair.2).1 ∈ win T a.unpair.1
        · exact ⟨h, by rw [glue, if_pos h]⟩
        · rw [glue, if_neg h] at ha
          exact absurd ha.2 (not_lt.2 (le_add_of_nonneg_right zero_le_one))
      intro a ha b hb hab
      obtain ⟨ha1, ha2⟩ := h4 a ha
      obtain ⟨hb1, hb2⟩ := h4 b hb
      have hab' : (x a.unpair.1 a.unpair.2).1 = (x b.unpair.1 b.unpair.2).1 :=
        ha2.symm.trans (hab.trans hb2)
      have hi : a.unpair.1 = b.unpair.1 := win_index hT ha1 (hab' ▸ hb1)
      rw [← hi] at hab'
      have hk : a.unpair.2 = b.unpair.2 := h3 _ hab'
      have := congrArg₂ Nat.pair hi hk
      rwa [Nat.pair_unpair, Nat.pair_unpair] at this
  · intro t ht
    have htl : 0 < T - t := sub_pos.2 ht.2
    obtain ⟨n, hn⟩ : ∃ n, t < cut T (n + 1) := by
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos htl hT) (show (1 / 2 : ℝ) < 1 by norm_num)
      refine ⟨n, ?_⟩
      have h4 : T / 2 ^ (n + 1) ≤ T * (1 / 2) ^ n := by
        rw [one_div, inv_pow, ← div_eq_mul_inv]
        exact div_le_div_of_nonneg_left hT.le (by positivity)
          (pow_le_pow_right₀ one_le_two (Nat.le_succ n))
      rw [lt_div_iff₀ hT, mul_comm] at hn
      unfold cut
      linarith
    have hc : bridgeConfiguration t = part (Ioo 0 t) := funext (config_part t)
    have hw' : Measurable fun D : BeadSequence =>
        ENNReal.ofReal (q (T - t) (tgt - beadTotals γ D (Ioo 0 t)) / Z) :=
      (((hw.continuous htl).measurable.comp (measurable_const.sub
        (measurable_beadTotals γ measurableSet_Ioo))).div_const Z).ennreal_ofReal
    rw [hc]
    refine Measure.ext_of_lintegral _ fun F hF => ?_
    have hpm : Measurable (part (Ioo 0 t)) := measurable_part measurableSet_Ioo
    rw [lintegral_map hF hpm, lintegral_map (show Measurable fun D => F (part (Ioo 0 t) D) from
      hF.comp hpm) (measurable_glue T), lintegral_map hF hpm, weight,
      lintegral_withDensity_eq_lintegral_mul _ hw' (show Measurable fun D =>
        F (part (Ioo 0 t) D) from hF.comp hpm)]
    have h1 : ∀ x, part (Ioo 0 t) (glue T x) = (comb T n x).restrict (Ioo 0 t ×ˢ univ) := by
      intro x
      rw [← part_glue hT, part, part, Measure.restrict_restrict
        (measurableSet_Ioo.prod MeasurableSet.univ), inter_eq_self_of_subset_left
        (prod_mono (Ioo_subset_Ioo_right hn.le) Subset.rfl)]
    simp only [h1]
    rw [hw.lintegral_marginal hT hZ hZ0 htgt n ht.1 hn hF]
    refine lintegral_congr fun D => ?_
    rw [Pi.mul_apply, rest, totals_part γ D measurableSet_Ioo]

/-- The piece of node 76.4: the bridge ending at `(ℓ,ℓ)` exists. -/
theorem bridge_exists (γ W T ℓ : ℝ) (hT : 0 < T) (hℓ : 0 < ℓ)
    (P : Measure BeadSequence) (q : ℝ → ℝ × ℝ → ℝ) (hdisk : DiskReadings γ W)
    (hP : quantumWedge γ W P) (hq : hasBeadDensities γ P q) :
    ∃ R, bridgeBeads γ T ℓ P q R := by
  haveI := hP.1
  obtain ⟨N, hN, hc⟩ := poisson_of_wedge γ W P hP
  have hw : Wedge γ P N q := ⟨hP.1, (hdisk.2.2.2 N hN).1, hc, hq⟩
  obtain ⟨_, _, hmarks, _⟩ := hP.2
  exact hw.bridge hT hℓ (hmarks.mono fun D h => h.1)

end IGBlueprint.Lib.N76_4Poisson
