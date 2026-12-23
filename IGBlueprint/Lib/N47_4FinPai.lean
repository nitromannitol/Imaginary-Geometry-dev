import IGBlueprint.Lib.N47_4FinKer

/-!
# Node 47.4: the field in the cells of a good candidate, given the two limiting walks

`exists_rec`: measurable versions of the event that a candidate is good and of its record. `pair_char`: under almost every conditional law given the two limiting
walks, the characters of the field on the events of the walks of a good candidate are those of the word of the candidate.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace IGBlueprint.Lib.N47_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin (gc)
open InteractingSLE.Sobolev (TestIdx testFam)

attribute [-instance] curveTopology
attribute [local instance] sideFin borel_pair

variable {K : ℝ} {w : Word} {u : ℂ} {Z : HField → BankPair} {B : Set Candidate} {d : Candidate}

/-- Measurable versions of the event that the candidate is good, and of its record. -/
structure RecOf (d : Candidate) (K : ℝ) (w : Word) (u : ℂ) (N : Set HField) (r : HField → Inf × BankPair) : Prop where
  mN : MeasurableSet N
  mr : Measurable r
  same : ∀ᵐ g ∂w.field K, (g ∈ N ↔ Good d K w u g) ∧ (g ∈ N → r g = rho d K w u g)

theorem exists_rec (S : Setup K w u Z B) (hd : d ∈ B) : ∃ N r, RecOf d K w u N r := by
  have h1 := null_pre (av_null S hd) (rho_aem S hd) (D := {x | x.2 ∈ Jo u (mk d)}) (measurable_snd (meas_Jo S.hu _))
  obtain ⟨N, hN, he⟩ := h1
  refine ⟨N, (rho_aem S hd).mk _, hN, (rho_aem S hd).measurable_mk, ?_⟩
  filter_upwards [he.mem_iff, (ae_restrict_iff'₀ (av_null S hd)).1 (rho_aem S hd).ae_eq_mk] with g a1 a2
  exact ⟨a1.symm, fun h => (a2 (a1.2 h).1).symm⟩

theorem vk_zero : Vk 0 = disc := by
  unfold Vk
  norm_num
  rfl

/-- The integral of half the difference. -/
theorem half_diff {ν : Measure HField} [IsFiniteMeasure ν] {M W : Set HField} (hM : MeasurableSet M) (hW : W ⊆ M) {f₁ f₂ : HField → ℂ} (h1 : Measurable f₁)
    (h2 : Measurable f₂) (hb : ∀ g, ‖f₁ g‖ ≤ 1) (hb' : ∀ᵐ g ∂ν, g ∈ M → ‖f₂ g‖ ≤ 1) :
    ∫ g in W, (1 / 2 : ℂ) * (f₁ g - f₂ g) ∂ν = (1 / 2 : ℂ) * (∫ g in W, f₁ g ∂ν - ∫ g in W, f₂ g ∂ν) := by
  have i1 : IntegrableOn f₁ W ν := (Integrable.of_bound h1.aestronglyMeasurable 1 (ae_of_all _ hb)).integrableOn
  have i2 : IntegrableOn f₂ M ν := Integrable.of_bound h2.aestronglyMeasurable 1 ((ae_restrict_iff' hM).2 hb')
  rw [integral_const_mul, integral_sub i1 (i2.mono_set hW)]

/-- **The characters of the field on the events of the walks of a good candidate, given the two limiting walks.** -/
theorem pair_char (hM : MeetStep) (h42 : Open42_2) (S : Setup K w u Z B) (hG : ∀ᵐ g ∂w.field K, Gut K w u (Z g) B g) (hd : d ∈ B)
    {N : Set HField} {r : HField → Inf × BankPair} (hr : RecOf d K w u N r) {κ : BankPair → Measure HField} (hκ : Given (w.field K) Z id κ) :
    ∀ᵐ z ∂(w.field K).map Z, ∀ i : TestIdx hWin,
      (AEStronglyMeasurable (fun g => (Sub u (tsupport (testFam i : ℂ → ℝ))).indicator (psi K w u (testFam i)) (r g).2) ((κ z).restrict N) ∧
        ∀ᵐ g ∂(κ z).restrict N, ‖(Sub u (tsupport (testFam i : ℂ → ℝ))).indicator (psi K w u (testFam i)) (r g).2‖ ≤ 1) ∧
      ∀ C : Set BankPair, MeasurableSet C → ∫ g in N ∩ (fun g => (r g).2) ⁻¹' (C ∩ Sub u (tsupport (testFam i : ℂ → ℝ))), cis (centeredOut (dual K) g (testFam i)) ∂κ z =
        ∫ g in N ∩ (fun g => (r g).2) ⁻¹' (C ∩ Sub u (tsupport (testFam i : ℂ → ℝ))), psi K w u (testFam i) (r g).2 ∂κ z := by
  classical
  have hK4 : 4 < K := by have := S.hK; linarith
  have i1 : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have i2 : Nonempty HField := ⟨0⟩
  have i3 : IsProbabilityMeasure (w.field K) := N7_1F.isProb_word K w
  refine ae_all_iff.2 fun i => ?_
  set φ : HTest := testFam i with eφ
  have hφc : IsCompact (tsupport (φ : ℂ → ℝ)) := φ.hasCompactSupport.isCompact
  set D := Sub u (tsupport (φ : ℂ → ℝ)) with eD
  have hD : MeasurableSet D := meas_Sub S.hu _
  obtain ⟨c, hc⟩ := exists_val hK4 S.hw S.hu (S.cmp.2.1 _ hd) (cnd_ae hM h42 S.hK S.hw S.hu (S.cmp.2.1 _ hd)) (S.dis _ hd) φ
  set y : HField → BankPair := fun g => (r g).2 with ey
  have hy : Measurable y := measurable_snd.comp hr.mr
  set f₁ : HField → ℂ := fun g => cis (centeredOut (dual K) g φ) with ef1
  have hf1 : Measurable f₁ := measurable_cis.comp ((LQGMetric.measurable_distOn_apply φ).comp (N56_9Fin.meas_out (dual K)))
  have hf2 : Measurable fun g => c (r g) := hc.meas.comp hr.mr
  -- the values on the event
  have hval : ∀ᵐ g ∂w.field K, g ∈ N → y g ∈ D → c (r g) = psi K w u φ (y g) ∧ ‖c (r g)‖ ≤ 1 := by
    filter_upwards [hG, hr.same, hc.val] with g G a1 a2 h1 h2
    have hg := a1.1.1 h1
    have hR := G.cnd d hd hg.1
    have e1 : y g = d.banks K w u g := congrArg Prod.snd (a1.2 h1)
    have hs := (hR.rnd.sub_iff hφc).1 (e1 ▸ h2)
    have hm : MeanOf K w u (d.banks K w u g) (mZ K w u (d.banks K w u g)) := Classical.epsilon_spec (exists_mean hR.rnd hR.good)
    have e2 := a2 hg.1 hs _ hm
    rw [← a1.2 h1] at e2
    refine ⟨by rw [e2, e1]; rfl, ?_⟩
    rw [e2, charG_norm]
    refine Real.exp_le_one_iff.2 ?_
    have := N42_1Fin.cov_nonneg (Ot_open hR.rnd) (Ot_H hR.rnd) φ
    linarith
  -- the difference
  set f : HField → ℂ := (N ∩ y ⁻¹' D).indicator fun g => (1 / 2 : ℂ) * (f₁ g - c (r g)) with ef
  have hND : MeasurableSet (N ∩ y ⁻¹' D) := hr.mN.inter (hy hD)
  have hfm : Measurable f := ((hf1.sub hf2).const_mul _).indicator hND
  have hfb : ∀ᵐ g ∂w.field K, ‖f g‖ ≤ 1 := by
    filter_upwards [hval] with g a
    by_cases h : g ∈ N ∩ y ⁻¹' D
    · rw [ef, indicator_of_mem h, norm_mul]
      have h1 := (a h.1 h.2).2
      have h2 : ‖f₁ g‖ = 1 := norm_cis _
      have h3 := norm_sub_le (f₁ g) (c (r g))
      have h4 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
      rw [h4]; linarith
    · rw [ef, indicator_of_notMem h, norm_zero]; exact zero_le_one
  -- the integrals over the events of the two walks
  obtain ⟨e, he⟩ := S.exists_enum
  obtain ⟨j, hj⟩ : d ∈ range e := he ▸ hd
  subst hj
  have T := sel_of hM h42 S hG he
  have hcore : ∀ C : Set BankPair, MeasurableSet C → ∀ᵐ z ∂(w.field K).map Z, ∫ g in y ⁻¹' C, f g ∂κ z = 0 := by
    intro C hC
    have h1 : ∀ᵐ z ∂(w.field K).map Z, ∫ g, (y ⁻¹' C).indicator f g ∂κ z = 0 := by
      refine ker_zero hκ (hfm.indicator (hy hC)) (hfb.mono fun g h => (norm_indicator_le_norm_self _ _).trans h) fun C' hC' => ?_
      set E : Set HField := rho (e j) K w u ⁻¹' {x | x.2 ∈ C} ∩ (Nk e K w u 0 j ∩ Z ⁻¹' C') with eE
      have hEL : Loc (w.field K) (centeredOut (dual K)) (w.outerSteps K).mean (Av (e j) K w) (rho (e j) K w u) (Oc u) E := by
        refine Loc.inter (T.loc j _ (measurable_snd hC)) fun v hv => ?_
        refine Kn.congr (Kn.inter (T.locN 0 j v hv) (T.locZ hC' hv)) ?_
        filter_upwards [T.inZ] with ω a
        exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, fun z hz => a 0 j h.2.1 (h.1.2 hz), h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2.2⟩⟩
      have hset : ∀ᵐ g ∂w.field K, g ∈ Saf (Av (e j) K w) (rho (e j) K w u) (Oc u) φ ∩ E ↔ g ∈ Z ⁻¹' C' ∩ (y ⁻¹' C ∩ (N ∩ y ⁻¹' D)) := by
        filter_upwards [hG, hr.same] with g G a1
        constructor
        · rintro ⟨⟨h1, h2⟩, h3, ⟨h4, h5⟩, h6⟩
          have hN := a1.1.2 h4
          have e1 : y g = (e j).banks K w u g := congrArg Prod.snd (a1.2 hN)
          refine ⟨h6, ?_, hN, ?_⟩
          · show y g ∈ C; rw [e1]; exact h3
          · show y g ∈ D; rw [e1]; exact ((G.cnd _ hd h1).rnd.sub_iff hφc).2 h2
        · rintro ⟨h6, h3, hN, h2⟩
          have hg := a1.1.1 hN
          have e1 : y g = (e j).banks K w u g := congrArg Prod.snd (a1.2 hN)
          have hR := (G.cnd _ hd hg.1).rnd
          refine ⟨⟨hg.1, (hR.sub_iff hφc).1 (e1 ▸ h2)⟩, ?_, ⟨hg, by rw [vk_zero]; exact hR.mem⟩, h6⟩
          show (e j).banks K w u g ∈ C; rw [← e1]; exact h3
      have hset' : (Saf (Av (e j) K w) (rho (e j) K w u) (Oc u) φ ∩ E : Set HField) =ᵐ[w.field K] (Z ⁻¹' C' ∩ (y ⁻¹' C ∩ (N ∩ y ⁻¹' D)) : Set HField) :=
        hset.mono fun g h => propext h
      have hEn : NullMeasurableSet E (w.field K) := by
        have h1 := (null_pre (av_null S hd) (rho_aem S hd) (measurable_snd hC)).inter ((T.nullN 0 j).inter (S.meas.nullMeasurableSet_preimage hC'))
        refine h1.congr (ae_of_all _ fun g => propext ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.1.1.1, h.1⟩, h.2⟩⟩)
      have hint := hc.int E hEL hEn
      have hsame : ∫ g in Saf (Av (e j) K w) (rho (e j) K w u) (Oc u) φ ∩ E, c (rho (e j) K w u g) ∂w.field K =
          ∫ g in Z ⁻¹' C' ∩ (y ⁻¹' C ∩ (N ∩ y ⁻¹' D)), c (r g) ∂w.field K := by
        rw [setIntegral_congr_set hset']
        have hWn : NullMeasurableSet (Z ⁻¹' C' ∩ (y ⁻¹' C ∩ (N ∩ y ⁻¹' D))) (w.field K) :=
          (S.meas.nullMeasurableSet_preimage hC').inter ((hy hC).inter hND).nullMeasurableSet
        refine integral_congr_ae ((ae_restrict_iff'₀ hWn).2 ?_)
        filter_upwards [hr.same] with g a1 h
        rw [a1.2 h.2.2.1]
      rw [setIntegral_congr_set hset', hsame] at hint
      rw [ef, indicator_indicator, setIntegral_indicator ((hy hC).inter hND), half_diff hND (fun g h => h.2.2) hf1 hf2 (fun g => (norm_cis _).le)
        (hval.mono fun g h h' => (h h'.1 h'.2).2), hint, sub_self, mul_zero]
    filter_upwards [h1] with z a
    rwa [integral_indicator (hy hC)] at a
  filter_upwards [hcore univ MeasurableSet.univ, ae_all_iff.2 fun q => hcore (Dq q) (meas_Dq q), N61_2Fin.ae_fib hκ hval, N61_2Fin.ae_fib hκ hfb,
    hκ.2.2.2.1] with z a1 a2 a3 a4 a5
  have h0 : ∀ᵐ g ∂(κ z).restrict N, D.indicator (psi K w u φ) (y g) = (y ⁻¹' D).indicator (fun g => c (r g)) g ∧ ‖D.indicator (psi K w u φ) (y g)‖ ≤ 1 := by
    refine (ae_restrict_iff' hr.mN).2 (a3.mono fun g a hN => ?_)
    by_cases h : y g ∈ D
    · rw [indicator_of_mem h, indicator_of_mem (show g ∈ y ⁻¹' D from h), ← (a hN h).1]
      exact ⟨rfl, (a hN h).2⟩
    · rw [indicator_of_notMem h, indicator_of_notMem (show g ∉ y ⁻¹' D from h), norm_zero]
      exact ⟨rfl, zero_le_one⟩
  refine ⟨⟨(hf2.indicator (hy hD)).aestronglyMeasurable.congr (h0.mono fun g h => h.1.symm), h0.mono fun g h => h.2⟩, fun C hC => ?_⟩
  have h1 := int_all hy (Integrable.of_bound hfm.aestronglyMeasurable 1 a4) (by rwa [preimage_univ, setIntegral_univ] at a1) a2 hC
  have hs : N ∩ y ⁻¹' (C ∩ D) = y ⁻¹' C ∩ (N ∩ y ⁻¹' D) := by
    ext g; exact ⟨fun h => ⟨h.2.1, h.1, h.2.2⟩, fun h => ⟨h.2.1, h.1, h.2.2⟩⟩
  rw [ef, setIntegral_indicator hND, half_diff hND (fun g h => h.2) hf1 hf2 (fun g => (norm_cis _).le) (a3.mono fun g h h' => (h h'.1 h'.2).2)] at h1
  have h2 := sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left (by norm_num))
  show ∫ g in N ∩ y ⁻¹' (C ∩ D), f₁ g ∂κ z = ∫ g in N ∩ y ⁻¹' (C ∩ D), psi K w u φ (y g) ∂κ z
  rw [hs, h2]
  refine integral_congr_ae ((ae_restrict_iff' ((hy hC).inter hND)).2 ?_)
  filter_upwards [a3] with g a h using (a h.2.1 h.2.2).1

/-- **The field in the cells of a good candidate, given the two limiting walks and the walks of the candidate.** -/
theorem pair_gau (hM : MeetStep) (h42 : Open42_2) (S : Setup K w u Z B) (hG : ∀ᵐ g ∂w.field K, Gut K w u (Z g) B g) (hd : d ∈ B)
    {N : Set HField} {r : HField → Inf × BankPair} (hr : RecOf d K w u N r) {κ : BankPair → Measure HField} (hκ : Given (w.field K) Z id κ) :
    ∀ᵐ z ∂(w.field K).map Z, ∀ κ' : BankPair → Measure HField, Given ((κ z).restrict N) (fun g => (r g).2) id κ' →
      ∀ᵐ y ∂((κ z).restrict N).map fun g => (r g).2, GauC K u y (mZ K w u y) (κ' y) := by
  have i1 : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have i2 : Nonempty HField := ⟨0⟩
  have i3 : IsProbabilityMeasure (w.field K) := N7_1F.isProb_word K w
  have h1 : ∀ᵐ g ∂w.field K, g ∈ N → (∃ X t, Rnd K u (r g).2 X t) ∧ (∀ C ∈ (r g).2.disks, ∃ R : RoundCell, R.valid K w u (r g).2 C) ∧
      MeanOf K w u (r g).2 (mZ K w u (r g).2) := by
    filter_upwards [hG, hr.same] with g G a1 hN
    have hR := G.cnd d hd (a1.1.1 hN).1
    rw [show (r g).2 = d.banks K w u g from congrArg Prod.snd (a1.2 hN)]
    exact ⟨⟨_, _, hR.rnd⟩, fun C hC => (hR.good C hC).imp fun R h => h.1, Classical.epsilon_spec (exists_mean hR.rnd hR.good)⟩
  filter_upwards [pair_char hM h42 S hG hd hr hκ, N61_2Fin.ae_fib hκ h1, hκ.2.2.2.1] with z a1 a2 a3 κ' hκ'
  have hy : AEMeasurable (fun g => (r g).2) ((κ z).restrict N) := (measurable_snd.comp hr.mr).aemeasurable
  have h2 := N47_2FinLaw.ae_map_of_ae' hy (p := fun y => (∃ X t, Rnd K u y X t) ∧ (∀ C ∈ y.disks, ∃ R : RoundCell, R.valid K w u y C) ∧
    MeanOf K w u y (mZ K w u y)) ((ae_restrict_iff' hr.mN).2 a2)
  have h3 : ∀ᵐ y ∂((κ z).restrict N).map fun g => (r g).2, ∀ i : TestIdx hWin, y ∈ Sub u (tsupport (testFam i : ℂ → ℝ)) →
      ∫ g, cis (centeredOut (dual K) g (testFam i)) ∂κ' y = psi K w u (testFam i) y := by
    refine ae_all_iff.2 fun i => ?_
    have hf1 : Measurable fun g : HField => cis (centeredOut (dual K) g (testFam i)) :=
      measurable_cis.comp ((LQGMetric.measurable_distOn_apply (testFam i)).comp (N56_9Fin.meas_out (dual K)))
    refine char_abs hy hκ' hf1 (fun g => (norm_cis _).le) (meas_Sub S.hu _) (a1 i).1.1 (a1 i).1.2 fun C hC => ?_
    have hCD : MeasurableSet ((fun g => (r g).2) ⁻¹' (C ∩ Sub u (tsupport (testFam i : ℂ → ℝ)))) :=
      (measurable_snd.comp hr.mr) (hC.inter (meas_Sub S.hu _))
    have h4 := (a1 i).2 C hC
    rw [Measure.restrict_restrict hCD, inter_comm]
    exact h4
  filter_upwards [h2, h3, hκ'.2.2.2.1] with y ⟨⟨X, t, b1⟩, b2, b3⟩ b4 b5
  exact gauC_of_fam b1 b2 b3 fun i hi => b4 i ((b1.sub_iff (testFam i).hasCompactSupport.isCompact).2 hi)

/-- **The characters of the field given the two limiting walks.** -/
theorem lim_gau (hM : MeetStep) (h35 : Open35_3) (h42 : Open42_2) (S : Setup K w u Z B) {κ : BankPair → Measure HField} (hκ : Given (w.field K) Z id κ) :
    ∀ᵐ z ∂(w.field K).map Z, (∃ X, Rnd K u z X (pt 0)) ∧ MeanOf K w u z (mZ K w u z) ∧ GauC K u z (mZ K w u z) (κ z) := by
  have i1 : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have i3 : IsProbabilityMeasure (w.field K) := N7_1F.isProb_word K w
  have hG := gut_ae hM h35 h42 S
  have h1 : ∀ᵐ z ∂(w.field K).map Z, (∃ X, Rnd K u z X (pt 0)) ∧ (∀ C ∈ z.disks, ∃ R : RoundCell, R.valid K w u z C) ∧ MeanOf K w u z (mZ K w u z) :=
    N47_2FinLaw.ae_map_of_ae' S.meas (hG.mono fun g G => ⟨⟨_, G.rnd⟩, G.cells⟩)
  have h2 : ∀ᵐ z ∂(w.field K).map Z, ∀ i : TestIdx hWin, z ∈ Sub u (tsupport (testFam i : ℂ → ℝ)) →
      ∫ g, cis (centeredOut (dual K) g (testFam i)) ∂κ z = psi K w u (testFam i) z :=
    ae_all_iff.2 fun i => char_kap hM h42 S hG hκ _
  filter_upwards [h1, h2, hκ.2.2.2.1] with z a1 a2 a3
  obtain ⟨⟨X, hR⟩, hcell, hm⟩ := a1
  exact ⟨⟨X, hR⟩, hm, gauC_of_fam hR hcell hm fun i hi => a2 i ((hR.sub_iff (testFam i).hasCompactSupport.isCompact).2 hi)⟩

end IGBlueprint.Lib.N47_4Fin
