import IGBlueprint.Lib.N47_4FinFld

/-!
# Node 47.4: `FieldStep`

`fieldStep_of`: given the two limiting walks, the fields in the cells are independent and have the laws of their words.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace IGBlueprint.Lib.N47_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin (gc)

attribute [-instance] curveTopology

/-- The two sides. -/
@[reducible] def sideFin : Fintype Side := ⟨{.left, .right}, fun s => by cases s <;> simp⟩

attribute [local instance] sideFin

theorem borel_pair : BorelSpace BankPair := by
  have : SecondCountableTopology Curve := UniformSpace.secondCountable_of_separable Curve
  exact Pi.borelSpace

attribute [local instance] borel_pair

variable {K : ℝ} {w : Word} {u : ℂ} {Z : HField → BankPair} {B : Set Candidate} {e : ℕ → Candidate}

/-- A harmonic mean of a band. -/
def mZ (K : ℝ) (w : Word) (u : ℂ) (z : BankPair) : ℂ → ℝ := Classical.epsilon (MeanOf K w u z)

/-- The character of the field given the band. -/
def psi (K : ℝ) (w : Word) (u : ℂ) (φ : HTest) (z : BankPair) : ℂ := charGaussian (∫ ζ, mZ K w u z ζ * φ ζ) (gc (Ot u z) φ φ)

theorem cont_charG : Continuous fun p : ℝ × ℝ => charGaussian p.1 p.2 := by unfold charGaussian; fun_prop

/-- The cells of the limit have data and a common mean. -/
theorem Gut.cells {z : BankPair} {g : HField} (G : Gut K w u z B g) :
    (∀ C ∈ z.disks, ∃ R : RoundCell, R.valid K w u z C) ∧ MeanOf K w u z (mZ K w u z) := by
  choose d hd h1 h2 using fun k => G.late _ (vk_nhds k)
  have ht : Tendsto (fun k => (d k).tip K w u g) atTop (𝓝 (pt 0)) := by
    refine tendsto_def.2 fun V hV => ?_
    obtain ⟨k₀, hk₀⟩ := vk_small hV
    filter_upwards [eventually_ge_atTop k₀] with k h3
    exact hk₀ (vk_anti h3 (h2 k))
  obtain ⟨n₀, V, L⟩ := G.lat hd (Eventually.of_forall h1) ht
  exact ⟨fun C hC => (L.cells C hC).imp fun R h => h.1, Classical.epsilon_spec (exists_mean L.lim L.cells)⟩

/-- **The characters of good late candidates converge.** -/
theorem Gut.char_lim {z : BankPair} {g : HField} (G : Gut K w u z B g) (heB : ∀ j, e j ∈ B) {φ : HTest} (hφ : tsupport (φ : ℂ → ℝ) ⊆ Ot u z)
    {c : ℕ → Inf × BankPair → ℂ} (hc : ∀ j, (e j).available K w g → tsupport (φ : ℂ → ℝ) ⊆ Ot u ((e j).banks K w u g) →
      ∀ mf, MeanOf K w u ((e j).banks K w u g) mf →
        c j (rho (e j) K w u g) = charGaussian (∫ z, mf z * φ z) (gc (Ot u ((e j).banks K w u g)) φ φ))
    {s : ℕ → ℕ} (hs : ∀ᶠ k in atTop, g ∈ Nk e K w u k (s k)) : Tendsto (fun k => c (s k) (rho (e (s k)) K w u g)) atTop (𝓝 (psi K w u φ z)) := by
  have ht : Tendsto (fun k => (e (s k)).tip K w u g) atTop (𝓝 (pt 0)) := by
    refine tendsto_def.2 fun V hV => ?_
    obtain ⟨k₀, hk₀⟩ := vk_small hV
    filter_upwards [hs, eventually_ge_atTop k₀] with k h1 h2
    exact hk₀ (vk_anti h2 h1.2)
  obtain ⟨n₀, V, L⟩ := G.lat (d := fun k => e (s k)) (fun k => heB _) (hs.mono fun k h => h.1) ht
  choose mf hmf using fun n => exists_mean (L.band n) (L.good n)
  have h1 := L.pair hmf G.cells.2 φ hφ
  have h2 := L.green φ
  have h3 := (cont_charG.tendsto _).comp (h1.prodMk_nhds h2)
  refine (tendsto_add_atTop_iff_nat n₀).1 (h3.congr' ?_)
  have hs' : ∀ᶠ n in atTop, g ∈ Nk e K w u (n + n₀) (s (n + n₀)) := (tendsto_add_atTop_nat n₀).eventually hs
  filter_upwards [hs', L.exh φ.hasCompactSupport.isCompact hφ] with n h4 h5
  exact (hc _ h4.1.1 h5 _ (hmf n)).symm

theorem sz_iff (hG : ∀ᵐ g ∂w.field K, Gut K w u (Z g) B g) (φ : HTest) :
    ∀ᵐ g ∂w.field K, g ∈ Sz (fun g => Ot u (Z g)) φ ↔ Z g ∈ Sub u (tsupport (φ : ℂ → ℝ)) := by
  filter_upwards [hG] with g G using (G.rnd.sub_iff φ.hasCompactSupport.isCompact).symm

/-- **The characters of the field on events of the limit.** -/
theorem lim_char (hM : MeetStep) (h42 : Open42_2) (S : Setup K w u Z B) (hG : ∀ᵐ g ∂w.field K, Gut K w u (Z g) B g) (φ : HTest) {C : Set BankPair}
    (hC : MeasurableSet C) :
    AEStronglyMeasurable ((Sz (fun g => Ot u (Z g)) φ ∩ Z ⁻¹' C).indicator fun g => psi K w u φ (Z g)) (w.field K) ∧
      ∫ g in Sz (fun g => Ot u (Z g)) φ ∩ Z ⁻¹' C, cis (centeredOut (dual K) g φ) ∂w.field K =
        ∫ g in Sz (fun g => Ot u (Z g)) φ ∩ Z ⁻¹' C, psi K w u φ (Z g) ∂w.field K := by
  have hK4 : 4 < K := by have := S.hK; linarith
  have i3 : IsProbabilityMeasure (w.field K) := N7_1F.isProb_word K w
  obtain ⟨e, he⟩ := S.exists_enum
  have heB : ∀ j, e j ∈ B := fun j => he ▸ mem_range_self j
  have T := sel_of hM h42 S hG he
  choose c hc using fun j => exists_val hK4 S.hw S.hu (S.cmp.2.1 _ (heB j)) (cnd_ae hM h42 S.hK S.hw S.hu (S.cmp.2.1 _ (heB j))) (S.dis _ (heB j)) φ
  refine T.limit (N56_9Fin.meas_out _) (c := c) (fun j => ?_) ?_ (fun j => (hc j).meas.comp_aemeasurable (rho_aem S (heB j))) (fun j => (hc j).int) ?_ ?_ hC
  · exact sub_null S hG (heB j) φ.hasCompactSupport.isCompact
  · exact (S.meas.nullMeasurableSet_preimage (meas_Sub S.hu _)).congr ((sz_iff hG φ).mono fun g h => propext h.symm)
  · filter_upwards [hG, ae_all_iff.2 fun j => (hc j).val] with g G a j hj
    have hR := (G.cnd _ (heB j) hj.1)
    obtain ⟨mf, hm⟩ := exists_mean hR.rnd hR.good
    rw [a j hj.1 hj.2 mf hm, charG_norm]
    refine Real.exp_le_one_iff.2 ?_
    have := N42_1Fin.cov_nonneg (Ot_open hR.rnd) (Ot_H hR.rnd) φ
    linarith
  · filter_upwards [hG, ae_all_iff.2 fun j => (hc j).val] with g G a hφ s hs
    exact G.char_lim heB hφ a hs

/-- **The characters of the conditional law.** -/
theorem char_kap (hM : MeetStep) (h42 : Open42_2) (S : Setup K w u Z B) (hG : ∀ᵐ g ∂w.field K, Gut K w u (Z g) B g) {κ : BankPair → Measure HField}
    (hκ : Given (w.field K) Z id κ) (φ : HTest) :
    ∀ᵐ z ∂(w.field K).map Z, z ∈ Sub u (tsupport (φ : ℂ → ℝ)) → ∫ g, cis (centeredOut (dual K) g φ) ∂κ z = psi K w u φ z := by
  classical
  have i1 : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have i3 : IsProbabilityMeasure (w.field K) := N7_1F.isProb_word K w
  have hf : Measurable fun g : HField => cis (centeredOut (dual K) g φ) :=
    measurable_cis.comp ((LQGMetric.measurable_distOn_apply φ).comp (N56_9Fin.meas_out (dual K)))
  obtain ⟨c, hcm, hce⟩ := char_version hκ.2.2.1 hκ.2.2.2.1 hf
  set D := Sub u (tsupport (φ : ℂ → ℝ)) with eD
  have hD : MeasurableSet D := meas_Sub S.hu _
  have hZm := S.meas
  have hle : ∀ᵐ g ∂w.field K, g ∈ Sz (fun g => Ot u (Z g)) φ → ‖psi K w u φ (Z g)‖ ≤ 1 := by
    filter_upwards [hG] with g G _
    unfold psi
    rw [charG_norm]
    refine Real.exp_le_one_iff.2 ?_
    have := N42_1Fin.cov_nonneg (Ot_open G.rnd) (Ot_H G.rnd) φ
    linarith
  have key : ∀ᵐ g ∂w.field K, (Sz (fun g => Ot u (Z g)) φ ∩ Z ⁻¹' univ).indicator (fun g => psi K w u φ (Z g)) g = D.indicator (psi K w u φ) (Z g) := by
    filter_upwards [sz_iff hG φ] with g a3
    by_cases h2 : g ∈ Sz (fun g => Ot u (Z g)) φ
    · rw [indicator_of_mem (show g ∈ Sz (fun g => Ot u (Z g)) φ ∩ Z ⁻¹' univ from ⟨h2, mem_univ _⟩), indicator_of_mem (a3.1 h2)]
    · rw [indicator_of_notMem (fun h => h2 h.1), indicator_of_notMem (fun h => h2 (a3.2 h))]
  -- a measurable version of the limit character
  have h1 := (lim_char hM h42 S hG φ (C := univ) MeasurableSet.univ).1
  obtain ⟨p, hp, hp1, -⟩ := AeFactor.ae_factor (P := w.field K) (π := hZm.mk Z) hZm.measurable_mk (φ := h1.mk _) h1.stronglyMeasurable_mk.measurable
    (ψ := D.indicator (psi K w u φ)) (by
      filter_upwards [h1.ae_eq_mk, hZm.ae_eq_mk, key] with g a1 a2 a3
      rw [← a1, ← a2]; exact a3)
  rw [← Measure.map_congr hZm.ae_eq_mk] at hp1
  have hp2 : ∀ᵐ g ∂w.field K, D.indicator (psi K w u φ) (Z g) = p (Z g) := ae_of_ae_map hZm hp1
  have hc1 : ∀ᵐ z ∂(w.field K).map Z, ‖D.indicator c z‖ ≤ 1 := by
    filter_upwards [hce, hκ.2.2.2.1] with z a1 a2
    refine (norm_indicator_le_norm_self _ _).trans ?_
    rw [a1]
    refine (norm_integral_le_of_norm_le_const (C := 1) (ae_of_all _ fun g => (norm_cis _).le)).trans ?_
    rw [probReal_univ, mul_one]
  have hp3 : ∀ᵐ z ∂(w.field K).map Z, ‖p z‖ ≤ 1 := by
    refine (ae_map_iff hZm (measurableSet_le hp.norm measurable_const)).2 ?_
    filter_upwards [hp2, hle, sz_iff hG φ] with g a1 a2 a3
    rw [← a1]
    by_cases h2 : Z g ∈ D
    · rw [indicator_of_mem h2]; exact a2 (a3.2 h2)
    · rw [indicator_of_notMem h2, norm_zero]; exact zero_le_one
  have hprob : IsProbabilityMeasure ((w.field K).map Z) := (Measure.isProbabilityMeasure_map_iff hZm).2 inferInstance
  have hN : Nonempty HField := ⟨0⟩
  have h2 : D.indicator c =ᵐ[(w.field K).map Z] p := by
    refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ (Integrable.of_bound (hcm.indicator hD).aestronglyMeasurable 1 hc1)
      (Integrable.of_bound hp.aestronglyMeasurable 1 hp3) fun C hC _ => ?_
    have hCD := hC.inter hD
    have e1 : ∫ z in C, D.indicator c z ∂(w.field K).map Z = ∫ g in Z ⁻¹' (C ∩ D), c (Z g) ∂w.field K := by
      rw [setIntegral_indicator hD, setIntegral_map hCD hcm.aestronglyMeasurable hZm]
    have e2 : ∫ g in Z ⁻¹' (C ∩ D), c (Z g) ∂w.field K = ∫ g in Z ⁻¹' (C ∩ D), cis (centeredOut (dual K) g φ) ∂w.field K := by
      have hce' : ∀ᵐ g ∂w.field K, c (Z g) = ∫ g', cis (centeredOut (dual K) g' φ) ∂κ (Z g) := ae_of_ae_map hZm hce
      refine (integral_congr_ae (ae_restrict_of_ae hce')).trans ?_
      exact (given_int2 (f := fun x : BankPair × HField => cis (centeredOut (dual K) x.2 φ)) hκ (hf.comp measurable_snd) (fun _ => (norm_cis _).le) hCD).symm
    have hset : ∀ᵐ g ∂w.field K, g ∈ Z ⁻¹' (C ∩ D) ↔ g ∈ Sz (fun g => Ot u (Z g)) φ ∩ Z ⁻¹' C := by
      filter_upwards [sz_iff hG φ] with g a
      exact ⟨fun h => ⟨a.2 h.2, h.1⟩, fun h => ⟨h.2, a.1 h.1⟩⟩
    have hset' : Z ⁻¹' (C ∩ D) =ᵐ[w.field K] Sz (fun g => Ot u (Z g)) φ ∩ Z ⁻¹' C := hset.mono fun g h => propext h
    have hSn : NullMeasurableSet (Z ⁻¹' D) (w.field K) := hZm.nullMeasurableSet_preimage hD
    have e3 : ∫ g in Z ⁻¹' C, p (Z g) ∂w.field K = ∫ g in Z ⁻¹' (C ∩ D), psi K w u φ (Z g) ∂w.field K := by
      refine (integral_congr_ae (ae_restrict_of_ae (hp2.mono fun g h => h.symm))).trans ?_
      have e4 : ∀ g, D.indicator (psi K w u φ) (Z g) = (Z ⁻¹' D).indicator (fun g => psi K w u φ (Z g)) g := fun g => rfl
      simp only [e4]
      rw [integral_indicator₀ (hSn.mono_ac Measure.absolutelyContinuous_restrict), Measure.restrict_restrict₀ (hSn.mono_ac Measure.absolutelyContinuous_restrict),
        inter_comm, ← preimage_inter]
    rw [e1, e2, setIntegral_congr_set hset', (lim_char hM h42 S hG φ hC).2, ← setIntegral_congr_set hset', ← e3,
      setIntegral_map hC hp.aestronglyMeasurable hZm]
  filter_upwards [h2, hp1, hce] with z a1 a2 a3 hz
  rw [← a3]
  rw [indicator_of_mem hz] at a1 a2
  exact a1.trans a2.symm

/-- **`FieldStep`.** -/
theorem fieldStep_of (hM : MeetStep) : FieldStep := by
  intro h35 h42 K w u Z B S κ hκ
  have i1 : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have i3 : IsProbabilityMeasure (w.field K) := N7_1F.isProb_word K w
  have hK0 : 0 < K := by have := S.hK; linarith
  have hG := gut_ae hM h35 h42 S
  have h1 : ∀ᵐ z ∂(w.field K).map Z, (∃ X, Rnd K u z X (pt 0)) ∧ (∀ C ∈ z.disks, ∃ R : RoundCell, R.valid K w u z C) ∧ MeanOf K w u z (mZ K w u z) :=
    N47_2FinLaw.ae_map_of_ae' S.meas (hG.mono fun g G => ⟨⟨_, G.rnd⟩, G.cells⟩)
  have h2 : ∀ᵐ z ∂(w.field K).map Z, ∀ i : InteractingSLE.Sobolev.TestIdx hWin, z ∈ Sub u (tsupport (InteractingSLE.Sobolev.testFam i : ℂ → ℝ)) →
      ∫ g, cis (centeredOut (dual K) g (InteractingSLE.Sobolev.testFam i)) ∂κ z = psi K w u (InteractingSLE.Sobolev.testFam i) z :=
    ae_all_iff.2 fun i => char_kap hM h42 S hG hκ _
  filter_upwards [h1, h2, hκ.2.2.2.1] with z a1 a2 a3
  obtain ⟨⟨X, hR⟩, hcell, hm⟩ := a1
  refine fields_of_gau hR hK0 hm (gauC_of_fam hR hcell hm fun i hi => ?_) hcell
  exact a2 i ((hR.sub_iff (InteractingSLE.Sobolev.testFam i).hasCompactSupport.isCompact).2 hi)

end IGBlueprint.Lib.N47_4Fin
