import IGBlueprint.Lib.N78_1FinWrdB
import IGBlueprint.Lib.N78_TrlFinLvl

/-! Node 78.1. The root of `trial_measurable` and `trial_factor`, after `proposals/open-pieces/78.1/TrialProofs.lean.txt` of the other
group, l. 4130 to 4288, over the common words `N78_1FinWrd`. -/

section
/-! The root of `trial_measurable` with the kernel of the auxiliaries as a hypothesis. The level of a trial is
`cutLevel u D` of the observation: the success set splits into the countably many sets on which this level is `k`. The law of the
paths and the rays (`source_law`) and the measurability of the trial map (`trialMap_aem`) are lemmas of their own, for `trial_factor`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

/-! ### The root -/

/-- The law of the paths and the rays of a source. -/
theorem source_law {p : PairParameters} {P : Measure DirectedPair} [IsProbabilityMeasure P] {e : Exp} (S : Source p P e)
    {κ : Kernel DirectedPair (Ray × Ray)} [IsMarkovKernel κ]
    (hκ : ∀ᵐ x ∂P, κ x = (auxLaw p e x false).prod (auxLaw p e x true)) :
    S.μ.map (fun ω => (S.X ω, S.Γ ω)) = P ⊗ₘ κ := by
  have := S.fin
  have hXΓ : AEMeasurable (fun ω => (S.X ω, S.Γ ω)) S.μ := S.hX.prodMk S.hΓ
  refine Measure.ext_prod (fun {B C} hB' hC' => ?_)
  rw [Measure.map_apply_of_aemeasurable hXΓ (hB'.prod hC'), Measure.compProd_apply_prod hB' hC']
  rw [show (fun ω => (S.X ω, S.Γ ω)) ⁻¹' B ×ˢ C = {ω | S.X ω ∈ B ∧ S.Γ ω ∈ C} from rfl,
    S.auxiliaries B C hB' hC']
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [hκ] with x hx
  rw [hx]

attribute [local irreducible] aux auxTrial cut lineG obsG in
/-- The trial map is a.e. measurable in the paths, the rays and the mark. -/
theorem trialMap_aem (hB : BaseMeas) (hA : AuxMeas) (hG : CutGoodMeas)
    (hC : CutMeas) (hX : CrossingMeas) (hY : AuxTrialMeas) {p : PairParameters} {P : Measure DirectedPair}
    (u : ℝ) (hu : SingleTips P u) {e : Exp} {κ : Kernel DirectedPair (Ray × Ray)} (s : Setting p P e κ)
    (δ : Decor) (hδ : ∀ e, Measurable (δ e)) (hf : Measurable δ.field) (D : ℝ) :
    AEMeasurable (fun r : (DirectedPair × (Ray × Ray)) × ℝ => trialMap e δ u D r.1.1 r.1.2 r.2)
      ((P ⊗ₘ κ).prod (volume.restrict (Ioo (0:ℝ) 1))) := by
  have : IsProbabilityMeasure P := s.resampling.1
  have := s.markov
  set ν := P ⊗ₘ κ with hν
  set vol := volume.restrict (Ioo (0:ℝ) 1) with hvol
  -- the auxiliaries and the observation
  have hauxj : ∀ j, AEMeasurable (fun q : DirectedPair × (Ray × Ray) => aux e q.1 q.2 j) ν :=
    fun j => hA p P e κ s j
  have haux : AEMeasurable (fun q : DirectedPair × (Ray × Ray) => (aux e q.1 q.2 false, aux e q.1 q.2 true)) ν :=
    (hauxj false).prodMk (hauxj true)
  have hobs : AEMeasurable (fun q : DirectedPair × (Ray × Ray) => obs e δ q.1 q.2) ν := by
    have key : ∀ A : DirectedPair × (Ray × Ray) → Bool → Curve, (∀ j, AEMeasurable (fun q => A q j) ν) →
        AEMeasurable (fun q => obsG e δ q.1 (A q)) ν := by
      intro A hA'
      have hA'' : AEMeasurable A ν := aemeasurable_pi_iff.2 hA'
      have hc : AEMeasurable (fun q => ((q.1, A q) : Pairs)) ν := measurable_fst.aemeasurable.prodMk hA''
      have h := (m_obs e δ hδ).comp_aemeasurable hc
      exact h
    simp only [obs_eq]
    exact key (fun q => aux e q.1 q.2) hauxj
  -- the sets
  set T : ℕ → Set (DirectedPair × (Ray × Ray)) :=
    fun k => {q | Base e q.1 q.2} ∩ {q | GoodAt e δ u k q} with hT
  have hTn : ∀ k, NullMeasurableSet (T k) ν := fun k => (hB p P e κ s).inter (hG p P e κ s δ hδ u hu k)
  have hcut : ∀ k : ℕ, AEMeasurable
      (fun q : DirectedPair × (Ray × Ray) => cut (obs e δ q.1 q.2) q.1 (u - (k : ℝ))) (ν.restrict (T k)) :=
    fun k => hC p P e κ s δ hδ u hu k
  set E : ℕ → Set (DirectedPair × (Ray × Ray)) :=
    fun k => (T k ∩ {q | D < (cut (obs e δ q.1 q.2) q.1 (u - (k : ℝ))).modulus}) ∩
      {q | cutLevel u D (obs e δ q.1 q.2) = k} with hE
  have hLn : ∀ k : ℕ, NullMeasurableSet {q : DirectedPair × (Ray × Ray) | cutLevel u D (obs e δ q.1 q.2) = k} ν :=
    fun k => ((level_meas u D).comp_aemeasurable hobs).nullMeasurable (measurableSet_singleton k)
  have hEn : ∀ k, NullMeasurableSet (E k) ν := fun k => by
    have h : NullMeasurableSet {q : DirectedPair × (Ray × Ray) |
        D < (cut (obs e δ q.1 q.2) q.1 (u - (k : ℝ))).modulus} (ν.restrict (T k)) := by
      have hm := m_modulus.comp_aemeasurable (hcut k)
      exact nullMeasurableSet_lt aemeasurable_const hm
    rw [nullMeasurableSet_restrict (hTn k), inter_comm] at h
    exact h.inter (hLn k)
  have hEiff : ∀ (q : DirectedPair × (Ray × Ray)) (k : ℕ),
      q ∈ E k ↔ (Base e q.1 q.2 ∧ DeepCut u D (obs e δ q.1 q.2) q.1 k) ∧ cutLevel u D (obs e δ q.1 q.2) = k := by
    intro q k
    simp only [hE, hT, GoodAt, DeepCut, mem_inter_iff, mem_ofPred_eq, and_assoc]
  set Z : Option ℕ → Set (DirectedPair × (Ray × Ray)) := fun i => i.elim (⋃ k, E k)ᶜ E with hZ
  have hZn : ∀ i, NullMeasurableSet (Z i) ν := by
    rintro (_ | k)
    · exact (NullMeasurableSet.iUnion hEn).compl
    · exact hEn k
  have hcover : (⋃ i, Z i ×ˢ (univ : Set ℝ)) = univ := by
    refine eq_univ_of_forall fun r => mem_iUnion.2 ?_
    by_cases h : ∃ k, r.1 ∈ E k
    · exact ⟨some h.choose, h.choose_spec, mem_univ _⟩
    · refine ⟨none, ?_, mem_univ _⟩
      exact fun h' => h (mem_iUnion.1 h')
  have key : AEMeasurable (fun r : (DirectedPair × (Ray × Ray)) × ℝ => trialMap e δ u D r.1.1 r.1.2 r.2)
      ((ν.prod vol).restrict (⋃ i, Z i ×ˢ (univ : Set ℝ))) := by
    refine aemeasurable_iUnion_iff.2 fun i => ?_
    rw [← Measure.prod_restrict, Measure.restrict_univ]
    have hmem : ∀ᵐ r ∂(ν.restrict (Z i)).prod vol, r.1 ∈ Z i :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem₀ (hZn i))
    have pull : ∀ {β : Type} [MeasurableSpace β] {g : DirectedPair × (Ray × Ray) → β},
        AEMeasurable g (ν.restrict (Z i)) →
        AEMeasurable (fun r : (DirectedPair × (Ray × Ray)) × ℝ => g r.1) ((ν.restrict (Z i)).prod vol) :=
      fun hg => hg.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    have hx : AEMeasurable (fun r : (DirectedPair × (Ray × Ray)) × ℝ => r.1.1) ((ν.restrict (Z i)).prod vol) :=
      (measurable_fst.comp measurable_fst).aemeasurable
    cases i with
    | none =>
      have ho := pull (hobs.restrict (s := Z none))
      have hdata : AEMeasurable (fun r : (DirectedPair × (Ray × Ray)) × ℝ =>
          (⟨obs e δ r.1.1 r.1.2, default, 0, 0, 0, 0⟩ : AnnularCut)) ((ν.restrict (Z none)).prod vol) := by
        have m : Measurable fun o : OuterObservation => (⟨o, default, 0, 0, 0, 0⟩ : AnnularCut) :=
          measurable_comap_iff.2 (measurable_id.prodMk
            (measurable_const (a := ((default : Curve), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ)))))
        have h := m.comp_aemeasurable ho
        exact h
      have hbad := aem_trial ho hdata (pull (haux.restrict (s := Z none)))
        (aemeasurable_const (b := (default : DirectedPair))) hx
        (aemeasurable_const (b := (Classical.ofNonempty : PlaneField))) (aemeasurable_const (b := false))
      refine hbad.congr ?_
      filter_upwards [hmem] with r hr
      have hn : ¬ Succeeds e δ u D r.1.1 r.1.2 := by
        intro hb
        exact hr (mem_iUnion.2 ⟨_, (hEiff r.1 _).2 ⟨hb, rfl⟩⟩)
      unfold trialMap
      rw [dif_neg hn]
      rfl
    | some k =>
      have hsub : Z (some k) ⊆ T k := fun q hq => hq.1.1
      have hI := pull ((hcut k).mono_measure (Measure.restrict_mono hsub le_rfl))
      have hcr := pull (AEMeasurable.mono_measure (hX p P e κ s δ hδ u hu k) (Measure.restrict_mono hsub le_rfl))
      have hfield : AEMeasurable (fun r : (DirectedPair × (Ray × Ray)) × ℝ =>
          δ.field (cut (obs e δ r.1.1 r.1.2) r.1.1 (u - (k : ℝ)), r.1.1, r.2)) ((ν.restrict (Z (some k))).prod vol) := by
        have h := hf.comp_aemeasurable (hI.prodMk (hx.prodMk measurable_snd.aemeasurable))
        exact h
      have hsubB : Z (some k) ⊆ {q | Base e q.1 q.2} := fun q hq => (hsub hq).1
      have hauxT := pull (AEMeasurable.mono_measure ((hY p P e κ s false).prodMk (hY p P e κ s true))
        (Measure.restrict_mono hsubB le_rfl))
      have hgood := aem_trial (pull (hobs.restrict (s := Z (some k)))) hI hauxT hcr hx hfield
        (aemeasurable_const (b := true))
      refine hgood.congr ?_
      filter_upwards [hmem] with r hr
      obtain ⟨h1, h2⟩ := (hEiff r.1 k).1 hr
      have hs : Succeeds e δ u D r.1.1 r.1.2 := ⟨h1.1, by rw [h2]; exact h1.2⟩
      unfold trialMap
      rw [dif_pos hs, h2]
      rfl
  rwa [hcover, Measure.restrict_univ] at key

theorem trial_measurable_of_kernel (hB : BaseMeas) (hA : AuxMeas) (hG : CutGoodMeas)
    (hC : CutMeas) (hX : CrossingMeas) (hY : AuxTrialMeas) (p : PairParameters) (P J : Measure DirectedPair) (hp : p.good)
    (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (hJ : J = P) (e : Exp) (S : Source p J e)
    (δ : Decor) (hδ : ∀ e, Measurable (δ e)) (hf : Measurable δ.field) (D : ℝ)
    (hK : ∃ κ : Kernel DirectedPair (Ray × Ray), IsMarkovKernel κ ∧
      ∀ᵐ x ∂J, κ x = (auxLaw p e x false).prod (auxLaw p e x true)) :
    AEMeasurable (S.trial δ u D) S.μ := by
  subst J
  have : IsProbabilityMeasure P := hP.1
  obtain ⟨κ, hκm, hκ⟩ := hK
  have main := trialMap_aem hB hA hG hC hX hY u hu ⟨hp, hP, hκm, hκ⟩ δ hδ hf D
  rw [← source_law S hκ, ← S.noise] at main
  exact main.comp_aemeasurable ((S.hX.prodMk S.hΓ).prodMk S.hU)

/-- The trial without its field is a Borel function of the paths and the rays, up to a null set. -/
theorem trial_factor_of_kernel (hB : BaseMeas) (hA : AuxMeas) (hG : CutGoodMeas)
    (hC : CutMeas) (hX : CrossingMeas) (hY : AuxTrialMeas) (p : PairParameters) (P : Measure DirectedPair) (hp : p.good)
    (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (e : Exp) (S : Source p P e)
    (δ : Decor) (hδ : ∀ e, Measurable (δ e)) (hf : Measurable δ.field) (D : ℝ)
    (hK : ∃ κ : Kernel DirectedPair (Ray × Ray), IsMarkovKernel κ ∧
      ∀ᵐ x ∂P, κ x = (auxLaw p e x false).prod (auxLaw p e x true)) :
    ∃ d : DirectedPair × (Ray × Ray) → OuterTrial, Measurable d ∧
      ∀ᵐ ω ∂S.μ, withField 0 (S.trial δ u D ω) = d (S.X ω, S.Γ ω) := by
  have : IsProbabilityMeasure P := hP.1
  obtain ⟨κ, hκm, hκ⟩ := hK
  obtain ⟨f, hfm, hfe⟩ := trialMap_aem hB hA hG hC hX hY u hu ⟨hp, hP, hκm, hκ⟩ δ hδ hf D
  have hne : (volume.restrict (Ioo (0:ℝ) 1)) ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero]; simp
  have h1 := Measure.ae_ae_of_ae_prod ((Measure.measurePreserving_swap (μ := volume.restrict (Ioo (0:ℝ) 1))
    (ν := P ⊗ₘ κ)).quasiMeasurePreserving.ae hfe)
  have : (ae (volume.restrict (Ioo (0:ℝ) 1))).NeBot := ae_neBot.2 hne
  obtain ⟨v, hv⟩ := h1.exists
  refine ⟨fun q => withField 0 (f (q, v)), measurable_withField measurable_const
    (hfm.comp (measurable_id.prodMk measurable_const)), ?_⟩
  rw [← source_law S hκ] at hv
  filter_upwards [ae_of_ae_map (S.hX.prodMk S.hΓ) hv] with ω hω
  have h2 : trialMap e δ u D (S.X ω) (S.Γ ω) v = f ((S.X ω, S.Γ ω), v) := hω
  rw [← h2]
  exact withField_trialMap e δ u D _ _ _ _

end IGBlueprint.E3
end
