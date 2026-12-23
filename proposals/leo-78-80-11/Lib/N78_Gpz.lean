import IGBlueprint.Lib.N78_GpzIdx
import IGBlueprint.Lib.N78_MkvTxt
import IGBlueprint.Lib.N78_TrlFin

/-!
# Node 78.1: the clause `GapZero`, and `base_measurable`, `trial_measurable`, `trial_factor` with this clause

Inside `Base` each auxiliary lands on its line, with the sign fixed by the experiment, so `GapZero` says that the terminal index is `0` or `1`, fixed by
the experiment (`gapZero_iff`). This is a Borel condition on the ray (`measurableSet_idx`). `BaseZ` is the old `Base` and `GapZero`; `SucceedsZ`, `trialMapZ`,
`Source.trialZ` are the words `Succeeds`, `trialMap`, `Source.trial` with `BaseZ` in place of `Base`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Gpz
open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib.N78_TrlFin

/-- The index which `GapZero` asks for. -/
def wanted (e : Exp) (j : Bool) : ℤ := if e.side j ≠ j then 0 else 1

/-- Inside `Base`, for regular rays, `GapZero` is a condition on the two rays alone. -/
theorem gapZero_iff {q : ℝ} (hk : flowing q) {e : Exp} {x : DirectedPair} {γ : Ray × Ray} (hB : Base e x γ) (hR : ∀ j, rayOf γ j ∈ Reg q) :
    GapZero e x γ ↔ ∀ j, Idx (wanted e j) (rayOf γ j) := by
  obtain ⟨-, hc, hl, -⟩ := (base_iff e x γ).1 hB
  have key : ∀ j y, landsAt e x j (rayOf γ j) y →
      ((Passage.ray hWin (chartSeed e x j) (rayOf γ j) 1 0).terminalIndex y (if 0 < y then 0 else 1) ↔ Idx (wanted e j) (rayOf γ j)) := fun j y hy => by
    have h1 : (if 0 < y then (0 : ℤ) else 1) = wanted e j := by
      have h2 := hy.1
      unfold wanted
      by_cases h : e.side j ≠ j
      · rw [ite_eq_left h] at h2
        rw [ite_eq_left h, ite_eq_left h2]
      · rw [ite_eq_right h] at h2
        rw [ite_eq_right h, ite_eq_right (not_lt.2 h2.le)]
    rw [h1]
    exact idx_seed (seed_height (hc j).1) (reg_nice hk (hR j)) hy.2 _
  constructor
  · intro h j
    obtain ⟨y, hy, -⟩ := hl j
    exact (key j y hy).1 (h j y hy)
  · exact fun h j y hy => (key j y hy).2 (h j)

end IGBlueprint.Lib.N78_Gpz

namespace IGBlueprint.E3
open IGBlueprint.Lib.N78_TrlFin IGBlueprint.Lib.N78_Gpz

/-- **`GapZero` is measurable inside `Base`.** -/
theorem measurableSet_gapZero {p : PairParameters} {P : Measure DirectedPair} {e : Exp} {κ : Kernel DirectedPair (Ray × Ray)} (s : Setting p P e κ) :
    NullMeasurableSet {q : DirectedPair × (Ray × Ray) | Base e q.1 q.2 ∧ GapZero e q.1 q.2} (P ⊗ₘ κ) := by
  have hk : flowing p.q := ⟨s.good.1.1, s.good.1.2⟩
  have h1 := baseMeas p P e κ s
  have h2 : MeasurableSet {q : DirectedPair × (Ray × Ray) | ∀ j, Idx (wanted e j) (rayOf q.2 j)} :=
    IGBlueprint.Lib.N78_Bon.meas_all fun j => measurable_rayOf j (measurableSet_idx _)
  refine (h1.inter h2.nullMeasurableSet).congr ?_
  have h3 : ∀ᵐ q ∂(P ⊗ₘ κ), ∀ j, (∃ l, lensProp e q.1 j l) → rayOf q.2 j ∈ Reg p.q :=
    ae_all_iff.2 fun j => ae_rays s j (measurableSet_reg hk) fun _ hx => flow_reg s.good hx
  filter_upwards [h3] with q hq
  refine propext (and_congr_right fun hB => ?_)
  exact (gapZero_iff hk hB fun j => hq j (((base_iff e q.1 q.2).1 hB).2.1 j).1).symm

/-! ### The words with the new clause -/

/-- The old `Base` and the new clause. -/
def BaseZ (e : Exp) (x : DirectedPair) (γ : Ray × Ray) : Prop := Base e x γ ∧ GapZero e x γ

def SucceedsZ (e : Exp) (δ : Decor) (u D : ℝ) (x : DirectedPair) (γ : Ray × Ray) : Prop :=
  BaseZ e x γ ∧ DeepCut u D (obs e δ x γ) x (cutLevel u D (obs e δ x γ))

def trialMapZ (e : Exp) (δ : Decor) (u D : ℝ) (x : DirectedPair) (γ : Ray × Ray) (v : ℝ) : OuterTrial :=
  if h : SucceedsZ e δ u D x γ then
    goodTrial e δ (cut (obs e δ x γ) x (u - (cutLevel u D (obs e δ x γ) : ℝ))) x γ v
  else badTrial e δ x γ

def Source.trialZ {p : PairParameters} {J : Measure DirectedPair} {e : Exp} (S : Source p J e) (δ : Decor) (u D : ℝ) (ω : S.Ω) : OuterTrial :=
  trialMapZ e δ u D (S.X ω) (S.Γ ω) (S.U ω)

theorem trialMapZ_of {e : Exp} {x : DirectedPair} {γ : Ray × Ray} (h : BaseZ e x γ) (δ : Decor) (u D v : ℝ) :
    trialMapZ e δ u D x γ v = trialMap e δ u D x γ v := by
  unfold trialMapZ trialMap
  by_cases h1 : Succeeds e δ u D x γ
  · rw [dif_pos h1, dif_pos ⟨h, h1.2⟩]
  · rw [dif_neg h1, dif_neg fun h2 => h1 ⟨h2.1.1, h2.2⟩]

theorem trialMapZ_not {e : Exp} {x : DirectedPair} {γ : Ray × Ray} (h : ¬ BaseZ e x γ) (δ : Decor) (u D v : ℝ) :
    trialMapZ e δ u D x γ v = badTrial e δ x γ := by
  unfold trialMapZ
  rw [dif_neg fun h2 => h h2.1]

attribute [local irreducible] aux auxTrial cut lineG obsG in
/-- The trial of a failure is a.e. measurable. -/
theorem badTrial_aem {p : PairParameters} {P : Measure DirectedPair} {e : Exp} {κ : Kernel DirectedPair (Ray × Ray)} (s : Setting p P e κ)
    (δ : Decor) (hδ : ∀ e, Measurable (δ e)) :
    AEMeasurable (fun q : DirectedPair × (Ray × Ray) => badTrial e δ q.1 q.2) (P ⊗ₘ κ) := by
  set ν := P ⊗ₘ κ with hν
  have hauxj : ∀ j, AEMeasurable (fun q : DirectedPair × (Ray × Ray) => aux e q.1 q.2 j) ν := fun j => auxMeas p P e κ s j
  have haux : AEMeasurable (fun q : DirectedPair × (Ray × Ray) => (aux e q.1 q.2 false, aux e q.1 q.2 true)) ν := (hauxj false).prodMk (hauxj true)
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
  have hdata : AEMeasurable (fun q : DirectedPair × (Ray × Ray) => (⟨obs e δ q.1 q.2, default, 0, 0, 0, 0⟩ : AnnularCut)) ν := by
    have m : Measurable fun o : OuterObservation => (⟨o, default, 0, 0, 0, 0⟩ : AnnularCut) :=
      measurable_comap_iff.2 (measurable_id.prodMk (measurable_const (a := ((default : Curve), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ)))))
    have h := m.comp_aemeasurable hobs
    exact h
  exact aem_trial hobs hdata haux (aemeasurable_const (b := (default : DirectedPair))) measurable_fst.aemeasurable
    (aemeasurable_const (b := (Classical.ofNonempty : PlaneField))) (aemeasurable_const (b := false))

/-- The trial map with the new clause is a.e. measurable. -/
theorem trialMapZ_aem {p : PairParameters} {P : Measure DirectedPair} (u : ℝ) (hu : SingleTips P u) {e : Exp}
    {κ : Kernel DirectedPair (Ray × Ray)} (s : Setting p P e κ) (δ : Decor) (hδ : ∀ e, Measurable (δ e)) (hf : Measurable δ.field) (D : ℝ) :
    AEMeasurable (fun r : (DirectedPair × (Ray × Ray)) × ℝ => trialMapZ e δ u D r.1.1 r.1.2 r.2) ((P ⊗ₘ κ).prod (volume.restrict (Ioo (0:ℝ) 1))) := by
  have : IsProbabilityMeasure P := s.resampling.1
  have := s.markov
  have h1 := trialMap_aem baseMeas auxMeas cutGoodMeas cutMeas crossingMeas auxTrialMeas u hu s δ hδ hf D
  have h2 : AEMeasurable (fun r : (DirectedPair × (Ray × Ray)) × ℝ => badTrial e δ r.1.1 r.1.2) ((P ⊗ₘ κ).prod (volume.restrict (Ioo (0:ℝ) 1))) :=
    (badTrial_aem s δ hδ).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have hW : NullMeasurableSet {r : (DirectedPair × (Ray × Ray)) × ℝ | BaseZ e r.1.1 r.1.2} ((P ⊗ₘ κ).prod (volume.restrict (Ioo (0:ℝ) 1))) :=
    (measurableSet_gapZero s).preimage Measure.quasiMeasurePreserving_fst
  set W := {r : (DirectedPair × (Ray × Ray)) × ℝ | BaseZ e r.1.1 r.1.2} with hWdef
  have key : AEMeasurable (fun r : (DirectedPair × (Ray × Ray)) × ℝ => trialMapZ e δ u D r.1.1 r.1.2 r.2)
      (((P ⊗ₘ κ).prod (volume.restrict (Ioo (0:ℝ) 1))).restrict (W ∪ Wᶜ)) := by
    refine aemeasurable_union_iff.2 ⟨h1.restrict.congr ?_, h2.restrict.congr ?_⟩
    · filter_upwards [ae_restrict_mem₀ hW] with r hr
      exact (trialMapZ_of hr δ u D r.2).symm
    · filter_upwards [ae_restrict_mem₀ hW.compl] with r hr
      exact (trialMapZ_not hr δ u D r.2).symm
  rwa [union_compl_self, Measure.restrict_univ] at key

/-! ### The theorems with the new clause -/

variable (p : PairParameters) (P : Measure DirectedPair)

/-- The event `Base`, with the new clause, is measurable up to null sets. -/
theorem baseZ_measurable (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (e : Exp) (κ : Kernel DirectedPair (Ray × Ray))
    [IsMarkovKernel κ] (hκ : ∀ᵐ x ∂ P, κ x = (auxLaw p e x false).prod (auxLaw p e x true)) :
    NullMeasurableSet {q : DirectedPair × (Ray × Ray) | BaseZ e q.1 q.2} (P ⊗ₘ κ) :=
  measurableSet_gapZero ⟨hp, hP, inferInstance, hκ⟩

/-- The trial, with the new clause, is measurable. -/
theorem trialZ_measurable (J : Measure DirectedPair) (hp : p.good)
    (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (hJ : J = P) (e : Exp) (S : Source p J e)
    (δ : Decor) (hδ : ∀ e, Measurable (δ e)) (hf : Measurable δ.field) (D : ℝ) :
    AEMeasurable (S.trialZ δ u D) S.μ := by
  subst J
  have : IsProbabilityMeasure P := hP.1
  obtain ⟨κ, hκm, hκ⟩ := kernel_of_source halfRayConv hp S
  have main := trialMapZ_aem u hu ⟨hp, hP, hκm, hκ⟩ δ hδ hf D
  rw [← source_law S hκ, ← S.noise] at main
  exact main.comp_aemeasurable ((S.hX.prodMk S.hΓ).prodMk S.hU)

theorem withField_trialMapZ (e : Exp) (δ : Decor) (u D : ℝ) (x : DirectedPair) (γ : Ray × Ray) (v w : ℝ) :
    withField 0 (trialMapZ e δ u D x γ v) = withField 0 (trialMapZ e δ u D x γ w) := by
  by_cases h : BaseZ e x γ
  · rw [trialMapZ_of h, trialMapZ_of h]
    exact withField_trialMap e δ u D _ _ _ _
  · rw [trialMapZ_not h, trialMapZ_not h]

/-- The trial with the new clause, without its field, is a Borel function of the paths and the rays, up to a null set. -/
theorem trialZ_factor (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u)
    (J : Measure DirectedPair) (hJ : J = P) (e : Exp) (S : Source p J e) (δ : Decor) (hm : ∀ e, Measurable (δ e))
    (hf : Measurable δ.field) (D : ℝ) :
    ∃ d : DirectedPair × (Ray × Ray) → OuterTrial, Measurable d ∧
      ∀ᵐ ω ∂ S.μ, withField 0 (S.trialZ δ u D ω) = d (S.X ω, S.Γ ω) := by
  subst J
  have : IsProbabilityMeasure P := hP.1
  obtain ⟨κ, hκm, hκ⟩ := kernel_of_source halfRayConv hp S
  obtain ⟨f, hfm, hfe⟩ := trialMapZ_aem u hu ⟨hp, hP, hκm, hκ⟩ δ hm hf D
  have hne : (volume.restrict (Ioo (0:ℝ) 1)) ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero]; simp
  have h1 := Measure.ae_ae_of_ae_prod ((Measure.measurePreserving_swap (μ := volume.restrict (Ioo (0:ℝ) 1))
    (ν := P ⊗ₘ κ)).quasiMeasurePreserving.ae hfe)
  have : (ae (volume.restrict (Ioo (0:ℝ) 1))).NeBot := ae_neBot.2 hne
  obtain ⟨v, hv⟩ := h1.exists
  refine ⟨fun q => withField 0 (f (q, v)), measurable_withField measurable_const (hfm.comp (measurable_id.prodMk measurable_const)), ?_⟩
  rw [← source_law S hκ] at hv
  filter_upwards [ae_of_ae_map (S.hX.prodMk S.hΓ) hv] with ω hω
  have h2 : trialMapZ e δ u D (S.X ω) (S.Γ ω) v = f ((S.X ω, S.Γ ω), v) := hω
  rw [← h2]
  exact withField_trialMapZ e δ u D _ _ _ _

end IGBlueprint.E3
