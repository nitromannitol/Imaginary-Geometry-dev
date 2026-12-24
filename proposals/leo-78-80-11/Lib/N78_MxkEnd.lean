import IGBlueprint.Lib.N78_MxkDom
import IGBlueprint.Lib.N78_Dec
import IGBlueprint.Lib.N81_2FinGroA

/-!
# Node 78.1: `success_dom`

All sources of one experiment have one law of paths, rays and mark (`source_triple`), and a trial map which is a.e. measurable on one source is so for this
law (`trial_transfer`), hence on every source. On success the trial depends on the modulus only through the cut level, and the level is read from the
observation of the trial (`trial_same`). So `count_dom` gives countably many moduli for each of the countably many experiments.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mxk

open IGBlueprint IGBlueprint.Lib IGBlueprint.E3

/-- The paths, the rays and the mark of a sample. -/
abbrev Triple := (DirectedPair × (Ray × Ray)) × ℝ

/-- The trial as a function of the paths, the rays and the mark. -/
def onTriple (e : Exp) (δ : Decor) (u D : ℝ) (z : Triple) : OuterTrial := trialMap e δ u D z.1.1 z.1.2 z.2

variable {p : PairParameters} {P : Measure DirectedPair} {e : Exp} {δ : Decor} {u : ℝ}

/-- The sample of a source. -/
def sample (S : Source p P e) (ω : S.Ω) : Triple := ((S.X ω, S.Γ ω), S.U ω)

theorem sample_aem (S : Source p P e) : AEMeasurable (sample S) S.μ := (S.hX.prodMk S.hΓ).prodMk S.hU

/-- The level of the cut and the success are read from the trial; two trials with one level are equal. -/
theorem trial_same {D D' : ℝ} {k : ℕ} {z : Triple}
    (h : (onTriple e δ u D z).test = true ∧ cutLevel u D (onTriple e δ u D z).observation = k)
    (h' : (onTriple e δ u D' z).test = true ∧ cutLevel u D' (onTriple e δ u D' z).observation = k) :
    onTriple e δ u D z = onTriple e δ u D' z := by
  have key : ∀ E : ℝ, (onTriple e δ u E z).test = true ∧ cutLevel u E (onTriple e δ u E z).observation = k →
      onTriple e δ u E z = goodTrial e δ (cut (obs e δ z.1.1 z.1.2) z.1.1 (u - (k : ℝ))) z.1.1 z.1.2 z.2 := by
    rintro E ⟨h1, h2⟩
    by_cases hs : Succeeds e δ u E z.1.1 z.1.2
    · have h3 : onTriple e δ u E z =
          goodTrial e δ (cut (obs e δ z.1.1 z.1.2) z.1.1 (u - (cutLevel u E (obs e δ z.1.1 z.1.2) : ℝ))) z.1.1 z.1.2 z.2 := dite_eq_left hs
      rw [h3] at h2
      have h4 : cutLevel u E (obs e δ z.1.1 z.1.2) = k := h2
      rw [h3, h4]
    · have h3 : onTriple e δ u E z = badTrial e δ z.1.1 z.1.2 := dite_eq_right hs
      rw [h3] at h1
      exact absurd h1 Bool.false_ne_true
  rw [key D h, key D' h']

/-- The law of the sample, from the kernel of the auxiliaries. -/
theorem source_triple [IsProbabilityMeasure P] (S : Source p P e) {κ : Kernel DirectedPair (Ray × Ray)} [IsMarkovKernel κ]
    (hκ : ∀ᵐ x ∂P, κ x = (auxLaw p e x false).prod (auxLaw p e x true)) :
    S.μ.map (sample S) = (P ⊗ₘ κ).prod (volume.restrict (Ioo (0:ℝ) 1)) := by
  have h := S.noise
  rw [source_law S hκ] at h
  exact h

/-- **From one source to the law.** -/
theorem trial_transfer (hp : p.good) (hP : OrderedResampling p P) (S : Source p P e) {κ : Kernel DirectedPair (Ray × Ray)} [IsMarkovKernel κ]
    (hκ : ∀ᵐ x ∂P, κ x = (auxLaw p e x false).prod (auxLaw p e x true)) {D : ℝ} (h : AEMeasurable (S.trial δ u D) S.μ) :
    AEMeasurable (onTriple e δ u D) (S.μ.map (sample S)) := by
  have : IsProbabilityMeasure P := hP.1
  have hC : StandardBorelSpace Curve := N56_3Fin.borel_curve
  have h1 : StandardBorelSpace (Curve × Curve) := StandardBorelSpace.prod
  have h2 : StandardBorelSpace ((Curve × Curve) × RayCodes) := StandardBorelSpace.prod
  have h3 : StandardBorelSpace (((Curve × Curve) × RayCodes) × ℝ) := StandardBorelSpace.prod
  have h4 : StandardBorelSpace OuterTrial := QMeas.trial_standard
  have h5 : Nonempty OuterTrial := ⟨badTrial e δ Classical.ofNonempty Classical.ofNonempty⟩
  let c : Triple → ((Curve × Curve) × RayCodes) × ℝ := fun z => ((z.1.1, rayCode z.1.2), z.2)
  let d : ((Curve × Curve) × RayCodes) × ℝ → Triple := fun y => ((y.1.1, rayDecode y.1.2), y.2)
  have hc : Measurable c := (measurable_fst.fst.prodMk (measurable_rayCode.comp measurable_fst.snd)).prodMk measurable_snd
  have hs := sample_aem S
  have hb : ∀ᵐ z ∂S.μ.map (sample S), d (c z) = z := by
    rw [source_triple S hκ]
    have := N78_Dec.rays_back (e := e) (κ := κ) ⟨hp, hP, inferInstance, hκ⟩
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae this] with z hz
    exact Prod.ext (Prod.ext rfl hz) rfl
  have h6 : AEMeasurable (fun ω => (onTriple e δ u D ∘ d) (c (sample S ω))) S.μ := by
    refine h.congr ?_
    filter_upwards [ae_of_ae_map hs hb] with ω hω
    show onTriple e δ u D (sample S ω) = onTriple e δ u D (d (c (sample S ω)))
    rw [hω]
  have h7 := N79_1Rul.Law.aem_factor (hc.comp_aemeasurable hs) h6
  have h8 : S.μ.map (fun ω => c (sample S ω)) = (S.μ.map (sample S)).map c :=
    (AEMeasurable.map_map_of_aemeasurable hc.aemeasurable hs).symm
  have h9 : AEMeasurable (onTriple e δ u D ∘ d) ((S.μ.map (sample S)).map c) := by
    rw [← h8]; exact h7
  refine (h9.comp_measurable hc).congr ?_
  filter_upwards [hb] with z hz
  show onTriple e δ u D (d (c z)) = onTriple e δ u D z
  rw [hz]

/-- The law of the trial, from the law of the sample. -/
theorem trial_law (S : Source p P e) {D : ℝ} (h : AEMeasurable (onTriple e δ u D) (S.μ.map (sample S))) :
    S.R δ u D = (S.μ.map (sample S)).map (onTriple e δ u D) :=
  (AEMeasurable.map_map_of_aemeasurable h (sample_aem S)).symm

/-- **One experiment**: countably many moduli, on any one source. -/
theorem one_exp (hp : p.good) (hP : OrderedResampling p P) (S₀ : Source p P e)
    (hne : ∃ D : ℝ, AEMeasurable (S₀.trial δ u D) S₀.μ) :
    ∃ c : ℕ → ℕ → ℝ, (∀ k n, AEMeasurable (S₀.trial δ u (c k n)) S₀.μ) ∧ ∀ (S : Source p P e) (D : ℝ), AEMeasurable (S.trial δ u D) S.μ →
      ∀ B, MeasurableSet B → (∀ k n, onSuccess (S₀.R δ u (c k n)) B = 0) → onSuccess (S.R δ u D) B = 0 := by
  have : IsProbabilityMeasure P := hP.1
  obtain ⟨κ, hκm, hκ⟩ := kernel_of_source N78_TrlFin.halfRayConv hp S₀
  set ν := S₀.μ.map (sample S₀) with hν
  have hall : ∀ S : Source p P e, S.μ.map (sample S) = ν := fun S => by rw [hν, source_triple S hκ, source_triple S₀ hκ]
  let I := {D : ℝ // AEMeasurable (onTriple e δ u D) ν}
  have : Nonempty I := by
    obtain ⟨D, hD⟩ := hne
    exact ⟨⟨D, trial_transfer hp hP S₀ hκ hD⟩⟩
  have hobs : Measurable fun x : OuterTrial => x.observation := measurable_trial_coords.fst
  obtain ⟨c, hc⟩ := count_dom ν (fun i : I => onTriple e δ u i.1) (fun i => i.2) {x | x.test = true} measurableSet_trial_test
    (fun i k => {x | cutLevel u i.1 x.observation = k}) (fun i k => ((level_meas u i.1).comp hobs) (measurableSet_singleton k))
    (fun i x _ => mem_iUnion.2 ⟨_, rfl⟩) (fun i j k z h1 h2 => trial_same h1 h2)
  refine ⟨fun k n => (c k n).1, fun k n => (c k n).2.comp_aemeasurable (sample_aem S₀), fun S D hD B hB h0 => ?_⟩
  have h1 := trial_transfer hp hP S hκ hD
  have h2 := trial_law S h1
  rw [hall S] at h1 h2
  rw [h2]
  refine hc ⟨D, h1⟩ B hB fun k n => ?_
  have h3 := h0 k n
  rw [trial_law S₀ (c k n).2] at h3
  exact h3

end IGBlueprint.Lib.N78_Mxk

namespace IGBlueprint.E3

open IGBlueprint.Lib.N78_Mxk

variable (p : PairParameters) (P : Measure DirectedPair)

/-- Countably many success laws dominate all of them: the law of the sample is fixed by `J = P` and the experiment,
and the modulus enters the trial only through the cut level. -/
theorem success_dom (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (δ : Decor)
    (hm : ∀ e, Measurable (δ e)) (ht : TrueData p P δ) :
    ∃ R : ℕ → Measure OuterTrial,
      (∀ n, R n = 0 ∨ ∃ (J : Measure DirectedPair), J = P ∧ ∃ (e : Exp) (S : Source p J e) (D : ℝ),
        AEMeasurable (S.trial δ u D) S.μ ∧ R n = onSuccess (S.R δ u D)) ∧
      ∀ (J : Measure DirectedPair), (J = P) → ∀ (e : Exp) (S : Source p J e) (D : ℝ),
        AEMeasurable (S.trial δ u D) S.μ → onSuccess (S.R δ u D) ≪ Measure.sum R := by
  have key : ∀ e : Exp, ∃ Q : ℕ → ℕ → Measure OuterTrial,
      (∀ k n, Q k n = 0 ∨ ∃ (S : Source p P e) (D : ℝ), AEMeasurable (S.trial δ u D) S.μ ∧ Q k n = onSuccess (S.R δ u D)) ∧
      ∀ (S : Source p P e) (D : ℝ), AEMeasurable (S.trial δ u D) S.μ → ∀ B, MeasurableSet B → (∀ k n, Q k n B = 0) →
        onSuccess (S.R δ u D) B = 0 := by
    intro e
    by_cases h : ∃ (S : Source p P e) (D : ℝ), AEMeasurable (S.trial δ u D) S.μ
    · obtain ⟨S₀, hne⟩ := h
      obtain ⟨c, h1, h2⟩ := one_exp hp hP S₀ hne
      exact ⟨fun k n => onSuccess (S₀.R δ u (c k n)), fun k n => Or.inr ⟨S₀, c k n, h1 k n, rfl⟩, h2⟩
    · exact ⟨fun _ _ => 0, fun _ _ => Or.inl rfl, fun S D hD => absurd ⟨S, D, hD⟩ h⟩
  choose Q hQ hdom using key
  obtain ⟨g, hg⟩ := exists_surjective_nat (Exp × ℕ × ℕ)
  refine ⟨fun n => Q (g n).1 (g n).2.1 (g n).2.2, fun n => ?_, ?_⟩
  · rcases hQ (g n).1 (g n).2.1 (g n).2.2 with h | ⟨S, D, h1, h2⟩
    · exact Or.inl h
    · exact Or.inr ⟨P, rfl, _, S, D, h1, h2⟩
  · rintro J rfl e S D hD
    refine Measure.AbsolutelyContinuous.mk fun B hB h0 => hdom e S D hD B hB fun k n => ?_
    obtain ⟨m, hm'⟩ := hg (e, k, n)
    rw [Measure.sum_apply _ hB, ENNReal.tsum_eq_zero] at h0
    have h1 := h0 m
    rw [hm'] at h1
    exact h1

end IGBlueprint.E3
