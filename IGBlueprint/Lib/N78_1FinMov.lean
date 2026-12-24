import IGBlueprint.Lib.N78_1FinWrdB
import IGBlueprint.Lib.N78_CrsFin
import IGBlueprint.Lib.N78_TrlFin

/-! Node 78.1: the root of `moving_law` (`MovingLaw.lean` of the other group, l. 2126 to 2276 and 2303 to 2349, text and names unchanged). `trial_factor` and
`crossing_select` are proved (`N78_TrlFin`, `N78_CrsFin`); the open statements are hypotheses under their old names. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

section
variable (p : PairParameters)

/-- The coupling clause over (cut data, held crossing) and the independence of the held path give the law over (cut data,
held path, held crossing). -/
theorem movingLaw_of_cross (R : Measure OuterTrial) [IsFiniteMeasure R] (j : Bool)
    (ρ0 : Measure (AnnularCut × Curve)) [IsFiniteMeasure ρ0] (κ : AnnularCut × Curve → Measure Curve)
    (hκ : ∀ w, IsProbabilityMeasure (κ w))
    (hκm : AEMeasurable (fun w => (κ w).restrict (Tests w.1 w.2 (!j))) ρ0)
    (hlaw : ∀ (A : Set (AnnularCut × Curve)) (B : Set Curve), MeasurableSet A → MeasurableSet B →
      R {x | ((x.data, pr x.crossing j) ∈ A ∧ pr x.crossing (!j) ∈ B) ∧ x.test = true} =
        ∫⁻ w in A, κ w (B ∩ Tests w.1 w.2 (!j)) ∂ρ0)
    (hflow : ∀ᵐ w ∂ρ0, 0 < κ w (Tests w.1 w.2 (!j)) → FlowPart w.1 p w.2 (!j) (κ w))
    (h : AnnularCut × Curve → Curve) (hh : Measurable h)
    (hae : ∀ᵐ x ∂onSuccess R, h (x.data, pr x.full j) = pr x.crossing j)
    (hfree : ∀ K : AnnularCut × Curve → Measure Curve,
      Given (onSuccess R) (fun x => (x.data, pr x.crossing j)) (fun x => pr x.crossing (!j)) K →
      Given (onSuccess R) (fun x => (x.data, pr x.full j)) (fun x => pr x.crossing (!j)) (fun z => K (z.1, h z))) :
    ∃ ρ, MovingLaw p R j ρ κ := by
  set M := onSuccess R with hM
  have hMfin : IsFiniteMeasure M := by rw [hM]; unfold onSuccess; infer_instance
  set F : OuterTrial → AnnularCut × Curve := fun x => (x.data, pr x.crossing j) with hF
  set G : OuterTrial → Curve := fun x => pr x.crossing (!j) with hG
  have hFm : Measurable F := measurable_trial_data.prodMk ((measurable_pr j).comp measurable_trial_crossing)
  have hGm : Measurable G := (measurable_pr (!j)).comp measurable_trial_crossing
  set μT : AnnularCut × Curve → Measure Curve := fun w => (κ w).restrict (Tests w.1 w.2 (!j)) with hμT
  set m : AnnularCut × Curve → ℝ≥0∞ := fun w => μT w univ with hm
  have hmm : AEMeasurable m ρ0 := (Measure.measurable_coe MeasurableSet.univ).comp_aemeasurable hκm
  have hm1 : ∀ w, m w ≠ ∞ := fun w => by
    have := hκ w
    exact measure_ne_top ((κ w).restrict _) _
  set K : AnnularCut × Curve → Measure Curve := fun w =>
    if m w = 0 then Measure.dirac default else (m w)⁻¹ • μT w with hK
  have hKm : AEMeasurable K ρ0 := by
    refine ⟨fun w => if hmm.mk m w = 0 then Measure.dirac default else (hmm.mk m w)⁻¹ • hκm.mk μT w,
      Measurable.ite (hmm.measurable_mk (measurableSet_singleton 0)) measurable_const ?_, ?_⟩
    · refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
      exact hmm.measurable_mk.inv.mul ((Measure.measurable_coe hB).comp hκm.measurable_mk)
    · filter_upwards [hmm.ae_eq_mk, hκm.ae_eq_mk] with w h1 h2
      simp only [hK, h1, h2]
  have hKp : ∀ w, IsProbabilityMeasure (K w) := fun w => by
    simp only [hK]
    split_ifs with h0
    · infer_instance
    · refine ⟨?_⟩
      rw [Measure.smul_apply, smul_eq_mul]
      exact ENNReal.inv_mul_cancel h0 (hm1 w)
  have hmK : ∀ w (B : Set Curve), MeasurableSet B → m w * K w B = κ w (B ∩ Tests w.1 w.2 (!j)) := by
    intro w B hB
    rw [← Measure.restrict_apply hB]
    show m w * K w B = μT w B
    by_cases h0 : m w = 0
    · rw [h0, zero_mul]
      exact (le_antisymm (h0 ▸ measure_mono (subset_univ B)) zero_le).symm
    · simp only [hK, if_neg h0, Measure.smul_apply, smul_eq_mul]
      rw [← mul_assoc, ENNReal.mul_inv_cancel h0 (hm1 w), one_mul]
  have hMapply : ∀ s : Set OuterTrial, M s = R (s ∩ {x | x.test = true}) := fun s => by
    rw [hM]; exact Measure.restrict_apply' measurableSet_trial_test
  have hlawF : M.map F = ρ0.withDensity m := by
    refine Measure.ext fun A hA => ?_
    rw [Measure.map_apply hFm hA, hMapply, withDensity_apply _ hA]
    have h1 := hlaw A univ hA MeasurableSet.univ
    simp only [mem_univ, and_true, univ_inter] at h1
    refine h1.trans (lintegral_congr fun w => ?_)
    show κ w (Tests w.1 w.2 (!j)) = (κ w).restrict (Tests w.1 w.2 (!j)) univ
    rw [Measure.restrict_apply_univ]
  have hacF : M.map F ≪ ρ0 := hlawF ▸ withDensity_absolutelyContinuous ρ0 m
  have hGiven : Given M F G K := by
    refine ⟨hFm.aemeasurable, hGm.aemeasurable, hKm.mono_ac hacF, ae_of_all _ hKp, fun A B hA hB => ?_⟩
    have hKB : AEMeasurable (fun w => K w B) (M.map F) :=
      (Measure.measurable_coe hB).comp_aemeasurable (hKm.mono_ac hacF)
    rw [hMapply]
    refine (hlaw A B hA hB).trans ?_
    have h2 : ∫⁻ x in F ⁻¹' A, K (F x) B ∂ M = ∫⁻ w in A, K w B ∂ M.map F := by
      rw [Measure.restrict_map hFm hA]
      refine (lintegral_map' (f := fun w => K w B) ?_ hFm.aemeasurable).symm
      rw [← Measure.restrict_map hFm hA]
      exact hKB.restrict
    rw [h2, hlawF, restrict_withDensity hA,
      lintegral_withDensity_eq_lintegral_mul₀ (g := fun w => K w B) hmm.restrict
        (((Measure.measurable_coe hB).comp_aemeasurable hKm).restrict)]
    exact lintegral_congr fun w => (hmK w B hB).symm
  have hfull := hfree K hGiven
  set Q : Seen → AnnularCut × Curve := fun z => (z.1, z.2.2) with hQ
  have hQm : Measurable Q := measurable_fst.prodMk measurable_snd.snd
  set L := M.map (seenOf j) with hL
  have hLQ : L.map Q = M.map F := by
    rw [hL, Measure.map_map hQm (measurable_seenOf j)]; rfl
  set w : Seen → ℝ≥0∞ := fun z => (m (Q z))⁻¹ with hw
  have hmL : AEMeasurable (fun z => m (Q z)) L :=
    (hmm.mono_ac (hLQ ▸ hacF)).comp_measurable hQm
  have hwm : AEMeasurable w L := hmL.inv
  refine ⟨L.withDensity w, ?_, hκ, ?_, fun A B hA hB => ?_, ?_⟩
  · refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have h1 : ∫⁻ z, w z ∂ L = ∫⁻ q, (m q)⁻¹ ∂ M.map F := by
      rw [← hLQ]
      exact (lintegral_map' (by rw [hLQ]; exact (hmm.mono_ac hacF).inv) hQm.aemeasurable).symm
    rw [h1, hlawF, lintegral_withDensity_eq_lintegral_mul₀ (g := fun q => (m q)⁻¹) hmm hmm.inv]
    refine lt_of_le_of_lt (lintegral_mono (g := fun _ => 1) fun q => ?_) ?_
    · exact ENNReal.mul_inv_le_one _
    · simpa using measure_lt_top ρ0 univ
  · have hac : (L.withDensity w).map Q ≪ ρ0 :=
      (((withDensity_absolutelyContinuous L w).map hQm).trans (by rw [hLQ])).trans hacF
    exact hκm.mono_ac hac
  · set A' : Set (AnnularCut × Curve) := {a | (a.1, a.2, h a) ∈ A} with hA'
    have hA'm : MeasurableSet A' := (measurable_fst.prodMk (measurable_snd.prodMk hh)) hA
    have hseen : ∀ᵐ x ∂ M, (x ∈ (fun x => (x.data, pr x.full j)) ⁻¹' A') = (x ∈ seenOf j ⁻¹' A) := by
      filter_upwards [hae] with x hx
      show ((x.data, pr x.full j, h (x.data, pr x.full j)) ∈ A) = ((x.data, pr x.full j, pr x.crossing j) ∈ A)
      rw [hx]
    have h1 : R {x | (seenOf j x ∈ A ∧ pr x.crossing (!j) ∈ B) ∧ x.test = true} =
        M {x | (x.data, pr x.full j) ∈ A' ∧ G x ∈ B} := by
      rw [hMapply]
      refine measure_congr ?_
      filter_upwards [(ae_restrict_iff' measurableSet_trial_test).1 hae] with x hx
      refine propext ⟨fun ⟨⟨a, b⟩, t⟩ => ⟨⟨?_, b⟩, t⟩, fun ⟨⟨a, b⟩, t⟩ => ⟨⟨?_, b⟩, t⟩⟩
      · show (x.data, pr x.full j, h (x.data, pr x.full j)) ∈ A
        rw [hx t]; exact a
      · have a' : (x.data, pr x.full j, h (x.data, pr x.full j)) ∈ A := a
        rw [hx t] at a'; exact a'
    rw [h1, hfull.2.2.2.2 A' B hA'm hB]
    have h2 : ∫⁻ x in (fun x => (x.data, pr x.full j)) ⁻¹' A', K (x.data, h (x.data, pr x.full j)) B ∂ M =
        ∫⁻ x in seenOf j ⁻¹' A, K (F x) B ∂ M := by
      rw [Measure.restrict_congr_set (Filter.eventuallyEq_set.2 (hseen.mono fun x hx => Iff.of_eq hx))]
      refine lintegral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [hae] with x hx
      rw [hx]
    have hKQ : AEMeasurable (fun z => K (Q z) B) L :=
      ((Measure.measurable_coe hB).comp_aemeasurable (hKm.mono_ac (hLQ ▸ hacF))).comp_measurable hQm
    have h3 : ∫⁻ x in seenOf j ⁻¹' A, K (F x) B ∂ M = ∫⁻ z in A, K (Q z) B ∂ L := by
      rw [hL, Measure.restrict_map (measurable_seenOf j) hA]
      refine (lintegral_map' (f := fun z => K (Q z) B) ?_ (measurable_seenOf j).aemeasurable).symm
      rw [← Measure.restrict_map (measurable_seenOf j) hA]
      exact hKQ.restrict
    rw [h2, h3, restrict_withDensity hA]
    have hκB : ∀ z : Seen, κ (z.1, z.2.2) (B ∩ Tests z.1 z.2.2 (!j)) = m (Q z) * K (Q z) B :=
      fun z => (hmK (Q z) B hB).symm
    simp only [hκB]
    have hpos : ∀ᵐ z ∂ L, m (Q z) ≠ 0 := by
      have h4 : ∀ᵐ q ∂ M.map F, m q ≠ 0 := by
        rw [hlawF]
        exact (ae_withDensity_iff' hmm).2 (ae_of_all _ fun q hq => hq)
      exact ae_of_ae_map hQm.aemeasurable (hLQ ▸ h4)
    rw [lintegral_withDensity_eq_lintegral_mul₀ (g := fun z => m (Q z) * K (Q z) B) hwm.restrict
      ((hmL.restrict).mul hKQ.restrict)]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hpos] with z hz
    show K (Q z) B = (m (Q z))⁻¹ * (m (Q z) * K (Q z) B)
    rw [← mul_assoc, ENNReal.inv_mul_cancel hz (hm1 _), one_mul]
  · have hac : (L.withDensity w).map Q ≪ ρ0 :=
      (((withDensity_absolutelyContinuous L w).map hQm).trans (by rw [hLQ])).trans hacF
    exact hac.ae_le hflow

end

/-! ### The open pieces -/

/-- **Open.** The words of `decor_exists`. -/
def DecorExists : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair) (hp : p.good) (hP : OrderedResampling p P),
    ∃ δ : Decor, (∀ e, Measurable (δ e)) ∧ Measurable δ.field ∧ TrueData p P δ

/-- **Open.** The words of `goodOn_of_trueData`. -/
def GoodOnTrue : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair) (hp : p.good) (hP : OrderedResampling p P) (δ : Decor) (h : TrueData p P δ),
    GoodOn p P δ

/-- **Open.** The words of `cross_law`. -/
def CrossLaw : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair) (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (δ : Decor)
    (hm : ∀ e, Measurable (δ e)) (hf : Measurable δ.field) (ht : TrueData p P δ),
    ∀ (J : Measure DirectedPair), (J = P) → ∀ (e : Exp) (S : Source p J e) (D : ℝ),
        AEMeasurable (S.trial δ u D) S.μ → ∀ j : Bool,
          ∃ (ρ0 : Measure (AnnularCut × Curve)) (κ : AnnularCut × Curve → Measure Curve),
            IsFiniteMeasure ρ0 ∧ (∀ w, IsProbabilityMeasure (κ w)) ∧
            AEMeasurable (fun w => (κ w).restrict (Tests w.1 w.2 (!j))) ρ0 ∧
            (∀ (A : Set (AnnularCut × Curve)) (B : Set Curve), MeasurableSet A → MeasurableSet B →
              (S.R δ u D) {x | ((x.data, pr x.crossing j) ∈ A ∧ pr x.crossing (!j) ∈ B) ∧ x.test = true} =
                ∫⁻ w in A, κ w (B ∩ Tests w.1 w.2 (!j)) ∂ρ0) ∧
            ∀ᵐ w ∂ρ0, 0 < κ w (Tests w.1 w.2 (!j)) → FlowPart w.1 p w.2 (!j) (κ w)

/-- **Open.** The words of `held_free`. -/
def HeldFree : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair) (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (δ : Decor)
    (hm : ∀ e, Measurable (δ e)) (hf : Measurable δ.field) (ht : TrueData p P δ) (J : Measure DirectedPair)
    (hJ : J = P) (e : Exp) (S : Source p J e) (D : ℝ) (hA : AEMeasurable (S.trial δ u D) S.μ) (j : Bool),
    ∃ h : AnnularCut × Curve → Curve, Measurable h ∧
      (∀ᵐ x ∂onSuccess (S.R δ u D), h (x.data, pr x.full j) = pr x.crossing j) ∧
      ∀ K : AnnularCut × Curve → Measure Curve,
        Given (onSuccess (S.R δ u D)) (fun x => (x.data, pr x.crossing j)) (fun x => pr x.crossing (!j)) K →
        Given (onSuccess (S.R δ u D)) (fun x => (x.data, pr x.full j)) (fun x => pr x.crossing (!j))
          (fun z => K (z.1, h z))

section
variable (decor_exists : DecorExists) (cross_law : CrossLaw)
include decor_exists cross_law
variable (p : PairParameters) (P : Measure DirectedPair)

/-- The decoration and the coupling clause, together. -/
theorem decor_cross (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) :
    ∃ δ : Decor, (∀ e, Measurable (δ e)) ∧ Measurable δ.field ∧ TrueData p P δ ∧
      ∀ (J : Measure DirectedPair), (J = P) → ∀ (e : Exp) (S : Source p J e) (D : ℝ),
        AEMeasurable (S.trial δ u D) S.μ → ∀ j : Bool,
          ∃ (ρ0 : Measure (AnnularCut × Curve)) (κ : AnnularCut × Curve → Measure Curve),
            IsFiniteMeasure ρ0 ∧ (∀ w, IsProbabilityMeasure (κ w)) ∧
            AEMeasurable (fun w => (κ w).restrict (Tests w.1 w.2 (!j))) ρ0 ∧
            (∀ (A : Set (AnnularCut × Curve)) (B : Set Curve), MeasurableSet A → MeasurableSet B →
              (S.R δ u D) {x | ((x.data, pr x.crossing j) ∈ A ∧ pr x.crossing (!j) ∈ B) ∧ x.test = true} =
                ∫⁻ w in A, κ w (B ∩ Tests w.1 w.2 (!j)) ∂ρ0) ∧
            ∀ᵐ w ∂ρ0, 0 < κ w (Tests w.1 w.2 (!j)) → FlowPart w.1 p w.2 (!j) (κ w) := by
  obtain ⟨δ, hm, hf, ht⟩ := decor_exists p P hp hP
  exact ⟨δ, hm, hf, ht, cross_law p P hp hP u hu δ hm hf ht⟩

end

section
variable (decor_exists : DecorExists) (cross_law : CrossLaw) (goodOn_of_trueData : GoodOnTrue) (held_free : HeldFree)
include decor_exists cross_law goodOn_of_trueData held_free
variable (p : PairParameters) (P : Measure DirectedPair)

/-- `moving_law` of PiecesDom.lean, word for word, from the pieces. -/
theorem moving_law_of_pieces (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) :
    ∃ δ : Decor, (∀ e, Measurable (δ e)) ∧ Measurable δ.field ∧ GoodOn p P δ ∧
      ∃ g : AnnularCut × DirectedPair → DirectedPair, Measurable g ∧
        ∀ (J : Measure DirectedPair), (J = P) → ∀ (e : Exp) (S : Source p J e) (D : ℝ),
          AEMeasurable (S.trial δ u D) S.μ →
          (∀ᵐ x ∂onSuccess (S.R δ u D), x.observation = x.data.outer ∧ x.crossing = g (x.data, x.full)) ∧
          (∃ d : DirectedPair × (Ray × Ray) → OuterTrial, Measurable d ∧
            ∀ᵐ ω ∂ S.μ, withField 0 (S.trial δ u D ω) = d (S.X ω, S.Γ ω)) ∧
          ∀ j : Bool, ∃ ρ κ, MovingLaw p (S.R δ u D) j ρ κ := by
  obtain ⟨δ, hm, hf, ht, hcross⟩ := decor_cross decor_exists cross_law p P hp hP u hu
  obtain ⟨g, hgm, hsel⟩ := crossing_select p P hp hP u hu
  refine ⟨δ, hm, hf, goodOn_of_trueData p P hp hP δ ht, g, hgm, fun J hJ e S D hA => ⟨hsel δ hm hf ht J hJ e S D hA,
    trial_factor p P hp hP u hu J hJ e S δ hm hf D, fun j => ?_⟩⟩
  obtain ⟨ρ0, κ, hρ, hκ, hκm, hlaw, hflow⟩ := hcross J hJ e S D hA j
  obtain ⟨h, hh, hae, hfree⟩ := held_free p P hp hP u hu δ hm hf ht J hJ e S D hA j
  have : IsFiniteMeasure (S.R δ u D) := by unfold Source.R; infer_instance
  obtain ⟨ρ, h'⟩ := movingLaw_of_cross p (S.R δ u D) j ρ0 κ hκ hκm hlaw hflow h hh hae hfree
  exact ⟨ρ, κ, h'⟩

end

end IGBlueprint.E3
