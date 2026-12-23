import IGBlueprint.Lib.N40_4FinTlt
import IGBlueprint.Lib.N29_8PlaneFib
import IGBlueprint.Lib.N32_3FinBase
import IGBlueprint.Lib.N42_1FinCond

/-!
# Node 40.4: a Green law on an event and in the fibres

`Rdb m E R`: on the event `E` the map `R` is read by `m`. `green_loc`: a Green law given a code is a Green law given another code
which agrees with the first one on an event; off the event the field is put to zero. `green_given`: a Green law given `(R, c)` is
a Green law given `c` for almost all conditional laws given `R`. `rd_of_det`: a map which is determined pointwise by a code on a
set of full measure is read by the code.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N29_8Plane

variable {Ω X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

/-- On the event `E` the map `R` is read by `m`. -/
def Rdb (m : MeasurableSpace Ω) (E : Set Ω) (R : Ω → X) : Prop := ∀ B, MeasurableSet B → MeasurableSet[m] (E ∩ R ⁻¹' B)

theorem Rdb.ev {m : MeasurableSpace Ω} {E : Set Ω} {R : Ω → X} (h : Rdb m E R) : MeasurableSet[m] E := by
  have := h univ MeasurableSet.univ
  rwa [preimage_univ, inter_univ] at this

theorem Rdb.prod {m : MeasurableSpace Ω} {E : Set Ω} {R : Ω → X} {R' : Ω → Y} (h : Rdb m E R) (h' : Rdb m E R') :
    Rdb m E fun ω => (R ω, R' ω) := by
  intro B hB
  induction B, hB using MeasurableSpace.induction_on_inter generateFrom_prod.symm isPiSystem_prod with
  | empty => rw [preimage_empty, inter_empty]; exact MeasurableSet.empty
  | basic t ht =>
    obtain ⟨A, hA, C, hC, rfl⟩ := ht
    have e : E ∩ (fun ω => (R ω, R' ω)) ⁻¹' A ×ˢ C = (E ∩ R ⁻¹' A) ∩ (E ∩ R' ⁻¹' C) := by
      ext ω; simp only [mem_inter_iff, mem_preimage, mem_prod]; tauto
    rw [e]; exact (h A hA).inter (h' C hC)
  | compl t _ ht =>
    have e : E ∩ (fun ω => (R ω, R' ω)) ⁻¹' tᶜ = E \ (E ∩ (fun ω => (R ω, R' ω)) ⁻¹' t) := by
      ext ω; simp only [mem_inter_iff, mem_preimage, mem_compl_iff, Set.mem_sdiff]; tauto
    rw [e]; exact h.ev.diff ht
  | iUnion f _ _ hf =>
    rw [preimage_iUnion, inter_iUnion]; exact MeasurableSet.iUnion hf

theorem Rdb.comp {m : MeasurableSpace Ω} {E : Set Ω} {R : Ω → X} (h : Rdb m E R) {f : X → Y} (hf : Measurable f) :
    Rdb m E fun ω => f (R ω) := fun _ hB => h _ (hf hB)

variable [mΩ : MeasurableSpace Ω] {P : Measure Ω}

theorem Rdb.congr {F : Ω → X} {E : Set Ω} {R R' : Ω → Y} (h : Rdb (readSigma P F) E R) (hR : Measurable R') (hE : MeasurableSet E)
    (he : ∀ᵐ ω ∂P, ω ∈ E → R' ω = R ω) : Rdb (readSigma P F) E R' := by
  intro B hB
  obtain ⟨-, C, hC, h1⟩ := mem_readSigma.1 (h B hB)
  refine mem_readSigma.2 ⟨hE.inter (hR hB), C, hC, ?_⟩
  filter_upwards [h1, he] with ω a b
  rw [← a]
  exact and_congr_right fun hω => by rw [mem_preimage, mem_preimage, b hω]

theorem rd_self {F : Ω → X} (hF : Measurable F) {E : Set Ω} (hE : MeasurableSet[readSigma P F] E) : Rdb (readSigma P F) E F := fun B hB =>
  hE.inter (mem_readSigma.2 ⟨hF hB, B, hB, ae_of_all _ fun _ => Iff.rfl⟩)

/-- Events read by a code which is itself read on `E`. -/
theorem Rdb.sub {F : Ω → X} {F' : Ω → Y} {E : Set Ω} (h : Rdb (readSigma P F) E F') {s : Set Ω}
    (hs : MeasurableSet[readSigma P F'] s) : MeasurableSet[readSigma P F] (E ∩ s) := by
  obtain ⟨h1, B, hB, h2⟩ := mem_readSigma.1 hs
  obtain ⟨-, C, hC, h3⟩ := mem_readSigma.1 (h B hB)
  refine mem_readSigma.2 ⟨(N42_1Fin.readSigma_le _ _ h.ev).inter h1, C, hC, ?_⟩
  filter_upwards [h2, h3] with ω a b
  rw [← b]
  exact and_congr_right fun _ => a

open Classical in
/-- **A Green law on an event.** -/
theorem green_loc [IsFiniteMeasure P] {F : Ω → X} {F' : Ω → Y} {E : Set Ω} (h1 : Rdb (readSigma P F) E F') (h2 : Rdb (readSigma P F') E F)
    {D : Ω → PlaneField} (hD : AEMeasurable D P) {A : Ω → Set ℂ} (h : GreenGiven P (readSigma P F) D (fun _ => 0) A) :
    GreenGiven P (readSigma P F') (fun ω => if ω ∈ E then D ω else 0) (fun _ => 0) fun ω => if ω ∈ E then A ω else ∅ := by
  have l1 := N42_1Fin.readSigma_le (P := P) F
  have l2 := N42_1Fin.readSigma_le (P := P) F'
  refine ⟨aemeasurable_const, fun B hB => ⟨(fun _ => 0) ⁻¹' B, measurable_const hB, ae_of_all _ fun x => Iff.rfl⟩, fun φ => ?_⟩
  have hE : MeasurableSet E := l1 _ h1.ev
  have hi : Integrable (fun ω => cis (D ω φ)) P :=
    N42_1Fin.integrable_cis ((LQGMetric.measurable_distOn_apply φ).comp_aemeasurable hD).aestronglyMeasurable
  have e0 : (fun ω => cis ((if ω ∈ E then D ω else 0) φ)) = E.indicator (fun ω => cis (D ω φ)) + Eᶜ.indicator fun _ => (1 : ℂ) := by
    funext ω
    by_cases hω : ω ∈ E
    · simp [hω]
    · simp only [Pi.add_apply, indicator_of_notMem hω, indicator_of_mem (mem_compl hω), ite_eq_right hω, zero_add]
      show cis ((0 : PlaneField) φ) = 1
      simp [cis]
  have k1 := condExp_ae_eq_restrict_of_measurableSpace_eq_on (f := fun ω => cis (D ω φ)) (μ := P) l1 l2 h1.ev (fun t => ⟨fun ht => by
    have := h2.sub ht
    rwa [← inter_assoc, inter_self] at this, fun ht => by
    have := h1.sub ht
    rwa [← inter_assoc, inter_self] at this⟩)
  have k2 := condExp_indicator (m := readSigma P F') hi h2.ev
  have k3 : condExp (readSigma P F') P (Eᶜ.indicator fun _ => (1 : ℂ)) = Eᶜ.indicator fun _ => (1 : ℂ) :=
    condExp_of_stronglyMeasurable l2 (stronglyMeasurable_const.indicator h2.ev.compl) ((integrable_const _).indicator hE.compl)
  have k4 := condExp_add (m := readSigma P F') (hi.indicator hE) ((integrable_const (1 : ℂ)).indicator hE.compl)
  rw [e0]
  filter_upwards [k4, k2, (ae_restrict_iff' hE).1 k1, h.2.2 φ] with ω a4 a2 a1 a0
  rw [a4, Pi.add_apply, a2, k3]
  by_cases hω : ω ∈ E
  · rw [indicator_of_mem hω, indicator_of_notMem (notMem_compl_iff.2 hω), add_zero, ← a1 hω, a0, ite_eq_left hω]
  · rw [indicator_of_notMem hω, indicator_of_mem (mem_compl hω), zero_add, ite_eq_right hω, greenCov_empty]
    show (1 : ℂ) = charGaussian ((0 : PlaneField) φ) 0
    simp [charGaussian]

/-- **A map which is determined by a code is read by it.** -/
theorem rd_of_det [IsFiniteMeasure P] [StandardBorelSpace Ω] [StandardBorelSpace X] {c : Ω → X} (hc : Measurable c) {R : Ω → Y}
    (hR : Measurable R) {E : Set Ω} (hE : MeasurableSet E) {q : Ω → Prop} (hq : ∀ᵐ ω ∂P, q ω)
    (h : ∀ ω ω', q ω → q ω' → ω ∈ E → c ω = c ω' → ω' ∈ E ∧ R ω = R ω') : Rdb (readSigma P c) E R := by
  intro B hB
  set N : Set Ω := (toMeasurable P {ω | ¬ q ω})ᶜ with hNd
  have hNm : MeasurableSet N := (measurableSet_toMeasurable _ _).compl
  have hN0 : ∀ᵐ ω ∂P, ω ∈ N := by
    refine ae_iff.2 ?_
    show P Nᶜ = 0
    rw [hNd, compl_compl, measure_toMeasurable]; exact ae_iff.1 hq
  have hN : ∀ ω ∈ N, q ω := fun ω hω => by
    by_contra h; exact hω (subset_toMeasurable _ _ h)
  let _ := upgradeStandardBorel X
  set S : Set Ω := E ∩ R ⁻¹' B with hS
  have hSm : MeasurableSet S := hE.inter (hR hB)
  obtain ⟨C, h1, h2, hC⟩ := ((hNm.inter hSm).analyticSet_image hc).measurablySeparable ((hNm.diff hSm).analyticSet_image hc) (by
    rw [Set.disjoint_left]
    rintro _ ⟨ω, ⟨a1, a2⟩, rfl⟩ ⟨ω', ⟨b1, b2⟩, he⟩
    obtain ⟨d1, d2⟩ := h ω ω' (hN ω a1) (hN ω' b1) a2.1 he.symm
    exact b2 ⟨d1, by rw [mem_preimage, ← d2]; exact a2.2⟩)
  refine mem_readSigma.2 ⟨hSm, C, hC, ?_⟩
  filter_upwards [hN0] with ω hω
  refine ⟨fun hs => h1 ⟨ω, ⟨hω, hs⟩, rfl⟩, fun hs => ?_⟩
  by_contra hn
  exact Set.disjoint_left.1 h2 ⟨ω, ⟨hω, hn⟩, rfl⟩ hs

/-- **A Green law under a map.** -/
theorem green_pull {Ω' : Type} [MeasurableSpace Ω'] [IsFiniteMeasure P] {J : Measure Ω'} {Φ : Ω → Ω'} (hΦ : AEMeasurable Φ P)
    (hJ : P.map Φ = J) (hP : StdAe P) (hJs : StdAe J) {F : Ω' → X} (hF : AEMeasurable F J) {D : Ω' → PlaneField} (hD : AEMeasurable D J)
    {A : Ω' → Set ℂ} (h : GreenGiven P (readSigma P fun x => F (Φ x)) (fun x => D (Φ x)) (fun _ => 0) fun x => A (Φ x)) :
    GreenGiven J (readSigma J F) D (fun _ => 0) A := by
  have hfin : IsFiniteMeasure J := by rw [← hJ]; infer_instance
  refine ⟨aemeasurable_const, fun B hB => ⟨(fun _ => 0) ⁻¹' B, measurable_const hB, ae_of_all _ fun x => Iff.rfl⟩, fun φ => ?_⟩
  have hi : Integrable (fun ω => cis (D ω φ)) J :=
    N42_1Fin.integrable_cis ((LQGMetric.measurable_distOn_apply φ).comp_aemeasurable hD).aestronglyMeasurable
  have h1 := N32_3Fin.condExp_pull hΦ hJ hF hi
  have h2 : ∀ᵐ x ∂P, condExp (readSigma J F) J (fun ω => cis (D ω φ)) (hΦ.mk Φ x) =
      charGaussian ((0 : PlaneField) φ) (greenCov (A (hΦ.mk Φ x)) φ φ) := by
    filter_upwards [h1, h.2.2 φ, hΦ.ae_eq_mk] with x a b c
    rw [← c]; exact a.trans b
  have e : P.map (hΦ.mk Φ) = J := by rw [← hJ]; exact Measure.map_congr (hΦ.ae_eq_mk.mono fun _ h => h.symm)
  have h3 := ae_map_of_ae' hΦ.measurable_mk hP (by rw [e]; exact hJs)
    (p := fun y => condExp (readSigma J F) J (fun ω => cis (D ω φ)) y = charGaussian ((0 : PlaneField) φ) (greenCov (A y) φ φ)) h2
  rwa [e] at h3

/-- **A Green law in the fibres of a conditional law.** -/
theorem green_given [Nonempty Ω] [StandardBorelSpace Ω] [IsProbabilityMeasure P] {R : Ω → X} {k : X → Measure Ω}
    (hk : Given P R id k) (hRs : StdAe (P.map R)) [StandardBorelSpace Y] {c : Ω → Y} (hc : AEMeasurable c P)
    {D : Ω → PlaneField} (hD : AEMeasurable D P) {A : Ω → Set ℂ} (hA : ∀ᵐ ω ∂P, Hol (A ω))
    (h : GreenGiven P (readSigma P fun ω => (R ω, c ω)) D (fun _ => 0) A) :
    ∀ᵐ r ∂P.map R, GreenGiven (k r) (readSigma (k r) c) D (fun _ => 0) A := by
  have hPs : StdAe P := ⟨Ω, _, inferInstance, id, id, measurable_id, measurable_id, ae_of_all _ fun _ => rfl⟩
  obtain ⟨L, hL, he, hm⟩ := exists_cl hk
  have : IsProbabilityMeasure (P.map R) := (Measure.isProbabilityMeasure_map_iff hk.1).2 inferInstance
  have hs : StdAe (P.map fun ω => (R ω, id ω)) := by
    refine stdAe_prod ?_
    rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable (hk.1.prodMk hk.2.1)]
    exact hRs
  have hRm : AEMeasurable (fun ω => (R ω, id ω)) P := hk.1.prodMk hk.2.1
  have t1 := trans_ae hk hPs hRs (q := fun _ y => Hol (A y)) hA
  have t2 := trans_ae hk hPs hRs (q := fun _ y => c y = hc.mk c y) hc.ae_eq_mk
  have t3 := trans_ae hk hPs hRs (q := fun _ y => D y = hD.mk D y) hD.ae_eq_mk
  have e1 : ∀ {T : Type} [MeasurableSpace T] {g : Ω → T}, AEMeasurable g P → AEMeasurable (fun z : X × Ω => g z.2) (P.map fun ω => (R ω, id ω)) := by
    intro T _ g hg
    refine AEMeasurable.comp_measurable ?_ measurable_snd
    rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hRm]
    have : P.map (Prod.snd ∘ fun ω => (R ω, id ω)) = P := by
      show P.map (fun ω => ω) = P
      exact Measure.map_id'
    rw [this]; exact hg
  have h1 : GreenGiven (P.map fun ω => (R ω, id ω)) (readSigma (P.map fun ω => (R ω, id ω)) fun z : X × Ω => (z.1, c z.2)) (fun z => D z.2)
      (fun _ => 0) fun z => A z.2 :=
    green_pull hRm rfl hPs hs (measurable_fst.aemeasurable.prodMk (e1 hc)) (e1 hD) h
  have hq : ∀ {q : Ω → Prop}, (∀ᵐ ω ∂P, q ω) → ∀ᵐ z ∂(P.map fun ω => (R ω, id ω)), q z.2 := fun {q} hq => by
    have a1 : ∀ᵐ x ∂P, q (hRm.mk _ x).2 := by
      filter_upwards [hq, hRm.ae_eq_mk] with x a b
      rw [← b]; exact a
    have e : P.map (hRm.mk _) = P.map fun ω => (R ω, id ω) := Measure.map_congr (hRm.ae_eq_mk.mono fun _ h => h.symm)
    have a2 := ae_map_of_ae' hRm.measurable_mk hPs (by rw [e]; exact hs) (p := fun z => q z.2) a1
    rwa [e] at a2
  have h2 : GreenGiven (P.map fun ω => (R ω, id ω)) (readSigma (P.map fun ω => (R ω, id ω)) fun z : X × Ω => (z.1, hc.mk c z.2))
      (fun z => hD.mk D z.2) (fun _ => 0) fun z => A z.2 := by
    have e2 := N42_1Fin.readSigma_congr (P := P.map fun ω => (R ω, id ω)) (F := fun z : X × Ω => (z.1, c z.2)) (G := fun z => (z.1, hc.mk c z.2))
      ((hq hc.ae_eq_mk).mono fun z hz => by rw [hz])
    rw [← e2]
    exact green_field_congr (hq hD.ae_eq_mk) h1
  rw [hm] at h2
  have h3 := green_fibre (R := hc.mk c) hc.measurable_mk (D := hD.mk D) hD.measurable_mk (A := fun _ => A)
    (by filter_upwards [t1, he] with r a b; rw [← b]; exact a) h2
  filter_upwards [h3, he, t2, t3] with r a1 a2 a3 a4
  rw [← a2] at a1
  rw [N42_1Fin.readSigma_congr a3]
  exact green_field_congr (a4.mono fun _ h => h.symm) a1

end IGBlueprint.Lib.N40_4Fin
