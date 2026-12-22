import IGBlueprint.CompactExits
import IGBlueprint.Lib.AeFactor
import IGBlueprint.Lib.N21_3Stop
import IGBlueprint.Lib.N21_3Char
import IGBlueprint.Lib.N25_2GffLaw

/-!
# Node 22.1: conditional Gaussian fields under a map of the sample space

* `StdAe P`: the sample space is, off a null set, a measurable retract of a standard Borel space.
  Under this condition an almost sure property read off a map holds almost everywhere for the image
  law (`ae_map_of_ae'`), without measurability of the property.
* `known_factor`: a map into a standard Borel space whose events are known from `F` is almost
  surely a measurable function of `F`.
* `greenGiven_map`: a Green conditional law descends to the image when the record, the field and
  the open set are read off the image.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N22_1Fin

open IGBlueprint IGBlueprint.Lib.N21_3

/-! ### Almost standard sample spaces -/

/-- The space is almost surely a measurable retract of a standard Borel space. -/
def StdAe {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) : Prop :=
  ∃ (S : Type) (_ : MeasurableSpace S) (_ : StandardBorelSpace S) (c : Ω → S) (d : S → Ω),
    Measurable c ∧ Measurable d ∧ ∀ᵐ x ∂P, d (c x) = x

theorem ae_map_of_ae' {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
    [IsFiniteMeasure P] {f : Ω → Ω'} (hf : Measurable f) (hP : StdAe P) (hP' : StdAe (P.map f))
    {p : Ω' → Prop} (h : ∀ᵐ x ∂P, p (f x)) : ∀ᵐ y ∂P.map f, p y := by
  obtain ⟨S, _, _, c, d, hc, hd, hdc⟩ := hP
  obtain ⟨S', _, _, c', d', hc', hd', hdc'⟩ := hP'
  have hdc1 : ∀ᵐ x ∂P, d' (c' (f x)) = f x := ae_of_ae_map hf.aemeasurable hdc'
  -- transport to the code
  have h1 : ∀ᵐ s ∂P.map c, p (d' (c' (f (d s)))) := by
    set N := toMeasurable P {x | ¬ (p (f x) ∧ d' (c' (f x)) = f x ∧ d (c x) = x)}
    have hN0 : P N = 0 := by
      rw [measure_toMeasurable]
      exact ae_iff.1 (h.and (hdc1.and hdc))
    have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
    have hQ : (P.map c) (d ⁻¹' N) = 0 := by
      rw [Measure.map_apply hc (hd hNm)]
      refine measure_mono_null (fun x hx => ?_) (measure_union_null hN0 (ae_iff.1 hdc))
      by_cases hx' : d (c x) = x
      · left; have : d (c x) ∈ N := hx; rwa [hx'] at this
      · right; exact hx'
    refine measure_mono_null (fun s hs => ?_) hQ
    show d s ∈ N
    refine subset_toMeasurable _ _ fun hh => hs ?_
    show p (d' (c' (f (d s))))
    rw [hh.2.1]; exact hh.1
  have hfc : Measurable fun s => c' (f (d s)) := hc'.comp (hf.comp hd)
  have h2 := AeFactor.ae_map_of_ae (P := P.map c) hfc (p := fun z => p (d' z)) h1
  have h3 : (P.map c).map (fun s => c' (f (d s))) = (P.map f).map c' := by
    rw [Measure.map_map hfc hc, Measure.map_map hc' hf]
    refine Measure.map_congr ?_
    filter_upwards [hdc] with x hx
    simp only [Function.comp, hx]
  rw [h3] at h2
  filter_upwards [ae_of_ae_map hc'.aemeasurable h2, hdc'] with y hy hy'
  rwa [hy'] at hy

/-! ### Reading σ-algebras -/

section Read

variable {Ω H : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace H] {P : Measure Ω}

theorem known_iff {F : Ω → H} {A : Set Ω} :
    Known P (observed F) A ↔ ∃ C, MeasurableSet C ∧ ∀ᵐ x ∂P, x ∈ A ↔ F x ∈ C := by
  constructor
  · rintro ⟨B, ⟨C, hC, rfl⟩, h⟩; exact ⟨C, hC, h⟩
  · rintro ⟨C, hC, h⟩; exact ⟨_, ⟨C, hC, rfl⟩, h⟩

theorem mem_readSigma {F : Ω → H} {A : Set Ω} :
    MeasurableSet[readSigma P F] A ↔
      MeasurableSet A ∧ ∃ C, MeasurableSet C ∧ ∀ᵐ x ∂P, x ∈ A ↔ F x ∈ C := by
  constructor
  · intro h
    exact ⟨readSigma_le P F _ h, known_iff.1 (known_of_readSigma P F h)⟩
  · rintro ⟨h1, h2⟩
    exact MeasurableSpace.measurableSet_generateFrom ⟨h1, known_iff.2 h2⟩

theorem readSigma_congr {F G : Ω → H} (h : ∀ᵐ x ∂P, F x = G x) :
    readSigma P F = readSigma P G := by
  have key : ∀ {F G : Ω → H}, (∀ᵐ x ∂P, F x = G x) → readSigma P F ≤ readSigma P G := by
    intro F G h A hA
    obtain ⟨h1, C, hC, h2⟩ := mem_readSigma.1 hA
    exact mem_readSigma.2 ⟨h1, C, hC, by filter_upwards [h, h2] with x hx hx'; rw [hx', hx]⟩
  exact le_antisymm (key h) (key (h.mono fun _ => Eq.symm))

/-- Events known from the completed record are known from the record. -/
theorem known_read {F : Ω → H} {A : Set Ω} (h : Known P (readSigma P F) A) :
    ∃ C, MeasurableSet C ∧ ∀ᵐ x ∂P, x ∈ A ↔ F x ∈ C := by
  obtain ⟨B, hB, hAB⟩ := h
  obtain ⟨-, C, hC, hBC⟩ := mem_readSigma.1 hB
  exact ⟨C, hC, by filter_upwards [hAB, hBC] with x h1 h2; rw [h1, h2]⟩

/-- **A map all of whose events are read from `F` is a measurable function of `F`.** -/
theorem known_factor {Z : Type} [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
    {F : Ω → H} {M : Ω → Z}
    (h : ∀ B : Set Z, MeasurableSet B → ∃ C, MeasurableSet C ∧ ∀ᵐ x ∂P, x ∈ M ⁻¹' B ↔ F x ∈ C) :
    ∃ g : H → Z, Measurable g ∧ ∀ᵐ x ∂P, M x = g (F x) := by
  have he : MeasurableEmbedding (MeasurableSpace.mapNatBool Z) :=
    (MeasurableSpace.measurable_mapNatBool Z).measurableEmbedding
      (MeasurableSpace.injective_mapNatBool Z)
  choose C hC hCM using fun n : ℕ =>
    h ((fun z => MeasurableSpace.mapNatBool Z z n) ⁻¹' {true})
      (((measurable_pi_apply n).comp (MeasurableSpace.measurable_mapNatBool Z))
        (measurableSet_singleton _))
  let G : H → ℕ → Bool := fun y n => decide (y ∈ C n)
  have hG : Measurable G := measurable_pi_iff.2 fun n => measurable_to_bool (by
    have : (fun y => decide (y ∈ C n)) ⁻¹' {true} = C n := by ext; simp
    rw [this]; exact hC n)
  obtain ⟨r, hr, hre⟩ := he.exists_measurable_extend (g := (id : Z → Z)) measurable_id
    fun _ => ‹Nonempty Z›
  refine ⟨r ∘ G, hr.comp hG, ?_⟩
  filter_upwards [ae_all_iff.2 hCM] with x hx
  have : G (F x) = MeasurableSpace.mapNatBool Z (M x) := by
    funext n
    have := hx n
    simp only [mem_preimage, mem_singleton_iff] at this
    show decide (F x ∈ C n) = _
    by_cases hc : F x ∈ C n
    · rw [decide_eq_true hc, this.2 hc]
    · rw [decide_eq_false hc]
      exact (Bool.eq_false_iff.2 fun hh => hc (this.1 hh)).symm
  show M x = r (G (F x))
  rw [this]
  exact (congrFun hre (M x)).symm

end Read

/-! ### Green conditional laws under a map -/

section Map

variable {U : Window} {Ω Ω' H : Type} [mΩ : MeasurableSpace Ω] [mΩ' : MeasurableSpace Ω']
  [MeasurableSpace H] {P : Measure Ω} [IsFiniteMeasure P] {f : Ω → Ω'}

theorem continuous_cis : Continuous cis := by unfold cis; fun_prop

theorem measurable_test {h : Ω → Fld U} (hh : Measurable h) (φ : Test U) :
    Measurable fun ω => cis (h ω φ) :=
  continuous_cis.measurable.comp ((LQGMetric.measurable_distOn_apply φ).comp hh)

theorem norm_cis (x : ℝ) : ‖cis x‖ = 1 := by unfold cis; exact Complex.norm_exp_ofReal_mul_I x

theorem integrable_test {h : Ω → Fld U} (hh : Measurable h) (φ : Test U) :
    Integrable (fun ω => cis (h ω φ)) P :=
  Integrable.of_bound (measurable_test hh φ).aestronglyMeasurable 1
    (.of_forall fun _ => (norm_cis _).le)

theorem greenGiven_map (hf : Measurable f) (hP : StdAe P) (hP' : StdAe (P.map f)) {F : Ω → H}
    {F' : Ω' → H} (hF' : AEMeasurable F' (P.map f)) (hFF : ∀ᵐ x ∂P, F x = F' (f x))
    {h M : Ω → Fld U} {h' : Ω' → Fld U} (hh' : Measurable h') (hhh : ∀ x, h x = h' (f x))
    {A : Ω → Set ℂ} {A' : Ω' → Set ℂ} (hA : ∀ᵐ x ∂P, A x = A' (f x))
    (hG : GreenGiven P (readSigma P F) h M A) :
    ∃ g : H → Fld U, Measurable g ∧ (∀ᵐ x ∂P, M x = g (F x)) ∧
      GreenGiven (P.map f) (readSigma (P.map f) F') h' (fun y => g (F' y)) A' := by
  obtain ⟨hM, hMk, hMc⟩ := hG
  have : Nonempty (Fld U) := ⟨0⟩
  have : StandardBorelSpace (Fld U) := LQGMetric.standardBorelSpace_distOn U
  have hh : Measurable h := by
    have : h = h' ∘ f := funext hhh
    rw [this]; exact hh'.comp hf
  obtain ⟨g, hg, hgM⟩ := known_factor (F := F) (M := M) fun B hB => known_read (hMk B hB)
  refine ⟨g, hg, hgM, hg.comp_aemeasurable hF', fun B hB => ?_, fun φ => ?_⟩
  · refine ⟨{y | hF'.mk F' y ∈ g ⁻¹' B}, mem_readSigma.2 ⟨hF'.measurable_mk (hg hB), g ⁻¹' B,
      hg hB, ?_⟩, ?_⟩
    · filter_upwards [hF'.ae_eq_mk] with y hy
      show hF'.mk F' y ∈ _ ↔ _
      rw [hy]
    · filter_upwards [hF'.ae_eq_mk] with y hy
      show g (F' y) ∈ B ↔ g (hF'.mk F' y) ∈ B
      rw [hy]
  · have hm : readSigma P F ≤ mΩ := readSigma_le P F
    have hm' : readSigma (P.map f) F' ≤ mΩ' := readSigma_le _ F'
    set Ψ : Ω → ℂ := fun ω => charGaussian (M ω φ) (greenCov (A ω) φ φ) with hΨ
    have hc := hMc φ
    obtain ⟨k, hk, hkΨ⟩ := known_factor (P := P) (F := F)
      (M := P[fun ω => cis (h ω φ)|readSigma P F]) fun B hB => by
        have h1 : MeasurableSet[readSigma P F] ((P[fun ω => cis (h ω φ)|readSigma P F]) ⁻¹' B) :=
          stronglyMeasurable_condExp.measurable hB
        exact (mem_readSigma.1 h1).2
    have hkF' : AEStronglyMeasurable (fun y => k (F' y)) (P.map f) :=
      (hk.comp_aemeasurable hF').aestronglyMeasurable
    have hkint : Integrable (fun y => k (F' y)) (P.map f) := by
      refine (integrable_map_measure hkF' hf.aemeasurable).2 ?_
      refine (integrable_condExp (m := readSigma P F) (μ := P)
        (f := fun ω => cis (h ω φ))).congr ?_
      filter_upwards [hkΨ, hFF] with x h2 h3
      rw [h2, h3]; rfl
    have key : (fun y => k (F' y)) =ᵐ[P.map f]
        (P.map f)[fun y => cis (h' y φ)|readSigma (P.map f) F'] := by
      refine ae_eq_condExp_of_forall_setIntegral_eq hm' (integrable_test hh' φ)
        (fun s _ _ => hkint.integrableOn) (fun s hs _ => ?_) ?_
      · have hsm : MeasurableSet s := hm' _ hs
        obtain ⟨-, C, hC, hsC⟩ := mem_readSigma.1 hs
        have hs' : MeasurableSet[readSigma P F] (f ⁻¹' s) := by
          refine mem_readSigma.2 ⟨hf hsm, C, hC, ?_⟩
          filter_upwards [ae_of_ae_map hf.aemeasurable hsC, hFF] with x h1 h2
          rw [mem_preimage, h1, h2]
        rw [setIntegral_map hsm hkF' hf.aemeasurable,
          setIntegral_map hsm (measurable_test hh' φ).aestronglyMeasurable hf.aemeasurable]
        have e1 : ∫ x in f ⁻¹' s, k (F' (f x)) ∂P =
            ∫ x in f ⁻¹' s, (P[fun ω => cis (h ω φ)|readSigma P F]) x ∂P := by
          refine setIntegral_congr_ae (hf hsm) ?_
          filter_upwards [hkΨ, hFF] with x h1 h2 _
          rw [h1, h2]
        rw [e1, setIntegral_condExp hm (integrable_test hh φ) hs']
        simp only [hhh]
      · -- the factor is measurable for the completed record
        refine ⟨fun y => k (hF'.mk F' y), ?_, hF'.ae_eq_mk.mono fun y hy => by simp only [hy]⟩
        refine Measurable.stronglyMeasurable fun B hB => ?_
        refine mem_readSigma.2 ⟨(hk.comp hF'.measurable_mk) hB, k ⁻¹' B, hk hB, ?_⟩
        filter_upwards [hF'.ae_eq_mk] with y hy
        show k (hF'.mk F' y) ∈ B ↔ k (F' y) ∈ B
        rw [hy]
    refine key.symm.trans (ae_map_of_ae' hf hP hP' ?_)
    filter_upwards [hkΨ, hFF, hc, hA, hgM] with x h1 h2 h3 h4 h5
    rw [← h2, ← h1, h3, ← h5, ← h4]

end Map

/-- A proper field stays one under a map which keeps the field. -/
theorem gff_map {U : Window} {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} {h : Ω → Fld U} {h' : Ω' → Fld U} {m : ℂ → ℝ}
    (hm : LocallyIntegrableOn m (points U)) (hG : GFF P h m) (hP' : IsProbabilityMeasure P')
    (hh' : Measurable h') (hlaw : P'.map h' = P.map h) : GFF P' h' m := by
  obtain ⟨hP, hh, hZ⟩ := (N25_2.gff_iff hm).1 hG
  refine (N25_2.gff_iff hm).2 ⟨hP', hh', ?_⟩
  refine InteractingSLE.WangWu.isZeroBoundaryGFF_of_map_eq hZ
    ((N25_2.measurable_sub_fld _).comp hh') ?_
  have h1 := Measure.map_map (μ := P') (N25_2.measurable_sub_fld (regular U m)) hh'
  have h2 := Measure.map_map (μ := P) (N25_2.measurable_sub_fld (regular U m)) hh
  rw [hlaw] at h1
  exact h1.symm.trans h2

end IGBlueprint.Lib.N22_1Fin
