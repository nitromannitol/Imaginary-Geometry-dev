import IGBlueprint.Lib.PrintedP5A4Joint

/-!
# Theorem 1.7 of Imaginary Geometry IV: the sigma-field of the germ at the union of two sets

* `joint_mean_germ`: `joint_mean` with one more clause, the germ of the pair of records lies in the sigma-field.
* `germ_contains`: the germ of a record at a set contains every local record whose set is smaller.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedP5

open IGBlueprint IGBlueprint.Lib

section Two

variable {p : Seed} {b : Background} {X₁ X₂ : Type} [MeasurableSpace X₁] [MeasurableSpace X₂]
  {R₁ : Fld b.U → X₁} {R₂ : Fld b.U → X₂} {A₁ A₂ : Fld b.U → Window} {M₁ M₂ : Fld b.U → Fld b.U}

/-- `joint_mean`, with the germ of the pair inside the sigma-field. -/
theorem joint_mean_germ (hb : offCoreFits b p) (hp : p.good) (hk : flowing p.q)
    (m₁ : LocalRecord b R₁ A₁ M₁) (m₂ : LocalRecord b R₂ A₂ M₂)
    (h₁ : ∀ᵐ h ∂b.law, b.allowed (A₁ h) ∧ (b.wall (A₁ h)).Nonempty)
    (h₂ : ∀ᵐ h ∂b.law, b.allowed (A₂ h) ∧ (b.wall (A₂ h)).Nonempty)
    (c₁ : Containment b b.law id A₁) (c₂ : Containment b b.law id A₂) :
    ∃ (G : Iic (inferInstance : MeasurableSpace (Fld b.U))) (M : Fld b.U → Fld b.U),
      germSigma b (fun h => (R₁ h, R₂ h)) (fun h => (A₁ h ⊓ A₂ h) ⊓ b.U) ≤ G.1 ∧
      (readSigma b.law fun h => (R₁ h, b.gauge.pin (M₁ h))) ≤ G.1 ∧
      (readSigma b.law fun h => (R₂ h, b.gauge.pin (M₂ h))) ≤ G.1 ∧
      SplitMean b b.law G.1 id (fun h => A₁ h ⊓ A₂ h) M := by
  have hbv := valid_core hb hk
  have hplane := plane_core hb hk
  have : IsProbabilityMeasure b.law := prob_core hb hp hk
  obtain ⟨hR₁, f₁, hf₁, e₁⟩ := m₁.reads
  obtain ⟨hR₂, f₂, hf₂, e₂⟩ := m₂.reads
  set Z : Fld b.U → X₁ × X₂ := fun h => (R₁ h, R₂ h) with hZ
  set A : Fld b.U → Window := fun h => (A₁ h ⊓ A₂ h) ⊓ b.U with hA
  have hwall : ∀ h, b.wall (A h) = b.wall (A₁ h ⊓ A₂ h) := by
    intro h
    show points b.U \ (points (A₁ h ⊓ A₂ h) ∩ points b.U) = points b.U \ points (A₁ h ⊓ A₂ h)
    rw [diff_inter, diff_self, union_empty]
  have hZm : AEMeasurable Z b.law := hR₁.prodMk hR₂
  have hAe : ∀ᵐ h ∂b.law, A h = A₁ h ⊓ A₂ h := by
    filter_upwards [h₁] with h hh
    exact inf_eq_left.2 (inf_le_left.trans hh.1.1)
  have hrec : Recovers b.law Z A := by
    refine ⟨hZm, fun z => (f₁ z.1 ⊓ f₂ z.2) ⊓ b.U, ?_, ?_⟩
    · exact (N30_2Fin.measurable_inf_window.comp
        (((N30_2Fin.measurable_inf_window.comp
          ((hf₁.comp measurable_fst).prodMk (hf₂.comp measurable_snd))).prodMk measurable_const)))
    · filter_upwards [e₁, e₂] with h a c
      show (f₁ (R₁ h) ⊓ f₂ (R₂ h)) ⊓ b.U = (A₁ h ⊓ A₂ h) ⊓ b.U
      rw [a, c]
  have hadm : ∀ᵐ h ∂b.law, LQGMetric.ZBAdmissible (A h) := by
    filter_upwards [h₁, hAe] with h hh he
    refine N25_3Fin.adm_allowed hbv ⟨inf_le_right, fun hU => ?_⟩
    exact InteractingSLE.GFF.zbAdmissible_mono (he ▸ inf_le_left) (hh.1.2 hU)
  have hne : ∀ᵐ h ∂b.law, (b.wall (A h)).Nonempty := by
    filter_upwards [h₁] with h hh
    rw [hwall, wall_inf]
    exact hh.2.mono subset_union_left
  have hlaw : HasLawOn b.law id b.law := ⟨aemeasurable_id, Measure.map_id⟩
  have hloc : ∀ W : Window, W ≤ b.U → (points W).Nonempty →
      N25_1.LocalOn b b.law (hlaw.1.mk id) Z A W := by
    intro W hW hWne
    have h := localOn_pair_record m₁ m₂ hlaw.1.measurable_mk hlaw.1.ae_eq_mk hW hWne
      (N25_1.measurable_localize hbv hplane hW hWne)
    obtain ⟨K, hK, hG, hCI⟩ := h
    refine ⟨K, hK, hG, fun f g hf hg => ?_⟩
    have := hCI f g hf hg
    simp only [hwall] at this ⊢
    exact this
  obtain ⟨M, hgerm, -⟩ := N25_1.germMean_of_local hbv hplane hlaw hZm hrec (fun _ => inf_le_right) hadm hne hloc
  have hM : SplitMean b b.law (germSigma b Z A) id (fun h => A₁ h ⊓ A₂ h) M :=
    N27_4.splitMean_congr (germSigma b Z A) (hAe : A =ᵐ[b.law] fun h => A₁ h ⊓ A₂ h) EventuallyEq.rfl hgerm
  have hrecd : ∀ {X : Type} [MeasurableSpace X] (R : Fld b.U → X) (M' : Fld b.U → Fld b.U) (A' : Fld b.U → Window)
      (prj : X₁ × X₂ → X) (f : X → Window), Measurable prj → Measurable f → (∀ h, prj (Z h) = R h) →
      (∀ᵐ h ∂b.law, A' h = f (R h)) → (∀ h, b.wall (A' h) ⊆ b.wall (A h)) →
      SplitMean b b.law (⨅ n : ℕ, readSigma b.law fun h => (R h, germPatch b (A' h) n h)) id A' M' →
      (readSigma b.law fun h => (R h, b.gauge.pin (M' h))) ≤ germSigma b Z A := by
    intro X _ R M' A' prj f hπ hf hπR hA'f hsub hs
    unfold germSigma
    refine le_iInf fun n => ?_
    have hle : readSigma b.law (fun h => (R h, germPatch b (A' h) n h)) ≤
        readSigma b.law (fun h => (Z h, germPatch b (A h) n h)) := by
      have := germ_le hbv hplane (Z := Z) (prj := prj) hπ (A := A) (A' := A') hf
        (hA'f.mono fun h hh => by rw [hπR]; exact hh) hsub n
      simpa only [hπR] using this
    have hpinM := hs.2.2.1
    have hG' : (⨅ n : ℕ, readSigma b.law fun h => (R h, germPatch b (A' h) n h)) ≤
        readSigma b.law (fun h => (Z h, germPatch b (A h) n h)) := (iInf_le _ n).trans hle
    refine MeasurableSpace.generateFrom_le fun S hS => ?_
    obtain ⟨hSm, C, ⟨D, hD, rfl⟩, hSC⟩ := hS
    refine MeasurableSpace.measurableSet_generateFrom ⟨hSm, ?_⟩
    have h1 : @Measurable _ _ (knownSigma b.law (observed fun h => (Z h, germPatch b (A h) n h))) _ R := by
      intro B hB
      refine ⟨(fun h => (Z h, germPatch b (A h) n h)) ⁻¹' ((fun z => prj z.1) ⁻¹' B),
        ⟨_, (hπ.comp measurable_fst) hB, rfl⟩, ae_of_all _ fun h => ?_⟩
      show R h ∈ B ↔ prj (Z h) ∈ B
      rw [hπR]
    have h2 : @Measurable _ _ (knownSigma b.law (observed fun h => (Z h, germPatch b (A h) n h))) _
        fun h => b.gauge.pin (M' h) := by
      intro B hB
      obtain ⟨E, hE, hEe⟩ := hpinM.2 B hB
      have hk' : readSigma b.law (fun h => (Z h, germPatch b (A h) n h)) ≤
          knownSigma b.law (observed fun h => (Z h, germPatch b (A h) n h)) :=
        MeasurableSpace.generateFrom_le fun _ h => h.2
      obtain ⟨W, hW, hEW⟩ := hk' E (hG' E hE)
      refine ⟨W, hW, ?_⟩
      filter_upwards [hEe, hEW] with x a c
      exact a.trans c
    have h3 := (h1.prodMk h2) hD
    obtain ⟨F, hF, hFe⟩ := h3
    exact ⟨F, hF, by filter_upwards [hSC, hFe] with x a c using a.trans c⟩
  refine ⟨⟨germSigma b Z A, germSigma_le b Z A⟩, M, le_rfl, ?_, ?_, hM⟩
  · refine hrecd R₁ M₁ A₁ Prod.fst f₁ measurable_fst hf₁ (fun _ => rfl) (e₁.mono fun _ h => h.symm)
      (fun h => ?_) m₁.germ
    rw [hwall, wall_inf]
    exact subset_union_left
  · refine hrecd R₂ M₂ A₂ Prod.snd f₂ measurable_snd hf₂ (fun _ => rfl) (e₂.mono fun _ h => h.symm)
      (fun h => ?_) m₂.germ
    rw [hwall, wall_inf]
    exact subset_union_right

end Two

/-- **A local record with a smaller set** is contained in the germ of the record `Z` at the set of `Z`. -/
theorem germ_contains {b : Background} (hbv : b.valid) (hplane : b.U = ⊤ → ∃ r > 0, b.gauge = .turns r)
    {Y X : Type} [MeasurableSpace Y] [MeasurableSpace X] {R : Fld b.U → X} {M : Fld b.U → Fld b.U}
    {A' : Fld b.U → Window} (m : LocalRecord b R A' M) (Z : Fld b.U → Y) (A : Fld b.U → Window) (prj : Y → X)
    (f : X → Window) (hπ : Measurable prj) (hf : Measurable f) (hπR : ∀ h, prj (Z h) = R h)
    (hA'f : ∀ᵐ h ∂b.law, A' h = f (R h)) (hsub : ∀ h, b.wall (A' h) ⊆ b.wall (A h)) :
    (readSigma b.law fun h => (R h, b.gauge.pin (M h))) ≤ germSigma b Z A := by
  have hs := m.germ
  unfold germSigma
  refine le_iInf fun n => ?_
  have hle : readSigma b.law (fun h => (R h, germPatch b (A' h) n h)) ≤
      readSigma b.law (fun h => (Z h, germPatch b (A h) n h)) := by
    have := germ_le hbv hplane (Z := Z) (prj := prj) hπ (A := A) (A' := A') hf
      (hA'f.mono fun h hh => by rw [hπR]; exact hh) hsub n
    simpa only [hπR] using this
  have hpinM := hs.2.2.1
  have hG' : (⨅ n : ℕ, readSigma b.law fun h => (R h, germPatch b (A' h) n h)) ≤
      readSigma b.law (fun h => (Z h, germPatch b (A h) n h)) := (iInf_le _ n).trans hle
  refine MeasurableSpace.generateFrom_le fun S hS => ?_
  obtain ⟨hSm, C, ⟨D, hD, rfl⟩, hSC⟩ := hS
  refine MeasurableSpace.measurableSet_generateFrom ⟨hSm, ?_⟩
  have h1 : @Measurable _ _ (knownSigma b.law (observed fun h => (Z h, germPatch b (A h) n h))) _ R := by
    intro B hB
    refine ⟨(fun h => (Z h, germPatch b (A h) n h)) ⁻¹' ((fun z => prj z.1) ⁻¹' B),
      ⟨_, (hπ.comp measurable_fst) hB, rfl⟩, ae_of_all _ fun h => ?_⟩
    show R h ∈ B ↔ prj (Z h) ∈ B
    rw [hπR]
  have h2 : @Measurable _ _ (knownSigma b.law (observed fun h => (Z h, germPatch b (A h) n h))) _
      fun h => b.gauge.pin (M h) := by
    intro B hB
    obtain ⟨E, hE, hEe⟩ := hpinM.2 B hB
    have hk' : readSigma b.law (fun h => (Z h, germPatch b (A h) n h)) ≤
        knownSigma b.law (observed fun h => (Z h, germPatch b (A h) n h)) :=
      MeasurableSpace.generateFrom_le fun _ h => h.2
    obtain ⟨W, hW, hEW⟩ := hk' E (hG' E hE)
    refine ⟨W, hW, ?_⟩
    filter_upwards [hEe, hEW] with x a c
    exact a.trans c
  have h3 := (h1.prodMk h2) hD
  obtain ⟨F, hF, hFe⟩ := h3
  exact ⟨F, hF, by filter_upwards [hSC, hFe] with x a c using a.trans c⟩

end IGBlueprint.PrintedP5
