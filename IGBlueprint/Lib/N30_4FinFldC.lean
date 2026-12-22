import IGBlueprint.Lib.N30_4FinFldB

/-!
# Node 30.4: the field is read off a random window

`exists_idx`: for a test a member of a countable list of Laplacians is chosen from the window, close to the test in the energy
sense. `pos_read`: the field is read from the mean, which is read from the record, and from its patch on the window.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real RealInnerProductSpace Classical

namespace IGBlueprint.Lib.N30_4FinFld
open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm
  LQGMetric.MarkovExt LQGMetric.MarkovGerm LQGMetric.MarkovAsm N25_4Fin N2_3

/-- **A close Laplacian, chosen from the window.** -/
theorem exists_idx (φ : TestC) {η : ℝ} (hη : 0 < η) : ∃ J : Window → ℕ, Measurable J ∧
    ∀ V : Window, ZBAdmissible V → kSet (ix (J V)).1 ⊆ points V ∧
      greenCov (points V) (rem φ (J V)) (rem φ (J V)) ≤ η := by
  let D : ℕ → Set Window := fun i => Rs φ ⊤ η i
  have hD : ∀ i, MeasurableSet (D i) := fun i => measurableSet_Rs φ ⊤ η i
  have hex : ∀ V, ∃ i, V ∈ D i ∨ V ∈ (⋃ i, D i)ᶜ := fun V => by
    by_cases h : V ∈ ⋃ i, D i
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact ⟨i, Or.inl hi⟩
    · exact ⟨0, Or.inr h⟩
  refine ⟨fun V => Nat.find (hex V), measurable_find hex fun k => (hD k).union (MeasurableSet.iUnion hD).compl,
    fun V hV => ?_⟩
  have h2 : V ⊓ ⊤ = V := inf_top_eq V
  obtain ⟨i, hi⟩ := exists_Rs φ ⊤ hη (V := V) (by rw [h2]; exact hV)
  have h1 : V ∈ Rs φ ⊤ η (Nat.find (hex V)) :=
    (Nat.find_spec (hex V)).resolve_right fun h => h (mem_iUnion.2 ⟨i, hi⟩)
  have h3 : kSet (ix (Nat.find (hex V))).1 ⊆ points (V ⊓ ⊤) ∧
    greenCov (points (V ⊓ ⊤)) (rem φ (Nat.find (hex V))) (rem φ (Nat.find (hex V))) ≤ η := h1
  rwa [h2] at h3

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {X : Type} [MeasurableSpace X] {U : Window}

/-- The Laplacian with index `i`, as a test of `U`. -/
def lp (U : Window) (i : ℕ) : Test U := asTest U (lapT i)

theorem supp_lapT {i : ℕ} {V : Window} (h : kSet (ix i).1 ⊆ points V) : tsupport (lapT i : ℂ → ℝ) ⊆ points V :=
  (tsupport_cmTest_subset _).trans (fam_subset h)

theorem coe_rem (φ : Test U) {i : ℕ} (h : kSet (ix i).1 ⊆ points U) :
    ((φ - lp U i : Test U) : ℂ → ℝ) = rem (extC U φ) i := by
  funext z
  show φ z - (lp U i : ℂ → ℝ) z = extC U φ z - lapT i z
  rw [coe_extC, show (lp U i : ℂ → ℝ) = lapT i from coe_asTest _ (supp_lapT h)]

theorem known_of {R : Ω → X} (hR : AEMeasurable R P) {S : Set Ω} {C : Set X} (hC : MeasurableSet C)
    (h : ∀ᵐ x ∂P, x ∈ S ↔ R x ∈ C) : Known P (readSigma P R) S := by
  obtain ⟨g, hg, hgR⟩ := hR
  refine ⟨g ⁻¹' C, N22_1Fin.mem_readSigma.2 ⟨hg hC, C, hC, hgR.mono fun x hx => by rw [hx]; rfl⟩, ?_⟩
  filter_upwards [h, hgR] with x h1 h2
  rw [h1, h2]; rfl

/-- The reading of a pairing, for a selection `J`. -/
def rdg (μ : X → Fld U) (φ : Test U) (J : Window → ℕ) (q : X × Patch) : ℝ :=
  μ q.1 φ + (q.2.read (lapT (J q.2.dom)) - μ q.1 (lp U (J q.2.dom)))

theorem measurable_rdg {μ : X → Fld U} (hμ : Measurable μ) (φ : Test U) {J : Window → ℕ} (hJ : Measurable J) :
    Measurable (rdg μ φ J) := by
  have h2 : ∀ ψ : Test U, Measurable fun q : X × Patch => μ q.1 ψ := fun ψ =>
    (measurable_distOn_apply ψ).comp (hμ.comp measurable_fst)
  have h1 : Measurable fun q : (X × Patch) × ℕ => q.1.2.read (lapT q.2) := measurable_from_prod_countable_left fun i =>
    (measurable_patch_read (lapT i)).comp measurable_snd
  have h3 : Measurable fun q : (X × Patch) × ℕ => μ q.1.1 (lp U q.2) := measurable_from_prod_countable_left fun i =>
    h2 (lp U i)
  have h4 : Measurable fun q : X × Patch => (q, J q.2.dom) :=
    measurable_id.prodMk (hJ.comp (measurable_patch_dom.comp measurable_snd))
  exact (h2 φ).add ((h1.comp h4).sub (h3.comp h4))

/-- **The field is read from the record and its patch on the window.** -/
theorem pos_read [IsProbabilityMeasure P] {R : Ω → X} (hR : AEMeasurable R P) {a : X → Window} (ha : Measurable a)
    {A : Ω → Window} (hA : ∀ᵐ x ∂P, A x = a (R x)) (hAd : ∀ᵐ x ∂P, A x ≤ U ∧ ZBAdmissible (A x)) {T M : Ω → Fld U}
    (hT : AEMeasurable T P) (hM : GreenGiven P (readSigma P R) T M fun x => points (A x)) (hRM : Recovers P R M) :
    Recovers P (Off R A T) T := by
  have hξ : AEMeasurable (Off R A T) P := aem_off hR ha hA (hAd.mono fun _ h => h.1) hT
  obtain ⟨-, μ, hμ, hμM⟩ := hRM
  refine rec_fld fun φ => ?_
  have hη : ∀ k : ℕ, (0 : ℝ) < (1/4) ^ k := fun k => by positivity
  choose J hJ hJs using fun k => exists_idx (extC U φ) (hη k)
  -- the residual on the selected difference
  have hres : ∀ᵐ x ∂P, Tendsto (fun k => T x (φ - lp U (J k (A x))) - M x (φ - lp U (J k (A x)))) atTop (𝓝 0) := by
    refine N30_2FinD.ae_zero (C := 8) (fun k => ?_) (by norm_num) fun k => ?_
    · have h1 : Measurable fun q : Fld U × ℕ => q.1 (φ - lp U q.2) :=
        measurable_from_prod_countable_left fun i => measurable_distOn_apply (φ - lp U i)
      have h2 : AEMeasurable (fun x => J k (A x)) P :=
        ((hJ k).comp_aemeasurable (ha.comp_aemeasurable hR)).congr (hA.mono fun x hx => by
          show J k (a (R x)) = J k (A x); rw [hx])
      exact (h1.comp_aemeasurable (hT.prodMk h2)).sub (h1.comp_aemeasurable (hM.1.prodMk h2))
    · refine N25_5Fin.lintegral_index_le (IGBlueprint.Lib.N21_3.readSigma_le P R)
        (F := fun i x => ENNReal.ofReal ((T x (φ - lp U i) - M x (φ - lp U i)) ^ 2)) (J := fun x => J k (A x))
        (fun i => known_of hR (C := (fun ξ => J k (a ξ)) ⁻¹' {i}) (((hJ k).comp ha) (measurableSet_singleton i))
          (hA.mono fun x hx => by
            show J k (A x) = i ↔ J k (a (R x)) = i
            rw [hx])) fun i S hS hSi => ?_
      refine sq_on (IGBlueprint.Lib.N21_3.readSigma_le P R) hT hM hAd _ hS (hη k) ?_
      filter_upwards [hSi, hAd] with x h1 h2 h3
      obtain ⟨h4, h5⟩ := hJs k (A x) h2.2
      rw [h1 h3] at h4 h5
      rw [coe_rem φ (h4.trans h2.1)]
      exact h5
  -- the reading
  refine rec_lim hξ (fun k => rdg μ φ (J k)) (fun k => measurable_rdg hμ φ (hJ k)) ?_
  filter_upwards [hres, hμM, hAd] with x h1 h2 h3
  have h4 := h1.const_sub (T x φ)
  rw [sub_zero] at h4
  refine h4.congr fun k => ?_
  show _ = μ (R x) φ + ((⟨A x, restrictField (A x) (T x)⟩ : Patch).read (lapT (J k (A x))) - μ (R x) (lp U (J k (A x))))
  rw [read_cut h3.1 _ _ (supp_lapT (hJs k (A x) h3.2).1), h2, map_sub, map_sub]
  show _ = M x φ + (T x (lp U (J k (A x))) - M x (lp U (J k (A x))))
  ring

end IGBlueprint.Lib.N30_4FinFld
