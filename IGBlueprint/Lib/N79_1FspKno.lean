import IGBlueprint.Lib.N26_1FinRead

/-!
# Node 79.1, `PlaneStep`: known events from determination

`known_det`: an event which is determined, off a null set, by a measurable reading of `G` in a standard Borel space is known from `G`. `sig_le`: if `G` determines `F` off a null set,
the σ-algebra read from `F` lies in the one read from `G`. `exists_fix`: a measurable map which is the identity almost surely and has all its values in a given conull set.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N79_1Fsp

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin

variable {Ω H H' C : Type} [MeasurableSpace Ω] [MeasurableSpace H] [MeasurableSpace H'] [MeasurableSpace C] [StandardBorelSpace C]
  {P : Measure Ω} [IsFiniteMeasure P]

theorem known_det (hP : StdAe P) {G : Ω → H} (hG : AEMeasurable G P) {c : H → C} (hc : Measurable c) {E A : Set Ω} (hE : ∀ᵐ x ∂P, x ∈ E)
    (hA : NullMeasurableSet A P) (h : ∀ x ∈ E, ∀ y ∈ E, c (G x) = c (G y) → x ∈ A → y ∈ A) : Known P (observed G) A := by
  obtain ⟨A', hA', hAA⟩ := hA
  have hm : AEMeasurable (fun x => decide (x ∈ A)) P := by
    refine ⟨fun x => decide (x ∈ A'), measurable_to_bool ?_, ?_⟩
    · convert hA' using 1
      ext x; simp
    · filter_upwards [hAA] with x hx
      exact decide_eq_decide.2 (iff_of_eq hx)
  obtain ⟨g, hg, hge⟩ := N26_1Fin.inj_factor hP (hc.comp_aemeasurable hG) hm (c := id) (d := id) measurable_id measurable_id (ae_of_all _ fun _ => rfl) hE
    fun x hx y hy he => decide_eq_decide.2 ⟨h x hx y hy he, h y hy x hx he.symm⟩
  refine known_iff.2 ⟨c ⁻¹' (g ⁻¹' {true}), hc (hg (measurableSet_singleton _)), ?_⟩
  filter_upwards [hge] with x hx
  show _ ↔ g (c (G x)) = true
  rw [← show decide (x ∈ A) = g (c (G x)) from hx, decide_eq_true_iff]

theorem sig_le (hP : StdAe P) {F : Ω → H'} {G : Ω → H} (hG : AEMeasurable G P) {c : H → C} (hc : Measurable c) {E : Set Ω} (hE : ∀ᵐ x ∂P, x ∈ E)
    (h : ∀ x ∈ E, ∀ y ∈ E, c (G x) = c (G y) → F x = F y) : readSigma P F ≤ readSigma P G := by
  intro A hA
  obtain ⟨hm, B, hB, hAB⟩ := mem_readSigma.1 hA
  have hk : Known P (observed G) A := by
    refine known_det hP hG hc (E := E ∩ {x | x ∈ A ↔ F x ∈ B}) (hE.and hAB) hm.nullMeasurableSet fun x hx y hy he hxA => ?_
    have hxB : F x ∈ B := hx.2.1 hxA
    rw [h x hx.1 y hy.1 he] at hxB
    exact hy.2.2 hxB
  exact mem_readSigma.2 ⟨hm, known_iff.1 hk⟩

omit [IsFiniteMeasure P] in
theorem exists_fix {E : Set Ω} (hE : ∀ᵐ x ∂P, x ∈ E) (hn : ∃ x, x ∈ E) : ∃ f : Ω → Ω, Measurable f ∧ (∀ x, f x ∈ E) ∧ ∀ᵐ x ∂P, f x = x := by
  obtain ⟨N, hNs, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hE)
  obtain ⟨x₀, h₀⟩ := hn
  refine ⟨fun x => if x ∈ N then x₀ else x, Measurable.ite hNm measurable_const measurable_id, fun x => ?_, ?_⟩
  · show (if x ∈ N then x₀ else x) ∈ E
    split_ifs with h
    · exact h₀
    · by_contra h1; exact h (hNs h1)
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0] with x hx
    exact ite_eq_right hx

end IGBlueprint.Lib.N79_1Fsp
