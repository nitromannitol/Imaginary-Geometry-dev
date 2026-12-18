import IGBlueprint.Lib.N4_1Exp

/-! # Node 4.1, L3 graph clause through a cap record

IG.tex 1481-1494. Let `ρ` read a record of the middle field: the restriction to a cap `K`
enclosing the stopped hull, inside the middle one. Suppose the exterior coordinates `ξ` and this
record generate the field (`hdec`), and `ξ` is independent of (segment, record). Then the segment is
a Borel function of the middle field (`agreement_graph_cap`). With node 2.2 at the exit stop,
the independence comes from `indep_paired` (`agreement_graph`). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter

namespace IGBlueprint.Lib.N4_1

open IGBlueprint

/-- **L3, graph clause, from a cap record, the exterior decomposition and independence.** -/
theorem agreement_graph_cap {q : ℝ} (hq : 0 < q) {N : Nest} (hN : N.valid) {A : Launch}
    (hA : A.valid N) {Y : Type} [MeasurableSpace Y] {ρ : Fld N.middle.inside → Y}
    (hρ : Measurable ρ) {ξ : HField → ℕ → ℝ} {Ψ : Y × (ℕ → ℝ) → HField}
    (hξ : Measurable ξ) (hΨ : Measurable Ψ)
    (hdec : ∀ᵐ x ∂paired q A.word, x.2 = Ψ (ρ (A.localField N q x.2), ξ x.2))
    (hind : IndepFun (fun x : Curve × HField => (A.segment N x.1, ρ (A.localField N q x.2)))
      (fun x => ξ x.2) (paired q A.word)) :
    ∃ G : Fld N.middle.inside → Curve, Measurable G ∧
      ∀ᵐ x ∂paired q A.word, G (A.localField N q x.2) = A.segment N x.1 := by
  haveI := isProbabilityMeasure_paired hq hA.1.1
  set P := paired q A.word
  have hsm := aemeasurable_segment_curve hq hN hA
  set S := hsm.mk (A.segment N)
  have hSm : Measurable S := hsm.measurable_mk
  have hSe : ∀ᵐ x ∂P, S x.1 = A.segment N x.1 :=
    MeasureTheory.ae_of_ae_map measurable_fst.aemeasurable hsm.ae_eq_mk.symm
  obtain ⟨F0, hF0m, hF0⟩ := N4_1Stage.exists_fieldGraph hq hA.1.1
  have hY : Measurable fun x : Curve × HField => ρ (A.localField N q x.2) :=
    hρ.comp ((measurable_localField hN hA q).comp measurable_snd)
  have hZ : Measurable fun x : Curve × HField => ξ x.2 := hξ.comp measurable_snd
  have hX : Measurable fun x : Curve × HField => S x.1 := hSm.comp measurable_fst
  have hXF : ∀ᵐ x ∂P, S x.1 = (S ∘ F0 ∘ Ψ) (ρ (A.localField N q x.2), ξ x.2) := by
    filter_upwards [hF0, hdec] with x h1 h2
    simp only [Function.comp]
    rw [← h2, h1]
  have hind' : IndepFun (fun x : Curve × HField => (S x.1, ρ (A.localField N q x.2)))
      (fun x => ξ x.2) P := by
    refine hind.congr ?_ (Eventually.of_forall fun _ => rfl)
    filter_upwards [hSe] with x hx
    rw [hx]
  obtain ⟨G, hGm, hG⟩ := exists_graph_of_indepFun hX hY hZ (hSm.comp (hF0m.comp hΨ)) hXF hind'
  refine ⟨G ∘ ρ, hGm.comp hρ, ?_⟩
  filter_upwards [hG, hSe] with x h1 h2
  rw [Function.comp_apply, ← h1, h2]

/-- **L3, graph clause**, from the cap record, an exterior orthonormal sequence generating the field
with it, and the exit stop of node 2.2. -/
theorem agreement_graph {q : ℝ} (hq : 0 < q) {N : Nest} (hN : N.valid) {A : Launch}
    (hA : A.valid N) {Y : Type} [MeasurableSpace Y] {ρ : Fld N.middle.inside → Y}
    (hρ : Measurable ρ) {K : Set ℂ}
    (hloc : ∀ h k : HField, (∀ φ : HTest, tsupport (φ : ℂ → ℝ) ⊆ K → h φ = k φ) →
      ρ (A.localField N q h) = ρ (A.localField N q k))
    {v : ℕ → HTest} (hv : OrthonormalSeq v) (hd : ∀ i, Disjoint (tsupport (v i : ℂ → ℝ)) K)
    {Ψ : Y × (ℕ → ℝ) → HField} (hΨ : Measurable Ψ)
    (hdec : ∀ᵐ x ∂paired q A.word,
      x.2 = Ψ (ρ (A.localField N q x.2), seqCoeff v (A.word.mean q) x.2))
    (hstop : ∀ (e : Experiment) (X : e.space → Stage) (h : e.space → HField),
      CompletedCoupling q A.word e.law X h → StopFor q N A e.law X v) :
    ∃ G : Fld N.middle.inside → Curve, Measurable G ∧
      ∀ᵐ x ∂paired q A.word, G (A.localField N q x.2) = A.segment N x.1 :=
  agreement_graph_cap hq hN hA hρ (measurable_seqCoeff v _) hΨ hdec
    (indep_paired hq hN hA (hρ.comp (measurable_localField hN hA q)) hloc hv hd hstop)

end IGBlueprint.Lib.N4_1
