import IGBlueprint.Lib.N4_1L3

/-! # Node 4.1, L3 (iii) along announcing stops

IG.tex 1493-1494: "Cap the stops by announcing times and pass to increasing limits at a possible
threshold." The segment of a launch is cut at the exit of the inner cap, which may come only at
the lifetime. Node 2.2 applies at stops strictly before the lifetime. So take an increasing
sequence of stops `τ n`. For each of them the coefficients are independent of
`𝓕_{τ n} ⊔ σ(remainder)`. These σ-algebras increase, so the coefficients are independent of the
supremum (`indep_coefficients_iSup`). A segment measurable for `⨆ n, 𝓕_{τ n}` is then independent of
the coefficients (`indep_paired_seq`, with the stop input `StopSeq`). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N4_1

open IGBlueprint

/-- **Coefficients are independent of an increasing union of records.** -/
theorem indep_coefficients_iSup {U : Window} {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {G : ℕ → MeasurableSpace Ω}
    (hG : ∀ n, G n ≤ mΩ) (hmono : Monotone G) {h : Ω → Fld U} (hh : Measurable h)
    {m : ℂ → ℝ} {S : ℕ → Ω → Set ℂ} (hPT : ∀ n, ProjectionTest P (G n) h m (S n))
    {k : ℕ} {v : Fin k → Test U} (hv : OrthonormalTests v)
    (hsupp : ∀ n, ∀ᵐ ω ∂P, ∀ i, tsupport (v i : ℂ → ℝ) ⊆ S n ω) :
    Indep (MeasurableSpace.comap (fun ω => coefficients v m (h ω)) inferInstance)
      ((⨆ n, G n) ⊔ observed (remainder v m ∘ h)) P := by
  have hR : observed (remainder v m ∘ h) ≤ mΩ := ((measurable_remainder v m).comp hh).comap_le
  have hind : ∀ n, Indep (G n ⊔ observed (remainder v m ∘ h))
      (MeasurableSpace.comap (fun ω => coefficients v m (h ω)) inferInstance) P :=
    fun n => (indep_coefficients (hG n) hh (hPT n) hv (hsupp n)).symm
  have hsup := indep_iSup_of_directed_le hind (fun n => sup_le (hG n) hR)
    ((measurable_coefficients v m).comp hh).comap_le
    (Monotone.directed_le fun a b hab => sup_le_sup_right (hmono hab) _)
  rw [iSup_sup]
  exact hsup.symm

/-- **Finite lists along increasing records.** -/
theorem indepFun_coefficients_iSup {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {G : ℕ → MeasurableSpace Ω}
    (hG : ∀ n, G n ≤ mΩ) (hmono : Monotone G) {h : Ω → HField} (hh : Measurable h)
    {m : ℂ → ℝ} {S : ℕ → Ω → Set ℂ} (hPT : ∀ n, ProjectionTest P (G n) h m (S n))
    {Y : Type} [MeasurableSpace Y] {L : HField → Y} (hL : Measurable L) {K : Set ℂ}
    (hloc : ∀ h k : HField, (∀ φ : HTest, tsupport (φ : ℂ → ℝ) ⊆ K → h φ = k φ) → L h = L k)
    {k : ℕ} {v : Fin k → HTest} (hv : OrthonormalTests v)
    (hd : ∀ i, Disjoint (tsupport (v i : ℂ → ℝ)) K)
    (hsupp : ∀ n, ∀ᵐ ω ∂P, ∀ i, tsupport (v i : ℂ → ℝ) ⊆ S n ω)
    {Z : Type} [MeasurableSpace Z] {X : Ω → Z} (hX : Measurable[⨆ n, G n] X) :
    IndepFun (fun ω => (X ω, L (h ω))) (fun ω => coefficients v m (h ω)) P := by
  have hind := indep_coefficients_iSup hG hmono hh hPT hv hsupp
  rw [IndepFun_iff_Indep]
  refine indep_of_indep_of_le_left hind.symm ?_
  have hL' : Measurable[observed (remainder v m ∘ h)] fun ω => L (h ω) := by
    have e : (fun ω => L (h ω)) = L ∘ (remainder v m ∘ h) := by
      funext ω
      exact (hloc _ _ fun φ hφ =>
        remainder_apply_of_disjoint v m (h ω) φ fun i => (hd i).mono_right hφ).symm
    rw [e]
    exact hL.comp (comap_measurable _)
  exact ((hX.mono le_sup_left le_rfl).prodMk (hL'.mono le_sup_right le_rfl)).comap_le

/-- **The coefficient sequence along increasing records.** -/
theorem indepFun_seqCoeff_iSup {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {G : ℕ → MeasurableSpace Ω}
    (hG : ∀ n, G n ≤ mΩ) (hmono : Monotone G) {h : Ω → HField} (hh : Measurable h)
    {m : ℂ → ℝ} {S : ℕ → Ω → Set ℂ} (hPT : ∀ n, ProjectionTest P (G n) h m (S n))
    {Y : Type} [MeasurableSpace Y] {L : HField → Y} (hL : Measurable L) {K : Set ℂ}
    (hloc : ∀ h k : HField, (∀ φ : HTest, tsupport (φ : ℂ → ℝ) ⊆ K → h φ = k φ) → L h = L k)
    {v : ℕ → HTest} (hv : OrthonormalSeq v)
    (hd : ∀ i, Disjoint (tsupport (v i : ℂ → ℝ)) K)
    (hsupp : ∀ n, ∀ᵐ ω ∂P, ∀ i, tsupport (v i : ℂ → ℝ) ⊆ S n ω)
    {Z : Type} [MeasurableSpace Z] {X : Ω → Z} (hX : Measurable[⨆ n, G n] X) :
    IndepFun (fun ω => (X ω, L (h ω))) (fun ω => seqCoeff v m (h ω)) P := by
  refine indepFun_of_prefix ((hX.mono (iSup_le hG) le_rfl).prodMk (hL.comp hh))
    ((measurable_seqCoeff v m).comp hh) fun k => ?_
  simp only [pre_seqCoeff]
  exact indepFun_coefficients_iSup hG hmono hh hPT hL hloc (orthonormal_pre hv k)
    (fun i => hd i) (fun n => (hsupp n).mono fun ω hω i => hω i) hX

/-- The stop input along announcing stops, for one coupling. -/
def StopSeq (q : ℝ) (N : Nest) (A : Launch) {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Stage) (v : ℕ → HTest) : Prop :=
  ∀ r : RecordedDrive A.word X, ∃ (τ : ℕ → Ω → ℝ≥0∞)
    (hτ : ∀ n, IsStoppingTime (driveInfo P A.word X r) (τ n)),
    (∀ n, ∀ᵐ ω ∂P, τ n ω < (X ω).life) ∧ Monotone τ ∧
    (∃ S : Ω → Curve, Measurable[⨆ n, (hτ n).measurableSpace] S ∧
      S =ᵐ[P] fun ω => A.segment N (X ω).path) ∧
    ∀ n, ∀ᵐ ω ∂P, ∀ i, tsupport (v i : ℂ → ℝ) ⊆ H \ (H ∩ (X ω).track (τ n ω).toNNReal)

/-- **L3 (iii) along announcing stops.** -/
theorem indep_paired_seq {q : ℝ} (hq : 0 < q) {N : Nest} (hN : N.valid) {A : Launch}
    (hA : A.valid N) {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField}
    (hC : SignedCoupling q A.word P F X B h)
    (hlaw : HasLawOn P (fun ω => ((X ω).path, h ω)) (paired q A.word))
    {Y : Type} [MeasurableSpace Y] {L : HField → Y} (hL : Measurable L) {K : Set ℂ}
    (hloc : ∀ h k : HField, (∀ φ : HTest, tsupport (φ : ℂ → ℝ) ⊆ K → h φ = k φ) → L h = L k)
    {v : ℕ → HTest} (hv : OrthonormalSeq v)
    (hd : ∀ i, Disjoint (tsupport (v i : ℂ → ℝ)) K)
    (hstop : StopSeq q N A P X v) :
    IndepFun (fun x : Curve × HField => (A.segment N x.1, L x.2))
      (fun x => seqCoeff v (A.word.mean q) x.2) (paired q A.word) := by
  have hw : A.word.ordered := hA.1.1
  haveI : IsProbabilityMeasure P := hC.1
  have hh : Measurable h := hC.2.1.2.1
  obtain ⟨-, r, -, hAt⟩ := n2_2 q A.word hq hw P F X B h hC
  obtain ⟨τ, hτ, hτζ, hmono, ⟨S, hSm, hSe⟩, hsupp⟩ := hstop r
  have hPT : ∀ n, ProjectionTest P (hτ n).measurableSpace h (A.word.mean q)
      (fun ω => H \ (H ∩ (X ω).track (τ n ω).toNNReal)) :=
    fun n => (hAt (τ n) (hτ n) (hτζ n)).2.2.1
  have hG : ∀ n, (hτ n).measurableSpace ≤ mΩ := fun n => (hτ n).measurableSpace_le
  have hGm : Monotone fun n => (hτ n).measurableSpace :=
    fun a b hab => (hτ a).measurableSpace_mono (hτ b) (hmono hab)
  have hind := indepFun_seqCoeff_iSup hG hGm hh hPT hL hloc hv hd hsupp hSm
  haveI := isProbabilityMeasure_paired hq hw
  rw [← hlaw.2]
  have hseg : AEMeasurable (fun x : Curve × HField => A.segment N x.1) (paired q A.word) :=
    (aemeasurable_segment_curve hq hN hA).comp_measurable measurable_fst
  refine indepFun_of_map hlaw.1 ?_ ?_ ?_
  · rw [hlaw.2]
    exact hseg.prodMk (hL.comp measurable_snd).aemeasurable
  · exact ((measurable_seqCoeff v _).comp measurable_snd).aemeasurable
  · refine hind.congr ?_ (Eventually.of_forall fun _ => rfl)
    filter_upwards [hSe] with ω hω
    simp only [Function.comp_apply, hω]

/-- **L3 (iii)** from the announcing-stop input for every completed coupling. -/
theorem indep_paired' {q : ℝ} (hq : 0 < q) {N : Nest} (hN : N.valid) {A : Launch}
    (hA : A.valid N)
    {Y : Type} [MeasurableSpace Y] {L : HField → Y} (hL : Measurable L) {K : Set ℂ}
    (hloc : ∀ h k : HField, (∀ φ : HTest, tsupport (φ : ℂ → ℝ) ⊆ K → h φ = k φ) → L h = L k)
    {v : ℕ → HTest} (hv : OrthonormalSeq v)
    (hd : ∀ i, Disjoint (tsupport (v i : ℂ → ℝ)) K)
    (hstop : ∀ (e : Experiment) (X : e.space → Stage) (h : e.space → HField),
      CompletedCoupling q A.word e.law X h → StopSeq q N A e.law X v) :
    IndepFun (fun x : Curve × HField => (A.segment N x.1, L x.2))
      (fun x => seqCoeff v (A.word.mean q) x.2) (paired q A.word) := by
  have hw : A.word.ordered := hA.1.1
  obtain ⟨e, X, h, hCC, hXh, hlaw⟩ := coupled_spec hq hw
  obtain ⟨-, ⟨F, B, hC⟩, -⟩ := id hCC
  have hlaw' : HasLawOn e.law (fun ω => ((X ω).path, h ω)) (paired q A.word) := by
    have hpp := aemeasurable_pathPair hq hw
    rw [← hlaw] at hpp
    refine ⟨hpp.comp_aemeasurable hXh, ?_⟩
    unfold paired
    rw [← hlaw, AEMeasurable.map_map_of_aemeasurable hpp hXh]
    rfl
  exact indep_paired_seq hq hN hA hC hlaw' hL hloc hv hd (hstop e X h hCC)

end IGBlueprint.Lib.N4_1
