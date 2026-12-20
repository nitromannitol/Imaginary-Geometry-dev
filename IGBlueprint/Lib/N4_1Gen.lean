import IGBlueprint.Lib.N4_1StopFacts

/-! # Node 4.1, L3 graph clause from generation by the cap record (IG.tex 1489-1491)

"Together with the restriction these coordinates generate the full field. Thus the graph of
IG I, Theorem 1.2 already uses the cap field."

The explicit decomposition `x.2 = Ψ (ρ …, ξ …)` of report 2313 is replaced by generation in the
weakest form: every value `h φ` of the field is almost surely a Borel function of the cap record
and the exterior coordinates (`Generates`). The reduction rests on two facts:
* a measurable function of the field depends on countably many test values
  (`exists_countable_of_measurableSet_iSup`, `exists_seq_factor`);
* Doob-Dynkin factorization.

Results:
* `agreement_graph_gen`: the graph clause from generation and independence;
* `agreement_graph_gen'`: the same with the stop facts discharged. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N4_1

open IGBlueprint IGBlueprint.Lib.CurveBorel

/-! ### Countably many coordinates -/

/-- A set measurable for a supremum of σ-algebras is measurable for the supremum of countably
many of them. -/
theorem exists_countable_of_measurableSet_iSup {α ι : Type*} {m : ι → MeasurableSpace α}
    {s : Set α} (hs : MeasurableSet[⨆ i, m i] s) :
    ∃ C : Set ι, C.Countable ∧ MeasurableSet[⨆ i ∈ C, m i] s := by
  rw [MeasurableSpace.measurableSet_iSup] at hs
  induction hs with
  | basic t ht =>
    obtain ⟨i, hi⟩ := ht
    refine ⟨{i}, countable_singleton i, ?_⟩
    exact (le_iSup₂ (f := fun j (_ : j ∈ ({i} : Set ι)) => m j) i (mem_singleton i)) t hi
  | empty => exact ⟨∅, countable_empty, @MeasurableSet.empty _ (⨆ i ∈ (∅ : Set ι), m i)⟩
  | compl t _ ih =>
    obtain ⟨C, hC, ht⟩ := ih
    exact ⟨C, hC, ht.compl⟩
  | iUnion f _ ih =>
    choose C hC hf using ih
    refine ⟨⋃ n, C n, countable_iUnion hC, MeasurableSet.iUnion fun n => ?_⟩
    have hle : (⨆ i ∈ C n, m i) ≤ ⨆ i ∈ ⋃ n, C n, m i :=
      biSup_mono fun i hi => mem_iUnion.2 ⟨n, hi⟩
    exact hle _ (hf n)

variable {U : Window}

theorem mfld_eq : (inferInstance : MeasurableSpace (Fld U)) =
    ⨆ φ : Test U, MeasurableSpace.comap (fun h : Fld U => h φ) inferInstance := by
  show MeasurableSpace.comap (fun (h : Fld U) (φ : Test U) => h φ) MeasurableSpace.pi = _
  rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
  congr 1
  funext φ
  rw [MeasurableSpace.comap_comp]
  rfl

theorem mseq_eq (φ : ℕ → Test U) :
    MeasurableSpace.comap (fun (h : Fld U) (n : ℕ) => h (φ n)) MeasurableSpace.pi =
      ⨆ n : ℕ, MeasurableSpace.comap (fun h : Fld U => h (φ n)) inferInstance := by
  rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
  congr 1
  funext n
  rw [MeasurableSpace.comap_comp]
  rfl

/-- **A measurable function of a field depends on countably many test values.** -/
theorem exists_seq_factor {Z : Type} [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
    {F : Fld U → Z} (hF : Measurable F) :
    ∃ (φ : ℕ → Test U) (F₀ : (ℕ → ℝ) → Z), Measurable F₀ ∧ ∀ h, F h = F₀ fun n => h (φ n) := by
  set T := MeasurableSpace.countableGeneratingSet Z
  have hT : ∀ t ∈ T, ∃ C : Set (Test U), C.Countable ∧
      MeasurableSet[⨆ φ ∈ C, MeasurableSpace.comap (fun h : Fld U => h φ) inferInstance]
        (F ⁻¹' t) := by
    intro t ht
    have hm : MeasurableSet[⨆ φ : Test U, MeasurableSpace.comap (fun h : Fld U => h φ)
        inferInstance] (F ⁻¹' t) := by
      rw [← mfld_eq]
      exact hF (MeasurableSpace.measurableSet_countableGeneratingSet ht)
    exact exists_countable_of_measurableSet_iSup hm
  choose! C hC hCm using hT
  set D : Set (Test U) := insert 0 (⋃ t ∈ T, C t)
  have hD : D.Countable :=
    (MeasurableSpace.countable_countableGeneratingSet.biUnion fun t ht => hC t ht).insert 0
  obtain ⟨φ, hφ⟩ := hD.exists_eq_range (insert_nonempty _ _)
  have hFm : Measurable[MeasurableSpace.comap (fun (h : Fld U) (n : ℕ) => h (φ n))
      MeasurableSpace.pi] F := by
    rw [measurable_iff_comap_le,
      ← congrArg (MeasurableSpace.comap F) (MeasurableSpace.generateFrom_countableGeneratingSet
        (α := Z)), MeasurableSpace.comap_generateFrom]
    refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨t, ht, rfl⟩
    rw [mseq_eq]
    refine (iSup₂_le fun ψ hψ => ?_ : (⨆ ψ ∈ C t,
      MeasurableSpace.comap (fun h : Fld U => h ψ) inferInstance) ≤ _) _ (hCm t ht)
    have hψD : ψ ∈ range φ := hφ ▸ mem_insert_of_mem _ (mem_biUnion ht hψ)
    obtain ⟨n, rfl⟩ := hψD
    exact le_iSup (fun n => MeasurableSpace.comap (fun h : Fld U => h (φ n)) inferInstance) n
  obtain ⟨F₀, hF₀, hFe⟩ := hFm.exists_eq_measurable_comp
  exact ⟨φ, F₀, hF₀, fun h => congrFun hFe h⟩

/-! ### The graph clause from generation -/

/-- **Generation**: every field value is almost surely a Borel function of the cap record and
the exterior coordinates. -/
def Generates (q : ℝ) (N : Nest) (A : Launch) {Y : Type} [MeasurableSpace Y]
    (ρ : Fld N.middle.inside → Y) (ξ : HField → ℕ → ℝ) : Prop :=
  ∀ φ : HTest, ∃ g : Y × (ℕ → ℝ) → ℝ, Measurable g ∧
    ∀ᵐ x ∂paired q A.word, x.2 φ = g (ρ (A.localField N q x.2), ξ x.2)

/-- **L3, graph clause, from generation and independence.** -/
theorem agreement_graph_gen {q : ℝ} (hq : 0 < q) {N : Nest} (hN : N.valid) {A : Launch}
    (hA : A.valid N) {Y : Type} [MeasurableSpace Y] {ρ : Fld N.middle.inside → Y}
    (hρ : Measurable ρ) {ξ : HField → ℕ → ℝ} (hξ : Measurable ξ) (hgen : Generates q N A ρ ξ)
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
  obtain ⟨φ, F₀, hF₀m, hF₀⟩ := exists_seq_factor (hSm.comp hF0m)
  choose g hgm hg using fun n => hgen (φ n)
  have hY : Measurable fun x : Curve × HField => ρ (A.localField N q x.2) :=
    hρ.comp ((measurable_localField hN hA q).comp measurable_snd)
  have hZ : Measurable fun x : Curve × HField => ξ x.2 := hξ.comp measurable_snd
  have hX : Measurable fun x : Curve × HField => S x.1 := hSm.comp measurable_fst
  set F₁ : Y × (ℕ → ℝ) → Curve := fun y => F₀ fun n => g n y
  have hF₁ : Measurable F₁ := hF₀m.comp (measurable_pi_iff.2 fun n => hgm n)
  have hXF : ∀ᵐ x ∂P, S x.1 = F₁ (ρ (A.localField N q x.2), ξ x.2) := by
    filter_upwards [hF0, ae_all_iff.2 hg] with x h1 h2
    have e1 : S x.1 = S (F0 x.2) := by rw [h1]
    rw [e1]
    show (S ∘ F0) x.2 = _
    rw [hF₀ x.2]
    exact congrArg F₀ (funext h2)
  have hind' : IndepFun (fun x : Curve × HField => (S x.1, ρ (A.localField N q x.2)))
      (fun x => ξ x.2) P := by
    refine hind.congr ?_ (Eventually.of_forall fun _ => rfl)
    filter_upwards [hSe] with x hx
    rw [hx]
  obtain ⟨G, hGm, hG⟩ := exists_graph_of_indepFun hX hY hZ hF₁ hXF hind'
  refine ⟨G ∘ ρ, hGm.comp hρ, ?_⟩
  filter_upwards [hG, hSe] with x h1 h2
  rw [Function.comp_apply, ← h1, h2]

/-- **L3 clause 1 from generation**, with the independence and the stop facts discharged. -/
theorem agreement_graph_gen' {q : ℝ} (hq : 0 < q) {N : Nest} (hN : N.valid) {A : Launch}
    (hA : A.valid N) {Y : Type} [MeasurableSpace Y] {ρ : Fld N.middle.inside → Y}
    (hρ : Measurable ρ) {K : Set ℂ}
    (hloc : ∀ h k : HField, (∀ φ : HTest, tsupport (φ : ℂ → ℝ) ⊆ K → h φ = k φ) →
      ρ (A.localField N q h) = ρ (A.localField N q k))
    {v : ℕ → HTest} (hv : OrthonormalSeq v) (hd : ∀ i, Disjoint (tsupport (v i : ℂ → ℝ)) K)
    (hvF : ∀ i, Disjoint (tsupport (v i : ℂ → ℝ)) (pt ⁻¹' capF N A))
    (hgen : Generates q N A ρ (seqCoeff v (A.word.mean q))) :
    ∃ G : Fld N.middle.inside → Curve, Measurable G ∧
      ∀ᵐ x ∂paired q A.word, G (A.localField N q x.2) = A.segment N x.1 :=
  agreement_graph_gen hq hN hA hρ (measurable_seqCoeff v _) hgen
    (indep_paired' hq hN hA (hρ.comp (measurable_localField hN hA q)) hloc hv hd
      fun _ _ _ hCC => stopSeq_of_coupling hq hN hA hCC hvF)

/-! ### Generation from the cap reading and exterior density -/

/-- **Almost sure limits of record functions are record functions.** -/
theorem exists_limit_function {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
    {P : Measure Ω} {R : Ω → Y} (hR : Measurable R) {f : Ω → ℝ} (hf : AEMeasurable f P)
    {Z : ℕ → Y → ℝ} (hZ : ∀ j, Measurable (Z j))
    (hlim : Tendsto (fun j => eLpNorm (fun ω => Z j (R ω) - f ω) 2 P) atTop (𝓝 0)) :
    ∃ g : Y → ℝ, Measurable g ∧ ∀ᵐ ω ∂P, f ω = g (R ω) := by
  have hm : TendstoInMeasure P (fun j ω => Z j (R ω)) atTop f :=
    tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num)
      (fun j => ((hZ j).comp hR).aestronglyMeasurable) hf.aestronglyMeasurable
      (by simpa only [Pi.sub_def] using hlim)
  obtain ⟨ns, -, hns⟩ := hm.exists_seq_tendsto_ae
  refine ⟨fun y => limUnder atTop fun i => Z (ns i) y,
    (StronglyMeasurable.limUnder fun i => (hZ (ns i)).stronglyMeasurable).measurable, ?_⟩
  filter_upwards [hns] with ω hω
  exact hω.limUnder_eq.symm

/-- **(ii-a) Cap reading**: field values on tests supported in `K` are Borel functions of the
cap record. -/
def CapRead (q : ℝ) (N : Nest) (A : Launch) {Y : Type} [MeasurableSpace Y]
    (ρ : Fld N.middle.inside → Y) (K : Set ℂ) : Prop :=
  ∀ ψ : HTest, tsupport (ψ : ℂ → ℝ) ⊆ K → ∃ g : Y → ℝ, Measurable g ∧
    ∀ᵐ x ∂paired q A.word, x.2 ψ = g (ρ (A.localField N q x.2))

/-- **(ii-b) Exterior density**: every test is an `L²` limit, in the centered field, of tests
supported in `K` plus finite combinations of the exterior coordinates. -/
def ExtDense (q : ℝ) (A : Launch) (K : Set ℂ) (v : ℕ → HTest) : Prop :=
  ∀ φ : HTest, ∃ (ψ : ℕ → HTest) (n : ℕ → ℕ) (c : ℕ → ℕ → ℝ),
    (∀ j, tsupport (ψ j : ℂ → ℝ) ⊆ K) ∧
    Tendsto (fun j => eLpNorm (fun x : Curve × HField =>
      (x.2 - regular hWin (A.word.mean q))
        (φ - ψ j - ∑ i ∈ Finset.range (n j), c j i • dirTest (v i))) 2 (paired q A.word))
      atTop (𝓝 0)

/-- **Generation from the cap reading and exterior density.** -/
theorem generates_of {q : ℝ} {N : Nest} (hN : N.valid) {A : Launch} (hA : A.valid N)
    {Y : Type} [MeasurableSpace Y] {ρ : Fld N.middle.inside → Y} (hρ : Measurable ρ)
    {K : Set ℂ} {v : ℕ → HTest} (hcap : CapRead q N A ρ K) (hdense : ExtDense q A K v) :
    Generates q N A ρ (seqCoeff v (A.word.mean q)) := by
  intro φ
  obtain ⟨ψ, n, c, hψK, hlim⟩ := hdense φ
  choose g hgm hg using fun j => hcap (ψ j) (hψK j)
  set m := A.word.mean q
  set Rm := regular hWin m
  set Z : ℕ → Y × (ℕ → ℝ) → ℝ := fun j y =>
    Rm φ + g j y.1 - Rm (ψ j) + ∑ i ∈ Finset.range (n j), c j i * y.2 i with hZ
  have hZm : ∀ j, Measurable (Z j) := fun j => by
    refine ((measurable_const.add ((hgm j).comp measurable_fst)).sub measurable_const).add ?_
    exact Finset.measurable_sum _ fun i _ =>
      measurable_const.mul ((measurable_pi_apply i).comp measurable_snd)
  have hR : Measurable fun x : Curve × HField =>
      (ρ (A.localField N q x.2), seqCoeff v m x.2) :=
    (hρ.comp ((measurable_localField hN hA q).comp measurable_snd)).prodMk
      ((measurable_seqCoeff v m).comp measurable_snd)
  refine exists_limit_function hR ((N25_2.measurable_eval φ).comp measurable_snd).aemeasurable
    hZm ?_
  refine hlim.congr' (Eventually.of_forall fun j => ?_)
  rw [← eLpNorm_neg]
  refine eLpNorm_congr_ae ?_
  filter_upwards [hg j] with x hx
  simp only [Pi.neg_apply, hZ, seqCoeff, map_sub, map_sum, map_smul, smul_eq_mul,
    sub_apply, hx]
  ring

end IGBlueprint.Lib.N4_1
