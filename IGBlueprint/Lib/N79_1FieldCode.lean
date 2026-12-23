import IGBlueprint.Lib.N79_1CrossSets
import IGBlueprint.Fields
import LQGMetric.Field.StandardBorelDistOn

/-! One coordinate space for the fields of all windows (node 79.1): the values on a fixed countable family of test
functions whose supports are finite unions of rational discs. Each window has a measurable decoder. -/

set_option autoImplicit false

namespace IGBlueprint.Lib.N79_1Field

open MeasureTheory Set Filter TopologicalSpace IGBlueprint IGBlueprint.Lib.N79_1Cross
open scoped Topology Distributions

/-- A finite union of closed rational discs. -/
def block (l : List Disc) : Compacts ℂ :=
  ⟨⋃ i ∈ {i | i ∈ l}, IGBlueprint.Lib.N79_1Cross.disc i, (List.finite_toSet l).isCompact_biUnion fun _ _ => isCompact_closedBall _ _⟩

/-- A dense sequence among the smooth functions supported in the block. -/
noncomputable def seq (l : List Disc) : ℕ → 𝓓^{⊤}_{block l}(ℂ, ℝ) :=
  Classical.choose (exists_dense_seq 𝓓^{⊤}_{block l}(ℂ, ℝ))

theorem denseRange_seq (l : List Disc) : DenseRange (seq l) :=
  Classical.choose_spec (exists_dense_seq 𝓓^{⊤}_{block l}(ℂ, ℝ))

abbrev Index := List Disc × ℕ

abbrev Code := Index → ℝ

open scoped Classical in
/-- The values of a field of the window `U` on the family; zero where the block does not fit in `U`. -/
noncomputable def code (U : Window) (h : Fld U) : Code := fun j =>
  if hj : (block j.1 : Set ℂ) ⊆ U then h (TestFunction.ofSupportedIn hj (seq j.1 j.2)) else 0

theorem measurable_code (U : Window) : Measurable (code U) := by
  classical
  refine measurable_pi_iff.2 fun j => ?_
  by_cases hj : (block j.1 : Set ℂ) ⊆ U
  · simp only [code, dif_pos hj]
    exact LQGMetric.measurable_distOn_apply _
  · simp only [code, dif_neg hj]
    exact measurable_const

theorem exists_block {U : Set ℂ} (hU : IsOpen U) {C : Set ℂ} (hC : IsCompact C) (hCU : C ⊆ U) :
    ∃ l : List Disc, C ⊆ block l ∧ (block l : Set ℂ) ⊆ U := by
  have h : ∀ x : C, ∃ i : Disc, (x : ℂ) ∈ IGBlueprint.Lib.N79_1Cross.inner i ∧ IGBlueprint.Lib.N79_1Cross.disc i ⊆ U := fun x =>
    exists_disc hU (hCU x.2)
  choose i hi hiU using h
  obtain ⟨t, ht⟩ := hC.elim_finite_subcover (fun x : C => IGBlueprint.Lib.N79_1Cross.inner (i x))
    (fun x => Metric.isOpen_ball) (fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, hi _⟩)
  refine ⟨t.toList.map i, fun x hx => ?_, ?_⟩
  · obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht hx)
    refine mem_biUnion (x := i y) ?_ (Metric.ball_subset_closedBall hxy)
    exact List.mem_map_of_mem (Finset.mem_toList.2 hy)
  · refine iUnion₂_subset fun k hk => ?_
    obtain ⟨y, _, rfl⟩ := List.mem_map.1 hk
    exact hiU y

theorem injective_code (U : Window) : Function.Injective (code U) := by
  classical
  intro h₁ h₂ e
  ext φ
  obtain ⟨l, hl, hlU⟩ := exists_block U.isOpen φ.hasCompactSupport.isCompact φ.tsupport_subset
  let ψ : 𝓓^{⊤}_{block l}(ℂ, ℝ) :=
    ⟨φ, φ.contDiff, fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx (hl h)⟩
  have hψ : TestFunction.ofSupportedIn hlU ψ = φ := by ext; rfl
  have hc : ∀ h : Fld U, Continuous fun χ : 𝓓^{⊤}_{block l}(ℂ, ℝ) => h (TestFunction.ofSupportedIn hlU χ) :=
    fun h => (map_continuous h).comp (TestFunction.ofSupportedInCLM ℝ hlU).continuous
  have := (denseRange_seq l).equalizer (hc h₁) (hc h₂) (funext fun k => by
    have := congrFun e (l, k)
    simpa only [code, dif_pos hlU, Function.comp_apply] using this)
  have := congrFun this ψ
  simpa [hψ] using this

theorem embedding_code (U : Window) : MeasurableEmbedding (code U) :=
  haveI : StandardBorelSpace (Fld U) := LQGMetric.standardBorelSpace_distOn U
  (measurable_code U).measurableEmbedding (injective_code U)

/-- The field of the window `U` read from a code. -/
noncomputable def decode (U : Window) : Code → Fld U := Function.extend (code U) id fun _ => 0

theorem measurable_decode (U : Window) : Measurable (decode U) :=
  (embedding_code U).measurable_extend measurable_id measurable_const

theorem decode_code (U : Window) (h : Fld U) : decode U (code U h) = h :=
  (injective_code U).extend_apply _ _ h

/-- The law of the code gives back the law of the field. -/
theorem map_decode (U : Window) (μ : Measure (Fld U)) : (μ.map (code U)).map (decode U) = μ := by
  rw [Measure.map_map (measurable_decode U) (measurable_code U)]
  have : decode U ∘ code U = id := funext fun h => decode_code U h
  rw [this, Measure.map_id]

/-- A fixed compact set lies in the window on a measurable set of windows. -/
theorem measurableSet_subset_window {K : Set ℂ} (hK : IsCompact K) : MeasurableSet {U : Window | K ⊆ points U} := by
  have gen : ∀ O : Set ℂ, IsOpen O → MeasurableSet {V : Window | O ⊆ points V} := by
    intro O hO
    have h : MeasurableSet {V : Window | (O \ points V).Nonempty} :=
      MeasurableSpace.measurableSet_generateFrom ⟨O, hO, rfl⟩
    have e : {V : Window | O ⊆ points V} = {V : Window | (O \ points V).Nonempty}ᶜ := by
      ext V
      simp only [mem_setOf_eq, mem_compl_iff, diff_nonempty, not_not]
    rw [e]
    exact h.compl
  have e : {U : Window | K ⊆ points U} =
      ⋃ l ∈ {l : List Disc | K ⊆ ⋃ i ∈ {i | i ∈ l}, IGBlueprint.Lib.N79_1Cross.inner i},
        ⋂ i ∈ {i | i ∈ l}, {U : Window | IGBlueprint.Lib.N79_1Cross.inner (i.1, 2 * i.2) ⊆ points U} := by
    ext U
    simp only [mem_setOf_eq, mem_iUnion, mem_iInter, exists_prop]
    constructor
    · intro hKU
      have h : ∀ x : K, ∃ i : Disc, (x : ℂ) ∈ IGBlueprint.Lib.N79_1Cross.inner i ∧
          IGBlueprint.Lib.N79_1Cross.inner (i.1, 2 * i.2) ⊆ points U := by
        intro x
        obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 U.isOpen x.1 (hKU x.2)
        obtain ⟨r, hr0, hr1⟩ := exists_rat_btwn (show ε/6 < ε/3 by linarith)
        obtain ⟨a, ha0, ha1⟩ := exists_rat_btwn (show x.1.re - ε/16 < x.1.re + ε/16 by linarith)
        obtain ⟨b, hb0, hb1⟩ := exists_rat_btwn (show x.1.im - ε/16 < x.1.im + ε/16 by linarith)
        have hd : dist x.1 (centre ((a, b), r)) < ε/8 := by
          rw [dist_eq_norm]
          refine lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _) ?_
          have h1 : |(x.1 - centre ((a, b), r)).re| < ε/16 := by
            simp [centre, abs_lt]; constructor <;> linarith
          have h2 : |(x.1 - centre ((a, b), r)).im| < ε/16 := by
            simp [centre, abs_lt]; constructor <;> linarith
          linarith
        refine ⟨((a, b), r), Metric.mem_ball.2 (by dsimp only; linarith), fun w hw => hsub ?_⟩
        have hw' : dist w (centre ((a, b), r)) < 2 * (r : ℝ) := by
          have := Metric.mem_ball.1 hw
          simpa [IGBlueprint.Lib.N79_1Cross.inner, centre] using this
        rw [Metric.mem_ball]
        have := dist_triangle_right w x.1 (centre ((a, b), r))
        linarith
      choose i hi hiU using h
      obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x : K => IGBlueprint.Lib.N79_1Cross.inner (i x))
        (fun x => Metric.isOpen_ball) (fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, hi _⟩)
      refine ⟨t.toList.map i, fun x hx => ?_, fun k hk => ?_⟩
      · obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht hx)
        exact mem_biUnion (x := i y) (List.mem_map_of_mem (Finset.mem_toList.2 hy)) hxy
      · obtain ⟨y, _, rfl⟩ := List.mem_map.1 hk
        exact hiU y
    · rintro ⟨l, hl, h⟩ x hx
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (hl hx)
      refine h i hi ?_
      have hr : (0:ℝ) < i.2 := lt_of_le_of_lt dist_nonneg (Metric.mem_ball.1 hxi)
      refine Metric.ball_subset_ball ?_ hxi
      show (i.2 : ℝ) ≤ ((2 * i.2 : ℚ) : ℝ)
      push_cast
      linarith
  rw [e]
  refine MeasurableSet.biUnion (to_countable _) fun l _ => ?_
  exact MeasurableSet.biInter (List.finite_toSet l).countable fun i _ => gen _ Metric.isOpen_ball

/-- The code is jointly Borel along a Borel family of windows, coordinate by coordinate. -/
theorem measurableSet_block_fits {Y : Type*} [MeasurableSpace Y] {W : Y → Window} (hW : Measurable W)
    (l : List Disc) : MeasurableSet {y | (block l : Set ℂ) ⊆ points (W y)} :=
  hW (measurableSet_subset_window (block l).isCompact)

/-! ### A condition on the unique solution -/

/-- Where the solution of a Borel relation is unique, it is a measurable function, so a universally measurable
condition on the solution is measurable. -/
theorem nm_exists_unique {Y Z : Type*} [MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace Z]
    [StandardBorelSpace Z] (μ : Measure Y) [IsFiniteMeasure μ] {G S : Set (Y × Z)} (hG : MeasurableSet G)
    (hu : ∀ᵐ y ∂μ, ∀ z z', (y, z) ∈ G → (y, z') ∈ G → z = z')
    (hS : ∀ ν : Measure (Y × Z), IsFiniteMeasure ν → NullMeasurableSet S ν) :
    NullMeasurableSet {y | ∃ z, (y, z) ∈ G ∧ (y, z) ∈ S} μ := by
  cases isEmpty_or_nonempty Z with
  | inl h =>
    have : {y : Y | ∃ z, (y, z) ∈ G ∧ (y, z) ∈ S} = ∅ := by
      ext y; simp [h.false]
    rw [this]; exact nullMeasurableSet_empty
  | inr h =>
    obtain ⟨z0⟩ := h
    set N := toMeasurable μ {y | ¬ ∀ z z', (y, z) ∈ G → (y, z') ∈ G → z = z'} with hN
    have hN0 : μ N = 0 := by
      rw [hN, measure_toMeasurable]; exact hu
    have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
    set G' := G ∩ (Prod.fst ⁻¹' N)ᶜ with hG'
    have hG'm : MeasurableSet G' := hG.inter (measurable_fst hNm).compl
    have uniq : ∀ a b : Y × Z, a ∈ G' → b ∈ G' → a.1 = b.1 → a = b := by
      rintro ⟨y, z⟩ ⟨y', z'⟩ ha hb rfl
      have : ∀ z z', (y, z) ∈ G → (y, z') ∈ G → z = z' := by
        by_contra hc
        exact ha.2 (subset_toMeasurable _ _ hc)
      rw [this z z' ha.1 hb.1]
    haveI : StandardBorelSpace G' := hG'm.standardBorel
    have he : MeasurableEmbedding fun a : G' => (a : Y × Z).1 :=
      (measurable_fst.comp measurable_subtype_coe).measurableEmbedding fun a b hab =>
        Subtype.ext (uniq _ _ a.2 b.2 hab)
    set f : Y → Z := Function.extend (fun a : G' => (a : Y × Z).1) (fun a => (a : Y × Z).2) fun _ => z0 with hf
    have hfm : Measurable f := he.measurable_extend (measurable_snd.comp measurable_subtype_coe) measurable_const
    have hfa : ∀ a ∈ G', f a.1 = a.2 := fun a ha => by
      exact he.injective.extend_apply _ _ ⟨a, ha⟩
    set D := range fun a : G' => (a : Y × Z).1 with hD
    have hDm : MeasurableSet D := he.measurableSet_range
    have hg : Measurable fun y => (y, f y) := measurable_id.prodMk hfm
    have hp : NullMeasurableSet ((fun y => (y, f y)) ⁻¹' S) μ :=
      (hS (μ.map fun y => (y, f y)) inferInstance).preimage ⟨hg, Measure.AbsolutelyContinuous.rfl⟩
    refine (hDm.nullMeasurableSet.inter hp).congr ?_
    have : ∀ᵐ y ∂μ, y ∉ N := measure_eq_zero_iff_ae_notMem.1 hN0
    filter_upwards [this] with y hy
    refine propext ⟨?_, ?_⟩
    · rintro ⟨⟨a, rfl⟩, hs⟩
      have hs' : ((a : Y × Z).1, f (a : Y × Z).1) ∈ S := hs
      rw [hfa _ a.2] at hs'
      exact ⟨_, a.2.1, hs'⟩
    · rintro ⟨z, hz, hs⟩
      have ha : (y, z) ∈ G' := ⟨hz, hy⟩
      refine ⟨⟨⟨(y, z), ha⟩, rfl⟩, ?_⟩
      show (y, f y) ∈ S
      rw [hfa _ ha]
      exact hs

end IGBlueprint.Lib.N79_1Field
