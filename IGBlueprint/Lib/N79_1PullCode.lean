import IGBlueprint.Lib.N79_1FieldCode
import IGBlueprint.Lib.N79_1DiskMap
import IGBlueprint.Lib.N21_2FinPull
import IGBlueprint.Lib.N22_1MarkovCore

/-! A field pulled back by a conformal map, with a function added, has a code which is a Borel function of the
parameter of the map and of the code of the field, also when the window of the field depends on the parameter. -/

set_option autoImplicit false

open MeasureTheory Set Filter TopologicalSpace Metric
open scoped Topology Distributions Classical
open IGBlueprint IGBlueprint.Lib.N79_1Cross IGBlueprint.Lib.N79_1Field
open LQGMetric InteractingSLE.GFF

noncomputable section

namespace IGBlueprint.Lib.N79_1PullCode

/-- The values of the field of the window `U` which survive in the block `l`. -/
def trunc (l : List Disc) (z : Code) : Code := fun j =>
  if (block j.1 : Set ℂ) ⊆ interior (block l : Set ℂ) then z j else 0

theorem measurable_trunc (l : List Disc) : Measurable (trunc l) := by
  refine measurable_pi_iff.2 fun j => ?_
  unfold trunc
  split
  · exact measurable_pi_apply j
  · exact measurable_const

/-- The open interior of the block. -/
def blockWin (l : List Disc) : Window := ⟨interior (block l : Set ℂ), isOpen_interior⟩

theorem asTest_apply {U : Window} {φ : ℂ → ℝ} (hd : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ points U) (z : ℂ) : asTest U φ z = φ z := by
  have h : ∃ ψ : Test U, ∀ z, ψ z = φ z := ⟨⟨φ, hd, hc, hs⟩, fun _ => rfl⟩
  exact Classical.epsilon_spec (p := fun ψ : Test U => ∀ z, ψ z = φ z) h z

theorem restrict_apply {U W : Window} (h : W ≤ U) (T : Fld U) (φ : Test W) :
    restrictField W T φ = T (asTest U φ) := by
  have hex : ∃ k : Fld W, ∀ φ : Test W, k φ = T (asTest U φ) := by
    refine ⟨restrictField W T, fun χ => ?_⟩
    have hs : tsupport (χ : ℂ → ℝ) ⊆ points U := χ.tsupport_subset.trans h
    have e : asTest U χ = TestFunction.monoCLM ℝ χ := by
      ext z
      rw [asTest_apply χ.contDiff χ.hasCompactSupport hs, TestFunction.monoCLM_apply, if_pos ⟨le_rfl, h⟩]
    rw [e, N25_2.restrictField_eq h T, restrictDist_apply]
  exact Classical.epsilon_spec (p := fun k : Fld W => ∀ φ : Test W, k φ = T (asTest U φ)) hex φ

theorem code_restrict {U : Window} {l : List Disc} (h : blockWin l ≤ U) (T : Fld U) :
    code (blockWin l) (restrictField (blockWin l) T) = trunc l (code U T) := by
  funext j
  unfold code trunc
  by_cases hj : (block j.1 : Set ℂ) ⊆ interior (block l : Set ℂ)
  · have hjU : (block j.1 : Set ℂ) ⊆ U := hj.trans h
    simp only [dif_pos (show (block j.1 : Set ℂ) ⊆ blockWin l from hj), if_pos hj, dif_pos hjU]
    rw [restrict_apply h]
    congr 1
    ext z
    rw [asTest_apply]
    · rfl
    · exact TestFunction.contDiff _
    · exact TestFunction.hasCompactSupport _
    · exact (TestFunction.tsupport_subset _).trans h
  · rw [dif_neg (show ¬(block j.1 : Set ℂ) ⊆ blockWin l from hj), if_neg hj]

variable {Ω : Type} [MeasurableSpace Ω] {V : Window} {U : Ω → Window} {f : Ω → ℂ → ℂ} {g : Ω → ℂ → ℝ}

theorem measurableSet_mapsInto {K O : Set ℂ} (hK : IsCompact K) (hO : IsOpen O)
    (hf : ∀ ω, ContinuousOn (f ω) K) (hfm : ∀ z ∈ K, Measurable fun ω => f ω z) :
    MeasurableSet {ω | MapsTo (f ω) K O} := by
  by_cases hOne : Oᶜ.Nonempty
  · have : CompactSpace K := isCompact_iff_compactSpace.1 hK
    have h := N79_1Disk.measurableSet_exists_zero (X := Ω) (K := K)
      (g := fun ω z => infDist (f ω (z : ℂ)) Oᶜ)
      (fun ω => (continuous_infDist_pt _).comp (continuousOn_iff_continuous_domRestrict.1 (hf ω)))
      (fun z => (continuous_infDist_pt _).measurable.comp (hfm z z.2)) (fun _ _ => infDist_nonneg)
    refine (congrArg MeasurableSet ?_).mp h.compl
    ext ω
    have key : ∀ w : ℂ, infDist w Oᶜ = 0 ↔ w ∉ O := fun w =>
      (hO.isClosed_compl.mem_iff_infDist_zero hOne).symm
    simp only [mem_compl_iff, mem_setOf_eq, not_exists, key, not_not]
    exact ⟨fun h z hz => h ⟨z, hz⟩, fun h z => h z.2⟩
  · have : O = univ := by rwa [not_nonempty_iff_eq_empty, compl_empty_iff] at hOne
    simp [this, mapsTo_univ]

theorem measurableSet_covers {B K : Set ℂ} (hK : IsCompact K) (hKne : K.Nonempty)
    (hf : ∀ ω, ContinuousOn (f ω) K) (hfm : ∀ z ∈ K, Measurable fun ω => f ω z) :
    MeasurableSet {ω | B ⊆ f ω '' K} := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have : Nonempty K := hKne.to_subtype
  obtain ⟨D, hD, hDd⟩ := exists_countable_dense K
  obtain ⟨E, hE, hEd⟩ := exists_countable_dense B
  have hDn : D.Nonempty := hDd.nonempty
  have hm : ∀ b : ℂ, Measurable fun ω => ⨅ z : D, edist b (f ω (z : K)) := by
    intro b
    have : Countable D := hD.to_subtype
    exact Measurable.iInf fun z => measurable_const.edist (hfm _ (z : K).2)
  have key : ∀ ω (b : ℂ), (⨅ z : D, edist b (f ω (z : K))) = 0 ↔ b ∈ f ω '' K := by
    intro ω b
    have hc : Continuous fun z : K => f ω (z : ℂ) := continuousOn_iff_continuous_domRestrict.1 (hf ω)
    have himg : f ω '' K = range fun z : K => f ω (z : ℂ) := by
      ext w
      simp [mem_image]
    have hclosed : IsClosed (f ω '' K) := (hK.image_of_continuousOn (hf ω)).isClosed
    have hinf : (⨅ z : D, edist b (f ω (z : K))) = infEDist b (range fun z : K => f ω (z : ℂ)) := by
      apply le_antisymm
      · rw [Metric.le_infEDist]
        rintro w ⟨z, rfl⟩
        have hcl : IsClosed {z : K | (⨅ d : D, edist b (f ω (d : K))) ≤ edist b (f ω (z : ℂ))} :=
          isClosed_le continuous_const (continuous_const.edist hc)
        have hsub : D ⊆ {z : K | (⨅ d : D, edist b (f ω (d : K))) ≤ edist b (f ω (z : ℂ))} :=
          fun d hd => iInf_le (fun d : D => edist b (f ω (d : K))) ⟨d, hd⟩
        exact (hcl.closure_subset_iff.2 hsub) (hDd z)
      · exact le_iInf fun d => Metric.infEDist_le_edist_of_mem ⟨(d : K), rfl⟩
    rw [hinf, ← himg, ← Metric.mem_closure_iff_infEDist_zero, hclosed.closure_eq]
  have e : {ω | B ⊆ f ω '' K} = ⋂ b ∈ E, {ω | (⨅ z : D, edist (b : ℂ) (f ω (z : K))) = 0} := by
    ext ω
    simp only [mem_setOf_eq, mem_iInter]
    constructor
    · intro h b _
      exact (key ω b).2 (h b.2)
    · intro h x hx
      have hcl : IsClosed {b : B | (b : ℂ) ∈ f ω '' K} :=
        (hK.image_of_continuousOn (hf ω)).isClosed.preimage continuous_subtype_val
      have hsub : E ⊆ {b : B | (b : ℂ) ∈ f ω '' K} := fun b hb => (key ω b).1 (h b hb)
      exact (hcl.closure_subset_iff.2 hsub) (hEd ⟨x, hx⟩)
  rw [e]
  exact MeasurableSet.biInter hE fun b _ => (hm _) (measurableSet_singleton 0)

/-- One test function: its value after the pull back is a Borel function of the parameter and the code. -/
theorem exists_pull_value (hf : ∀ ω, DifferentiableOn ℂ (f ω) (points V)) (hi : ∀ ω, InjOn (f ω) (points V))
    (hU : ∀ ω, MapsTo (f ω) (points V) (points (U ω))) (hfm : ∀ z ∈ points V, Measurable fun ω => f ω z)
    (hg : ∀ ω, ContinuousOn (g ω) (points V)) (hgm : ∀ z ∈ points V, Measurable fun ω => g ω z)
    (φ : Test V) : ∃ G : Ω × Code → ℝ, Measurable G ∧ ∀ ω (h : Fld (U ω)),
      G (ω, code (U ω) h) = pullAdd V (f ω) (g ω) h φ := by
  obtain ⟨V₁, hV₁o, hφ1, h1V, hV₁c⟩ := exists_open_between_and_isCompact_closure
    φ.hasCompactSupport.isCompact V.isOpen φ.tsupport_subset
  obtain ⟨V₂, hV₂o, h12, h2V, hV₂c⟩ := exists_open_between_and_isCompact_closure hV₁c V.isOpen h1V
  set V' : Window := ⟨V₁, hV₁o⟩ with hV'
  have hV'V : points V' ⊆ points V := subset_closure.trans h1V
  set φ' : Test V' := ⟨φ, φ.contDiff, φ.hasCompactSupport, hφ1⟩ with hφ'
  set S : List Disc → Set Ω := fun l =>
    {ω | MapsTo (f ω) (closure V₁) (⋃ i ∈ {i | i ∈ l}, N79_1Cross.inner i) ∧
      (block l : Set ℂ) ⊆ f ω '' closure V₂} with hS
  have hSm : ∀ l, MeasurableSet (S l) := by
    intro l
    by_cases hne : (closure V₂).Nonempty
    · exact (measurableSet_mapsInto hV₁c (isOpen_biUnion fun _ _ => isOpen_ball)
        (fun ω => (hf ω).continuousOn.mono h1V) (fun z hz => hfm z (h1V hz))).inter
        (measurableSet_covers hV₂c hne (fun ω => (hf ω).continuousOn.mono h2V) (fun z hz => hfm z (h2V hz)))
    · rw [not_nonempty_iff_eq_empty] at hne
      have h1e : closure V₁ = ∅ := subset_empty_iff.1 ((h12.trans subset_closure).trans hne.le)
      by_cases hb : (block l : Set ℂ) ⊆ ∅
      · have : S l = univ := by
          ext ω
          simp only [hS, hne, h1e, image_empty, mem_setOf_eq, mem_univ, iff_true]
          exact ⟨mapsTo_empty _ _, hb⟩
        rw [this]
        exact MeasurableSet.univ
      · have : S l = ∅ := by
          ext ω
          simp only [hS, hne, image_empty, mem_setOf_eq, mem_empty_iff_false, iff_false]
          exact fun h => hb h.2
        rw [this]
        exact MeasurableSet.empty
  have hinner : ∀ l : List Disc, (⋃ i ∈ {i | i ∈ l}, N79_1Cross.inner i) ⊆ interior (block l : Set ℂ) := by
    intro l
    refine interior_maximal ?_ (isOpen_biUnion fun _ _ => isOpen_ball)
    exact iUnion₂_mono fun _ _ => ball_subset_closedBall
  have hWU : ∀ l ω, ω ∈ S l → blockWin l ≤ U ω := by
    intro l ω h x hx
    obtain ⟨z, hz, rfl⟩ := h.2 (interior_subset hx)
    exact hU ω (h2V hz)
  have hmaps : ∀ l ω, ω ∈ S l → MapsTo (f ω) (points V') (points (blockWin l)) := fun l ω h z hz =>
    hinner l (h.1 (subset_closure hz))
  have hex : ∀ ω, ∃ l, ω ∈ S l := by
    intro ω
    have hopen : IsOpen (f ω '' V₂) := SmallGammaGeodesics.CC.isOpen_image_conf hV₂o
      ((hf ω).mono (subset_closure.trans h2V)) ((hi ω).mono (subset_closure.trans h2V))
    have hK : IsCompact (f ω '' closure V₁) := hV₁c.image_of_continuousOn ((hf ω).continuousOn.mono h1V)
    have h : ∀ x : f ω '' closure V₁, ∃ i : Disc, (x : ℂ) ∈ N79_1Cross.inner i ∧ N79_1Cross.disc i ⊆ f ω '' V₂ :=
      fun x => exists_disc hopen (image_mono h12 x.2)
    choose d hd hdU using h
    obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x : f ω '' closure V₁ => N79_1Cross.inner (d x))
      (fun x => isOpen_ball) (fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, hd _⟩)
    refine ⟨t.toList.map d, fun z hz => ?_, fun x hx => ?_⟩
    · obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht (mem_image_of_mem _ hz))
      exact mem_iUnion₂.2 ⟨d y, List.mem_map_of_mem (Finset.mem_toList.2 hy), hxy⟩
    · obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.1 hx
      obtain ⟨y, _, rfl⟩ := List.mem_map.1 hk
      exact image_mono subset_closure (hdU y hxk)
  have hval : ∀ l ω, ω ∈ S l → ∀ h : Fld (U ω),
      pullAdd V' (f ω) (g ω) (restrictField (blockWin l) h) φ' = pullAdd V (f ω) (g ω) h φ := by
    intro l ω hl h
    obtain ⟨P, hP, -, hPv⟩ := N21_2Fin.pullAdd_formula_with_testValues (hf ω) (hi ω) (hU ω)
    obtain ⟨Q, hQ, -, hQv⟩ := N21_2Fin.pullAdd_formula_with_testValues (U := blockWin l)
      ((hf ω).mono hV'V) ((hi ω).mono hV'V) (hmaps l ω hl)
    rw [hPv (g ω) (hg ω) h φ, hQv (g ω) ((hg ω).mono hV'V) _ φ', restrict_apply (hWU l ω hl)]
    have e : asTest (U ω) (Q φ') = P φ := by
      ext y
      rw [asTest_apply (Q φ').contDiff (Q φ').hasCompactSupport
        ((Q φ').tsupport_subset.trans (hWU l ω hl)), hQ, hP]
      change (f ω '' V₁).indicator (fun z => ‖deriv (Function.invFunOn (f ω) V₁) z‖ ^ 2 *
          φ (Function.invFunOn (f ω) V₁ z)) y =
        (f ω '' points V).indicator (fun z => ‖deriv (Function.invFunOn (f ω) (points V)) z‖ ^ 2 *
          φ (Function.invFunOn (f ω) (points V) z)) y
      have hinv : EqOn (Function.invFunOn (f ω) V₁) (Function.invFunOn (f ω) (points V)) (f ω '' V₁) := by
        rintro w ⟨z, hz, rfl⟩
        rw [Set.InjOn.leftInvOn_invFunOn (show InjOn (f ω) V₁ from (hi ω).mono hV'V) hz,
          (hi ω).leftInvOn_invFunOn (hV'V hz)]
      have hopen : IsOpen (f ω '' V₁) := SmallGammaGeodesics.CC.isOpen_image_conf hV₁o
        ((hf ω).mono hV'V) ((hi ω).mono hV'V)
      by_cases hy : y ∈ f ω '' V₁
      · rw [indicator_of_mem hy, indicator_of_mem (image_mono hV'V hy), hinv hy,
          (hinv.eventuallyEq_of_mem (hopen.mem_nhds hy)).deriv_eq]
      · rw [indicator_of_notMem hy]
        by_cases hy' : y ∈ f ω '' points V
        · rw [indicator_of_mem hy']
          have hz : φ (Function.invFunOn (f ω) (points V) y) = 0 := by
            refine image_eq_zero_of_notMem_tsupport fun hs => hy ?_
            exact ⟨_, hφ1 hs, Function.invFunOn_eq hy'⟩
          rw [hz, mul_zero]
        · rw [indicator_of_notMem hy']
    rw [e]
    rfl
  obtain ⟨e, he⟩ := exists_surjective_nat (List Disc)
  set T : ℕ → Set (Ω × Code) := fun n => Prod.fst ⁻¹' S (e n) with hT
  have hTm : ∀ n, MeasurableSet (T n) := fun n => measurable_fst (hSm _)
  have hG : ∀ n, ∃ G : Ω × Code → ℝ, Measurable G ∧ ∀ ω, ω ∈ S (e n) → ∀ h : Fld (U ω),
      G (ω, code (U ω) h) = pullAdd V (f ω) (g ω) h φ := by
    intro n
    set l := e n with hl
    have hm := N21_2Fin.measurable_pullAdd_chartFamily (Ω := S l) (U := blockWin l) (V := V')
      (fun ω => f ω.1) (fun ω => g ω.1) (fun ω => (hf ω.1).mono hV'V) (fun ω => (hi ω.1).mono hV'V)
      (fun ω => hmaps l ω.1 ω.2) (fun z hz => (hfm z (hV'V hz)).comp measurable_subtype_coe)
      (fun ω => (hg ω.1).mono hV'V) (fun z hz => (hgm z (hV'V hz)).comp measurable_subtype_coe)
    have hm2 : Measurable fun p : T n =>
        pullAdd V' (f p.1.1) (g p.1.1) (decode (blockWin l) (trunc l p.1.2)) φ' := by
      have h1 : Measurable fun p : T n => ((decode (blockWin l) (trunc l p.1.2), ⟨p.1.1, p.2⟩) :
          Fld (blockWin l) × S l) :=
        ((measurable_decode _).comp ((measurable_trunc l).comp
          (measurable_snd.comp measurable_subtype_coe))).prodMk
          ((measurable_fst.comp measurable_subtype_coe).subtype_mk)
      exact (LQGMetric.measurable_distOn_apply φ').comp (hm.comp h1)
    refine ⟨fun p => if hp : p ∈ T n then
        pullAdd V' (f p.1) (g p.1) (decode (blockWin l) (trunc l p.2)) φ' else 0,
      Measurable.dite (s := T n) hm2 measurable_const (hTm n), fun ω hω h => ?_⟩
    have hp : (ω, code (U ω) h) ∈ T n := hω
    simp only [dif_pos hp]
    show pullAdd V' (f ω) (g ω) (decode (blockWin l) (trunc l (code (U ω) h))) φ' = _
    rw [← code_restrict (hWU l ω hω), decode_code]
    exact hval l ω hω h
  choose G hGm hGv using hG
  obtain ⟨F, hFm, hF⟩ := exists_measurable_piecewise (disjointed T)
    (fun n => MeasurableSet.disjointed hTm n) G hGm
    (fun i j hij x hx => ((disjoint_disjointed T hij).le_bot hx).elim)
  refine ⟨F, hFm, fun ω h => ?_⟩
  have hmem : (ω, code (U ω) h) ∈ ⋃ n, disjointed T n := by
    rw [iUnion_disjointed]
    obtain ⟨l, hl⟩ := hex ω
    obtain ⟨n, rfl⟩ := he l
    exact mem_iUnion.2 ⟨n, hl⟩
  obtain ⟨n, hn⟩ := mem_iUnion.1 hmem
  rw [hF n hn]
  exact hGv n ω (disjointed_subset T n hn) h

/-- The code of the pulled field is a Borel function of the parameter and the code of the field. -/
theorem exists_pull_code (hf : ∀ ω, DifferentiableOn ℂ (f ω) (points V)) (hi : ∀ ω, InjOn (f ω) (points V))
    (hU : ∀ ω, MapsTo (f ω) (points V) (points (U ω))) (hfm : ∀ z ∈ points V, Measurable fun ω => f ω z)
    (hg : ∀ ω, ContinuousOn (g ω) (points V)) (hgm : ∀ z ∈ points V, Measurable fun ω => g ω z) :
    ∃ G : Ω × Code → Code, Measurable G ∧ ∀ ω (h : Fld (U ω)),
      G (ω, code (U ω) h) = code V (pullAdd V (f ω) (g ω) h) := by
  have hj : ∀ j : Index, ∃ G : Ω × Code → ℝ, Measurable G ∧ ∀ ω (h : Fld (U ω)),
      G (ω, code (U ω) h) = code V (pullAdd V (f ω) (g ω) h) j := by
    intro j
    by_cases hb : (block j.1 : Set ℂ) ⊆ V
    · obtain ⟨G, hG, hv⟩ := exists_pull_value hf hi hU hfm hg hgm (TestFunction.ofSupportedIn hb (seq j.1 j.2))
      refine ⟨G, hG, fun ω h => ?_⟩
      rw [hv]
      simp only [code, dif_pos hb]
    · exact ⟨fun _ => 0, measurable_const, fun ω h => by simp only [code, dif_neg hb]⟩
  choose G hGm hG using hj
  exact ⟨fun p j => G j p, measurable_pi_iff.2 hGm, fun ω h => funext fun j => hG j ω h⟩

end IGBlueprint.Lib.N79_1PullCode

end
