import IGBlueprint.Lib.N29_8FinGoal
import IGBlueprint.Lib.N21_2FinOut

/-!
# Node 29.8: the complement of two paths, read from their codes

`offC`: the complement of the closure of two coded paths and the origin. `measurable_gc`: its covariance is
measurable in the codes. `offC_eq`: for a nice ray and a stopped ray it is `off`. `green_down`: a free field given
some information is free given less information which still knows the covariances.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped Real

namespace IGBlueprint.Lib.N29_8Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N22_1Fin (rayCode rayDecode RayPath rayDecode_good measurable_rayDecode rayDecode_rayCode)

/-- The complement of two coded paths. -/
def offC (c : RayPath × RayPath) : Set ℂ :=
  (closure (insert 0 (range (rayDecode c.1).η ∪ range (rayDecode c.2).η)))ᶜ

theorem isOpen_offC (c : RayPath × RayPath) : IsOpen (offC c) := isClosed_closure.isOpen_compl

theorem subset_offC {K : Set ℂ} (hK : IsCompact K) (hn : K.Nonempty) (c : RayPath × RayPath) : K ⊆ offC c ↔
    ∃ n : ℕ, 1 / ((n : ℝ) + 1) ≤ infDist 0 K ∧ ∀ q : ℚ, 1 / ((n : ℝ) + 1) ≤ infDist ((rayDecode c.1).η q) K ∧
      1 / ((n : ℝ) + 1) ≤ infDist ((rayDecode c.2).η q) K := by
  set S := insert 0 (range (rayDecode c.1).η ∪ range (rayDecode c.2).η) with hS
  have hd : Continuous fun z : ℂ => infDist z K := continuous_infDist_pt K
  constructor
  · intro h
    have h1 : Disjoint K (closure S) := disjoint_left.2 fun z hz hz' => h hz hz'
    obtain ⟨δ, hδ, h2⟩ := h1.exists_thickenings hK isClosed_closure
    obtain ⟨n, hn'⟩ := exists_nat_one_div_lt hδ
    have key : ∀ z ∈ S, 1 / ((n : ℝ) + 1) ≤ infDist z K := fun z hz => by
      by_contra h3
      have h4 : z ∈ thickening δ K := (mem_thickening_iff_infDist_lt hn).2 ((not_le.1 h3).trans hn')
      exact disjoint_left.1 h2 h4 (self_subset_thickening hδ _ (subset_closure hz))
    exact ⟨n, key 0 (mem_insert _ _), fun q => ⟨key _ (mem_insert_of_mem _ (Or.inl ⟨q, rfl⟩)),
      key _ (mem_insert_of_mem _ (Or.inr ⟨q, rfl⟩))⟩⟩
  · rintro ⟨n, h0, h1⟩ z hz hz'
    have hpos : (0 : ℝ) < 1 / (n + 1) := by positivity
    have hcl : IsClosed {w : ℂ | 1 / ((n : ℝ) + 1) ≤ infDist w K} := isClosed_le continuous_const hd
    have key : ∀ f : ℝ → ℂ, Continuous f → (∀ q : ℚ, 1 / ((n : ℝ) + 1) ≤ infDist (f q) K) →
        ∀ s, 1 / ((n : ℝ) + 1) ≤ infDist (f s) K := fun f hf hq s =>
      (Rat.denseRange_cast.induction_on (p := fun s => 1 / ((n : ℝ) + 1) ≤ infDist (f s) K) s (hcl.preimage hf) hq)
    have hsub : S ⊆ {w : ℂ | 1 / ((n : ℝ) + 1) ≤ infDist w K} := by
      rintro w (rfl | ⟨s, rfl⟩ | ⟨s, rfl⟩)
      · exact h0
      · exact key _ (rayDecode_good c.1).2.1 (fun q => (h1 q).1) s
      · exact key _ (rayDecode_good c.2).2.1 (fun q => (h1 q).2) s
    have h2 := closure_minimal hsub hcl hz'
    rw [mem_ofPred_eq, infDist_zero_of_mem hz] at h2
    linarith

theorem measurable_gc (f : ℂ → ℝ) : Measurable fun c : RayPath × RayPath => greenCov (offC c) f f := by
  refine N21_2Fin.measurable_greenCov_open isOpen_offC (fun K hK => ?_) f f
  rcases K.eq_empty_or_nonempty with rfl | hn
  · simp
  have e : {c : RayPath × RayPath | K ⊆ offC c} = ⋃ n : ℕ, ({_c | 1 / ((n : ℝ) + 1) ≤ infDist 0 K} ∩ ⋂ q : ℚ,
      ({c | 1 / ((n : ℝ) + 1) ≤ infDist ((rayDecode c.1).η q) K} ∩
        {c | 1 / ((n : ℝ) + 1) ≤ infDist ((rayDecode c.2).η q) K})) := by
    ext c
    rw [mem_ofPred_eq, subset_offC hK hn]
    simp
  rw [e]
  have hm : Measurable fun z : ℂ => infDist z K := (continuous_infDist_pt K).measurable
  refine MeasurableSet.iUnion fun n => (MeasurableSet.const _).inter (MeasurableSet.iInter fun q => ?_)
  exact (measurableSet_le measurable_const (hm.comp ((N22_1Fin.measurable_rayη (q : ℝ)).comp
    (measurable_rayDecode.comp measurable_fst)))).inter (measurableSet_le measurable_const
      (hm.comp ((N22_1Fin.measurable_rayη (q : ℝ)).comp (measurable_rayDecode.comp measurable_snd))))

theorem nice_good {a : PlaneRay} (h : Nice a) : a ∈ N22_1Fin.Good := h.full.st.1

/-- **For two rays this is the set `off`.** -/
theorem offC_eq {a b : PlaneRay} (ha : Nice a) (hf : Fine a) (hb : b ∈ N22_1Fin.Good) (hg : b.generated) (t : ℝ) :
    offC (rayCode a, rayCode (b.absolute t)) = off a b t := by
  have h1 : range (b.absolute t).η = b.η '' Iic t := by
    ext z
    constructor
    · rintro ⟨s, rfl⟩; exact ⟨min t s, min_le_left t s, rfl⟩
    · rintro ⟨s, hs, rfl⟩; exact ⟨s, congrArg b.η (min_eq_right hs)⟩
  unfold offC off slit PlaneRay.trace
  rw [rayDecode_rayCode (nice_good ha), rayDecode_rayCode (N22_1Fin.good_absolute hb t), h1, insert_union_distrib]
  have hc1 : IsClosed (insert 0 (range a.η)) := slit_compl_closed ha hf
  have hc2 : IsClosed (insert 0 (b.η '' Iic t)) := (N24_3Fin.hull_trace (hg t) (le_refl t)).comp.isClosed
  rw [(hc1.union hc2).closure_eq, compl_union]
  rfl

theorem isOpen_off {a b : PlaneRay} (ha : Nice a) (hf : Fine a) (hb : b ∈ N22_1Fin.Good) (hg : b.generated) (t : ℝ) :
    IsOpen (off a b t) := by rw [← offC_eq ha hf hb hg t]; exact isOpen_offC _

/-- **Less information.** -/
theorem green_down {Ω : Type} {G' G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U : Window} {D : Ω → Fld U} {A : Ω → Set ℂ} (h1 : G' ≤ G) (h2 : G ≤ mΩ)
    (h : GreenGiven P G D (fun _ => 0) A) (hv : ∀ φ : Test U, AEStronglyMeasurable[G'] (fun x => greenCov (A x) φ φ) P) :
    GreenGiven P G' D (fun _ => 0) A := by
  refine ⟨aemeasurable_const, fun B _ => ?_, fun φ => ?_⟩
  · by_cases h0 : (0 : Fld U) ∈ B
    · exact ⟨univ, @MeasurableSet.univ _ (_), ae_of_all _ fun x => by simp [h0]⟩
    · exact ⟨∅, @MeasurableSet.empty _ (_), ae_of_all _ fun x => by simp [h0]⟩
  have h3 := h.2.2 φ
  have h4 := condExp_condExp_of_le (μ := P) (f := fun x => cis (D x φ)) h1 h2
  refine h4.symm.trans ((condExp_congr_ae h3).trans ?_)
  have hm : AEStronglyMeasurable[G'] (fun x => charGaussian ((0 : Fld U) φ) (greenCov (A x) φ φ)) P := by
    have hc : Continuous fun v : ℝ => charGaussian ((0 : Fld U) φ) v := by unfold charGaussian; fun_prop
    exact hc.comp_aestronglyMeasurable (hv φ)
  refine condExp_of_aestronglyMeasurable' (h1.trans h2) hm ?_
  exact integrable_condExp.congr h3

end IGBlueprint.Lib.N29_8Fin
