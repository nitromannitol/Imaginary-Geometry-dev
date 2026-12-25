import MoT.POIHG
import MoT.POIHF

/-!
# part H: the mean measure, approximation by cells, the Poisson property
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev
open scoped NNReal ENNReal Real symmDiff

namespace MoT.POIH

variable {Ω S : Type*} [mΩ : MeasurableSpace Ω] [mS : MeasurableSpace S] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Measure (ℝ≥0 × S)} {B : ℕ → Set S} {n : Measure S}

omit mS in
/-- The boxes `(0,j] × B j` exhaust everything but the label zero. -/
theorem box_mono (hBm : Monotone B) : Monotone fun j : ℕ => Ioc 0 (j : ℝ≥0) ×ˢ B j := fun a b hab =>
  prod_mono (Ioc_subset_Ioc_right (by exact_mod_cast hab)) (hBm hab)

omit mS in
theorem box_exhaust (hBm : Monotone B) (hBu : ⋃ j, B j = univ) (z : ℝ≥0 × S) (hz : z.1 ≠ 0) :
    ∃ j : ℕ, z ∈ Ioc 0 (j : ℝ≥0) ×ˢ B j := by
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hBu ▸ mem_univ z.2 : z.2 ∈ ⋃ j, B j)
  obtain ⟨k, hk⟩ := exists_nat_ge z.1
  exact ⟨max i k, ⟨pos_iff_ne_zero.2 hz, hk.trans (by exact_mod_cast le_max_right i k)⟩, hBm (le_max_left i k) hi⟩

theorem measure_exhaust (hBm : Monotone B) (hBu : ⋃ j, B j = univ) {μ : Measure (ℝ≥0 × S)} (h0 : μ ({0} ×ˢ univ) = 0)
    (D : Set (ℝ≥0 × S)) : μ D = ⨆ j : ℕ, μ (D ∩ Ioc 0 (j : ℝ≥0) ×ˢ B j) := by
  rw [← Monotone.measure_iUnion fun a b hab => inter_subset_inter_right _ (box_mono hBm hab)]
  refine le_antisymm ?_ (measure_mono (iUnion_subset fun j => inter_subset_left))
  have h1 : D ⊆ (⋃ j : ℕ, D ∩ Ioc 0 (j : ℝ≥0) ×ˢ B j) ∪ {0} ×ˢ univ := fun z hz => by
    by_cases h : z.1 = 0
    · exact Or.inr ⟨h, trivial⟩
    · obtain ⟨j, hj⟩ := box_exhaust hBm hBu z h
      exact Or.inl (mem_iUnion.2 ⟨j, hz, hj⟩)
  calc μ D ≤ _ := measure_mono h1
    _ ≤ _ := measure_union_le _ _
    _ = _ := by rw [h0, add_zero]

omit [IsProbabilityMeasure P] in
theorem Hyp.label_zero (H : Hyp N B P) : ∀ᵐ ω ∂P, N ω ({0} ×ˢ univ) = 0 := by
  filter_upwards [H.pts] with ω ⟨J, m, h0, hJ⟩
  rw [hJ, mark_apply _ _ ((measurableSet_singleton _).prod .univ), ENNReal.tsum_eq_zero]
  intro v
  have h1 : (v : ℝ≥0) ≠ 0 := fun h => h0 (h ▸ v.2)
  simp [h1]

theorem prod_zero (n : Measure S) [SFinite n] : (leb.prod n) ({0} ×ˢ univ) = 0 := by
  rw [Measure.prod_prod, leb_zero, zero_mul]

theorem Hyp.box_ne_top (H : Hyp N B P) (hn : ∀ A, MeasurableSet A → n A = ∫⁻ ω, N ω (Ioc 0 1 ×ˢ A) ∂P) (T : ℝ≥0) (j : ℕ) :
    (leb.prod n) (Ioc 0 T ×ˢ B j) ≠ ⊤ := by
  have := H.rate_sigmaFinite hn
  rw [Measure.prod_prod, leb_Ioc]
  exact ENNReal.mul_ne_top ENNReal.coe_ne_top (H.rate_fin hn j).ne

/-- The mean measure of `N` is `dt ⊗ n`. -/
theorem Hyp.mean (H : Hyp N B P) (hn : ∀ A, MeasurableSet A → n A = ∫⁻ ω, N ω (Ioc 0 1 ×ˢ A) ∂P) : Mean N (leb.prod n) P := by
  have hs := H.rate_sigmaFinite hn
  have hQ : ∀ j : ℕ, MeasurableSet (Ioc 0 (j : ℝ≥0) ×ˢ B j) := fun j => measurableSet_Ioc.prod (H.hB j)
  have hel : ∀ (j : ℕ) (E : Set (ℝ≥0 × S)), Elem E → AEMeasurable (fun ω => N ω (E ∩ Ioc 0 (j : ℝ≥0) ×ˢ B j)) P ∧
      ∫⁻ ω, N ω (E ∩ Ioc 0 (j : ℝ≥0) ×ˢ B j) ∂P = (leb.prod n) (E ∩ Ioc 0 (j : ℝ≥0) ×ˢ B j) := by
    classical
    rintro j E ⟨m, r, c, hc, h⟩
    obtain ⟨U, rfl⟩ := h m le_rfl
    obtain ⟨h1, -, h2, h3, -⟩ := H.cells hn j j m hc
    rw [elem_inter_box]
    set V := {p : Fin (j * 2 ^ m) × Fin r | ((p.1 : ℕ) + 1, p.2) ∈ U}
    have h4 : ∀ μ : Measure (ℝ≥0 × S), μ (⋃ p ∈ V, cell (B j) j m c p) =
        ∑ p ∈ Finset.univ.filter (· ∈ V), μ (cell (B j) j m c p) := by
      intro μ
      rw [← measure_biUnion_finset (fun p _ q _ hpq => cell_disjoint (B j) j m c hpq) (fun p _ => h1 p)]
      simp
    simp_rw [h4]
    refine ⟨Finset.aemeasurable_fun_sum _ fun p _ => h2 p, ?_⟩
    rw [lintegral_finsetSum' _ fun p _ => h2 p]
    exact Finset.sum_congr rfl fun p _ => h3 p
  have hbox : ∀ (j : ℕ) (D : Set (ℝ≥0 × S)), MeasurableSet D → AEMeasurable (fun ω => N ω (D ∩ Ioc 0 (j : ℝ≥0) ×ˢ B j)) P ∧
      ∫⁻ ω, N ω (D ∩ Ioc 0 (j : ℝ≥0) ×ˢ B j) ∂P = (leb.prod n) (D ∩ Ioc 0 (j : ℝ≥0) ×ˢ B j) := by
    intro j D hD
    induction D, hD using MeasurableSpace.induction_on_inter elem_generate elem_algebra.isSetRing.isSetSemiring.isPiSystem with
    | empty => simp
    | basic E hE => exact hel j E hE
    | compl E hE ih =>
      have hU := hel j univ elem_algebra.univ_mem
      rw [univ_inter] at hU
      have h1 : Eᶜ ∩ Ioc 0 (j : ℝ≥0) ×ˢ B j = (Ioc 0 (j : ℝ≥0) ×ˢ B j) \ (E ∩ Ioc 0 (j : ℝ≥0) ×ˢ B j) := by
        ext z; simp only [mem_inter_iff, mem_compl_iff, Set.mem_sdiff]; tauto
      have hE' := hE.inter (hQ j)
      have h2 : (fun ω => N ω (Eᶜ ∩ Ioc 0 (j : ℝ≥0) ×ˢ B j)) =ᵐ[P]
          fun ω => N ω (Ioc 0 (j : ℝ≥0) ×ˢ B j) - N ω (E ∩ Ioc 0 (j : ℝ≥0) ×ˢ B j) := by
        filter_upwards [H.ae_fin] with ω hω
        rw [h1]
        exact measure_sdiff inter_subset_right hE'.nullMeasurableSet (ne_top_of_le_ne_top (hω j j) (measure_mono inter_subset_right))
      have h3 := ne_top_of_le_ne_top (H.box_ne_top hn j j) (measure_mono (inter_subset_right (s := E)))
      refine ⟨(hU.1.sub ih.1).congr h2.symm, ?_⟩
      rw [lintegral_congr_ae h2, lintegral_sub' ih.1 (by rw [ih.2]; exact h3)
        (ae_of_all _ fun ω => measure_mono inter_subset_right), hU.2, ih.2, h1,
        measure_sdiff inter_subset_right hE'.nullMeasurableSet h3]
    | iUnion f hd hf ih =>
      have h1 : ∀ μ : Measure (ℝ≥0 × S), μ ((⋃ i, f i) ∩ Ioc 0 (j : ℝ≥0) ×ˢ B j) = ∑' i, μ (f i ∩ Ioc 0 (j : ℝ≥0) ×ˢ B j) := by
        intro μ
        rw [iUnion_inter, measure_iUnion (fun a b hab => (hd hab).mono inter_subset_left inter_subset_left)
          fun i => (hf i).inter (hQ j)]
      simp_rw [h1]
      exact ⟨AEMeasurable.ennreal_tsum fun i => (ih i).1, by rw [lintegral_tsum fun i => (ih i).1]; simp_rw [(ih _).2]⟩
  intro D hD
  have h1 : (fun ω => N ω D) =ᵐ[P] fun ω => ⨆ j : ℕ, N ω (D ∩ Ioc 0 (j : ℝ≥0) ×ˢ B j) := by
    filter_upwards [H.label_zero] with ω hω using measure_exhaust H.hBm H.hBu hω D
  refine ⟨(AEMeasurable.iSup fun j => (hbox j D hD).1).congr h1.symm, ?_⟩
  rw [lintegral_congr_ae h1, lintegral_iSup' (fun j => (hbox j D hD).1)
    (ae_of_all _ fun ω a b hab => measure_mono (inter_subset_inter_right _ (box_mono H.hBm hab))),
    measure_exhaust H.hBm H.hBu (prod_zero n) D]
  simp_rw [(hbox _ D hD).2]

/-- Elementary sets in a box satisfy the exponential formula. -/
theorem Hyp.good_elem {ι : Type*} [Fintype ι] (H : Hyp N B P)
    (hn : ∀ A, MeasurableSet A → n A = ∫⁻ ω, N ω (Ioc 0 1 ×ˢ A) ∂P) (j : ℕ) {E : ι → Set (ℝ≥0 × S)} (hE : ∀ a, Elem (E a)) :
    Good N (leb.prod n) P (fun a => E a ∩ Ioc 0 (j : ℝ≥0) ×ˢ B j) := by
  classical
  choose m₀ r c hc h using hE
  let m := Finset.univ.sup m₀
  choose U hU using fun a => h a m (Finset.le_sup (Finset.mem_univ a))
  let e := Fintype.equivFin ((a : ι) → Fin (r a))
  let c' : S → Fin (Fintype.card ((a : ι) → Fin (r a))) := fun x => e fun a => c a x
  have hc' : Measurable c' := Measurable.of_discrete.comp (Measurable.of_eval fun a => hc a)
  obtain ⟨h1, h2, h3, h4, h5⟩ := H.cells hn j j m hc'
  let V : ι → Set (ℕ × Fin (Fintype.card ((a : ι) → Fin (r a)))) := fun a => {p | (p.1, e.symm p.2 a) ∈ U a}
  refine good_of_cells h1 (cell_disjoint (B j) j m c') h2 (ae_all_iff.2 fun p => (H.mean hn).ae_fin (h1 p) (h2 p)) h5
    (fun a => {p | ((p.1 : ℕ) + 1, p.2) ∈ V a}) fun a => ?_
  rw [← elem_inter_box, hU a]
  congr 1
  ext z
  simp [V, c']

/-- All finite families of sets of finite measure satisfy the exponential formula. -/
theorem Hyp.good {ι : Type*} [Fintype ι] (H : Hyp N B P)
    (hn : ∀ A, MeasurableSet A → n A = ∫⁻ ω, N ω (Ioc 0 1 ×ˢ A) ∂P) {D : ι → Set (ℝ≥0 × S)} (hD : ∀ a, MeasurableSet (D a))
    (hf : ∀ a, (leb.prod n) (D a) ≠ ⊤) : Good N (leb.prod n) P D := by
  have hs := H.rate_sigmaFinite hn
  refine good_limit (H.mean hn) hD hf fun ε hε => ?_
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  have hQ : ∀ j : ℕ, MeasurableSet (Ioc 0 (j : ℝ≥0) ×ˢ B j) := fun j => measurableSet_Ioc.prod (H.hB j)
  -- a common box
  have h1 : ∀ a, ∀ᶠ j : ℕ in atTop, (leb.prod n) (D a \ Ioc 0 (j : ℝ≥0) ×ˢ B j) < ε / 2 := by
    intro a
    have h2 := tendsto_measure_iInter_atTop (μ := leb.prod n) (s := fun j : ℕ => D a \ Ioc 0 (j : ℝ≥0) ×ˢ B j)
      (fun j => ((hD a).diff (hQ j)).nullMeasurableSet) (fun i j hij => sdiff_subset_sdiff_right (box_mono H.hBm hij))
      ⟨0, ne_top_of_le_ne_top (hf a) (measure_mono sdiff_subset)⟩
    have h3 : (leb.prod n) (⋂ j : ℕ, D a \ Ioc 0 (j : ℝ≥0) ×ˢ B j) = 0 := by
      refine measure_mono_null (fun z hz => ?_) (prod_zero n)
      by_contra h
      have h0 : z.1 ≠ 0 := fun h' => h ⟨h', trivial⟩
      obtain ⟨j, hj⟩ := box_exhaust H.hBm H.hBu z h0
      exact (mem_iInter.1 hz j).2 hj
    rw [h3] at h2
    exact h2.eventually (gt_mem_nhds hε2)
  obtain ⟨j, hj⟩ := (eventually_all.2 h1).exists
  have hfin : IsFiniteMeasure ((leb.prod n).restrict (Ioc 0 (j : ℝ≥0) ×ˢ B j)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.2 (H.box_ne_top hn j j)⟩
  have h4 : ∀ a, ∃ t : Set (ℝ≥0 × S), Elem t ∧ (leb.prod n).restrict (Ioc 0 (j : ℝ≥0) ×ˢ B j) (t ∆ D a) < ε / 2 := fun a =>
    exists_measure_symmDiff_lt_of_generateFrom_isSetRing elem_algebra.isSetRing
      ⟨{univ}, countable_singleton _, singleton_subset_iff.2 elem_algebra.univ_mem, by simp⟩ elem_generate (hD a) hε2
  choose t ht htε using h4
  refine ⟨fun a => t a ∩ Ioc 0 (j : ℝ≥0) ×ˢ B j, fun a => (ht a).measurableSet.inter (hQ j), H.good_elem hn j ht, fun a => ?_⟩
  have h5 : (t a ∩ Ioc 0 (j : ℝ≥0) ×ˢ B j) ∆ D a ⊆ ((t a ∆ D a) ∩ Ioc 0 (j : ℝ≥0) ×ˢ B j) ∪ (D a \ Ioc 0 (j : ℝ≥0) ×ˢ B j) := by
    intro z
    simp only [mem_symmDiff, mem_inter_iff, mem_union, Set.mem_sdiff]
    tauto
  have h6 := htε a
  rw [Measure.restrict_apply ((ht a).measurableSet.symmDiff (hD a))] at h6
  calc _ ≤ _ := measure_mono h5
    _ ≤ _ := measure_union_le _ _
    _ < ε / 2 + ε / 2 := ENNReal.add_lt_add h6 (hj a)
    _ = ε := ENNReal.add_halves ε

/-- The Poisson property. -/
theorem Hyp.isPoisson (H : Hyp N B P) (hn : ∀ A, MeasurableSet A → n A = ∫⁻ ω, N ω (Ioc 0 1 ×ˢ A) ∂P) :
    IsPoisson N (leb.prod n) P := by
  have hmean := H.mean hn
  have hback : ∀ D, MeasurableSet D → (leb.prod n) D ≠ ⊤ → (fun ω => ENNReal.ofReal (N ω D).toReal) =ᵐ[P] fun ω => N ω D := by
    intro D hD hf
    filter_upwards [hmean.ae_fin hD hf] with ω hω using ENNReal.ofReal_toReal hω
  constructor
  · intro A hA hf
    have h1 := (H.good hn (D := fun _ : Unit => A) (fun _ => hA) fun _ => hf).isPC (fun _ => hA)
      (fun a b hab => absurd (Subsingleton.elim a b) hab) fun _ => hf
    have h2 := (h1.hasLaw (fun _ => (hmean A hA).1.ennreal_toReal) ()).map_eq
    refine ⟨(hmean A hA).1, ?_⟩
    rw [← Measure.map_congr (hback A hA hf)]
    have h3 := AEMeasurable.map_map_of_aemeasurable (μ := P) (f := fun ω => (N ω A).toReal) (g := ENNReal.ofReal)
      (by fun_prop) (hmean A hA).1.ennreal_toReal
    have h4 : (fun ω => ENNReal.ofReal (N ω A).toReal) = ENNReal.ofReal ∘ fun ω => (N ω A).toReal := rfl
    rw [h4, ← h3, h2, Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
    funext k
    simp
  · intro r A hA hf hd
    have h1 := ((H.good hn hA hf).isPC hA hd hf).iIndepFun fun i => (hmean _ (hA i)).1.ennreal_toReal
    exact (h1.comp (fun _ => ENNReal.ofReal) fun _ => by fun_prop).congr fun i => hback _ (hA i) (hf i)

end MoT.POIH
