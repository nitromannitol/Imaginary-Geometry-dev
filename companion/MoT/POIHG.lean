import MoT.POIHE

/-!
# part G: the mean measure, dyadic cells, elementary sets
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev
open scoped NNReal ENNReal Real symmDiff

namespace MoT.POIH

variable {Ω S : Type*} [mΩ : MeasurableSpace Ω] [mS : MeasurableSpace S] {P : Measure Ω}

theorem leb_Ioc (s t : ℝ≥0) : leb (Ioc s t) = ((t - s : ℝ≥0) : ℝ≥0∞) := by
  rw [leb, Measure.map_apply measurable_real_toNNReal measurableSet_Ioc,
    Measure.restrict_apply (measurable_real_toNNReal measurableSet_Ioc)]
  have h : Real.toNNReal ⁻¹' Ioc s t ∩ Ici 0 = Ioc (s : ℝ) t := by
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_Ioc, mem_Ici]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨by rw [← Real.coe_toNNReal x h3]; exact_mod_cast h1, by rw [← Real.coe_toNNReal x h3]; exact_mod_cast h2⟩
    · rintro ⟨h1, h2⟩
      have h3 : 0 ≤ x := s.2.trans h1.le
      rw [← Real.coe_toNNReal x h3] at h1 h2
      exact ⟨⟨by exact_mod_cast h1, by exact_mod_cast h2⟩, h3⟩
  rw [h, Real.volume_Ioc, ENNReal.ofReal_sub _ s.coe_nonneg, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal, ENNReal.coe_sub]

theorem leb_zero : leb {0} = 0 := by
  rw [leb, Measure.map_apply measurable_real_toNNReal (measurableSet_singleton _),
    Measure.restrict_apply (measurable_real_toNNReal (measurableSet_singleton _))]
  refine measure_mono_null (t := {0}) ?_ (by simp)
  rintro x ⟨h1, h2⟩
  exact le_antisymm (Real.toNNReal_eq_zero.1 h1) h2

theorem IsPC.lintegral {ι : Type*} [Fintype ι] [IsProbabilityMeasure P] {r : ι → ℝ≥0} {X : ι → Ω → ℝ} (h : IsPC r X P)
    (hX : ∀ i, AEMeasurable (X i) P) (i : ι) : ∫⁻ ω, ENNReal.ofReal (X i ω) ∂P = r i := by
  rw [← lintegral_map' (f := ENNReal.ofReal) (by fun_prop) (hX i), (h.hasLaw hX i).map_eq, lintegral_map (by fun_prop) (by fun_prop)]
  simp_rw [ENNReal.ofReal_natCast]
  exact lintegral_poisson _

variable {N : Ω → Measure (ℝ≥0 × S)} {B : ℕ → Set S}

theorem Hyp.aemeas' (H : Hyp N B P) {A : Set S} (hA : MeasurableSet A) {s t : ℝ≥0} (hst : s ≤ t) :
    AEMeasurable (fun ω => N ω (Ioc s t ×ˢ A)) P := by
  have h : ∀ ω, N ω (Ioc s t ×ˢ A) = ⨆ j, N ω (Ioc s t ×ˢ (A ∩ B j)) := by
    intro ω
    rw [← Monotone.measure_iUnion fun a b hab => prod_mono subset_rfl (inter_subset_inter_right _ (H.hBm hab)), ← prod_iUnion,
      ← inter_iUnion, H.hBu, inter_univ]
  simp_rw [h]
  exact AEMeasurable.iSup fun j => H.aemeas (hA.inter (H.hB j)) inter_subset_right hst

/-- The mean count in `(0,1] × A` is a measure in `A`. -/
theorem Hyp.exists_rate (H : Hyp N B P) : ∃ n : Measure S, ∀ A, MeasurableSet A → n A = ∫⁻ ω, N ω (Ioc 0 1 ×ˢ A) ∂P := by
  refine ⟨Measure.ofMeasurable (fun A _ => ∫⁻ ω, N ω (Ioc 0 1 ×ˢ A) ∂P) (by simp) ?_, fun A hA => Measure.ofMeasurable_apply A hA⟩
  intro f hf hd
  rw [← lintegral_tsum fun i => H.aemeas' (hf i) zero_le]
  refine lintegral_congr fun ω => ?_
  rw [prod_iUnion, measure_iUnion (fun a b hab => Set.Disjoint.set_prod_right (hd hab) _ _) fun i => measurableSet_Ioc.prod (hf i)]

variable [IsProbabilityMeasure P] {n : Measure S}

theorem Hyp.box' (H : Hyp N B P) (hn : ∀ A, MeasurableSet A → n A = ∫⁻ ω, N ω (Ioc 0 1 ×ˢ A) ∂P)
    (j r : ℕ) (A : Fin r → Set S) (hA : ∀ i, MeasurableSet (A i))
    (hAB : ∀ i, A i ⊆ B j) (hd : Pairwise (Function.onFun Disjoint A)) :
    (∀ i, n (A i) ≠ ⊤) ∧ ∀ s t, s ≤ t →
      IsPC (fun i => (n (A i)).toNNReal * (t - s)) (fun i ω => (N ω (Ioc s t ×ˢ A i)).toReal) P ∧
      ∀ i, ∫⁻ ω, N ω (Ioc s t ×ˢ A i) ∂P = n (A i) * ((t - s : ℝ≥0) : ℝ≥0∞) := by
  obtain ⟨l, hl⟩ := H.box j r A hA hAB hd
  have h1 : ∀ s t, s ≤ t → ∀ i, ∫⁻ ω, N ω (Ioc s t ×ˢ A i) ∂P = ((l i * (t - s) : ℝ≥0) : ℝ≥0∞) := by
    intro s t hst i
    rw [← (hl s t hst).lintegral (fun i => (H.aemeas (hA i) (hAB i) hst).ennreal_toReal) i]
    refine lintegral_congr_ae ?_
    filter_upwards [H.ae_fin] with ω hω
    have h2 : N ω (Ioc s t ×ˢ A i) ≠ ⊤ :=
      ne_top_of_le_ne_top (hω t j) (measure_mono (prod_mono (Ioc_subset_Ioc_left zero_le) (hAB i)))
    exact (ENNReal.ofReal_toReal h2).symm
  have h2 : ∀ i, n (A i) = l i := fun i => by rw [hn _ (hA i), h1 0 1 zero_le i]; simp
  refine ⟨fun i => by rw [h2]; exact ENNReal.coe_ne_top, fun s t hst => ⟨?_, fun i => ?_⟩⟩
  · simp_rw [h2, ENNReal.toNNReal_coe]
    exact hl s t hst
  · rw [h1 s t hst i, h2]; push_cast; rfl

/-- The rate is finite on each `B j`. -/
theorem Hyp.rate_fin (H : Hyp N B P) (hn : ∀ A, MeasurableSet A → n A = ∫⁻ ω, N ω (Ioc 0 1 ×ˢ A) ∂P) (j : ℕ) : n (B j) < ⊤ :=
  lt_top_iff_ne_top.2 ((H.box' hn j 1 (fun _ => B j) (fun _ => H.hB j) (fun _ => subset_rfl)
    fun a b hab => absurd (Subsingleton.elim a b) hab).1 0)

theorem Hyp.rate_sigmaFinite (H : Hyp N B P) (hn : ∀ A, MeasurableSet A → n A = ∫⁻ ω, N ω (Ioc 0 1 ×ˢ A) ∂P) : SigmaFinite n :=
  ⟨⟨{ set := B, set_mem := fun _ => trivial, finite := H.rate_fin hn, spanning := H.hBu }⟩⟩

/-! ## Dyadic cells -/

/-- The cell with time index `p.1 < T 2^m` and type `p.2` in the box `(0,T] × B`. -/
def cell (B : Set S) (T m : ℕ) {r : ℕ} (c : S → Fin r) (p : Fin (T * 2 ^ m) × Fin r) : Set (ℝ≥0 × S) :=
  Ioc (((p.1 : ℕ) : ℝ≥0) / 2 ^ m) (((p.1 + 1 : ℕ) : ℝ≥0) / 2 ^ m) ×ˢ (c ⁻¹' {p.2} ∩ B)

theorem mono_dyadic (m : ℕ) : Monotone fun k : ℕ => (k : ℝ≥0) / 2 ^ m := fun a b hab => by
  dsimp only; gcongr

omit mS in
theorem cell_disjoint (B : Set S) (T m : ℕ) {r : ℕ} (c : S → Fin r) : Pairwise (Function.onFun Disjoint (cell B T m c)) := by
  intro p q hpq
  by_cases h : p.1 = q.1
  · have h2 : p.2 ≠ q.2 := fun h' => hpq (Prod.ext h h')
    refine Set.Disjoint.set_prod_right (disjoint_left.2 fun x hx hx' => h2 ?_) _ _
    exact hx.1.symm.trans hx'.1
  · exact Set.Disjoint.set_prod_left ((mono_dyadic m).pairwise_disjoint_on_Ioc_succ fun h' => h (Fin.ext h')) _ _

theorem Hyp.cells (H : Hyp N B P) (hn : ∀ A, MeasurableSet A → n A = ∫⁻ ω, N ω (Ioc 0 1 ×ˢ A) ∂P) (j T m : ℕ) {r : ℕ}
    {c : S → Fin r} (hc : Measurable c) :
    (∀ p, MeasurableSet (cell (B j) T m c p)) ∧ (∀ p, (leb.prod n) (cell (B j) T m c p) ≠ ⊤) ∧
    (∀ p, AEMeasurable (fun ω => N ω (cell (B j) T m c p)) P) ∧
    (∀ p, ∫⁻ ω, N ω (cell (B j) T m c p) ∂P = (leb.prod n) (cell (B j) T m c p)) ∧
    IsPC (fun p => ((leb.prod n) (cell (B j) T m c p)).toNNReal) (fun p ω => (N ω (cell (B j) T m c p)).toReal) P := by
  have := H.rate_sigmaFinite hn
  have hA : ∀ i, MeasurableSet (c ⁻¹' {i} ∩ B j) := fun i => (hc (measurableSet_singleton i)).inter (H.hB j)
  have hd : Pairwise (Function.onFun Disjoint fun i => c ⁻¹' {i} ∩ B j) := fun a b hab =>
    disjoint_left.2 fun x hx hx' => hab (hx.1.symm.trans hx'.1)
  obtain ⟨h1, h2⟩ := H.box' hn j r (fun i => c ⁻¹' {i} ∩ B j) hA (fun i => inter_subset_right) hd
  have hM : ∀ p, (leb.prod n) (cell (B j) T m c p) = n (c ⁻¹' {p.2} ∩ B j) *
      (((((p.1 + 1 : ℕ) : ℝ≥0) / 2 ^ m - ((p.1 : ℕ) : ℝ≥0) / 2 ^ m) : ℝ≥0) : ℝ≥0∞) := fun p => by
    rw [cell, Measure.prod_prod, leb_Ioc, mul_comm]
  have hm : ∀ p : Fin (T * 2 ^ m) × Fin r, AEMeasurable (fun ω => N ω (cell (B j) T m c p)) P := fun p =>
    H.aemeas (hA p.2) inter_subset_right (mono_dyadic m (Nat.le_succ _))
  refine ⟨fun p => measurableSet_Ioc.prod (hA _), fun p => ?_, hm, fun p => ?_, ?_⟩
  · rw [hM]; exact ENNReal.mul_ne_top (h1 _) ENNReal.coe_ne_top
  · rw [hM]; exact (h2 _ _ (mono_dyadic m (Nat.le_succ p.1))).2 p.2
  · have h3 := (H.indep j r (fun i => c ⁻¹' {i} ∩ B j) hA (fun i => inter_subset_right) hd _ (mono_dyadic m)).precomp
      (g := fun k : Fin (T * 2 ^ m) => (k : ℕ)) Fin.val_injective
    have h4 := h3.comp (fun _ (x : Fin r → ℝ≥0∞) i => (x i).toReal) fun _ => by fun_prop
    have h5 := isPC_prod (Z := fun (k : Fin (T * 2 ^ m)) ω i => (N ω (cell (B j) T m c (k, i))).toReal)
      (fun k => AEMeasurable.of_eval fun i => (hm (k, i)).ennreal_toReal) h4
      (fun k => (h2 _ _ (mono_dyadic m (Nat.le_succ k))).1)
    have h6 : (fun p : Fin (T * 2 ^ m) × Fin r => ((leb.prod n) (cell (B j) T m c p)).toNNReal) = fun p =>
        (n (c ⁻¹' {p.2} ∩ B j)).toNNReal * (((p.1 + 1 : ℕ) : ℝ≥0) / 2 ^ m - ((p.1 : ℕ) : ℝ≥0) / 2 ^ m) := by
      funext p; rw [hM, ENNReal.toNNReal_mul, ENNReal.toNNReal_coe]
    rw [h6]; exact h5

/-! ## Elementary sets -/

/-- Unions of cells of a fine dyadic grid. -/
def Elem (E : Set (ℝ≥0 × S)) : Prop :=
  ∃ (m₀ r : ℕ) (c : S → Fin r), Measurable c ∧ ∀ m, m₀ ≤ m → ∃ U : Set (ℕ × Fin r), E = {z | (⌈2 ^ m * z.1⌉₊, c z.2) ∈ U}

theorem elem_algebra : IsSetAlgebra {E : Set (ℝ≥0 × S) | Elem E} where
  empty_mem := ⟨0, 1, fun _ => 0, measurable_const, fun m _ => ⟨∅, by simp⟩⟩
  compl_mem := by
    rintro E ⟨m₀, r, c, hc, h⟩
    refine ⟨m₀, r, c, hc, fun m hm => ?_⟩
    obtain ⟨U, rfl⟩ := h m hm
    exact ⟨Uᶜ, rfl⟩
  union_mem := by
    rintro E E' ⟨m₀, r, c, hc, h⟩ ⟨m₀', r', c', hc', h'⟩
    refine ⟨max m₀ m₀', r * r', fun x => finProdFinEquiv (c x, c' x), Measurable.of_discrete.comp (hc.prodMk hc'), fun m hm => ?_⟩
    obtain ⟨U, rfl⟩ := h m ((le_max_left _ _).trans hm)
    obtain ⟨U', rfl⟩ := h' m ((le_max_right _ _).trans hm)
    refine ⟨{p | (p.1, (finProdFinEquiv.symm p.2).1) ∈ U ∨ (p.1, (finProdFinEquiv.symm p.2).2) ∈ U'}, ?_⟩
    ext z; simp only [mem_union, mem_ofPred_eq, Equiv.symm_apply_apply]

theorem Elem.measurableSet {E : Set (ℝ≥0 × S)} (h : Elem E) : MeasurableSet E := by
  obtain ⟨m₀, r, c, hc, h⟩ := h
  obtain ⟨U, rfl⟩ := h m₀ le_rfl
  have h1 : Measurable fun z : ℝ≥0 × S => (⌈2 ^ m₀ * z.1⌉₊, c z.2) :=
    (Nat.measurable_ceil.comp (measurable_fst.const_mul _)).prodMk (hc.comp measurable_snd)
  exact h1 (.of_discrete (s := U))

theorem elem_generate : (inferInstance : MeasurableSpace (ℝ≥0 × S)) = MeasurableSpace.generateFrom {E | Elem E} := by
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le fun E hE => Elem.measurableSet hE)
  refine sup_le ?_ ?_
  · rw [← measurable_iff_comap_le]
    refine @measurable_of_Iic _ _ _ _ _ (MeasurableSpace.generateFrom {E | Elem E}) _ _ _ _ fun a => ?_
    have h1 : (Prod.fst : ℝ≥0 × S → ℝ≥0) ⁻¹' Iic a = ⋂ k : ℕ, {z | ⌈2 ^ k * z.1⌉₊ ≤ ⌈2 ^ k * a⌉₊} := by
      ext z
      simp only [mem_preimage, mem_Iic, mem_iInter, mem_ofPred_eq]
      refine ⟨fun h k => Nat.ceil_mono (by gcongr), fun h => ?_⟩
      have h2 : ∀ k : ℕ, (z.1 : ℝ) ≤ a + (1 / 2) ^ k := by
        intro k
        have h3 : 2 ^ k * z.1 ≤ 2 ^ k * a + 1 :=
          (Nat.le_ceil _).trans ((Nat.cast_le.2 (h k)).trans (Nat.ceil_lt_add_one zero_le).le)
        have h4 : (2 : ℝ) ^ k * z.1 ≤ 2 ^ k * a + 1 := by exact_mod_cast h3
        have h5 : (0 : ℝ) < 2 ^ k := by positivity
        have h6 : (2 : ℝ) ^ k * (a + (1 / 2) ^ k) = 2 ^ k * a + 1 := by rw [mul_add, ← mul_pow]; norm_num
        rw [← h6] at h4
        exact le_of_mul_le_mul_left h4 h5
      have h7 : Tendsto (fun k : ℕ => (a : ℝ) + (1 / 2) ^ k) atTop (𝓝 (a + 0)) :=
        tendsto_const_nhds.add (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
      have h8 := ge_of_tendsto' h7 h2
      rw [add_zero] at h8
      exact_mod_cast h8
    rw [h1]
    refine MeasurableSet.iInter fun k => MeasurableSpace.measurableSet_generateFrom ?_
    refine ⟨k, 1, fun _ => 0, measurable_const, fun m hm => ⟨{p | p.1 ≤ ⌈2 ^ k * a⌉₊ * 2 ^ (m - k)}, ?_⟩⟩
    ext z
    simp only [mem_ofPred_eq, Nat.ceil_le]
    push_cast
    have h2 : (2 : ℝ≥0) ^ m * z.1 = 2 ^ k * z.1 * 2 ^ (m - k) := by
      rw [mul_right_comm, ← pow_add, Nat.add_sub_cancel' hm]
    rw [h2, mul_le_mul_iff_left₀ (by positivity)]
  · rintro _ ⟨A, hA, rfl⟩
    classical
    refine MeasurableSpace.measurableSet_generateFrom ⟨0, 2, fun x => if x ∈ A then 1 else 0,
      Measurable.ite hA measurable_const measurable_const, fun m _ => ⟨{p | p.2 = 1}, ?_⟩⟩
    ext z; simp

omit mS in
/-- An elementary set within a box is a finite union of cells. -/
theorem elem_inter_box (B : Set S) (T m : ℕ) {r : ℕ} (c : S → Fin r) (U : Set (ℕ × Fin r)) :
    {z : ℝ≥0 × S | (⌈2 ^ m * z.1⌉₊, c z.2) ∈ U} ∩ Ioc 0 (T : ℝ≥0) ×ˢ B =
      ⋃ p ∈ {p : Fin (T * 2 ^ m) × Fin r | ((p.1 : ℕ) + 1, p.2) ∈ U}, cell B T m c p := by
  have h2 : (0 : ℝ≥0) < 2 ^ m := by positivity
  have key : ∀ (t : ℝ≥0) (k : ℕ), t ∈ Ioc ((k : ℝ≥0) / 2 ^ m) (((k + 1 : ℕ) : ℝ≥0) / 2 ^ m) ↔ ⌈2 ^ m * t⌉₊ = k + 1 := by
    intro t k
    rw [Nat.ceil_eq_iff (Nat.succ_ne_zero k), mem_Ioc, div_lt_iff₀ h2, le_div_iff₀ h2, mul_comm t]
    simp
  ext ⟨t, x⟩
  simp only [mem_inter_iff, mem_ofPred_eq, mem_prod, mem_iUnion, cell, exists_prop, key, mem_preimage, mem_singleton_iff]
  constructor
  · rintro ⟨hU, ⟨h0, hT⟩, hx⟩
    have h3 : 0 < ⌈2 ^ m * t⌉₊ := Nat.ceil_pos.2 (by positivity)
    have h4 : ⌈2 ^ m * t⌉₊ ≤ T * 2 ^ m := by
      refine Nat.ceil_le.2 ?_
      push_cast; rw [mul_comm]; gcongr
    refine ⟨(⟨⌈2 ^ m * t⌉₊ - 1, by omega⟩, c x), ?_, ?_, rfl, hx⟩
    · dsimp only; rwa [Nat.sub_add_cancel h3]
    · dsimp only; omega
  · rintro ⟨⟨k, i⟩, hU, h5, h6, hx⟩
    dsimp only at hU h5 h6
    refine ⟨by rw [h5, h6]; exact hU, ?_, hx⟩
    have h7 := (key t k).2 h5
    refine ⟨zero_le.trans_lt h7.1, h7.2.trans ?_⟩
    rw [div_le_iff₀ h2]
    exact_mod_cast k.2

end MoT.POIH
