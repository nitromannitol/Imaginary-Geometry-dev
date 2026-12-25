import MoT.POIHD

/-!
# part E: the point set over boxes
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev
open scoped NNReal ENNReal Real

namespace MoT.POIH

variable {Ω S : Type*} [mΩ : MeasurableSpace Ω] [mS : MeasurableSpace S] {P : Measure Ω}

/-! ## The counting measure of a graph -/

theorem mark_apply (J : Set ℝ≥0) (m : ℝ≥0 → S) {R : Set (ℝ≥0 × S)} (hR : MeasurableSet R) :
    markMeasure J m R = ∑' v : J, R.indicator (1 : ℝ≥0 × S → ℝ≥0∞) ((v : ℝ≥0), m v) := by
  rw [markMeasure, Measure.sum_apply _ hR]
  simp_rw [Measure.dirac_apply' _ hR]

theorem mark_finite {J : Set ℝ≥0} {m : ℝ≥0 → S} {R : Set (ℝ≥0 × S)} (hR : MeasurableSet R) (h : markMeasure J m R ≠ ⊤) :
    {v : J | ((v : ℝ≥0), m v) ∈ R}.Finite := by
  rw [mark_apply _ _ hR] at h
  refine (ENNReal.finite_const_le_of_tsum_ne_top h one_ne_zero).subset fun v hv => ?_
  have hv' : ((v : ℝ≥0), m v) ∈ R := hv
  simp [hv']

/-- Counts are integers. -/
theorem mark_nat {J : Set ℝ≥0} {m : ℝ≥0 → S} {R : Set (ℝ≥0 × S)} (hR : MeasurableSet R) (h : markMeasure J m R ≠ ⊤) :
    ∃ k : ℕ, markMeasure J m R = k := by
  classical
  have hf := mark_finite hR h
  refine ⟨hf.toFinset.card, ?_⟩
  rw [mark_apply _ _ hR, tsum_eq_sum (s := hf.toFinset)]
  · rw [Finset.sum_congr rfl (g := fun _ => 1)]
    · simp
    · intro v hv
      have hv' : ((v : ℝ≥0), m v) ∈ R := by simpa using hv
      simp [hv']
  · intro v hv
    have hv' : ((v : ℝ≥0), m v) ∉ R := by simpa using hv
    simp [hv']

/-- A set in which all points of the graph have the same label contains at most one point. -/
theorem mark_le_one {J : Set ℝ≥0} {m : ℝ≥0 → S} {R : Set (ℝ≥0 × S)} (hR : MeasurableSet R)
    (h : ∀ v ∈ J, ∀ w ∈ J, (v, m v) ∈ R → (w, m w) ∈ R → v = w) : markMeasure J m R ≤ 1 := by
  rw [mark_apply _ _ hR]
  by_cases h0 : ∃ v : J, ((v : ℝ≥0), m v) ∈ R
  · obtain ⟨v, hv⟩ := h0
    rw [tsum_eq_single v]
    · simp [hv]
    · intro w hw
      have : ((w : ℝ≥0), m w) ∉ R := fun hw' => hw (Subtype.ext (h w w.2 v v.2 hw' hv))
      simp [this]
  · push Not at h0
    simp [h0]

/-- Finitely many labels up to `T`: short intervals contain at most one. -/
theorem mark_small {J : Set ℝ≥0} {m : ℝ≥0 → S} {B : Set S} (hB : MeasurableSet B) (T : ℝ≥0)
    (h : markMeasure J m (Ioc 0 T ×ˢ B) ≠ ⊤) :
    ∃ δ > 0, ∀ s t : ℝ≥0, s ≤ t → t ≤ T → (t : ℝ) - s < δ → markMeasure J m (Ioc s t ×ˢ B) ≤ 1 := by
  have hf := (mark_finite (measurableSet_Ioc.prod hB) h).image (fun v : J => (v : ℝ≥0))
  set F := (fun v : J => (v : ℝ≥0)) '' {v : J | ((v : ℝ≥0), m v) ∈ Ioc 0 T ×ˢ B}
  have h1 : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ p ∈ F.offDiag, δ < dist p.1 p.2 := by
    refine (eventually_all_finite hf.offDiag).2 fun p hp => ?_
    exact mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (dist_pos.2 hp.2.2))
  obtain ⟨δ, h2, hδ⟩ := (h1.and self_mem_nhdsWithin).exists
  refine ⟨δ, hδ, fun s t hst htT hd => mark_le_one (measurableSet_Ioc.prod hB) fun v hv w hw hv' hw' => ?_⟩
  by_contra hne
  have h3 : ∀ x ∈ J, (x, m x) ∈ Ioc s t ×ˢ B → x ∈ F := fun x hx hx' =>
    ⟨⟨x, hx⟩, ⟨⟨zero_le.trans_lt hx'.1.1, hx'.1.2.trans htT⟩, hx'.2⟩, rfl⟩
  have h4 := h2 (v, w) ⟨h3 v hv hv', h3 w hw hw', hne⟩
  have a1 : (s : ℝ) < v := by exact_mod_cast hv'.1.1
  have a2 : (v : ℝ) ≤ t := by exact_mod_cast hv'.1.2
  have a3 : (s : ℝ) < w := by exact_mod_cast hw'.1.1
  have a4 : (w : ℝ) ≤ t := by exact_mod_cast hw'.1.2
  have h5 : dist v w < δ := by
    rw [NNReal.dist_eq, abs_lt]; constructor <;> linarith
  exact lt_asymm h4 h5

/-! ## The hypotheses -/

/-- The hypotheses of `isPoisson_of_increments`, together. -/
structure Hyp (N : Ω → Measure (ℝ≥0 × S)) (B : ℕ → Set S) (P : Measure Ω) : Prop where
  hB : ∀ j, MeasurableSet (B j)
  hBm : Monotone B
  hBu : ⋃ j, B j = univ
  pts : ∀ᵐ ω ∂P, ∃ (J : Set ℝ≥0) (m : ℝ≥0 → S), 0 ∉ J ∧ N ω = markMeasure J m
  fin : ∀ (t : ℝ≥0) (j : ℕ), ∀ᵐ ω ∂P, N ω (Ioc 0 t ×ˢ B j) ≠ ⊤
  stat : ∀ (j r : ℕ) (A : Fin r → Set S), (∀ i, MeasurableSet (A i)) → (∀ i, A i ⊆ B j) →
    Pairwise (Function.onFun Disjoint A) → ∀ s t, s ≤ t →
      IdentDistrib (fun ω i => N ω (Ioc s t ×ˢ A i)) (fun ω i => N ω (Ioc 0 (t - s) ×ˢ A i)) P P
  indep : ∀ (j r : ℕ) (A : Fin r → Set S), (∀ i, MeasurableSet (A i)) → (∀ i, A i ⊆ B j) →
    Pairwise (Function.onFun Disjoint A) → ∀ u : ℕ → ℝ≥0, Monotone u →
      iIndepFun (fun (k : ℕ) ω i => N ω (Ioc (u k) (u (k + 1)) ×ˢ A i)) P

variable {N : Ω → Measure (ℝ≥0 × S)} {B : ℕ → Set S}

theorem Hyp.ae_fin (H : Hyp N B P) : ∀ᵐ ω ∂P, ∀ (t : ℝ≥0) j, N ω (Ioc 0 t ×ˢ B j) ≠ ⊤ := by
  filter_upwards [ae_all_iff.2 fun n : ℕ => ae_all_iff.2 fun j => H.fin n j] with ω hω t j
  obtain ⟨n, hn⟩ := exists_nat_ge t
  exact ne_top_of_le_ne_top (hω n j) (measure_mono (prod_mono (Ioc_subset_Ioc_right hn) subset_rfl))

theorem Hyp.aemeas (H : Hyp N B P) {j : ℕ} {A : Set S} (hA : MeasurableSet A) (hAB : A ⊆ B j) {s t : ℝ≥0} (hst : s ≤ t) :
    AEMeasurable (fun ω => N ω (Ioc s t ×ˢ A)) P :=
  (H.stat j 1 (fun _ => A) (fun _ => hA) (fun _ => hAB) (fun a b hab => absurd (Subsingleton.elim a b) hab) s t
    hst).aemeasurable_fst.eval 0

/-- On a box the counts have the law of independent Poisson variables. -/
theorem Hyp.box [IsProbabilityMeasure P] (H : Hyp N B P) (j r : ℕ) (A : Fin r → Set S) (hA : ∀ i, MeasurableSet (A i))
    (hAB : ∀ i, A i ⊆ B j) (hd : Pairwise (Function.onFun Disjoint A)) :
    ∃ l : Fin r → ℝ≥0, ∀ s t, s ≤ t → IsPC (fun i => l i * (t - s)) (fun i ω => (N ω (Ioc s t ×ˢ A i)).toReal) P := by
  let fl : (Fin r → ℝ≥0∞) → Fin r → ℕ := fun x i => ⌊(x i).toReal⌋₊
  have hfl : Measurable fl := Measurable.of_eval fun i =>
    Nat.measurable_floor.comp (ENNReal.measurable_toReal.comp (measurable_pi_apply i))
  let C : ℝ≥0 → Ω → Fin r → ℕ := fun t ω => fl fun i => N ω (Ioc 0 t ×ˢ A i)
  have hR : ∀ (s t : ℝ≥0) i, MeasurableSet (Ioc s t ×ˢ A i) := fun s t i => measurableSet_Ioc.prod (hA i)
  -- counts are integers
  have hint : ∀ᵐ ω ∂P, ∀ (s t : ℝ≥0) i, ((⌊(N ω (Ioc s t ×ˢ A i)).toReal⌋₊ : ℕ) : ℝ≥0∞) = N ω (Ioc s t ×ˢ A i) := by
    filter_upwards [H.pts, H.ae_fin] with ω ⟨J, m, _, hJ⟩ hf s t i
    have h1 : N ω (Ioc s t ×ˢ A i) ≠ ⊤ :=
      ne_top_of_le_ne_top (hf t j) (measure_mono (prod_mono (Ioc_subset_Ioc_left zero_le) (hAB i)))
    rw [hJ] at h1 ⊢
    obtain ⟨k, hk⟩ := mark_nat (hR s t i) h1
    rw [hk]; simp
  have hinc : ∀ᵐ ω ∂P, ∀ s t : ℝ≥0, s ≤ t → C t ω - C s ω = fl fun i => N ω (Ioc s t ×ˢ A i) := by
    filter_upwards [hint] with ω hω s t hst
    funext i
    have h1 : N ω (Ioc 0 t ×ˢ A i) = N ω (Ioc 0 s ×ˢ A i) + N ω (Ioc s t ×ˢ A i) := by
      rw [← measure_union _ (hR s t i), ← union_prod, Ioc_union_Ioc_eq_Ioc zero_le hst]
      exact Set.Disjoint.set_prod_left (Ioc_disjoint_Ioc_of_le le_rfl) _ _
    rw [← hω, ← hω 0 s, ← hω s t] at h1
    have h2 : ⌊(N ω (Ioc 0 t ×ˢ A i)).toReal⌋₊ = ⌊(N ω (Ioc 0 s ×ˢ A i)).toReal⌋₊ + ⌊(N ω (Ioc s t ×ˢ A i)).toReal⌋₊ := by
      exact_mod_cast h1
    change ⌊(N ω (Ioc 0 t ×ˢ A i)).toReal⌋₊ - ⌊(N ω (Ioc 0 s ×ˢ A i)).toReal⌋₊ = ⌊(N ω (Ioc s t ×ˢ A i)).toReal⌋₊
    omega
  have key : ∃ l : Fin r → ℝ≥0, ∀ s t, s ≤ t →
      IsPC (fun i => l i * (t - s)) (fun i ω => ((C t ω i - C s ω i : ℕ) : ℝ)) P := by
    refine increments_isPC ?_ ?_ ?_ ?_ ?_
    · exact ae_of_all _ fun ω => by funext i; simp [C, fl]
    · filter_upwards [hint] with ω hω a b hab i
      have h1 : N ω (Ioc 0 a ×ˢ A i) ≤ N ω (Ioc 0 b ×ˢ A i) := measure_mono (prod_mono (Ioc_subset_Ioc_right hab) subset_rfl)
      rw [← hω, ← hω 0 b] at h1
      exact_mod_cast h1
    · intro s t hst
      have h2 := (H.stat j r A hA hAB hd s t hst).comp hfl
      have h3 : fl ∘ (fun ω i => N ω (Ioc s t ×ˢ A i)) =ᵐ[P] fun ω => C t ω - C s ω := by
        filter_upwards [hinc] with ω h1 using (h1 s t hst).symm
      exact (IdentDistrib.of_ae_eq h2.aemeasurable_fst h3).symm.trans h2
    · refine HasIndepIncrements.of_nat fun u hu _ => ?_
      refine ((H.indep j r A hA hAB hd u hu).comp (fun _ => fl) fun _ => hfl).congr fun k => ?_
      filter_upwards [hinc] with ω h1 using (h1 _ _ (hu k.le_succ)).symm
    · filter_upwards [hinc, hint, H.pts, H.ae_fin] with ω h1 h2 ⟨J, m, _, hJ⟩ hf T
      have h3 := hf T j
      rw [hJ] at h3
      obtain ⟨δ, hδ, h4⟩ := mark_small (H.hB j) T h3
      refine ⟨δ, hδ, fun s t hst htT hd' => ?_⟩
      have h5 : ∀ i, C t ω i - C s ω i = ⌊(N ω (Ioc s t ×ˢ A i)).toReal⌋₊ := fun i => congrFun (h1 s t hst) i
      simp_rw [h5]
      have h6 : ((∑ i, ⌊(N ω (Ioc s t ×ˢ A i)).toReal⌋₊ : ℕ) : ℝ≥0∞) ≤ 1 := by
        push_cast
        simp_rw [h2]
        rw [← tsum_fintype (L := .unconditional _), ← measure_iUnion (fun a b hab => Set.Disjoint.set_prod_right (hd hab) _ _) (hR s t)]
        refine (measure_mono (iUnion_subset fun i => prod_mono subset_rfl (hAB i))).trans ?_
        rw [hJ]; exact h4 s t hst htT hd'
      exact_mod_cast h6
  obtain ⟨l, hl⟩ := key
  refine ⟨l, fun s t hst => (hl s t hst).congr fun i => ?_⟩
  filter_upwards [hinc, hint] with ω h1 h2
  have h3 := congrFun (h1 s t hst) i
  simp only [Pi.sub_apply] at h3
  rw [h3, ← h2 s t i]; simp [fl]

end MoT.POIH
