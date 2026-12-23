import Mathlib

/-!
# Analytic sets are null measurable

For a finite measure on a Hausdorff space, an analytic set is filled from inside by compact sets
up to measure zero.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N36_3

variable {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- A continuous image of the sequences of naturals has compact subsets of almost full outer
measure. -/
theorem exists_compact_of_range (μ : Measure X) [IsFiniteMeasure μ] {f : (ℕ → ℕ) → X}
    (hf : Continuous f) {t : ENNReal} (ht : t < μ (range f)) :
    ∃ C : Set X, IsCompact C ∧ C ⊆ range f ∧ t ≤ μ C := by
  classical
  let E (g : ℕ → ℕ) (K : ℕ) : Set (ℕ → ℕ) := {x | ∀ k < K, x k ≤ g k}
  have hstep (g : ℕ → ℕ) (K : ℕ) (hg : t < μ (f '' E g K)) :
      ∃ m, t < μ (f '' E (Function.update g K m) (K + 1)) := by
    have hmono : Monotone fun m => f '' E (Function.update g K m) (K + 1) := by
      intro m m' hm
      refine image_mono fun x hx k hk => (hx k hk).trans ?_
      by_cases h : k = K
      · subst h; simpa using hm
      · rw [Function.update_of_ne h, Function.update_of_ne h]
    have hU : (⋃ m, f '' E (Function.update g K m) (K + 1)) = f '' E g K := by
      rw [← image_iUnion]
      congr 1
      ext x
      simp only [mem_iUnion]
      constructor
      · rintro ⟨m, hm⟩ k hk
        have h := hm k (hk.trans (Nat.lt_succ_self K))
        rwa [Function.update_of_ne hk.ne] at h
      · intro hx
        refine ⟨x K, fun k hk => ?_⟩
        by_cases h : k = K
        · subst h; simp
        · rw [Function.update_of_ne h]
          exact hx k (lt_of_le_of_ne (Nat.lt_succ_iff.1 hk) h)
    rw [← hU, hmono.measure_iUnion] at hg
    exact lt_iSup_iff.1 hg
  have h0 : t < μ (f '' E (fun _ => 0) 0) := by
    have e : E (fun _ => 0) 0 = univ := eq_univ_of_forall fun x k hk => absurd hk (Nat.not_lt_zero k)
    rwa [e, image_univ]
  choose pick hpick using hstep
  let G : (K : ℕ) → {g : ℕ → ℕ // t < μ (f '' E g K)} := fun K =>
    Nat.rec (motive := fun K => {g : ℕ → ℕ // t < μ (f '' E g K)}) ⟨fun _ => 0, h0⟩
      (fun K p => ⟨Function.update p.1 K (pick p.1 K p.2), hpick p.1 K p.2⟩) K
  have hG (K : ℕ) : (G (K + 1)).1 = Function.update (G K).1 K (pick (G K).1 K (G K).2) := rfl
  set g : ℕ → ℕ := fun k => (G (k + 1)).1 k with hgdef
  have hagree : ∀ K k, k < K → (G K).1 k = g k := by
    intro K
    induction K with
    | zero => intro k hk; exact absurd hk (Nat.not_lt_zero k)
    | succ K ih =>
      intro k hk
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | h
      · rw [hG, Function.update_of_ne h.ne]
        exact ih k h
      · subst h; rfl
  have hE (K : ℕ) : E (G K).1 K = E g K := by
    ext x
    exact forall₂_congr fun k hk => by rw [hagree K k hk]
  have hbig (K : ℕ) : t ≤ μ (closure (f '' E g K)) := by
    have := (G K).2
    rw [hE K] at this
    exact this.le.trans (measure_mono subset_closure)
  set C0 : Set (ℕ → ℕ) := {x | ∀ k, x k ≤ g k} with hC0
  have hC0c : IsCompact C0 := by
    have e : C0 = univ.pi fun k => Iic (g k) := by
      ext x; simp [hC0, Pi.le_def]
    rw [e]
    exact isCompact_univ_pi fun k => (finite_Iic _).isCompact
  have hsub : (⋂ K, closure (f '' E g K)) ⊆ f '' C0 := by
    intro y hy
    by_contra hny
    have hsep : SeparatedNhds (f '' C0) {y} :=
      SeparatedNhds.of_isCompact_isCompact (hC0c.image hf) isCompact_singleton
        (disjoint_singleton_right.2 hny)
    obtain ⟨U, V, hUo, hVo, hCU, hyV, hUV⟩ := hsep
    have hK : ∃ K, E g K ⊆ f ⁻¹' U := by
      by_contra hcon
      push Not at hcon
      have hx (K : ℕ) : ∃ x ∈ E g K, f x ∉ U := by
        obtain ⟨x, hx, hxU⟩ := not_subset.1 (hcon K)
        exact ⟨x, hx, hxU⟩
      choose x hxE hxU using hx
      have hx' (K : ℕ) : (fun k => min (x K k) (g k)) ∈ C0 := fun k => min_le_right _ _
      obtain ⟨x0, hx0, φ, hφ, hlim⟩ := hC0c.isSeqCompact hx'
      have hlim2 : Tendsto (fun n => x (φ n)) atTop (𝓝 x0) := by
        rw [tendsto_pi_nhds] at hlim ⊢
        intro k
        refine (hlim k).congr' ?_
        filter_upwards [eventually_gt_atTop k] with n hn
        exact min_eq_left (hxE (φ n) k (hn.trans_le (hφ.id_le n)))
      have h2 : ∀ᶠ n in atTop, x (φ n) ∈ f ⁻¹' U :=
        hlim2.eventually ((hUo.preimage hf).mem_nhds (hCU (mem_image_of_mem f hx0)))
      obtain ⟨n, hn⟩ := h2.exists
      exact hxU (φ n) hn
    obtain ⟨K, hK⟩ := hK
    have h1 : closure (f '' E g K) ⊆ Vᶜ :=
      closure_minimal ((image_subset_iff.2 hK).trans
        (subset_compl_iff_disjoint_right.2 hUV)) hVo.isClosed_compl
    exact h1 (mem_iInter.1 hy K) (hyV rfl)
  refine ⟨f '' C0, hC0c.image hf, image_subset_range _ _, le_trans ?_ (measure_mono hsub)⟩
  have hanti : Antitone fun K => closure (f '' E g K) := fun K K' h =>
    closure_mono (image_mono fun x hx k hk => hx k (hk.trans_le h))
  rw [hanti.measure_iInter (fun K => isClosed_closure.measurableSet.nullMeasurableSet)
    ⟨0, measure_ne_top _ _⟩]
  exact le_iInf hbig

/-- An analytic set is null measurable for every finite measure. -/
theorem nullMeasurableSet_of_analytic (μ : Measure X) [IsFiniteMeasure μ] {s : Set X}
    (hs : AnalyticSet s) : NullMeasurableSet s μ := by
  rw [AnalyticSet] at hs
  rcases hs with rfl | ⟨f, hf, rfl⟩
  · exact MeasurableSet.empty.nullMeasurableSet
  have h : ∀ n : ℕ, ∃ C : Set X, IsCompact C ∧ C ⊆ range f ∧ μ (range f) - (n + 1 : ENNReal)⁻¹ ≤ μ C := by
    intro n
    by_cases h0 : μ (range f) = 0
    · exact ⟨∅, isCompact_empty, empty_subset _, by simp [h0]⟩
    exact exists_compact_of_range μ hf
      (ENNReal.sub_lt_self (measure_ne_top _ _) h0 (by simp))
  choose C hCc hCs hCm using h
  set B := ⋃ n, C n with hB
  have hBm : MeasurableSet B := MeasurableSet.iUnion fun n => (hCc n).isClosed.measurableSet
  have hBs : B ⊆ range f := iUnion_subset hCs
  have hle : μ (range f) ≤ μ B := by
    have hlim : Tendsto (fun n : ℕ => μ (range f) - (n + 1 : ENNReal)⁻¹) atTop (𝓝 (μ (range f) - 0)) := by
      refine ENNReal.Tendsto.sub tendsto_const_nhds ?_ (Or.inl (measure_ne_top _ _))
      have h1 := ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
      simpa [Function.comp_def] using h1
    rw [tsub_zero] at hlim
    exact le_of_tendsto' hlim fun n => (hCm n).trans (measure_mono (subset_iUnion C n))
  have hA : B =ᵐ[μ] toMeasurable μ (range f) :=
    ae_eq_of_subset_of_measure_ge (hBs.trans (subset_toMeasurable _ _))
      (by rw [measure_toMeasurable]; exact hle) hBm.nullMeasurableSet (measure_ne_top _ _)
  have h1 : B =ᵐ[μ] range f := by
    refine HasSubset.Subset.eventuallyLE hBs |>.antisymm ?_
    exact (HasSubset.Subset.eventuallyLE (subset_toMeasurable μ (range f))).trans hA.symm.le
  exact hBm.nullMeasurableSet.congr h1

end IGBlueprint.Lib.N36_3
