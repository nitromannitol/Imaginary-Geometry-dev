import IGBlueprint.Lib.N32_2FinDefs

/-!
# Node 32.2: the uniqueness clause

`exists_iso`: two dense sequences of times with the same order are exchanged by an increasing bijection of the line.
`extStep`: the step `ExtStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N32_2Fin

open IGBlueprint

/-- **Increasing bijections from dense sequences.** -/
theorem exists_iso {T T' : ℕ → ℝ} (hT : DenseRange T) (hT' : DenseRange T') (h : ∀ i j, T i < T j ↔ T' i < T' j) :
    ∃ τ : ℝ ≃o ℝ, ∀ i, τ (T i) = T' i := by
  have hle : ∀ i j, T i ≤ T j ↔ T' i ≤ T' j := fun i j => by rw [← not_lt, ← not_lt, h j i]
  have pick : ∀ {a b : ℝ}, a < b → ∃ i, T i ∈ Ioo a b := fun hab =>
    hT.exists_mem_open isOpen_Ioo (nonempty_Ioo.2 hab)
  let f : ℝ → ℝ := fun t => sSup (T' '' {i | T i ≤ t})
  have hne : ∀ t, (T' '' {i | T i ≤ t}).Nonempty := fun t => by
    obtain ⟨i, hi⟩ := pick (show t - 1 < t by linarith)
    exact ⟨_, i, hi.2.le, rfl⟩
  have hub : ∀ t j, t ≤ T j → T' j ∈ upperBounds (T' '' {i | T i ≤ t}) := by
    rintro t j ht _ ⟨i, hi, rfl⟩
    exact (hle i j).1 (le_trans hi ht)
  have hle' : ∀ t j, t ≤ T j → f t ≤ T' j := fun t j ht => csSup_le (hne t) (hub t j ht)
  have hge : ∀ t j, T j ≤ t → T' j ≤ f t := fun t j ht => by
    obtain ⟨i, hi⟩ := pick (show t < t + 1 by linarith)
    exact le_csSup ⟨T' i, hub t i hi.1.le⟩ ⟨j, ht, rfl⟩
  have hval : ∀ i, f (T i) = T' i := fun i => le_antisymm (hle' _ _ le_rfl) (hge _ _ le_rfl)
  have hmono : StrictMono f := fun s t hst => by
    obtain ⟨i, hi⟩ := pick hst
    obtain ⟨j, hj⟩ := pick hi.2
    exact ((hle' s i hi.1.le).trans_lt ((h i j).1 hj.1)).trans_le (hge t j hj.2.le)
  have hdr : DenseRange f := hT'.mono (by rintro _ ⟨i, rfl⟩; exact ⟨T i, hval i⟩)
  have hc : Continuous f := hmono.monotone.continuous_of_denseRange hdr
  have hs : Function.Surjective f := by
    refine hc.surjective (tendsto_atTop_atTop_of_monotone hmono.monotone fun b => ?_)
      (tendsto_atBot_atBot_of_monotone hmono.monotone fun b => ?_)
    · obtain ⟨t, ht⟩ := hdr.exists_mem_open isOpen_Ioi ⟨b + 1, show b < b + 1 by linarith⟩
      exact ⟨t, le_of_lt ht⟩
    · obtain ⟨t, ht⟩ := hdr.exists_mem_open isOpen_Iio ⟨b - 1, show b - 1 < b by linarith⟩
      exact ⟨t, le_of_lt ht⟩
  exact ⟨hmono.orderIsoOfSurjective f hs, hval⟩

/-- **Step `ExtStep`.** -/
theorem extStep : ExtStep := by
  intro c z r hc h
  obtain ⟨hcont, T, hT, -, hr, hv⟩ := id h
  refine ⟨h, fun T' hT' _ hr' => ?_, fun a ⟨hac, T', hT', _, hr', hv'⟩ => ?_⟩
  · obtain ⟨τ, hτ⟩ := exists_iso hT' hT fun i j => (hr' i j).symm.trans (hr i j)
    refine ⟨⟨c.η ∘ τ⟩, ⟨hcont.comp τ.continuous, fun i => ?_⟩, fun a ⟨ha, hai⟩ => ?_⟩
    · show c.η (τ (T' i)) = z i
      rw [hτ]; exact hv i
    · have h1 : a.η = c.η ∘ τ := hT'.equalizer ha (hcont.comp τ.continuous) (funext fun i => by
        show a.η (T' i) = c.η (τ (T' i))
        rw [hτ, hai, hv])
      calc a = ⟨a.η⟩ := rfl
        _ = _ := by rw [h1]
  · obtain ⟨τ, hτ⟩ := exists_iso hT' hT fun i j => (hr' i j).symm.trans (hr i j)
    have h1 : a.η = c.η ∘ τ := hT'.equalizer hac (hcont.comp τ.continuous) (funext fun i => by
      show a.η (T' i) = c.η (τ (T' i))
      rw [hτ, hv', hv])
    refine ⟨⟨τ, h1⟩, fun ha => ⟨τ 0, fun t => ?_⟩⟩
    have key : ∀ s t, s ≤ t → τ t - τ s = t - s := fun s t hst => by
      have h2 := ha s t hst
      have h3 := hc (τ s) (τ t) (τ.monotone hst)
      have h4 : a.interval s t = c.interval (τ s) (τ t) := by
        unfold Contour.interval
        rw [h1, image_comp, OrderIso.image_Icc]
      rw [h4, h3] at h2
      exact (ENNReal.ofReal_eq_ofReal_iff (sub_nonneg.2 (τ.monotone hst)) (sub_nonneg.2 hst)).1 h2
    rw [h1]
    show c.η (τ t) = c.η (t + τ 0)
    congr 1
    rcases le_total 0 t with h5 | h5
    · linarith [key 0 t h5]
    · linarith [key t 0 h5]

end IGBlueprint.Lib.N32_2Fin
