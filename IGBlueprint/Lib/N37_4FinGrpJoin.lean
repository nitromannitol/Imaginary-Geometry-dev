import Mathlib

/-!
# Node 37.4: gluing changes of clock

`exists_extend`: an increasing bijection between dense sets of times of two open intervals extends to an increasing bijection of the
intervals. `join_pieces`: two paths which run through equal pieces in the same order, on dense families of times, are equal up to an
increasing change of clock.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N37_4Fin

/-- Between two times of an open interval there is a time of a dense set. -/
theorem dense_between {T D : Set ℝ} (hc : T.OrdConnected) (hd : T ⊆ closure D) {s t : ℝ} (hs : s ∈ T) (ht : t ∈ T) (h : s < t) :
    ∃ d ∈ D, d ∈ Ioo s t := by
  have hm : (s + t) / 2 ∈ Ioo s t := ⟨by linarith, by linarith⟩
  obtain ⟨d, h1, h2⟩ := mem_closure_iff.1 (hd (hc.out hs ht ⟨hm.1.le, hm.2.le⟩)) _ isOpen_Ioo hm
  exact ⟨d, h2, h1⟩

theorem exists_below {T : Set ℝ} (ho : IsOpen T) {t : ℝ} (ht : t ∈ T) : ∃ s ∈ T, s < t := by
  obtain ⟨ε, h0, h⟩ := Metric.isOpen_iff.1 ho t ht
  exact ⟨t - ε / 2, h (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith), by linarith⟩

theorem exists_above {T : Set ℝ} (ho : IsOpen T) {t : ℝ} (ht : t ∈ T) : ∃ s ∈ T, t < s := by
  obtain ⟨ε, h0, h⟩ := Metric.isOpen_iff.1 ho t ht
  exact ⟨t + ε / 2, h (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith), by linarith⟩

/-- An increasing map onto an open interval is continuous. -/
theorem cont_of_onto {T T' : Set ℝ} (ho : IsOpen T) (ho' : IsOpen T') {Φ : ℝ → ℝ} (hm : StrictMonoOn Φ T) (hi : Φ '' T = T') :
    ContinuousOn Φ T := fun _ ht =>
  (hm.continuousAt_of_image_mem_nhds (ho.mem_nhds ht)
    (hi ▸ ho'.mem_nhds (hi ▸ mem_image_of_mem Φ ht))).continuousWithinAt

/-- **Extension from a dense set of times.** -/
theorem exists_extend {T T' D D' : Set ℝ} (ho : IsOpen T) (hc : T.OrdConnected) (ho' : IsOpen T') (hc' : T'.OrdConnected)
    (hD : D ⊆ T) (hD' : D' ⊆ T') (hd : T ⊆ closure D) (hd' : T' ⊆ closure D') {φ : ℝ → ℝ} (hφ : StrictMonoOn φ D) (hi : φ '' D = D') :
    ∃ Φ : ℝ → ℝ, StrictMonoOn Φ T ∧ Φ '' T = T' ∧ EqOn Φ φ D := by
  have below : ∀ t ∈ T, ∃ d ∈ D, d < t := fun t ht => by
    obtain ⟨s, hs, hst⟩ := exists_below ho ht
    obtain ⟨d, h1, h2⟩ := dense_between hc hd hs ht hst
    exact ⟨d, h1, h2.2⟩
  have above : ∀ t ∈ T, ∃ d ∈ D, t < d := fun t ht => by
    obtain ⟨s, hs, hst⟩ := exists_above ho ht
    obtain ⟨d, h1, h2⟩ := dense_between hc hd ht hs hst
    exact ⟨d, h1, h2.1⟩
  have hmem : ∀ d ∈ D, φ d ∈ D' := fun d h => hi ▸ mem_image_of_mem φ h
  let Φ : ℝ → ℝ := fun t => sSup (φ '' (D ∩ Iic t))
  have hub : ∀ t, ∀ d ∈ D, t ≤ d → ∀ y ∈ φ '' (D ∩ Iic t), y ≤ φ d := by
    rintro t d hdD hle _ ⟨e, ⟨h1, h2⟩, rfl⟩
    exact hφ.monotoneOn h1 hdD (h2.trans hle)
  have hle : ∀ t ∈ T, ∀ d ∈ D, d ≤ t → φ d ≤ Φ t := fun t ht d h1 h2 => by
    obtain ⟨b, h3, h4⟩ := above t ht
    exact le_csSup ⟨φ b, hub t b h3 h4.le⟩ ⟨d, ⟨h1, h2⟩, rfl⟩
  have hge : ∀ t ∈ T, ∀ d ∈ D, t ≤ d → Φ t ≤ φ d := fun t ht d h1 h2 => by
    obtain ⟨b, h3, h4⟩ := below t ht
    exact csSup_le ⟨_, b, ⟨h3, h4.le⟩, rfl⟩ (hub t d h1 h2)
  have heq : EqOn Φ φ D := fun d h => le_antisymm (hge d (hD h) d h le_rfl) (hle d (hD h) d h le_rfl)
  have hmono : StrictMonoOn Φ T := fun s hs t ht hst => by
    obtain ⟨d, h1, h2⟩ := dense_between hc hd hs ht hst
    obtain ⟨d', h3, h4⟩ := dense_between hc hd (hD h1) ht h2.2
    exact (hge s hs d h1 h2.1.le).trans_lt ((hφ h1 h3 h4.1).trans_le (hle t ht d' h3 h4.2.le))
  refine ⟨Φ, hmono, Subset.antisymm ?_ fun y hy => ?_, heq⟩
  · rintro _ ⟨t, ht, rfl⟩
    obtain ⟨b, h1, h2⟩ := below t ht
    obtain ⟨c, h3, h4⟩ := above t ht
    exact hc'.out (hD' (hmem b h1)) (hD' (hmem c h3)) ⟨hle t ht b h1 h2.le, hge t ht c h3 h4.le⟩
  · obtain ⟨y₁, hy1, hy1'⟩ := exists_below ho' hy
    obtain ⟨y₂, hy2, hy2'⟩ := exists_above ho' hy
    obtain ⟨u, hu, hu'⟩ := dense_between hc' hd' hy1 hy hy1'
    obtain ⟨v, hv, hv'⟩ := dense_between hc' hd' hy hy2 hy2'
    rw [← hi] at hu hv
    obtain ⟨b, hb, rfl⟩ := hu
    obtain ⟨c, hcD, rfl⟩ := hv
    let S : Set ℝ := {d ∈ D | φ d ≤ y}
    have hSb : ∀ d ∈ S, d ≤ c := fun d h => by
      by_contra h1
      exact absurd ((hφ hcD h.1 (not_le.1 h1)).trans_le h.2) (not_lt.2 hv'.1.le)
    have hbS : b ∈ S := ⟨hb, hu'.2.le⟩
    have h1 : b ≤ sSup S := le_csSup ⟨c, hSb⟩ hbS
    have h2 : sSup S ≤ c := csSup_le ⟨b, hbS⟩ hSb
    have hT : sSup S ∈ T := hc.out (hD hb) (hD hcD) ⟨h1, h2⟩
    have hΦT : Φ (sSup S) ∈ T' :=
      hc'.out (hD' (hmem b hb)) (hD' (hmem c hcD)) ⟨hle _ hT b hb h1, hge _ hT c hcD h2⟩
    refine ⟨sSup S, hT, le_antisymm (not_lt.1 fun h => ?_) (not_lt.1 fun h => ?_)⟩
    · obtain ⟨w, hw, hw'⟩ := dense_between hc' hd' hy hΦT h
      rw [← hi] at hw
      obtain ⟨d, hdD, rfl⟩ := hw
      have h3 : sSup S ≤ d := csSup_le ⟨b, hbS⟩ fun e he => by
        by_contra h4
        exact absurd ((hφ hdD he.1 (not_le.1 h4)).trans_le he.2) (not_lt.2 hw'.1.le)
      exact absurd (hge _ hT d hdD h3) (not_le.2 hw'.2)
    · obtain ⟨w, hw, hw'⟩ := dense_between hc' hd' hΦT hy h
      rw [← hi] at hw
      obtain ⟨d, hdD, rfl⟩ := hw
      exact absurd (hle _ hT d hdD (le_csSup ⟨c, hSb⟩ ⟨hdD, hw'.2.le⟩)) (not_le.2 hw'.1)

/-- **Two paths with equal pieces in the same order are equal up to a change of clock.** -/
theorem join_pieces {X : Type} [TopologicalSpace X] [T2Space X] {T T' : Set ℝ} (ho : IsOpen T) (hc : T.OrdConnected)
    (ho' : IsOpen T') (hc' : T'.OrdConnected) {f f' : ℝ → X} (hf : ContinuousOn f T) (hf' : ContinuousOn f' T')
    {ι : Type} {I I' : ι → Set ℝ} (hI : ∀ i, I i ⊆ T) (hI' : ∀ i, I' i ⊆ T') (hd : T ⊆ closure (⋃ i, I i)) (hd' : T' ⊆ closure (⋃ i, I' i))
    (hord : ∀ i j, i ≠ j → ((∀ s ∈ I i, ∀ t ∈ I j, s < t) ∧ ∀ s ∈ I' i, ∀ t ∈ I' j, s < t) ∨
      ((∀ s ∈ I i, ∀ t ∈ I j, t < s) ∧ ∀ s ∈ I' i, ∀ t ∈ I' j, t < s))
    {φ : ι → ℝ → ℝ} (hφ : ∀ i, StrictMonoOn (φ i) (I i)) (hi : ∀ i, φ i '' I i = I' i) (he : ∀ i, ∀ t ∈ I i, f' (φ i t) = f t) :
    ∃ Φ : ℝ → ℝ, StrictMonoOn Φ T ∧ Φ '' T = T' ∧ (∀ t ∈ T, f' (Φ t) = f t) ∧ ∀ i, EqOn Φ (φ i) (I i) := by
  classical
  have huniq : ∀ i j t, t ∈ I i → t ∈ I j → i = j := fun i j t h1 h2 => by
    by_contra h
    rcases hord i j h with h3 | h3
    · exact lt_irrefl _ (h3.1 t h1 t h2)
    · exact lt_irrefl _ (h3.1 t h1 t h2)
  let ψ : ℝ → ℝ := fun t => if h : ∃ i, t ∈ I i then φ h.choose t else 0
  have hψ : ∀ i, ∀ t ∈ I i, ψ t = φ i t := fun i t ht => by
    have h : ∃ i, t ∈ I i := ⟨i, ht⟩
    show (if h : ∃ i, t ∈ I i then φ h.choose t else 0) = _
    rw [dite_eq_left h, huniq h.choose i t h.choose_spec ht]
  have hψI : ∀ i, ∀ t ∈ I i, ψ t ∈ I' i := fun i t ht => by rw [hψ i t ht, ← hi i]; exact mem_image_of_mem _ ht
  have hmono : StrictMonoOn ψ (⋃ i, I i) := by
    intro s hs t ht hst
    obtain ⟨i, hs⟩ := mem_iUnion.1 hs
    obtain ⟨j, ht⟩ := mem_iUnion.1 ht
    by_cases hij : i = j
    · subst hij
      rw [hψ i s hs, hψ i t ht]; exact hφ i hs ht hst
    · rcases hord i j hij with h | h
      · exact h.2 _ (hψI i s hs) _ (hψI j t ht)
      · exact absurd (h.1 s hs t ht) (not_lt.2 hst.le)
  have him : ψ '' (⋃ i, I i) = ⋃ i, I' i := by
    rw [image_iUnion]
    refine iUnion_congr fun i => ?_
    rw [← hi i]; exact image_congr (hψ i)
  obtain ⟨Φ, h1, h2, h3⟩ := exists_extend ho hc ho' hc' (iUnion_subset hI) (iUnion_subset hI') hd hd' hmono him
  have hcont := cont_of_onto ho ho' h1 h2
  have hmaps : MapsTo Φ T T' := fun t ht => h2 ▸ mem_image_of_mem Φ ht
  refine ⟨Φ, h1, h2, fun t ht => ?_, fun i t ht => (h3 (mem_iUnion.2 ⟨i, ht⟩)).trans (hψ i t ht)⟩
  have h4 : EqOn (f' ∘ Φ) f (⋃ i, I i) := fun s hs => by
    obtain ⟨i, hs'⟩ := mem_iUnion.1 hs
    show f' (Φ s) = f s
    rw [h3 hs, hψ i s hs']; exact he i s hs'
  exact h4.of_subset_closure (hf'.comp hcont hmaps) hf (iUnion_subset hI) hd ht

end IGBlueprint.Lib.N37_4Fin
