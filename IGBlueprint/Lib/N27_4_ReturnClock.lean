import IGBlueprint.GateLines

/-!
# Node 27.4: returning times along a clock (cards 67 and 68)
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N27_4

open IGBlueprint

/-- A returning time is carried along a clock to a returning time of the image set. -/
theorem returning_clock {a b : Passage} {f : ℂ → ℂ} {τ : ℝ → ℝ} {K : Set ℂ}
    (hτc : ContinuousOn τ (Icc 0 1)) (hτm : StrictMonoOn τ (Icc 0 1))
    (_hτ : MapsTo τ (Icc 0 1) (Ioo 0 1)) (haH : MapsTo a.pos (Ioc 0 1) H)
    (hf : InjOn f H) (hab : ∀ u ∈ Ioc (0 : ℝ) 1, b.pos (τ u) = f (a.pos u))
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (h : a.returning t K) :
    b.returning (τ t) (f '' (K ∩ H)) := by
  obtain ⟨hK, hev⟩ := h
  have htm : t ∈ Ioc (0 : ℝ) 1 := ⟨ht0, ht1⟩
  refine ⟨?_, ?_⟩
  · rw [hab t htm]
    exact mem_image_of_mem f ⟨hK, haH htm⟩
  obtain ⟨l, hl, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hev
  have hlt : max l 0 < t := max_lt hl ht0
  have hlI : max l 0 ∈ Icc (0 : ℝ) 1 := ⟨le_max_right _ _, hlt.le.trans ht1⟩
  have hτlt : τ (max l 0) < τ t := hτm hlI ⟨ht0.le, ht1⟩ hlt
  filter_upwards [Ioo_mem_nhdsLT hτlt] with v hv
  have hc : ContinuousOn τ (Icc (max l 0) t) := hτc.mono (Icc_subset_Icc hlI.1 ht1)
  obtain ⟨u, hu, rfl⟩ := intermediate_value_Ioo hlt.le hc hv
  have hum : u ∈ Ioc (0 : ℝ) 1 :=
    ⟨lt_of_le_of_lt (le_max_right _ _) hu.1, hu.2.le.trans ht1⟩
  rw [hab u hum]
  rintro ⟨z, ⟨hzK, hzH⟩, he⟩
  have hz : z = a.pos u := hf hzH (haH hum) he
  exact hsub ⟨lt_of_le_of_lt (le_max_left _ _) hu.1, hu.2⟩ (hz ▸ hzK)

/-- A passage returns to a set at countably many times. -/
theorem countable_returning (b : Passage) (K : Set ℂ) :
    {t : ℝ | b.returning t K}.Countable := by
  have h : ∀ t : {t : ℝ | b.returning t K}, ∃ q : ℚ, (q : ℝ) < t.1 ∧
      ∀ u ∈ Ioo (q : ℝ) t.1, b.pos u ∉ K := fun t => by
    obtain ⟨l, hl, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 t.2.2
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show l < t.1 from hl)
    exact ⟨q, hq2, fun u hu => hsub ⟨hq1.trans hu.1, hu.2⟩⟩
  choose q hq using h
  have hinj : Function.Injective q := fun s t he => by
    refine Subtype.ext (le_antisymm (not_lt.1 fun hlt => ?_) (not_lt.1 fun hlt => ?_))
    · exact (hq s).2 t.1 ⟨by rw [he]; exact (hq t).1, hlt⟩ t.2.1
    · exact (hq t).2 s.1 ⟨by rw [← he]; exact (hq s).1, hlt⟩ s.2.1
  exact countable_coe_iff.1 hinj.countable

end IGBlueprint.Lib.N27_4
