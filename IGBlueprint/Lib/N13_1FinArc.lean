import IGBlueprint.Lib.N9_4FinLim

/-!
# Node 13.1: uniform local connectivity of a disk slit by converging arcs

`ulc_arc`: if the arcs `α n` converge uniformly to an arc and all start on the unit circle and are otherwise
inside the disk, then the complements of the slit disks are uniformly locally connected.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N13_1Fin

variable {X : Type*} [MetricSpace X] [CompactSpace X] {α : ℕ → C(X, ℂ)} {g : C(X, ℂ)}

/-- A uniform modulus for the inverses of converging injective maps. -/
theorem inv_mod (hlim : Tendsto α atTop (𝓝 g)) (hi : ∀ n, Function.Injective (α n))
    (hg : Function.Injective g) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ n u v, dist (α n u) (α n v) < δ → dist u v < η := by
  have hK := hlim.isCompact_insert_range
  set K := (insert g (range α)) ×ˢ {p : X × X | η ≤ dist p.1 p.2} with hKdef
  have hKc : IsCompact K := hK.prod (isClosed_le continuous_const (by fun_prop)).isCompact
  have hcont : Continuous fun q : C(X, ℂ) × (X × X) => dist (q.1 q.2.1) (q.1 q.2.2) := by fun_prop
  have hpos : ∀ q ∈ K, 0 < dist (q.1 q.2.1) (q.1 q.2.2) := by
    rintro ⟨f, u, v⟩ ⟨hf, huv⟩
    have hne : u ≠ v := fun h => by
      have : η ≤ dist u v := huv
      rw [h, dist_self] at this
      linarith
    refine dist_pos.2 fun h => hne ?_
    rcases hf with rfl | ⟨n, rfl⟩
    · exact hg h
    · exact hi n h
  by_cases hne : K.Nonempty
  · obtain ⟨q, hq, hmin⟩ := hKc.exists_isMinOn hne hcont.continuousOn
    refine ⟨_, hpos q hq, fun n u v h => ?_⟩
    by_contra h1
    exact absurd h (not_lt.2 (hmin (show (α n, (u, v)) ∈ K from ⟨Or.inr ⟨n, rfl⟩, not_lt.1 h1⟩)))
  · refine ⟨1, one_pos, fun n u v _ => ?_⟩
    by_contra h1
    exact hne ⟨(α n, (u, v)), Or.inr ⟨n, rfl⟩, not_lt.1 h1⟩

/-- A uniform modulus of continuity. -/
theorem fwd_mod (hlim : Tendsto α atTop (𝓝 g)) {η : ℝ} (hη : 0 < η) :
    ∃ ρ > 0, ∀ n u v, dist u v < ρ → dist (α n u) (α n v) < η := by
  have hK := hlim.isCompact_insert_range
  have hcont : Continuous fun q : C(X, ℂ) × (X × X) => dist (q.1 q.2.1) (q.1 q.2.2) := by fun_prop
  set K := ((insert g (range α)) ×ˢ (univ : Set (X × X))) ∩
    {q | η ≤ dist (q.1 q.2.1) (q.1 q.2.2)} with hKdef
  have hKc : IsCompact K := (hK.prod isCompact_univ).inter_right (isClosed_le continuous_const hcont)
  have hd : Continuous fun q : C(X, ℂ) × (X × X) => dist q.2.1 q.2.2 := by fun_prop
  by_cases hne : K.Nonempty
  · obtain ⟨q, hq, hmin⟩ := hKc.exists_isMinOn hne hd.continuousOn
    refine ⟨dist q.2.1 q.2.2, dist_pos.2 fun h => ?_, fun n u v h => ?_⟩
    · have h1 : η ≤ dist (q.1 q.2.1) (q.1 q.2.2) := hq.2
      rw [h, dist_self] at h1
      linarith
    · by_contra h1
      exact absurd h (not_lt.2 (hmin (show (α n, (u, v)) ∈ K from
        ⟨⟨Or.inr ⟨n, rfl⟩, mem_univ _⟩, not_lt.1 h1⟩)))
  · refine ⟨1, one_pos, fun n u v _ => ?_⟩
    by_contra h1
    exact hne ⟨(α n, (u, v)), ⟨Or.inr ⟨n, rfl⟩, mem_univ _⟩, not_lt.1 h1⟩

/-- Points of the arcs near the circle are near the start. -/
theorem edge (hlim : Tendsto α atTop (𝓝 g)) {o : X} (hi : ∀ n t, t ≠ o → ‖α n t‖ < 1)
    (hg : ∀ t, t ≠ o → ‖g t‖ < 1) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ n t, 1 - δ < ‖α n t‖ → dist t o < η := by
  have hK := hlim.isCompact_insert_range
  set K := (insert g (range α)) ×ˢ {t : X | η ≤ dist t o} with hKdef
  have hKc : IsCompact K := hK.prod (isClosed_le continuous_const (by fun_prop)).isCompact
  have hcont : Continuous fun q : C(X, ℂ) × X => 1 - ‖q.1 q.2‖ := by fun_prop
  have hpos : ∀ q ∈ K, 0 < 1 - ‖q.1 q.2‖ := by
    rintro ⟨f, t⟩ ⟨hf, ht⟩
    have hne : t ≠ o := fun h => by
      have : η ≤ dist t o := ht
      rw [h, dist_self] at this
      linarith
    rcases hf with rfl | ⟨n, rfl⟩
    · exact sub_pos.2 (hg t hne)
    · exact sub_pos.2 (hi n t hne)
  by_cases hne : K.Nonempty
  · obtain ⟨q, hq, hmin⟩ := hKc.exists_isMinOn hne hcont.continuousOn
    refine ⟨_, hpos q hq, fun n t h => ?_⟩
    by_contra h1
    have h2 : 1 - ‖q.1 q.2‖ ≤ 1 - ‖α n t‖ :=
      hmin (show (α n, t) ∈ K from ⟨Or.inr ⟨n, rfl⟩, not_lt.1 h1⟩)
    linarith
  · refine ⟨1, one_pos, fun n t _ => ?_⟩
    by_contra h1
    exact hne ⟨(α n, t), Or.inr ⟨n, rfl⟩, not_lt.1 h1⟩

/-- Two nearby points outside the disk are joined outside the disk. -/
theorem out_join {a b : ℂ} (ha : 1 ≤ ‖a‖) (hb : 1 ≤ ‖b‖) (hab : ‖a - b‖ ≤ 1 / 2) :
    ∃ B ⊆ {z : ℂ | 1 ≤ ‖z‖}, IsCompact B ∧ IsConnected B ∧ a ∈ B ∧ b ∈ B ∧ B ⊆ closedBall a (2 * ‖a - b‖) := by
  set ρ : ℂ → ℂ := fun z => ((max 1 ‖z‖ / ‖z‖ : ℝ) : ℂ) * z with hρ
  have hseg : ∀ z ∈ segment ℝ a b, ‖a - z‖ ≤ ‖a - b‖ ∧ 0 < ‖z‖ := by
    intro z hz
    have h1 : ‖a - z‖ ≤ ‖a - b‖ := by
      have h2 := (convex_closedBall a ‖a - b‖).segment_subset (mem_closedBall_self (norm_nonneg _))
        (show b ∈ closedBall a ‖a - b‖ by rw [mem_closedBall, dist_eq_norm, norm_sub_rev]) hz
      rwa [mem_closedBall, dist_eq_norm, norm_sub_rev] at h2
    exact ⟨h1, by linarith [norm_sub_norm_le a z]⟩
  have hfix : ∀ z : ℂ, 1 ≤ ‖z‖ → ρ z = z := fun z hz => by
    simp only [hρ]
    rw [max_eq_right hz, div_self (by linarith)]
    simp
  have hc : ContinuousOn ρ (segment ℝ a b) := by
    refine ContinuousOn.mul (Complex.continuous_ofReal.comp_continuousOn ?_) continuousOn_id
    exact ContinuousOn.div (by fun_prop) (by fun_prop) fun z hz => (hseg z hz).2.ne'
  refine ⟨ρ '' segment ℝ a b, ?_, ?_, ?_, ⟨a, left_mem_segment ℝ a b, hfix a ha⟩,
    ⟨b, right_mem_segment ℝ a b, hfix b hb⟩, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    have h0 := (hseg z hz).2
    show 1 ≤ ‖ρ z‖
    simp only [hρ]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ h0.ne']
    exact le_max_left _ _
  · refine IsCompact.image_of_continuousOn ?_ hc
    rw [segment_eq_image_lineMap]
    exact isCompact_Icc.image AffineMap.lineMap_continuous
  · exact ⟨⟨_, a, left_mem_segment ℝ a b, rfl⟩, (convex_segment a b).isPreconnected.image _ hc⟩
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨h1, h0⟩ := hseg z hz
    have h2 : ‖ρ z - z‖ ≤ ‖a - z‖ := by
      have e : ρ z - z = ((max 1 ‖z‖ / ‖z‖ - 1 : ℝ) : ℂ) * z := by simp only [hρ]; push_cast; ring
      have e' : max 1 ‖z‖ / ‖z‖ - 1 = (max 1 ‖z‖ - ‖z‖) / ‖z‖ := by field_simp
      rw [e, norm_mul, Complex.norm_real, e', Real.norm_of_nonneg
        (div_nonneg (sub_nonneg.2 (le_max_right _ _)) h0.le), div_mul_cancel₀ _ h0.ne']
      rcases le_total 1 ‖z‖ with h3 | h3
      · rw [max_eq_right h3, sub_self]; exact norm_nonneg _
      · rw [max_eq_left h3]; linarith [norm_sub_norm_le a z]
    rw [mem_closedBall, dist_eq_norm]
    calc ‖ρ z - a‖ = ‖(ρ z - z) - (a - z)‖ := by congr 1; ring
      _ ≤ ‖ρ z - z‖ + ‖a - z‖ := norm_sub_le _ _
      _ ≤ 2 * ‖a - b‖ := by linarith

section Interval

variable {α : ℕ → C(unitInterval, ℂ)} {g : C(unitInterval, ℂ)}

/-- A piece of an arc. -/
theorem piece (f : C(unitInterval, ℂ)) {ρ η : ℝ} (h : ∀ u v, dist u v < ρ → dist (f u) (f v) < η)
    {s t : unitInterval} (hst : dist s t < ρ) :
    ∃ B ⊆ range f, IsCompact B ∧ IsConnected B ∧ f s ∈ B ∧ f t ∈ B ∧ B ⊆ closedBall (f s) η := by
  set F : ℝ → ℂ := fun x => f (projIcc 0 1 zero_le_one x) with hF
  have hFc : Continuous F := f.continuous.comp continuous_projIcc
  have hFs : ∀ u : unitInterval, F u = f u := fun u => by simp only [hF]; rw [projIcc_val]
  refine ⟨F '' uIcc (s : ℝ) t, ?_, isCompact_uIcc.image hFc,
    ⟨⟨_, _, left_mem_uIcc, rfl⟩, isPreconnected_uIcc.image _ hFc.continuousOn⟩,
    ⟨_, left_mem_uIcc, hFs s⟩, ⟨_, right_mem_uIcc, hFs t⟩, ?_⟩
  · rintro _ ⟨x, -, rfl⟩
    exact ⟨_, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    have h1 : x ∈ Icc (0 : ℝ) 1 := uIcc_subset_Icc s.2 t.2 hx
    refine (h _ _ ?_).le
    rw [Subtype.dist_eq, projIcc_of_mem _ h1]
    have h2 : dist x (s : ℝ) ≤ dist (s : ℝ) t := by
      rw [Real.dist_eq, Real.dist_eq, abs_sub_comm (s : ℝ)]
      exact abs_sub_left_of_mem_uIcc hx
    exact h2.trans_lt hst

/-- **Uniform local connectivity of the complements of the slit disks.** -/
theorem ulc_arc {G : ℕ → Set ℂ} (hlim : Tendsto α atTop (𝓝 g)) (hi : ∀ n, Function.Injective (α n))
    (hg : Function.Injective g) (h0 : ∀ n, ‖α n 0‖ = 1) (h1 : ∀ n t, t ≠ 0 → ‖α n t‖ < 1)
    (h2 : ∀ t, t ≠ 0 → ‖g t‖ < 1) (hG : ∀ n, (G n)ᶜ = {z | 1 ≤ ‖z‖} ∪ range (α n)) :
    ∀ ε > 0, ∃ δ > 0, ∀ n, ∀ a ∈ (G n)ᶜ, ∀ b ∈ (G n)ᶜ, ‖a - b‖ < δ →
      ∃ B ⊆ (G n)ᶜ, IsCompact B ∧ IsConnected B ∧ B.Nontrivial ∧ a ∈ B ∧ b ∈ B ∧ diam B < ε := by
  intro ε hε
  set η := min (ε / 16) (1 / 8) with hη
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 / 8 := min_le_right _ _
  have hη2 : η ≤ ε / 16 := min_le_left _ _
  obtain ⟨ρ, hρ, hmod⟩ := fwd_mod hlim hη0
  obtain ⟨δ₁, hδ₁, hinv⟩ := inv_mod hlim hi hg hρ
  obtain ⟨δ₂, hδ₂, hedge⟩ := edge hlim h1 h2 hρ
  refine ⟨min (min δ₁ δ₂) η, by positivity, fun n a ha b hb hab => ?_⟩
  have hab1 : ‖a - b‖ < δ₁ := hab.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hab2 : ‖a - b‖ < δ₂ := hab.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hab3 : ‖a - b‖ < η := hab.trans_le (min_le_right _ _)
  have hO : {z : ℂ | 1 ≤ ‖z‖} ⊆ (G n)ᶜ := by rw [hG n]; exact subset_union_left
  have hA : range (α n) ⊆ (G n)ᶜ := by rw [hG n]; exact subset_union_right
  -- a small nontrivial set at a point
  have hC : ∃ C ⊆ (G n)ᶜ, IsCompact C ∧ IsConnected C ∧ C.Nontrivial ∧ a ∈ C ∧ C ⊆ closedBall a η := by
    have ha' := ha
    rw [hG n] at ha'
    rcases ha' with h | ⟨s, rfl⟩
    · have h' : 1 ≤ ‖a‖ := h
      have hp : 0 < ‖a‖ := by linarith
      set b' : ℂ := ((1 + η / ‖a‖ : ℝ) : ℂ) * a with hb'
      have hsub : ∀ z ∈ segment ℝ a b', 1 ≤ ‖z‖ ∧ ‖z - a‖ ≤ η := by
        rw [segment_eq_image']
        rintro _ ⟨t, ht, rfl⟩
        have e : a + t • (b' - a) = ((1 + t * (η / ‖a‖) : ℝ) : ℂ) * a := by
          rw [hb', Complex.real_smul]; push_cast; ring
        show 1 ≤ ‖a + t • (b' - a)‖ ∧ ‖a + t • (b' - a) - a‖ ≤ η
        have ht0 := ht.1
        have h3 : 0 ≤ t * (η / ‖a‖) := by positivity
        constructor
        · rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
          nlinarith
        · have e' : a + t • (b' - a) - a = ((t * (η / ‖a‖) : ℝ) : ℂ) * a := by
            rw [e]; push_cast; ring
          rw [e', norm_mul, Complex.norm_real, Real.norm_of_nonneg h3, mul_assoc,
            div_mul_cancel₀ _ hp.ne']
          nlinarith [ht.2]
      refine ⟨segment ℝ a b', fun z hz => hO (hsub z hz).1, ?_,
        ⟨⟨a, left_mem_segment ℝ a b'⟩, (convex_segment a b').isPreconnected⟩,
        ⟨a, left_mem_segment ℝ a b', b', right_mem_segment ℝ a b', ?_⟩, left_mem_segment ℝ a b',
        fun z hz => by rw [mem_closedBall, dist_eq_norm]; exact (hsub z hz).2⟩
      · rw [segment_eq_image_lineMap]
        exact isCompact_Icc.image AffineMap.lineMap_continuous
      · intro e
        have h3 := congrArg norm e
        rw [hb', norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), add_mul,
          div_mul_cancel₀ _ hp.ne'] at h3
        linarith
    · obtain ⟨t, ht, hts⟩ : ∃ t : unitInterval, dist s t < ρ ∧ t ≠ s := by
        have hne : (𝓝[≠] s).NeBot := inferInstance
        have h3 : ∀ᶠ t in 𝓝[≠] s, dist s t < ρ := by
          filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds s hρ)] with t ht
          rw [dist_comm]; exact ht
        obtain ⟨t, h4, h5⟩ := (h3.and self_mem_nhdsWithin).exists
        exact ⟨t, h4, h5⟩
      obtain ⟨B, h3, h4, h5, h6, h7, h8⟩ := piece (α n) (hmod n) ht
      exact ⟨B, h3.trans hA, h4, h5, ⟨_, h6, _, h7, fun e => hts (hi n e).symm⟩, h6, h8⟩
  -- a small set through both points
  have hB : ∃ B ⊆ (G n)ᶜ, IsCompact B ∧ IsConnected B ∧ a ∈ B ∧ b ∈ B ∧ B ⊆ closedBall a (6 * η) := by
    have mixed : ∀ s : unitInterval, ∀ c : ℂ, 1 ≤ ‖c‖ → ‖α n s - c‖ < δ₂ → ‖α n s - c‖ < η →
        ∃ B ⊆ (G n)ᶜ, IsCompact B ∧ IsConnected B ∧ α n s ∈ B ∧ c ∈ B ∧ B ⊆ closedBall (α n s) (5 * η) := by
      intro s c hc h3 h4
      have h5 : dist s 0 < ρ := hedge n s (by linarith [norm_sub_norm_le c (α n s), norm_sub_rev c (α n s)])
      obtain ⟨B, b1, b2, b3, b4, b5, b6⟩ := piece (α n) (hmod n) h5
      have h6 : ‖α n 0 - c‖ ≤ 2 * η := by
        have h7 := hmod n s 0 h5
        rw [dist_eq_norm] at h7
        calc ‖α n 0 - c‖ = ‖(α n s - c) - (α n s - α n 0)‖ := by congr 1; ring
          _ ≤ ‖α n s - c‖ + ‖α n s - α n 0‖ := norm_sub_le _ _
          _ ≤ 2 * η := by linarith
      obtain ⟨B', c1, c2, c3, c4, c5, c6⟩ := out_join (h0 n).ge hc (h6.trans (by linarith))
      refine ⟨B ∪ B', union_subset (b1.trans hA) (c1.trans hO), b2.union c2,
        ⟨⟨_, .inl b4⟩, b3.2.union (α n 0) b5 c4 c3.2⟩, .inl b4, .inr c5,
        union_subset (b6.trans (closedBall_subset_closedBall (by linarith))) (c6.trans ?_)⟩
      refine closedBall_subset_closedBall' ?_
      have h7 := hmod n s 0 h5
      rw [dist_comm] at h7
      linarith
    have ha' := ha
    have hb' := hb
    rw [hG n] at ha' hb'
    rcases ha' with h3 | ⟨s, rfl⟩ <;> rcases hb' with h4 | ⟨t, rfl⟩
    · obtain ⟨B, b1, b2, b3, b4, b5, b6⟩ := out_join h3 h4 (by linarith)
      exact ⟨B, b1.trans hO, b2, b3, b4, b5, b6.trans (closedBall_subset_closedBall (by linarith))⟩
    · obtain ⟨B, b1, b2, b3, b4, b5, b6⟩ := mixed t a h3 (by rwa [norm_sub_rev]) (by rwa [norm_sub_rev])
      refine ⟨B, b1, b2, b3, b5, b4, b6.trans (closedBall_subset_closedBall' ?_)⟩
      rw [dist_eq_norm, norm_sub_rev]
      linarith
    · obtain ⟨B, b1, b2, b3, b4, b5, b6⟩ := mixed s b h4 hab2 hab3
      exact ⟨B, b1, b2, b3, b4, b5, b6.trans (closedBall_subset_closedBall (by linarith))⟩
    · obtain ⟨B, b1, b2, b3, b4, b5, b6⟩ := piece (α n) (hmod n)
        (hinv n s t (by rw [dist_eq_norm]; exact hab1))
      exact ⟨B, b1.trans hA, b2, b3, b4, b5, b6.trans (closedBall_subset_closedBall (by linarith))⟩
  obtain ⟨C, c1, c2, c3, c4, c5, c6⟩ := hC
  obtain ⟨B, b1, b2, b3, b4, b5, b6⟩ := hB
  refine ⟨B ∪ C, union_subset b1 c1, b2.union c2, ⟨⟨a, .inl b4⟩, b3.2.union a b4 c5 c3.2⟩,
    c4.mono subset_union_right, .inl b4, .inl b5, ?_⟩
  have h3 : diam (B ∪ C) ≤ 2 * (6 * η) := diam_le_of_subset_closedBall (by positivity)
    (union_subset b6 (c6.trans (closedBall_subset_closedBall (by linarith))))
  linarith

end Interval

end IGBlueprint.Lib.N13_1Fin
