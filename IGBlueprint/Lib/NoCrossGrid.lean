import Mathlib

/-!
# The pairs of times at which two injective arcs are at different points form a connected set

The meetings may accumulate. The only hypothesis on them: at each meeting there are times of the one arc just before the
meeting at which it is not on the other arc near the point of the meeting, and the same with the two arcs exchanged.

Proof: the times of the one arc at which it is off the whole other arc are dense (`good_near`), the
segments over these times form a connected cross, and the cross is dense in the set of the statement.
-/

set_option autoImplicit false

open Set Filter Topology

namespace GridLight

/-- In each open interval of times of `b` there is a time at which `b` is not on the arc `a`. -/
theorem good_near {a b : ℝ → ℂ} {s1 s2 t1 t2 : ℝ} (ha : ContinuousOn a (Icc s1 s2)) (ia : InjOn a (Icc s1 s2))
    (hb : ContinuousOn b (Icc t1 t2))
    (h1 : ∀ s ∈ Icc s1 s2, ∀ t ∈ Ioo t1 t2, a s = b t →
      ∃ ε : ℝ, 0 < ε ∧ ∀ w : ℝ, 0 < w → ∃ u ∈ Ioo (t - w) t, ∀ r ∈ Icc s1 s2, |r - s| < ε → a r ≠ b u)
    {x y : ℝ} (hxy : x < y) (hx : t1 ≤ x) (hy : y ≤ t2) :
    ∃ u ∈ Ioo x y, ∀ r ∈ Icc s1 s2, a r ≠ b u := by
  by_contra hcon
  have hall : ∀ u ∈ Ioo x y, ∃ r ∈ Icc s1 s2, a r = b u := by
    intro u hu
    by_contra h
    exact hcon ⟨u, hu, fun r hr e => h ⟨r, hr, e⟩⟩
  obtain ⟨t, htx, hty⟩ := exists_between hxy
  have ht : t ∈ Ioo t1 t2 := ⟨lt_of_le_of_lt hx htx, lt_of_lt_of_le hty hy⟩
  obtain ⟨s, hs, hst⟩ := hall t ⟨htx, hty⟩
  obtain ⟨ε, hε, hw⟩ := h1 s hs t ht hst
  -- the part of the arc `a` away from the time `s` is compact and does not contain `b t`
  have hcl : IsClosed {r : ℝ | ε ≤ |r - s|} := isClosed_le (by fun_prop) (by fun_prop)
  have hKc : IsCompact (Icc s1 s2 ∩ {r : ℝ | ε ≤ |r - s|}) := isCompact_Icc.inter_right hcl
  have hsub : Icc s1 s2 ∩ {r : ℝ | ε ≤ |r - s|} ⊆ Icc s1 s2 := fun r hr => hr.1
  have hKi : IsClosed (a '' (Icc s1 s2 ∩ {r : ℝ | ε ≤ |r - s|})) :=
    (hKc.image_of_continuousOn (ha.mono hsub)).isClosed
  have hbt : b t ∉ a '' (Icc s1 s2 ∩ {r : ℝ | ε ≤ |r - s|}) := by
    rintro ⟨r, ⟨hr, hr'⟩, e⟩
    have hrs : r = s := ia hr hs (e.trans hst.symm)
    have hr'' : ε ≤ |r - s| := hr'
    rw [hrs, sub_self, abs_zero] at hr''
    linarith
  have hct : ContinuousAt b t := hb.continuousAt (Icc_mem_nhds ht.1 ht.2)
  have hnb : (a '' (Icc s1 s2 ∩ {r : ℝ | ε ≤ |r - s|}))ᶜ ∈ 𝓝 (b t) := hKi.isOpen_compl.mem_nhds hbt
  have hev : ∀ᶠ u in 𝓝 t, b u ∈ (a '' (Icc s1 s2 ∩ {r : ℝ | ε ≤ |r - s|}))ᶜ := hct.eventually_mem hnb
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨u, hu, hu'⟩ := hw (min δ (t - x)) (lt_min hδ (sub_pos.2 htx))
  have m1 : min δ (t - x) ≤ δ := min_le_left _ _
  have m2 : min δ (t - x) ≤ t - x := min_le_right _ _
  have u1 : t - min δ (t - x) < u := hu.1
  have u2 : u < t := hu.2
  obtain ⟨r, hr, hru⟩ := hall u ⟨by linarith, by linarith⟩
  by_cases hc : |r - s| < ε
  · exact hu' r hr hc hru
  · have hd : dist u t < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
    have hn : b u ∉ a '' (Icc s1 s2 ∩ {r : ℝ | ε ≤ |r - s|}) := hδ' hd
    exact hn ⟨r, ⟨hr, not_lt.1 hc⟩, hru⟩

/-- A property found in each small interval is found near each point of the segment. -/
theorem near_point {s1 s2 : ℝ} (hs : s1 < s2) {P : ℝ → Prop}
    (H : ∀ x y : ℝ, x < y → s1 ≤ x → y ≤ s2 → ∃ u ∈ Ioo x y, P u) {s ε : ℝ} (hsm : s ∈ Icc s1 s2) (hε : 0 < ε) :
    ∃ u ∈ Icc s1 s2, |s - u| < ε ∧ P u := by
  have k1 : s1 ≤ s := hsm.1
  have k2 : s ≤ s2 := hsm.2
  have hlt : max s1 (s - ε) < min s2 (s + ε) :=
    max_lt (lt_min hs (by linarith)) (lt_min (by linarith) (by linarith))
  obtain ⟨u, hu, hP⟩ := H (max s1 (s - ε)) (min s2 (s + ε)) hlt (le_max_left _ _) (min_le_left _ _)
  have a1 : s1 < u := lt_of_le_of_lt (le_max_left _ _) hu.1
  have a2 : s - ε < u := lt_of_le_of_lt (le_max_right _ _) hu.1
  have b1 : u < s2 := lt_of_lt_of_le hu.2 (min_le_left _ _)
  have b2 : u < s + ε := lt_of_lt_of_le hu.2 (min_le_right _ _)
  exact ⟨u, ⟨a1.le, b1.le⟩, abs_lt.2 ⟨by linarith, by linarith⟩, hP⟩

theorem grid_light {a b : ℝ → ℂ} {s1 s2 t1 t2 : ℝ} (hs : s1 < s2) (ht : t1 < t2) (ha : ContinuousOn a (Icc s1 s2))
    (ia : InjOn a (Icc s1 s2)) (hb : ContinuousOn b (Icc t1 t2)) (ib : InjOn b (Icc t1 t2))
    (h1 : ∀ s ∈ Icc s1 s2, ∀ t ∈ Ioo t1 t2, a s = b t →
      ∃ ε : ℝ, 0 < ε ∧ ∀ w : ℝ, 0 < w → ∃ u ∈ Ioo (t - w) t, ∀ r ∈ Icc s1 s2, |r - s| < ε → a r ≠ b u)
    (h2 : ∀ t ∈ Icc t1 t2, ∀ s ∈ Ioo s1 s2, a s = b t →
      ∃ ε : ℝ, 0 < ε ∧ ∀ w : ℝ, 0 < w → ∃ u ∈ Ioo (s - w) s, ∀ r ∈ Icc t1 t2, |r - t| < ε → b r ≠ a u) :
    IsPreconnected {p : ℝ × ℝ | p ∈ Icc s1 s2 ×ˢ Icc t1 t2 ∧ a p.1 ≠ b p.2} := by
  have HJ : ∀ x y : ℝ, x < y → t1 ≤ x → y ≤ t2 → ∃ u ∈ Ioo x y, ∀ r ∈ Icc s1 s2, a r ≠ b u :=
    fun x y hxy hx hy => good_near ha ia hb h1 hxy hx hy
  have h2' : ∀ t ∈ Icc t1 t2, ∀ s ∈ Ioo s1 s2, b t = a s →
      ∃ ε : ℝ, 0 < ε ∧ ∀ w : ℝ, 0 < w → ∃ u ∈ Ioo (s - w) s, ∀ r ∈ Icc t1 t2, |r - t| < ε → b r ≠ a u :=
    fun t ht' s hs' e => h2 t ht' s hs' e.symm
  have HI : ∀ x y : ℝ, x < y → s1 ≤ x → y ≤ s2 → ∃ u ∈ Ioo x y, ∀ r ∈ Icc t1 t2, b r ≠ a u :=
    fun x y hxy hx hy => good_near hb ib ha h2' hxy hx hy
  obtain ⟨s0, hs0, hs0'⟩ := HI s1 s2 hs le_rfl le_rfl
  obtain ⟨t0, ht0, ht0'⟩ := HJ t1 t2 ht le_rfl le_rfl
  have hs0I : s0 ∈ Icc s1 s2 := ⟨hs0.1.le, hs0.2.le⟩
  have ht0J : t0 ∈ Icc t1 t2 := ⟨ht0.1.le, ht0.2.le⟩
  -- the cross
  have hC : IsPreconnected {p : ℝ × ℝ | p ∈ Icc s1 s2 ×ˢ Icc t1 t2 ∧
      ((∀ r ∈ Icc t1 t2, b r ≠ a p.1) ∨ ∀ r ∈ Icc s1 s2, a r ≠ b p.2)} := by
    refine isPreconnected_of_forall ((s0, t0) : ℝ × ℝ) ?_
    rintro ⟨s, t⟩ ⟨⟨hs', ht'⟩, h⟩
    have hsI : s ∈ Icc s1 s2 := hs'
    have htJ : t ∈ Icc t1 t2 := ht'
    rcases h with h | h
    · have hh : ∀ r ∈ Icc t1 t2, b r ≠ a s := h
      refine ⟨({s} : Set ℝ) ×ˢ Icc t1 t2 ∪ Icc s1 s2 ×ˢ ({t0} : Set ℝ), ?_, ?_, ?_, ?_⟩
      · rintro ⟨p, q⟩ (⟨hp, hq⟩ | ⟨hp, hq⟩)
        · have hp' : p = s := hp
          rw [hp']
          exact ⟨⟨hsI, hq⟩, Or.inl hh⟩
        · have hq' : q = t0 := hq
          rw [hq']
          exact ⟨⟨hp, ht0J⟩, Or.inr ht0'⟩
      · exact Or.inr ⟨hs0I, mem_singleton t0⟩
      · exact Or.inl ⟨mem_singleton s, htJ⟩
      · exact IsPreconnected.union ((s, t0) : ℝ × ℝ) ⟨mem_singleton s, ht0J⟩
          ⟨hsI, mem_singleton t0⟩ (isPreconnected_singleton.prod isPreconnected_Icc)
          (isPreconnected_Icc.prod isPreconnected_singleton)
    · have hh : ∀ r ∈ Icc s1 s2, a r ≠ b t := h
      refine ⟨({s0} : Set ℝ) ×ˢ Icc t1 t2 ∪ Icc s1 s2 ×ˢ ({t} : Set ℝ), ?_, ?_, ?_, ?_⟩
      · rintro ⟨p, q⟩ (⟨hp, hq⟩ | ⟨hp, hq⟩)
        · have hp' : p = s0 := hp
          rw [hp']
          exact ⟨⟨hs0I, hq⟩, Or.inl hs0'⟩
        · have hq' : q = t := hq
          rw [hq']
          exact ⟨⟨hp, htJ⟩, Or.inr hh⟩
      · exact Or.inl ⟨mem_singleton s0, ht0J⟩
      · exact Or.inr ⟨hsI, mem_singleton t⟩
      · exact IsPreconnected.union ((s0, t) : ℝ × ℝ) ⟨mem_singleton s0, htJ⟩
          ⟨hs0I, mem_singleton t⟩ (isPreconnected_singleton.prod isPreconnected_Icc)
          (isPreconnected_Icc.prod isPreconnected_singleton)
  refine hC.subset_closure ?_ ?_
  · rintro ⟨s, t⟩ ⟨⟨hs', ht'⟩, h⟩
    refine ⟨⟨hs', ht'⟩, ?_⟩
    rcases h with h | h
    · exact fun e => h t ht' e.symm
    · exact h s hs'
  · rintro ⟨s, t⟩ ⟨⟨hs', ht'⟩, _⟩
    have hsI : s ∈ Icc s1 s2 := hs'
    have htJ : t ∈ Icc t1 t2 := ht'
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    obtain ⟨u, hu, hd, hP⟩ := near_point hs HI hsI hε
    refine ⟨((u, t) : ℝ × ℝ), ⟨⟨hu, htJ⟩, Or.inl hP⟩, ?_⟩
    rw [Prod.dist_eq]
    refine max_lt ?_ ?_
    · show dist s u < ε
      rw [Real.dist_eq]
      exact hd
    · show dist t t < ε
      rw [dist_self]
      exact hε

end GridLight
