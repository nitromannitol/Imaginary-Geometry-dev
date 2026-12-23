import IGBlueprint.Lib.N36_2FinTarAbs
import IGBlueprint.Lib.N29_8Lens

/-!
# Node 36.2, step `MarkStep`: the points follow from the components

`meet`: if the components of the target agree, the two curves have a common point in each interval in which the component changes.
`prj_of_sv`: hence the curves agree at the times at which the clock is not constant.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N36_2Fin

open IGBlueprint IGBlueprint.Lib

local notation "I" => unitInterval

variable {a b : Curve} {x : Sph} {τ : ℝ} {Q : ℝ → ℝ}

/-- A frontier point of the later component which is in the earlier component is visited in between. -/
theorem visited {C C' : Set Sph} (hC : IsClosed C) (hC' : IsClosed C') (hx : x ∈ closure half) (hxC : x ∉ C) (hxC' : x ∉ C') {p : Sph}
    (hp : p ∈ Sv C x) (hf : p ∈ frontier (Sv C' x)) : p ∈ C' ∧ p ∉ C := by
  have c := exists_cell hC hx hxC
  have c' := exists_cell hC' hx hxC'
  refine ⟨?_, (c.sub hp).2⟩
  by_contra hn
  have h1 : p ∈ half := (c.sub hp).1
  have h2 : Sv C' p = Sv C' x := c'.eq_of hC' (subset_closure h1) hn hf.1
  have h3 := exists_cell hC' (subset_closure h1) hn
  obtain ⟨N, n1, n2, n3⟩ := h3.near
  have h4 : p ∈ Sv C' x := h2 ▸ n3 ⟨n2, h1⟩
  exact hf.2 ((c'.isOpen hC').interior_eq.symm ▸ h4)

/-- **A common point.** -/
theorem meet (hx : x ∈ closure half) {t₁ t₂ ρ₁ ρ₂ : ℝ} (h12 : t₁ ≤ t₂) (r12 : ρ₁ ≤ ρ₂)
    (ha : x ∉ Past a t₂) (hb : x ∉ Past b ρ₂) (e1 : Sv (Past a t₁) x = Sv (Past b ρ₁) x) (e2 : Sv (Past a t₂) x = Sv (Past b ρ₂) x)
    (hne : Sv (Past a t₁) x ≠ Sv (Past a t₂) x) :
    ∃ r ∈ Ioc t₁ t₂, ∃ ρ ∈ Ioc ρ₁ ρ₂, a.run r = b.run ρ := by
  have ha1 : x ∉ Past a t₁ := fun h => ha (past_mono a h12 h)
  have hb1 : x ∉ Past b ρ₁ := fun h => hb (past_mono b r12 h)
  have c1 := exists_cell (isClosed_past a t₁) hx ha1
  have c2 := exists_cell (isClosed_past a t₂) hx ha
  have hsub : Sv (Past a t₂) x ⊆ Sv (Past a t₁) x := sv_anti (isClosed_past a t₁) (isClosed_past a t₂) (past_mono a h12) hx
  obtain ⟨p, hp, hf⟩ : (Sv (Past a t₁) x ∩ frontier (Sv (Past a t₂) x)).Nonempty := by
    by_contra hn
    refine hne (Subset.antisymm ?_ hsub)
    refine N29_8Lens.sub_of_frontier c1.conn ?_ (disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 hn))
    obtain ⟨p, hp⟩ := c2.nonempty
    exact ⟨p, hsub hp, hp⟩
  obtain ⟨⟨r, hr, e3⟩, h3⟩ := visited (isClosed_past a t₁) (isClosed_past a t₂) hx ha1 ha hp hf
  rw [e1] at hp
  rw [e2] at hf
  obtain ⟨⟨ρ, hρ, e4⟩, h4⟩ := visited (isClosed_past b ρ₁) (isClosed_past b ρ₂) hx hb1 hb hp hf
  refine ⟨r, ⟨?_, hr.2⟩, ρ, ⟨?_, hρ.2⟩, e3.trans e4.symm⟩
  · by_contra hn
    exact h3 ⟨r, ⟨hr.1, not_lt.1 hn⟩, e3⟩
  · by_contra hn
    exact h4 ⟨ρ, ⟨hρ.1, not_lt.1 hn⟩, e4⟩

/-- **The projection from the components of the target.** -/
theorem prj_of_sv (hx : x ∈ closure half) (h0 : 0 < τ) (h1 : τ ≤ 1) (ha : a.run τ = x) (ha' : ∀ t, 0 ≤ t → t < τ → a.run t ≠ x)
    (hb : b.run 1 = x) (hb' : ∀ t, 0 ≤ t → t < 1 → b.run t ≠ x) (hm : MonotoneOn Q (Icc 0 τ)) (hc : ContinuousOn Q (Icc 0 τ))
    (h2 : Q 0 = 0) (h3 : Q τ = 1) (h4 : ∀ t ∈ Ico 0 τ, Q t < 1) (h5 : ∀ t ∈ Ioc 0 τ, 0 < Q t)
    (sv : ∀ t ∈ Ico 0 τ, Sv (Past a t) x = Sv (Past b (Q t)) x)
    (inj : ∀ t ∈ Ico 0 τ, ∀ u ∈ Ico 0 τ, Q t = Q u ↔ Sv (Past a t) x = Sv (Past a u) x) : Prj a b x τ Q := by
  have hna : ∀ t, t < τ → x ∉ Past a t := fun t ht ⟨s, hs, e⟩ => ha' s hs.1 (hs.2.trans_lt ht) e
  have hnb : ∀ t, t < 1 → x ∉ Past b t := fun t ht ⟨s, hs, e⟩ => hb' s hs.1 (hs.2.trans_lt ht) e
  have hτ : τ ∈ Icc 0 τ := ⟨h0.le, le_rfl⟩
  have hz : (0:ℝ) ∈ Icc 0 τ := ⟨le_rfl, h0.le⟩
  have hQ0 : ∀ t ∈ Icc 0 τ, 0 ≤ Q t := fun t ht => h2 ▸ hm hz ht ht.1
  have em : ∀ {C : Set Sph}, x ∈ C → Sv C x = ∅ := fun h => ite_eq_left h
  have e1 : Sv (Past a τ) x = ∅ := em ⟨τ, hτ, ha⟩
  have e2 : Sv (Past b 1) x = ∅ := em ⟨1, ⟨zero_le_one, le_rfl⟩, hb⟩
  have ne : ∀ t < τ, Sv (Past a t) x ≠ ∅ := fun t ht => (exists_cell (isClosed_past a t) hx (hna t ht)).nonempty.ne_empty
  -- common points
  have common : ∀ t ∈ Icc 0 τ, ∀ u ∈ Icc 0 τ, Q t < Q u → ∃ r ∈ Ioc t u, ∃ ρ ∈ Ioc (Q t) (Q u), a.run r = b.run ρ := by
    intro t ht u hu h
    have htu : t < u := by
      by_contra hn
      exact absurd (hm hu ht (not_lt.1 hn)) h.not_ge
    rcases hu.2.lt_or_eq with h6 | rfl
    · have htI : t ∈ Ico 0 τ := ⟨ht.1, htu.trans h6⟩
      exact meet hx htu.le h.le (hna u h6) (hnb _ (h4 u ⟨hu.1, h6⟩)) (sv t htI) (sv u ⟨hu.1, h6⟩)
        fun e => h.ne ((inj t htI u ⟨hu.1, h6⟩).2 e)
    · exact ⟨u, ⟨htu, le_rfl⟩, Q u, ⟨h, le_rfl⟩, by rw [h3, ha, hb]⟩
  refine ⟨h0, h1, ha, ha', hb, hm, hc, ?_, fun t ht => ?_, fun t ht hfl => ?_, fun t ht u hu => ?_⟩
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨t, ht, rfl⟩
      exact ⟨hQ0 t ht, h3 ▸ hm ht hτ ht.2⟩
    · have := intermediate_value_Icc h0.le hc
      rwa [h2, h3] at this
  · rcases ht.2.lt_or_eq with h6 | rfl
    · exact sv t ⟨ht.1, h6⟩
    · rw [h3, e1, e2]
  · rcases ht.2.lt_or_eq with h6 | rfl
    swap
    · rw [h3, ha, hb]
    by_contra hne
    obtain ⟨N₁, N₂, o1, o2, m1, m2, hd⟩ := t2_separation hne
    obtain ⟨δ₁, hδ₁, k1⟩ := Metric.eventually_nhds_iff.1 ((N17_2Window.continuous_run a).continuousAt.eventually_mem (o1.mem_nhds m1))
    obtain ⟨δ₂, hδ₂, k2⟩ := Metric.eventually_nhds_iff.1 ((N17_2Window.continuous_run b).continuousAt.eventually_mem (o2.mem_nhds m2))
    obtain ⟨δ₃, hδ₃, k3⟩ := Metric.continuousWithinAt_iff.1 (hc t ht) δ₂ hδ₂
    have fin : ∀ r ρ, |r - t| < δ₁ → |ρ - Q t| < δ₂ → a.run r ≠ b.run ρ := fun r ρ hr hρ e =>
      disjoint_left.1 hd (k1 hr) (by rw [e]; exact k2 hρ)
    by_cases hR : ∀ u ∈ Ioc t τ, Q t < Q u
    · set u := min τ (t + min δ₁ δ₃ / 2) with hu
      have hδ : 0 < min δ₁ δ₃ := lt_min hδ₁ hδ₃
      have u1 : t < u := lt_min h6 (by linarith)
      have u2 : u ≤ t + min δ₁ δ₃ / 2 := min_le_right _ _
      have huI : u ∈ Icc 0 τ := ⟨ht.1.trans u1.le, min_le_left _ _⟩
      have l1 := min_le_left δ₁ δ₃
      have l2 := min_le_right δ₁ δ₃
      obtain ⟨r, hr, ρ, hρ, e⟩ := common t ht u huI (hR u ⟨u1, huI.2⟩)
      have k4 := k3 huI (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
      rw [Real.dist_eq, abs_lt] at k4
      exact fin r ρ (by rw [abs_lt]; constructor <;> linarith [hr.1, hr.2]) (by rw [abs_lt]; constructor <;> linarith [hρ.1, hρ.2]) e
    · push Not at hR
      obtain ⟨u, hu, hu'⟩ := hR
      have huI : u ∈ Icc 0 τ := ⟨ht.1.trans hu.1.le, hu.2⟩
      have hu'' : Q u = Q t := le_antisymm hu' (hm ht huI hu.1.le)
      have ht0 : 0 < t := by
        refine lt_of_le_of_ne ht.1 fun h => ?_
        subst h
        have := h5 u hu
        rw [hu'', h2] at this
        exact lt_irrefl _ this
      have hL : ∀ s ∈ Icc 0 τ, s < t → Q s < Q t := fun s hs hst =>
        lt_of_le_of_ne (hm hs ht hst.le) fun e => hfl s hs u huI hst hu.1 (e.trans hu''.symm)
      set s := max 0 (t - min δ₁ δ₃ / 2) with hs
      have hδ : 0 < min δ₁ δ₃ := lt_min hδ₁ hδ₃
      have u1 : s < t := max_lt ht0 (by linarith)
      have u2 : t - min δ₁ δ₃ / 2 ≤ s := le_max_right _ _
      have hsI : s ∈ Icc 0 τ := ⟨le_max_left _ _, u1.le.trans ht.2⟩
      have l1 := min_le_left δ₁ δ₃
      have l2 := min_le_right δ₁ δ₃
      obtain ⟨r, hr, ρ, hρ, e⟩ := common s hsI t ht (hL s hsI u1)
      have k4 := k3 hsI (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
      rw [Real.dist_eq, abs_lt] at k4
      exact fin r ρ (by rw [abs_lt]; constructor <;> linarith [hr.1, hr.2]) (by rw [abs_lt]; constructor <;> linarith [hρ.1, hρ.2]) e
  · rcases ht.2.lt_or_eq with h6 | rfl <;> rcases hu.2.lt_or_eq with h7 | rfl
    · exact inj t ⟨ht.1, h6⟩ u ⟨hu.1, h7⟩
    · rw [h3, e1]
      exact iff_of_false (h4 t ⟨ht.1, h6⟩).ne (ne t h6)
    · rw [h3, e1]
      exact iff_of_false (h4 u ⟨hu.1, h7⟩).ne' (ne u h7).symm
    · simp

end IGBlueprint.Lib.N36_2Fin
