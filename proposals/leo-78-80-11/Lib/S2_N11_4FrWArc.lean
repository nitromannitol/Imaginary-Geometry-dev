import IGBlueprint.Lib.S2_N11_4FrWCut

/-!
# Node 11.4: simple arcs in the plane

`splice`: a simple arc followed by a second one: up to the last meeting with the first, then the second.
`arc_open`: two points of an open connected set are the ends of a simple arc in the set.
`near_arc`: near the start of a simple arc `γ` the rest of the plane is connected in a slightly larger disc
(Janiszewski).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex

namespace IGBlueprint.Lib.N11_4FrW

/-- The first arc up to the last meeting, then the second. -/
theorem splice {α β : ℝ → ℂ} {s₁ : ℝ} (hα : ContinuousOn α (Icc 0 1)) (hαi : InjOn α (Icc 0 1)) (hs0 : 0 < s₁)
    (hs1 : s₁ ≤ 1) (hβ : ContinuousOn β (Icc s₁ 1)) (hβi : InjOn β (Icc s₁ 1)) (he : β s₁ = α 1)
    (h0 : ∀ u ∈ Icc s₁ 1, β u ≠ α 0) (h1 : β 1 ∉ α '' Icc 0 1) :
    ∃ (lam : ℝ → ℂ) (s₂ : ℝ), s₂ ∈ Ico s₁ 1 ∧ ContinuousOn lam (Icc 0 1) ∧ InjOn lam (Icc 0 1) ∧ lam 0 = α 0 ∧
      (∀ u ∈ Icc s₂ 1, lam u = β u) ∧ ∀ u ∈ Ioc 0 s₂, lam u ∈ α '' Ioc 0 1 := by
  have hA : IsCompact (α '' Icc 0 1) := isCompact_Icc.image_of_continuousOn hα
  have hT : IsCompact (Icc s₁ 1 ∩ β ⁻¹' (α '' Icc 0 1)) :=
    isCompact_Icc.of_isClosed_subset (hβ.preimage_isClosed_of_isClosed isClosed_Icc hA.isClosed) inter_subset_left
  obtain ⟨s₂, ⟨hs2, v, hv, hve⟩, hmax⟩ := hT.exists_isGreatest
    ⟨s₁, ⟨le_rfl, hs1⟩, 1, ⟨zero_le_one, le_rfl⟩, he.symm⟩
  have hs20 : 0 < s₂ := hs0.trans_le hs2.1
  have hs21 : s₂ < 1 := lt_of_le_of_ne hs2.2 fun e => h1 ⟨v, hv, by rw [hve, e]⟩
  have hv0 : 0 < v := lt_of_le_of_ne hv.1 fun e => h0 s₂ hs2 (by rw [← hve, ← e])
  have hoff : ∀ u ∈ Icc s₁ 1, s₂ < u → β u ∉ α '' Icc 0 1 := fun u hu h k => not_lt.2 (hmax ⟨hu, k⟩) h
  set lam : ℝ → ℂ := fun u => if u ≤ s₂ then α (u * (v / s₂)) else β u with hlam
  have l1 : ∀ u ∈ Icc 0 s₂, lam u = α (u * (v / s₂)) := fun u hu => ite_eq_left hu.2
  have e2 : lam s₂ = β s₂ := by
    rw [l1 s₂ ⟨hs20.le, le_rfl⟩, mul_div_cancel₀ _ hs20.ne', hve]
  have l2 : ∀ u ∈ Icc s₂ 1, lam u = β u := fun u hu => by
    rcases hu.1.eq_or_lt with rfl | h
    · exact e2
    · exact ite_eq_right (not_le.2 h)
  have m1 : ∀ u ∈ Icc 0 s₂, u * (v / s₂) ∈ Icc (0:ℝ) 1 := fun u hu => by
    refine ⟨mul_nonneg hu.1 (div_nonneg hv.1 hs20.le), ?_⟩
    rw [mul_div_assoc', div_le_one hs20]
    nlinarith [hu.1, hu.2, hv.1, hv.2]
  have i1 : InjOn lam (Icc 0 s₂) := fun x hx y hy e => by
    rw [l1 x hx, l1 y hy] at e
    exact mul_right_cancel₀ (div_pos hv0 hs20).ne' (hαi (m1 x hx) (m1 y hy) e)
  have mix : ∀ x ∈ Icc 0 s₂, ∀ y ∈ Icc (0:ℝ) 1, s₂ < y → lam x ≠ lam y := fun x hx y hy h e => by
    rw [l1 x hx, l2 y ⟨h.le, hy.2⟩] at e
    exact hoff y ⟨hs2.1.trans h.le, hy.2⟩ h (e ▸ mem_image_of_mem _ (m1 x hx))
  refine ⟨lam, s₂, ⟨hs2.1, hs21⟩, ?_, ?_, ?_, l2, ?_⟩
  · rw [← Icc_union_Icc_eq_Icc hs20.le hs21.le]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
    · exact (hα.comp (by fun_prop) m1).congr l1
    · exact (hβ.mono (Icc_subset_Icc_left hs2.1)).congr l2
  · intro x hx y hy e
    rcases le_or_gt x s₂ with h | h <;> rcases le_or_gt y s₂ with k | k
    · exact i1 ⟨hx.1, h⟩ ⟨hy.1, k⟩ e
    · exact (mix x ⟨hx.1, h⟩ y hy k e).elim
    · exact (mix y ⟨hy.1, k⟩ x hx h e.symm).elim
    · rw [l2 x ⟨h.le, hx.2⟩, l2 y ⟨k.le, hy.2⟩] at e
      exact hβi ⟨hs2.1.trans h.le, hx.2⟩ ⟨hs2.1.trans k.le, hy.2⟩ e
  · rw [l1 0 ⟨le_rfl, hs20.le⟩, zero_mul]
  · intro u hu
    rw [l1 u ⟨hu.1.le, hu.2⟩]
    exact ⟨_, ⟨mul_pos hu.1 (div_pos hv0 hs20), (m1 u ⟨hu.1.le, hu.2⟩).2⟩, rfl⟩

/-- The points `p`, `q` are the ends of a simple arc in `E`. -/
def Arc (E : Set ℂ) (p q : ℂ) : Prop := ∃ γ : ℝ → ℂ, ContinuousOn γ (Icc 0 1) ∧ InjOn γ (Icc 0 1) ∧ γ 0 = p ∧ γ 1 = q ∧
  MapsTo γ (Icc 0 1) E

theorem Arc.symm {E : Set ℂ} {p q : ℂ} (h : Arc E p q) : Arc E q p := by
  obtain ⟨γ, h1, h2, h3, h4, h5⟩ := h
  have m : ∀ u ∈ Icc (0:ℝ) 1, 1 - u ∈ Icc (0:ℝ) 1 := fun u hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩
  refine ⟨fun u => γ (1 - u), h1.comp (by fun_prop) m, fun x hx y hy e => ?_, ?_, ?_, fun u hu => h5 (m u hu)⟩
  · have := h2 (m x hx) (m y hy) e
    linarith
  · simpa using h4
  · simpa using h3

theorem Arc.trans {A B : Set ℂ} {p q r : ℂ} (h : Arc A p q) (k : Arc B q r) (hpr : p ≠ r) : Arc (A ∪ B) p r := by
  obtain ⟨α, a1, a2, a3, a4, a5⟩ := h
  obtain ⟨β, b1, b2, b3, b4, b5⟩ := k
  by_cases h1 : r ∈ α '' Icc 0 1
  · obtain ⟨v, hv, e⟩ := h1
    have hv0 : 0 < v := lt_of_le_of_ne hv.1 fun e' => hpr (by rw [← a3, ← e, ← e'])
    have m : ∀ u ∈ Icc (0:ℝ) 1, u * v ∈ Icc (0:ℝ) 1 := fun u hu => ⟨mul_nonneg hu.1 hv.1, mul_le_one₀ hu.2 hv.1 hv.2⟩
    exact ⟨fun u => α (u * v), a1.comp (by fun_prop) m,
      fun x hx y hy e' => mul_right_cancel₀ hv0.ne' (a2 (m x hx) (m y hy) e'), by simpa using a3, by simpa using e,
      fun u hu => Or.inl (a5 (m u hu))⟩
  by_cases h2 : p ∈ β '' Icc 0 1
  · obtain ⟨v, hv, e⟩ := h2
    have hv1 : 0 < 1 - v := sub_pos.2 (lt_of_le_of_ne hv.2 fun e' => hpr (by rw [← b4, ← e, e']))
    have m : ∀ u ∈ Icc (0:ℝ) 1, v + u * (1 - v) ∈ Icc (0:ℝ) 1 := fun u hu =>
      ⟨by nlinarith [hu.1, hv.1], by nlinarith [hu.2]⟩
    exact ⟨fun u => β (v + u * (1 - v)), b1.comp (by fun_prop) m,
      fun x hx y hy e' => mul_right_cancel₀ hv1.ne' (add_left_cancel (b2 (m x hx) (m y hy) e')), by simpa using e,
      by simpa using b4, fun u hu => Or.inr (b5 (m u hu))⟩
  have m : ∀ u ∈ Icc (1 / 2 : ℝ) 1, 2 * u - 1 ∈ Icc (0:ℝ) 1 := fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
  obtain ⟨lam, s₂, hs, c1, c2, c3, c4, c5⟩ := splice (α := α) (β := fun u => β (2 * u - 1)) (s₁ := 1 / 2) a1 a2
    (by norm_num) (by norm_num) (b1.comp (by fun_prop) m) (fun x hx y hy e => by
      have := b2 (m x hx) (m y hy) e
      linarith) (by norm_num [b3, a4]) (fun u hu e => h2 ⟨_, m u hu, by rw [← a3, ← e]⟩) (by
      norm_num [b4]
      intro x hx hx' e
      exact h1 ⟨x, ⟨hx, hx'⟩, e⟩)
  refine ⟨lam, c1, c2, c3.trans a3, ?_, fun u hu => ?_⟩
  · rw [c4 1 ⟨hs.2.le, le_rfl⟩]
    norm_num [b4]
  · rcases le_or_gt u s₂ with h | h
    · rcases hu.1.eq_or_lt with rfl | h0
      · exact Or.inl (c3 ▸ a5 ⟨le_rfl, zero_le_one⟩)
      · obtain ⟨v, hv, e⟩ := c5 u ⟨h0, h⟩
        exact Or.inl (e ▸ a5 (Ioc_subset_Icc_self hv))
    · rw [c4 u ⟨h.le, hu.2⟩]
      exact Or.inr (b5 (m u ⟨hs.1.trans h.le, hu.2⟩))

/-- Two points of an open connected set are the ends of a simple arc in it. -/
theorem arc_open {E : Set ℂ} (hE : IsOpen E) (hc : IsPreconnected E) {p q : ℂ} (hp : p ∈ E) (hq : q ∈ E) (hpq : p ≠ q) :
    Arc E p q := by
  have h := hc.induction₂ (fun x y => x = y ∨ Arc E x y) (fun x hx => ?_) (fun x y z _ _ _ h1 h2 => ?_)
    (fun x y _ _ h => h.imp Eq.symm Arc.symm) hp hq
  · exact h.resolve_left hpq
  · obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hE x hx
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hε)] with y hy
    by_cases e : x = y
    · exact Or.inl e
    refine Or.inr ⟨fun u => AffineMap.lineMap x y u, (AffineMap.lineMap_continuous).continuousOn, fun a _ b _ h => ?_, by simp, by simp,
      fun u hu => hb ((convex_ball x ε).segment_subset (mem_ball_self hε) hy ?_)⟩
    · exact AffineMap.lineMap_injective ℝ e h
    · rw [segment_eq_image_lineMap]
      exact mem_image_of_mem _ hu
  · by_cases e : x = z
    · exact Or.inl e
    rcases h1 with rfl | h1
    · exact h2
    rcases h2 with rfl | h2
    · exact Or.inr h1
    · exact Or.inr (by simpa using h1.trans h2 e)

open QuantumZipper.CA.Topo in
/-- **Near the start of a simple arc.** Up to the time `s` the arc is in the disc of radius `κ`, after it outside the
disc of radius `κ₁`. Then two points of the small disc off the arc are joined off the arc in the large one. -/
theorem near_arc {γ : ℝ → ℂ} (hγ : ContinuousOn γ (Icc 0 1)) (hi : InjOn γ (Icc 0 1)) {c : ℂ} {κ₁ κ s : ℝ}
    (hs : s ∈ Icc (0:ℝ) 1) (hκ : κ₁ ≤ κ) (h1 : ∀ u ∈ Icc 0 s, ‖γ u - c‖ < κ) (h2 : ∀ u ∈ Icc s 1, κ₁ ≤ ‖γ u - c‖)
    {p q : ℂ} (hp : p ∈ ball c κ₁) (hq : q ∈ ball c κ₁) (hpγ : p ∉ γ '' Icc 0 1) (hqγ : q ∉ γ '' Icc 0 1) :
    ∃ E : Set ℂ, IsOpen E ∧ IsPreconnected E ∧ p ∈ E ∧ q ∈ E ∧ E ⊆ ball c κ ∧ Disjoint E (γ '' Icc 0 1) := by
  set A := γ '' Icc 0 s with hA
  set B := γ '' Icc s 1 ∪ sphere c κ with hB
  have hAc : IsCompact A := isCompact_Icc.image_of_continuousOn (hγ.mono (Icc_subset_Icc_right hs.2))
  have hBc : IsCompact B :=
    (isCompact_Icc.image_of_continuousOn (hγ.mono (Icc_subset_Icc_left hs.1))).union (isCompact_sphere c κ)
  have hAB : A ∪ B = γ '' Icc 0 1 ∪ sphere c κ := by
    rw [hA, hB, ← union_assoc, ← image_union, Icc_union_Icc_eq_Icc hs.1 hs.2]
  have hI : A ∩ B = {γ s} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨⟨s, ⟨hs.1, le_rfl⟩, rfl⟩, Or.inl ⟨s, ⟨le_rfl, hs.2⟩, rfl⟩⟩)
    rintro _ ⟨⟨u, hu, rfl⟩, ⟨w, hw, e⟩ | hsp⟩
    · have := hi ⟨hs.1.trans hw.1, hw.2⟩ ⟨hu.1, hu.2.trans hs.2⟩ e
      have e3 : u = s := le_antisymm hu.2 (this ▸ hw.1)
      rw [e3]; rfl
    · rw [mem_sphere, dist_eq_norm] at hsp
      exact absurd hsp (h1 u hu).ne
  have hnot : ∀ x ∈ ball c κ₁, x ∉ γ '' Icc 0 1 → x ∉ A ∪ B := fun x hx hxγ h => by
    rw [hAB] at h
    rcases h with h | h
    · exact hxγ h
    · rw [mem_ball] at hx
      rw [mem_sphere] at h
      linarith
  have hpn := hnot p hp hpγ
  have hqn := hnot q hq hqγ
  have cA : q ∈ connectedComponentIn Aᶜ p := by
    refine not_separates_of_hasLogOn hAc (fun h => hpn (Or.inl h)) (fun h => hqn (Or.inl h)) ?_
    have m : ∀ u ∈ Icc (0:ℝ) 1, u * s ∈ Icc 0 s := fun u hu =>
      ⟨mul_nonneg hu.1 hs.1, mul_le_of_le_one_left hs.1 hu.2⟩
    rcases hs.1.eq_or_lt with h0 | h0
    · -- one point
      have e : A = {γ 0} := by rw [hA, ← h0, Icc_self, image_singleton]
      rw [e]
      have hq0 : γ 0 - q ≠ 0 := sub_ne_zero.2 fun h => hqγ ⟨0, ⟨le_rfl, zero_le_one⟩, h⟩
      have hp0 : γ 0 - p ≠ 0 := sub_ne_zero.2 fun h => hpγ ⟨0, ⟨le_rfl, zero_le_one⟩, h⟩
      refine ⟨fun _ => Complex.log ((γ 0 - p) / (γ 0 - q)), continuousOn_const, ?_⟩
      rintro z rfl
      exact Complex.exp_log (div_ne_zero hp0 hq0)
    · have e : A = (fun u => γ (u * s)) '' Icc 0 1 := by
        rw [hA]
        refine Subset.antisymm ?_ ?_
        · rintro _ ⟨u, hu, rfl⟩
          exact ⟨u / s, ⟨div_nonneg hu.1 h0.le, (div_le_one h0).2 hu.2⟩, by simp only [div_mul_cancel₀ _ h0.ne']⟩
        · rintro _ ⟨u, hu, rfl⟩
          exact ⟨_, m u hu, rfl⟩
      have hz : ∀ z ∈ A, z - p ≠ 0 ∧ z - q ≠ 0 := fun z hz =>
        ⟨sub_ne_zero.2 fun h => hpn (Or.inl (h ▸ hz)), sub_ne_zero.2 fun h => hqn (Or.inl (h ▸ hz))⟩
      rw [e] at hz ⊢
      refine hasLogOn_of_arc (hγ.comp (by fun_prop) fun u hu => ⟨(m u hu).1, (m u hu).2.trans hs.2⟩)
        (fun x hx y hy h => ?_) ?_ fun z h => div_ne_zero (hz z h).1 (hz z h).2
      · exact mul_right_cancel₀ h0.ne' (hi ⟨(m x hx).1, (m x hx).2.trans hs.2⟩ ⟨(m y hy).1, (m y hy).2.trans hs.2⟩ h)
      · exact ContinuousOn.div (by fun_prop) (by fun_prop) fun z h => (hz z h).2
  have cB : q ∈ connectedComponentIn Bᶜ p := by
    refine (convex_ball c κ₁).isPreconnected.subset_connectedComponentIn hp ?_ hq
    rintro x hx (⟨u, hu, rfl⟩ | h)
    · rw [mem_ball, dist_eq_norm] at hx
      exact absurd (h2 u hu) (not_le.2 hx)
    · rw [mem_ball] at hx
      rw [mem_sphere] at h
      linarith
  have key := janiszewski hAc hBc (hI ▸ isPreconnected_singleton) hpn hqn cA cB
  set E := connectedComponentIn (A ∪ B)ᶜ p with hE
  have hEs : E ⊆ (A ∪ B)ᶜ := connectedComponentIn_subset _ _
  have hEp : IsPreconnected E := isPreconnected_connectedComponentIn
  have hpE : p ∈ E := mem_connectedComponentIn hpn
  refine ⟨E, (hAc.union hBc).isClosed.isOpen_compl.connectedComponentIn, hEp, hpE, key, ?_, ?_⟩
  · -- it does not cross the sphere
    intro x hx
    by_contra h
    rw [mem_ball, not_lt] at h
    obtain ⟨y, hy, hyd⟩ := hEp.intermediate_value hpE hx (f := fun z => dist z c) (by fun_prop)
      ⟨((mem_ball.1 hp).le.trans hκ), h⟩
    exact hEs hy (Or.inr (Or.inr hyd))
  · refine disjoint_left.2 fun x hx h => hEs hx ?_
    rw [hAB]
    exact Or.inl h

end IGBlueprint.Lib.N11_4FrW
