import IGBlueprint.Lib.N34_4TwoWalls

/-! Node 77.4, the deformation: gluing crosscuts of the cells of an arc into one arc. The arc `f` meets
the closed set `K` at its pins. Each excursion of `f` off `K` is replaced by an arc with the same
endpoints whose interior lies in a set given to that excursion. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N77_4

/-- `(a, b)` is an excursion of `f` off `K` inside `[s₀, s₁]`. -/
def PinExc (K : Set ℂ) (f : ℝ → ℂ) (s₀ s₁ a b : ℝ) : Prop :=
  s₀ ≤ a ∧ a < b ∧ b ≤ s₁ ∧ f a ∈ K ∧ f b ∈ K ∧ ∀ r ∈ Ioo a b, f r ∉ K

variable {K : Set ℂ} {f : ℝ → ℂ} {s₀ s₁ : ℝ}

theorem exists_pinExc (hK : IsClosed K) (hf : ContinuousOn f (Icc s₀ s₁)) (h0 : f s₀ ∈ K)
    (h1 : f s₁ ∈ K) {u : ℝ} (hu : u ∈ Icc s₀ s₁) (huK : f u ∉ K) :
    ∃ a b, PinExc K f s₀ s₁ a b ∧ u ∈ Ioo a b := by
  have hcl : ∀ c d : ℝ, Icc c d ⊆ Icc s₀ s₁ → IsClosed (Icc c d ∩ f ⁻¹' K) := fun c d h =>
    (hf.mono h).preimage_isClosed_of_isClosed isClosed_Icc hK
  have hL := hcl s₀ u (Icc_subset_Icc le_rfl hu.2)
  have hR := hcl u s₁ (Icc_subset_Icc hu.1 le_rfl)
  have bL : BddAbove (Icc s₀ u ∩ f ⁻¹' K) := ⟨u, fun t ht => ht.1.2⟩
  have bR : BddBelow (Icc u s₁ ∩ f ⁻¹' K) := ⟨u, fun t ht => ht.1.1⟩
  have ha := hL.csSup_mem ⟨s₀, ⟨le_rfl, hu.1⟩, h0⟩ bL
  have hb := hR.csInf_mem ⟨s₁, ⟨hu.2, le_rfl⟩, h1⟩ bR
  set a := sSup (Icc s₀ u ∩ f ⁻¹' K) with haa
  set b := sInf (Icc u s₁ ∩ f ⁻¹' K) with hbb
  have hau : a < u := lt_of_le_of_ne ha.1.2 fun h => huK (h ▸ ha.2)
  have hub : u < b := lt_of_le_of_ne hb.1.1 fun h => huK (h ▸ hb.2)
  refine ⟨a, b, ⟨ha.1.1, hau.trans hub, hb.1.2, ha.2, hb.2, fun r hr hrK => ?_⟩, hau, hub⟩
  rcases le_total r u with h | h
  · exact (le_csSup bL ⟨⟨ha.1.1.trans hr.1.le, h⟩, hrK⟩).not_gt (haa ▸ hr.1)
  · exact (csInf_le bR ⟨⟨h, hr.2.le.trans hb.1.2⟩, hrK⟩).not_gt (hbb ▸ hr.2)

theorem pinExc_unique {a b a' b' u : ℝ} (h : PinExc K f s₀ s₁ a b) (h' : PinExc K f s₀ s₁ a' b')
    (hu : u ∈ Ioo a b) (hu' : u ∈ Ioo a' b') : a = a' ∧ b = b' := by
  obtain ⟨-, -, -, ha, hb, hm⟩ := h
  obtain ⟨-, -, -, ha', hb', hm'⟩ := h'
  refine ⟨le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · exact not_lt.1 fun c => hm' a ⟨c, hu.1.trans hu'.2⟩ ha
  · exact not_lt.1 fun c => hm a' ⟨c, hu'.1.trans hu.2⟩ ha'
  · exact not_lt.1 fun c => hm b' ⟨hu.1.trans hu'.2, c⟩ hb'
  · exact not_lt.1 fun c => hm' b ⟨hu'.1.trans hu.2, c⟩ hb

theorem exists_glue (hK : IsClosed K) (hf : ContinuousOn f (Icc s₀ s₁))
    (hinj : InjOn f (Icc s₀ s₁)) (h0 : f s₀ ∈ K) (h1 : f s₁ ∈ K) (D : ℝ → ℝ → Set ℂ)
    (hw : ∀ a b, PinExc K f s₀ s₁ a b → ∃ w : ℝ → ℂ, ContinuousOn w (Icc 0 1) ∧
      InjOn w (Icc 0 1) ∧ w 0 = f a ∧ w 1 = f b ∧ MapsTo w (Ioo 0 1) (D a b))
    (hDK : ∀ a b, PinExc K f s₀ s₁ a b → Disjoint (D a b) K)
    (hDD : ∀ a b a' b', PinExc K f s₀ s₁ a b → PinExc K f s₀ s₁ a' b' → a ≠ a' →
      Disjoint (D a b) (D a' b'))
    (hsmall : ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ a b, PinExc K f s₀ s₁ a b → b - a < δ →
      ∀ z ∈ D a b, dist z (f a) < ε) :
    ∃ σ : ℝ → ℂ, ContinuousOn σ (Icc s₀ s₁) ∧ InjOn σ (Icc s₀ s₁) ∧
      (∀ u ∈ Icc s₀ s₁, f u ∈ K → σ u = f u) ∧
      (∀ u ∈ Icc s₀ s₁, f u ∉ K → ∃ a b, PinExc K f s₀ s₁ a b ∧ u ∈ Ioo a b ∧ σ u ∈ D a b) := by
  classical
  choose! W hWc hWi hW0 hW1 hWm using
    fun (p : ℝ × ℝ) (hp : PinExc K f s₀ s₁ p.1 p.2) => hw p.1 p.2 hp
  have hex : ∀ u, ∃ p : ℝ × ℝ, u ∈ Icc s₀ s₁ → f u ∉ K →
      PinExc K f s₀ s₁ p.1 p.2 ∧ u ∈ Ioo p.1 p.2 := by
    intro u
    by_cases h : u ∈ Icc s₀ s₁ ∧ f u ∉ K
    · obtain ⟨a, b, he, hm⟩ := exists_pinExc hK hf h0 h1 h.1 h.2
      exact ⟨(a, b), fun _ _ => ⟨he, hm⟩⟩
    · exact ⟨0, fun h1 h2 => (h ⟨h1, h2⟩).elim⟩
  choose P hP using hex
  set σ : ℝ → ℂ := fun u => if f u ∈ K then f u else
    W (P u) ((u - (P u).1) / ((P u).2 - (P u).1)) with hσ
  have hpin : ∀ u, f u ∈ K → σ u = f u := fun u h => if_pos h
  have haff : ∀ a b u : ℝ, a < b → u ∈ Ioo a b → (u - a) / (b - a) ∈ Ioo (0 : ℝ) 1 :=
    fun a b u hab hu => ⟨div_pos (by linarith [hu.1]) (by linarith),
      (div_lt_one (by linarith)).2 (by linarith [hu.2])⟩
  have hoff : ∀ a b, PinExc K f s₀ s₁ a b → ∀ u ∈ Ioo a b,
      σ u = W (a, b) ((u - a) / (b - a)) := by
    intro a b he u hu
    have huI : u ∈ Icc s₀ s₁ := ⟨he.1.trans hu.1.le, hu.2.le.trans he.2.2.1⟩
    have huK : f u ∉ K := he.2.2.2.2.2 u hu
    obtain ⟨he', hu'⟩ := hP u huI huK
    obtain ⟨e1, e2⟩ := pinExc_unique he' he hu' hu
    have : P u = (a, b) := Prod.ext e1 e2
    simp only [hσ, if_neg huK, this]
  have hclosed : ∀ a b, PinExc K f s₀ s₁ a b → ∀ u ∈ Icc a b,
      σ u = W (a, b) ((u - a) / (b - a)) := by
    intro a b he u hu
    rcases hu.1.eq_or_lt with h | h
    · rw [← h, hpin a he.2.2.2.1, sub_self, zero_div, hW0 (a, b) he]
    rcases hu.2.eq_or_lt with h' | h'
    · rw [h', hpin b he.2.2.2.2.1, div_self (by linarith [he.2.1]), hW1 (a, b) he]
    exact hoff a b he u ⟨h, h'⟩
  have hseg : ∀ a b, PinExc K f s₀ s₁ a b → ContinuousOn σ (Icc a b) := by
    intro a b he
    refine ContinuousOn.congr ?_ (hclosed a b he)
    refine (hWc (a, b) he).comp ((continuous_id.sub continuous_const).div_const _).continuousOn ?_
    intro u hu
    have : (0 : ℝ) < b - a := by linarith [he.2.1]
    exact ⟨div_nonneg (by simpa using hu.1) this.le,
      (div_le_one this).2 (sub_le_sub_right hu.2 _)⟩
  have hoffD : ∀ u ∈ Icc s₀ s₁, f u ∉ K →
      ∃ a b, PinExc K f s₀ s₁ a b ∧ u ∈ Ioo a b ∧ σ u ∈ D a b := by
    intro u hu huK
    obtain ⟨he, hm⟩ := hP u hu huK
    refine ⟨_, _, he, hm, ?_⟩
    rw [hoff _ _ he u hm]
    exact hWm _ he (haff _ _ u he.2.1 hm)
  -- near a pin, away from an excursion that begins or ends there
  have hnear : ∀ u ∈ Icc s₀ s₁, f u ∈ K → ∀ ε > (0 : ℝ), ∃ η > (0 : ℝ), ∀ t ∈ Icc s₀ s₁,
      dist t u < η → (∃ k ∈ Icc s₀ s₁, f k ∈ K ∧ dist k u < η ∧ (u < t ∧ t ≤ k ∨ k ≤ t ∧ t < u)) →
      dist (σ t) (f u) < ε := by
    intro u hu huK ε hε
    obtain ⟨δ₁, hδ₁, H1⟩ := hsmall (ε / 2) (by positivity)
    obtain ⟨δ₂, hδ₂, H2⟩ := Metric.continuousWithinAt_iff.1 (hf u hu) (ε / 2) (by positivity)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht htu ⟨k, hk, hkK, hku, hside⟩ => ?_⟩
    have h2 : ∀ x ∈ Icc s₀ s₁, dist x u < min δ₁ δ₂ → dist (f x) (f u) < ε / 2 :=
      fun x hx h => H2 hx (h.trans_le (min_le_right _ _))
    by_cases htK : f t ∈ K
    · rw [hpin t htK]
      exact (h2 t ht htu).trans (by linarith)
    obtain ⟨a, b, he, hm, hD⟩ := hoffD t ht htK
    have hku' := (abs_lt.1 (show |k - u| < min δ₁ δ₂ from hku))
    have key : b - a < δ₁ ∧ dist a u < min δ₁ δ₂ := by
      have hmin := min_le_left δ₁ δ₂
      rcases hside with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · have hbk : b ≤ k := not_lt.1 fun c =>
          he.2.2.2.2.2 k ⟨hm.1.trans_le h2', c⟩ hkK
        have hua : u ≤ a := not_lt.1 fun c => he.2.2.2.2.2 u ⟨c, h1'.trans hm.2⟩ huK
        refine ⟨by linarith [hku'.2], ?_⟩
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [hm.1, hm.2, hku'.2, lt_min hδ₁ hδ₂, he.2.1]
      · have hka : k ≤ a := not_lt.1 fun c =>
          he.2.2.2.2.2 k ⟨c, h1'.trans_lt hm.2⟩ hkK
        have hbu : b ≤ u := not_lt.1 fun c => he.2.2.2.2.2 u ⟨hm.1.trans h2', c⟩ huK
        refine ⟨by linarith [hku'.1], ?_⟩
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [hm.1, hm.2, hku'.1, lt_min hδ₁ hδ₂, he.2.1]
    have haI : a ∈ Icc s₀ s₁ := ⟨he.1, he.2.1.le.trans he.2.2.1⟩
    calc dist (σ t) (f u) ≤ dist (σ t) (f a) + dist (f a) (f u) := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add (H1 a b he key.1 _ hD) (h2 a haI key.2)
      _ = ε := by ring
  have hcont : ContinuousOn σ (Icc s₀ s₁) := by
    intro u hu
    by_cases huK : f u ∈ K
    swap
    · obtain ⟨a, b, he, hm, -⟩ := hoffD u hu huK
      exact ((hseg a b he).continuousAt (Icc_mem_nhds hm.1 hm.2)).continuousWithinAt
    have hR : ContinuousWithinAt σ (Icc u s₁) u := by
      by_cases hE : ∃ b, PinExc K f s₀ s₁ u b
      · obtain ⟨b, he⟩ := hE
        refine (hseg u b he u ⟨le_rfl, he.2.1.le⟩).mono_of_mem_nhdsWithin ?_
        exact mem_of_superset (inter_mem_nhdsWithin _ (Iio_mem_nhds he.2.1))
          fun t ht => ⟨ht.1.1, le_of_lt ht.2⟩
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      obtain ⟨η, hη, H⟩ := hnear u hu huK ε hε
      rcases hu.2.eq_or_lt with h | h
      · refine ⟨1, one_pos, fun t ht _ => ?_⟩
        rw [le_antisymm (h ▸ ht.2 : t ≤ u) ht.1, dist_self]
        exact hε
      have : ∃ k ∈ Ioo u (min (u + η) s₁), f k ∈ K := by
        by_contra hc
        push Not at hc
        have hm : u < min (u + η) s₁ := lt_min (by linarith) h
        set x := (u + min (u + η) s₁) / 2 with hx
        have hxI : x ∈ Ioo u (min (u + η) s₁) := ⟨by linarith, by linarith⟩
        have hxS : x ∈ Icc s₀ s₁ :=
          ⟨hu.1.trans hxI.1.le, hxI.2.le.trans (min_le_right _ _)⟩
        obtain ⟨a, b, he, hm', -⟩ := hoffD x hxS (hc x hxI)
        have hau : a = u := by
          refine le_antisymm (not_lt.1 fun c => hc a ⟨c, hm'.1.trans hxI.2⟩ he.2.2.2.1) ?_
          exact not_lt.1 fun c => he.2.2.2.2.2 u ⟨c, hxI.1.trans hm'.2⟩ huK
        exact hE ⟨b, hau ▸ he⟩
      obtain ⟨k, hk, hkK⟩ := this
      have hkS : k ∈ Icc s₀ s₁ := ⟨hu.1.trans hk.1.le, hk.2.le.trans (min_le_right _ _)⟩
      have hkη : k < u + η := hk.2.trans_le (min_le_left _ _)
      refine ⟨k - u, by linarith [hk.1], fun t ht htu => ?_⟩
      rcases ht.1.eq_or_lt with h' | h'
      · rw [← h', hpin u huK, dist_self]
        exact hε
      have htk : t ≤ k := by
        have := (abs_lt.1 (show |t - u| < k - u from htu)).2
        linarith
      rw [hpin u huK]
      refine H t ⟨hu.1.trans ht.1, ht.2⟩ (htu.trans (by linarith)) ⟨k, hkS, hkK, ?_, Or.inl ⟨h', htk⟩⟩
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hk.1]
    have hL : ContinuousWithinAt σ (Icc s₀ u) u := by
      by_cases hE : ∃ a, PinExc K f s₀ s₁ a u
      · obtain ⟨a, he⟩ := hE
        refine (hseg a u he u ⟨he.2.1.le, le_rfl⟩).mono_of_mem_nhdsWithin ?_
        exact mem_of_superset (inter_mem_nhdsWithin _ (Ioi_mem_nhds he.2.1))
          fun t ht => ⟨le_of_lt ht.2, ht.1.2⟩
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      obtain ⟨η, hη, H⟩ := hnear u hu huK ε hε
      rcases hu.1.eq_or_lt with h | h
      · refine ⟨1, one_pos, fun t ht _ => ?_⟩
        rw [le_antisymm ht.2 (h ▸ ht.1 : u ≤ t), dist_self]
        exact hε
      have : ∃ k ∈ Ioo (max (u - η) s₀) u, f k ∈ K := by
        by_contra hc
        push Not at hc
        have hm : max (u - η) s₀ < u := max_lt (by linarith) h
        set x := (u + max (u - η) s₀) / 2 with hx
        have hxI : x ∈ Ioo (max (u - η) s₀) u := ⟨by linarith, by linarith⟩
        have hxS : x ∈ Icc s₀ s₁ :=
          ⟨(le_max_right _ _).trans hxI.1.le, hxI.2.le.trans hu.2⟩
        obtain ⟨a, b, he, hm', -⟩ := hoffD x hxS (hc x hxI)
        have hbu : b = u := by
          refine le_antisymm (not_lt.1 fun c => he.2.2.2.2.2 u ⟨hm'.1.trans hxI.2, c⟩ huK) ?_
          exact not_lt.1 fun c => hc b ⟨hxI.1.trans hm'.2, c⟩ he.2.2.2.2.1
        exact hE ⟨a, hbu ▸ he⟩
      obtain ⟨k, hk, hkK⟩ := this
      have hkS : k ∈ Icc s₀ s₁ := ⟨(le_max_right _ _).trans hk.1.le, hk.2.le.trans hu.2⟩
      have hkη : u - η < k := (le_max_left _ _).trans_lt hk.1
      refine ⟨u - k, by linarith [hk.2], fun t ht htu => ?_⟩
      rcases ht.2.eq_or_lt with h' | h'
      · rw [h', hpin u huK, dist_self]
        exact hε
      have htk : k ≤ t := by
        have := (abs_lt.1 (show |t - u| < u - k from htu)).1
        linarith
      rw [hpin u huK]
      refine H t ⟨ht.1, ht.2.trans hu.2⟩ (htu.trans (by linarith)) ⟨k, hkS, hkK, ?_, Or.inr ⟨htk, h'⟩⟩
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hk.2]
    rw [← Icc_union_Icc_eq_Icc hu.1 hu.2]
    exact hL.union hR
  refine ⟨σ, hcont, ?_, fun u _ h => hpin u h, hoffD⟩
  intro t ht t' ht' htt
  by_cases htK : f t ∈ K <;> by_cases htK' : f t' ∈ K
  · rw [hpin t htK, hpin t' htK'] at htt
    exact hinj ht ht' htt
  · obtain ⟨a, b, he, -, hD⟩ := hoffD t' ht' htK'
    rw [← htt, hpin t htK] at hD
    exact ((hDK a b he).le_bot ⟨hD, htK⟩).elim
  · obtain ⟨a, b, he, -, hD⟩ := hoffD t ht htK
    rw [htt, hpin t' htK'] at hD
    exact ((hDK a b he).le_bot ⟨hD, htK'⟩).elim
  obtain ⟨a, b, he, hm, hD⟩ := hoffD t ht htK
  obtain ⟨a', b', he', hm', hD'⟩ := hoffD t' ht' htK'
  by_cases haa : a = a'
  swap
  · exact ((hDD a b a' b' he he' haa).le_bot ⟨hD, htt ▸ hD'⟩).elim
  have hbb : b = b' := by
    subst haa
    have hx : (a + min b b') / 2 ∈ Ioo a b ∧ (a + min b b') / 2 ∈ Ioo a b' := by
      have := lt_min he.2.1 he'.2.1
      constructor <;> constructor <;> linarith [min_le_left b b', min_le_right b b']
    exact (pinExc_unique he he' hx.1 hx.2).2
  subst haa hbb
  rw [hoff a b he t hm, hoff a b he t' hm'] at htt
  have := hWi (a, b) he (Ioo_subset_Icc_self (haff a b t he.2.1 hm))
    (Ioo_subset_Icc_self (haff a b t' he.2.1 hm')) htt
  have hba : (b - a) ≠ 0 := by linarith [he.2.1]
  field_simp at this
  linarith

end IGBlueprint.Lib.N77_4
