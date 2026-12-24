import IGBlueprint.Lib.N46_3FinRdXTwo

/-!
# Node 46.3, `ReadStep`: a line which runs along two arms

A simple path `E` on an interval has its values on two paths `a`, `b` which fill a line and start together at the point `E w`. **`two_arcs`**: then `E` runs
back along one of them before `w` and forth along the other one after `w`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N46_3Fin.RdX

variable {F : Set ℂ} {a b E : ℝ → ℂ} {x₀ x₁ w : ℝ}

/-- The clock of a part of the path on one arm, before the common point. -/
structure Bck (a E : ℝ → ℂ) (x₀ w : ℝ) (ρ : ℝ → ℝ) : Prop where
  cont : ContinuousOn ρ (Ioo x₀ w)
  anti : StrictAntiOn ρ (Ioo x₀ w)
  pos : ∀ x ∈ Ioo x₀ w, 0 < ρ x
  eq : ∀ x ∈ Ioo x₀ w, a (ρ x) = E x
  low : ∀ ε > 0, ∃ x ∈ Ioo x₀ w, ρ x < ε

structure Fth (a E : ℝ → ℂ) (w x₁ : ℝ) (ρ : ℝ → ℝ) : Prop where
  cont : ContinuousOn ρ (Ioo w x₁)
  mono : StrictMonoOn ρ (Ioo w x₁)
  pos : ∀ x ∈ Ioo w x₁, 0 < ρ x
  eq : ∀ x ∈ Ioo w x₁, a (ρ x) = E x
  low : ∀ ε > 0, ∃ x ∈ Ioo w x₁, ρ x < ε

theorem bck_of (P : Fill F a b) (ha : Continuous a) (hr : Tendsto (Complex.re ∘ a) atTop atTop) (hlt : x₀ < w) (hE : ContinuousOn E (Ioc x₀ w))
    (hi : InjOn E (Ioo x₀ w)) (hF : ∀ x ∈ Ioo x₀ w, E x ∈ F) (h0 : a 0 = E w) (hm : ∀ x ∈ Ioo x₀ w, E x ∈ a '' Ioi 0) : ∃ ρ, Bck a E x₀ w ρ := by
  have h1 : ∀ x, ∃ y, x ∈ Ioo x₀ w → 0 < y ∧ a y = E x := fun x => by
    by_cases hx : x ∈ Ioo x₀ w
    · obtain ⟨y, hy, e⟩ := hm x hx; exact ⟨y, fun _ => ⟨hy, e⟩⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose ρ hρ using h1
  have hc : ContinuousOn ρ (Ioo x₀ w) := by
    intro x hx
    obtain ⟨p1, e1⟩ := hρ x hx
    refine Metric.continuousWithinAt_iff'.2 fun ε hε => ?_
    have h2 := P.near (ρ x) p1 (min ε (ρ x)) (lt_min hε p1)
    rw [e1] at h2
    have h3 := (hE.mono Ioo_subset_Ioc_self x hx).eventually h2
    filter_upwards [h3, self_mem_nhdsWithin] with y hy hyI
    obtain ⟨r, hr, e⟩ := hy (hF y hyI)
    have h4 : r = ρ y := P.inj (show (0:ℝ) ≤ r by linarith [hr.1, min_le_right ε (ρ x)]) (hρ y hyI).1.le (e.trans (hρ y hyI).2.symm)
    rw [Real.dist_eq, abs_lt, ← h4]
    constructor <;> linarith [hr.1, hr.2, min_le_left ε (ρ x)]
  have hinj : InjOn ρ (Ioo x₀ w) := fun x hx y hy e => hi hx hy (by rw [← (hρ x hx).2, ← (hρ y hy).2, e])
  have hlim : Tendsto E (𝓝[Ioo x₀ w] w) (𝓝 (a 0)) := by
    rw [h0]; exact (hE w ⟨hlt, le_rfl⟩).mono Ioo_subset_Ioc_self
  have hne : (𝓝[Ioo x₀ w] w).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hlt.ne]; exact ⟨hlt.le, le_rfl⟩
  -- a bound of the clock near `w`
  have hbd : ∃ C, ∀ᶠ x in 𝓝[Ioo x₀ w] w, ρ x ≤ C := by
    obtain ⟨C, hC⟩ := eventually_atTop.1 (hr.eventually_gt_atTop ((a 0).re + 1))
    refine ⟨C, ?_⟩
    have h2 : ∀ᶠ x in 𝓝[Ioo x₀ w] w, (E x).re < (a 0).re + 1 :=
      ((Complex.continuous_re.tendsto _).comp hlim).eventually (gt_mem_nhds (by linarith))
    filter_upwards [h2, self_mem_nhdsWithin] with x hx hxI
    by_contra h
    have := hC (ρ x) (not_le.1 h).le
    simp only [Function.comp, (hρ x hxI).2] at this
    linarith
  -- the clock goes to zero
  have hz : Tendsto ρ (𝓝[Ioo x₀ w] w) (𝓝 0) := by
    obtain ⟨C, hC⟩ := hbd
    refine tendsto_of_subseq_tendsto fun q hq => ?_
    have h2 : ∀ᶠ n in atTop, ρ (q n) ∈ Icc 0 C := by
      filter_upwards [hq.eventually hC, hq.eventually self_mem_nhdsWithin] with n h3 h4 using ⟨(hρ _ h4).1.le, h3⟩
    obtain ⟨y, hy, φ, hφ, h3⟩ := isCompact_Icc.tendsto_subseq' h2.frequently
    refine ⟨φ, ?_⟩
    have h4 : Tendsto (fun n => a (ρ (q (φ n)))) atTop (𝓝 (a y)) := (ha.tendsto y).comp h3
    have h5 : Tendsto (fun n => a (ρ (q (φ n)))) atTop (𝓝 (a 0)) := by
      refine (hlim.comp (hq.comp hφ.tendsto_atTop)).congr' ?_
      filter_upwards [(hq.comp hφ.tendsto_atTop).eventually self_mem_nhdsWithin] with n h6 using (hρ _ h6).2.symm
    have h6 : y = 0 := P.inj hy.1 (mem_Ici.2 le_rfl) (tendsto_nhds_unique h4 h5)
    rw [← h6]; exact h3
  have hlow : ∀ ε > 0, ∀ᶠ x in 𝓝[Ioo x₀ w] w, x ∈ Ioo x₀ w ∧ ρ x < ε := fun ε hε => (eventually_mem_nhdsWithin).and (hz.eventually (gt_mem_nhds hε))
  refine ⟨ρ, hc, ?_, fun x hx => (hρ x hx).1, fun x hx => (hρ x hx).2, fun ε hε => (hlow ε hε).exists⟩
  rcases ContinuousOn.strictMonoOn_of_injOn_Ioo hlt hc hinj with h | h
  · exfalso
    set m := (x₀ + w) / 2 with hmdef
    have hmI : m ∈ Ioo x₀ w := ⟨by linarith, by linarith⟩
    have h2 : ∀ᶠ x in 𝓝[Ioo x₀ w] w, m < x := nhdsWithin_le_nhds (lt_mem_nhds hmI.2)
    obtain ⟨x, hx, hxI, hxl⟩ := (h2.and (hlow (ρ m) (hρ m hmI).1)).exists
    exact lt_asymm hxl (h hmI hxI hx)
  · exact h

theorem fth_of (P : Fill F a b) (ha : Continuous a) (hr : Tendsto (Complex.re ∘ a) atTop atTop) (hlt : w < x₁) (hE : ContinuousOn E (Ico w x₁))
    (hi : InjOn E (Ioo w x₁)) (hF : ∀ x ∈ Ioo w x₁, E x ∈ F) (h0 : a 0 = E w) (hm : ∀ x ∈ Ioo w x₁, E x ∈ a '' Ioi 0) : ∃ ρ, Fth a E w x₁ ρ := by
  have hn : ∀ x ∈ Ioo (-x₁) (-w), -x ∈ Ioo w x₁ := fun x hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hn' : ∀ x ∈ Ioo w x₁, -x ∈ Ioo (-x₁) (-w) := fun x hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩
  obtain ⟨ρ, h⟩ := bck_of (E := fun x => E (-x)) P ha hr (neg_lt_neg hlt)
    (hE.comp continuous_neg.continuousOn fun x hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩) (fun x hx y hy e => neg_injective (hi (hn x hx) (hn y hy) e))
    (fun x hx => hF _ (hn x hx)) (by rw [neg_neg]; exact h0) fun x hx => hm _ (hn x hx)
  refine ⟨fun x => ρ (-x), h.cont.comp continuous_neg.continuousOn hn', fun x hx y hy hxy => h.anti (hn' y hy) (hn' x hx) (neg_lt_neg hxy),
    fun x hx => h.pos _ (hn' x hx), fun x hx => by rw [h.eq _ (hn' x hx), neg_neg], fun ε hε => ?_⟩
  obtain ⟨x, hx, hl⟩ := h.low ε hε
  exact ⟨-x, hn x hx, by rwa [neg_neg]⟩

/-- An interval without the common point is on one arm. -/
theorem one_arm (P : Fill F a b) (Q : Fill F b a) (hF : F = a '' Ici 0 ∪ b '' Ici 0) {y₀ y₁ : ℝ} (hE : ContinuousOn E (Ioo y₀ y₁)) (hm : ∀ x ∈ Ioo y₀ y₁, E x ∈ F)
    (hn : ∀ x ∈ Ioo y₀ y₁, E x ≠ a 0 ∧ E x ≠ b 0) : (∀ x ∈ Ioo y₀ y₁, E x ∈ a '' Ioi 0) ∨ ∀ x ∈ Ioo y₀ y₁, E x ∈ b '' Ioi 0 := by
  have hop : ∀ {a b : ℝ → ℂ}, Fill F a b → IsOpen (Ioo y₀ y₁ ∩ E ⁻¹' (a '' Ioi 0)) := fun {a b} P => by
    refine isOpen_iff_mem_nhds.2 fun x ⟨hx, s, hs, e⟩ => ?_
    have h2 := P.near s hs s hs
    rw [e] at h2
    have h3 := (hE.continuousAt (isOpen_Ioo.mem_nhds hx)).eventually h2
    filter_upwards [h3, isOpen_Ioo.mem_nhds hx] with y hy hyI
    obtain ⟨r, hr, e'⟩ := hy (hm y hyI)
    exact ⟨hyI, r, by have := hr.1; show 0 < r; linarith, e'⟩
  have hc : Ioo y₀ y₁ ⊆ (Ioo y₀ y₁ ∩ E ⁻¹' (a '' Ioi 0)) ∪ (Ioo y₀ y₁ ∩ E ⁻¹' (b '' Ioi 0)) := fun x hx => by
    obtain ⟨n1, n2⟩ := hn x hx
    rcases (hF ▸ hm x hx : E x ∈ a '' Ici 0 ∪ b '' Ici 0) with ⟨s, hs, e⟩ | ⟨s, hs, e⟩
    · exact .inl ⟨hx, s, lt_of_le_of_ne hs fun h : (0:ℝ) = s => n1 (by rw [← e, h]), e⟩
    · exact .inr ⟨hx, s, lt_of_le_of_ne hs fun h : (0:ℝ) = s => n2 (by rw [← e, h]), e⟩
  have hd : Disjoint (Ioo y₀ y₁ ∩ E ⁻¹' (a '' Ioi 0)) (Ioo y₀ y₁ ∩ E ⁻¹' (b '' Ioi 0)) := disjoint_left.2 fun x ⟨_, s, hs, e⟩ ⟨_, r, hr, e'⟩ =>
    P.dis s hs r (le_of_lt hr) (e.trans e'.symm)
  exact (isPreconnected_Ioo.subset_or_subset (hop P) (hop Q) hd hc).imp (fun h x hx => (h hx).2) fun h x hx => (h hx).2

/-- One arm is not used on both sides. -/
theorem not_both (hi : InjOn E (Ioo x₀ x₁)) (hw : w ∈ Ioo x₀ x₁) {ρ ρ' : ℝ → ℝ} (h : Bck a E x₀ w ρ) (h' : Fth a E w x₁ ρ') : False := by
  have m1 : (x₀ + w) / 2 ∈ Ioo x₀ w := ⟨by linarith [hw.1], by linarith [hw.1]⟩
  have m2 : (w + x₁) / 2 ∈ Ioo w x₁ := ⟨by linarith [hw.2], by linarith [hw.2]⟩
  obtain ⟨x, hx, hxl⟩ := h.low (ρ' ((w + x₁) / 2)) (h'.pos _ m2)
  obtain ⟨y, hy, hyl⟩ := h'.low (ρ x) (h.pos _ hx)
  have h2 : y < (w + x₁) / 2 := (h'.mono.lt_iff_lt hy m2).1 (hyl.trans hxl)
  have hs : Icc y ((w + x₁) / 2) ⊆ Ioo w x₁ := fun r hr => ⟨hy.1.trans_le hr.1, hr.2.trans_lt m2.2⟩
  obtain ⟨r, hr, e⟩ := intermediate_value_Icc h2.le (h'.cont.mono hs) ⟨hyl.le, hxl.le⟩
  have hr' := hs hr
  have h3 : E x = E r := by rw [← h.eq x hx, ← h'.eq r hr', e]
  have := hi ⟨hx.1, hx.2.trans hw.2⟩ ⟨hw.1.trans hr'.1, hr'.2⟩ h3
  linarith [hx.2, hr'.1]

/-- **The path runs back along one arm and forth along the other one.** -/
theorem two_arcs (P : Fill F a b) (Q : Fill F b a) (hF : F = a '' Ici 0 ∪ b '' Ici 0) (ca : Continuous a) (cb : Continuous b)
    (ra : Tendsto (Complex.re ∘ a) atTop atTop) (rb : Tendsto (Complex.re ∘ b) atTop atTop) (hw : w ∈ Ioo x₀ x₁) (hE : ContinuousOn E (Ioo x₀ x₁))
    (hi : InjOn E (Ioo x₀ x₁)) (hm : ∀ x ∈ Ioo x₀ x₁, E x ∈ F) (ha : a 0 = E w) (hb : b 0 = E w) :
    (∃ ρ ρ', Bck a E x₀ w ρ ∧ Fth b E w x₁ ρ') ∨ ∃ ρ ρ', Bck b E x₀ w ρ ∧ Fth a E w x₁ ρ' := by
  have s1 : Ioo x₀ w ⊆ Ioo x₀ x₁ := Ioo_subset_Ioo_right hw.2.le
  have s2 : Ioo w x₁ ⊆ Ioo x₀ x₁ := Ioo_subset_Ioo_left hw.1.le
  have c1 : ContinuousOn E (Ioc x₀ w) := hE.mono fun x hx => ⟨hx.1, hx.2.trans_lt hw.2⟩
  have c2 : ContinuousOn E (Ico w x₁) := hE.mono fun x hx => ⟨hw.1.trans_le hx.1, hx.2⟩
  have n1 : ∀ x ∈ Ioo x₀ w, E x ≠ E w := fun x hx e => hx.2.ne (hi (s1 hx) hw e)
  have n2 : ∀ x ∈ Ioo w x₁, E x ≠ E w := fun x hx e => hx.1.ne' (hi (s2 hx) hw e)
  have o1 := one_arm P Q hF (hE.mono s1) (fun x hx => hm x (s1 hx)) fun x hx => ⟨ha ▸ n1 x hx, hb ▸ n1 x hx⟩
  have o2 := one_arm P Q hF (hE.mono s2) (fun x hx => hm x (s2 hx)) fun x hx => ⟨ha ▸ n2 x hx, hb ▸ n2 x hx⟩
  have A1 := bck_of (E := E) P ca ra hw.1 c1 (hi.mono s1) (fun x hx => hm x (s1 hx)) ha
  have B1 := bck_of (E := E) Q cb rb hw.1 c1 (hi.mono s1) (fun x hx => hm x (s1 hx)) hb
  have A2 := fth_of (E := E) P ca ra hw.2 c2 (hi.mono s2) (fun x hx => hm x (s2 hx)) ha
  have B2 := fth_of (E := E) Q cb rb hw.2 c2 (hi.mono s2) (fun x hx => hm x (s2 hx)) hb
  rcases o1 with o1 | o1 <;> rcases o2 with o2 | o2
  · obtain ⟨ρ, h⟩ := A1 o1; obtain ⟨ρ', h'⟩ := A2 o2
    exact (not_both hi hw h h').elim
  · obtain ⟨ρ, h⟩ := A1 o1; obtain ⟨ρ', h'⟩ := B2 o2
    exact .inl ⟨ρ, ρ', h, h'⟩
  · obtain ⟨ρ, h⟩ := B1 o1; obtain ⟨ρ', h'⟩ := A2 o2
    exact .inr ⟨ρ, ρ', h, h'⟩
  · obtain ⟨ρ, h⟩ := B1 o1; obtain ⟨ρ', h'⟩ := B2 o2
    exact (not_both hi hw h h').elim

end IGBlueprint.Lib.N46_3Fin.RdX
