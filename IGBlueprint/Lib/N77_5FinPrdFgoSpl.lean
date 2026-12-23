import IGBlueprint.Lib.N29_5FinOrd

/-!
# 77.5, geometry given the first path: a line with a replaced middle piece

`splice`: the beginning of one proper line followed by the end of another one. `splice3`: a proper line whose middle piece is replaced by
a piece of another one. `up_case`, `down_case`: two lines `f`, `f'` which agree at both ends and at one more point cannot have on
different sides one arc with ends on both, since the line `f` with this arc as its middle would lie between them.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N77_5FinPrd.Fgo

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin

variable {f h : ℝ → ℂ}

theorem lt_le {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1) : lt s ≤ lt t ↔ s ≤ t := lt_strictMono.le_iff_le hs ht

theorem head_eq {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) : lineArc f '' Icc 0 p = {-1} ∪ pk '' (f '' Iic (lt p)) := by
  ext w
  constructor
  · rintro ⟨s, hs, rfl⟩
    rcases hs.1.eq_or_lt with h0 | h0
    · left; rw [← h0, lineArc_zero]; rfl
    · have hs' : s ∈ Ioo (0 : ℝ) 1 := ⟨h0, hs.2.trans_lt hp.2⟩
      exact .inr ⟨_, ⟨_, (lt_le hs' hp).2 hs.2, rfl⟩, (lineArc_mid hs').symm⟩
  · rintro (rfl | ⟨_, ⟨x, hx, rfl⟩, rfl⟩)
    · exact ⟨0, ⟨le_rfl, hp.1.le⟩, lineArc_zero⟩
    · obtain ⟨s, hs, rfl⟩ := N29_5Fin.exists_lt x
      exact ⟨s, ⟨hs.1.le, (lt_le hs hp).1 hx⟩, lineArc_mid hs⟩

theorem tail_eq {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) : lineArc f '' Icc p 1 = {1} ∪ pk '' (f '' Ici (lt p)) := by
  ext w
  constructor
  · rintro ⟨s, hs, rfl⟩
    rcases hs.2.eq_or_lt with h0 | h0
    · left; rw [h0, lineArc_one]; rfl
    · have hs' : s ∈ Ioo (0 : ℝ) 1 := ⟨hp.1.trans_le hs.1, h0⟩
      exact .inr ⟨_, ⟨_, (lt_le hp hs').2 hs.1, rfl⟩, (lineArc_mid hs').symm⟩
  · rintro (rfl | ⟨_, ⟨x, hx, rfl⟩, rfl⟩)
    · exact ⟨1, ⟨hp.2.le, le_rfl⟩, lineArc_one⟩
    · obtain ⟨s, hs, rfl⟩ := N29_5Fin.exists_lt x
      exact ⟨s, ⟨(lt_le hp hs).1 hx, hs.2.le⟩, lineArc_mid hs⟩

theorem mid_eq {p q : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hq : q ∈ Ioo (0 : ℝ) 1) : lineArc f '' Icc p q = pk '' (f '' Icc (lt p) (lt q)) := by
  ext w
  constructor
  · rintro ⟨s, hs, rfl⟩
    have hs' : s ∈ Ioo (0 : ℝ) 1 := ⟨hp.1.trans_le hs.1, hs.2.trans_lt hq.2⟩
    exact ⟨_, ⟨_, ⟨(lt_le hp hs').2 hs.1, (lt_le hs' hq).2 hs.2⟩, rfl⟩, (lineArc_mid hs').symm⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    obtain ⟨s, hs, rfl⟩ := N29_5Fin.exists_lt x
    exact ⟨s, ⟨(lt_le hp hs).1 hx.1, (lt_le hs hq).1 hx.2⟩, lineArc_mid hs⟩

theorem zero_of {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (e : lineArc f s = -1) : s = 0 := by
  rcases Icc_cases hs with h | rfl | h
  · exact h
  · rw [lineArc_one] at e; norm_num at e
  · exact absurd (e ▸ lineArc_mem h) neg_one_notMem_Diam

theorem one_of {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (e : lineArc f s = 1) : s = 1 := by
  rcases Icc_cases hs with rfl | h | h
  · rw [lineArc_zero] at e; norm_num at e
  · exact h
  · exact absurd (e ▸ lineArc_mem h) one_notMem_Diam

/-- The beginning of `f` up to the time `u`, then `h` from the time `σ` on. -/
theorem splice (hf : ProperLine f) (hh : ProperLine h) {u σ : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hσ : σ ∈ Icc (0 : ℝ) 1)
    (e : lineArc f u = lineArc h σ) (hd : ∀ s ∈ Icc (0 : ℝ) 1, s < u → ∀ t ∈ Icc (0 : ℝ) 1, σ < t → lineArc f s ≠ lineArc h t) :
    ∃ g, ProperLine g ∧ ∀ x ∈ Icc σ 1, ∃ ρ ∈ Icc (0 : ℝ) 1, lineArc g ρ = lineArc h x ∧
      lineArc g '' Icc 0 ρ = lineArc f '' Icc 0 u ∪ lineArc h '' Icc σ x ∧ lineArc g '' Icc ρ 1 = lineArc h '' Icc x 1 := by
  rcases Icc_cases hu with rfl | rfl | hu'
  · rw [lineArc_zero] at e
    obtain rfl := zero_of hσ e.symm
    refine ⟨h, hh, fun x hx => ⟨x, hx, rfl, ?_, rfl⟩⟩
    rw [Icc_self, image_singleton, lineArc_zero, eq_comm, union_eq_right, singleton_subset_iff]
    exact ⟨0, ⟨le_rfl, hx.1⟩, lineArc_zero⟩
  · rw [lineArc_one] at e
    obtain rfl := one_of hσ e.symm
    refine ⟨f, hf, fun x hx => ⟨1, ⟨zero_le_one, le_rfl⟩, ?_, ?_, ?_⟩⟩
    all_goals obtain rfl : x = 1 := le_antisymm hx.2 hx.1
    · rw [lineArc_one, lineArc_one]
    · rw [Icc_self, image_singleton, lineArc_one, eq_comm, union_eq_left, singleton_subset_iff]
      exact ⟨1, ⟨zero_le_one, le_rfl⟩, lineArc_one⟩
    · rw [Icc_self, image_singleton, image_singleton, lineArc_one, lineArc_one]
  have hσ' : σ ∈ Ioo (0 : ℝ) 1 := mem_Ioo_of_Diam hσ (e ▸ lineArc_mem hu')
  have e' : f (lt u) = h (lt σ) := by
    rw [lineArc_mid hu', lineArc_mid hσ'] at e; exact pk_injective e
  have hd' : ∀ x < lt u, ∀ y > lt σ, f x ≠ h y := by
    intro x hx y hy he
    obtain ⟨s, hs, rfl⟩ := N29_5Fin.exists_lt x
    obtain ⟨t, ht, rfl⟩ := N29_5Fin.exists_lt y
    refine hd s (Ioo_subset_Icc_self hs) ((lt_strictMono.lt_iff_lt hs hu').1 hx) t (Ioo_subset_Icc_self ht)
      ((lt_strictMono.lt_iff_lt hσ' ht).1 hy) ?_
    rw [lineArc_mid hs, lineArc_mid ht, he]
  generalize ha : lt u = a at *
  generalize hb : lt σ = b at *
  set g : ℝ → ℂ := fun t => if t ≤ a then f t else h (t - a + b) with hg
  have g1 : ∀ t ≤ a, g t = f t := fun t ht => ite_eq_left ht
  have g2 : ∀ t, a ≤ t → g t = h (t - a + b) := fun t ht => by
    rcases ht.eq_or_lt with rfl | h1
    · rw [g1 _ le_rfl, e']; congr 1; ring
    · exact ite_eq_right (not_le.2 h1)
  have pg : ProperLine g := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine Continuous.if_le hf.cont (hh.cont.comp (by fun_prop)) continuous_id continuous_const fun x hx => ?_
      rw [hx, e']; congr 1; ring
    · intro x y hxy
      rcases le_total x a with h1 | h1 <;> rcases le_total y a with h2 | h2
      · rw [g1 _ h1, g1 _ h2] at hxy; exact hf.inj hxy
      · rw [g1 _ h1, g2 _ h2] at hxy
        rcases h1.eq_or_lt with h3 | h3
        · rw [h3, e'] at hxy; have := hh.inj hxy; linarith
        · rcases h2.eq_or_lt with h4 | h4
          · rw [← h4, sub_self, zero_add, ← e'] at hxy; have := hf.inj hxy; linarith
          · exact absurd hxy (hd' x h3 _ (by linarith))
      · rw [g2 _ h1, g1 _ h2] at hxy
        rcases h2.eq_or_lt with h3 | h3
        · rw [h3, e'] at hxy; have := hh.inj hxy; linarith
        · rcases h1.eq_or_lt with h4 | h4
          · rw [← h4, sub_self, zero_add, ← e'] at hxy; have := hf.inj hxy; linarith
          · exact absurd hxy.symm (hd' y h3 _ (by linarith))
      · rw [g2 _ h1, g2 _ h2] at hxy; have := hh.inj hxy; linarith
    · refine hf.lo.congr' ?_
      filter_upwards [eventually_le_atBot a] with t ht
      simp only [Function.comp_apply, g1 t ht]
    · have h1 : Tendsto (fun t : ℝ => t - a + b) atTop atTop :=
        tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_right _ _ tendsto_id)
      refine (hh.hi.comp h1).congr' ?_
      filter_upwards [eventually_ge_atTop a] with t ht
      simp only [Function.comp_apply, g2 t ht]
  refine ⟨g, pg, fun x hx => ?_⟩
  rcases hx.2.eq_or_lt with rfl | hx1
  · refine ⟨1, ⟨zero_le_one, le_rfl⟩, by rw [lineArc_one, lineArc_one], ?_, by
      rw [Icc_self, image_singleton, image_singleton, lineArc_one, lineArc_one]⟩
    have e1 : lineArc g '' Icc 0 1 = {-1} ∪ pk '' range g ∪ {1} := by
      ext w
      constructor
      · rintro ⟨s, hs, rfl⟩
        rcases Icc_cases hs with rfl | rfl | h1
        · exact .inl (.inl lineArc_zero)
        · exact .inr lineArc_one
        · exact .inl (.inr ⟨_, ⟨_, rfl⟩, (lineArc_mid h1).symm⟩)
      · rintro ((rfl | ⟨_, ⟨y, rfl⟩, rfl⟩) | rfl)
        · exact ⟨0, ⟨le_rfl, zero_le_one⟩, lineArc_zero⟩
        · obtain ⟨s, hs, rfl⟩ := N29_5Fin.exists_lt y
          exact ⟨s, Ioo_subset_Icc_self hs, lineArc_mid hs⟩
        · exact ⟨1, ⟨zero_le_one, le_rfl⟩, lineArc_one⟩
    have e2 : range g = f '' Iic a ∪ h '' Ici b := by
      ext w
      constructor
      · rintro ⟨t, rfl⟩
        rcases le_total t a with h1 | h1
        · exact .inl ⟨t, h1, (g1 t h1).symm⟩
        · exact .inr ⟨t - a + b, by simp only [mem_Ici]; linarith, (g2 t h1).symm⟩
      · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
        · exact ⟨t, g1 t ht⟩
        · have ht' : b ≤ t := ht
          refine ⟨t - b + a, ?_⟩
          rw [g2 _ (by linarith)]; congr 1; ring
    have h0 : lineArc f '' Icc 0 u = {-1} ∪ pk '' (f '' Iic a) := by rw [head_eq hu', ha]
    rw [e1, e2, h0, tail_eq hσ', hb, image_union]
    ext w; simp only [mem_union]; tauto
  · have hx' : x ∈ Ioo (0 : ℝ) 1 := ⟨hσ'.1.trans_le hx.1, hx1⟩
    have hbx : b ≤ lt x := by rw [← hb]; exact (lt_le hσ' hx').2 hx.1
    obtain ⟨ρ, hρ, eρ⟩ := N29_5Fin.exists_lt (lt x - b + a)
    refine ⟨ρ, Ioo_subset_Icc_self hρ, ?_, ?_, ?_⟩
    · rw [lineArc_mid hρ, lineArc_mid hx', eρ, g2 _ (by linarith)]; congr 2; ring
    · have e2 : g '' Iic (lt ρ) = f '' Iic a ∪ h '' Icc b (lt x) := by
        rw [eρ]
        ext w
        constructor
        · rintro ⟨t, ht, rfl⟩
          have ht' : t ≤ lt x - b + a := ht
          rcases le_total t a with h1 | h1
          · exact .inl ⟨t, h1, (g1 t h1).symm⟩
          · exact .inr ⟨t - a + b, ⟨by linarith, by linarith⟩, (g2 t h1).symm⟩
        · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
          · have ht' : t ≤ a := ht
            exact ⟨t, by simp only [mem_Iic]; linarith, g1 t ht⟩
          · refine ⟨t - b + a, by simp only [mem_Iic]; linarith [ht.2], ?_⟩
            rw [g2 _ (by linarith [ht.1])]; congr 1; ring
      rw [head_eq hρ, e2, head_eq hu', ha, mid_eq hσ' hx', hb, image_union, union_assoc]
    · have e2 : g '' Ici (lt ρ) = h '' Ici (lt x) := by
        rw [eρ]
        ext w
        constructor
        · rintro ⟨t, ht, rfl⟩
          have ht' : lt x - b + a ≤ t := ht
          exact ⟨t - a + b, by simp only [mem_Ici]; linarith, (g2 t (by linarith)).symm⟩
        · rintro ⟨t, ht, rfl⟩
          have ht' : lt x ≤ t := ht
          refine ⟨t - b + a, by simp only [mem_Ici]; linarith, ?_⟩
          rw [g2 _ (by linarith)]; congr 1; ring
      rw [tail_eq hρ, e2, tail_eq hx']

/-- **The line `f` with a piece of `h` as its middle.** -/
theorem splice3 (hf : ProperLine f) (hh : ProperLine h) {u v σ₁ σ₂ : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) (huv : u < v)
    (h1 : σ₁ ∈ Icc (0 : ℝ) 1) (h2 : σ₂ ∈ Icc (0 : ℝ) 1) (h12 : σ₁ < σ₂) (e₁ : lineArc h σ₁ = lineArc f u) (e₂ : lineArc h σ₂ = lineArc f v)
    (hβ : ∀ σ ∈ Ioo σ₁ σ₂, lineArc h σ ∉ lineArc f '' Icc 0 1) (hF : ∀ σ ∈ Icc σ₂ 1, lineArc h σ ∉ lineArc f '' Icc 0 u) :
    ∃ g, ProperLine g ∧ lineArc g '' Icc 0 1 = lineArc f '' Icc 0 u ∪ lineArc h '' Ioo σ₁ σ₂ ∪ lineArc f '' Icc v 1 := by
  have mu : ∀ {s}, s ∈ Icc (0 : ℝ) 1 → s < u → s ∈ Icc 0 u := fun hs h => ⟨hs.1, h.le⟩
  obtain ⟨g, pg, G⟩ := splice hf hh hu h1 e₁.symm fun s hs hsu t ht hσt he => by
    rcases lt_or_ge t σ₂ with h3 | h3
    · exact hβ t ⟨hσt, h3⟩ ⟨s, hs, he⟩
    · exact hF t ⟨h3, ht.2⟩ ⟨s, mu hs hsu, he⟩
  obtain ⟨ρ, hρ, e3, e4, -⟩ := G σ₂ ⟨h12.le, h2.2⟩
  have split : lineArc h '' Icc σ₁ σ₂ = {lineArc f u} ∪ lineArc h '' Ioo σ₁ σ₂ ∪ {lineArc f v} := by
    ext w
    constructor
    · rintro ⟨s, hs, rfl⟩
      rcases hs.1.eq_or_lt with rfl | h3
      · exact .inl (.inl e₁)
      rcases hs.2.eq_or_lt with rfl | h4
      · exact .inr e₂
      · exact .inl (.inr ⟨s, ⟨h3, h4⟩, rfl⟩)
    · rintro ((rfl | ⟨s, hs, rfl⟩) | rfl)
      · exact ⟨σ₁, ⟨le_rfl, h12.le⟩, e₁⟩
      · exact ⟨s, Ioo_subset_Icc_self hs, rfl⟩
      · exact ⟨σ₂, ⟨h12.le, le_rfl⟩, e₂⟩
  have hinj := lineArc_injOn hf
  obtain ⟨g', pg', G'⟩ := splice pg hf hρ hv (e3.trans e₂) fun s hs hsρ t ht hvt he => by
    have h3 : lineArc g s ∈ lineArc f '' Icc 0 u ∪ lineArc h '' Icc σ₁ σ₂ := by rw [← e4]; exact ⟨s, ⟨hs.1, hsρ.le⟩, rfl⟩
    rw [he, split] at h3
    rcases h3 with ⟨r, hr, h4⟩ | (h4 | ⟨r, hr, h4⟩) | h4
    · have := hinj ⟨hr.1, hr.2.trans hu.2⟩ ht h4; linarith [hr.2]
    · have := hinj ht hu h4; linarith
    · exact hβ r hr ⟨t, ht, h4.symm⟩
    · have := hinj ht hv h4; linarith
  obtain ⟨ρ', hρ', e5, e6, -⟩ := G' 1 ⟨hv.2, le_rfl⟩
  rw [lineArc_one] at e5
  rw [one_of hρ' e5, e4, split] at e6
  refine ⟨g', pg', e6.trans ?_⟩
  ext w
  simp only [mem_union, mem_singleton_iff]
  have a1 : w = lineArc f u → w ∈ lineArc f '' Icc 0 u := fun h => ⟨u, ⟨hu.1, le_rfl⟩, h.symm⟩
  have a2 : w = lineArc f v → w ∈ lineArc f '' Icc v 1 := fun h => ⟨v, ⟨le_rfl, hv.2⟩, h.symm⟩
  tauto

/-- The points of the new line. -/
theorem splice_range {g : ℝ → ℂ} {u v σ₁ σ₂ : ℝ} (hu : u ≤ 1) (hv : 0 ≤ v) (h1 : 0 ≤ σ₁) (h2 : σ₂ ≤ 1)
    (e : lineArc g '' Icc 0 1 = lineArc f '' Icc 0 u ∪ lineArc h '' Ioo σ₁ σ₂ ∪ lineArc f '' Icc v 1) (t : ℝ) :
    (∃ s ∈ Ioo (0 : ℝ) 1, (s ≤ u ∨ v ≤ s) ∧ g t = f (lt s)) ∨ ∃ s ∈ Ioo (0 : ℝ) 1, s ∈ Ioo σ₁ σ₂ ∧ g t = h (lt s) := by
  obtain ⟨r, hr, rfl⟩ := N29_5Fin.exists_lt t
  have h3 : lineArc g r ∈ lineArc g '' Icc 0 1 := ⟨r, Ioo_subset_Icc_self hr, rfl⟩
  have h4 := lineArc_mem (f := g) hr
  rw [e] at h3
  rcases h3 with (⟨s, hs, h5⟩ | ⟨s, hs, h5⟩) | ⟨s, hs, h5⟩
  · have hs' := mem_Ioo_of_Diam ⟨hs.1, hs.2.trans hu⟩ (h5 ▸ h4)
    rw [lineArc_mid hs', lineArc_mid hr] at h5
    exact .inl ⟨s, hs', .inl hs.2, (pk_injective h5).symm⟩
  · have hs' : s ∈ Ioo (0 : ℝ) 1 := ⟨h1.trans_lt hs.1, hs.2.trans_le h2⟩
    rw [lineArc_mid hs', lineArc_mid hr] at h5
    exact .inr ⟨s, hs', hs, (pk_injective h5).symm⟩
  · have hs' := mem_Ioo_of_Diam ⟨hv.trans hs.1, hs.2⟩ (h5 ▸ h4)
    rw [lineArc_mid hs', lineArc_mid hr] at h5
    exact .inl ⟨s, hs', .inr hs.1, (pk_injective h5).symm⟩

/-- An arc of `h` with both ends on `f` and `f'`, where these lines agree near the ends and at one more point between them. -/
structure Ears (f f' h : ℝ → ℂ) (u v σ₁ σ₂ τ : ℝ) : Prop where
  pf : ProperLine f
  pf' : ProperLine f'
  ph : ProperLine h
  hu : u ∈ Icc (0 : ℝ) 1
  hv : v ∈ Icc (0 : ℝ) 1
  h1 : σ₁ ∈ Icc (0 : ℝ) 1
  h2 : σ₂ ∈ Icc (0 : ℝ) 1
  h12 : σ₁ < σ₂
  e₁ : lineArc h σ₁ = lineArc f u
  e₂ : lineArc h σ₂ = lineArc f v
  off : ∀ σ ∈ Ioo σ₁ σ₂, lineArc h σ ∉ lineArc f '' Icc 0 1
  out : ∀ σ ∈ Icc σ₂ 1, lineArc h σ ∉ lineArc f '' Icc 0 u
  same : ∀ s ∈ Ioo (0 : ℝ) 1, s ≤ u ∨ v ≤ s → f (lt s) ∈ range f'
  tip : τ ∈ Ioo u v
  mid : f (lt τ) ∈ range f'

namespace Ears

variable {f' : ℝ → ℂ} {u v σ₁ σ₂ τ : ℝ} (E : Ears f f' h u v σ₁ σ₂ τ)
include E

theorem exists_line : ∃ g, ProperLine g ∧ (∀ t, (∃ s ∈ Ioo (0 : ℝ) 1, (s ≤ u ∨ v ≤ s) ∧ g t = f (lt s)) ∨
    ∃ s ∈ Ioo (0 : ℝ) 1, s ∈ Ioo σ₁ σ₂ ∧ g t = h (lt s)) ∧ f (lt τ) ∉ range g := by
  obtain ⟨g, pg, e⟩ := splice3 E.pf E.ph E.hu E.hv (E.tip.1.trans E.tip.2) E.h1 E.h2 E.h12 E.e₁ E.e₂ E.off E.out
  have H := splice_range E.hu.2 E.hv.1 E.h1.1 E.h2.2 e
  have hτ : τ ∈ Ioo (0 : ℝ) 1 := ⟨E.hu.1.trans_lt E.tip.1, E.tip.2.trans_le E.hv.2⟩
  refine ⟨g, pg, H, ?_⟩
  rintro ⟨t, ht⟩
  rcases H t with ⟨s, hs, h3, h4⟩ | ⟨s, hs, h3, h4⟩
  · have := lt_strictMono.injOn hτ hs (E.pf.inj (ht.symm.trans h4))
    have t1 := E.tip.1; have t2 := E.tip.2
    rcases h3 with h3 | h3 <;> linarith
  · refine E.off s h3 ⟨τ, Ioo_subset_Icc_self hτ, ?_⟩
    rw [lineArc_mid hτ, lineArc_mid hs, ← ht, h4]

/-- The arc is not above `f'` and below `f`. -/
theorem up_case (hb : Below f' h) (hβ : ∀ s ∈ Ioo (0 : ℝ) 1, s ∈ Ioo σ₁ σ₂ → h (lt s) ∉ upSet f) : False := by
  obtain ⟨g, pg, H, hn⟩ := E.exists_line
  have b1 : Below g f := below_of_down pg E.pf (by
    rintro _ ⟨t, rfl⟩
    rw [mem_closure_downSet E.pf]
    rcases H t with ⟨s, hs, -, h4⟩ | ⟨s, hs, h3, h4⟩
    · rw [h4]; exact (range_notMem_sides E.pf _).1
    · rw [h4]; exact hβ s hs h3)
  have b2 : Below f' g := below_of_up E.pf' pg (by
    rintro _ ⟨t, rfl⟩
    rw [mem_closure_upSet E.pf']
    rcases H t with ⟨s, hs, h3, h4⟩ | ⟨s, hs, h3, h4⟩
    · obtain ⟨r, hr⟩ := E.same s hs h3
      rw [h4, ← hr]; exact (range_notMem_sides E.pf' _).2
    · rw [h4]; exact hb.up E.ph _)
  obtain ⟨r, hr⟩ := E.mid
  exact hn (mem_range_of_notMem pg (by rw [← hr]; exact b2.down E.pf' _) (b1.up E.pf _))

/-- The arc is not below `f'` and above `f`. -/
theorem down_case (hb : Below h f') (hβ : ∀ s ∈ Ioo (0 : ℝ) 1, s ∈ Ioo σ₁ σ₂ → h (lt s) ∉ downSet f) : False := by
  obtain ⟨g, pg, H, hn⟩ := E.exists_line
  have b1 : Below f g := below_of_up E.pf pg (by
    rintro _ ⟨t, rfl⟩
    rw [mem_closure_upSet E.pf]
    rcases H t with ⟨s, hs, -, h4⟩ | ⟨s, hs, h3, h4⟩
    · rw [h4]; exact (range_notMem_sides E.pf _).2
    · rw [h4]; exact hβ s hs h3)
  have b2 : Below g f' := below_of_down pg E.pf' (by
    rintro _ ⟨t, rfl⟩
    rw [mem_closure_downSet E.pf']
    rcases H t with ⟨s, hs, h3, h4⟩ | ⟨s, hs, h3, h4⟩
    · obtain ⟨r, hr⟩ := E.same s hs h3
      rw [h4, ← hr]; exact (range_notMem_sides E.pf' _).1
    · rw [h4]; exact hb.down E.ph _)
  obtain ⟨r, hr⟩ := E.mid
  exact hn (mem_range_of_notMem pg (b1.down E.pf _) (by rw [← hr]; exact b2.up E.pf' _))

end Ears

end IGBlueprint.Lib.N77_5FinPrd.Fgo
