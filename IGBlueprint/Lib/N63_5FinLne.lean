import IGBlueprint.Lib.N48_4FinGat

/-!
# Node 63.5: a path between two walls leaves a closed cell only at its two ends

`contact`: a path from one end to the other between two ordered lines passes each contact of the two lines. `leave`: a path between the two lines
which is in a closed cell at one time and off it at a later time passes one of the two ends of the cell. `first_end`: a path which tends to infinity
stays in the closed cell up to its first visit of an end.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Function Metric Bornology

namespace IGBlueprint.Lib.N63_5Fin

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_2 IGBlueprint.Lib.N48_4Fin
open IGBlueprint.Lib.N29_5Fin hiding exists_incident cell_of_incident Below.refl
open InteractingSLE.WangWu (jordanIn jordanOut)

variable {a c : Passage} {s₀ s₁ t₀ t₁ : ℝ}

/-- **A path from one end to the other passes each contact.** -/
theorem contact (H : Str a c) {W : Set ℂ} (hW : IsPathConnected W) (hm : (-1 : ℂ) ∈ W) (h1 : (1 : ℂ) ∈ W) (hWA : W ⊆ Adm a.pos c.pos)
    {s t : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) (e : lineArc a.pos s = lineArc c.pos t) : lineArc a.pos s ∈ W := by
  rcases Icc_cases hs with rfl | rfl | hs'
  · rw [lineArc_zero]; exact hm
  · rw [lineArc_one]; exact h1
  by_contra hn
  have ht' := mem_Ioo_of_Diam ht (e ▸ lineArc_mem hs')
  obtain ⟨ω, hω⟩ := hW.joinedIn _ hm _ h1
  have hUc := image_preconnected H.lc.sides'.2.2.2.2.1
  have hDc := image_preconnected H.la.sides'.2.2.2.2.2.1
  have cU : lineArc a.pos s ∈ closure (pk '' upSet c.pos) := by
    rw [e, lineArc_mid ht']
    exact image_closure_subset_closure_image continuous_pk ⟨_, (H.lc.subset_closure_sides ⟨lt t, rfl⟩).1, rfl⟩
  have cD : lineArc a.pos s ∈ closure (pk '' downSet a.pos) := by
    rw [lineArc_mid hs']
    exact image_closure_subset_closure_image continuous_pk ⟨_, (H.la.subset_closure_sides ⟨lt s, rfl⟩).2, rfl⟩
  have c1 : IsPreconnected (insert (lineArc a.pos s) (pk '' upSet c.pos)) :=
    hUc.subset_closure (subset_insert _ _) (insert_subset cU subset_closure)
  have c2 : IsPreconnected (insert (lineArc a.pos s) (pk '' downSet a.pos)) :=
    hDc.subset_closure (subset_insert _ _) (insert_subset cD subset_closure)
  refine no_bar H.la H.lc ω.continuous_extend.continuousOn (by simp) (by simp) (fun t _ => hWA (hω _))
    (c1.union _ (mem_insert _ _) (mem_insert _ _) c2) ?_ (fun w hw => .inl (.inr hw)) (fun w hw => .inr (.inr hw)) ?_
  · exact union_subset (insert_subset (lineArc_mem hs') (image_subset_Diam _)) (insert_subset (lineArc_mem hs') (image_subset_Diam _))
  · rintro r _ ((h | h) | h | h)
    · exact hn (h ▸ hω _)
    · exact (hWA (hω _)).2.1 h
    · exact hn (h ▸ hω _)
    · exact (hWA (hω _)).2.2 h

/-- A point `w` between the two lines is joined to the end `ε` off the point `q`. -/
def To (a c : Passage) (w q ε : ℂ) : Prop := ∃ V, IsPathConnected V ∧ V ⊆ Adm a.pos c.pos ∧ w ∈ V ∧ ε ∈ V ∧ q ∉ V

namespace To
variable {w q : ℂ}

theorem a_lo (H : Str a c) {y s : ℝ} (hy : 0 ≤ y) (hys : y < s) (hs : s ≤ 1) : To a c (lineArc a.pos y) (lineArc a.pos s) (-1) :=
  ⟨_, pathConnected_arc H.la le_rfl hy (hys.le.trans hs), by
    rintro _ ⟨t, ht, rfl⟩; exact arc_mem_Adm H.la (bre _) H.h1 ⟨ht.1, ht.2.trans (hys.le.trans hs)⟩,
    ⟨y, right_mem_Icc.2 hy, rfl⟩, ⟨0, left_mem_Icc.2 hy, lineArc_zero⟩, by
    rintro ⟨t, ht, e⟩
    have := lineArc_injOn H.la ⟨ht.1, ht.2.trans (hys.le.trans hs)⟩ ⟨hy.trans hys.le, hs⟩ e
    linarith [ht.2]⟩

theorem a_hi (H : Str a c) {y s : ℝ} (hy : y ≤ 1) (hys : s < y) (hs : 0 ≤ s) : To a c (lineArc a.pos y) (lineArc a.pos s) 1 :=
  ⟨_, pathConnected_arc H.la (hs.trans hys.le) hy le_rfl, by
    rintro _ ⟨t, ht, rfl⟩; exact arc_mem_Adm H.la (bre _) H.h1 ⟨(hs.trans hys.le).trans ht.1, ht.2⟩,
    ⟨y, left_mem_Icc.2 hy, rfl⟩, ⟨1, right_mem_Icc.2 hy, lineArc_one⟩, by
    rintro ⟨t, ht, e⟩
    have := lineArc_injOn H.la ⟨(hs.trans hys.le).trans ht.1, ht.2⟩ ⟨hs, hys.le.trans hy⟩ e
    linarith [ht.1]⟩

theorem c_lo (H : Str a c) {y s : ℝ} (hy : 0 ≤ y) (hys : y < s) (hs : s ≤ 1) : To a c (lineArc c.pos y) (lineArc c.pos s) (-1) :=
  ⟨_, pathConnected_arc H.lc le_rfl hy (hys.le.trans hs), by
    rintro _ ⟨t, ht, rfl⟩; exact arc_mem_Adm H.lc H.h1 (bre _) ⟨ht.1, ht.2.trans (hys.le.trans hs)⟩,
    ⟨y, right_mem_Icc.2 hy, rfl⟩, ⟨0, left_mem_Icc.2 hy, lineArc_zero⟩, by
    rintro ⟨t, ht, e⟩
    have := lineArc_injOn H.lc ⟨ht.1, ht.2.trans (hys.le.trans hs)⟩ ⟨hy.trans hys.le, hs⟩ e
    linarith [ht.2]⟩

theorem c_hi (H : Str a c) {y s : ℝ} (hy : y ≤ 1) (hys : s < y) (hs : 0 ≤ s) : To a c (lineArc c.pos y) (lineArc c.pos s) 1 :=
  ⟨_, pathConnected_arc H.lc (hs.trans hys.le) hy le_rfl, by
    rintro _ ⟨t, ht, rfl⟩; exact arc_mem_Adm H.lc H.h1 (bre _) ⟨(hs.trans hys.le).trans ht.1, ht.2⟩,
    ⟨y, left_mem_Icc.2 hy, rfl⟩, ⟨1, right_mem_Icc.2 hy, lineArc_one⟩, by
    rintro ⟨t, ht, e⟩
    have := lineArc_injOn H.lc ⟨(hs.trans hys.le).trans ht.1, ht.2⟩ ⟨hs, hys.le.trans hy⟩ e
    linarith [ht.1]⟩

/-- No point of the first line is inside a cell. -/
theorem off_a (H : Str a c) (C : Cell a.pos c.pos s₀ s₁ t₀ t₁) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    lineArc a.pos t ∉ jordanIn (loop a.pos c.pos s₀ s₁ t₀ t₁) := fun h => by
  obtain ⟨z, hz, e⟩ := C.inside_gap H.la H.lc H.h1 h
  exact (arc_mem_Adm H.la (bre _) (bre _) ht).2.1 (e ▸ ⟨z, hz.1, rfl⟩)

/-- From inside a cell, over the first line. -/
theorem inn (H : Str a c) (C : Cell a.pos c.pos s₀ s₁ t₀ t₁) (hw : w ∈ jordanIn (loop a.pos c.pos s₀ s₁ t₀ t₁)) {ε : ℂ} {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1)
    (h : ∀ y ∈ Ioo s₀ s₁, To a c (lineArc a.pos y) (lineArc a.pos s) ε) (hn : s ∉ Ioo s₀ s₁) : To a c w (lineArc a.pos s) ε := by
  obtain ⟨y, hy, hj⟩ := exists_door H.la H.lc C
  obtain ⟨V, h1, h2, h3, h4, h5⟩ := h y hy
  have hJp : IsPathConnected (jordanIn (loop a.pos c.pos s₀ s₁ t₀ t₁) ∪ {lineArc a.pos y}) := by
    refine ⟨lineArc a.pos y, .inr rfl, ?_⟩
    rintro w (hw | rfl)
    · exact hj w hw
    · exact JoinedIn.refl (.inr rfl)
  refine ⟨_, hJp.union h1 ⟨_, .inr rfl, h3⟩, union_subset (union_subset (fun w hw => ?_) (singleton_subset_iff.2 (h2 h3))) h2, .inl (.inl hw), .inr h4, ?_⟩
  · obtain ⟨z, hz, rfl⟩ := C.inside_gap H.la H.lc H.h1 hw
    exact pk_mem_Adm (fun h => disjoint_left.1 H.lc.sides.2.2.1 h hz.2) fun h => disjoint_left.1 H.la.sides.2.2.1 hz.1 h
  · rintro ((h' | h') | h')
    · exact off_a H C hs h'
    · exact hn (by rw [lineArc_injOn H.la hs (C.sIcc (Ioo_subset_Icc_self hy)) h']; exact hy)
    · exact h5 h'

end To

/-- The points of a closed cell. -/
theorem cell_cases (H : Str a c) (C : Cell a.pos c.pos s₀ s₁ t₀ t₁) {w : ℂ} (hw : w ∈ closure (jordanIn (loop a.pos c.pos s₀ s₁ t₀ t₁)))
    (h0 : w ≠ lineArc a.pos s₀) (h1 : w ≠ lineArc a.pos s₁) :
    w ∈ jordanIn (loop a.pos c.pos s₀ s₁ t₀ t₁) ∨ (∃ y ∈ Ioo s₀ s₁, w = lineArc a.pos y) ∨ ∃ y ∈ Ioo t₀ t₁, w = lineArc c.pos y := by
  rw [InteractingSLE.WangWu.closure_jordanIn (H.jor C)] at hw
  rcases hw with hw | ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
  · exact .inl hw
  · exact .inr (.inl ⟨y, ⟨lt_of_le_of_ne hy.1 fun h => h0 (by rw [h]), lt_of_le_of_ne hy.2 fun h => h1 (by rw [h])⟩, rfl⟩)
  · exact .inr (.inr ⟨y, ⟨lt_of_le_of_ne hy.1 fun h => h0 (by rw [← h, C.opening]), lt_of_le_of_ne hy.2 fun h => h1 (by rw [h, C.closing])⟩, rfl⟩)

/-- From a closed cell to both ends. -/
theorem to_of_mem (H : Str a c) (C : Cell a.pos c.pos s₀ s₁ t₀ t₁) {w : ℂ} (hw : w ∈ closure (jordanIn (loop a.pos c.pos s₀ s₁ t₀ t₁)))
    (h0 : w ≠ lineArc a.pos s₀) (h1 : w ≠ lineArc a.pos s₁) : To a c w (lineArc a.pos s₀) 1 ∧ To a c w (lineArc a.pos s₁) (-1) := by
  rcases cell_cases H C hw h0 h1 with h | ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
  · exact ⟨To.inn H C h C.s0I (fun y hy => To.a_hi H (hy.2.le.trans C.s1) hy.1 C.s0) fun h => lt_irrefl _ h.1,
      To.inn H C h C.s1I (fun y hy => To.a_lo H (C.s0.trans hy.1.le) hy.2 C.s1) fun h => lt_irrefl _ h.2⟩
  · exact ⟨To.a_hi H (hy.2.le.trans C.s1) hy.1 C.s0, To.a_lo H (C.s0.trans hy.1.le) hy.2 C.s1⟩
  · rw [C.opening, C.closing]
    exact ⟨To.c_hi H (hy.2.le.trans C.t1) hy.1 C.t0, To.c_lo H (C.t0.trans hy.1.le) hy.2 C.t1⟩

/-- From a point off a closed cell to one of the ends. -/
theorem to_of_not_mem (H : Str a c) (C : Cell a.pos c.pos s₀ s₁ t₀ t₁) {v : ℂ} (hu : v ∉ upSet c.pos) (hd : v ∉ downSet a.pos)
    (hw : pk v ∉ closure (jordanIn (loop a.pos c.pos s₀ s₁ t₀ t₁))) : To a c (pk v) (lineArc a.pos s₀) (-1) ∨ To a c (pk v) (lineArc a.pos s₁) 1 := by
  rw [InteractingSLE.WangWu.closure_jordanIn (H.jor C)] at hw
  by_cases ha : v ∈ range a.pos
  · obtain ⟨x, rfl⟩ := ha
    obtain ⟨y, hy, rfl⟩ := N29_5Fin.exists_lt x
    rw [← lineArc_mid hy] at hw ⊢
    by_cases h : y < s₀
    · exact .inl (To.a_lo H hy.1.le h C.s0I.2)
    · refine .inr (To.a_hi H hy.2.le (not_le.1 fun h' => hw (.inr (.inl ⟨y, ⟨not_lt.1 h, h'⟩, rfl⟩))) C.s1I.1)
  by_cases hc : v ∈ range c.pos
  · obtain ⟨x, rfl⟩ := hc
    obtain ⟨y, hy, rfl⟩ := N29_5Fin.exists_lt x
    rw [← lineArc_mid hy] at hw ⊢
    rw [C.opening, C.closing]
    by_cases h : y < t₀
    · exact .inl (To.c_lo H hy.1.le h C.t0I.2)
    · refine .inr (To.c_hi H hy.2.le (not_le.1 fun h' => hw (.inr (.inr ⟨y, ⟨not_lt.1 h, h'⟩, rfl⟩))) C.t1I.1)
  have hG : v ∈ Gap a.pos c.pos := by
    refine ⟨?_, ?_⟩
    · have := H.la.sides'.2.2.2.1.ge (show v ∈ (range a.pos)ᶜ from ha)
      exact this.resolve_right hd
    · have := H.lc.sides'.2.2.2.1.ge (show v ∈ (range c.pos)ᶜ from hc)
      exact this.resolve_left hu
  obtain ⟨s₀', s₁', t₀', t₁', C', hin, -⟩ := exists_cell H.la H.lc H.h1 hG
  rcases le_or_gt s₁' s₀ with h | h
  · exact .inl (To.inn H C' hin C.s0I (fun y hy => To.a_lo H (C'.s0.trans hy.1.le) (hy.2.trans_le h) C.s0I.2) fun h' => (h'.2.trans_le h).false)
  rcases le_or_gt s₁ s₀' with h' | h'
  · exact .inr (To.inn H C' hin C.s1I (fun y hy => To.a_hi H (hy.2.le.trans C'.s1) (h'.trans_lt hy.1) C.s1I.1) fun h => (h.1.trans_le h').false)
  · exfalso
    obtain ⟨y, hy⟩ : (Ioo (max s₀ s₀') (min s₁ s₁')).Nonempty := nonempty_Ioo.2 (max_lt (lt_min C.slt h) (lt_min h' C'.slt))
    obtain ⟨rfl, rfl, rfl, rfl⟩ := H.same_a C C' ⟨(le_max_left _ _).trans_lt hy.1, hy.2.trans_le (min_le_left _ _)⟩
      ⟨(le_max_right _ _).trans_lt hy.1, hy.2.trans_le (min_le_right _ _)⟩
    exact hw (.inl hin)

/-- **A path leaves a closed cell only at its ends.** -/
theorem leave (H : Str a c) (C : Cell a.pos c.pos s₀ s₁ t₀ t₁) {b : ℝ → ℂ} (hb : Continuous b) {r₀ r : ℝ} (hr : r₀ ≤ r)
    (h0 : pk (b r₀) ∈ closure (jordanIn (loop a.pos c.pos s₀ s₁ t₀ t₁))) (hu : ∀ r, b r ∉ upSet c.pos) (hd : ∀ r, b r ∉ downSet a.pos)
    (h1 : pk (b r) ∉ closure (jordanIn (loop a.pos c.pos s₀ s₁ t₀ t₁))) :
    ∃ ρ ∈ Icc r₀ r, pk (b ρ) = lineArc a.pos s₀ ∨ pk (b ρ) = lineArc a.pos s₁ := by
  by_contra hn
  push Not at hn
  obtain ⟨g0, g1⟩ := to_of_mem H C h0 (hn r₀ (left_mem_Icc.2 hr)).1 (hn r₀ (left_mem_Icc.2 hr)).2
  have hB : IsPathConnected ((pk ∘ b) '' Icc r₀ r) :=
    ((convex_Icc r₀ r).isPathConnected ⟨r₀, left_mem_Icc.2 hr⟩).image' (continuous_pk.comp hb).continuousOn
  have hBA : (pk ∘ b) '' Icc r₀ r ⊆ Adm a.pos c.pos := by rintro _ ⟨t, -, rfl⟩; exact pk_mem_Adm (hu t) (hd t)
  have m0 : pk (b r₀) ∈ (pk ∘ b) '' Icc r₀ r := ⟨r₀, left_mem_Icc.2 hr, rfl⟩
  have m1 : pk (b r) ∈ (pk ∘ b) '' Icc r₀ r := ⟨r, right_mem_Icc.2 hr, rfl⟩
  rcases to_of_not_mem H C (hu r) (hd r) h1 with ⟨V, v1, v2, v3, v4, v5⟩ | ⟨V, v1, v2, v3, v4, v5⟩
  · obtain ⟨U, u1, u2, u3, u4, u5⟩ := g0
    rcases contact H ((hB.union u1 ⟨_, m0, u3⟩).union v1 ⟨_, .inl m1, v3⟩) (.inr v4) (.inl (.inr u4)) (union_subset (union_subset hBA u2) v2)
      C.s0I C.t0I C.opening with (⟨t, ht, e⟩ | h) | h
    · exact (hn t ht).1 e
    · exact u5 h
    · exact v5 h
  · obtain ⟨U, u1, u2, u3, u4, u5⟩ := g1
    rcases contact H ((hB.union u1 ⟨_, m0, u3⟩).union v1 ⟨_, .inl m1, v3⟩) (.inl (.inr u4)) (.inr v4) (union_subset (union_subset hBA u2) v2)
      C.s1I C.t1I C.closing with (⟨t, ht, e⟩ | h) | h
    · exact (hn t ht).2 e
    · exact u5 h
    · exact v5 h

/-- **The first visit of an end after a visit of the closed cell.** -/
theorem first_end (H : Str a c) (C : Cell a.pos c.pos s₀ s₁ t₀ t₁) (hs : s₁ < 1) {b : ℝ → ℂ} (hb : Continuous b) {r₀ : ℝ}
    (h0 : pk (b r₀) ∈ closure (jordanIn (loop a.pos c.pos s₀ s₁ t₀ t₁))) (hu : ∀ r, b r ∉ upSet c.pos) (hd : ∀ r, b r ∉ downSet a.pos)
    (ht : Tendsto (Complex.re ∘ b) atTop atTop) : ∃ T ≥ r₀, (pk (b T) = lineArc a.pos s₀ ∨ pk (b T) = lineArc a.pos s₁) ∧
      ∀ r ∈ Icc r₀ T, pk (b r) ∈ closure (jordanIn (loop a.pos c.pos s₀ s₁ t₀ t₁)) := by
  have hcb : Continuous (pk ∘ b) := continuous_pk.comp hb
  have h1n : (1:ℂ) ∉ closure (jordanIn (loop a.pos c.pos s₀ s₁ t₀ t₁)) := by
    rw [InteractingSLE.WangWu.closure_jordanIn (H.jor C)]
    rintro (h | ⟨y, hy, e⟩ | ⟨y, hy, e⟩)
    · exact one_notMem_Diam (C.inside_Diam h)
    · have := lineArc_injOn H.la (C.sIcc hy) ⟨zero_le_one, le_rfl⟩ (e.trans lineArc_one.symm)
      linarith [hy.2]
    · have h1 := lineArc_injOn H.lc (C.tIcc hy) ⟨zero_le_one, le_rfl⟩ (e.trans lineArc_one.symm)
      have h2 : t₁ = 1 := le_antisymm C.t1 (h1 ▸ hy.2)
      have h3 := lineArc_injOn H.la C.s1I ⟨zero_le_one, le_rfl⟩ (by rw [C.closing, h2, lineArc_one, lineArc_one])
      linarith
  obtain ⟨R, hR, hRr⟩ : ∃ R, pk (b R) ∉ closure (jordanIn (loop a.pos c.pos s₀ s₁ t₀ t₁)) ∧ r₀ ≤ R :=
    ((((tendsto_pk_right (g := b) ht).eventually (isClosed_closure.isOpen_compl.mem_nhds h1n))).and (eventually_ge_atTop r₀)).exists
  set E : Set ℝ := Icc r₀ R ∩ ((pk ∘ b) ⁻¹' {lineArc a.pos s₀, lineArc a.pos s₁}) with hE
  have hEc : IsCompact E := isCompact_Icc.inter_right ((Set.toFinite _).isClosed.preimage hcb)
  obtain ⟨ρ, hρ, h2⟩ := leave H C hb hRr h0 hu hd hR
  obtain ⟨T, hT, hmin⟩ := hEc.exists_isLeast ⟨ρ, hρ, h2⟩
  refine ⟨T, hT.1.1, hT.2, fun r hr => ?_⟩
  by_contra hn
  obtain ⟨σ, hσ, h3⟩ := leave H C hb hr.1 h0 hu hd hn
  have h4 : T ≤ σ := hmin ⟨⟨hσ.1, hσ.2.trans (hr.2.trans hT.1.2)⟩, h3⟩
  have h5 : r = T := le_antisymm hr.2 (h4.trans hσ.2)
  rw [h5] at hn
  refine hn ?_
  rw [InteractingSLE.WangWu.closure_jordanIn (H.jor C)]
  rcases hT.2 with h | h
  · exact .inr (.inl ⟨s₀, left_mem_Icc.2 C.slt.le, h.symm⟩)
  · exact .inr (.inl ⟨s₁, right_mem_Icc.2 C.slt.le, (h : pk (b T) = _).symm⟩)

end IGBlueprint.Lib.N63_5Fin
