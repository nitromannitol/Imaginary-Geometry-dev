import IGBlueprint.Lib.N77_5FinPrdFlwWix
import IGBlueprint.Lib.N77_5Second

/-!
# 77.5, the law given the first path: the big lens

`contact_cases`, `Win.side`: a common point of the lift and its next sheet is an end, or two times of the path on the same side of the
two tips. `big_spans`: the two walls of the big lens contain both tips. `rest_spans`: the walls of any other lens are on one stub.
`restStep`: hence the second geometric part.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N77_5FinPrd.Flw

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N77_5FinPrd IGBlueprint.Lib.N29_5Fin
open IGBlueprint.Lib.N77_5Second (Span exists_span between_span wall_disjoint openTrace_closure triple_of room_closed)

local notation "𝕀" => unitInterval

variable {a b : Passage} {A D X Y : Curve} {α β : ℝ} {l l' : Lens}

theorem gg_next {u : ℝ} (hu : u ∈ 𝕀) : gg (a.translate 1) u = gg a u := by
  rcases Icc_cases hu with rfl | rfl | h
  · rw [gg_zero, gg_zero]
  · rw [gg_one, gg_one]
  · rw [gg_mid h, gg_mid h]
    exact congrArg pt (N77_5Tips.exp_deck 1 _)

theorem contact_cases {u v : ℝ} (hu : u ∈ 𝕀) (hv : v ∈ 𝕀) (h : pt (lineArc a.pos u) = pt (lineArc (a.translate 1).pos v)) :
    (u = 0 ∧ v = 0) ∨ (u = 1 ∧ v = 1) ∨ u ≠ v ∧ gg a u = gg a v := by
  have hg : gg a u = gg a v := by rw [← gg_next hv]; exact congrArg expPacked h
  by_cases huv : u = v
  · subst huv
    rcases Icc_cases hu with rfl | rfl | h1
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr (.inl ⟨rfl, rfl⟩)
    · have h2 := OnePoint.coe_injective h
      rw [lineArc_mid h1, lineArc_mid h1] at h2
      have h3 : a.pos (lt u) = deck 1 (a.pos (lt u)) := pk_injective h2
      have h4 := congrArg Complex.im h3
      simp only [deck, fullTurn, Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.I_im, Complex.I_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.intCast_re, Complex.intCast_im] at h4
      norm_num at h4
  · exact .inr (.inr ⟨huv, hg⟩)

/-- **Contacts lie on one side of the tips.** -/
theorem Win.side (W : Win A D X a α β) {u v : ℝ} (hu : u ∈ 𝕀) (hv : v ∈ 𝕀) (h : pt (lineArc a.pos u) = pt (lineArc (a.translate 1).pos v)) :
    (u < α ∧ v < α) ∨ (β < u ∧ β < v) := by
  rcases contact_cases hu hv h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h1, h2⟩
  · exact .inl ⟨W.hα.1, W.hα.1⟩
  · exact .inr ⟨W.hβ.2, W.hβ.2⟩
  · rcases lt_or_gt_of_ne h1 with h3 | h3
    · exact (W.split u hu v hv h3 h2).imp (fun h => ⟨h3.trans h, h⟩) fun h => ⟨h, h.trans h3⟩
    · exact (W.split v hv u hu h3 h2.symm).imp (fun h => ⟨h, h3.trans h⟩) fun h => ⟨h.trans h3, h⟩

/-- A lens with its two walls on the lift and its next sheet. -/
structure Walls (a : Passage) (l : Lens) (s t s' t' : ℝ) : Prop where
  one : Span l a s t
  two : Span l (a.translate 1) s' t'

theorem walls_exist (ha : a.line) (hl : l.incident a (a.translate 1)) : ∃ s t s' t', Walls a l s t s' t' := by
  obtain ⟨s, t, h⟩ := exists_span hl.1 ha hl.2.2.1
  obtain ⟨s', t', h'⟩ := exists_span hl.1 (N77_5Second.line_translate ha 1) hl.2.2.2.1
  exact ⟨s, t, s', t', h, h'⟩

variable {s t s' t' : ℝ}

theorem Walls.entry (w : Walls a l s t s' t') : pt (lineArc a.pos s) = pt (lineArc (a.translate 1).pos s') := w.one.entry.symm.trans w.two.entry
theorem Walls.exit (w : Walls a l s t s' t') : pt (lineArc a.pos t) = pt (lineArc (a.translate 1).pos t') := w.one.exit.symm.trans w.two.exit

/-- The boundary of the half-plane goes to the two walls. -/
theorem wall_point (ha : a.line) (hl : l.incident a (a.translate 1)) (w : Walls a l s t s' t') {z : Sph} (hz : z ∈ closure half) (hn : z ∉ half) :
    (∃ u ∈ Icc s t, l.chart z = pt (lineArc a.pos u) ∧ (z ≠ pt 0 → z ≠ pole → u ∈ Ioo s t)) ∨
      ∃ u ∈ Ioo s' t', l.chart z = pt (lineArc (a.translate 1).pos u) := by
  rcases N7_3Fin.closed_cases hz with h | rfl | ⟨x, rfl⟩
  · exact absurd h hn
  · exact .inl ⟨t, ⟨w.one.lt.le, le_rfl⟩, w.one.exit, fun _ h => absurd rfl h⟩
  · rcases lt_trichotomy x 0 with h | h | h
    · right
      have h1 : l.chart (realPt x) ∈ (((a.translate 1).packedLine.between l.entry l.exit)).openTrace := by
        rw [hl.2.2.2.2.2]
        exact ⟨realPt x, ⟨x, by simp [Side.ray, Side.sign, h], rfl⟩, rfl⟩
      rw [(between_span (N77_5Second.line_translate ha 1) w.two).2] at h1
      obtain ⟨_, ⟨u, hu, rfl⟩, e⟩ := h1
      exact ⟨u, hu, e.symm⟩
    · subst h
      exact .inl ⟨s, ⟨le_rfl, w.one.lt.le⟩, w.one.entry, fun h _ => absurd rfl h⟩
    · left
      have h1 : l.chart (realPt x) ∈ ((a.packedLine.between l.entry l.exit)).openTrace := by
        rw [hl.2.2.2.2.1]
        exact ⟨realPt x, ⟨x, by simp [Side.ray, Side.sign, h], rfl⟩, rfl⟩
      rw [(between_span ha w.one).2] at h1
      obtain ⟨_, ⟨u, hu, rfl⟩, e⟩ := h1
      exact ⟨u, Ioo_subset_Icc_self hu, e.symm, fun _ _ => hu⟩

/-- The closed lens on the sphere. -/
theorem closure_phys (ha : a.line) (hl : l.incident a (a.translate 1)) : closure (pt '' l.physical) = lensMap l '' closure half := by
  have hc := lens_cont ha hl
  have e : pt '' l.physical = lensMap l '' half := by
    have h1 : l.chart '' half = l.room := by
      refine Subset.antisymm (image_subset_iff.2 hl.1.2.1) ?_
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨z, hz, e⟩ := hl.1.1.2.2.1.surjOn (show pt y ∈ onSphere l.dom from ⟨y, hy, rfl⟩)
      obtain ⟨y', -, e'⟩ := hl.1.2.1 hz
      refine ⟨z, hz, ?_⟩
      have h2 : unpack (l.chart z) = y := OnePoint.coe_injective e
      rw [← e', N29_5.unpack_packed] at h2
      rw [← e', h2]
    show _ = (expPacked ∘ l.chart) '' half
    rw [image_comp, h1]
    unfold Lens.physical Lens.room
    rw [image_image, image_image]
    exact image_congr fun y _ => (N34_3.expPacked_packed_gap y).symm
  refine Subset.antisymm ?_ ?_
  · rw [e]
    exact closure_minimal (image_mono subset_closure) (isClosed_closure.isCompact.image_of_continuousOn hc).isClosed
  · rw [e]; exact hc.image_closure

/-- **The walls of the big lens contain both tips.** -/
theorem big_spans (W : Win A D X a α β) (h : orderedLifts a b (X, Y)) (hl : l.incident a (a.translate 1))
    (hA : A.finish ∈ closure (pt '' l.physical)) (w : Walls a l s t s' t') : (s < α ∧ β < t) ∧ s' < α ∧ β < t' := by
  have ha := W.lifts.1
  rw [closure_phys ha hl] at hA
  obtain ⟨z, hz, e⟩ := hA
  have hαI : α ∈ 𝕀 := Ioo_subset_Icc_self W.hα
  have hn : z ∉ half := fun hh => half_off h hl hh (by rw [e, ← W.tipA]; exact gg_mem W.lifts hαI)
  have s1 := W.side w.one.s0 w.two.s0 w.entry
  have s2 := W.side w.one.t1 w.two.t1 w.exit
  have hsα : ∀ u ∈ 𝕀, gg a u = A.finish → u = α := by
    intro u hu e'
    by_contra hne
    rw [← W.tipA] at e'
    rcases lt_or_gt_of_ne hne with h3 | h3
    · exact (W.split u hu α hαI h3 e').elim (lt_irrefl _) fun h4 => absurd (h4.trans h3) (not_lt.2 W.lt.le)
    · exact (W.split α hαI u hu h3 e'.symm).elim (fun h4 => absurd h4 (not_lt.2 h3.le)) fun h4 => absurd h4 (not_lt.2 W.lt.le)
  have hI : ∀ u, u ∈ Icc s t → u ∈ 𝕀 := fun u hu => ⟨w.one.s0.1.trans hu.1, hu.2.trans w.one.t1.2⟩
  have hI' : ∀ u, u ∈ Icc s' t' → u ∈ 𝕀 := fun u hu => ⟨w.two.s0.1.trans hu.1, hu.2.trans w.two.t1.2⟩
  have hαβ := W.lt
  rcases wall_point ha hl w hz hn with ⟨u, hu, e1, -⟩ | ⟨u, hu, e1⟩
  · have h1 : u = α := hsα u (hI u hu) (by rw [← e]; exact (congrArg expPacked e1).symm)
    subst h1
    have h2 : s < u ∧ s' < u := s1.resolve_right fun h => not_lt.2 hu.1 (hαβ.trans h.1)
    have h3 : β < t ∧ β < t' := s2.resolve_left fun h => not_lt.2 hu.2 h.1
    exact ⟨⟨h2.1, h3.1⟩, h2.2, h3.2⟩
  · have h0 := hI' u (Ioo_subset_Icc_self hu)
    have h1 : u = α := hsα u h0 (by rw [← gg_next h0, ← e]; exact (congrArg expPacked e1).symm)
    subst h1
    have h2 : s < u ∧ s' < u := s1.resolve_right fun h => not_lt.2 hu.1.le (hαβ.trans h.2)
    have h3 : β < t ∧ β < t' := s2.resolve_left fun h => not_lt.2 hu.2.le h.2
    exact ⟨⟨h2.1, h3.1⟩, h2.2, h3.2⟩

/-- **The walls of another lens are on one stub.** -/
theorem rest_spans (W : Win A D X a α β) (h : orderedLifts a b (X, Y)) (hl : l.incident a (a.translate 1)) (hl' : l'.incident a (a.translate 1))
    (hne : l'.dom ≠ l.dom) (w : Walls a l s t s' t') (hb : (s < α ∧ β < t) ∧ s' < α ∧ β < t') {u v u' v' : ℝ} (w' : Walls a l' u v u' v') :
    (v ≤ s ∧ v < α ∧ v' < α) ∨ (t ≤ u ∧ β < u ∧ β < u') := by
  have ha := W.lifts.1
  obtain ⟨T, hab, -⟩ := triple_of h
  have hcr := (N77_1Fin.clauses h).2.2.1
  have wo : ∀ m : Lens, m.incident a (a.translate 1) → (a.packedLine.between m.entry m.exit).openTrace ⊆ closure m.room := fun m hm => by
    rw [hm.2.2.2.2.1]; exact openTrace_closure hm.1 _
  have T' := (triple_of (N77_1Fin.clauses h).2.1).1
  have h1 := wall_disjoint T' hab hl hl' (fun e => hne (TopologicalSpace.Opens.ext e.symm)) a (.inl rfl) w.one w'.one (wo l hl) (wo l' hl')
    (hcr l hl) (hcr l' hl')
  have hαβ := W.lt
  rcases h1 with h1 | h1
  · right
    have h2 := (W.side w'.one.s0 w'.two.s0 w'.entry).resolve_left fun h => not_lt.2 h1 (h.1.trans (hαβ.trans hb.1.2))
    exact ⟨h1, h2⟩
  · left
    have h2 := (W.side w'.one.t1 w'.two.t1 w'.exit).resolve_right fun h => not_lt.2 h1 (hb.1.1.trans (hαβ.trans h.1))
    exact ⟨h1, h2⟩

/-- **2. Rest.** -/
theorem restStep : RestStep := by
  intro A D X l hd hh hl
  obtain ⟨-, j, Y, hk⟩ := id hh
  have h := hk.2.2.2.2.2.2.2
  obtain ⟨α, β, W⟩ := win_exists hd hh h.1
  have ha := W.lifts.1
  obtain ⟨s, t, s', t', w⟩ := walls_exist ha hl.1
  have hb := big_spans W h hl.1 hl.2 w
  have hαI : α ∈ 𝕀 := Ioo_subset_Icc_self W.hα
  have hβI : β ∈ 𝕀 := Ioo_subset_Icc_self W.hβ
  have ho : ∀ m : Lens, Inc X m → IsOpen (pt '' m.physical) := fun m hm => by
    unfold Lens.physical
    exact OnePoint.isOpenEmbedding_coe.isOpenMap _ (Complex.isOpenMap_exp _ m.dom.isOpen)
  have hoff : ∀ m : Lens, Inc X m → ∀ p ∈ pt '' m.physical, p ∉ X.trace := by
    rintro m hm _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩ hp
    have hc := N77_2Fin.core_of_ordered h
    obtain ⟨r, hr⟩ := N77_5Tips.mem_trace_lift (N77_5Tips.properLine_of_line ha) h.1.2 (Complex.exp_ne_zero _) hp
    exact (bijOn_gap hc.lf (N77_1Fin.Lin.below hc)).mapsTo (N77_1Fin.Lin.dom_sub hm hy) (mem_insert_of_mem _ ⟨_, ⟨r, rfl⟩, hr⟩)
  constructor
  · -- both tips are on the boundary
    have key : ∀ r ∈ Ioo s t, gg (heldLift X) r ∈ frontier (pt '' l.physical) := by
      intro r hr
      have hrI : r ∈ 𝕀 := ⟨w.one.s0.1.trans hr.1.le, hr.2.le.trans w.one.t1.2⟩
      rw [(ho l hl.1).frontier_eq]
      refine ⟨?_, fun h1 => hoff l hl.1 _ h1 (gg_mem W.lifts hrI)⟩
      have h1 : pt (lineArc (heldLift X).pos r) ∈ ((heldLift X).packedLine.between l.entry l.exit).openTrace := by
        rw [(between_span ha w.one).2]; exact ⟨_, ⟨r, hr, rfl⟩, rfl⟩
      rw [hl.1.2.2.2.2.1] at h1
      obtain ⟨_, ⟨x, -, rfl⟩, e⟩ := h1
      rw [closure_phys ha hl.1]
      exact ⟨realPt x, N7_3Fin.realPt_mem x, congrArg expPacked e⟩
    have hαβ := W.lt
    rintro (h1 | h1)
    · exact not_le.2 hαβ ((W.inner β hβI).1 (h1 (key β ⟨hb.1.1.trans hαβ, hb.1.2⟩)))
    · exact not_le.2 hαβ ((W.outer α hαI).1 (h1 (key α ⟨hb.1.1, hαβ.trans hb.1.2⟩)))
  · intro l' hl' hne
    obtain ⟨u, v, u', v', w'⟩ := walls_exist ha hl'
    have hF : ∀ p ∈ frontier (pt '' l'.physical), (∃ r ∈ Icc u v, p = gg (heldLift X) r) ∨ ∃ r ∈ Ioo u' v', p = gg (heldLift X) r := by
      intro p hp
      rw [(ho l' hl').frontier_eq, closure_phys ha hl'] at hp
      obtain ⟨⟨z, hz, rfl⟩, hp⟩ := hp
      have hn : z ∉ half := fun hh => hp (by
        obtain ⟨y, hy, e⟩ := hl'.1.2.1 hh
        exact ⟨_, ⟨y, hy, rfl⟩, by show _ = expPacked (l'.chart z); rw [← e, N34_3.expPacked_packed_gap]⟩)
      rcases wall_point ha hl' w' hz hn with ⟨r, hr, e, -⟩ | ⟨r, hr, e⟩
      · exact .inl ⟨r, hr, congrArg expPacked e⟩
      · refine .inr ⟨r, hr, ?_⟩
        rw [← gg_next ⟨w'.two.s0.1.trans hr.1.le, hr.2.le.trans w'.two.t1.2⟩]; exact congrArg expPacked e
    have hI : ∀ r ∈ Icc u v, r ∈ 𝕀 := fun r hr => ⟨w'.one.s0.1.trans hr.1, hr.2.trans w'.one.t1.2⟩
    have hI' : ∀ r ∈ Ioo u' v', r ∈ 𝕀 := fun r hr => ⟨w'.two.s0.1.trans hr.1.le, hr.2.le.trans w'.two.t1.2⟩
    rcases rest_spans W h hl.1 hl' hne w hb w' with ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩
    · left
      intro p hp
      rcases hF p hp with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
      · exact (W.inner r (hI r hr)).2 (hr.2.trans h1.le)
      · exact (W.inner r (hI' r hr)).2 (hr.2.le.trans h2.le)
    · right
      intro p hp
      rcases hF p hp with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
      · exact (W.outer r (hI r hr)).2 (h1.le.trans hr.1)
      · exact (W.outer r (hI' r hr)).2 (h2.le.trans hr.1.le)

end IGBlueprint.Lib.N77_5FinPrd.Flw
