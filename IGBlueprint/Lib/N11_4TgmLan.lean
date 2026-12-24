import IGBlueprint.Lib.N11_4TgmStr

/-! # Node 11.4, `TrimLaneStep`: the lane of two chords, plane part

`Strip.strands`, `Strip.chord`: a chord between its flanks (`Strip`) has the strands and the banks which a lane asks for.
`lane_of_strips`: two such chords with the same ends (`Same`) and with flanks which match in order in a window `Z` make a lane over `Z`. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Tgm
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Tgb

variable {a b : ChordData} {e₀ e₁ : End} {g : Sph} {V₀ V₁ Sl Sl' A₀ : Set Sph} {A₁ : Side → Set Sph} {P P' : Side → ℝ → Sph} {s α β r s' α' β' r' : Side → ℝ}

theorem fin_side : Finite Side :=
  Finite.of_surjective (fun b : Bool => if b then Side.left else Side.right) fun s => by
    cases s
    · exact ⟨true, rfl⟩
    · exact ⟨false, rfl⟩

namespace Strip
variable (T : Strip a e₀ g V₀ V₁ Sl A₀ A₁ P s α β r)
include T

theorem mid_mem (t : Side) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) : α t + v * (β t - α t) ∈ Icc (α t) (β t) := by
  have := T.αβ t
  exact ⟨by nlinarith [hv.1], by nlinarith [hv.2]⟩

theorem sub_I {t : Side} {u : ℝ} (h : u ∈ Icc (α t) (β t)) : u ∈ Icc (0 : ℝ) 1 := ⟨(T.α0 t).le.trans h.1, h.2.trans (T.βI t).2⟩

theorem piece_comp {t : Side} {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ 1) : IsCompact (P t '' Icc x y) :=
  isCompact_Icc.image_of_continuousOn ((T.cont t).mono (Icc_subset_Icc hx hy))

theorem low_comp : IsCompact (low₀ A₀ P s α) := by
  have := fin_side
  have hc : IsClosed (IGBlueprint.halfᶜ : Set Sph) := N17_2Far.isOpen_half.isClosed_compl
  exact (T.comp₀.union (isCompact_iUnion fun t => T.piece_comp (T.s0 t) (T.αI t).2)).union
    ((isCompact_iUnion fun t => T.piece_comp le_rfl (T.αI t).2).inter_left hc)

theorem low_cases {p : Sph} (hp : p ∈ low₀ A₀ P s α) : p ∈ A₀ ∨ ∃ t, ∃ v ∈ Icc 0 (α t), P t v = p := by
  rcases hp with (hp | hp) | hp
  · exact Or.inl hp
  · obtain ⟨t, v, hv, e⟩ := mem_iUnion.1 hp
    exact Or.inr ⟨t, v, ⟨(T.s0 t).trans hv.1, hv.2⟩, e⟩
  · obtain ⟨t, v, hv, e⟩ := mem_iUnion.1 hp.2
    exact Or.inr ⟨t, v, hv, e⟩

theorem not_top {t t' : Side} {v : ℝ} (hv : v ∈ Icc 0 (β t)) : P t v ∉ A₁ t' := fun k => T.early t v hv (T.A₁V t' k)

theorem strands : Strands (low₀ A₀ P s α) (top₁ A₁ P β r) g (mid P α β) where
  cont t := (T.cont t).comp (by fun_prop) fun v hv => T.sub_I (T.mid_mem t hv)
  inj t := fun v hv w hw e => by
    have := T.inj t (T.sub_I (T.mid_mem t hv)) (T.sub_I (T.mid_mem t hw)) e
    exact mul_right_cancel₀ (sub_pos.2 (T.αβ t)).ne' (add_left_cancel this)
  half t := fun v hv => T.half t (T.sub_I (T.mid_mem t hv))
  base t := Or.inl (Or.inr (mem_iUnion.2 ⟨t, α t, ⟨(T.sα t).le, le_rfl⟩, by unfold mid; rw [zero_mul, add_zero]⟩))
  top t := Or.inr ⟨β t, ⟨le_rfl, (T.βr t).le⟩, by unfold mid; congr 1; ring⟩
  root t := by
    rw [T.side_eq]
    rintro p ⟨h1, h2⟩
    have e0 : mid P α β t 0 = P t (α t) := by unfold mid; rw [zero_mul, add_zero]
    show p = _
    rw [e0]
    rcases T.low_cases h2 with h2 | ⟨t', v, hv, rfl⟩
    · exact absurd (T.A₀V h2) (T.side_off h1)
    · rcases h1 with ⟨u, hu, e⟩ | h1
      · by_cases ht : t = t'
        · subst ht
          have : u = v := T.inj t ⟨(T.αI t).1.trans hu.1, hu.2.trans (T.r1 t)⟩ ⟨hv.1, hv.2.trans (T.αI t).2⟩ e
          subst this
          rw [le_antisymm hv.2 hu.1]
        · exact absurd e (T.cross t t' ht u ⟨hu.1, hu.2.trans (T.r1 t)⟩ v hv)
      · exact absurd h1 (T.not_top ⟨hv.1, hv.2.trans (T.αβ t').le⟩)
  inner t u hu := by
    have h1 := T.mid_mem t ⟨hu.1, hu.2.le⟩
    have h2 : α t + u * (β t - α t) < β t := by nlinarith [hu.2, T.αβ t]
    rintro (k | ⟨w, hw, e⟩)
    · exact T.not_top ⟨(T.sub_I h1).1, h1.2⟩ k
    · have := T.inj t ⟨(T.βI t).1.trans hw.1, hw.2.trans (T.r1 t)⟩ (T.sub_I h1) e
      linarith [hw.1]
  apart := by rw [T.side_eq, T.side_eq]; exact T.apart

/-- A point of the banks in the half plane lies on what is cut out. -/
theorem bank_cut {s₀ : Side} {p : Sph} (hp : p ∈ bank a.f s₀) (hh : p ∈ IGBlueprint.half) : p ∈ A₀ ∪ ⋃ t, (P t '' Icc (s t) (r t) ∪ A₁ t) := by
  by_contra k
  obtain ⟨_, ⟨y, -, rfl⟩, rfl⟩ := hp
  have hE := T.good.2.1
  have h1 : a.f (realPt y) ∈ closure a.region :=
    ((hE.2 _ (N9_8.realPt_mem_closure_half y)).mono subset_closure).mem_closure_image (N9_8.realPt_mem_closure_half y)
  obtain ⟨z, hz, e⟩ := T.region
  refine N11_4Sqi.out hE y ?_
  rw [e] at h1 ⊢
  have cC := isPreconnected_connectedComponentIn (F := IGBlueprint.half \ (A₀ ∪ ⋃ t, (P t '' Icc (s t) (r t) ∪ A₁ t))) (x := z)
  refine (cC.subset_closure (subset_insert (a.f (realPt y)) _) (insert_subset h1 subset_closure)).subset_connectedComponentIn (Or.inr (mem_connectedComponentIn hz)) ?_
    (mem_insert _ _)
  exact insert_subset ⟨hh, k⟩ (connectedComponentIn_subset _ _)

theorem cut_eq : IGBlueprint.half \ (low₀ A₀ P s α ∪ ⋃ t, laneSide (top₁ A₁ P β r) (mid P α β) t) = IGBlueprint.half \ (A₀ ∪ ⋃ t, (P t '' Icc (s t) (r t) ∪ A₁ t)) := by
  have sp := fun t => img_split (F := P t) (T.sα t).le ((T.αβ t).trans (T.βr t)).le
  ext p
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun k => h2 ?_⟩
    rcases k with k | k
    · exact Or.inl (Or.inl (Or.inl k))
    · obtain ⟨t, k⟩ := mem_iUnion.1 k
      rw [sp t] at k
      rcases k with (k | k) | k
      · exact Or.inl (Or.inl (Or.inr (mem_iUnion.2 ⟨t, k⟩)))
      · exact Or.inr (mem_iUnion.2 ⟨t, by rw [T.side_eq]; exact Or.inl k⟩)
      · exact Or.inr (mem_iUnion.2 ⟨t, by rw [T.side_eq]; exact Or.inr k⟩)
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun k => h2 ?_⟩
    rcases k with ((k | k) | k) | k
    · exact Or.inl k
    · obtain ⟨t, k⟩ := mem_iUnion.1 k
      exact Or.inr (mem_iUnion.2 ⟨t, Or.inl (by rw [sp t]; exact Or.inl k)⟩)
    · exact absurd h1 k.1
    · obtain ⟨t, k⟩ := mem_iUnion.1 k
      rw [T.side_eq] at k
      exact Or.inr (mem_iUnion.2 ⟨t, k.imp_left fun k => by rw [sp t]; exact Or.inr k⟩)

theorem chord (hg : g = e₁.turn (pt 0)) : LaneChord a e₀ e₁ (low₀ A₀ P s α) (top₁ A₁ P β r) (mid P α β) where
  good := T.good
  launch := Or.inl (Or.inl (T.SlA T.launch))
  goal := T.goal.trans hg
  tight := hg ▸ T.tight
  region := by rw [T.cut_eq]; exact T.region
  banks s₀ := by
    intro p hp
    have sp := fun t => img_split (F := P t) (T.sα t).le ((T.αβ t).trans (T.βr t)).le
    have low : ∀ t, p ∈ P t '' Icc (s t) (α t) → p ∈ low₀ A₀ P s α := fun t k => Or.inl (Or.inr (mem_iUnion.2 ⟨t, k⟩))
    rw [T.side_eq]
    rcases T.banks s₀ hp with (k | k) | k | k
    · exact Or.inl (Or.inl (Or.inl k))
    · by_cases hh : p ∈ IGBlueprint.half
      · obtain ⟨t, v, hv, e⟩ := mem_iUnion.1 k
        refine Or.inl ?_
        rcases T.bank_cut hp hh with h | h
        · exact Or.inl (Or.inl h)
        · obtain ⟨t', h⟩ := mem_iUnion.1 h
          rcases h with h | h
          · rw [sp t'] at h
            rcases h with h | ⟨u, hu, e'⟩
            · exact low t' h
            · have hu' : u ∈ Icc (α t') 1 := ⟨hu.1, hu.2.trans (T.r1 t')⟩
              by_cases ht : t' = t
              · subst ht
                have : u = v := T.inj t' ⟨(T.αI t').1.trans hu.1, hu'.2⟩ ⟨hv.1, hv.2.trans (T.αI t').2⟩ (e'.trans e.symm)
                subst this
                exact low t' ⟨u, ⟨(T.sα t').le.trans hu.1, hv.2⟩, e⟩
              · exact absurd (e'.trans e.symm) (T.cross t' t ht u hu' v hv)
          · exact absurd (e ▸ h) (T.not_top ⟨hv.1, hv.2.trans (T.αβ t).le⟩)
      · exact Or.inl (Or.inr ⟨hh, k⟩)
    · rw [sp] at k
      rcases k with k | k
      · exact Or.inl (low _ k)
      · exact Or.inr (Or.inl k)
    · exact Or.inr (Or.inr k)

end Strip

/-- Two pairs of flanks which agree near both ends. -/
structure Same (P P' : Side → ℝ → Sph) (s α β r s' α' β' r' : Side → ℝ) : Prop where
  low : ∀ t, P t '' Icc 0 (α t) = P' t '' Icc 0 (α' t)
  cut : ∀ t, P t '' Icc (s t) (α t) = P' t '' Icc (s' t) (α' t)
  atα : ∀ t, P t (α t) = P' t (α' t)
  high : ∀ t, P t '' Icc (β t) 1 = P' t '' Icc (β' t) 1
  cut' : ∀ t, P t '' Icc (β t) (r t) = P' t '' Icc (β' t) (r' t)
  atβ : ∀ t, P t (β t) = P' t (β' t)

theorem Same.symm (E : Same P P' s α β r s' α' β' r') : Same P' P s' α' β' r' s α β r :=
  ⟨fun t => (E.low t).symm, fun t => (E.cut t).symm, fun t => (E.atα t).symm, fun t => (E.high t).symm, fun t => (E.cut' t).symm, fun t => (E.atβ t).symm⟩

/-- The two flanks pass the same points in `Z`, in the same order. -/
def Match (Z : Set Sph) (F F' : ℝ → Sph) : Prop :=
  ∃ ψ : ℝ → ℝ, StrictMonoOn ψ (Icc 0 1) ∧ MapsTo ψ (Icc 0 1) (Icc 0 1) ∧ SurjOn ψ (Icc 0 1) (Icc 0 1) ∧ ∀ u ∈ Icc (0 : ℝ) 1, F u ∈ Z ∨ F' (ψ u) ∈ Z → F u = F' (ψ u)

/-- A matched point of the strand lies on the other strand. -/
theorem mid_match (T : Strip a e₀ g V₀ V₁ Sl A₀ A₁ P s α β r) (T' : Strip b e₀ g V₀ V₁ Sl' A₀ A₁ P' s' α' β' r')
    (E : Same P P' s α β r s' α' β' r') {t : Side} {u v : ℝ} (hu : u ∈ Icc (α t) (β t)) (hv : v ∈ Icc (0 : ℝ) 1) (e : P t u = P' t v) : v ∈ Icc (α' t) (β' t) := by
  have uI := T.sub_I hu
  refine ⟨le_of_not_gt fun k => ?_, le_of_not_gt fun k => ?_⟩
  · have h1 : P t u ∈ P t '' Icc 0 (α t) := by rw [E.low t, e]; exact ⟨v, ⟨hv.1, k.le⟩, rfl⟩
    obtain ⟨w, hw, e1⟩ := h1
    have := T.inj t ⟨hw.1, hw.2.trans (T.αI t).2⟩ uI e1
    have h2 : u = α t := le_antisymm (this ▸ hw.2) hu.1
    rw [h2, E.atα t] at e
    exact k.ne (T'.inj t hv (T'.αI t) e.symm)
  · have h1 : P t u ∈ P t '' Icc (β t) 1 := by rw [E.high t, e]; exact ⟨v, ⟨k.le, hv.2⟩, rfl⟩
    obtain ⟨w, hw, e1⟩ := h1
    have := T.inj t ⟨(T.βI t).1.trans hw.1, hw.2⟩ uI e1
    have h2 : u = β t := le_antisymm hu.2 (this ▸ hw.1)
    rw [h2, E.atβ t] at e
    exact k.ne' (T'.inj t hv (T'.βI t) e.symm)

/-- **The lane of two chords between their flanks.** -/
theorem lane_of_strips {Z : Set Sph} {h₀ h₁ : ℝ} (T : Strip a e₀ g V₀ V₁ Sl A₀ A₁ P s α β r) (T' : Strip b e₀ g V₀ V₁ Sl' A₀ A₁ P' s' α' β' r')
    (E : Same P P' s α β r s' α' β' r') (he : e₀ ≠ e₁) (hg : g = e₁.turn (pt 0)) (hl : a.launch = b.launch) (hm : (a.region ∩ b.region).Nonempty)
    (hZ : e₀.near h₀ ∪ e₁.near h₁ ⊆ Z ∪ V₀ ∪ V₁) (M : ∀ t, Match Z (P t) (P' t)) :
    Lane a b e₀ e₁ h₀ h₁ (low₀ A₀ P s α) (top₁ A₁ P β r) (mid P α β) (mid P' α' β') := by
  have K0 : low₀ A₀ P' s' α' = low₀ A₀ P s α := by unfold low₀; simp only [E.low, E.cut]
  have K1 : top₁ A₁ P' β' r' = top₁ A₁ P β r := by unfold top₁; funext t; rw [E.cut']
  have inZ : ∀ t u, u ∈ Icc (α t) (β t) → P t u ∈ e₀.near h₀ ∪ e₁.near h₁ → P t u ∈ Z := fun t u hu k => by
    rcases hZ k with (k | k) | k
    · exact k
    · exact absurd k (T.late t u ⟨hu.1, (T.sub_I hu).2⟩)
    · exact absurd k (T.early t u ⟨(T.sub_I hu).1, hu.2⟩)
  have inZ' : ∀ t u, u ∈ Icc (α' t) (β' t) → P' t u ∈ e₀.near h₀ ∪ e₁.near h₁ → P' t u ∈ Z := fun t u hu k => by
    rcases hZ k with (k | k) | k
    · exact k
    · exact absurd k (T'.late t u ⟨hu.1, (T'.sub_I hu).2⟩)
    · exact absurd k (T'.early t u ⟨(T'.sub_I hu).1, hu.2⟩)
  refine ⟨he, T.low_comp, fun t => (T.comp₁ t).union (T.piece_comp (T.βI t).1 (T.r1 t)), ?_, T.conn, fun t => hg ▸ Or.inl (T.gA t), hg ▸ T.strands, ?_, T.chord hg, ?_, hl, hm,
    fun t => ?_, fun t => ?_, fun t => ?_, fun t u hu v hv u' hu' v' hv' zu zv eu ev huv => ?_⟩
  · have : low₀ A₀ P s α ∪ halfᶜ = A₀ ∪ (⋃ t, P t '' Icc (s t) (α t)) ∪ halfᶜ := by
      unfold low₀; ext p; simp only [mem_union, mem_inter_iff]; tauto
    rw [this]; exact T.hang
  · have := T'.strands; rw [K0, K1] at this; exact hg ▸ this
  · have := T'.chord hg; rw [K0, K1] at this; exact this
  · unfold mid; rw [zero_mul, zero_mul, add_zero, add_zero]; exact E.atα t
  · unfold mid; rw [one_mul, one_mul, add_sub_cancel, add_sub_cancel]; exact E.atβ t
  · obtain ⟨ψ, h1, h2, h3, h4⟩ := M t
    rw [mid_image T.αβ, mid_image T'.αβ]
    ext p
    constructor
    · rintro ⟨⟨u, hu, rfl⟩, k⟩
      have e := h4 u (T.sub_I hu) (Or.inl (inZ t u hu k))
      exact ⟨⟨ψ u, mid_match T T' E hu (h2 (T.sub_I hu)) e, e.symm⟩, k⟩
    · rintro ⟨⟨v, hv, rfl⟩, k⟩
      obtain ⟨u, hu, rfl⟩ := h3 (T'.sub_I hv)
      have e := h4 u hu (Or.inr (inZ' t _ hv k))
      exact ⟨⟨u, mid_match T' T E.symm hv hu e.symm, e⟩, k⟩
  · obtain ⟨ψ, h1, h2, h3, h4⟩ := M t
    have U := T.mid_mem t hu
    have V := T.mid_mem t hv
    have U' := T'.mid_mem t hu'
    have V' := T'.mid_mem t hv'
    have e1 := T'.inj t (h2 (T.sub_I U)) (T'.sub_I U') ((h4 _ (T.sub_I U) (Or.inl (inZ t _ U zu))).symm.trans eu)
    have e2 := T'.inj t (h2 (T.sub_I V)) (T'.sub_I V') ((h4 _ (T.sub_I V) (Or.inl (inZ t _ V zv))).symm.trans ev)
    have lt : α t + u * (β t - α t) < α t + v * (β t - α t) := by nlinarith [T.αβ t]
    have := h1 (T.sub_I U) (T.sub_I V) lt
    rw [e1, e2] at this
    nlinarith [T'.αβ t]

end IGBlueprint.Lib.N11_4Tgm
