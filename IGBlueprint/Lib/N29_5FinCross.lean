import IGBlueprint.Lib.N29_5FinCell

/-!
# Node 29.5: a middle line traverses every cell exactly once

For three ordered lines `f ≤ k ≤ g` and a cell of `f, g` the middle line passes through the opening
and then through the closing (`Cell.exists_times`), it is in the closed cell exactly between these two
times (`Cell.mem_iff`), and it enters the open cell when it shares no arc with `f` or `g`
(`Cell.enters`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open InteractingSLE.WangWu (jordanIn jordanOut)

namespace IGBlueprint.Lib.N29_5Fin

open IGBlueprint N29_1

variable {f g k : ℝ → ℂ} {s₀ s₁ t₀ t₁ : ℝ}

/-- Two points of a closed Jordan disk are joined in it off any third boundary point. -/
theorem bridge {J : Set ℂ} (hJ : LQGMetric.JordanMap.IsJordanCurve J) {p q x : ℂ}
    (hp : p ∈ closure (jordanIn J)) (hq : q ∈ closure (jordanIn J)) (hx : x ∈ J) (hxp : x ≠ p)
    (hxq : x ≠ q) : ∃ P : Set ℂ, IsPathConnected P ∧ p ∈ P ∧ q ∈ P ∧ x ∉ P ∧
      P ⊆ closure (jordanIn J) := by
  obtain ⟨h, hs, hb⟩ := InteractingSLE.WangWu.exists_homeomorph_jordanIn hJ
  have hcl : h '' closedBall 0 1 = closure (jordanIn J) := by
    rw [InteractingSLE.WangWu.closure_jordanIn hJ, ← ball_union_sphere, image_union, hs, hb]
  rw [← hcl] at hp hq ⊢
  rw [← hs] at hx
  obtain ⟨p', hp', rfl⟩ := hp
  obtain ⟨q', hq', rfl⟩ := hq
  obtain ⟨x', hx', rfl⟩ := hx
  have hconv := convex_closedBall (0 : ℂ) 1
  refine ⟨h '' segment ℝ p' q', ((convex_segment p' q').isPathConnected
    ⟨p', left_mem_segment ℝ p' q'⟩).image' h.continuous.continuousOn,
    ⟨p', left_mem_segment ℝ p' q', rfl⟩, ⟨q', right_mem_segment ℝ p' q', rfl⟩, ?_,
    image_mono (hconv.segment_subset hp' hq')⟩
  rintro ⟨y, hy, he⟩
  obtain rfl := h.injective he
  have hne1 : y ≠ p' := fun h' => hxp (by rw [h'])
  have hne2 : y ≠ q' := fun h' => hxq (by rw [h'])
  have ho := mem_openSegment_of_ne_left_right hne1.symm hne2.symm hy
  have hpq : p' ≠ q' := by
    rintro rfl
    rw [segment_same] at hy
    exact hne1 hy
  have h2 := (strictConvex_closedBall ℝ (0 : ℂ) 1) hp' hq' hpq
  obtain ⟨a, b, ha, hb', hab, rfl⟩ := ho
  have h3 := h2 ha hb' hab
  rw [interior_closedBall _ one_ne_zero, mem_ball_zero_iff] at h3
  rw [mem_sphere_zero_iff_norm] at hx'
  linarith

theorem contact_lt_iff (hf : ProperLine f) (hg : ProperLine g) (hfg : Below f g) {s s' t t' : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (ht' : t' ∈ Icc (0 : ℝ) 1) (h1 : lineArc f s = lineArc g s') (h2 : lineArc f t = lineArc g t') :
    s < t ↔ s' < t' := by
  refine ⟨contact_lt hf hg hfg hs hs' ht ht' h1 h2, fun h => ?_⟩
  rcases lt_trichotomy s t with h3 | h3 | h3
  · exact h3
  · subst h3
    exact absurd (lineArc_injOn hg hs' ht' (h1.symm.trans h2)) h.ne
  · exact absurd (contact_lt hf hg hfg ht ht' hs hs' h2 h1 h3) (not_lt.2 h.le)

theorem contact_le_iff (hf : ProperLine f) (hg : ProperLine g) (hfg : Below f g) {s s' t t' : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (ht' : t' ∈ Icc (0 : ℝ) 1) (h1 : lineArc f s = lineArc g s') (h2 : lineArc f t = lineArc g t') :
    s ≤ t ↔ s' ≤ t' := by
  rw [← not_lt, ← not_lt, contact_lt_iff hf hg hfg ht ht' hs hs' h2 h1]

/-- A contact of the outer lines is a point of the middle line. -/
theorem middle_contact (hf : ProperLine f) (hk : ProperLine k) (hg : ProperLine g) (h1 : Below f k)
    (h2 : Below k g) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (h : lineArc f s = lineArc g t) : ∃ σ ∈ Icc (0 : ℝ) 1, lineArc k σ = lineArc f s := by
  rcases Icc_cases hs with rfl | rfl | hs'
  · exact ⟨0, hs, by rw [lineArc_zero, lineArc_zero]⟩
  · exact ⟨1, hs, by rw [lineArc_one, lineArc_one]⟩
  · have ht' : t ∈ Ioo (0 : ℝ) 1 := mem_Ioo_of_Diam ht (h ▸ lineArc_mem hs')
    have e : f (lt s) = g (lt t) := by
      rw [lineArc_mid hs', lineArc_mid ht'] at h; exact pk_injective h
    obtain ⟨x, hx⟩ := mem_range_of_notMem hk (h1.down hf (lt s)) (by rw [e]; exact h2.up hg (lt t))
    obtain ⟨σ, hσ, rfl⟩ := exists_lt x
    exact ⟨σ, Ioo_subset_Icc_self hσ, by rw [lineArc_mid hσ, lineArc_mid hs', hx]⟩

namespace Cell

variable (h : Cell f g s₀ s₁ t₀ t₁) (hf : ProperLine f) (hk : ProperLine k) (hg : ProperLine g)
  (h1 : Below f k) (h2 : Below k g)

include h hf hk hg h1 h2 in
/-- The middle line passes through the opening and then through the closing. -/
theorem exists_times : ∃ σ₀ σ₁, σ₀ ∈ Icc (0 : ℝ) 1 ∧ σ₁ ∈ Icc (0 : ℝ) 1 ∧ σ₀ < σ₁ ∧
    lineArc k σ₀ = lineArc f s₀ ∧ lineArc k σ₁ = lineArc f s₁ := by
  obtain ⟨σ₀, a1, a2⟩ := middle_contact hf hk hg h1 h2 h.s0I h.t0I h.opening
  obtain ⟨σ₁, b1, b2⟩ := middle_contact hf hk hg h1 h2 h.s1I h.t1I h.closing
  exact ⟨σ₀, σ₁, a1, b1, contact_lt hf hk h1 h.s0I a1 h.s1I b1 a2.symm b2.symm h.slt, a2, b2⟩

include h hf hg in
theorem closed_adm (h2 : Below f g) : closure (jordanIn (loop f g s₀ s₁ t₀ t₁)) ⊆ Adm f g := by
  rw [InteractingSLE.WangWu.closure_jordanIn (h.jordan hf hg)]
  refine union_subset (fun w hw => ?_) (h.loop_adm hf hg h2)
  obtain ⟨z, hz, rfl⟩ := h.inside_gap hf hg h2 hw
  exact pk_mem_Adm ((mem_closure_downSet hg).1 (subset_closure hz.2))
    ((mem_closure_upSet hf).1 (subset_closure hz.1))

include h hf hk hg h1 h2 in
/-- The middle line cannot be in the closed cell on both sides of a contact on its boundary. -/
theorem no_jump {p r q : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1) (hpr : p < r)
    (hrq : r < q) (hpJ : lineArc k p ∈ closure (jordanIn (loop f g s₀ s₁ t₀ t₁)))
    (hqJ : lineArc k q ∈ closure (jordanIn (loop f g s₀ s₁ t₀ t₁)))
    (hrJ : lineArc k r ∈ loop f g s₀ s₁ t₀ t₁) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) (hrs : lineArc k r = lineArc f s) (hrt : lineArc k r = lineArc g t) :
    False := by
  have hr : r ∈ Ioo (0 : ℝ) 1 := ⟨hp.1.trans_lt hpr, hrq.trans_le hq.2⟩
  have hrI := Ioo_subset_Icc_self hr
  have hki := lineArc_injOn hk
  obtain ⟨P, hP, hpP, hqP, hrP, hPJ⟩ := bridge (h.jordan hf hg) hpJ hqJ hrJ
    (fun e => hpr.ne' (hki hrI hp e)) (fun e => hrq.ne (hki hrI hq e))
  have hs' := mem_Ioo_of_Diam hs (hrs ▸ lineArc_mem hr)
  have ht' := mem_Ioo_of_Diam ht (hrt ▸ lineArc_mem hr)
  have hW := ((pathConnected_arc hk le_rfl hp.1 hp.2).union hP
    ⟨_, ⟨p, right_mem_Icc.2 hp.1, rfl⟩, hpP⟩).union (pathConnected_arc hk hq.1 hq.2 le_rfl)
      ⟨_, Or.inr hqP, ⟨q, left_mem_Icc.2 hq.2, rfl⟩⟩
  have hA : ∀ t ∈ Icc (0 : ℝ) 1, lineArc k t ∈ Adm f g := fun t ht => arc_mem_Adm hk h1 h2 ht
  have key := hit hf hg hW (Or.inl (Or.inl ⟨0, left_mem_Icc.2 hp.1, lineArc_zero⟩))
    (Or.inr ⟨1, right_mem_Icc.2 hq.2, lineArc_one⟩) (by
      rintro w ((⟨x, hx, rfl⟩ | hx) | ⟨x, hx, rfl⟩)
      · exact hA x ⟨hx.1, hx.2.trans hp.2⟩
      · exact h.closed_adm hf hg (h1.trans h2) (hPJ hx)
      · exact hA x ⟨hq.1.trans hx.1, hx.2⟩) (z := k (lt r))
    ⟨lt s, by rw [lineArc_mid hr, lineArc_mid hs'] at hrs; exact (pk_injective hrs).symm⟩
    ⟨lt t, by rw [lineArc_mid hr, lineArc_mid ht'] at hrt; exact (pk_injective hrt).symm⟩
  rw [← lineArc_mid hr] at key
  rcases key with (⟨x, hx, he⟩ | hx) | ⟨x, hx, he⟩
  · exact absurd (hki ⟨hx.1, hx.2.trans hp.2⟩ hrI he) (hx.2.trans_lt hpr).ne
  · exact hrP hx
  · exact absurd (hki ⟨hq.1.trans hx.1, hx.2⟩ hrI he) (hrq.trans_le hx.1).ne'

variable {σ₀ σ₁ : ℝ} (hσ₀ : σ₀ ∈ Icc (0 : ℝ) 1) (hσ₁ : σ₁ ∈ Icc (0 : ℝ) 1) (hσ : σ₀ < σ₁)
  (e0 : lineArc k σ₀ = lineArc f s₀) (e1 : lineArc k σ₁ = lineArc f s₁)

include h in
theorem open_mem : lineArc f s₀ ∈ loop f g s₀ s₁ t₀ t₁ := Or.inl ⟨s₀, left_mem_Icc.2 h.slt.le, rfl⟩

include h in
theorem close_mem : lineArc f s₁ ∈ loop f g s₀ s₁ t₀ t₁ := Or.inl ⟨s₁, right_mem_Icc.2 h.slt.le, rfl⟩

include h hf hg in
theorem loop_closure : loop f g s₀ s₁ t₀ t₁ ⊆ closure (jordanIn (loop f g s₀ s₁ t₀ t₁)) := fun _ hw =>
  InteractingSLE.WangWu.mem_closure_jordanIn (h.jordan hf hg) hw

include h hf hk hg h1 h2 hσ₀ hσ₁ hσ e0 e1 in
theorem mem_times {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1)
    (hJ : lineArc k τ ∈ closure (jordanIn (loop f g s₀ s₁ t₀ t₁))) : τ ∈ Icc σ₀ σ₁ := by
  constructor
  · by_contra hn
    exact h.no_jump hf hk hg h1 h2 hτ hσ₁ (not_le.1 hn) hσ hJ
      (e1 ▸ h.loop_closure hf hg h.close_mem) (e0 ▸ h.open_mem) h.s0I h.t0I e0 (e0.trans h.opening)
  · by_contra hn
    exact h.no_jump hf hk hg h1 h2 hσ₀ hτ hσ (not_le.1 hn)
      (e0 ▸ h.loop_closure hf hg h.open_mem) hJ (e1 ▸ h.close_mem) h.s1I h.t1I e1 (e1.trans h.closing)

include h hg in
/-- Two cells with overlapping intervals coincide. -/
theorem eq_of_overlap {s₀' s₁' t₀' t₁' : ℝ} (h' : Cell f g s₀' s₁' t₀' t₁')
    (ha : s₀' < s₁) (hb : s₀ < s₁') : s₀ = s₀' ∧ s₁ = s₁' ∧ t₀ = t₀' ∧ t₁ = t₁' := by
  have c1 : s₀ = s₀' := by
    refine le_antisymm ?_ ?_
    · by_contra hn
      exact h'.free s₀ ⟨not_le.1 hn, hb⟩ t₀ h.t0I h.opening
    · by_contra hn
      exact h.free s₀' ⟨not_le.1 hn, ha⟩ t₀' h'.t0I h'.opening
  subst c1
  have c2 : s₁ = s₁' := by
    refine le_antisymm ?_ ?_
    · by_contra hn
      exact h.free s₁' ⟨h'.slt, not_le.1 hn⟩ t₁' h'.t1I h'.closing
    · by_contra hn
      exact h'.free s₁ ⟨h.slt, not_le.1 hn⟩ t₁ h.t1I h.closing
  subst c2
  exact ⟨rfl, rfl, lineArc_injOn hg h.t0I h'.t0I (h.opening.symm.trans h'.opening),
    lineArc_injOn hg h.t1I h'.t1I (h.closing.symm.trans h'.closing)⟩

include h hf hk hg h1 h2 hσ₀ hσ₁ hσ e0 e1 in
theorem times_mem {τ : ℝ} (hτ : τ ∈ Icc σ₀ σ₁) :
    lineArc k τ ∈ closure (jordanIn (loop f g s₀ s₁ t₀ t₁)) := by
  rcases hτ.1.eq_or_lt with rfl | c1
  · exact e0 ▸ h.loop_closure hf hg h.open_mem
  rcases hτ.2.eq_or_lt with rfl | c2
  · exact e1 ▸ h.loop_closure hf hg h.close_mem
  have hτ' : τ ∈ Ioo (0 : ℝ) 1 := ⟨hσ₀.1.trans_lt c1, c2.trans_le hσ₁.2⟩
  have hτI := Ioo_subset_Icc_self hτ'
  have hfg := h1.trans h2
  by_cases hrf : k (lt τ) ∈ range f
  · obtain ⟨x, hx⟩ := hrf
    obtain ⟨s, hs, rfl⟩ := exists_lt x
    have hsI := Ioo_subset_Icc_self hs
    have e : lineArc f s = lineArc k τ := by rw [lineArc_mid hs, lineArc_mid hτ', hx]
    refine h.loop_closure hf hg (Or.inl ⟨s, ⟨?_, ?_⟩, e⟩)
    · exact (contact_le_iff hf hk h1 h.s0I hσ₀ hsI hτI e0.symm e).2 hτ.1
    · exact (contact_le_iff hf hk h1 hsI hτI h.s1I hσ₁ e e1.symm).2 hτ.2
  by_cases hrg : k (lt τ) ∈ range g
  · obtain ⟨x, hx⟩ := hrg
    obtain ⟨t, ht, rfl⟩ := exists_lt x
    have htI := Ioo_subset_Icc_self ht
    have e : lineArc k τ = lineArc g t := by rw [lineArc_mid ht, lineArc_mid hτ', hx]
    refine h.loop_closure hf hg (Or.inr ⟨t, ⟨?_, ?_⟩, e.symm⟩)
    · exact (contact_le_iff hk hg h2 hσ₀ h.t0I hτI htI (e0.trans h.opening) e).1 hτ.1
    · exact (contact_le_iff hk hg h2 hτI htI hσ₁ h.t1I e (e1.trans h.closing)).1 hτ.2
  have hz : k (lt τ) ∈ Gap f g := by
    constructor
    · by_contra hn; exact hrf (mem_range_of_notMem hf hn (h1.up hk _))
    · by_contra hn; exact hrg (mem_range_of_notMem hg (h2.down hk _) hn)
  obtain ⟨s₀', s₁', t₀', t₁', h', hin, -⟩ := exists_cell hf hg hfg hz
  obtain ⟨σ₀', σ₁', a1, b1, c, a2, b2⟩ := h'.exists_times hf hk hg h1 h2
  rw [← lineArc_mid hτ'] at hin
  have hτ2 := h'.mem_times hf hk hg h1 h2 a1 b1 c a2 b2 hτI (subset_closure hin)
  have ha : s₀' < s₁ := (contact_lt_iff hf hk h1 h'.s0I a1 h.s1I hσ₁ a2.symm e1.symm).2 (hτ2.1.trans_lt c2)
  have hb : s₀ < s₁' := (contact_lt_iff hf hk h1 h.s0I hσ₀ h'.s1I b1 e0.symm b2.symm).2 (c1.trans_le hτ2.2)
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h.eq_of_overlap hg h' ha hb
  exact subset_closure hin

end Cell

/-! ### Shared arcs -/

/-- The two lines have no common arc. -/
def NoShare (f g : ℝ → ℂ) : Prop :=
  ∀ x y x' y' : ℝ, x < y → x' < y' → f '' Icc x y ≠ g '' Icc x' y'

/-- An arc inside another arc is a part of it. -/
theorem arc_in_arc {u w : ℝ → ℂ} (hu : ContinuousOn u (Icc 0 1)) (hui : InjOn u (Icc 0 1)) {p q : ℝ}
    (hpq : p < q) (hw : ContinuousOn w (Icc p q)) (hwi : InjOn w (Icc p q))
    (hsub : w '' Icc p q ⊆ u '' Icc 0 1) :
    ∃ p' q', p' ∈ Icc (0 : ℝ) 1 ∧ q' ∈ Icc (0 : ℝ) 1 ∧ p' < q' ∧ u '' Icc p' q' = w '' Icc p q := by
  set u' : Icc (0 : ℝ) 1 → ℂ := fun t => u t with hu'
  have huc : Continuous u' := continuousOn_iff_continuous_domRestrict.1 hu
  have hemb : IsClosedEmbedding u' := huc.isClosedEmbedding fun x y h => Subtype.ext (hui x.2 y.2 h)
  set A := w '' Icc p q with hA
  have hAc : IsCompact A := isCompact_Icc.image_of_continuousOn hw
  have hAp : IsPreconnected A := isPreconnected_Icc.image _ hw
  set B : Set (Icc (0 : ℝ) 1) := u' ⁻¹' A with hB
  have hBA : u' '' B = A := by
    rw [hB, image_preimage_eq_iff]
    intro x hx
    obtain ⟨t, ht, rfl⟩ := hsub hx
    exact ⟨⟨t, ht⟩, rfl⟩
  have hBp : IsPreconnected B := (hemb.isInducing.isPreconnected_image).1 (hBA ▸ hAp)
  have hBc : IsCompact B := (hAc.isClosed.preimage huc).isCompact
  set C : Set ℝ := Subtype.val '' B with hC
  have hCp : IsPreconnected C := hBp.image _ continuous_subtype_val.continuousOn
  have hCc : IsCompact C := hBc.image continuous_subtype_val
  have hCA : u '' C = A := by rw [hC, ← hBA, image_image]
  have hAn : A.Nontrivial := by
    refine ⟨w p, ⟨p, left_mem_Icc.2 hpq.le, rfl⟩, w q, ⟨q, right_mem_Icc.2 hpq.le, rfl⟩, fun he => ?_⟩
    exact hpq.ne (hwi (left_mem_Icc.2 hpq.le) (right_mem_Icc.2 hpq.le) he)
  have hCn : C.Nontrivial := by
    rw [← hCA] at hAn; exact Set.nontrivial_of_image u C hAn
  have hCI : C ⊆ Icc 0 1 := by rintro _ ⟨x, -, rfl⟩; exact x.2
  have e := eq_Icc_of_connected_compact ⟨hCn.nonempty, hCp⟩ hCc
  have hi := hCI (hCc.sInf_mem hCn.nonempty)
  have hs := hCI (hCc.sSup_mem hCn.nonempty)
  refine ⟨sInf C, sSup C, hi, hs, ?_, by rw [← e, hCA]⟩
  by_contra hn
  rw [e] at hCn
  exact (subsingleton_Icc_of_ge (not_lt.1 hn)).not_nontrivial hCn

theorem lt_image_Icc {p q : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hq : q ∈ Ioo (0 : ℝ) 1) (hpq : p ≤ q) :
    lt '' Icc p q = Icc (lt p) (lt q) := by
  have hsub : Icc p q ⊆ Ioo 0 1 := fun x hx => ⟨hp.1.trans_le hx.1, hx.2.trans_lt hq.2⟩
  refine Subset.antisymm ?_ (intermediate_value_Icc hpq (continuousOn_lt.mono hsub))
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨lt_strictMono.monotoneOn hp (hsub hx) hx.1, lt_strictMono.monotoneOn (hsub hx) hq hx.2⟩

theorem lineArc_image_Icc {p q : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hq : q ∈ Ioo (0 : ℝ) 1) (hpq : p ≤ q) :
    lineArc f '' Icc p q = pk '' (f '' Icc (lt p) (lt q)) := by
  rw [← lt_image_Icc hp hq hpq, image_image, image_image]
  refine image_congr fun x hx => ?_
  exact lineArc_mid ⟨hp.1.trans_le hx.1, hx.2.trans_lt hq.2⟩

/-- An arc of one line on another line contradicts `NoShare`. -/
theorem NoShare.false_of_sub (hs : NoShare f k) (hf : ProperLine f) (hk : ProperLine k) {p q : ℝ}
    (hp : p ∈ Ioo (0 : ℝ) 1) (hq : q ∈ Ioo (0 : ℝ) 1) (hpq : p < q)
    (hsub : lineArc k '' Icc p q ⊆ lineArc f '' Icc 0 1) : False := by
  have hI : Icc p q ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hp.1.le hq.2.le
  obtain ⟨p', q', hp', hq', hlt, he⟩ := arc_in_arc (lineArc_continuousOn hf) (lineArc_injOn hf) hpq
    ((lineArc_continuousOn hk).mono hI) ((lineArc_injOn hk).mono hI) hsub
  have hD : ∀ x ∈ Icc p' q', lineArc f x ∈ Diam := by
    intro x hx
    obtain ⟨y, hy, hye⟩ : lineArc f x ∈ lineArc k '' Icc p q := he ▸ ⟨x, hx, rfl⟩
    rw [← hye]
    exact lineArc_mem ⟨hp.1.trans_le hy.1, hy.2.trans_lt hq.2⟩
  have hp2 := mem_Ioo_of_Diam hp' (hD p' (left_mem_Icc.2 hlt.le))
  have hq2 := mem_Ioo_of_Diam hq' (hD q' (right_mem_Icc.2 hlt.le))
  rw [lineArc_image_Icc hp2 hq2 hlt.le, lineArc_image_Icc hp hq hpq.le] at he
  exact hs _ _ _ _ (lt_strictMono hp2 hq2 hlt) (lt_strictMono hp hq hpq)
    (pk_injective.image_injective he)

/-- **The middle line enters the open cell.** -/
theorem Cell.enters (h : Cell f g s₀ s₁ t₀ t₁) (hf : ProperLine f) (hk : ProperLine k)
    (hg : ProperLine g) (h1 : Below f k) (h2 : Below k g) {σ₀ σ₁ : ℝ} (hσ₀ : σ₀ ∈ Icc (0 : ℝ) 1)
    (hσ₁ : σ₁ ∈ Icc (0 : ℝ) 1) (hσ : σ₀ < σ₁) (e0 : lineArc k σ₀ = lineArc f s₀)
    (e1 : lineArc k σ₁ = lineArc f s₁) (n1 : NoShare f k) (n2 : NoShare g k) :
    ∃ τ ∈ Ioo σ₀ σ₁, lineArc k τ ∈ jordanIn (loop f g s₀ s₁ t₀ t₁) := by
  by_contra hn
  push Not at hn
  have hJ : ∀ τ ∈ Ioo σ₀ σ₁, lineArc k τ ∈ loop f g s₀ s₁ t₀ t₁ := by
    intro τ hτ
    have h3 := h.times_mem hf hk hg h1 h2 hσ₀ hσ₁ hσ e0 e1 (Ioo_subset_Icc_self hτ)
    rw [InteractingSLE.WangWu.closure_jordanIn (h.jordan hf hg)] at h3
    exact h3.resolve_left (hn τ hτ)
  have hIoo : Ioo σ₀ σ₁ ⊆ Ioo 0 1 := Ioo_subset_Ioo hσ₀.1 hσ₁.2
  have hsub : lineArc k '' Ioo σ₀ σ₁ ⊆ lineArc f '' Icc s₀ s₁ ∪ lineArc g '' Icc t₀ t₁ := by
    rintro _ ⟨τ, hτ, rfl⟩; exact hJ τ hτ
  have hki := lineArc_injOn hk
  have hdis : lineArc k '' Ioo σ₀ σ₁ ∩ (lineArc f '' Icc s₀ s₁ ∩ lineArc g '' Icc t₀ t₁) = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    rintro _ ⟨⟨τ, hτ, rfl⟩, ⟨s, hs, hse⟩, ⟨t, ht, hte⟩⟩
    have hτI := Ioo_subset_Icc_self (hIoo hτ)
    rcases hs.1.eq_or_lt with c1 | c1
    · subst c1
      exact hτ.1.ne (hki hσ₀ hτI (e0.trans hse))
    rcases hs.2.eq_or_lt with c2 | c2
    · subst c2
      exact hτ.2.ne' (hki hσ₁ hτI (e1.trans hse))
    · exact h.free s ⟨c1, c2⟩ t (h.tIcc ht) (hse.trans hte.symm)
  have hpre : IsPreconnected (lineArc k '' Ioo σ₀ σ₁) :=
    isPreconnected_Ioo.image _ ((lineArc_continuousOn hk).mono (hIoo.trans Ioo_subset_Icc_self))
  have hc1 : IsClosed (lineArc f '' Icc s₀ s₁) :=
    (isCompact_Icc.image_of_continuousOn ((lineArc_continuousOn hf).mono h.sIcc)).isClosed
  have hc2 : IsClosed (lineArc g '' Icc t₀ t₁) :=
    (isCompact_Icc.image_of_continuousOn ((lineArc_continuousOn hg).mono h.tIcc)).isClosed
  obtain ⟨p, hp1, hp2⟩ := exists_between hσ
  obtain ⟨q, hq1, hq2⟩ := exists_between hp2
  have hpq : Icc p q ⊆ Ioo σ₀ σ₁ := fun x hx => ⟨hp1.trans_le hx.1, hx.2.trans_lt hq2⟩
  have hp := hIoo ⟨hp1, hp2⟩
  have hq := hIoo ⟨hp1.trans hq1, hq2⟩
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 hpre _ _ hc1 hc2 hsub hdis with h3 | h3
  · exact n1.false_of_sub hf hk hp hq hq1 ((image_mono hpq).trans (h3.trans (image_mono h.sIcc)))
  · exact n2.false_of_sub hg hk hp hq hq1 ((image_mono hpq).trans (h3.trans (image_mono h.tIcc)))

end IGBlueprint.Lib.N29_5Fin
