import IGBlueprint.Lib.N48_4FinGeo

/-!
# Node 48.4: a path between the two walls passes a cell along one of its two sides

`no_bar`: a path from one end to the other between two ordered lines meets each connected set which joins the two outer sides.
`Cell.sides_of_path`: if it does not enter a cell, then it runs over one of the two sides of the cell. `exists_lane`: a path which starts in a
cell and tends to infinity is continued to a path from one end to the other.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Function Metric Bornology

namespace IGBlueprint.Lib.N48_4Fin

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_2
open IGBlueprint.Lib.N29_5Fin hiding exists_incident cell_of_incident Below.refl
open InteractingSLE.WangWu (jordanIn jordanOut)

variable {f g : ℝ → ℂ} {s₀ s₁ t₀ t₁ : ℝ}

theorem bre (f : ℝ → ℂ) : Below f f := ⟨Subset.rfl, Subset.rfl⟩

/-- **No bar.** -/
theorem no_bar (hf : ProperLine f) (hg : ProperLine g) {ω : ℝ → ℂ} (hωc : ContinuousOn ω (Icc 0 1)) (h0 : ω 0 = -1) (h1 : ω 1 = 1)
    (hWA : ∀ t ∈ Icc (0:ℝ) 1, ω t ∈ Adm f g) {E : Set ℂ} (hE : IsPreconnected E) (hED : E ⊆ Diam) (hU : pk '' upSet g ⊆ E)
    (hD : pk '' downSet f ⊆ E) (hωE : ∀ t ∈ Icc (0:ℝ) 1, ω t ∉ E) : False := by
  have hUc := image_preconnected hg.sides'.2.2.2.2.1
  have hDc := image_preconnected hf.sides'.2.2.2.2.2.1
  obtain ⟨y₁, hy₁, hy₁S⟩ := exists_top hg
  obtain ⟨y₂, hy₂, hy₂S⟩ := exists_bot hf
  have hp2 := hy₁S _ ⟨le_rfl, hy₁.2⟩
  have hq2 := hy₂S _ ⟨le_rfl, hy₂.2⟩
  have hωU : ∀ t ∈ Icc (0 : ℝ) 1, ω t ∉ pk '' upSet g := fun t ht => (hWA t ht).2.1
  have hωL : ∀ t ∈ Icc (0 : ℝ) 1, ω t ∉ pk '' downSet f := fun t ht => (hWA t ht).2.2
  have hωD : ∀ t ∈ Icc (0 : ℝ) 1, ω t ∈ Diam ∨ ω t = 1 ∨ ω t = -1 := fun t ht => (hWA t ht).1
  have t1 := turn_of_top hωc h0 h1 hωD hUc (image_subset_Diam _) hωU hy₁ hy₁S hp2
  have t2 := turn_of_bot hωc h0 h1 hωD hDc (image_subset_Diam _) hωL hy₂ hy₂S hq2
  have hcirc : ∀ {k : ℝ → ℂ}, (∀ t, ‖k t‖ = 1) → ∀ t ∈ Icc (0 : ℝ) 1, k t ∉ E := by
    intro k hk t _ h
    have := Diam_subset_ball (hED h)
    rw [mem_ball_zero_iff, hk] at this
    exact lt_irrefl _ this
  have t3 := turn_sub_const zero_le_one zero_le_one hωc continuous_botArc.continuousOn
    (by rw [h0, botArc_zero]) (by rw [h1, botArc_one]) hE hωE (hcirc norm_botArc) (hU hp2) (hD hq2)
  have t4 := turn_bot_sub_top (Diam_subset_ball (hED (hD hq2)))
  rw [t1, sub_self, t2] at t3
  have h5 : (2 : ℂ) * Real.pi * Complex.I = 0 := by rw [← t4]; linear_combination t3
  exact Complex.two_pi_I_ne_zero h5

/-- **One of the two sides of a cell.** -/
theorem sides_of_path (hf : ProperLine f) (hg : ProperLine g) (C : Cell f g s₀ s₁ t₀ t₁) {W : Set ℂ}
    (hW : IsPathConnected W) (hm : (-1 : ℂ) ∈ W) (h1 : (1 : ℂ) ∈ W) (hWA : W ⊆ Adm f g)
    (hJ : Disjoint W (jordanIn (loop f g s₀ s₁ t₀ t₁))) :
    (∀ y ∈ Ioo s₀ s₁, lineArc f y ∈ W) ∨ ∀ x ∈ Ioo t₀ t₁, lineArc g x ∈ W := by
  by_contra hn
  push Not at hn
  obtain ⟨⟨y, hy, hyW⟩, x, hx, hxW⟩ := hn
  obtain ⟨ω, hω⟩ := hW.joinedIn _ hm _ h1
  have hωm : ∀ t, ω.extend t ∈ W := fun t => hω _
  have hK : IsCompact (range ω) := isCompact_range ω.continuous
  have hyI := C.sIcc (Ioo_subset_Icc_self hy)
  have hxI := C.tIcc (Ioo_subset_Icc_self hx)
  have hyi : y ∈ Ioo (0:ℝ) 1 := ⟨C.s0.trans_lt hy.1, hy.2.trans_le C.s1⟩
  have hxi : x ∈ Ioo (0:ℝ) 1 := ⟨C.t0.trans_lt hx.1, hx.2.trans_le C.t1⟩
  have hj := C.jordan hf hg
  have hfr := InteractingSLE.WangWu.frontier_jordanIn hj
  -- a ball around a point of a line which the path misses
  have hb : ∀ {p : ℂ}, p ∈ Diam → p ∉ W → ∃ ε > 0, ball p ε ⊆ Diam ∩ (range ω)ᶜ := fun {p} hp hpW =>
    Metric.isOpen_iff.1 (isOpen_Diam.inter hK.isClosed.isOpen_compl) _ ⟨hp, by rintro ⟨t, ht⟩; exact hpW (ht ▸ hω t)⟩
  obtain ⟨ε, hε, hB⟩ := hb (lineArc_mem hyi) hyW
  obtain ⟨δ, hδ, hB'⟩ := hb (lineArc_mem hxi) hxW
  have hin : ∀ {p r}, p ∈ loop f g s₀ s₁ t₀ t₁ → 0 < r → (ball p r ∩ jordanIn (loop f g s₀ s₁ t₀ t₁)).Nonempty := fun {p r} hp hr =>
    mem_closure_iff.1 (frontier_subset_closure (hfr.ge hp)) _ isOpen_ball (mem_ball_self hr)
  have hcl : ∀ {S : Set ℂ} {z : ℂ} {r : ℝ}, z ∈ closure S → 0 < r → (ball (pk z) r ∩ pk '' S).Nonempty := fun {S z r} hS hr =>
    mem_closure_iff.1 (image_closure_subset_closure_image continuous_pk ⟨z, hS, rfl⟩) _ isOpen_ball (mem_ball_self hr)
  obtain ⟨p1, hp1, hp1'⟩ := hin (.inl ⟨y, Ioo_subset_Icc_self hy, rfl⟩) hε
  obtain ⟨p2, hp2, hp2'⟩ := hin (.inr ⟨x, Ioo_subset_Icc_self hx, rfl⟩) hδ
  obtain ⟨p3, hp3, hp3'⟩ := hcl (hf.subset_closure_sides ⟨lt y, rfl⟩).2 hε
  obtain ⟨p4, hp4, hp4'⟩ := hcl (hg.subset_closure_sides ⟨lt x, rfl⟩).1 hδ
  rw [← lineArc_mid hyi] at hp3
  rw [← lineArc_mid hxi] at hp4
  have hUc := image_preconnected hg.sides'.2.2.2.2.1
  have hDc := image_preconnected hf.sides'.2.2.2.2.2.1
  set J := jordanIn (loop f g s₀ s₁ t₀ t₁)
  have c1 : IsPreconnected (J ∪ ball (lineArc f y) ε) :=
    (InteractingSLE.WangWu.isPreconnected_jordanIn hj).union p1 hp1' hp1 (convex_ball _ _).isPreconnected
  have c2 : IsPreconnected (J ∪ ball (lineArc f y) ε ∪ ball (lineArc g x) δ) :=
    c1.union p2 (.inl hp2') hp2 (convex_ball _ _).isPreconnected
  have c3 := (c2.union p3 (.inl (.inr hp3)) hp3' hDc).union p4 (.inl (.inr hp4)) hp4' hUc
  refine no_bar hf hg ω.continuous_extend.continuousOn (by simp) (by simp) (fun t _ => hWA (hωm t)) c3 ?_ subset_union_right
    (fun w hw => .inl (.inr hw)) ?_
  · refine union_subset (union_subset (union_subset (union_subset ?_ fun w hw => (hB hw).1) fun w hw => (hB' hw).1)
      (image_subset_Diam _)) (image_subset_Diam _)
    exact C.inside_Diam
  · rintro t ht ((((h | h) | h) | h) | h)
    · exact disjoint_left.1 hJ (hωm t) h
    · exact (hB h).2 ⟨_, rfl⟩
    · exact (hB' h).2 ⟨_, rfl⟩
    · exact (hWA (hωm t)).2.2 h
    · exact (hWA (hωm t)).2.1 h

/-- A point of the first side which is reached from inside. -/
theorem exists_door (hf : ProperLine f) (hg : ProperLine g) (C : Cell f g s₀ s₁ t₀ t₁) :
    ∃ y ∈ Ioo s₀ s₁, ∀ w ∈ jordanIn (loop f g s₀ s₁ t₀ t₁), JoinedIn (jordanIn (loop f g s₀ s₁ t₀ t₁) ∪ {lineArc f y}) (lineArc f y) w := by
  have hj := C.jordan hf hg
  have hfr := InteractingSLE.WangWu.frontier_jordanIn hj
  set Γ := loop f g s₀ s₁ t₀ t₁ with hΓ
  set J := jordanIn Γ with hJ
  have hJo : IsOpen J := InteractingSLE.WangWu.isOpen_jordanIn hj
  have hcf : ContinuousOn (lineArc f) (Icc s₀ s₁) := (lineArc_continuousOn hf).mono C.sIcc
  have hcg : ContinuousOn (lineArc g) (Icc t₀ t₁) := (lineArc_continuousOn hg).mono C.tIcc
  set R : Set ℂ := {lineArc f s₀, lineArc f s₁} ∪ lineArc g '' Icc t₀ t₁ with hR
  have hRc : IsClosed R := ((Set.toFinite _).isCompact.union (isCompact_Icc.image_of_continuousOn hcg)).isClosed
  have hRn : R.Nonempty := ⟨_, .inl (.inl rfl)⟩
  have hΓc : IsCompact Γ := (isCompact_Icc.image_of_continuousOn hcf).union (isCompact_Icc.image_of_continuousOn hcg)
  have hmem : ∀ q ∈ Γ, q ∉ R → ∃ y ∈ Ioo s₀ s₁, lineArc f y = q := by
    rintro q (⟨y, hy, rfl⟩ | h) hq
    · refine ⟨y, ⟨lt_of_le_of_ne hy.1 ?_, lt_of_le_of_ne hy.2 ?_⟩, rfl⟩
      · rintro rfl; exact hq (.inl (.inl rfl))
      · rintro rfl; exact hq (.inl (.inr rfl))
    · exact absurd (.inr h) hq
  obtain ⟨m, hm⟩ : (Ioo s₀ s₁).Nonempty := nonempty_Ioo.2 C.slt
  have hmΓ : lineArc f m ∈ Γ := .inl ⟨m, Ioo_subset_Icc_self hm, rfl⟩
  have hmR : lineArc f m ∉ R := by
    have hi := lineArc_injOn hf
    have hmI := C.sIcc (Ioo_subset_Icc_self hm)
    rintro ((h | h) | ⟨t, ht, h⟩)
    · exact hm.1.ne' (hi hmI C.s0I h)
    · exact hm.2.ne (hi hmI C.s1I h)
    · exact C.free m hm t (C.tIcc ht) h.symm
  have hδ : 0 < infDist (lineArc f m) R := (hRc.notMem_iff_infDist_pos hRn).1 hmR
  obtain ⟨w, hwb, hwJ⟩ := mem_closure_iff.1 (frontier_subset_closure (hfr.ge hmΓ)) _ isOpen_ball (mem_ball_self (half_pos hδ))
  obtain ⟨q, hq, hqd⟩ := hΓc.exists_infDist_eq_dist ⟨_, hmΓ⟩ w
  have h1 : dist w q ≤ dist w (lineArc f m) := hqd ▸ infDist_le_dist_of_mem hmΓ
  have hqR : q ∉ R := fun h => by
    have h2 := infDist_le_dist_of_mem (x := lineArc f m) h
    have h3 := dist_triangle (lineArc f m) w q
    rw [mem_ball] at hwb
    rw [dist_comm] at h2 h3
    rw [dist_comm q (lineArc f m), dist_comm (lineArc f m) w] at h3
    rw [dist_comm] at h2
    linarith
  obtain ⟨y, hy, rfl⟩ := hmem q hq hqR
  refine ⟨y, hy, fun v hv => ?_⟩
  -- the half open segment
  have hseg : segment ℝ w (lineArc f y) ⊆ J ∪ {lineArc f y} := by
    have hwq : 0 < dist w (lineArc f y) := dist_pos.2 fun h => by
      exact disjoint_left.1 (disjoint_frontier_iff_isOpen.2 hJo).symm hwJ (h ▸ hfr.ge hq)
    have hB : ball w (dist w (lineArc f y)) ⊆ J := by
      refine InteractingSLE.WangWu.IsPreconnected.subset_jordanIn hj (convex_ball _ _).isPreconnected (disjoint_left.2 fun p hp hpΓ => ?_)
        ⟨w, mem_ball_self hwq, hwJ⟩
      have h2 := infDist_le_dist_of_mem (x := w) hpΓ
      rw [mem_ball, dist_comm] at hp
      linarith
    rintro p ⟨a, b, ha, hb, hab, rfl⟩
    rcases hb.eq_or_lt with rfl | hb'
    · left; rw [add_zero] at hab; subst hab; simpa using hwJ
    rcases ha.eq_or_lt with rfl | ha'
    · right; rw [zero_add] at hab; subst hab; simp
    left
    refine hB ?_
    have h3 : a • w + b • lineArc f y - w = b • (lineArc f y - w) := by
      have : a = 1 - b := by linarith
      subst this; simp only [Complex.real_smul]; push_cast; ring
    rw [mem_ball, dist_eq_norm, h3, norm_smul, Real.norm_of_nonneg hb, ← dist_eq_norm, dist_comm]
    nlinarith
  have h4 : JoinedIn (J ∪ {lineArc f y}) (lineArc f y) w := (JoinedIn.of_segment_subset hseg).symm
  refine h4.trans (JoinedIn.mono ?_ subset_union_left)
  exact (hJo.isConnected_iff_isPathConnected.1 ⟨⟨w, hwJ⟩, InteractingSLE.WangWu.isPreconnected_jordanIn hj⟩).joinedIn _ hwJ _ hv

/-- **A path from a cell to infinity** is continued to a path from one end to the other. -/
theorem exists_lane (hf : ProperLine f) (hg : ProperLine g) (hfg : Below f g) (C : Cell f g s₀ s₁ t₀ t₁) {b : ℝ → ℂ} (hb : Continuous b)
    {r₀ : ℝ} (h0 : pk (b r₀) ∈ jordanIn (loop f g s₀ s₁ t₀ t₁)) (hu : ∀ r ≥ r₀, b r ∉ upSet g) (hd : ∀ r ≥ r₀, b r ∉ downSet f)
    (ht : Tendsto (Complex.re ∘ b) atTop atTop) :
    ∃ W, IsPathConnected W ∧ (-1 : ℂ) ∈ W ∧ (1 : ℂ) ∈ W ∧ W ⊆ Adm f g ∧
      W ⊆ lineArc f '' Ico 0 s₁ ∪ jordanIn (loop f g s₀ s₁ t₀ t₁) ∪ (pk ∘ b) '' Ici r₀ ∪ {1} := by
  obtain ⟨y, hy, hj⟩ := exists_door hf hg C
  set J := jordanIn (loop f g s₀ s₁ t₀ t₁)
  obtain ⟨q, hq, hqr⟩ := N29_5Fin.exists_lt r₀
  have hT : lineArc b '' Icc q 1 = (pk ∘ b) '' Ici r₀ ∪ {1} := by
    ext w
    constructor
    · rintro ⟨t, ht, rfl⟩
      rcases ht.2.eq_or_lt with rfl | h1
      · exact .inr lineArc_one
      · have hti : t ∈ Ioo (0:ℝ) 1 := ⟨hq.1.trans_le ht.1, h1⟩
        exact .inl ⟨lt t, hqr ▸ lt_strictMono.monotoneOn hq hti ht.1, (lineArc_mid hti).symm⟩
    · rintro (⟨r, hr, rfl⟩ | rfl)
      · obtain ⟨t, ht, rfl⟩ := N29_5Fin.exists_lt r
        exact ⟨t, ⟨(lt_strictMono.le_iff_le hq ht).1 (hqr ▸ hr), ht.2.le⟩, lineArc_mid ht⟩
      · exact ⟨1, ⟨hq.2.le, le_rfl⟩, lineArc_one⟩
  have hTc : ContinuousOn (lineArc b) (Icc q 1) := by
    intro t h
    rcases h.2.eq_or_lt with rfl | h'
    · have h1 : Tendsto (lineArc b) (𝓝[<] 1) (𝓝 1) := by
        refine (tendsto_pk_right (g := fun t => b (lt t)) (ht.comp tendsto_lt_one)).congr' ?_
        filter_upwards [Ioo_mem_nhdsLT (zero_lt_one (α := ℝ))] with t ht
        exact (lineArc_mid ht).symm
      have h2 : ContinuousWithinAt (lineArc b) (insert 1 (Iio 1)) 1 :=
        continuousWithinAt_insert_self.2 (by rw [ContinuousWithinAt, lineArc_one]; exact h1)
      exact h2.mono fun x hx => hx.2.eq_or_lt.imp id id
    · have hti : t ∈ Ioo (0:ℝ) 1 := ⟨hq.1.trans_le h.1, h'⟩
      have h1 : ContinuousAt (fun t => pk (b (lt t))) t :=
        (continuous_pk.comp hb).continuousAt.comp (f := lt) (continuousOn_lt.continuousAt (Ioo_mem_nhds hti.1 hti.2))
      refine (h1.congr ?_).continuousWithinAt
      filter_upwards [Ioo_mem_nhds hti.1 hti.2] with s hs
      exact (lineArc_mid hs).symm
  have hTp : IsPathConnected ((pk ∘ b) '' Ici r₀ ∪ {1}) :=
    hT ▸ ((convex_Icc q 1).isPathConnected ⟨q, left_mem_Icc.2 hq.2.le⟩).image' hTc
  have hJp : IsPathConnected (J ∪ {lineArc f y}) := by
    refine ⟨lineArc f y, .inr rfl, ?_⟩
    rintro w (hw | rfl)
    · exact hj w hw
    · exact JoinedIn.refl (.inr rfl)
  have hA : IsPathConnected (lineArc f '' Icc 0 y) := pathConnected_arc hf le_rfl (C.s0.trans hy.1.le) (hy.2.le.trans C.s1)
  refine ⟨_, (hA.union hJp ⟨_, ⟨y, right_mem_Icc.2 (C.s0.trans hy.1.le), rfl⟩, .inr rfl⟩).union hTp
    ⟨_, .inr (.inl h0), .inl ⟨r₀, mem_Ici.2 le_rfl, rfl⟩⟩, .inl (.inl ⟨0, left_mem_Icc.2 (C.s0.trans hy.1.le), lineArc_zero⟩),
    .inr (.inr rfl), ?_, ?_⟩
  · have hl : ∀ t ∈ Icc (0:ℝ) y, lineArc f t ∈ Adm f g := fun t ht =>
      arc_mem_Adm hf (bre f) hfg ⟨ht.1, ht.2.trans (hy.2.le.trans C.s1)⟩
    refine union_subset (union_subset (image_subset_iff.2 hl) (union_subset (fun w hw => ?_) (singleton_subset_iff.2
      (hl y (right_mem_Icc.2 (C.s0.trans hy.1.le)))))) (union_subset ?_ (singleton_subset_iff.2 one_mem_Adm))
    · obtain ⟨z, hz, rfl⟩ := C.inside_gap hf hg hfg hw
      exact pk_mem_Adm (fun h => disjoint_left.1 hg.sides.2.2.1 h hz.2) fun h => disjoint_left.1 hf.sides.2.2.1 hz.1 h
    · rintro _ ⟨r, hr, rfl⟩
      exact pk_mem_Adm (hu r hr) (hd r hr)
  · have hl : lineArc f '' Icc 0 y ⊆ lineArc f '' Ico 0 s₁ := image_mono fun t ht => ⟨ht.1, ht.2.trans_lt hy.2⟩
    rintro w ((h | h | h) | h | h)
    · exact .inl (.inl (.inl (hl h)))
    · exact .inl (.inl (.inr h))
    · exact .inl (.inl (.inl (hl ⟨y, right_mem_Icc.2 (C.s0.trans hy.1.le), h.symm⟩)))
    · exact .inl (.inr h)
    · exact .inr h

/-- **A path over an arc of a line has an arc in the line.** -/
theorem run_of_cover {b : ℝ → ℂ} (hb : Continuous b) (hg : Continuous g) (hgi : Injective g)
    (hloc : ∀ t, ∃ d > 0, InjOn b (Icc (t - d) (t + d))) {r₀ R x₁ x₂ : ℝ} (hx : x₁ < x₂)
    (h : ∀ x ∈ Icc x₁ x₂, ∃ r ∈ Icc r₀ R, b r = g x) : ∃ p q, p < q ∧ b '' Icc p q ⊆ range g := by
  choose d hd hi using hloc
  obtain ⟨T, -, hT⟩ := isCompact_Icc.elim_nhds_subcover (s := Icc r₀ R) (fun t => Icc (t - d t) (t + d t))
    fun t _ => Icc_mem_nhds (by linarith [hd t]) (by linarith [hd t])
  have : Nonempty (Icc x₁ x₂) := ⟨⟨x₁, left_mem_Icc.2 hx.le⟩⟩
  let E : T → Set (Icc x₁ x₂) := fun t => {x | g x ∈ b '' Icc (t.1 - d t.1) (t.1 + d t.1)}
  obtain ⟨t, ht⟩ := nonempty_interior_of_iUnion_of_closed (f := E)
    (fun t => (isCompact_Icc.image hb).isClosed.preimage (hg.comp continuous_subtype_val)) (by
      refine eq_univ_of_forall fun x => ?_
      obtain ⟨r, hr, e⟩ := h x x.2
      obtain ⟨t, ht, hrt⟩ := mem_iUnion₂.1 (hT hr)
      exact mem_iUnion.2 ⟨⟨t, ht⟩, r, hrt, e⟩)
  obtain ⟨x₀, hx₀⟩ := ht
  -- a true interval in the set
  obtain ⟨y₁, y₂, hy, hyE⟩ : ∃ y₁ y₂, y₁ < y₂ ∧ ∀ x ∈ Icc y₁ y₂, ∃ r ∈ Icc (t.1 - d t.1) (t.1 + d t.1), b r = g x := by
    obtain ⟨U, hU, hUE⟩ := isOpen_induced_iff.1 (isOpen_interior (s := E t))
    have h0 : x₀.1 ∈ U := by have : x₀ ∈ Subtype.val ⁻¹' U := hUE ▸ hx₀; exact this
    obtain ⟨ε, hε, hB⟩ := Metric.isOpen_iff.1 hU _ h0
    have key : ∀ x ∈ Icc x₁ x₂, |x - x₀.1| < ε → ∃ r ∈ Icc (t.1 - d t.1) (t.1 + d t.1), b r = g x := fun x hx hxe => by
      have h1 : (⟨x, hx⟩ : Icc x₁ x₂) ∈ interior (E t) := hUE ▸ (hB (by rwa [mem_ball, Real.dist_eq]) : x ∈ U)
      exact (interior_subset h1 : (⟨x, hx⟩ : Icc x₁ x₂) ∈ E t)
    rcases lt_or_ge x₀.1 x₂ with h2 | h2
    · refine ⟨x₀, min x₂ (x₀ + ε / 2), lt_min h2 (by linarith), fun x hx => key x ⟨x₀.2.1.trans hx.1, hx.2.trans (min_le_left _ _)⟩ ?_⟩
      have := hx.2.trans (min_le_right _ _)
      rw [abs_lt]; constructor <;> linarith [hx.1]
    · have h3 : x₁ < x₀.1 := hx.trans_le h2
      refine ⟨max x₁ (x₀ - ε / 2), x₀, max_lt h3 (by linarith), fun x hx => key x ⟨(le_max_left _ _).trans hx.1, hx.2.trans x₀.2.2⟩ ?_⟩
      have := (le_max_right _ _).trans hx.1
      rw [abs_lt]; constructor <;> linarith [hx.2]
  let β : Icc (t.1 - d t.1) (t.1 + d t.1) → ℂ := fun r => b r
  have hβ : Topology.IsClosedEmbedding β := (hb.comp continuous_subtype_val).isClosedEmbedding fun r r' e => Subtype.ext (hi t.1 r.2 r'.2 e)
  have him : β '' (β ⁻¹' (g '' Icc y₁ y₂)) = g '' Icc y₁ y₂ := by
    refine image_preimage_eq_of_subset ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨r, hr, e⟩ := hyE x hx
    exact ⟨⟨r, hr⟩, e⟩
  have hc : IsPreconnected (β ⁻¹' (g '' Icc y₁ y₂)) := hβ.isInducing.isPreconnected_image.1 (by rw [him]; exact isPreconnected_Icc.image _ hg.continuousOn)
  have ho := (hc.image _ continuous_subtype_val.continuousOn).ordConnected
  obtain ⟨p, hp, ep⟩ := hyE y₁ (left_mem_Icc.2 hy.le)
  obtain ⟨q, hq, eq⟩ := hyE y₂ (right_mem_Icc.2 hy.le)
  have mp : p ∈ Subtype.val '' (β ⁻¹' (g '' Icc y₁ y₂)) := ⟨⟨p, hp⟩, ⟨y₁, left_mem_Icc.2 hy.le, ep.symm⟩, rfl⟩
  have mq : q ∈ Subtype.val '' (β ⁻¹' (g '' Icc y₁ y₂)) := ⟨⟨q, hq⟩, ⟨y₂, right_mem_Icc.2 hy.le, eq.symm⟩, rfl⟩
  have hsub : ∀ r ∈ Subtype.val '' (β ⁻¹' (g '' Icc y₁ y₂)), b r ∈ range g := by
    rintro _ ⟨r, ⟨x, -, e⟩, rfl⟩
    exact ⟨x, e⟩
  rcases lt_trichotomy p q with h1 | h1 | h1
  · exact ⟨p, q, h1, image_subset_iff.2 fun r hr => hsub r (ho.out mp mq hr)⟩
  · exact absurd (hgi (ep.symm.trans ((congrArg b h1).trans eq))) hy.ne
  · exact ⟨q, p, h1, image_subset_iff.2 fun r hr => hsub r (ho.out mq mp hr)⟩

variable {a c : Passage} {s₀' s₁' t₀' t₁' : ℝ}

/-- **A path from an inner cell passes an outer cell along one of its sides.** -/
theorem Str.pass (H : Str a c) (C : Cell a.pos c.pos s₀ s₁ t₀ t₁) (C' : Cell a.pos c.pos s₀' s₁' t₀' t₁') (hs : s₁ ≤ s₀') {b : ℝ → ℂ}
    (hb : Continuous b) {r₀ : ℝ} (h0 : pk (b r₀) ∈ jordanIn (loop a.pos c.pos s₀ s₁ t₀ t₁)) (hu : ∀ r ≥ r₀, b r ∉ upSet c.pos)
    (hd : ∀ r ≥ r₀, b r ∉ downSet a.pos) (ht : Tendsto (Complex.re ∘ b) atTop atTop)
    (hJ : ∀ r ≥ r₀, pk (b r) ∉ jordanIn (loop a.pos c.pos s₀' s₁' t₀' t₁')) :
    (∀ y ∈ Ioo s₀' s₁', ∃ r ≥ r₀, b r = a.pos (lt y)) ∨ ∀ x ∈ Ioo t₀' t₁', ∃ r ≥ r₀, b r = c.pos (lt x) := by
  obtain ⟨W, hW, hm, h1, hA, hWs⟩ := exists_lane H.la H.lc H.h1 C hb h0 hu hd ht
  have hgap : ∀ {σ₀ σ₁ τ₀ τ₁ : ℝ} (D : Cell a.pos c.pos σ₀ σ₁ τ₀ τ₁) {w : ℂ}, w ∈ jordanIn (loop a.pos c.pos σ₀ σ₁ τ₀ τ₁) →
      ∃ z ∈ Gap a.pos c.pos, pk z = w := fun D _ hw => D.inside_gap H.la H.lc H.h1 hw
  have oa : ∀ {σ₀ σ₁ τ₀ τ₁ : ℝ} (D : Cell a.pos c.pos σ₀ σ₁ τ₀ τ₁) {t : ℝ}, t ∈ Icc (0:ℝ) 1 →
      lineArc a.pos t ∉ jordanIn (loop a.pos c.pos σ₀ σ₁ τ₀ τ₁) := fun D t ht h => by
    obtain ⟨z, hz, e⟩ := hgap D h
    rcases (arc_mem_Adm H.la (bre _) (bre _) ht) with ⟨-, h2, -⟩
    exact h2 (e ▸ ⟨z, hz.1, rfl⟩)
  have oc : ∀ {σ₀ σ₁ τ₀ τ₁ : ℝ} (D : Cell a.pos c.pos σ₀ σ₁ τ₀ τ₁) {t : ℝ}, t ∈ Icc (0:ℝ) 1 →
      lineArc c.pos t ∉ jordanIn (loop a.pos c.pos σ₀ σ₁ τ₀ τ₁) := fun D t ht h => by
    obtain ⟨z, hz, e⟩ := hgap D h
    rcases (arc_mem_Adm H.lc (bre _) (bre _) ht) with ⟨-, -, h2⟩
    exact h2 (e ▸ ⟨z, hz.2, rfl⟩)
  have hone : ∀ {t : ℝ} {k : ℝ → ℂ}, t ∈ Ioo (0:ℝ) 1 → lineArc k t ≠ 1 := fun ht e => one_notMem_Diam (e ▸ lineArc_mem ht)
  have hdis : Disjoint W (jordanIn (loop a.pos c.pos s₀' s₁' t₀' t₁')) := by
    refine disjoint_left.2 fun w hw hwJ => ?_
    rcases hWs hw with ((⟨t, ht, rfl⟩ | h) | ⟨r, hr, rfl⟩) | rfl
    · exact oa C' ⟨ht.1, ht.2.le.trans C.s1⟩ hwJ
    · have := H.meet_cell C C' (subset_closure h) (subset_closure hwJ) (by
        rintro ⟨⟨t, ht, rfl⟩, -⟩
        exact oa C ht h)
      linarith [this.1, C.slt]
    · exact hJ r hr hwJ
    · obtain ⟨z, -, e⟩ := hgap C' hwJ
      exact one_notMem_Diam (e ▸ pk_mem z)
  rcases sides_of_path H.la H.lc C' hW hm h1 hA hdis with h | h
  · refine .inl fun y hy => ?_
    have hyi : y ∈ Ioo (0:ℝ) 1 := ⟨C'.s0.trans_lt hy.1, hy.2.trans_le C'.s1⟩
    rcases hWs (h y hy) with ((⟨t, ht, e⟩ | h') | ⟨r, hr, e⟩) | h'
    · have := lineArc_injOn H.la ⟨ht.1, ht.2.le.trans C.s1⟩ ⟨hyi.1.le, hyi.2.le⟩ e
      linarith [ht.2, hy.1]
    · exact absurd h' (oa C ⟨hyi.1.le, hyi.2.le⟩)
    · exact ⟨r, hr, pk_injective (e.trans (lineArc_mid hyi))⟩
    · exact absurd h' (hone hyi)
  · refine .inr fun x hx => ?_
    have hxi : x ∈ Ioo (0:ℝ) 1 := ⟨C'.t0.trans_lt hx.1, hx.2.trans_le C'.t1⟩
    rcases hWs (h x hx) with ((⟨t, ht, e⟩ | h') | ⟨r, hr, e⟩) | h'
    · exact absurd e (H.free_c C' x hx t ⟨ht.1, ht.2.le.trans C.s1⟩)
    · exact absurd h' (oc C ⟨hxi.1.le, hxi.2.le⟩)
    · exact ⟨r, hr, pk_injective (e.trans (lineArc_mid hxi))⟩
    · exact absurd h' (hone hxi)

end IGBlueprint.Lib.N48_4Fin
