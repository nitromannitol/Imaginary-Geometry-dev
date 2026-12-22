import IGBlueprint.Lib.N39_2FinLeak

/-!
# Node 39.2: the good fork

`cell_of_bounded`: a bounded component around the origin is the pocket of a cell which is closed before the time.
`good_of`: then the fork is good at every later time.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open InteractingSLE.WangWu (jordanIn jordanOut)

namespace IGBlueprint.Lib.N39_2Fin

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_2 IGBlueprint.Lib.N29_5Fin
open IGBlueprint.Lib.N29_8Geo (il il_mem lt_il il_lt il_mono)
open IGBlueprint.Lib.N28_4Fin (Nice pos)

variable {f g : ℝ → ℂ} {s₀ s₁ t₀ t₁ : ℝ} {z : ℂ}

section
variable (D : Duo f g)
include D

omit D in
theorem lt_of_il {T x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (h : il T < x) : T < lt x := by
  rw [← il_lt hx] at h; exact il_mono.lt_iff_lt.1 h

/-- The boundary of the cell is in the two rays up to the time. -/
theorem loop_sub_KT (C : Cell f g s₀ s₁ t₀ t₁) {T : ℝ} (hs : s₁ ≤ il T) (ht : t₁ ≤ il T) :
    Em z '' loop f g s₀ s₁ t₀ t₁ ⊆ KT z f g T := by
  obtain ⟨a0, a1, b0, b1⟩ := ends_in D C (hs.trans_lt (il_mem T).2)
  have key : ∀ {x y : ℝ}, x ∈ Ioo (0 : ℝ) 1 → x ≤ y → y ≤ il T → lt x ≤ T := fun hx h1 h2 => by
    have h3 := h1.trans h2
    rw [← il_lt hx] at h3; exact il_mono.le_iff_le.1 h3
  rintro _ ⟨_, ⟨s, hs', rfl⟩ | ⟨s, hs', rfl⟩, rfl⟩
  · have hI : s ∈ Ioo (0 : ℝ) 1 := ⟨a0.1.trans_le hs'.1, hs'.2.trans_lt a1.2⟩
    exact Or.inl (Or.inr ⟨lt s, key hI hs'.2 hs, by rw [lineArc_mid hI, Em_pk]⟩)
  · have hI : s ∈ Ioo (0 : ℝ) 1 := ⟨b0.1.trans_le hs'.1, hs'.2.trans_lt b1.2⟩
    exact Or.inr (Or.inr ⟨lt s, key hI hs'.2 ht, by rw [lineArc_mid hI, Em_pk]⟩)

theorem Qs_pre (C : Cell f g s₀ s₁ t₀ t₁) : IsPreconnected (Qs z f g s₀ s₁ t₀ t₁) :=
  (InteractingSLE.WangWu.isPreconnected_jordanIn (C.jordan D.pf D.pg)).image _ fun _ hw =>
    (Em_contAt (C.inside_Diam hw)).continuousWithinAt

/-- **A cell with a bounded component is closed before the time.** -/
theorem closed_before (C : Cell f g s₀ s₁ t₀ t₁) {T : ℝ} {c : ℂ} (hc : c ∈ Qs z f g s₀ s₁ t₀ t₁)
    (hb : IsBounded (connectedComponentIn (KT z f g T)ᶜ c)) : s₁ ≤ il T ∧ t₁ ≤ il T := by
  have hT := il_mem T
  constructor
  · by_contra hlt
    rw [not_le] at hlt
    obtain ⟨s, h2, h3⟩ := exists_between (max_lt C.slt hlt)
    have hsC : s ∈ Ioo s₀ s₁ := ⟨(le_max_left _ _).trans_lt h2, h3⟩
    have hsT : il T < s := (le_max_right _ _).trans_lt h2
    have hI : s ∈ Ioo (0 : ℝ) 1 := ⟨hT.1.trans hsT, h3.trans_le C.s1⟩
    refine leak (P := Complex.exp (f (lt s)) + z) D (KT_sub T) (Qs_pre D C) (Qs_off D C) ?_ ?_ (Q2_f D _) hc hb
    · rintro ((h | ⟨s', hs', h⟩) | (h | ⟨s', hs', h⟩))
      · exact Complex.exp_ne_zero _ (add_eq_right.1 h)
      · have := D.injf (add_right_cancel h)
        exact absurd (lt_of_il hI hsT) (not_lt.2 (this ▸ hs'))
      · exact Complex.exp_ne_zero _ (add_eq_right.1 h)
      · have h4 := D.contact (add_right_cancel h)
        refine C.free s hsC (il s') ⟨(il_mem s').1.le, (il_mem s').2.le⟩ ?_
        rw [lineArc_mid hI, lineArc_mid (il_mem s'), lt_il, h4]
    · refine Em_closure (C.loop_closure D.pf D.pg (Or.inl ⟨s, Ioo_subset_Icc_self hsC, ?_⟩))
      rw [lineArc_mid hI]
  · by_contra hlt
    rw [not_le] at hlt
    obtain ⟨s, h2, h3⟩ := exists_between (max_lt C.tlt hlt)
    have hsC : s ∈ Ioo t₀ t₁ := ⟨(le_max_left _ _).trans_lt h2, h3⟩
    have hsT : il T < s := (le_max_right _ _).trans_lt h2
    have hI : s ∈ Ioo (0 : ℝ) 1 := ⟨hT.1.trans hsT, h3.trans_le C.t1⟩
    refine leak (P := Complex.exp (g (lt s)) + z) D (KT_sub T) (Qs_pre D C) (Qs_off D C) ?_ ?_ (Q2_g D _) hc hb
    · rintro ((h | ⟨s', hs', h⟩) | (h | ⟨s', hs', h⟩))
      · exact Complex.exp_ne_zero _ (add_eq_right.1 h)
      · have h4 := D.contact (add_right_cancel h).symm
        have hI' : il s' ∈ Icc (0 : ℝ) 1 := ⟨(il_mem s').1.le, (il_mem s').2.le⟩
        have h5 : lineArc f (il s') = lineArc g s := by
          rw [lineArc_mid hI, lineArc_mid (il_mem s'), lt_il, h4]
        have hs1 := Ioo_subset_Icc_self hI
        refine C.free (il s') ⟨?_, ?_⟩ s hs1 h5
        · exact (contact_lt_iff D.pf D.pg D.b1 C.s0I C.t0I hI' hs1 C.opening h5).2 hsC.1
        · exact (contact_lt_iff D.pf D.pg D.b1 hI' hs1 C.s1I C.t1I h5 C.closing).2 hsC.2
      · exact Complex.exp_ne_zero _ (add_eq_right.1 h)
      · have := D.injg (add_right_cancel h)
        exact absurd (lt_of_il hI hsT) (not_lt.2 (this ▸ hs'))
    · refine Em_closure (C.loop_closure D.pf D.pg (Or.inr ⟨s, Ioo_subset_Icc_self hsC, ?_⟩))
      rw [lineArc_mid hI]

/-- **A bounded component around the origin is the pocket of a cell.** -/
theorem cell_of_bounded {T T' : ℝ} (hTT : T ≤ T') (hfree : ∀ v ∈ KT z f g T', 1 < ‖v‖)
    (hb : IsBounded (connectedComponentIn (KT z f g T)ᶜ 0)) :
    ∃ s₀ s₁ t₀ t₁, Cell f g s₀ s₁ t₀ t₁ ∧ s₁ ≤ il T ∧ t₁ ≤ il T ∧
      connectedComponentIn (KT z f g T')ᶜ 0 = Qs z f g s₀ s₁ t₀ t₁ := by
  have hmono : KT z f g T ⊆ KT z f g T' :=
    union_subset_union (insert_subset_insert (image_mono (Iic_subset_Iic.2 hTT)))
      (insert_subset_insert (image_mono (Iic_subset_Iic.2 hTT)))
  have hball : closedBall (0 : ℂ) 1 ⊆ (KT z f g T')ᶜ := fun v hv hv' =>
    absurd (hfree v hv') (not_lt.2 (mem_closedBall_zero_iff.1 hv))
  obtain ⟨c, hc, hcA⟩ := exists_free (z := z) D.pf D.pg (isOpen_ball (x := (0 : ℂ)) (ε := 1)) (nonempty_ball.2 one_pos)
  have hc1 := ball_subset_closedBall hc
  have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_self zero_le_one
  have hpre : IsPreconnected (closedBall (0 : ℂ) 1) := (convex_closedBall _ _).isPreconnected
  have e1 : connectedComponentIn (KT z f g T)ᶜ c = connectedComponentIn (KT z f g T)ᶜ 0 :=
    connectedComponentIn_eq (hpre.subset_connectedComponentIn hc1 (hball.trans (compl_subset_compl.2 hmono)) h0)
  have e2 : connectedComponentIn (KT z f g T')ᶜ c = connectedComponentIn (KT z f g T')ᶜ 0 :=
    connectedComponentIn_eq (hpre.subset_connectedComponentIn hc1 hball h0)
  rw [← e1] at hb
  have hcz : c - z ∈ Slit f := by
    rintro (h | ⟨_, ⟨s, rfl⟩, h⟩)
    · exact hcA (Or.inl (sub_eq_zero.1 h))
    · exact hcA (Or.inr (Or.inl ⟨s, by change Complex.exp (f s) + z = c; rw [h, sub_add_cancel]⟩))
  obtain ⟨w, hw, hwe⟩ := (bijOn_gap D.pf D.bb).surjOn hcz
  have hwc : Em z (pk w) = c := by rw [Em_pk, hwe, sub_add_cancel]
  by_cases hd : w ∈ downSet g
  · obtain ⟨s₀, s₁, t₀, t₁, C, hC, -⟩ := N29_5Fin.exists_cell D.pf D.pg D.b1 ⟨hw.1, hd⟩
    have hcQ : c ∈ Qs z f g s₀ s₁ t₀ t₁ := ⟨_, hC, hwc⟩
    obtain ⟨h3, h4⟩ := closed_before D C hcQ hb
    have hle := il_mono.monotone hTT
    refine ⟨s₀, s₁, t₀, t₁, C, h3, h4, ?_⟩
    rw [← e2]
    refine Qs_comp D C (h3.trans_lt (il_mem T).2) (loop_sub_KT D C (h3.trans hle) (h4.trans hle)) ?_ hcQ
    exact (Qs_off D C).mono_right (KT_sub T')
  · exfalso
    have hu : w ∈ upSet g := by
      by_contra hu
      obtain ⟨t, ht⟩ := mem_range_of_notMem D.pg hu hd
      exact hcA (Or.inr (Or.inr ⟨t, by change Complex.exp (g t) + z = c; rw [ht, hwe, sub_add_cancel]⟩))
    obtain ⟨s₀, s₁, t₀, t₁, C, hC, -⟩ := N29_5Fin.exists_cell D.pg D.p1 D.b2 ⟨hu, hw.2⟩
    obtain ⟨rfl, rfl, rfl, rfl⟩ := farCell_eq D C
    have hcQ : c ∈ Q2 z f g := ⟨_, hC, hwc⟩
    refine Q2_unbounded (z := z) D (hb.subset ((Q2_pre D).subset_connectedComponentIn hcQ fun v hv hv' => ?_))
    exact Set.disjoint_left.1 (Q2_off D) hv (KT_sub T hv')

/-- **The tips are off the closed pocket.** -/
theorem tips_off (C : Cell f g s₀ s₁ t₀ t₁) {T : ℝ} (hs : s₁ < il T) (ht : t₁ < il T) :
    Complex.exp (f T) + z ∉ closure (Qs z f g s₀ s₁ t₀ t₁) ∧ Complex.exp (g T) + z ∉ closure (Qs z f g s₀ s₁ t₀ t₁) := by
  have h1 := hs.trans (il_mem T).2
  have hT : il T ∈ Icc (0 : ℝ) 1 := ⟨(il_mem T).1.le, (il_mem T).2.le⟩
  have hcl := InteractingSLE.WangWu.closure_jordanIn (C.jordan D.pf D.pg)
  have nogap : ∀ {w}, pk w ∈ jordanIn (loop f g s₀ s₁ t₀ t₁) → w ∈ Gap f g := fun hw =>
    pk_image_iff.1 (C.inside_gap D.pf D.pg D.b1 hw)
  constructor
  · intro h
    have h2 := lift_f D C h1 h
    rw [hcl] at h2
    have e : pk (f T) = lineArc f (il T) := by rw [lineArc_mid (il_mem T), lt_il]
    rcases h2 with h2 | ⟨s, hs', h2⟩ | ⟨t, ht', h2⟩
    · exact (range_notMem_sides D.pf T).1 (nogap h2).1
    · have := lineArc_injOn D.pf (C.sIcc hs') hT (h2.trans e)
      linarith [hs'.2]
    · have h3 := (contact_lt_iff D.pf D.pg D.b1 C.s1I C.t1I hT (C.tIcc ht') C.closing (e.symm.trans h2.symm)).1 hs
      linarith [ht'.2]
  · intro h
    have h2 := lift_g D C h1 h
    rw [hcl] at h2
    have e : pk (g T) = lineArc g (il T) := by rw [lineArc_mid (il_mem T), lt_il]
    rcases h2 with h2 | ⟨s, hs', h2⟩ | ⟨t, ht', h2⟩
    · exact (range_notMem_sides D.pg T).2 (nogap h2).2
    · have h3 := (contact_lt_iff D.pf D.pg D.b1 C.s1I C.t1I (C.sIcc hs') hT C.closing (h2.trans e)).2 ht
      linarith [hs'.2]
    · have := lineArc_injOn D.pg (C.tIcc ht') hT (h2.trans e)
      linarith [ht'.2]

/-- **The fork is good.** The first path is `exp f`, the second one `exp g`. -/
theorem good_of {e : Fin 2 → PlaneRay} (he : ∀ i, Nice (e i)) (h0 : ∀ t, Complex.exp (f t) = (e 0).η t)
    (h1 : ∀ t, Complex.exp (g t) = (e 1).η t) {T T' : ℝ} (hTT : T < T') {Y : Fork}
    (hY : ∀ i, Y i = ((e i).prefixTo T').map (translate z)) (hfree : ∀ v ∈ KT z f g T', 1 < ‖v‖)
    (hb : IsBounded (connectedComponentIn (KT z f g T)ᶜ 0)) : Y.union = KT z f g T' ∧ Good z T' Y := by
  have hU : Y.union = KT z f g T' := by
    have hgeo := fun i => ((he i).full.can.2 T').1
    have e0 : (fun s => Complex.exp (f s) + z) = pos (e 0) z := funext fun s => by rw [h0]; rfl
    have e1 : (fun s => Complex.exp (g s) + z) = pos (e 1) z := funext fun s => by rw [h1]; rfl
    unfold KT Fork.union
    rw [hY, hY, trace_front (hgeo 0), trace_front (hgeo 1), e0, e1]
  refine ⟨hU, ?_⟩
  obtain ⟨s₀, s₁, t₀, t₁, C, h3, h4, h5⟩ := cell_of_bounded D hTT.le hfree hb
  have hlt := il_mono hTT
  have hs1 := h3.trans_lt (il_mem T).2
  have hP : Y.pocket = Qs z f g s₀ s₁ t₀ t₁ := by unfold Fork.pocket; rw [hU, h5]
  have hball : closedBall (0 : ℂ) 1 ⊆ (KT z f g T')ᶜ := fun v hv hv' =>
    absurd (hfree v hv') (not_lt.2 (mem_closedBall_zero_iff.1 hv))
  have tips := tips_off (z := z) D C (h3.trans_lt hlt) (h4.trans_lt hlt)
  refine ⟨⟨?_, ?_, ?_⟩, e, fun i => ⟨he i, hY i⟩, ?_, fun i => ?_, fun i s _ hx F hF => ?_⟩
  · unfold Fork.pocket
    rw [hU, show closure IGBlueprint.D = closedBall (0 : ℂ) 1 from closure_ball _ one_ne_zero]
    exact (convex_closedBall _ _).isPreconnected.subset_connectedComponentIn (mem_closedBall_self zero_le_one) hball
  · rw [hP]; exact Qs_bounded D C hs1
  · rw [hP]; exact Qs_disk D C hs1
  · rw [hP, Qs_closure D C hs1]
    rintro ⟨u, -, hu⟩
    exact Complex.exp_ne_zero _ (add_eq_right.1 hu)
  · rw [hP]
    fin_cases i
    · have := tips.1; rw [h0] at this; exact this
    · have := tips.2; rw [h1] at this; exact this
  · rw [hP] at hx ⊢
    fin_cases i
    · have ep : pos (e 0) z = fun s => Complex.exp (f s) + z := funext fun s => by rw [h0]; rfl
      change pos (e 0) z s ∈ _ at hx
      change F.straight (IGBlueprint.Lib.N28_4Fin.pass (pos (e 0) z)) s at hF
      change ∀ᶠ v in 𝓝 (pos (e 0) z s), _
      rw [ep] at hx hF ⊢
      filter_upwards [side_f D C hs1 hx hF] with v hv hvQ
      simpa [sgn] using hv hvQ
    · have ep : pos (e 1) z = fun s => Complex.exp (g s) + z := funext fun s => by rw [h1]; rfl
      change pos (e 1) z s ∈ _ at hx
      change F.straight (IGBlueprint.Lib.N28_4Fin.pass (pos (e 1) z)) s at hF
      change ∀ᶠ v in 𝓝 (pos (e 1) z s), _
      rw [ep] at hx hF ⊢
      filter_upwards [side_g D C hs1 hx hF] with v hv hvQ
      simpa [sgn] using hv hvQ

/-- **Some disc is in a pocket.** -/
theorem exists_disc : ∃ c : ℂ, ∃ ρ > 0, ∃ T : ℝ, (∀ T' ≥ T, ∀ v ∈ KT z f g T', ρ < ‖v - c‖) ∧
    IsBounded (connectedComponentIn (KT z f g T)ᶜ c) := by
  obtain ⟨s₀, s₁, t₀, t₁, C, h1⟩ := D.exists_cell
  obtain ⟨c, hc⟩ := Qs_nonempty (z := z) D C h1
  obtain ⟨a0, a1, b0, b1⟩ := ends_in D C h1
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 (Qs_open (z := z) D C) c hc
  set T := max (lt s₁) (lt t₁) with hT
  have hs : s₁ ≤ il T := by rw [← il_lt a1]; exact il_mono.monotone (le_max_left _ _)
  have ht : t₁ ≤ il T := by rw [← il_lt b1]; exact il_mono.monotone (le_max_right _ _)
  refine ⟨c, ρ / 2, half_pos hρ, T, fun T' _ v hv => ?_, ?_⟩
  · by_contra h
    have hvb : v ∈ ball c ρ := by rw [mem_ball, dist_eq_norm]; linarith [not_lt.1 h]
    exact Set.disjoint_left.1 (Qs_off D C) (hball hvb) (KT_sub T' hv)
  · rw [Qs_comp D C h1 (loop_sub_KT D C hs ht) ((Qs_off D C).mono_right (KT_sub T)) hc]
    exact Qs_bounded D C h1

end
end IGBlueprint.Lib.N39_2Fin
