import IGBlueprint.Lib.N11_4SdpTrk

/-!
# Node 11.4, `CompareStep`: the reversed alternative chord after a rear segment

`Set1`: the data of one use. `cutd`: the chord has the cut `rcut ∪ u.trace` in the sense of `Cutd`. As `N11_4RdpCtd`, `N11_4RdpRvs`, for a `Spot`,
with the badness of the flanks as a hypothesis.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped NNReal

namespace IGBlueprint.Lib.N11_4Sdp.Rr

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4FrW IGBlueprint.Lib.N11_4Rot IGBlueprint.Lib.N11_4Fre IGBlueprint.Lib.N11_4Rdg

open IGBlueprint.Lib.N11_4Rdp
open IGBlueprint.Lib.N11_4Wlk (Fit)

variable {J : Junction} {r : Side → ℝ} {n r₀ ε : ℝ} {K₁ U₀ S : Set Sph} {x : DepChord} {U : Set Sph}
  {a : ChordData} {b ℓ : Side → ℝ} {u : Curve} {st : Stage} {t : ℝ≥0}

/-- The points of the cut of the key are bad, if those of its flanks are. -/
theorem rcut_bad {k : Key} (h : ∀ t, ∀ p ∈ bar J k t, Bad J .redraw p) {p : Sph} (hp : p ∈ rcut J K₁ k) : BadK J K₁ p := by
  rcases N11_4Rch.mem_rcut.1 hp with (h' | h') | ⟨t, h'⟩
  · exact Or.inl (Or.inl h')
  · exact Or.inr h'
  · exact Or.inl (h t p h')

/-- What a rear segment is made of: the crossing and points of the first patch. -/
theorem rear_facts (hJ : Fit J) {u : Curve} (hu : (J.box .redraw).F.rear u) :
    u.trace ⊆ ((J.box .redraw).F.segment u).trace ∪ zone (J.box .redraw).F.box ∧ ((J.box .redraw).F.segment u).trace ⊆ u.trace ∧
      ((J.box .redraw).F.segment u).start = u.finish ∧
      u.trace ⊆ (J.box .free).F.box.F '' {z : ℂ | z.re ∈ Ico (0:ℝ) (9 / 2) ∧ |z.im| ≤ 1} := by
  have hbox := hJ.box
  have hv : N11_4R.boxValid (J.box .free).F J.N J.H := hbox.valid
  obtain ⟨η, hη, y₀, -, -, hn, hp, -⟩ := tips hv (hJ.inner)
  obtain ⟨t1, t2, t3⟩ := rear_split hv.1 hn hu
  refine ⟨t1.trans (union_subset_union_right _ ?_), t2, t3, fun p h => ?_⟩
  · rw [hp]
    refine image_mono fun z hz => ?_
    have h1 : |z.im| < 1 := by linarith [hz.2, hη.1]
    exact ⟨⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, by linarith⟩, by linarith [hz.1.1], by linarith⟩
  · rcases t1 h with h | h
    · obtain ⟨z, hz, e⟩ := cross_sub hv hu.2.2.1 h
      exact ⟨z, ⟨⟨hz.1.1, by linarith [hz.1.2]⟩, hz.2⟩, e⟩
    · rw [hp] at h
      obtain ⟨z, hz, e⟩ := h
      exact ⟨z, ⟨⟨by linarith [hz.1.1], hz.1.2⟩, by linarith [hz.2, hη.1]⟩, e⟩

/-- A point of the line of the chart up to the marks is not on a rear segment. -/
theorem rear_wallK (hJ : Fit J) (D : FreeDomain J r₀ K₁ U₀ S) (hUU : U ⊆ U₀)
    (hin : (J.box .free).F.box.F '' {z : ℂ | z.re ∈ Ioo (-1) r₀ ∧ |z.im| < 8 / 5} ⊆ U) {a : ChordData} {b : Side → ℝ}
    (C : BoxChart J r r₀ U a b) {s : Side} {w : ℝ} (hw : w ∈ s.ray) (hwb : |w| ≤ b s) {u : Curve}
    (hu : (J.box .redraw).F.rear u) : a.f (realPt w) ∉ u.trace := by
  have hv : N11_4R.boxValid (J.box .free).F J.N J.H := (hJ.box).valid
  have hr1 := D.range.1
  have hr2 := D.range.2
  intro hmem
  have hcl : realPt w ∈ closure half ∧ realPt w ∉ half := ⟨N2_9.realPt_mem_closure_half w, N11_4FrC.line_off _⟩
  have hoff : a.f (realPt w) ∉ U := C.region ▸ bd_off C.good hcl.1 hcl.2
  obtain ⟨z, ⟨hz1, hz2⟩, e⟩ := (rear_facts hJ hu).2.2.2 hmem
  rcases lt_trichotomy z.re r₀ with h | h | h
  · exact hoff (hin ⟨z, ⟨⟨by linarith [hz1.1], h⟩, by linarith⟩, e⟩)
  · rcases (C.wall _ hcl.1 hcl.2).1 ⟨z, ⟨h, by linarith⟩, e⟩ with h1 | ⟨s', x, hx, h1, h2⟩
    · exact OnePoint.coe_ne_infty _ h1
    · have h3 : w = x := Complex.ofReal_injective (OnePoint.coe_injective h1)
      subst h3
      have h4 : s' = s := by
        have q1 : 0 < s'.sign * w := hx
        have q2 : 0 < s.sign * w := hw
        cases s <;> cases s' <;> simp [Side.sign] at q1 q2 ⊢ <;> linarith
      rw [h4] at h2
      linarith
  · have ho : IsOpen ((J.box .free).F.box.F '' ro r₀ (9 / 2) (8 / 5)) :=
      im_open hv.1 (ro_open _ _ _) (ro_ins (by linarith) (by norm_num) (by norm_num))
    have hcU : a.f (realPt w) ∈ closure U := by
      rw [← C.region]
      exact ((C.good.2.1.2 _ hcl.1).mono subset_closure).mem_closure_image hcl.1
    obtain ⟨p, ⟨z', hz', rfl⟩, hp2⟩ := mem_closure_iff.1 hcU _ ho ⟨z, ⟨⟨h, hz1.2⟩, by linarith⟩, e⟩
    obtain ⟨q, hq, eU⟩ := D.comp
    have h5 : (J.box .free).F.box.F z' ∈ (halfᶜ ∪ K₁)ᶜ := connectedComponentIn_subset _ _ (eU ▸ hUU hp2)
    exact h5 (Or.inr (D.block ⟨z', ⟨⟨hz'.1.1.le, hz'.1.2.le⟩, hz'.2.le⟩, rfl⟩))

/-- The data of one use of the room after a rear segment. -/
structure Set1 (J : Junction) (r : Side → ℝ) (n r₀ ε : ℝ) (K₁ U₀ S : Set Sph) (x : DepChord) (U : Set Sph)
    (a : ChordData) (b ℓ : Side → ℝ) (u : Curve) (st : Stage) (t : ℝ≥0) : Prop where
  site : Spot J n
  dom : FreeDomain J r₀ K₁ U₀ S
  bad : ∀ t, ∀ p ∈ bar J (x.key J) t, Bad J .redraw p
  fits : KeyFits J K₁ x
  red : RedrawDomain J r₀ K₁ U₀ S (x.key J) U
  chart : N11_4Wlk.RedrawChart J r r₀ K₁ ε (x.key J) U a b ℓ
  rear : (J.box .redraw).F.rear u
  use : N11_3Fin.Usable a.reverse.w st
  slit : SlitMap st t
  image : (st.segment t).map a.reverse.f = u

namespace Set1

variable (X : Set1 J r n r₀ ε K₁ U₀ S x U a b ℓ u st t)
include X

theorem rgood : a.reverse.good := rev_good X.chart.toBoxChart

theorem rreg : a.reverse.region = U := (N11_4FrV.rev_region a).trans X.chart.region

theorem good : (a.reverse.after st t).good := by
  have hw : (a.reverse.after st t).w = st.reword a.reverse.w t := N11_3Fin.after_word X.rgood.1.1 X.use.good X.use.word t
  exact N11_3Fin.after_good X.rgood X.use.good X.slit.2.2.1 (hw ▸ N5_2.ready_of_legal (X.use.legal t))

/-- The value of the reversed chart at a point of the line. -/
theorem rev_line (s : Side) {y : ℝ} (hy : 0 < y) : a.reverse.f (realPt (s.sign * y)) = a.f (realPt (s.opp.sign * y⁻¹)) := by
  show a.f (exchange _) = _
  rw [exch_line (mul_ne_zero (by cases s <;> simp [Side.sign]) hy.ne')]
  congr 2
  cases s <;> simp [Side.sign, Side.opp, inv_neg]

theorem sub_cut : U ⊆ (rcut J K₁ (x.key J))ᶜ := N11_4Rch.R_sub X.red

/-- The line goes to the cut. -/
theorem line_cut (s : Side) (y : ℝ) : a.f (realPt (s.sign * y)) ∈ rcut J K₁ (x.key J) := by
  have hc := N2_9.realPt_mem_closure_half (s.sign * y)
  refine N11_4Rch.comp_cut X.red.comp ?_ (X.chart.region ▸ bd_off X.chart.good hc (N11_4FrC.line_off _))
  rw [← X.chart.region]
  exact ((X.chart.good.2.1.2 _ hc).mono subset_closure).mem_closure_image hc

theorem alive (s : Side) (y : ℝ) (hy : (b s.opp)⁻¹ ≤ y) : realPt (s.sign * y) ∉ (st.segment t).trace := by
  intro h
  have hb := X.chart.pos s.opp
  have hy0 : 0 < y := (inv_pos.2 hb).trans_le hy
  have h1 : a.reverse.f (realPt (s.sign * y)) ∈ u.trace := by
    rw [← X.image, cut_trace X.rgood X.slit]
    exact mem_image_of_mem _ h
  rw [X.rev_line s hy0] at h1
  refine rear_wallK X.site.fit X.dom X.red.sub X.red.inner X.chart.toBoxChart (s := s.opp) ?_ ?_ X.rear h1
  · show 0 < s.opp.sign * (s.opp.sign * y⁻¹)
    rw [sgn2]; exact inv_pos.2 hy0
  · rw [abs_sgn _ (inv_pos.2 hy0).le]
    exact inv_le_of_inv_le₀ hb hy

/-- The word of the chord after the slit. -/
theorem word (s : Side) : ∃ M : ℝ, 0 < M ∧ (∀ y, 0 ≤ y → (a.reverse.after st t).w.cum s y = if M ≤ y then r s.opp else 0) ∧
    (∀ y, M ≤ y → ∃ z, (b s.opp)⁻¹ ≤ z ∧ (a.reverse.after st t).f (realPt (s.sign * y)) = a.reverse.f (realPt (s.sign * z))) ∧
    ∀ y z, 0 < y → (b s.opp)⁻¹ ≤ z → N6_4Fin.Al st.toDrive.realDriver t (s.sign * z) →
      N6_4Fin.img st.toDrive.realDriver t (s.sign * z) = s.sign * y → M ≤ y :=
  aft_word X.rgood X.use X.slit (inv_pos.2 (X.chart.pos s.opp)) (check_word X.chart.toBoxChart s) (X.alive s)

theorem launch_eq : a.f (pt 0) = J.e.turn (pt 0) := by
  have h : a.launch = (J.mid J.i).endAt.turn (pt 0) := X.chart.launch
  rw [(X.site.fit.box).side] at h
  exact h

theorem goal_eq : (a.reverse.after st t).f pole = J.e.turn (pt 0) := by
  rw [aft_goal X.use X.slit]
  show a.f (exchange pole) = _
  rw [N33_1Fin.exchange_pole]
  exact X.launch_eq

theorem tip_eq : (a.reverse.after st t).f (pt 0) = u.finish := by
  rw [aft_tip X.rgood X.use X.slit, X.image]

/-- The tip lies in the alternative domain. -/
theorem tip_in : u.finish ∈ U := by
  have hv : N11_4R.boxValid (J.box .free).F J.N J.H := (X.site.fit.box).valid
  rw [← (rear_facts X.site.fit X.rear).2.2.1]
  obtain ⟨z, hz, e⟩ := cross_sub hv X.rear.2.2.1 ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have hr := X.dom.range.1
  have h : (J.box .free).F.box.F z ∈ U := X.red.inner ⟨z, ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, by linarith [hz.2]⟩, rfl⟩
  rw [e] at h
  exact h

theorem tip_uniq : ∀ v ∈ closure half, (a.reverse.after st t).f v = (a.reverse.after st t).f (pt 0) → v = pt 0 := by
  have ha := X.use.good
  obtain ⟨hZ, z0, -, -, -, z4⟩ := N10_7Fin.zp_stage (a := st) ⟨ha.1, ha.2.2.1.1, ha.2.2.2⟩ X.slit.2.2.1 X.slit.2.1
  have hd := X.rgood
  have back : ∀ p ∈ closure half, a.reverse.f p ∈ U → p ∈ half := fun p hp h => by_contra fun k =>
    bd_off hd hp k (X.rreg ▸ h)
  have hc0 : pt (0:ℂ) ∈ closure half := by
    have := N2_9.realPt_mem_closure_half 0
    rwa [N7_3Fin.realPt_zero] at this
  have h0 : a.reverse.f (st.zipChart t (pt 0)) = u.finish := X.tip_eq
  rw [z0] at h0
  have hη : pt (st.η t) ∈ half := back _ (z0 ▸ hZ.maps hc0) (h0 ▸ X.tip_in)
  intro v hv h
  have h1 : a.reverse.f (st.zipChart t v) = u.finish := h.trans X.tip_eq
  refine z4 (fun s hs e => hs.ne (X.use.inj e)) (N17_2Chart.mem_half.1 hη) v hv ?_
  exact hd.2.1.1.2.2.1.injOn (back _ (hZ.maps hv) (h1 ▸ X.tip_in)) hη (h1.trans h0.symm)

/-- **The cut of the chord.** -/
theorem cutd : Cutd J K₁ (a.reverse.after st t) ((J.box .redraw).F.segment u) (rcut J K₁ (x.key J) ∪ u.trace) := by
  obtain ⟨f1, f2, f3, -⟩ := rear_facts X.site.fit X.rear
  have hdis := left_disj X.rgood X.slit
  rw [X.image] at hdis
  have hsub : left a.reverse st t ⊆ U := X.rreg ▸ left_sub X.slit
  refine ⟨X.good, X.rear.2.2.1, f3.trans X.tip_eq.symm, ?_, fun A hA hAc hm => ?_, fun p hp hn => ?_, f2.trans subset_union_right,
    fun p hp => ?_, X.tip_uniq, ?_, fun s y hy hne => ?_⟩
  · rw [aft_region]
    rintro p hp (h | h)
    · exact X.sub_cut (hsub hp) h
    · exact disjoint_left.1 hdis hp h
  · rw [aft_region] at hm ⊢
    obtain ⟨q, hq, hqU⟩ := hm
    refine left_absorb X.rgood X.slit hA ?_ (by rw [X.image]; exact disjoint_left.2 fun p hp h => hAc hp (Or.inr h)) ⟨q, hq, hqU⟩
    rw [X.rreg]
    obtain ⟨z, hz, e⟩ := X.red.comp
    have hq2 : q ∈ connectedComponentIn (rcut J K₁ (x.key J))ᶜ z := e ▸ hsub hqU
    rw [e, connectedComponentIn_eq hq2]
    exact hA.subset_connectedComponentIn hq fun p hp h => hAc hp (Or.inl h)
  · rw [aft_region] at hp hn
    by_cases hU : p ∈ U
    · have h := left_edge X.rgood X.slit hp hn (X.rreg.symm ▸ hU)
      rw [X.image] at h
      exact Or.inr h
    · exact Or.inl (N11_4Rch.comp_cut X.red.comp (closure_mono hsub hp) hU)
  · rcases hp with h | h
    · exact Or.inr (rcut_bad X.bad h)
    · rcases f1 h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (Or.inr (Or.inr fun _ _ _ => h)))
  · rw [X.goal_eq]
    exact Or.inl (Or.inl (N11_4FrC.turn_ne J.e))
  · obtain ⟨M, hM, h1, h2, -⟩ := X.word s
    rw [h1 y hy] at hne
    by_cases h : M ≤ y
    · obtain ⟨z, hz, e⟩ := h2 y h
      rw [e, X.rev_line s ((inv_pos.2 (X.chart.pos s.opp)).trans_le hz)]
      exact rcut_bad X.bad (X.line_cut _ _)
    · rw [ite_eq_right h] at hne
      exact (hne rfl).elim

end Set1

end IGBlueprint.Lib.N11_4Sdp.Rr
