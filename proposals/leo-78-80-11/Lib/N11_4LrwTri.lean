import IGBlueprint.Lib.N11_4LrwLab

/-!
# Node 11.4, the short curve at a label: a declared triple has room, in the last words

`labelRoom_of`: if the labels of a realized triple have the clauses `Faces` and `Snug`, the junction made of the data of the labels has `LabelRoom`, at the shapes
`.redraw` and `.free`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N11_4Lrw
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4GeoA IGBlueprint.Lib.N11_4Geo
open IGBlueprint.Lib.N11_4Lrs (door spread Skin hugs_skin to_box dil_open_half)
open IGBlueprint.Lib.N9_3Fin (Shield)

/-- The box of a used middle label has a crossing. -/
theorem crossing_of_uses {J : Junction} (hJ : J.OK) (h : ∃ c, Uses (J.A.mid J.i) J.e c) {κ : Shape}
    (hκ : J.box κ = J.midPiece) : (J.box κ).F.K.Nonempty := by
  obtain ⟨c, hc⟩ := h
  rw [hκ]
  exact ⟨_, (hJ.models.midBox J.i).crossing c hc.1 hc.2.1 hc.2.2⟩

/-- **A realized triple whose labels have the ways has room.** -/
theorem labelRoom_of {p : Profile} {e : End} {L ρ δ : ℝ} {T : BandTests} {d : N11_4Geo.Data} {i : Fin d.m} {h : Fin d.w} {j : Fin d.m} {a b : ℕ}
    (hT : T.valid p e 40 L (fun i => gates i * L)) (hL : 1 ≤ L) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 32) (hρ2 : ρ ≤ T.margin / 32)
    (hg : Geom d p e L δ) (ht : d.Tight ρ p e L) (hf : d.Realized p e L T i h j a b) (hm : Faces e L (d.mid i) (d.midK i) True)
    (hm' : Snug (d.mid i) (d.midF i) (d.midK i))
    (he : ∀ s, e.wallValue (p.wall s) ≠ 0 → Faces e L (d.edge h s) (d.edgeK h s) False ∧ Snug (d.edge h s) (d.edgeF h s) (d.edgeK h s)) (σ : ℝ) :
    let J : Junction := ⟨d.labels (d.Realized p e L T), p, e, L, d.N, d.H, δ, σ, d.midF, d.edgeF, d.midK, d.edgeK, i, h, j, a, b⟩
    J.OK → (∃ c, Uses (d.mid i) e c) → J.LabelRoom .redraw ∧ J.LabelRoom .free := by
  intro J hJ hc
  have hL0 : 0 < L := by linarith
  have hμ : 0 < T.margin := hT.1
  obtain ⟨D, u, v, c, ⟨hu, hsh⟩, ⟨a0, at', -, -, t1⟩, ⟨Ui, -⟩, -, Uc, -, mu, -, Suc, -, Scc⟩ :=
    config_ordered hT hL0 hρ0 (by linarith) (by linarith) hg.narrower hf
  set o : ℝ := (a : ℝ) * L with ho
  set t : ℝ := ((max a b : ℕ) : ℝ) * L with ht0
  have aL := at'.trans t1
  have t0 := a0.trans at'
  have ra := level_near₂ (e := e) (D := D) a0 aL a0 aL hL
  have rt := level_near₂ (e := e) (D := D) t0 t1 a0 aL hL
  obtain ⟨Bm, bm, -⟩ := hg.midBasic i
  obtain ⟨r, R, r0, R0, w1, w2⟩ := window e hL0
  -- the sets which block
  set S : Set Sph := closure (Skin e o (d.mid i) (d.midK i)) with hS
  let Y : Side → Set Sph := fun s => closure (boxAt e t (d.edge h s).B ∪ Skin e t (d.edge h s) (d.edgeK h s))
  let V : Side → Set Sph := fun s => closure (Skin e t (d.edge h s) (d.edgeK h s))
  have VY : ∀ s, V s ⊆ Y s := fun s => closure_mono subset_union_right
  let Z : Side → Set Sph := fun s => {q | e.wallValue (p.wall s) ≠ 0 ∧ q ∈ Y s}
  have cZ : ∀ s, IsClosed (Z s) := fun s => by
    by_cases hs : e.wallValue (p.wall s) ≠ 0
    · have : Z s = Y s := ext fun q => ⟨fun hq => hq.2, fun hq => ⟨hs, hq⟩⟩
      rw [this]; exact isClosed_closure
    · have : Z s = ∅ := eq_empty_of_forall_notMem fun q hq => hs hq.1
      rw [this]; exact isClosed_empty
  have hug := hugs_skin (ht.mid i) Ui
  have hugY : ∀ s, e.wallValue (p.wall s) ≠ 0 → Hugs ρ (30 * L) (e.sign * D) (e.sign * (D + t)) (c s) (Y s) := fun s hs => hugs_skin (ht.edge h s hs) (Uc s hs)
  have clX : ∀ s, Clings (e.sign * D) u (c s) S := fun s =>
    (clings_of hρ0.le hρ1 hρ2 (Suc s) hug ra).mono (closure_mono subset_union_right)
  have clY : ∀ s, e.wallValue (p.wall s) ≠ 0 → Clings (e.sign * D) (c s) u (Y s) := fun s hs => clings_of hρ0.le hρ1 hρ2 (Suc s).swap (hugY s hs) rt
  have clYY : ∀ s s', s ≠ s' → e.wallValue (p.wall s) ≠ 0 → Clings (e.sign * D) (c s) (c s') (Y s) := fun s s' hss hs =>
    clings_of hρ0.le hρ1 hρ2 (Scc s s' hss) (hugY s hs) rt
  have ra' : |e.sign * (D + o) - e.sign * (D + o)| + 30 * L + 1 ≤ 40 * L := by linarith
  have rt' : |e.sign * (D + t) - e.sign * (D + o)| + 30 * L + 1 ≤ 40 * L := by linarith
  have boxX : boxAt e o (d.mid i).B ⊆ closure (boxAt e o (d.mid i).B ∪ Skin e o (d.mid i) (d.midK i)) := subset_union_left.trans subset_closure
  have SX : S ⊆ closure (boxAt e o (d.mid i).B ∪ Skin e o (d.mid i) (d.midK i)) := closure_mono subset_union_right
  have dXY : ∀ s, e.wallValue (p.wall s) ≠ 0 → Disjoint (closure (boxAt e o (d.mid i).B ∪ Skin e o (d.mid i) (d.midK i))) (Y s) := fun s hs =>
    (Suc s).disjoint hug (hugY s hs) ra' rt'
  have dYY : ∀ s s', s ≠ s' → e.wallValue (p.wall s) ≠ 0 → e.wallValue (p.wall s') ≠ 0 → Disjoint (Y s) (Y s') := fun s s' hss hs hs' =>
    (Scc s s' hss).disjoint (hugY s hs) (hugY s' hs') rt' rt'
  -- the ways of the middle
  obtain ⟨τ, hτ, ways⟩ := hm
  have offX : ∀ {s : Side} {ς : ℝ} {g : ℝ → Sph}, Out e L (d.mid i) (d.midK i) ς s g → ∀ s', s ≠ s' → ∀ v ∈ Icc (0 : ℝ) 1, shifted e o g v ∉ Z s' := by
    rintro s ς g hg' s' hs' v hv ⟨hs, hq⟩
    exact off_shield' hu (hsh s') hs' (clY s' hs) (hg'.way hL Bm (hg.midCheck i) Ui) _ hq ⟨_, ⟨v, hv, rfl⟩, rfl⟩
  -- what blocks a side
  have hbox : (d.midF i).box = (d.mid i).B := (hg.midBox i).box
  have blockX : J.strand J.midPiece ⊆ closure (e.near (8 * L)) ∪ S := strand_sub (J := J) hm' (hg.midEnd i).1 le_rfl hL0 a0
  have blockY : ∀ s, e.wallValue (p.wall s) ≠ 0 → J.strand (J.edgePiece s) ⊆ closure (e.near (8 * L)) ∪ V s := fun s hs =>
    strand_sub (J := J) (he s hs).2 (hg.edgeEnd h s hs) (by norm_num) hL0 t0
  have vS : dilation (Real.exp (e.sign * o)) '' vMid (d.mid i).B ⊆ S := vMid_skin hm'
  -- a path in the ring lies in the window
  have inw : ∀ q : Sph, (∃ z : ℂ, q = pt z ∧ r < ‖z‖ ∧ ‖z‖ < R) → q ∈ e.near (-(14 * L)) \ closure (e.near (8 * L)) := by
    rintro _ ⟨z, rfl, h1, h2⟩
    obtain ⟨h3, h4⟩ := w2 z h1 h2
    exact ⟨N11_4Md.near_mono (by linarith) h3, fun h5 => h4 (closure_near e (by linarith) h5)⟩
  -- a side without a label
  have wall : ∀ (κ : Shape) (s : Side), J.box κ = J.midPiece → J.flank κ s = none →
      J.roomBlock κ s ⊆ closure (e.near (8 * L)) ∪ (S ∪ Z s.opp) → ∃ γ : ℝ → Sph, ∃ t₀ ∈ Ioo (0 : ℝ) 1,
      ContinuousOn γ (Icc 0 1) ∧ (∀ u ∈ Ico (0 : ℝ) 1, γ u ∈ half) ∧
      (∀ u ∈ Icc 0 t₀, γ u ∈ dilation (Real.exp (J.e.sign * (J.box κ).off)) '' ((J.box κ).X.B.F '' roomStart)) ∧
      γ t₀ ∈ dilation (Real.exp (J.e.sign * (J.box κ).off)) '' ((J.box κ).X.B.F '' {z | z ∈ roomStart ∧ z.im = τ * s.sign * 2}) ∧
      Disjoint (γ '' Icc t₀ 1) (J.roomBlock κ s) ∧ γ 1 ∈ J.roomGoal κ s ∧
      γ '' Icc t₀ 1 ⊆ J.e.near (-(14 * J.L)) \ closure (J.e.near (8 * J.L)) ∧
      Disjoint (γ '' Icc t₀ 1) (dilation (Real.exp (J.e.sign * (J.box κ).off)) '' vMid (J.box κ).F.box) := by
    intro κ s hκ hfl hbl
    obtain ⟨g, hg', hend⟩ := (ways s).2 trivial
    have la := hg'.lane hL0 a0 aL w1
    refine clause_of (J := J) hκ hτ Bm hbox (S := S ∪ Z s.opp) (vS.trans subset_union_left) hbl la.cont ?_ la.half (fun u hu => inw _ (la.ring u hu)) ?_ ?_
    · exact congrArg (dilation (Real.exp (e.sign * o))) hg'.start
    · rintro v hv (h1 | h1)
      · exact hg'.off_skin v hv h1
      · exact offX hg' _ (opp_ne s).symm v hv h1
    · have h1 : J.roomGoal κ s = s.physicalRay \ closure (e.near (J.deep 0)) := by unfold Junction.roomGoal; rw [hfl]
      rw [h1]
      refine ⟨la.wall, fun h2 => ?_⟩
      have h3 : J.deep 0 = t := zero_add _
      rw [h3] at h2
      have h4 : g 1 ∉ e.near (-(L / 2)) := not_near_of_high (by rw [neg_neg]; exact hend)
      exact moved_not_near (b := -(L / 2) + o) le_rfl h4 (closure_near e (by linarith) h2)
  refine ⟨⟨farArc_of_uses hJ hc rfl, ⟨τ, hτ, fun s => ?_⟩, crossing_of_uses hJ hc rfl⟩,
    ⟨farArc_of_uses hJ hc rfl, ⟨τ, hτ, fun s => ?_⟩, crossing_of_uses hJ hc rfl⟩⟩
  swap
  · refine wall .free s rfl rfl ?_
    refine union_subset (union_subset ?_ ?_) ?_
    · exact blockX.trans (union_subset_union_right _ subset_union_left)
    · exact iUnion_subset fun t => iUnion₂_subset fun Q hQ => absurd hQ (by simp [Junction.flank])
    · exact iUnion₂_subset fun t _ => iUnion₂_subset fun Q hQ => absurd hQ (by simp [Junction.flank])
  -- the block of one side beside the shields
  have fl : ∀ s, e.wallValue (p.wall s) ≠ 0 → J.flank .redraw s = some (J.edgePiece s) := fun s hs => ite_eq_left hs
  have fl' : ∀ s, ¬ e.wallValue (p.wall s) ≠ 0 → J.flank .redraw s = none := fun s hs => ite_eq_right hs
  have mem : ∀ {s' : Side} {Q : Piece}, Q ∈ J.flank .redraw s' → e.wallValue (p.wall s') ≠ 0 ∧ Q = J.edgePiece s' := by
    intro s' Q hQ
    by_cases hs : e.wallValue (p.wall s') ≠ 0
    · rw [fl s' hs] at hQ; exact ⟨hs, (Option.mem_some.1 hQ).symm⟩
    · rw [fl' s' hs] at hQ; exact absurd hQ (by simp)
  have block : J.roomBlock .redraw s ⊆ closure (e.near (8 * L)) ∪ ((S ∪ Z s.opp) ∪ {q | e.wallValue (p.wall s) ≠ 0 ∧ q ∈ V s}) := by
    have hZ : ∀ s', e.wallValue (p.wall s') ≠ 0 → s' ≠ s → Y s' ⊆ Z s.opp := fun s' hs' hne q hq => by
      obtain rfl := opp_of_ne hne
      exact ⟨hs', hq⟩
    refine union_subset (union_subset ?_ ?_) ?_
    · exact blockX.trans (union_subset_union_right _ (subset_union_left.trans subset_union_left))
    · refine iUnion_subset fun s' => iUnion₂_subset fun Q hQ => ?_
      obtain ⟨hs', rfl⟩ := mem hQ
      refine (blockY s' hs').trans (union_subset_union_right _ ?_)
      by_cases hss : s' = s
      · subst hss
        exact fun q hq => Or.inr ⟨hs', hq⟩
      · exact ((VY s').trans (hZ s' hs' hss)).trans (subset_union_right.trans subset_union_left)
    · refine iUnion₂_subset fun s' hss => iUnion₂_subset fun Q hQ => ?_
      obtain ⟨hs', rfl⟩ := mem hQ
      refine Subset.trans ?_ (((hZ s' hs' hss).trans (subset_union_right.trans subset_union_left)).trans subset_union_right)
      exact subset_union_left.trans subset_closure
  by_cases hs : e.wallValue (p.wall s) ≠ 0
  swap
  · refine wall .redraw s rfl (fl' s hs) (block.trans (union_subset_union_right _ ?_))
    exact union_subset Subset.rfl fun q hq => absurd hq.1 hs
  -- to the shield of the side
  obtain ⟨Be, be, -⟩ := hg.edgeBasic h s hs
  obtain ⟨⟨τ', hτ', ways'⟩, -⟩ := he s hs
  have hς : ∀ {x : ℝ} (s : Side), x = 1 ∨ x = -1 → x * s.sign = 1 ∨ x * s.sign = -1 := fun s hx => by
    rcases hx with rfl | rfl <;> cases s <;> simp [Side.sign]
  obtain ⟨g₁, out₁⟩ := (ways s).1
  obtain ⟨g₂, out₂⟩ := (ways s.opp).1
  obtain ⟨f₁, uot₁⟩ := (ways' s).1
  obtain ⟨f₂, uot₂⟩ := (ways' s.opp).1
  obtain ⟨kX, bX, eX⟩ := bar_facts (e := e) (o := o) Bm
  obtain ⟨kY, bY, eY⟩ := bar_facts (e := e) (o := t) Be
  have inX := box_inside hL0 Bm bm a0 aL w1
  have inY := box_inside hL0 Be be t0 t1 w1
  have YO : Disjoint (Y s) (S ∪ Z s.opp) := by
    refine Disjoint.union_right ((dXY s hs).symm.mono_right SX) ?_
    rw [disjoint_left]
    rintro q h1 ⟨h2, h3⟩
    exact disjoint_left.1 (dYY s s.opp (opp_ne s).symm hs h2) h1 h3
  -- along the wall of the side
  obtain ⟨E₁, k₁, p₁, q₁, d₁⟩ := wall_link r0.le (isClosed_closure.union (cZ s.opp)) (out₁.lane hL0 a0 aL w1) (uot₁.lane hL0 t0 t1 w1) (O := S ∪ Z s.opp)
    (fun v hv => fun h1 => h1.elim (out₁.off_skin v hv) (offX out₁ _ (opp_ne s).symm v hv))
    (fun v hv => by
      have K := uot₁.way hL Be (hg.edgeCheck h s hs) (Uc s hs)
      rintro (h1 | ⟨h1, h2⟩)
      · exact off_middle hu (hsh s) (mu s) (clX s) K _ h1 ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      · exact off_other' hu (hsh s) (opp_ne s) (hsh s.opp) (mu s.opp) (clYY s.opp s (opp_ne s) h1) K _ h2 ⟨_, ⟨v, hv, rfl⟩, rfl⟩)
    (fun x hx => by
      have hx' : dilation (Real.exp (e.sign * D)) x ∈ s.physicalRay := dil_ray hx
      rintro (h1 | ⟨h1, h2⟩)
      · refine off_middle hu (hsh s) (mu s) (clX s) (WayTo.point hx' ?_) _ h1 rfl
        obtain ⟨w, w', hw, -, -, h3⟩ := clX s x h1
        have h4 := h3 0 ⟨le_rfl, zero_le_one⟩
        rw [seg_zero] at h4
        rw [hw]; exact h4
      · exact off_shield' hu (hsh s.opp) (opp_ne s).symm (clY s.opp h1) (WayTo.point hx' (middle_wall hu hx')) _ h2 rfl)
  -- along the other wall
  obtain ⟨E₂, k₂, p₂, q₂, d₂⟩ := wall_link r0.le (isClosed_closure (s := Skin e t (d.edge h s) (d.edgeK h s))) (out₂.lane hL0 a0 aL w1) (uot₂.lane hL0 t0 t1 w1)
    (fun v hv h1 => offX out₂ s (opp_ne s) v hv ⟨hs, VY s h1⟩) (fun v hv => uot₂.off_skin v hv)
    (fun x hx h1 => by
      have hx' : dilation (Real.exp (e.sign * D)) x ∈ s.opp.physicalRay := dil_ray hx
      exact off_shield' hu (hsh s) (opp_ne s) (clY s hs) (WayTo.point hx' (middle_wall hu hx')) _ (VY s h1) rfl)
  change dilation _ (g₁ 0) ∈ E₁ at p₁
  change dilation _ (f₁ 0) ∈ E₁ at q₁
  change dilation _ (g₂ 0) ∈ E₂ at p₂
  change dilation _ (f₂ 0) ∈ E₂ at q₂
  rw [out₁.start] at p₁
  rw [uot₁.start] at q₁
  rw [out₂.start] at p₂
  rw [uot₂.start] at q₂
  -- the join
  obtain ⟨E, kE, pE, qE, dE⟩ := ring_join R0 (O₁ := S ∪ Z s.opp) (O₂ := V s) (isClosed_closure.union (cZ s.opp)) isClosed_closure (YO.symm.mono_right (VY s))
    (k₁.union _ q₁ (eY _ (hς s hτ')) kY) (kX.union _ (eX _ (hς s.opp hτ)) p₂ k₂)
    (d₁.union_left ((inY.mono_left bY).union_right (YO.mono_left (bY.trans (subset_union_left.trans subset_closure)))))
    (((inX.mono_left bX).union_right ((dXY s hs).mono (bX.trans boxX) (VY s))).union_left d₂)
    (Or.inl p₁) (Or.inr (eY _ (hς s.opp hτ'))) (Or.inl (eX _ (hς s hτ))) (Or.inr q₂)
  have cO : IsClosed (outer r R ∪ ((S ∪ Z s.opp) ∪ V s)) := (outer_closed r R).union ((isClosed_closure.union (cZ s.opp)).union isClosed_closure)
  have Eh : E ⊆ half := fun q hq => by
    by_contra hn
    exact disjoint_left.1 dE hq (Or.inl (Or.inl hn))
  obtain ⟨g, h1, h2, h3, h4, h5⟩ := to_box cO kE Eh dE pE qE
  refine clause_of (J := J) (κ := .redraw) rfl hτ Bm hbox (S := (S ∪ Z s.opp) ∪ {q | e.wallValue (p.wall s) ≠ 0 ∧ q ∈ V s})
    (vS.trans (subset_union_left.trans subset_union_left)) block h1 h2 h3 (fun u hu => ?_) (fun u hu h6 => h4 u hu (Or.inr (h6.imp id fun h7 => h7.2))) ?_
  · obtain ⟨z, hz, -, h6, h7⟩ := not_outer.1 fun h6 => h4 u hu (Or.inl h6)
    exact inw _ ⟨z, hz, h6, h7⟩
  · have hgoal : J.roomGoal .redraw s = dilation (Real.exp (e.sign * t)) '' ((d.edge h s).B.F '' {z | z ∈ roomStart ∧ |z.im| = 2}) := by
      unfold Junction.roomGoal; rw [fl s hs]; rfl
    rw [hgoal, h5]
    refine ⟨_, ⟨door (τ' * s.opp.sign), ⟨⟨by norm_num [door], by norm_num [door], ?_⟩, ?_⟩, rfl⟩, rfl⟩
    · rcases hς s.opp hτ' with h6 | h6 <;> rw [h6] <;> norm_num [door]
    · rcases hς s.opp hτ' with h6 | h6 <;> rw [h6] <;> norm_num [door]

end IGBlueprint.Lib.N11_4Lrw
