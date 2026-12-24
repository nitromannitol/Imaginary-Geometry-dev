import IGBlueprint.Lib.N11_4TrimFirstF

/-!
# Node 11.4: the corrected first gates, split into the gates and the alternative chord

`TrimGateStmt` speaks of the path's own chord only: the two physical gates near the first end, what
they cut off, and what they keep away from.  `TrimAltStmt` gives, for any such gates, the
alternative chord.  `TrimTipStmt` is the tip clause of the path's chord.  The root
`trimAltPicturesF_of_parts` derives `TrimAltPicturesF` from the three.

The three statements are open: written here, not proved.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N11_4

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg

/-- The two gates at one path, as far as the path's chord sees them. -/
structure TrimGateAt (J₀ J₁ : Junction) (κ : Shape)
    (phys : (ℝ × ℝ) × Key × Key → Fin 2 → ℂ → Sph) (W : (ℝ × ℝ) × Key → Fin 2 → ℂ → Sph)
    (x : MidChord) : Prop where
  same : ∀ i, EqOn (W (trim J₀ J₁ κ x) i) (phys (x.key J₀ J₁ κ) i) withRails
  clear : ∀ i, ClearPic x.d (phys (x.key J₀ J₁ κ) i)
  disj : Disjoint (phys (x.key J₀ J₁ κ) 0 '' withRails) (phys (x.key J₀ J₁ κ) 1 '' withRails)
  /-- both gates are seen from the base point off the hull of the other end -/
  first : ∀ i, phys (x.key J₀ J₁ κ) i ⟨-2, 1/2⟩ ∈ firstPart J₀ J₁ κ phys x
  /-- the side `z.re < 0` of each gate is the part cut off -/
  sides : ∀ i, ∀ w ∈ rect, (phys (x.key J₀ J₁ κ) i w ∈
    connectedComponentIn (x.d.region \ ⋃ j, phys (x.key J₀ J₁ κ) j '' transverse)
      (basePt J₀ J₁ κ phys x) ↔ w.re < 0)
  arcs : ∀ m, x.Arc J₀ J₁ κ m → m.openTrace ⊆
    connectedComponentIn (x.d.region \ ⋃ j, phys (x.key J₀ J₁ κ) j '' transverse)
      (basePt J₀ J₁ κ phys x) ∧ Disjoint m.trace (⋃ j, phys (x.key J₀ J₁ κ) j '' withRails)
  short₀ : ∀ t, closure (connectedComponentIn
      (x.d.region \ ⋃ j, phys (x.key J₀ J₁ κ) j '' transverse) (basePt J₀ J₁ κ phys x))
      ∩ (x.c t).trace ⊆
    ((trim J₀ J₁ κ x).2.1 t).trace ∪ ((x.c t).cutTo J₁.e (cutOf J₁ κ t x.D₁)).trace
  /-- the rails are on the trimmed flanks or on the crossing of the first box -/
  rails : ∀ i, ∀ w ∈ withRails \ rect, phys (x.key J₀ J₁ κ) i w ∈
    (⋃ t, ((trim J₀ J₁ κ x).2.1 t).trace) ∪
      dilation (Real.exp (J₀.e.sign * x.height₀ J₀ κ)) '' (x.cross J₀ κ).trace
  /-- what lies at the first end is behind the gates -/
  behind : Disjoint (closure (firstPart J₀ J₁ κ phys x))
    (hull J₀ κ x.D₀ ∪ dilation (Real.exp (J₀.e.sign * x.height₀ J₀ κ)) '' vMid (J₀.box κ).F.box)
  /-- of the path only the crossing of the first box is seen -/
  pathOnly : closure (firstPart J₀ J₁ κ phys x) ∩ x.P.trace ⊆
    dilation (Real.exp (J₀.e.sign * x.height₀ J₀ κ)) '' (x.cross J₀ κ).trace
  away : ∀ i, Disjoint (phys (x.key J₀ J₁ κ) i '' withRails) (window J₁ x.D₁)
  /-- the gates are between the two hulls, and beyond the middle of `v` -/
  offHull : ∀ i, Disjoint (phys (x.key J₀ J₁ κ) i '' withRails)
    (hull J₀ κ x.D₀ ∪ dilation (Real.exp (J₀.e.sign * x.height₀ J₀ κ)) '' vMid (J₀.box κ).F.box ∪
      hull J₁ κ x.D₁)
  /-- the gates do not reach the path before the crossing of the first box -/
  offPast : ∀ i, Disjoint (phys (x.key J₀ J₁ κ) i '' withRails)
    (dilation (Real.exp (J₀.e.sign * x.height₀ J₀ κ)) ''
      ((J₀.box κ).F.box.toV (x.past J₀ κ)).trace)
  near₀ : ∀ᶠ w in 𝓝[half] (pt 0), x.d.f w ∈ firstPart J₀ J₁ κ phys x
  far₀ : ∀ᶠ w in 𝓝[half] pole, x.d.f w ∈
    connectedComponentIn (x.d.region \ ⋃ i, phys (x.key J₀ J₁ κ) i '' transverse)
      (basePt J₀ J₁ κ phys x)
  /-- both gates, with their rails, lie below the level `D₀ - 14 L` -/
  low : ∀ i, phys (x.key J₀ J₁ κ) i '' withRails ⊆ J₀.e.near (x.D₀ - 14 * J₀.L)
  /-- they meet a flank only before its first visit of the level `20 L` of the shields -/
  early : ∀ i t, phys (x.key J₀ J₁ κ) i '' withRails ∩ (x.c t).trace ⊆
    dilation (Real.exp (J₀.e.sign * J₀.deep x.D₀)) '' (J₀.nearArc (J₀.deep x.D₀) (x.c t)).trace
  /-- each gate goes from the crossing to the trimmed flank of its side; the two sides are different -/
  foot : ∃ s : Fin 2 → Side, Function.Injective s ∧ ∀ i, ∃ y ∈ ({0, 1} : Set ℝ),
    phys (x.key J₀ J₁ κ) i ⟨0, y⟩ ∈ dilation (Real.exp (J₀.e.sign * x.height₀ J₀ κ)) '' (x.cross J₀ κ).trace ∧
    phys (x.key J₀ J₁ κ) i ⟨0, 1 - y⟩ ∈ ((trim J₀ J₁ κ x).2.1 (s i)).trace

/-- **The gates**: a Borel picture of the trimmed record with uniform bounds.

Asked only for `.redraw`.  The curve of `LabelRoom` misses the broad tubes of the crossed box and of both flanks, and ends on a face of the box of
the flank; a gate still has to go on from that face along the box to the actual flank. -/
def TrimGateStmt (κ : Shape) : Prop := MidSetupAt κ fun J₀ J₁ r₀ r₁ ρ N₀ B₀ =>
  J₀.LabelRoom κ → J₁.LabelRoom κ →
  ∃ (phys : (ℝ × ℝ) × Key × Key → Fin 2 → ℂ → Sph) (W : (ℝ × ℝ) × Key → Fin 2 → ℂ → Sph),
    (∀ i, Measurable fun p : ((ℝ × ℝ) × Key) × ℂ => W p.1 i p.2) ∧
    (∃ R : Set ((ℝ × ℝ) × Key), MeasurableSet R ∧
      (∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x → trim J₀ J₁ κ x ∈ R) ∧
      ∀ z ∈ R, ∀ i, ContinuousOn (W z i) withRails) ∧
    GateBounds phys (trimKeys J₀ J₁ κ r₀ r₁ ρ N₀ B₀) ∧
    GateLevels J₀ J₁ phys (trimKeys J₀ J₁ κ r₀ r₁ ρ N₀ B₀) ∧
    ∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x → TrimGateAt J₀ J₁ κ phys W x

/-- The closed gates miss the first hull and the path before the crossing. -/
def GatesClosed (J₀ J₁ : Junction) (κ : Shape) (phys : (ℝ × ℝ) × Key × Key → Fin 2 → ℂ → Sph) (x : MidChord) : Prop :=
  ∀ i, Disjoint (closure (phys (x.key J₀ J₁ κ) i '' withRails))
    (hull J₀ κ x.D₀ ∪ dilation (Real.exp (J₀.e.sign * x.height₀ J₀ κ)) '' ((J₀.box κ).F.box.toV (x.past J₀ κ)).trace)

/-- `TrimGateStmt` with closed gates which miss the first hull and the path before the crossing. -/
def TrimGateClosedStmt (κ : Shape) : Prop := MidSetupAt κ fun J₀ J₁ r₀ r₁ ρ N₀ B₀ =>
  J₀.LabelRoom κ → J₁.LabelRoom κ →
  ∃ (phys : (ℝ × ℝ) × Key × Key → Fin 2 → ℂ → Sph) (W : (ℝ × ℝ) × Key → Fin 2 → ℂ → Sph),
    (∀ i, Measurable fun p : ((ℝ × ℝ) × Key) × ℂ => W p.1 i p.2) ∧
    (∃ R : Set ((ℝ × ℝ) × Key), MeasurableSet R ∧
      (∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x → trim J₀ J₁ κ x ∈ R) ∧
      ∀ z ∈ R, ∀ i, ContinuousOn (W z i) withRails) ∧
    GateBounds phys (trimKeys J₀ J₁ κ r₀ r₁ ρ N₀ B₀) ∧
    GateLevels J₀ J₁ phys (trimKeys J₀ J₁ κ r₀ r₁ ρ N₀ B₀) ∧
    ∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x →
      TrimGateAt J₀ J₁ κ phys W x ∧ GatesClosed J₀ J₁ κ phys x

/-- The map of the rectangle onto the middle half of it. -/
def trimHalf (z : ℂ) : ℂ := ⟨z.re / 2, z.im⟩

theorem continuous_trimHalf : Continuous trimHalf :=
  Complex.equivRealProdCLM.symm.continuous.comp
    ((Complex.continuous_re.div_const 2).prodMk Complex.continuous_im)

theorem injective_trimHalf : Function.Injective trimHalf := by
  intro a b h
  have h₁ : a.re / 2 = b.re / 2 := congrArg Complex.re h
  have h₂ : (trimHalf a).im = (trimHalf b).im := by rw [h]
  exact Complex.ext (by linarith) h₂

theorem mapsTo_trimHalf_withRails : MapsTo trimHalf withRails withRails := by
  intro z hz
  refine ⟨?_, hz.2⟩
  show |z.re / 2| < 4
  rw [abs_div, abs_two]
  linarith [hz.1, abs_nonneg z.re]

theorem mapsTo_trimHalf_rect : MapsTo trimHalf rect rect := by
  intro z hz
  refine ⟨?_, hz.2⟩
  show |z.re / 2| < 4
  rw [abs_div, abs_two]
  linarith [hz.1, abs_nonneg z.re]

theorem mapsTo_trimHalf_rails : MapsTo trimHalf (withRails \ rect) (withRails \ rect) :=
  fun z hz => ⟨mapsTo_trimHalf_withRails hz.1, fun h => hz.2 ⟨hz.1.1, h.2⟩⟩

theorem image_trimHalf_transverse (f : ℂ → Sph) : (f ∘ trimHalf) '' transverse = f '' transverse := by
  have h : EqOn trimHalf id transverse := fun z hz =>
    Complex.ext (by simp [trimHalf, hz.2]) rfl
  rw [image_comp, image_congr h, image_id]

theorem image_trimHalf_subset (f : ℂ → Sph) : (f ∘ trimHalf) '' withRails ⊆ f '' withRails := by
  rw [image_comp]
  exact image_mono mapsTo_trimHalf_withRails.image_subset

/-- The gates of half the width satisfy the same clauses, and they are closed. -/
theorem trimGateAt_half {J₀ J₁ : Junction} {κ : Shape}
    {phys : (ℝ × ℝ) × Key × Key → Fin 2 → ℂ → Sph} {W : (ℝ × ℝ) × Key → Fin 2 → ℂ → Sph}
    {x : MidChord} (g : TrimGateAt J₀ J₁ κ phys W x) :
    TrimGateAt J₀ J₁ κ (fun k i => phys k i ∘ trimHalf) (fun p i => W p i ∘ trimHalf) x ∧
      GatesClosed J₀ J₁ κ (fun k i => phys k i ∘ trimHalf) x := by
  set phys' : (ℝ × ℝ) × Key × Key → Fin 2 → ℂ → Sph := fun k i => phys k i ∘ trimHalf with hphys'
  have htr : ∀ i, phys' (x.key J₀ J₁ κ) i '' transverse = phys (x.key J₀ J₁ κ) i '' transverse :=
    fun i => image_trimHalf_transverse _
  have hsub : ∀ i, phys' (x.key J₀ J₁ κ) i '' withRails ⊆ phys (x.key J₀ J₁ κ) i '' withRails :=
    fun i => image_trimHalf_subset _
  have hcut : firstCut J₀ J₁ κ phys' x = firstCut J₀ J₁ κ phys x := by
    simp only [firstCut, htr]
  -- the old gate joins the old base point of the halved gate to the new one
  have hjoin : ∀ i, phys (x.key J₀ J₁ κ) i ⟨-1, 1/2⟩ ∈ firstPart J₀ J₁ κ phys x := by
    intro i
    set seg : Set ℂ := (fun t : ℝ => (⟨t, 1/2⟩ : ℂ)) '' Icc (-2) (-1) with hseg
    have hsegr : seg ⊆ rect := by
      rintro w ⟨t, ht, rfl⟩
      refine ⟨?_, by norm_num, by norm_num⟩
      show |t| < 4
      rw [abs_lt]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hsegw : seg ⊆ withRails := fun w hw =>
      ⟨(hsegr hw).1, Ioo_subset_Icc_self (hsegr hw).2⟩
    have hsegc : IsPreconnected seg := by
      refine isPreconnected_Icc.image _ (Continuous.continuousOn ?_)
      exact Complex.equivRealProdCLM.symm.continuous.comp
        (continuous_id.prodMk continuous_const)
    have himc : IsPreconnected (phys (x.key J₀ J₁ κ) i '' seg) :=
      hsegc.image _ ((g.clear i).cont.mono hsegw)
    have himsub : phys (x.key J₀ J₁ κ) i '' seg ⊆ x.d.region \ firstCut J₀ J₁ κ phys x := by
      rintro p ⟨w, hw, rfl⟩
      have hre : w.re < 0 := by
        obtain ⟨t, ht, rfl⟩ := hw
        show t < 0
        linarith [ht.2]
      have hC := connectedComponentIn_subset _ _ ((g.sides i w (hsegr hw)).2 hre)
      refine ⟨(g.clear i).maps (hsegr hw), ?_⟩
      rintro (h | h)
      · exact hC.2 h
      · exact disjoint_left.1 (g.offHull i) (mem_image_of_mem _ (hsegw hw)) (Or.inr h)
    have h₂ : phys (x.key J₀ J₁ κ) i ⟨-2, 1/2⟩ ∈ phys (x.key J₀ J₁ κ) i '' seg :=
      mem_image_of_mem _ ⟨-2, ⟨le_rfl, by norm_num⟩, rfl⟩
    have h₁ : phys (x.key J₀ J₁ κ) i ⟨-1, 1/2⟩ ∈ phys (x.key J₀ J₁ κ) i '' seg :=
      mem_image_of_mem _ ⟨-1, ⟨by norm_num, le_rfl⟩, rfl⟩
    have h := himc.subset_connectedComponentIn h₂ himsub h₁
    have e := connectedComponentIn_eq (g.first i)
    unfold firstPart at e ⊢
    rw [e]
    exact h
  have hm1 : trimHalf ⟨-2, 1/2⟩ = ⟨-1, 1/2⟩ := Complex.ext (by norm_num [trimHalf]) rfl
  have hbase : basePt J₀ J₁ κ phys' x = phys (x.key J₀ J₁ κ) 0 ⟨-1, 1/2⟩ :=
    congrArg (phys (x.key J₀ J₁ κ) 0) hm1
  have hP : firstPart J₀ J₁ κ phys' x = firstPart J₀ J₁ κ phys x := by
    unfold firstPart
    rw [hcut, hbase]
    exact (connectedComponentIn_eq (hjoin 0)).symm
  have hU : connectedComponentIn (x.d.region \ ⋃ j, phys (x.key J₀ J₁ κ) j '' transverse)
        (basePt J₀ J₁ κ phys' x) =
      connectedComponentIn (x.d.region \ ⋃ j, phys (x.key J₀ J₁ κ) j '' transverse)
        (basePt J₀ J₁ κ phys x) := by
    rw [hbase]
    refine (connectedComponentIn_eq ?_).symm
    have hmono : x.d.region \ firstCut J₀ J₁ κ phys x ⊆
        x.d.region \ ⋃ j, phys (x.key J₀ J₁ κ) j '' transverse :=
      sdiff_le_sdiff_left subset_union_left
    have hb : basePt J₀ J₁ κ phys x ∈ x.d.region \ firstCut J₀ J₁ κ phys x :=
      connectedComponentIn_nonempty_iff.1 ⟨_, hjoin 0⟩
    exact (isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hb)
      ((connectedComponentIn_subset _ _).trans hmono)) (hjoin 0)
  refine ⟨?_, ?_⟩
  · refine
      { same := fun i w hw => g.same i (mapsTo_trimHalf_withRails hw)
        clear := fun i =>
          ⟨(g.clear i).cont.comp continuous_trimHalf.continuousOn mapsTo_trimHalf_withRails,
            (g.clear i).inj.comp injective_trimHalf.injOn mapsTo_trimHalf_withRails,
            (g.clear i).maps.comp mapsTo_trimHalf_rect,
            fun z hz => (g.clear i).off _ (mapsTo_trimHalf_rails hz)⟩
        disj := g.disj.mono (hsub 0) (hsub 1)
        first := fun i => ?_
        sides := fun i w hw => ?_
        arcs := fun m hm => ?_
        short₀ := fun t => ?_
        rails := fun i w hw => g.rails i _ (mapsTo_trimHalf_rails hw)
        behind := by rw [hP]; exact g.behind
        pathOnly := by rw [hP]; exact g.pathOnly
        away := fun i => (g.away i).mono_left (hsub i)
        offHull := fun i => (g.offHull i).mono_left (hsub i)
        offPast := fun i => (g.offPast i).mono_left (hsub i)
        near₀ := by rw [hP]; exact g.near₀
        far₀ := by simp only [htr]; rw [hU]; exact g.far₀
        low := fun i => (hsub i).trans (g.low i)
        early := fun i t => (inter_subset_inter_left _ (hsub i)).trans (g.early i t)
        foot := g.foot.imp fun s h => ⟨h.1, fun i => (h.2 i).imp fun y k => by
          show _ ∧ phys (x.key J₀ J₁ κ) i ⟨0 / 2, y⟩ ∈ _ ∧ phys (x.key J₀ J₁ κ) i ⟨0 / 2, 1 - y⟩ ∈ _
          rw [zero_div]; exact k⟩ }
    · rw [hP]
      show phys (x.key J₀ J₁ κ) i (trimHalf ⟨-2, 1/2⟩) ∈ _
      rw [hm1]
      exact hjoin i
    · simp only [htr]
      rw [hU]
      refine (g.sides i _ (mapsTo_trimHalf_rect hw)).trans ?_
      show w.re / 2 < 0 ↔ w.re < 0
      constructor <;> intro h <;> linarith
    · simp only [htr]
      rw [hU]
      exact ⟨(g.arcs m hm).1, (g.arcs m hm).2.mono_right (iUnion_mono hsub)⟩
    · simp only [htr]
      rw [hU]
      exact g.short₀ t
  · intro i
    set K : Set ℂ := Icc (-2 : ℝ) 2 ×ℂ Icc (0 : ℝ) 1 with hK
    have hKc : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
    have hKw : K ⊆ withRails := fun z hz => by
      refine ⟨?_, hz.2⟩
      have h := abs_le.2 (⟨hz.1.1, hz.1.2⟩ : -2 ≤ z.re ∧ z.re ≤ 2)
      linarith
    have hhalf : MapsTo trimHalf withRails K := fun z hz => by
      have h := abs_lt.1 hz.1
      refine ⟨⟨?_, ?_⟩, hz.2⟩
      · show -2 ≤ z.re / 2
        linarith [h.1]
      · show z.re / 2 ≤ 2
        linarith [h.2]
    have hcl : IsClosed (phys (x.key J₀ J₁ κ) i '' K) :=
      (hKc.image_of_continuousOn ((g.clear i).cont.mono hKw)).isClosed
    have hin : closure (phys' (x.key J₀ J₁ κ) i '' withRails) ⊆ phys (x.key J₀ J₁ κ) i '' K := by
      refine closure_minimal ?_ hcl
      rintro p ⟨z, hz, rfl⟩
      exact mem_image_of_mem _ (hhalf hz)
    refine Disjoint.mono_left (hin.trans (image_mono hKw)) (disjoint_union_right.2 ⟨?_, ?_⟩)
    · exact (g.offHull i).mono_right (subset_union_left.trans subset_union_left)
    · exact g.offPast i

/-- The gates of half the width have the uniform bounds, with half the constant. -/
theorem gateBounds_half {K : Type} {n : ℕ} {place : K → Fin n → ℂ → Sph} {s : Set K}
    (h : GateBounds place s) : GateBounds (fun k i => place k i ∘ trimHalf) s := by
  obtain ⟨δ, hδ, hδ1, h⟩ := h
  refine ⟨δ / 2, by linarith, by linarith, fun k hk i => ?_⟩
  obtain ⟨a, ha, hd, hr⟩ := h k hk i
  refine ⟨a / 2, ⟨by linarith [ha.1], by linarith [ha.2]⟩, ?_⟩
  have e : value ∘ (place k i ∘ trimHalf) ∘ stretch (a / 2) = value ∘ place k i ∘ stretch a := by
    funext z
    have hz : trimHalf (stretch (a / 2) z) = stretch a z :=
      Complex.ext (by simp only [trimHalf, stretch]; ring) rfl
    simp only [Function.comp_apply, hz]
  rw [e]
  refine ⟨hd.mono fun z hz => ⟨?_, hz.2⟩, by linarith⟩
  have := hz.1
  linarith [ha.1]

/-- The gates of half the width are closed. -/
theorem trimGate_closed {κ : Shape} (h : TrimGateStmt κ) : TrimGateClosedStmt κ := by
  intro J₀ J₁ hE hκ₀ hκ₁ r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀ hL₀ hL₁
  obtain ⟨phys, W, hW, ⟨R, hR, hOK, hc⟩, hgb, ⟨H, hgl⟩, hat⟩ :=
    h J₀ J₁ hE hκ₀ hκ₁ r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀ hL₀ hL₁
  refine ⟨fun k i => phys k i ∘ trimHalf, fun p i => W p i ∘ trimHalf, fun i => ?_,
    ⟨R, hR, hOK, fun z hz i =>
      (hc z hz i).comp continuous_trimHalf.continuousOn mapsTo_trimHalf_withRails⟩,
    gateBounds_half hgb, ⟨H, fun k hk i => ?_⟩, fun x ok hs => trimGateAt_half (hat x ok hs)⟩
  · exact (hW i).comp (measurable_fst.prodMk (continuous_trimHalf.measurable.comp measurable_snd))
  · have e : trimHalf rCenter = rCenter :=
      Complex.ext (by simp [trimHalf, rCenter]) rfl
    show |level (phys k i (trimHalf rCenter)) - _| ≤ H ∨ |level (phys k i (trimHalf rCenter)) - _| ≤ H
    rw [e]
    exact hgl k hk i

/-- The clauses which speak of the alternative chord. -/
structure TrimAltAt (J₀ J₁ : Junction) (κ : Shape) (alt : (ℝ × ℝ) × Key → ChordData)
    (phys : (ℝ × ℝ) × Key × Key → Fin 2 → ℂ → Sph) (x : MidChord) (N : ℕ) (B : ℝ) : Prop where
  bounded₁ : (alt (trim J₀ J₁ κ x)).bounded N B
  clearAlt : ∀ i, ClearPic (alt (trim J₀ J₁ κ x)) (phys (x.key J₀ J₁ κ) i)
  rails : ∀ i, ∀ z ∈ withRails \ rect, ∀ u v : Sph,
    Tendsto (fun n => InverseOn x.d.f half (phys (x.key J₀ J₁ κ) i (inner n z))) atTop (𝓝 u) →
    Tendsto (fun n => InverseOn (alt (trim J₀ J₁ κ x)).f half (phys (x.key J₀ J₁ κ) i (inner n z)))
      atTop (𝓝 v) →
    x.d.sameReading (alt (trim J₀ J₁ κ x)) u v
  sidesAlt : ∀ i, ∀ w ∈ rect, (phys (x.key J₀ J₁ κ) i w ∈
    connectedComponentIn
      ((alt (trim J₀ J₁ κ x)).region \ ⋃ j, phys (x.key J₀ J₁ κ) j '' transverse)
      (basePt J₀ J₁ κ phys x) ↔ w.re < 0)
  same : connectedComponentIn ((alt (trim J₀ J₁ κ x)).region \ firstCut J₀ J₁ κ phys x)
    (basePt J₀ J₁ κ phys x) = firstPart J₀ J₁ κ phys x
  start₁ : (alt (trim J₀ J₁ κ x)).launch = x.d.launch
  tip₁ : ∀ u ∈ closure half, (alt (trim J₀ J₁ κ x)).f u = x.d.launch → u = pt 0
  near₁ : ∀ᶠ w in 𝓝[half] (pt 0), (alt (trim J₀ J₁ κ x)).f w ∈ firstPart J₀ J₁ κ phys x
  goal₁ : (alt (trim J₀ J₁ κ x)).goal = J₁.e.turn (pt 0)
  far₁ : ∀ᶠ w in 𝓝[half] pole, (alt (trim J₀ J₁ κ x)).f w ∈
    connectedComponentIn
      ((alt (trim J₀ J₁ κ x)).region \ ⋃ i, phys (x.key J₀ J₁ κ) i '' transverse)
      (basePt J₀ J₁ κ phys x)
  reads : ∀ (l : Filter Sph) [NeBot l], l ≤ 𝓟 (firstPart J₀ J₁ κ phys x) →
    ∀ u ∈ closure half \ half, ∀ v ∈ closure half \ half, ∀ p ∉ hull J₁ κ x.D₁,
    Tendsto id l (𝓝 p) → Tendsto (InverseOn x.d.f half) l (𝓝 u) →
      Tendsto (InverseOn (alt (trim J₀ J₁ κ x)).f half) l (𝓝 v) →
        x.d.sameReading (alt (trim J₀ J₁ κ x)) u v
  clean : ∀ u ∈ (alt (trim J₀ J₁ κ x)).w.marks, u ≠ 0 →
    (alt (trim J₀ J₁ κ x)).f (realPt u) ∉ window J₁ x.D₁

/-- **The alternative chord**, for any gates as above with a Borel picture. -/
def TrimAltStmt (κ : Shape) : Prop := MidSetupAt κ fun J₀ J₁ r₀ r₁ ρ N₀ B₀ =>
  J₀.LabelRoom κ → J₁.LabelRoom κ →
  ∀ (phys : (ℝ × ℝ) × Key × Key → Fin 2 → ℂ → Sph) (W : (ℝ × ℝ) × Key → Fin 2 → ℂ → Sph),
    (∀ i, Measurable fun p : ((ℝ × ℝ) × Key) × ℂ => W p.1 i p.2) →
    (∃ R : Set ((ℝ × ℝ) × Key), MeasurableSet R ∧
      (∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x → trim J₀ J₁ κ x ∈ R) ∧
      ∀ z ∈ R, ∀ i, ContinuousOn (W z i) withRails) →
    (∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x → TrimGateAt J₀ J₁ κ phys W x) →
    (∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x → GatesClosed J₀ J₁ κ phys x) →
    ∃ (N : ℕ) (B : ℝ), 0 < B ∧ ∃ (alt : (ℝ × ℝ) × Key → ChordData),
      Measurable alt ∧ Measurable (fun p : ((ℝ × ℝ) × Key) × Sph => (alt p.1).f p.2) ∧
      (∃ R : Set ((ℝ × ℝ) × Key), MeasurableSet R ∧
        (∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x → trim J₀ J₁ κ x ∈ R) ∧
        ∀ z ∈ R, (alt z).good) ∧
      (∀ x y : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → y.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ →
        HalfFlanks x → HalfFlanks y →
        x.key J₀ J₁ κ = y.key J₀ J₁ κ → ∀ Z : Region, IsOpen Z → x.d.agrees y.d Z →
          (alt (trim J₀ J₁ κ x)).agrees (alt (trim J₀ J₁ κ y)) Z) ∧
      (∀ x y : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → y.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ →
        HalfFlanks x → HalfFlanks y →
        x.key J₀ J₁ κ = y.key J₀ J₁ κ → ∀ J ∈ ({J₀, J₁} : Set Junction), ∀ a : ℝ,
          (∀ s, OrderedMatch (J.e.near a) (x.c s) (y.c s)) →
          InOrder (alt (trim J₀ J₁ κ x)) (alt (trim J₀ J₁ κ y)) (J.e.near a)) ∧
      ∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x →
        TrimAltAt J₀ J₁ κ alt phys x N B

/-- The tip of the path has one preimage. -/
def TrimTipStmt (κ : Shape) : Prop := MidSetupAt κ fun J₀ J₁ r₀ r₁ ρ N₀ B₀ =>
  ∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x →
    ∀ u ∈ closure half, x.d.f u = x.d.launch → u = pt 0

theorem trim_bounded_mono {d : ChordData} {N N' : ℕ} {B B' : ℝ} (h : d.bounded N B) (hN : N ≤ N')
    (hB : B ≤ B') : d.bounded N' B' :=
  fun s => ⟨(h s).1.trans hN, fun r hr => ((h s).2 r hr).trans hB⟩

theorem trimAltPicturesF_of_parts {κ : Shape} (hG : TrimGateStmt κ) (hA : TrimAltStmt κ)
    (hT : TrimTipStmt κ) : TrimAltPicturesF κ := by
  intro J₀ J₁ hE hκ₀ hκ₁ r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀ hL₀ hL₁
  obtain ⟨phys, W, hW, ⟨R₁, hR₁, hOK₁, hc₁⟩, hgb, hgl, hat⟩ :=
    trimGate_closed hG J₀ J₁ hE hκ₀ hκ₁ r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀ hL₀ hL₁
  obtain ⟨N, B, hB, alt, halt, haltf, ⟨R₂, hR₂, hOK₂, hc₂⟩, hloc, hord, haa⟩ :=
    hA J₀ J₁ hE hκ₀ hκ₁ r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀ hL₀ hL₁ phys W hW ⟨R₁, hR₁, hOK₁, hc₁⟩
      (fun x ok hs => (hat x ok hs).1) (fun x ok hs => (hat x ok hs).2)
  have htip := hT J₀ J₁ hE hκ₀ hκ₁ r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀
  refine ⟨max N N₀, max B B₀, lt_of_lt_of_le hB (le_max_left _ _), alt, phys, W, halt, haltf, hW,
    ⟨R₁ ∩ R₂, hR₁.inter hR₂, fun x ok hs => ⟨hOK₁ x ok hs, hOK₂ x ok hs⟩,
      fun z hz => ⟨hc₂ z hz.2, hc₁ z hz.1⟩⟩,
    fun x ok hs i => ?_, hloc, hord, hgb, hgl, fun x ok hs => ?_⟩
  · have e := (hat x ok hs).1.same i
    have h := (haa x ok hs).clearAlt i
    have hsub : rect ⊆ withRails := fun w (hw : |w.re| < 4 ∧ w.im ∈ Ioo (0:ℝ) 1) =>
      (⟨hw.1, Ioo_subset_Icc_self hw.2⟩ : |w.re| < 4 ∧ w.im ∈ Icc (0:ℝ) 1)
    exact ⟨h.cont.congr e, h.inj.congr e.symm,
      h.maps.congr (e.symm.mono hsub), fun z hz => by rw [e hz.1]; exact h.off z hz⟩
  · have g := (hat x ok hs).1
    have a := haa x ok hs
    refine ⟨?_, ?_⟩
    · exact
        { bounded₀ := trim_bounded_mono ok.bounded (le_max_right _ _) (le_max_right _ _)
          bounded₁ := trim_bounded_mono a.bounded₁ (le_max_left _ _) (le_max_left _ _)
          same := g.same, clear := g.clear, disj := g.disj, rails := a.rails
          part := ⟨_, _, rfl, rfl, fun i w hw => ⟨g.sides i w hw, a.sidesAlt i w hw⟩, g.arcs⟩
          short₀ := g.short₀ }
    · exact
        { away := g.away, same := a.same, start₁ := a.start₁, tip₀ := htip x ok hs
          tip₁ := a.tip₁, near₀ := g.near₀, near₁ := a.near₁, goal₁ := a.goal₁, far₀ := g.far₀
          far₁ := a.far₁, reads := a.reads, clean := a.clean }

end IGBlueprint.Lib.N11_4
