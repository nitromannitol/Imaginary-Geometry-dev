import IGBlueprint.Lib.N11_4TrimGateStmt

/-! # Node 11.4: the gates of half the width are closed

The proof is w1's (`team/w1` e92d436a0, `proposals/w1-trimgate`), copied into a module of its own,
so that the common file `N11_4TrimGateStmt` is not changed.  The theorem is renamed
`trimGate_closed_ofHalf`. -/



set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N11_4

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg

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
        far₀ := by simp only [htr]; rw [hU]; exact g.far₀ }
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
theorem trimGate_closed_ofHalf {κ : Shape} (h : TrimGateStmt κ) : TrimGateClosedStmt κ := by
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


end IGBlueprint.Lib.N11_4
