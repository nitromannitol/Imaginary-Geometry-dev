import IGBlueprint.Lib.N11_4TgjPth
import IGBlueprint.Lib.N11_4Tgr
import IGBlueprint.Lib.N11_4Tgs
import IGBlueprint.Lib.N11_4TtpFin
import IGBlueprint.Lib.N11_4FarArc
import IGBlueprint.Lib.N1_2Mark
import IGBlueprint.Lib.N62_6FinGlu
import IGBlueprint.Lib.N11_1FinFinA
import IGBlueprint.Lib.N6_5Dilate

/-! # Node 11.4: `ReadStep .redraw`

The clauses of `TrimGateAt` from the two gates. The gates lie in the closed half plane, off the hull `backN` and off `C`, so between the levels (`gate_half`,
`gate_near`, `far_hull`). An arc is a continuation of the crossing (`goes_of`), so it lies in `C`; it leaves the tip on the side of the tip (`arc_in`). -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Tgj
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg IGBlueprint.Lib.N11_4Tfa IGBlueprint.Lib.N11_4Tga

local notation "I" => unitInterval

variable {J J₀ J₁ : Junction} {x : MidChord} {r₀ r₁ : Side → ℝ} {ρ : Side → Sph → ℝ} {N₀ : ℕ} {B₀ : ℝ}

theorem region_half (ok : x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀) : x.d.region ⊆ half := ok.good.2.2

theorem trans_sub (G : Fin 2 → ℂ → Sph) (i : Fin 2) : G i '' transverse ⊆ G i '' withRails := image_mono fun _ h => h.1

/-- The crossing lies in the half plane. -/
theorem cross_half (hJ : J₀.OK) (ok : x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀) {p : Sph}
    (hp : p ∈ dilation (Real.exp (J₀.e.sign * x.height₀ J₀ .redraw)) '' (x.cross J₀ .redraw).trace) : p ∈ half := by
  obtain ⟨q, hq, rfl⟩ := hp
  obtain ⟨z, hz, rfl⟩ := (N11_4F.cross_crosses (κ := .redraw) hJ trivial ok).2.2.2 hq
  exact (dilP_half (Real.exp_pos _) _).2 ((N11_4F.tip_facts (κ := .redraw) hJ trivial ok).2.1 ⟨z, hz.1.1, rfl⟩)

/-- The hull of an end is near that end. -/
theorem hull_near (hJ : J.OK) (D : ℝ) : hull J .redraw D ⊆ J.e.near (D - 5 * J.L) := by
  rw [hull_eq]
  rintro _ ⟨p, hp, rfl⟩
  have h : p ∈ lev J 5 := cap_lev hJ.pos (by norm_num) (hp.elim (fun h => low_cap hJ h) fun h => by
    obtain ⟨t, h⟩ := mem_iUnion.1 h
    exact hid_cap hJ t h)
  rw [up_near]
  exact N11_4Rdn.near_mono (by have := deep_ge hJ D; linarith) h

theorem heights (E : MidChord.Ends J₀ J₁) (ok : x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀) : 38 * J₀.L ≤ x.D₀ + x.D₁ := by
  have a0 := N11_4Tff.off_le E.ok₀ .redraw
  have a1 := N11_4Tff.off_le E.ok₁ .redraw
  have a2 : 40 * J₀.L ≤ (x.D₀ + (J₀.box .redraw).off) + (x.D₁ + (J₁.box .redraw).off) := ok.apart
  rw [← E.scale] at a1
  linarith

/-- An inner point of the image of a curve is the image of an inner point. (`N80_3Fin.open_map`; its module imports the open steps of 79.1.) -/
theorem open_map {A : Curve} {f : Sph → Sph} (hf : Continuous f) : (A.map f).openTrace ⊆ f '' A.openTrace := by
  have hF : ContinuousOn (f ∘ A.run) (Icc (0 : ℝ) 1) := hf.comp_continuousOn (N1_2.continuousOn_run A)
  obtain ⟨φ, -, -, -, h0, h1, h2, h3⟩ := N11_1FinFin.clock_exists hF
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨s, hs, rfl⟩ := h2 t ⟨ht.1.le, ht.2.le⟩
  refine ⟨A.run s, ⟨s, ⟨lt_of_le_of_ne hs.1 ?_, lt_of_le_of_ne hs.2 ?_⟩, rfl⟩, (h3 s hs).symm⟩
  · rintro rfl; rw [h0] at ht; exact lt_irrefl _ ht.1
  · rintro rfl; rw [h1] at ht; exact lt_irrefl _ ht.2

/-- An arc, in the coordinates of the box, continues the crossing. -/
theorem goes_of (ok : x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀) {m : Curve} (hm : x.Arc J₀ J₁ .redraw m) :
    Goes J₀ .redraw (x.cross J₀ .redraw) (zoomEnd J₀.e (x.height₀ J₀ .redraw) m) where
  simple := N6_5.simple_map_dilation hm.simple (Real.exp_pos _)
  start := by
    have e : (zoomEnd J₀.e (x.height₀ J₀ .redraw) m).start = dilation (Real.exp (-(J₀.e.sign * x.height₀ J₀ .redraw))) m.start :=
      N62_6Fin.start_map' (dil_ct _).continuousOn
    rw [e, hm.start, ok.tip]
    exact (N11_4F.cross_finish ok).symm
  inside := fun p hp => by
    obtain ⟨q, hq, rfl⟩ := open_map (dil_ct _) hp
    exact (dilP_half (Real.exp_pos _) _).2 (region_half ok (hm.inside hq))
  central := hm.central₀
  center := hm.center₀

/-- **An arc lies in `C`.** -/
theorem arc_far (ok : x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀) {N C : Set Sph} {KA : Set Curve} {KB : Side → Set Curve}
    (H : Hull J₀ .redraw (x.key J₀ J₁ .redraw).2.1 N C KA KB) {m : Curve} (hm : x.Arc J₀ J₁ .redraw m) : m.trace ⊆ dilation (scl J₀ x) '' C := by
  intro p hp
  have h := H.goes _ (goes_of ok hm)
  refine ⟨dilation (Real.exp (J₀.e.sign * (J₀.box .redraw).off)) (dilation (Real.exp (-(J₀.e.sign * x.height₀ J₀ .redraw))) p), h ?_, ?_⟩
  · show _ ∈ ((m.map _).map _).trace
    rw [N30_2Trace.trace_map _ (dil_ct _), N30_2Trace.trace_map _ (dil_ct _)]
    exact mem_image_of_mem _ (mem_image_of_mem _ hp)
  · rw [dil_box, dil_neg]

/-- **An arc leaves the tip on the side of the tip.** -/
theorem arc_in {d : ChordData} (hd : d.good) (tip : ∀ u ∈ closure half, d.f u = d.launch → u = pt 0) {V S : Set Sph} {b : Sph}
    (hV : V = connectedComponentIn (d.region \ S) b) (near : ∀ᶠ w in 𝓝[half] (pt 0), d.f w ∈ V) {m : Curve} (h0 : m.start = d.launch)
    (hi : m.openTrace ⊆ d.region) (hS : Disjoint m.trace S) : m.openTrace ⊆ V := by
  have hr := N11_3Fin.run_cont m
  have hsub : m.openTrace ⊆ d.region \ S := fun p hp => ⟨hi hp, disjoint_left.1 hS (image_mono Ioo_subset_Icc_self hp)⟩
  have hc : IsPreconnected m.openTrace := isPreconnected_Ioo.image _ (hr.mono Ioo_subset_Icc_self)
  obtain ⟨O, hO, h1, h2⟩ := mem_nhdsWithin.1 near
  have hK : IsCompact (d.f '' (closure half \ O)) :=
    (isClosed_closure.sdiff hO).isCompact.image_of_continuousOn (hd.2.1.2.mono sdiff_subset)
  have hl : m.run 0 ∈ (d.f '' (closure half \ O))ᶜ := by
    rintro ⟨u, hu, e⟩
    exact hu.2 (tip u hu.1 (e.trans h0) ▸ h1)
  have ev : ∀ᶠ u in 𝓝[I] (0 : ℝ), m.run u ∈ (d.f '' (closure half \ O))ᶜ := (hr 0 I0).eventually (hK.isClosed.isOpen_compl.mem_nhds hl)
  have ev' : ∀ᶠ u in 𝓝[>] (0 : ℝ), m.run u ∈ (d.f '' (closure half \ O))ᶜ :=
    ev.filter_mono (nhdsWithin_le_of_mem (mem_of_superset (Ioc_mem_nhdsGT one_pos) Ioc_subset_Icc_self))
  obtain ⟨u, hu, hu'⟩ := (ev'.and (Ioo_mem_nhdsGT one_pos)).exists
  have hu1 : m.run u ∈ m.openTrace := ⟨u, hu', rfl⟩
  obtain ⟨w, hw, e⟩ := hi hu1
  have hwO : w ∈ O := by
    by_contra k
    exact hu ⟨w, ⟨subset_closure hw, k⟩, e⟩
  have hmV : m.run u ∈ V := e ▸ h2 ⟨hwO, hw⟩
  rw [hV] at hmV ⊢
  rw [connectedComponentIn_eq hmV]
  exact hc.subset_connectedComponentIn hu1 hsub

/-- **L6. The clauses of `TrimGateAt` from two gates.** -/
theorem readStep : N11_4Tga.ReadStep .redraw := by
  intro J₀ J₁ E hκ₀ hκ₁ r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀ _ x ok hx N C KA KB _ H C' phys W hC hA hB hW S
  have hJ := E.ok₀
  have hL := hJ.pos
  have hG := heights E ok
  have htip := N11_4Ttp.trimTip .redraw J₀ J₁ E hκ₀ hκ₁ r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀ x ok hx
  set G := phys (x.key J₀ J₁ .redraw) with hGd
  have reg : closure x.d.region ⊆ closure half := closure_mono (region_half ok)
  -- the rails
  have rails : ∀ i, ∀ w ∈ withRails \ rect, G i w ∈ (⋃ t, ((trim J₀ J₁ .redraw x).2.1 t).trace) ∪
      dilation (Real.exp (J₀.e.sign * x.height₀ J₀ .redraw)) '' (x.cross J₀ .redraw).trace := fun i w hw => by
    obtain ⟨q, hq, e⟩ := S.rails i w hw
    rw [← e]
    rcases hq with hq | hq
    · exact Or.inr (hA (mem_image_of_mem _ hq)).1
    · exact Or.inl (mem_iUnion.2 ⟨_, hB _ (mem_image_of_mem _ hq)⟩)
  -- the gates lie in the closed half plane
  have gh : ∀ i, G i '' withRails ⊆ closure half := by
    rintro i _ ⟨w, hw, rfl⟩
    by_cases h : w ∈ rect
    · exact subset_closure (region_half ok ((S.clear i).maps h))
    · rcases rails i w ⟨hw, h⟩ with k | k
      · obtain ⟨t, k⟩ := mem_iUnion.1 k
        exact (hx t).1.2.2 (trim_flank_sub J₀ J₁ .redraw x t k)
      · exact subset_closure (cross_half hJ ok k)
  -- and near the first end
  have gn : ∀ i, G i '' withRails ⊆ J₀.e.near (x.D₀ - 14 * J₀.L) := fun i p hp => by
    by_contra k
    refine disjoint_left.1 (S.offC i) hp ((mem_dil _).2 (hC _ (H.far ⟨N11_4Tff.dil_cl (Real.exp_pos _) (gh i hp), fun h => k ?_⟩)))
    rw [N11_4F.near_dil] at h
    rwa [show x.D₀ - 14 * J₀.L = -(14 * J₀.L) + x.D₀ by ring]
  have far : ∀ i, Disjoint (G i '' withRails) (J₁.e.near (x.D₁ - 13 * J₁.L)) := fun i => disjoint_left.2 fun p hp k =>
    N11_4Tff.ends_apart E.other (by rw [← E.scale]; linarith) (gn i hp) k
  have h₁ : hull J₁ .redraw x.D₁ ⊆ J₁.e.near (x.D₁ - 13 * J₁.L) :=
    (hull_near E.ok₁ _).trans (N11_4Rdn.near_mono (by have := E.ok₁.pos; linarith))
  have goff : ∀ i, Disjoint (G i '' withRails) (hull J₁ .redraw x.D₁) := fun i => (far i).mono_right h₁
  -- the parts
  have fp : firstPart J₀ J₁ .redraw phys x ⊆ tipSide x.d G := connectedComponentIn_mono _ (sdiff_subset_sdiff_right subset_union_left)
  have ts : closure (tipSide x.d G) ⊆ closure half := (closure_mono ((connectedComponentIn_subset _ _).trans sdiff_subset)).trans reg
  have back : ∀ p ∈ closure half, p ∈ hull J₀ .redraw x.D₀ ∪ dilation (Real.exp (J₀.e.sign * x.height₀ J₀ .redraw)) '' vMid (J₀.box .redraw).F.box →
      p ∈ dilation (scl J₀ x) '' backN J₀ .redraw := fun p hp h => h.elim (fun h => hull_back hJ h hp) fun h => vmid_back hJ h
  exact
    { same := hW
      clear := S.clear
      disj := S.disj
      sides := S.sides
      arcs := fun m hm => by
        have h1 : Disjoint m.trace (⋃ j, G j '' withRails) := disjoint_iUnion_right.2 fun j =>
          ((S.offC j).mono_right ((arc_far ok H hm).trans (image_mono (hC _)))).symm
        refine ⟨arc_in ok.good htip rfl ?_ hm.start hm.inside (h1.mono_right (iUnion_mono fun j => trans_sub G j)), h1⟩
        have := S.near ∅ isClosed_empty (fun _ => empty_disjoint _) (empty_disjoint _)
        rwa [union_empty] at this
      short₀ := fun t p hp => by
        rcases flank_parts E ok hx t hp.2 with h | h
        · exact absurd (hull_back hJ h (ts hp.1)) (disjoint_left.1 S.shut hp.1)
        · exact h
      rails := rails
      behind := disjoint_left.2 fun p hp h => disjoint_left.1 S.shut (closure_mono fp hp) (back p (ts (closure_mono fp hp)) h)
      pathOnly := fun p hp => by
        have h1 := closure_mono fp hp.1
        rcases path_parts hJ ok hp.2 with ⟨q, hq, rfl⟩ | h
        · exact absurd (past_back hJ ok hq ((dil_cl' _).1 (ts h1))) (disjoint_left.1 S.shut h1)
        · exact h
      away := fun i => (far i).mono_right (N11_4Rdn.near_mono (by have := E.ok₁.pos; linarith))
      offHull := fun i => disjoint_left.2 fun p hp h => h.elim (fun h => disjoint_left.1 (S.offN i) hp (back p (gh i hp) h)) fun h =>
        disjoint_left.1 (goff i) hp h
      offPast := fun i => disjoint_left.2 fun p hp h => by
        obtain ⟨q, hq, rfl⟩ := h
        exact disjoint_left.1 (S.offN i) hp (past_back hJ ok hq ((dil_cl' _).1 (gh i hp)))
      near₀ := S.near _ (N11_4Tff.hull_closed E.ok₁ .redraw x.D₁) (fun i => (goff i).symm) (disjoint_left.2 fun p hp h =>
        N11_4Tff.path_off E hκ₀ ok (hA h).2 (subset_closure (cross_half hJ ok (hA h).1)) (h₁ hp))
      far₀ := S.far
      first := S.base _ (N11_4Tff.hull_closed E.ok₁ .redraw x.D₁) (fun i => (goff i).symm) (disjoint_left.2 fun p hp h =>
        N11_4Tff.path_off E hκ₀ ok (hA h).2 (subset_closure (cross_half hJ ok (hA h).1)) (h₁ hp))
      low := N11_4Tgr.low_of ok H hC S
      early := N11_4Tgr.early_of E ok hx H hC S
      foot := ⟨_, N11_4Tgs.side_inj J₀.e, fun i => (S.foot i).imp fun _ h => ⟨h.1, (hA h.2.1).1, hB _ h.2.2⟩⟩ }

end IGBlueprint.Lib.N11_4Tgj
