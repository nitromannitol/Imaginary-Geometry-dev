import IGBlueprint.Lib.N11_4WlkRbaKey
import IGBlueprint.Lib.N11_4WlkChd
import IGBlueprint.Lib.N11_4WlkFrC

/-!
# Node 11.4, `BaseStep`: the end is joined to the box

`exists_join`: the end is joined to the box off the cut of a key, inside the fixed hull, by one use of Janiszewski's theorem.
`F` is the lower side with the flanks which have a shield: off it the region of the chord joins the end to the box. `Z` is the
far side with the late parts of these flanks and the neighbourhood `O` of the fixed cut: off it the set `R` joins them.
`F ∩ Z` is the far part of the lower side with the late parts, and each late part runs to the other end; so it is connected.

Copy of `N11_4RbaJoin` for a walk, written by `scratch/F114K/go2.py`: `Fit J` for `Fit J`, `Chd` for `x.OK J .redraw`, the level `6L`
for `5L`; the proofs are the same.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric

namespace IGBlueprint.Lib.N11_4Wlk.Rba

open IGBlueprint.Lib.N11_4Rba

open IGBlueprint IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre
open IGBlueprint.Lib.N11_4Rdg

variable {J : Junction} {P : Set Sph} {r₀ : ℝ} {K₁ U₀ S O R : Set Sph} {x : DepChord} {r : Side → ℝ} {N₀ : ℕ} {B₀ : ℝ}

theorem near_conn (e : End) (d : ℝ) : IsPreconnected (e.near d) := by
  have h : e.near d = (turnHomeo e).symm '' (pt '' ball (0 : ℂ) (Real.exp (-d))) := by
    rw [near_eq_preimage, (turnHomeo e).symm.image_eq_preimage_symm]; rfl
  rw [h]
  exact ((convex_ball _ _).isPreconnected.image _ OnePoint.continuous_coe.continuousOn).image _
    (turnHomeo e).symm.continuous.continuousOn

/-- The lower side with the flanks which have a shield. -/
def Wl (J : Junction) (x : DepChord) : Set Sph := halfᶜ ∪ ⋃ i : Sh J, flk J x i.1

/-- The region of the chord is off the flanks. -/
theorem region_off (ok : Chd J x r N₀ B₀) : Disjoint (x.zoomed J .redraw).region (Wl J x) := by
  obtain ⟨z, hz, e⟩ := comp_depCut ok
  rw [disjoint_left]
  intro p hp h
  rw [e] at hp
  refine connectedComponentIn_subset _ _ hp ?_
  rcases h with h | h
  · exact halfCompl_subset_depCut J .redraw x h
  · obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 h
    exact mem_image_of_mem _ (Or.inr (mem_iUnion.2 ⟨i.1, hq⟩))

/-- Near the end the region of the chord holds a connected set which ends there. -/
theorem region_tail (ok : Chd J x r N₀ B₀) {V : Set Sph} (hV : V ∈ 𝓝 (J.e.turn (pt 0))) :
    ∃ T : Set Sph, IsPreconnected T ∧ T.Nonempty ∧ T ⊆ (x.zoomed J .redraw).region ∧ T ⊆ V ∧ J.e.turn (pt 0) ∈ closure T := by
  have hf := ok.good.2.1
  set f := (x.zoomed J .redraw).f with hfd
  have h0 : pt 0 ∈ closure half := by simpa [realPt] using N2_9.realPt_mem_closure_half 0
  have hc : Continuous fun y : ℝ => pt ((y : ℂ) * I) := OnePoint.continuous_coe.comp (by fun_prop)
  have hh : ∀ y : ℝ, 0 < y → pt ((y : ℂ) * I) ∈ half := fun y hy => (N11_4FrD.half_eq _).2 (by simpa using hy)
  have hl : f (pt 0) = J.e.turn (pt 0) := ok.launch
  have ht : Tendsto (fun y : ℝ => f (pt ((y : ℂ) * I))) (𝓝[>] 0) (𝓝 (J.e.turn (pt 0))) := by
    rw [← hl]
    refine (hf.2 _ h0).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · exact ((hc.tendsto' 0 (pt 0) (by simp)).mono_left nhdsWithin_le_nhds)
    · exact eventually_mem_nhdsWithin.mono fun y hy => subset_closure (hh y hy)
  obtain ⟨ε, hε, hεV⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (ht hV)
  have hε' : (0 : ℝ) < ε := hε
  refine ⟨(fun y : ℝ => f (pt ((y : ℂ) * I))) '' Ioo 0 ε, ?_, ⟨_, mem_image_of_mem _ (⟨half_pos hε', half_lt_self hε'⟩ : ε / 2 ∈ Ioo 0 ε)⟩,
    ?_, image_subset_iff.2 hεV, ?_⟩
  · exact isPreconnected_Ioo.image _ (hf.2.comp hc.continuousOn fun y hy => subset_closure (hh y hy.1))
  · rintro _ ⟨y, hy, rfl⟩
    exact mem_image_of_mem _ (hh y hy.1)
  · exact mem_closure_of_tendsto ht (Filter.mem_of_superset (Ioo_mem_nhdsGT hε') fun y hy => mem_image_of_mem _ hy)

/-- **The end is joined to the box.** -/
theorem exists_join (hJ : Fit J) {Z : Set Sph} (sP : Seat J P Z) (B : Base J P r₀ K₁ U₀ S O R)
    (hPh : halfᶜ ⊆ P) (hPb : Disjoint P (J.box .free).F.box.area) (ok : Chd J x r N₀ B₀) (Fl : Flanks J P Z x) :
    ∃ C ⊆ S, IsConnected C ∧ J.e.turn (pt 0) ∈ C ∧ ctr J ∈ C ∧
      IsPreconnected (C \ {J.e.turn (pt 0)}) ∧ C \ {J.e.turn (pt 0)} ⊆ (rcut J K₁ (x.key J))ᶜ := by
  have F := Fl.facts
  have hL := hJ.pos
  have hG := fun i : Sh J => exists_cut2 hJ sP B Fl i.2
  choose G s hG using hG
  have := finite_sh J
  set lo := (J.e.near (-(11 / 2 * J.L)))ᶜ with hlo
  set Lt : Set Sph := ⋃ i, G i '' Icc (s i) 1 with hLt
  set Z : Set Sph := lo ∪ Lt ∪ closure O with hZ
  have sub1 : ∀ i, Icc (s i) 1 ⊆ Icc (0 : ℝ) 1 := fun i => Icc_subset_Icc_left (hG i).s_mem.1
  have gl : ∀ i, J.e.turn pole ∈ G i '' Icc (s i) 1 := fun i => ⟨1, ⟨(hG i).s_mem.2, le_rfl⟩, (hG i).fin⟩
  have cW : IsClosed (Wl J x) := N15_3Acc.isClosed_compl_half.union (isClosed_iUnion_of_finite fun i => by
    rw [← (hG i).im]; exact (isCompact_Icc.image_of_continuousOn (hG i).cont).isClosed)
  have cZ : IsClosed Z := ((N11_4FrD.far_closed _ _).union (isClosed_iUnion_of_finite fun i =>
    (isCompact_Icc.image_of_continuousOn ((hG i).cont.mono (sub1 i))).isClosed)).union isClosed_closure
  -- the intersection
  have hWZ : Wl J x ∩ Z = (halfᶜ ∩ lo) ∪ Lt := by
    refine Subset.antisymm ?_ (union_subset (fun p hp => ⟨Or.inl hp.1, Or.inl (Or.inl hp.2)⟩) fun p hp => ⟨?_, Or.inl (Or.inr hp)⟩)
    · rintro p ⟨hp | hp, hz⟩
      · rcases hz with (hz | hz) | hz
        · exact Or.inl ⟨hp, hz⟩
        · exact Or.inr hz
        · exact absurd (hPh hp) (disjoint_left.1 B.offP hz)
      · obtain ⟨i, hp⟩ := mem_iUnion.1 hp
        rw [← (hG i).im] at hp
        obtain ⟨u, hu, rfl⟩ := hp
        rcases le_total (s i) u with h | h
        · exact Or.inr (mem_iUnion.2 ⟨i, u, ⟨h, hu.2⟩, rfl⟩)
        · rcases hz with (hz | hz) | hz
          · exact absurd (near_sub _ (by linarith) ((hG i).near u ⟨hu.1, h⟩)) hz
          · exact Or.inr hz
          · exact absurd ((hG i).inP u ⟨hu.1, h⟩) (disjoint_left.1 B.offP hz)
    · obtain ⟨i, hp⟩ := mem_iUnion.1 hp
      exact Or.inr (mem_iUnion.2 ⟨i, (hG i).im ▸ image_mono (sub1 i) hp⟩)
  have hconn : IsPreconnected (Wl J x ∩ Z) := by
    rw [hWZ]
    have g0 : J.e.turn pole ∈ halfᶜ ∩ lo := ⟨turn_pole_notMem _, goal_out _ _⟩
    refine isPreconnected_of_forall (J.e.turn pole) fun q hq => ?_
    rcases hq with hq | hq
    · exact ⟨_, subset_union_left, g0, hq, far_line _ _⟩
    · obtain ⟨i, hq⟩ := mem_iUnion.1 hq
      exact ⟨_, (subset_iUnion (fun i => G i '' Icc (s i) 1) i).trans subset_union_right, gl i, hq,
        isPreconnected_Icc.image _ ((hG i).cont.mono (sub1 i))⟩
  -- the two joins
  have hn7Z : Disjoint (J.e.near (7 * J.L)) Z := by
    rw [disjoint_left]
    rintro p hp ((h | h) | h)
    · exact h (near_sub _ (by linarith) hp)
    · obtain ⟨i, u, hu, rfl⟩ := mem_iUnion.1 h
      exact (hG i).late u hu (near_sub _ (by linarith) hp)
    · exact disjoint_left.1 B.off6 h (near_sub _ (by linarith) hp)
  have hRZ : Disjoint R Z := by
    rw [disjoint_left]
    rintro p hp ((h | h) | h)
    · exact h (near_sub _ (by linarith) (B.route_near hp))
    · obtain ⟨i, u, hu, rfl⟩ := mem_iUnion.1 h
      exact (hG i).off u hu hp
    · exact disjoint_left.1 B.route_off h hp
  have en : J.e.turn (pt 0) ∈ J.e.near (7 * J.L) := N11_4Rfl.end_near _ _
  obtain ⟨T, T1, ⟨a, ha⟩, T2, T3, T4⟩ := region_tail ok ((N10_9Fin.isOpen_near J.e (7 * J.L)).mem_nhds en)
  have hreg : IsPreconnected (x.zoomed J .redraw).region := ok.good.2.1.1.2.1.2.isPreconnected
  obtain ⟨E, E1, E2, E3, E4⟩ := jan_join cW cZ hconn hreg
    (IsPreconnected.union _ en B.route_end (near_conn J.e (7 * J.L)) B.route) (region_off ok)
    (disjoint_union_left.2 ⟨hn7Z, hRZ⟩) (T2 ha) (area_region hJ hPb hPh ok F (ctr_area J)) (Or.inl (T3 ha)) (Or.inr B.route_ctr)
  -- the set
  have hY : IsPreconnected (T ∪ E) := IsPreconnected.union a ha E2 T1 E1
  have hYo : Disjoint (T ∪ E) (Wl J x ∪ Z) :=
    disjoint_union_left.2 ⟨disjoint_union_right.2 ⟨(region_off ok).mono_left T2, hn7Z.mono_left T3⟩, E4⟩
  have hYh : T ∪ E ⊆ half := fun p hp => not_not.1 fun h => disjoint_left.1 hYo hp (Or.inl (Or.inl h))
  have hYS : T ∪ E ⊆ S := B.fill _ hY (Or.inr E3) hYh
    (fun p hp => not_not.1 fun h => disjoint_left.1 hYo hp (Or.inr (Or.inl (Or.inl h))))
    (hYo.mono_right ((subset_union_right (s := lo ∪ Lt)).trans subset_union_right))
  have hrc : rcut J K₁ (x.key J) ⊆ Wl J x ∪ Z := by
    rw [rcut_eq hJ B.dom F]
    refine union_subset (union_subset (subset_union_left.trans subset_union_left) fun p hp => ?_) (iUnion_subset fun i => ?_)
    · rcases B.cover hp with h | h
      · exact Or.inr (Or.inr (subset_closure h))
      · exact Or.inr (Or.inl (Or.inl h))
    · exact ((F.sub i.1 i.2).1.trans (subset_iUnion (fun i : Sh J => flk J x i.1) i)).trans
        (subset_union_right.trans subset_union_left)
  have hne : J.e.turn (pt 0) ∉ T ∪ E := fun h => N11_4FrC.turn_ne J.e (hYh h)
  have hC : insert (J.e.turn (pt 0)) (T ∪ E) \ {J.e.turn (pt 0)} = T ∪ E := insert_sdiff_self_of_notMem hne
  refine ⟨insert (J.e.turn (pt 0)) (T ∪ E), insert_subset B.dom.base hYS, ⟨⟨_, Or.inl rfl⟩, ?_⟩, Or.inl rfl,
    Or.inr (Or.inr E3), hC.symm ▸ hY, ?_⟩
  · exact hY.subset_closure (subset_insert _ _) (insert_subset (closure_mono subset_union_left T4) subset_closure)
  · rw [hC]
    exact fun p hp h => disjoint_left.1 hYo hp (hrc h)

end IGBlueprint.Lib.N11_4Wlk.Rba
