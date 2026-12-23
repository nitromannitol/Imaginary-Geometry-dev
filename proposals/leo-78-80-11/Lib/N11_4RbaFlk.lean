import IGBlueprint.Lib.N11_4RbaHull

/-!
# Node 11.4, `BaseStep`: the flanks against the fixed data

A flank with a shield is a path `G` from the end to the other end. Up to a time `s` it lies in the window of `4L`; after `s`
it stays below `6L` and off the set `R` which joins the end to the box.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric

namespace IGBlueprint.Lib.N11_4Rba

open IGBlueprint IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre
open IGBlueprint.Lib.N11_4Rdg IGBlueprint.Lib.N11_4Rfl

variable {J : Junction} {P : Set Sph} {r₀ : ℝ} {K₁ U₀ S O R : Set Sph} {x : DepChord} {r : Side → ℝ} {N₀ : ℕ} {B₀ : ℝ}

theorem shift_goal (J : Junction) : shiftH J (J.e.turn pole) = J.e.turn pole := by
  cases h : J.e
  · exact dilationHomeo_pole _
  · show shiftH J (exchange pole) = exchange pole
    have e : exchange pole = pt 0 := by
      rw [← N17_2Ends.exchange_pt_zero, N3_2.exchange_exchange]
    rw [e]
    exact dilationHomeo_zero _

/-- One flank with a shield, cut at the time when it is through its own box. -/
structure Cut2 (J : Junction) (P R : Set Sph) (T : Set Sph) (G : ℝ → Sph) (s : ℝ) : Prop where
  cont : ContinuousOn G (Icc 0 1)
  inj : InjOn G (Icc 0 1)
  im : G '' Icc 0 1 = T
  start : G 0 = J.e.turn (pt 0)
  fin : G 1 = J.e.turn pole
  s_mem : s ∈ Icc (0 : ℝ) 1
  near : ∀ u ∈ Icc 0 s, G u ∈ J.e.near (-(4 * J.L))
  inP : ∀ u ∈ Icc 0 s, G u ∈ P
  late : ∀ u ∈ Icc s 1, G u ∉ J.e.near (6 * J.L)
  off : ∀ u ∈ Icc s 1, G u ∉ R

theorem exists_cut2 (hJ : J.OK) (hU : ∃ c, Uses (J.box .redraw).X J.e c) (B : Base J P r₀ K₁ U₀ S O R)
    (hPb : Disjoint P (J.box .free).F.box.area) (ok : x.OK J .redraw r N₀ B₀) (F : FlankFacts J P x) {t : Side}
    (ht : J.e.wallValue (J.p.wall t) ≠ 0) : ∃ (G : ℝ → Sph) (s : ℝ), Cut2 J P R (flk J x t) G s := by
  have hL := hJ.pos
  obtain ⟨l0, l1⟩ := lag_mem hJ
  obtain ⟨-, s, T, Q⟩ := shield_path hJ ok ht
  have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨Q.s_mem.1, Q.s_mem.2.trans Q.t_mem.2⟩
  have im : (fun u => shiftH J (fp J x t u)) '' Icc 0 1 = flk J x t := by
    rw [flk_eq, image_image]
  have hnear : ∀ u ∈ Icc 0 s, shiftH J (fp J x t u) ∈ J.e.near (-(4 * J.L)) := fun u hu =>
    (shift_near J _ _).2 (near_sub _ (by linarith) (Q.near u hu))
  have hmem : ∀ u ∈ Icc (0 : ℝ) 1, shiftH J (fp J x t u) ∈ flk J x t := fun u hu => im ▸ ⟨u, hu, rfl⟩
  -- after `s`: on the central arc, or far away
  have harc : ∀ u ∈ Icc s 1, fp J x t u ∈ (N11_3Fin.seg (fp J x t) s T).trace ∨
      shiftH J (fp J x t u) ∉ J.e.near (-(14 * J.L)) := fun u hu => by
    rcases le_total u T with h | h
    · refine Or.inl ?_
      rw [N11_3Fin.seg_trace Q.cont hsI Q.t_mem, uIcc_of_le Q.s_mem.2]
      exact mem_image_of_mem _ ⟨hu.1, h⟩
    · exact Or.inr fun k => Q.far u ⟨h, hu.2⟩ (near_sub _ (by linarith) ((shift_near J _ _).1 k))
  have hstag := ((hJ.central.edgeCompact J.h t ht).2 _ Q.arc).2.2.2.1
  have hlate : ∀ u ∈ Icc s 1, shiftH J (fp J x t u) ∉ J.e.near (6 * J.L) := fun u hu k => by
    rcases harc u hu with h | h
    · exact disjoint_left.1 hstag.1 h (subset_closure (near_sub _ (by linarith) ((shift_near J _ _).1 k)))
    · exact h (near_sub _ (by linarith) k)
  refine ⟨fun u => shiftH J (fp J x t u), s, (shiftH J).continuous.comp_continuousOn Q.cont,
    fun u hu v hv e => Q.inj hu hv ((shiftH J).injective e), im, ?_, ?_, hsI, hnear,
    fun u hu => F.inP t ⟨hmem u ⟨hu.1, hu.2.trans hsI.2⟩, near_sub _ (by linarith) (hnear u hu)⟩, hlate, fun u hu hR => ?_⟩
  · show shiftH J (fp J x t 0) = _
    rw [Q.start, shift_end]
  · show shiftH J (fp J x t 1) = _
    rw [Q.fin, shift_goal]
  · have hRn := B.route_near hR
    have hin : shiftH J (fp J x t u) ∈ flk J x t ∩ J.e.near (-(14 * J.L)) :=
      ⟨hmem u ⟨hsI.1.trans hu.1, hu.2⟩, near_sub _ (by linarith) hRn⟩
    rcases B.route_kinds _ hR with h | h | ⟨k, hk, h⟩
    · exact disjoint_left.1 hPb (F.inP t hin) h
    · exact hlate u hu (near_sub _ (by linarith) h)
    · have h1 := (harc u hu).resolve_right fun k => k hin.2
      obtain ⟨m, hm⟩ : (J.midK J.i).Nonempty := by
        obtain ⟨c, hc⟩ := hU
        obtain ⟨v, -, hv, -⟩ := hJ.central.midArc J.i c hc
        exact ⟨_, hv⟩
      have off := (hJ.central.mixed J.i J.h J.j J.a J.b hJ.fits t ht m hm _ Q.arc).2.2.1 k (Nat.zero_le _) hk
      exact disjoint_left.1 off (subset_closure ⟨_, h, back_shift J _⟩) h1

/-- The box lies in the region of the chord. -/
theorem area_region (hJ : J.OK) (hPb : Disjoint P (J.box .free).F.box.area) (hPh : halfᶜ ⊆ P) (ok : x.OK J .redraw r N₀ B₀)
    (F : FlankFacts J P x) : (J.box .free).F.box.area ⊆ (x.zoomed J .redraw).region := by
  have hL := hJ.pos
  have hoff : (J.box .free).F.box.area ⊆ (depCut J .redraw x)ᶜ := by
    rintro p hp ⟨q, hq | hq, rfl⟩
    · have h : depShift J .redraw x q ∈ halfᶜ := by
        rw [← depShift_compl_half J .redraw x]; exact mem_image_of_mem _ hq
      exact disjoint_left.1 hPb (hPh h) hp
    · obtain ⟨t, hq⟩ := mem_iUnion.1 hq
      exact disjoint_left.1 hPb (F.inP t ⟨mem_image_of_mem _ hq, area_near hJ (by linarith) hp⟩) hp
  have hc : IsPreconnected (J.box .free).F.box.area := by
    have hB : (J.box .free).F.box.valid := (hJ.models.midBox J.i).valid.1
    refine IsPreconnected.image ?_ _ hB.1
    have e : EndBox.frame = {z : ℂ | z.re ∈ Icc (-4) 5 ∧ |z.im| ≤ 4} := rfl
    rw [e]
    exact (N11_4FrD.convex_box _ _ _).isPreconnected
  obtain ⟨p, hp, hpa⟩ := ok.meets
  obtain ⟨z, hz, e⟩ := isComp_depCut ok
  rw [e] at hp ⊢
  rw [connectedComponentIn_eq hp]
  exact hc.subset_connectedComponentIn hpa hoff

end IGBlueprint.Lib.N11_4Rba
