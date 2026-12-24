import IGBlueprint.Lib.N11_4TgeSet

/-! # Node 11.4, `HullStep`: what misses the hull

`tgt J`, in the frame of the middle box: the box from `re = 3/2` on and the central arcs after the line `re = 9/4`. `box_tgt`: it misses `box0 J`.
`box_arc`: an arc of a shield meets `box0 J` at levels beyond `-6L` only. `arc_tgt`: it misses `tgt J` at levels beyond `-15L`. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Tge
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rfl IGBlueprint.Lib.N11_4Rdg IGBlueprint.Lib.N11_4Sra
open IGBlueprint.Lib.N11_4Sqg (offs)

variable {J : Junction}

def tgt (J : Junction) : Set Sph := N11_4Sqg.inner (J.mid J.i) ∪ aft (J.mid J.i).box (J.midK J.i)

theorem tgt_closed (hJ : J.OK) : IsClosed (tgt J) := (inner_closed (mid_valid hJ)).union (aft_closed (mid_valid hJ) (hJ.central.midCompact J.i).1)

theorem tgt_half (hJ : J.OK) : tgt J ⊆ half := by
  rintro q (h | ⟨x, hx, a, -, b, hb, -, -, rfl⟩)
  · exact (mid_valid hJ).2.2 (inner_area _ h)
  · exact ((hJ.central.midCompact J.i).2 x hx).2.1 (mem_image_of_mem _ hb)

/-- The front of the middle box misses its arcs after the box. -/
theorem mid_frt_aft (hJ : J.OK) : Disjoint (frt (J.mid J.i)) (aft (J.mid J.i).box (J.midK J.i)) := by
  have hb := hJ.models.midBox J.i
  rw [disjoint_left]
  rintro q h ⟨y, hy, a, ha, b, hbI, hab, h1, rfl⟩
  obtain ⟨-, -, k3, -, -, k6⟩ := (hJ.central.midCompact J.i).2 y hy
  rcases h with ⟨z, ⟨hz, h2, h3⟩, e⟩ | ⟨-, h⟩
  · rw [← hb.box] at k6
    exact k6.2 a ha b hbI hab h1 ⟨z, ⟨hz, by linarith, h3⟩, e⟩
  · obtain ⟨k, hk, h⟩ := mem_iUnion₂.1 h
    rw [hb.outer] at h
    have hk2 : k + 1 < (J.mid J.i).outer.n := hk.2
    rw [hb.outer] at hk2
    refine disjoint_left.1 (k3 k hk.1 hk2) ?_ (mem_image_of_mem _ hbI)
    rw [N11_4Wlk.patch_zero]; exact h

theorem shift_tube {t : Side} {q : Sph} (h : q ∈ etb J t) : dl J.e (J.a * J.L) (shiftH J q) ∈ closure (tubeAt J.e (((max J.a J.b : ℕ) : ℝ) * J.L) (J.A.edge J.h t).broad) := by
  obtain ⟨k, hk, hq⟩ := mem_iUnion₂.1 h
  have hk' : k + 1 < (J.A.edge J.h t).broad.n := hk
  rw [sh_mb]
  refine closure_mono ?_ (image_closure_subset_closure_image (dl_cont J.e (mm J)) (mem_image_of_mem _ hq))
  exact subset_biUnion_of_mem (u := fun k => dilation _ '' (J.A.edge J.h t).broad.patch k) (show k ∈ Iio _ from (Nat.lt_succ_self k).trans hk')

/-- The shields miss the middle box. -/
theorem shield_box (hJ : J.OK) {t : Side} (ht : Act J t) {q : Sph} (h : q ∈ etb J t ∪ (J.A.edge J.h t).B.area) (h' : shiftH J q ∈ (J.A.mid J.i).B.area) : False := by
  have ap := (hJ.models.apart J.i J.h J.j J.a J.b hJ.fits t ht).1
  rcases h with h | h
  · exact disjoint_left.1 ap.right (mem_image_of_mem _ h') (shift_tube h)
  · refine disjoint_left.1 ap.boxes (mem_image_of_mem _ h') ?_
    have e : dilation (Real.exp (J.e.sign * ((J.a : ℝ) * J.L))) (shiftH J q) = dilation (Real.exp (J.e.sign * (((max J.a J.b : ℕ) : ℝ) * J.L))) q := sh_mb q
    rw [e]
    exact mem_image_of_mem _ h

theorem moved_shift {x : Curve} {q : Sph} (h : shiftH J q ∈ x.trace) : q ∈ (movedTo J.e ((J.a : ℝ) * J.L - ((max J.a J.b : ℕ) : ℝ) * J.L) x).trace := by
  rw [moved_trace]; exact ⟨_, h, back_shift J q⟩

/-- The shields miss the arcs of the middle. -/
theorem shield_mid (hJ : J.OK) {t : Side} (ht : Act J t) (hE : (J.edgeK J.h t).Nonempty) {x : Curve} (hx : x ∈ J.midK J.i) {q : Sph}
    (h : q ∈ etb J t ∪ (J.A.edge J.h t).B.area) (h' : shiftH J q ∈ x.trace) : False := by
  obtain ⟨y, hy⟩ := hE
  have mx := hJ.central.mixed J.i J.h J.j J.a J.b hJ.fits t ht x hx y hy
  rcases h with h | h
  · obtain ⟨k, hk, hq⟩ := mem_iUnion₂.1 h
    refine disjoint_left.1 (mx.2.1 k (Nat.zero_le _) hk) ?_ (moved_shift h')
    rw [N11_4Wlk.patch_zero]; exact hq
  · exact disjoint_left.1 mx.2.2.2.2.1 (moved_shift h') ⟨q, h, dil_zero J.e q⟩

theorem near_shift (hJ : J.OK) {q : Sph} (h : q ∈ closure (J.e.near (5 * J.L))) : shiftH J q ∈ closure (J.e.near (5 * J.L)) := by
  have l0 := (lag_mem hJ).1
  exact closure_mono (by rintro _ ⟨p, hp, rfl⟩; exact (shift_near J p _).2 (N11_4Rdn.near_mono (by linarith) hp))
    (image_closure_subset_closure_image (shiftH J).continuous (mem_image_of_mem _ h))

/-- **The set round the hull misses the target.** -/
theorem box_tgt (hJ : J.OK) (hE : ∀ t, Act J t → (J.edgeK J.h t).Nonempty) {q : Sph} (h : q ∈ box0 J) (h' : shiftH J q ∈ tgt J) : False := by
  have hL := hJ.pos
  have hh := (shift_half J q).1 (tgt_half hJ h')
  have hb := (hJ.models.midBox J.i).box
  rcases h with ((h | h) | h) | h
  · have h1 := near_shift hJ h
    rcases h' with h' | ⟨x, hx, a, -, b, hb', -, -, e⟩
    · have h2 := inner_area _ h'
      rw [hb] at h2
      exact near_bey (closure_near_sub (r' := 4 * J.L) (by linarith) h1) (band_bey (by linarith) ((hJ.valid.1 J.i).2.1 h2))
    · exact disjoint_left.1 ((hJ.central.midCompact J.i).2 x hx).2.2.2.2.1.1 (mem_image_of_mem _ hb') (e ▸ h1)
  · exact h.1 hh
  · rcases h' with h' | h'
    · exact disjoint_left.1 (frt_inner (mid_valid hJ)) h h'
    · exact disjoint_left.1 (mid_frt_aft hJ) h h'
  · obtain ⟨t, ht, h⟩ := mem_iUnion₂.1 h
    rcases h' with h' | ⟨x, hx, a, -, b, hb', -, -, e⟩
    · exact shield_box hJ ht h (hb ▸ inner_area _ h')
    · exact shield_mid hJ ht (hE t ht) hx h (e ▸ mem_image_of_mem _ hb')

/-- An arc of a shield misses the middle box. -/
theorem arc_box (hJ : J.OK) (hM : (J.midK J.i).Nonempty) {t : Side} (ht : Act J t) {y : Curve} (hy : y ∈ J.edgeK J.h t) {q : Sph} (hq : q ∈ y.trace)
    (h : shiftH J q ∈ (J.A.mid J.i).B.area) : False := by
  obtain ⟨x, hx⟩ := hM
  exact disjoint_left.1 (hJ.central.mixed J.i J.h J.j J.a J.b hJ.fits t ht x hx y hy).2.2.2.2.2 hq ⟨_, h, back_shift J q⟩

/-- **An arc of a shield meets the set beyond `-6L` only.** -/
theorem box_arc (hJ : J.OK) (hM : (J.midK J.i).Nonempty) (hE : ∀ t, Act J t → (J.edgeK J.h t).Nonempty) {t : Side} (ht : Act J t) {y : Curve} (hy : y ∈ J.edgeK J.h t) {q : Sph} (hq : q ∈ y.trace)
    (h : q ∈ box0 J) : q ∈ J.e.near (-(6 * J.L)) := by
  have hL := hJ.pos
  have hK := (hJ.central.edgeCompact J.h t ht).2 y hy
  have hb := hJ.models.midBox J.i
  rcases h with ((h | h) | h) | h
  · exact absurd h (disjoint_left.1 hK.2.2.2.1.1 hq)
  · exact not_bey (by linarith) h.2
  · rcases h with h | ⟨-, h⟩
    · exact (arc_box hJ hM ht hy hq (hb.box ▸ image_mono (fun _ h => h.1) h)).elim
    · exfalso
      obtain ⟨k, hk, h⟩ := mem_iUnion₂.1 h
      have hk2 : k + 1 < (J.mid J.i).outer.n := hk.2
      rw [hb.outer] at h hk2
      obtain ⟨x, hx⟩ := hM
      refine disjoint_left.1 ((hJ.central.mixed J.i J.h J.j J.a J.b hJ.fits t ht x hx y hy).2.2.1 k (Nat.zero_le _) hk2) ?_ hq
      have := image_closure_subset_closure_image (dl_cont J.e ((J.a : ℝ) * J.L - ((max J.a J.b : ℕ) : ℝ) * J.L)) (mem_image_of_mem _ h)
      have e : dl J.e ((J.a : ℝ) * J.L - ((max J.a J.b : ℕ) : ℝ) * J.L) (shiftH J q) = q := back_shift J q
      rwa [e] at this
  · obtain ⟨t', ht', h⟩ := mem_iUnion₂.1 h
    have own : q ∈ (J.A.edge J.h t').B.area → q ∈ J.e.near (-(6 * J.L)) := fun h => area_near hL ((hJ.valid.2.1 J.h t' ht').2.1 h) (by linarith)
    rcases h with h | h
    · obtain ⟨k, hk, h⟩ := mem_iUnion₂.1 h
      by_cases e : t = t'
      · subst e
        rcases Nat.eq_zero_or_pos k with rfl | h0
        · have hbe := hJ.models.edgeBox J.h t ht
          have := (hJ.models.edgeInner J.h t ht).start (hbe.outer ▸ h)
          exact own (hbe.box ▸ image_mono (fun _ h => h.1) this)
        · refine absurd hq (disjoint_left.1 (hK.2.2.1 k h0 hk) ?_)
          rw [N11_4Wlk.patch_zero]; exact h
      · obtain ⟨y', hy'⟩ := hE t' ht'
        refine absurd hq (disjoint_left.1 ((hJ.central.shields J.i J.h J.j J.a J.b hJ.fits t t' e ht ht' y hy y' hy').2.1 k (Nat.zero_le _) hk) ?_)
        rw [N11_4Wlk.patch_zero]; exact h
    · exact own h

/-- Two arcs at positive distance have no common point in the band. -/
theorem sep_pt (hJ : J.OK) {x y : Curve} (h : separation (inBand (20 * J.L) x) (inBand (20 * J.L) y) J.σ) {q : Sph} (hh : q ∈ half) (h1 : q ∈ x.trace) (h2 : q ∈ y.trace)
    (hn : q ∉ bey J.e (-(20 * J.L))) (h5 : q ∉ J.e.near (5 * J.L)) : False := by
  have hL := hJ.pos
  obtain ⟨z, z0, z1, rfl⟩ := N14_1FinTrc.half_log.1 hh
  have hre : |z.re| ≤ 20 * J.L := by
    refine le_of_forall_pos_le_add fun ε hε => re_bound (b := 5 * J.L) (by linarith) (not_bey (by linarith) hn) h5
  have := h z ⟨⟨⟨z0.le, z1.le⟩, h1⟩, hre⟩ z ⟨⟨⟨z0.le, z1.le⟩, h2⟩, hre⟩
  rw [sub_self, norm_zero] at this
  exact absurd this (not_le.2 hJ.central.pos)

/-- **An arc of a shield misses the target**, up to the level `-20L`. -/
theorem arc_tgt (hJ : J.OK) (hM : (J.midK J.i).Nonempty) {t : Side} (ht : Act J t) {y : Curve} (hy : y ∈ J.edgeK J.h t) {q : Sph} (hq : q ∈ y.trace)
    (hn : q ∉ bey J.e (-(20 * J.L))) (h : shiftH J q ∈ tgt J) : False := by
  have hh := (shift_half J q).1 (tgt_half hJ h)
  rcases h with h | ⟨x, hx, a, -, b, hb', -, -, e⟩
  · exact arc_box hJ hM ht hy hq ((hJ.models.midBox J.i).box ▸ inner_area _ h)
  · exact sep_pt hJ (hJ.central.mixed J.i J.h J.j J.a J.b hJ.fits t ht x hx y hy).1 hh (moved_shift (e ▸ mem_image_of_mem _ hb')) hq hn
      fun k => disjoint_left.1 ((hJ.central.edgeCompact J.h t ht).2 y hy).2.2.2.1.1 hq (subset_closure k)

/-- The arcs of the two shields do not meet up to the level `-20L`. -/
theorem arc_arc (hJ : J.OK) {t t' : Side} (htt : t ≠ t') (ht : Act J t) (ht' : Act J t') {y y' : Curve} (hy : y ∈ J.edgeK J.h t) (hy' : y' ∈ J.edgeK J.h t')
    {q : Sph} (hh : q ∈ half) (hq : q ∈ y.trace) (hq' : q ∈ y'.trace) (hn : q ∉ bey J.e (-(20 * J.L))) : False :=
  sep_pt hJ (hJ.central.shields J.i J.h J.j J.a J.b hJ.fits t t' htt ht ht' y hy y' hy').1 hh hq hq' hn
    fun k => disjoint_left.1 ((hJ.central.edgeCompact J.h t ht).2 y hy).2.2.2.1.1 hq (subset_closure k)

end IGBlueprint.Lib.N11_4Tge
