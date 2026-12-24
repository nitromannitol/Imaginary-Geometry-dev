import IGBlueprint.Lib.N11_4TgeFlk

/-! # Node 11.4, `HullStep`: a flank along the wall at a key which fits

`flk_wall`: the flank lies on its ray; its arc is the piece of the ray from the level `-9/2 L` to the level `-20L` of the shields. `wall_one`: so it is the same for all keys. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Tge
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rfl IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg
open IGBlueprint.Lib.N11_4Tga (wayBack farC tailOf flankB cutB)
open IGBlueprint.Lib.N11_4Tfa (flank_some flank_none path path_cont lev first_time near_eq cutOf_closed rad farPt mem_near)

attribute [-instance] curveTopology

local notation "I" => unitInterval

variable {J : Junction} {k k' : Key} {t : Side}

/-- The size of the points of the wall at which the arc begins, in the frame of the shields. -/
def r0 (J : Junction) : ℝ := Real.exp (9 / 2 * J.L + mm J)

/-- The arc of a wall, in the frame of the shields. -/
def wallSet (J : Junction) (t : Side) : Set Sph := {p | p ∈ closure t.physicalRay ∧ p ≠ farPt J ∧ r0 J ≤ rad J p ∧ rad J p ≤ Real.exp (20 * J.L)}

theorem hull_rad (hJ : J.OK) {p : Sph} (h : dl J.e (mm J) p ∈ Hu J) (hp : p ≠ farPt J) : rad J p ≤ r0 J := by
  by_contra q
  have q := not_le.1 q
  have h0 : 0 < rad J p := (Real.exp_pos _).trans q
  have h1 : 9 / 2 * J.L + mm J < Real.log (rad J p) := (Real.lt_log_iff_exp_lt h0).2 q
  have h2 := N11_4Sra.not_bey (r' := -(Real.log (rad J p) - mm J)) (by linarith) (back_cup hJ h).2
  have h3 := ((mem_near J).1 (dl_near.1 h2)).2
  rw [show -(-(Real.log (rad J p) - mm J) - mm J) = Real.log (rad J p) by ring, Real.exp_log h0] at h3
  exact lt_irrefl _ h3

theorem ray_line {p : Sph} (h : p ∈ closure t.physicalRay) : p ∈ closure half ∧ p ∉ half :=
  ⟨N5_2Fin.ray_closure_half t h, fun k => N11_4Tfa.half_no_ray k h⟩

theorem rad_hull {p : Sph} (h : p ∈ closure t.physicalRay) (hp : p ≠ farPt J) (hr : rad J p < r0 J) : dl J.e (mm J) p ∈ Hu J := by
  refine subset_closure (Or.inl (Or.inl (Or.inr ⟨⟨dl_cl.2 (ray_line h).1, fun q => (ray_line h).2 (dl_half.1 q)⟩, ?_⟩)))
  refine dl_near.2 ((mem_near J).2 ⟨hp, hr.trans_eq ?_⟩)
  unfold r0; congr 1; ring

theorem dl_ray (e : End) (r : ℝ) {p : Sph} (h : p ∈ closure t.physicalRay) : dl e r p ∈ closure t.physicalRay := by
  have e1 : dl e r = N10_9Fin.dl (-(e.sign * r)) := by unfold dl N10_9Fin.dl; rw [neg_neg]
  rw [e1]; exact N10_9Fin.dl_ray.2 h

/-- **A flank along the wall.** -/
theorem flk_wall (hJ : J.OK) (ht : ¬ Act J t) {c : Curve} {D : ℝ} (hc : halfChord c) (sc : c.Simple)
    (hf : J.flankOK (J.flank .redraw t) t D (D + (J.box .redraw).off) c) (hk : k.1 t = J.nearArc (J.deep D) c) :
    ArcFit J k t ∧ (flankB J k t).trace ⊆ closure t.physicalRay ∧ (arcB J .redraw k t).trace ⊆ (flankB J k t).trace ∧
      (flankB J k t).trace ⊆ Hu J ∪ (arcB J .redraw k t).trace ∧ (arcB J .redraw k t).trace = dl J.e (mm J) '' wallSet J t ∧
      ∃ p ∈ closure t.physicalRay, p ≠ farPt J ∧ rad J p = r0 J ∧ (arcB J .redraw k t).start = dl J.e (mm J) p := by
  have hL := hJ.pos
  obtain ⟨m0, m1⟩ := mm_mem hJ
  have h := not_not.1 ht
  obtain ⟨τ, W⟩ := N11_4Tfa.wall_of hJ h hc sc hf
  obtain ⟨s, hs, e, S⟩ := W.strand (ε := 0) fun _ _ _ _ => N11_4Tgf.rdist_nonneg _ _
  have hg : ∀ u, c.run (N11_4Tfa.dir J u) ∈ cutOf J .redraw t D ↔ path J D c u ∈ extendedLevel J.e 0 := fun u => by
    unfold cutOf; rw [flank_none h]; exact N11_4Tfa.level_deep hL
  have vs : c.run (N11_4Tfa.dir J s) ∈ cutOf J .redraw t D := by rw [hg, N11_4Tfa.level_zero]; exact ⟨(W.cap ⟨S.s0, hs.le⟩).1, e⟩
  have os : ∀ u ∈ I, s < u → c.run (N11_4Tfa.dir J u) ∉ cutOf J .redraw t D := fun u hu hsu => by
    rw [hg, N11_4Tfa.level_zero]
    rintro ⟨k1, k2⟩
    rcases le_total u τ with h1 | h1
    · exact ((W.mono ⟨S.s0, hs.le⟩ ⟨hu.1, h1⟩ hsu).trans_eq (k2.trans e.symm)).false
    · refine W.gone hu h1 ((N11_4Tfa.mem_lev J).2 ⟨k1, ?_⟩)
      rw [k2]; exact Real.one_lt_exp_iff.2 (by linarith)
  have hsI : s ∈ I := ⟨S.s0, hs.le.trans W.τI.2⟩
  have r1 : 1 < r0 J := Real.one_lt_exp_iff.2 (by linarith)
  have r2 : r0 J < Real.exp (20 * J.L) := Real.exp_lt_exp.2 (by linarith)
  set G := N11_4Tgf.base J D c with hG
  have eG : ∀ u, G u = dl J.e (mm J) (path J D c u) := base_path D c
  have cG : ContinuousOn G I := N11_4Tgf.base_cont D c
  have iG : InjOn G I := fun u hu v hv h => W.inj hu hv (by rw [eG, eG] at h; simpa only [neg_dl] using congrArg (dl J.e (-mm J)) h)
  have hh : ∀ u ∈ I, G u ∈ closure half := fun u hu => by rw [eG]; exact dl_cl.2 (W.half u hu)
  have e0 : k.1 t = seg (path J D c) 0 τ := hk.trans (near_eq W.τI W.reach W.top)
  have e1 : flankB J k t = seg G 0 τ := N11_4Tgf.flankB_seg I0 W.τI e0
  have e2 : cutB J .redraw k t = seg G s τ := N11_4Tgf.cutB_seg hJ le_rfl S.s0 hs.le W.τI.2 e0 vs os
  have inS : ∀ u ∈ Icc 0 τ, rad J (path J D c u) < r0 J → G u ∈ Hu J := fun u hu h => by rw [eG]; exact rad_hull (W.on_ray hu) (W.cap hu).1 h
  have offS : ∀ u ∈ Icc 0 τ, G u ∈ Hu J → rad J (path J D c u) ≤ r0 J := fun u hu h => hull_rad hJ (eG u ▸ h) (W.cap hu).1
  have notS : G τ ∉ Hu J := fun q => absurd (offS τ ⟨W.τI.1, le_rfl⟩ q) (not_le.2 (W.radτ ▸ r2))
  obtain ⟨σ, hσ, s1, s2, s3, s4, s5, s6, s7, -⟩ := tail_pack cG iG (hu_closed J) hsI W.τI le_rfl ⟨s, ⟨le_rfl, hs.le⟩, inS s ⟨S.s0, hs.le⟩ (e ▸ r1)⟩ notS
  have hσ' : σ ∈ Icc 0 τ := ⟨S.s0.trans hσ.1, hσ.2.le⟩
  have hmono := W.mono
  have eσ : rad J (path J D c σ) = r0 J := by
    refine le_antisymm (offS σ hσ' s1) (not_lt.1 fun q => ?_)
    obtain ⟨v, hv, ev⟩ := W.val (y := (rad J (path J D c σ) + r0 J) / 2) ⟨by have : 0 ≤ rad J (path J D c σ) := norm_nonneg _; linarith, by linarith⟩
    have hσv : σ < v := by
      by_contra q'
      have := hmono.monotoneOn hv hσ' (not_lt.1 q')
      have : rad J (path J D c v) ≤ rad J (path J D c σ) := this
      linarith
    have hv' : v ∈ Icc σ τ := ⟨hσv.le, hv.2⟩
    obtain ⟨θ, -, -, t3, t4, -, t6⟩ := N11_4Tfa.run_seg cG iG hσ'.1 hσ.2 W.τI.2
    obtain ⟨x, hx, ex⟩ := t3 hv'
    refine s7 x ⟨hx.1.lt_of_ne fun h => ?_, hx.2⟩ (by rw [t6 x hx, ex]; exact inS v hv (by linarith))
    rw [← h, t4] at ex
    exact hσv.ne ex
  have e3 : arcB J .redraw k t = seg G σ τ := by unfold arcB; rw [e2]; exact s2
  have ray : ∀ u ∈ Icc 0 τ, G u ∈ closure t.physicalRay := fun u hu => by rw [eG]; exact dl_ray _ _ (W.on_ray hu)
  rw [e1]
  refine ⟨⟨e3 ▸ s3, ?_, ?_, ?_, e3 ▸ s7⟩, fun q hq => ?_, fun q hq => ?_, fun q hq => ?_, ?_, _, W.on_ray hσ', (W.cap hσ').1, eσ, ?_⟩
  · rw [e3]; intro q hq
    obtain ⟨u, hu, rfl⟩ := (s4 q).1 hq
    exact hh u ⟨hσ'.1.trans hu.1, hu.2.trans W.τI.2⟩
  · rw [e3, s5]; exact s1
  · rw [e3, s6]
    refine ⟨hh τ W.τI, fun q => W.gone W.τI le_rfl ?_⟩
    rw [eG] at q
    exact N11_4Rdn.near_mono (by linarith) (dl_near.1 q)
  · obtain ⟨u, hu, rfl⟩ := (N11_4Rdn.seg_mem cG I0 W.τI W.τI.1).1 hq
    exact ray u hu
  · rw [e3] at hq
    obtain ⟨u, hu, rfl⟩ := (s4 q).1 hq
    exact (N11_4Rdn.seg_mem cG I0 W.τI W.τI.1).2 ⟨u, ⟨hσ'.1.trans hu.1, hu.2⟩, rfl⟩
  · obtain ⟨u, hu, rfl⟩ := (N11_4Rdn.seg_mem cG I0 W.τI W.τI.1).1 hq
    rcases lt_or_ge u σ with h | h
    · exact Or.inl (inS u hu (eσ ▸ hmono hu hσ' h))
    · exact Or.inr (by rw [e3]; exact (s4 _).2 ⟨u, ⟨h, hu.2⟩, rfl⟩)
  · rw [e3]
    ext q
    rw [s4]
    constructor
    · rintro ⟨u, hu, rfl⟩
      have hu' : u ∈ Icc 0 τ := ⟨hσ'.1.trans hu.1, hu.2⟩
      exact ⟨_, ⟨W.on_ray hu', (W.cap hu').1, eσ ▸ hmono.monotoneOn hσ' hu' hu.1, (W.cap hu').2⟩, (eG u).symm⟩
    · rintro ⟨p, ⟨p1, p2, p3, p4⟩, rfl⟩
      obtain ⟨u, hu, eu⟩ := W.val ⟨(norm_nonneg _ : 0 ≤ rad J p), p4⟩
      have : path J D c u = p := N11_4Tfa.ray_inj (W.on_ray hu) p1 (W.cap hu).1 p2 eu
      refine ⟨u, ⟨?_, hu.2⟩, by rw [eG, this]⟩
      by_contra q
      have h1 := hmono hu hσ' (not_le.1 q)
      have h2 : rad J (path J D c u) < rad J (path J D c σ) := h1
      rw [eu, eσ] at h2
      exact absurd p3 (not_le.2 h2)
  · rw [e3, s5]; exact eG σ

/-- **The arc along a wall is the same for all keys.** -/
theorem wall_one {a a' : Curve} (h : a.Simple) (h' : a'.Simple) (e : a.trace = a'.trace)
    (hs : ∃ p ∈ closure t.physicalRay, p ≠ farPt J ∧ rad J p = r0 J ∧ a.start = dl J.e (mm J) p)
    (hs' : ∃ p ∈ closure t.physicalRay, p ≠ farPt J ∧ rad J p = r0 J ∧ a'.start = dl J.e (mm J) p) : a = a' := by
  obtain ⟨p, p1, p2, p3, p4⟩ := hs
  obtain ⟨q, q1, q2, q3, q4⟩ := hs'
  refine N11_4Gate.eq_of_trace h h' ?_ e
  rw [p4, q4, N11_4Tfa.ray_inj p1 q1 p2 q2 (p3.trans q3.symm)]

end IGBlueprint.Lib.N11_4Tge
