import IGBlueprint.Lib.N11_4ShmFrs
import IGBlueprint.Lib.N47_3FinHat

/-! # Node 11.4: `EnvStep`

`pre_of_sub`: a simple path in an arc from its start is a beginning of the arc. `path_flank`: up to the gate at an end without a box a walk goes along the flank.
`leg_path`: this way is the piece `leg 0 r`. `envStep`: **almost every walk which has crossed the gates has a first state**. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Shm
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N7_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sdg
open IGBlueprint.Lib.N11_4Sdm (wnd Way)
open IGBlueprint.Lib.N11_4Sch (frs fp leg leg_facts Live)
open IGBlueprint.Lib.N11_4Shb (Spot Start wlk EnvStep)
open IGBlueprint.Lib.N11_4Sdj (Geo Before act_box act_flat act_twin V_act V_flat mem_gateW lbl states pole_far)
open IGBlueprint.Lib.N12_2Fin (bp level_iff ray_unique level_near)
open IGBlueprint.Lib.N11_4Sdp (Lane eta)
open IGBlueprint.Lib.N9_3Fin (Rim)

local notation "I" => unitInterval

/-! ### A simple path in an arc -/

section
variable {P Q R : Curve}

/-- A connected part of an arc which meets the start and a later point holds what is between. -/
theorem conn_mid (hR : R.Simple) {S : Set Sph} (hS : IsPreconnected S) (hs : S ⊆ R.trace) {s t : ℝ} (h0 : R.run 0 ∈ S) (hsI : s ∈ I) (h1 : R.run s ∈ S)
    (ht : t ∈ Icc 0 s) : R.run t ∈ S := by
  have cr := (N17_2Window.continuous_run R)
  have tI : t ∈ I := ⟨ht.1, ht.2.trans hsI.2⟩
  have c1 : IsClosed (R.run '' Icc 0 t) := (isCompact_Icc.image cr).isClosed
  have c2 : IsClosed (R.run '' Icc t 1) := (isCompact_Icc.image cr).isClosed
  obtain ⟨p, hp, ⟨u, hu, e⟩, v, hv, e'⟩ := (isPreconnected_closed_iff.1 hS) _ _ c1 c2 (fun q hq => by
    obtain ⟨r, hr, rfl⟩ := hs hq
    rcases le_total r t with h | h
    · exact Or.inl ⟨r, ⟨hr.1, h⟩, rfl⟩
    · exact Or.inr ⟨r, ⟨h, hr.2⟩, rfl⟩) ⟨_, h0, 0, ⟨le_rfl, ht.1⟩, rfl⟩ ⟨_, h1, s, ⟨ht.2, hsI.2⟩, rfl⟩
  have h : u = v := hR ⟨hu.1, hu.2.trans tI.2⟩ ⟨tI.1.trans hv.1, hv.2⟩ (e.trans e'.symm)
  have : t = u := le_antisymm (h ▸ hv.1) hu.2
  rw [this, e]; exact hp

/-- **A simple path in an arc from its start is a beginning of the arc.** -/
theorem pre_of_sub (hP : P.Simple) (hR : R.Simple) (h : P.trace ⊆ R.trace) (h0 : P.start = R.start) : P.Prefix R := by
  obtain ⟨t, ht, e⟩ := h (finish_mem P)
  have cP := N17_2Window.continuous_run P
  have t0 : 0 < t := lt_of_le_of_ne ht.1 fun h1 => N11_4Shb.start_ne hP (by rw [h0]; show P.finish = R.run 0; rw [h1, e])
  refine ⟨t, ht, N6_4.eq_of_trace (N43_4Fin.part_simple hR t0 ht.2) hP ?_ ((N31_6.start_part R 0 t).trans h0.symm) ((N1_1J.part_finish R 0 t).trans e)⟩
  rw [N15_1.trace_part R le_rfl ht.1 ht.2]
  have cn : ∀ v : ℝ, IsPreconnected (P.run '' Icc 0 v) := fun v => isPreconnected_Icc.image _ cP.continuousOn
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨s, hs, rfl⟩
    refine conn_mid hR (cn 1) h ⟨0, ⟨le_rfl, zero_le_one⟩, h0⟩ ht ⟨1, ⟨zero_le_one, le_rfl⟩, e.symm⟩ hs
  · rintro _ ⟨v, hv, rfl⟩
    obtain ⟨s, hs, e1⟩ := h ⟨v, hv, rfl⟩
    refine ⟨s, ⟨hs.1, not_lt.1 fun hts => ?_⟩, e1⟩
    obtain ⟨v', hv', e2⟩ := conn_mid hR (cn v) ((image_mono (Icc_subset_Icc le_rfl hv.2)).trans h) (s := s) (t := t) ⟨0, ⟨le_rfl, hv.1⟩, h0⟩ hs
      ⟨v, ⟨hv.1, le_rfl⟩, e1.symm⟩ ⟨t0.le, hts.le⟩
    have h3 : v' = 1 := hP ⟨hv'.1, hv'.2.trans hv.2⟩ ⟨zero_le_one, le_rfl⟩ (e2.trans e)
    have h4 : v = 1 := le_antisymm hv.2 (h3 ▸ hv'.2)
    have h5 : s = t := hR hs ht (e1.trans ((congrArg P.run h4).trans e.symm))
    exact hts.ne' h5

/-- Two beginnings of an arc with the same end are equal. -/
theorem pre_eq (hR : R.Simple) (hP : P.Prefix R) (hQ : Q.Prefix R) (h : P.finish = Q.finish) : P = Q := by
  obtain ⟨t, ht, rfl⟩ := hP
  obtain ⟨t', ht', rfl⟩ := hQ
  rw [N1_1J.part_finish, N1_1J.part_finish] at h
  rw [hR ht ht' h]

end

variable {A : Scheme} {Φ : Strand A} {x y c : Curve} {w : Wall} {φ : SphereMap} {Dm : ℝ} {n : ℕ} {B : ℝ}

/-! ### The gate and the start -/

theorem tip_W (G : Geo Φ) : Φ.a.turn (pt 0) ∉ Φ.W Φ.a := by
  intro h
  by_cases ha : Φ.a.activePart Φ.u Φ.i
  · rw [(V_act ha).2, mem_gateW] at h
    refine tip_off Φ.a ((dilationHomeo_mem_half (Real.exp_pos (-(Φ.a.sign * Φ.h Φ.a))) _).1 ?_)
    exact (G.tube Φ.a (N11_4Sdj.act_ne ha)).box.2.2 (image_mono (fun _ h => h.1) h)
  · rw [(V_flat ha).2] at h
    obtain ⟨h1, h2, -⟩ := level_iff.1 h
    rw [N11_4Sdj.turn_zero] at h1 h2
    cases ea : Φ.a
    · rw [ea] at h1; exact h1 rfl
    · rw [ea] at h2; exact h2 rfl

/-- The path up to the gate, as a walk of its own. -/
theorem path_path (G : Geo Φ) (h : (Φ.path c).finish ∈ Φ.W Φ.a) : Φ.path (Φ.path c) = Φ.path c :=
  (N63_6Fin.thr_prefix (N11_4Shb.thr_pre c _) (G.W_closed _) (not_disjoint_iff.2 ⟨_, finish_mem _, h⟩)).symm

theorem path_nt (G : Geo Φ) (h0 : c.start = Φ.a.turn (pt 0)) (h : (Φ.path c).finish ∈ Φ.W Φ.a) : (Φ.path c).trace.Nontrivial :=
  ⟨_, start_mem _, _, finish_mem _, fun e => tip_W G (by rw [← h0, ← N11_4Shb.pre_start (N11_4Shb.thr_pre c (Φ.W Φ.a))]; exact e ▸ h)⟩

/-- **The first state at a boxed end.** -/
theorem start_box (S : N11_4Sch.Site Φ Dm) (hb : Boxed Φ.i Φ.a Φ.u) (hx : x ∈ Φ.mids false) (hy : Before Φ y) (b : BedOf Φ x y w φ) (F : Fair x (sd Φ) w φ c)
    (hd : Φ.Dep y c) (U : c ∈ Hit (frs Φ) → ∃ c' z b d, Under (sd Φ) w φ (frs Φ) (c.through (gt (frs Φ))) c' z b d) :
    ∃ z, Live Φ w φ x y (Φ.front c) (Curve.const (Φ.front c).1.finish) z := by
  have G := S.geo
  obtain ⟨-, hg⟩ := gt_frs S.base₀ S.ok hb
  have ep : Φ.path c = c.through (gt (frs Φ)) := by unfold Strand.path; rw [hg]
  have hp := hd.hit
  have p0 : (Φ.path c).Prefix c := N11_4Shb.thr_pre c _
  have hw : way (Φ.front c) (Curve.const (Φ.front c).1.finish) = Φ.path c := by
    rw [N11_4Shb.way_eq G, (N11_4Shb.front_path G c).2, N8_4Fin.join_const]
  have hs : c.start = Φ.a.turn (pt 0) := F.start.trans b.zero
  have pp := path_path G hp
  obtain ⟨c', z', b', d, H⟩ := U (by show (c.through (gt (frs Φ))).finish ∈ gt (frs Φ); rw [← ep, ← hg]; exact hp)
  refine ⟨⟨x, y, .fresh, Φ.front c, Curve.const (Φ.front c).1.finish, d⟩, ⟨rfl, rfl, rfl, rfl⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, N11_4Shb.const_start _, fun _ => ?_, Or.inl ⟨rfl, hb, rfl, c', z', b', ?_⟩⟩
  · rw [hw]; exact N11_4Shb.pre_simple F.simple p0 (path_nt G hs hp)
  · rw [hw]; exact (N11_4Shb.pre_start p0).trans hs
  · rw [hw]; exact F.off.mono_left (N11_4Shb.pre_sub p0)
  · rw [hw]
    exact ⟨pp.symm ▸ hd.hit, fun h => pp.symm ▸ hd.boxed h, fun h => pp.symm ▸ hd.flat h, fun h => pp.trans (hd.twin h)⟩
  · rw [hw]; exact N11_4Shb.front_ext pp
  · rw [hw]; exact N11_4Sgs.thin_mono (fair_thin S.hp (clear_a S).1 hx.1 hy b hb F) (N11_4Shb.pre_sub p0)
  · show Under _ _ _ _ (way (Φ.front c) (Curve.const (Φ.front c).1.finish)) _ _ _ _
    rw [hw, ep]; exact H

/-! ### An end without a box -/

/-- The flank, from the first end. -/
def flank (Φ : Strand A) (y : Curve) : Curve := Φ.a.outward (eta Φ.i Φ.s y)

theorem flank_simple (K : Lane Φ.a Φ.s (eta Φ.i Φ.s y) x (sd Φ) φ (φ '' half)) : (flank Φ y).Simple := N12_2Fin.out_simple K.simple

theorem flank_ends (K : Lane Φ.a Φ.s (eta Φ.i Φ.s y) x (sd Φ) φ (φ '' half)) : (flank Φ y).start = Φ.a.turn (pt 0) ∧ (flank Φ y).finish = Φ.a.turn pole :=
  N11_4Rdn.outward_ends K.chord

/-- Near an end where the wall is not drawn the flank runs along the wall. -/
theorem flank_near (hy : Before Φ y) (e : End) (hf : Flat Φ.i e Φ.u) {q : Sph} (hq : q ∈ (flank Φ y).trace) (hn : q ∈ e.near (Φ.h e - 40 * Φ.L)) :
    q ∈ closure Φ.s.physicalRay := by
  unfold flank at hq
  rw [N11_4Rdn.trace_outward] at hq
  cases hi : Φ.i
  · have h1 : e.wallValue Φ.u = 0 := by unfold Flat at hf; rw [hi] at hf; exact hf
    rw [show eta Φ.i Φ.s y = y by unfold eta; rw [hi]; rfl] at hq
    have := ((hy hi).2.2.1 e h1.le).1
    rw [N11_4Rdn.trace_outward] at this
    exact this ⟨hq, hn⟩
  · rw [show eta Φ.i Φ.s y = alongRay Φ.s by unfold eta; rw [hi]; rfl] at hq
    exact N11_4.ray_sub_closure _ hq

/-- **Up to the gate at an end without a box a walk goes along the flank.** -/
theorem path_flank (S : N11_4Sch.Site Φ Dm) (hb : ¬Boxed Φ.i Φ.a Φ.u) (hx : x ∈ Φ.mids false) (hy : Before Φ y) (b : BedOf Φ x y w φ) (F : Fair x (sd Φ) w φ c)
    (hd : Φ.Dep y c) : Φ.path c = Φ.path (flank Φ y) := by
  have G := S.geo
  have L0 := G.pos
  have K := lane hy hx.1 b
  rcases states Φ.i Φ.a Φ.u with h | h | h
  · exact absurd h hb
  · set Y := flank Φ y with hY
    have sY : Y.Simple := flank_simple K
    obtain ⟨Y0, Y1⟩ := flank_ends K
    have hW := (V_flat (act_flat h)).2
    have p0 : (Φ.path c).Prefix c := N11_4Shb.thr_pre c _
    have q0 : (Φ.path Y).Prefix Y := N11_4Shb.thr_pre Y _
    have hs : c.start = Φ.a.turn (pt 0) := F.start.trans b.zero
    -- the flank comes to the gate
    have hit : (Φ.path Y).finish ∈ Φ.W Φ.a := by
      obtain ⟨v, hv, h1⟩ := N12_2Fin.meets (a := Y) (d := Φ.h Φ.a) (Y0.trans (N11_4Sdj.turn_zero _)) (u := 1) ⟨zero_le_one, le_rfl⟩
        (by show Y.finish ∉ _; rw [Y1]; exact pole_far _ _)
      obtain ⟨x', hx', -, h3, h4⟩ := N11_3Fin.seg_through (N11_3Fin.run_cont Y) N11_3Fin.I0 N11_3Fin.I1 (G.W_closed Φ.a)
      rw [← N11_3Fin.seg_run Y] at h4
      have h4 : Φ.path Y = _ := h4
      simp only [sub_zero, one_mul, zero_add] at h3 h4
      rw [h4, (N11_3Fin.seg_ends (N11_3Fin.run_cont Y) N11_3Fin.I0 hx').2]
      rcases hx'.2.lt_or_eq with h5 | h5
      · exact h3 h5
      · have h6 : Φ.path Y = Y := by rw [h4, h5]; exact (N11_3Fin.seg_run Y).symm
        have h7 : Y.run v ∈ (Φ.path Y).trace ∩ Φ.W Φ.a := ⟨by rw [h6]; exact ⟨v, hv, rfl⟩, hW ▸ h1⟩
        have h8 : Y.run v = (Φ.path Y).finish := N11_4Sgl.first_only (G.W_closed _) h7
        rw [h6] at h8
        rw [h5]
        show Y.finish ∈ _
        rw [← h8]; exact h7.2
    -- it stays near the end up to there
    have near : (Φ.path Y).trace ⊆ closure Φ.s.physicalRay := by
      obtain ⟨t, ht, e⟩ := q0
      rw [← e, N15_1.trace_part Y le_rfl ht.1 ht.2]
      have hf : Y.run t = (Φ.path Y).finish := by rw [← e, N1_1J.part_finish]
      rintro _ ⟨u, hu, rfl⟩
      have uI : u ∈ I := ⟨hu.1, hu.2.trans ht.2⟩
      refine flank_near hy _ h ⟨u, uI, rfl⟩ ?_
      by_cases h4 : Y.run u ∈ Φ.a.near (Φ.h Φ.a)
      · exact N11_4Rdn.near_mono (by linarith) h4
      obtain ⟨v, hv, h5⟩ := N12_2Fin.meets (a := Y) (d := Φ.h Φ.a) (Y0.trans (N11_4Sdj.turn_zero _)) uI h4
      have h6 : Y.run v ∈ (Φ.path Y).trace ∩ Φ.W Φ.a := by
        refine ⟨?_, hW ▸ h5⟩
        rw [← e, N15_1.trace_part Y le_rfl ht.1 ht.2]; exact ⟨v, ⟨hv.1, hv.2.trans hu.2⟩, rfl⟩
      have h8 : Y.run v = (Φ.path Y).finish := N11_4Sgl.first_only (G.W_closed _) h6
      have h9 : v = t := sY ⟨hv.1, hv.2.trans uI.2⟩ ht (h8.trans hf.symm)
      have h10 : u = v := le_antisymm (h9 ▸ hu.2) hv.2
      rw [h10]; exact level_near (by linarith) h5
    -- both are paths in the ray
    set R := Φ.a.outward (alongRay Φ.s) with hR
    have sR : R.Simple := N12_2Fin.out_simple (N7_3Fin.alongRay_simple _)
    have tR : R.trace = closure Φ.s.physicalRay := by rw [hR, N11_4Rdn.trace_outward, N10_7Fin.rim_trace, N10_7Fin.closure_ray]
    have R0 : R.start = Φ.a.turn (pt 0) := (N11_4Rdn.outward_ends (N11_4Sdy.ray_half _)).1
    have sP := N11_4Shb.pre_simple F.simple p0 (path_nt G hs hd.hit)
    have sQ := N11_4Shb.pre_simple sY q0 (path_nt G Y0 hit)
    refine pre_eq sR (pre_of_sub sP sR (by rw [tR]; exact hd.flat h) ((N11_4Shb.pre_start p0).trans (hs.trans R0.symm)))
      (pre_of_sub sQ sR (by rw [tR]; exact near) ((N11_4Shb.pre_start q0).trans (Y0.trans R0.symm))) ?_
    have h1 := hd.hit
    rw [hW] at h1 hit
    exact ray_unique (hd.flat h (finish_mem _)) (near (finish_mem _)) h1 hit
  · rw [hd.twin h]
    unfold flank eta
    rw [h.1]; rfl

/-- **The way along the flank up to a gate.** -/
theorem leg_path (S : N11_4Sch.Site Φ Dm) (K : Lane Φ.a Φ.s (eta Φ.i Φ.s y) x (sd Φ) φ (φ '' half)) (h : (Φ.path (flank Φ y)).finish ∈ Φ.W Φ.a) :
    ∃ r : ℝ, 0 < r ∧ fp (sd Φ) φ r ∈ Φ.W Φ.a ∧ (∀ q, 0 ≤ q → q < r → fp (sd Φ) φ q ∉ Φ.W Φ.a) ∧ leg (sd Φ) φ 0 r = Φ.path (flank Φ y) := by
  have G := S.geo
  set Y := flank Φ y with hY
  have eY : (alongRay (sd Φ)).map φ = Y := K.wall
  have sY : Y.Simple := flank_simple K
  obtain ⟨Y0, Y1⟩ := flank_ends K
  have q0 : (Φ.path Y).Prefix Y := N11_4Shb.thr_pre Y _
  have cl : (alongRay (sd Φ)).trace ⊆ closure half := by rw [N10_7Fin.rim_trace]; exact N9_3Fin.rim_sub _
  obtain ⟨r, hr, e⟩ : ∃ r : ℝ, 0 < r ∧ fp (sd Φ) φ r = (Φ.path Y).finish := by
    have h1 : (Φ.path Y).finish ∈ ((alongRay (sd Φ)).map φ).trace := by rw [eY]; exact N11_4Shb.pre_sub q0 (finish_mem _)
    rw [N19_2.trace_map_eq cl K.chart.2, N10_7Fin.rim_trace] at h1
    obtain ⟨p, hp, e⟩ := h1
    rcases hp with rfl | rfl | ⟨v, hv, rfl⟩
    · exact absurd (e ▸ h) (by rw [K.launch]; exact tip_W G)
    · exact absurd ((N11_4Shb.gate_wnd G Φ.a).2 (e ▸ h)) (by rw [K.goal]; exact pole_far _ _)
    · refine ⟨(sd Φ).sign * v, hv, ?_⟩
      show φ (realPt _) = _
      rw [← mul_assoc, N7_3Fin.sign_sq, one_mul]; exact e
  have hl : leg (sd Φ) φ 0 r = Φ.path Y := by
    refine pre_eq sY ?_ q0 ((leg_facts (sd Φ) K.chart.2 0 r).2.1.trans e)
    have h1 : (linePiece 0 ((sd Φ).sign * r)).Prefix (alongRay (sd Φ)) := N47_3Fin.line_pre (by rw [← mul_assoc, N7_3Fin.sign_sq, one_mul]; exact hr)
    have h2 := N60_4Fin.prefix_map h1 (K.chart.2.mono cl)
    rw [eY] at h2
    unfold leg
    rw [mul_zero]; exact h2
  refine ⟨r, hr, e ▸ h, fun q hq0 hq hqW => ?_, hl⟩
  have h1 : fp (sd Φ) φ q ∈ (Φ.path Y).trace := by rw [← hl, (leg_facts (sd Φ) K.chart.2 0 r).2.2 hr.le]; exact ⟨q, ⟨hq0, hq.le⟩, rfl⟩
  have h2 : fp (sd Φ) φ q = fp (sd Φ) φ r := (N11_4Sgl.first_only (G.W_closed _) ⟨h1, hqW⟩ : _ = _).trans e.symm
  exact hq.ne (mul_left_cancel₀ (N7_3Fin.sign_ne _) (realPt_inj (K.inj (realPt_mem _) (realPt_mem _) h2)))

/-- **The first state.** -/
theorem start_of (S : N11_4Sch.Site Φ Dm) (P : Spot Φ n B x y w φ) (F : Fair x (sd Φ) w φ c) (hd : Φ.Dep y c)
    (U : Boxed Φ.i Φ.a Φ.u → c ∈ Hit (frs Φ) → ∃ c' z b d, Under (sd Φ) w φ (frs Φ) (c.through (gt (frs Φ))) c' z b d) : Start Φ x y w φ (Φ.front c) := by
  refine ⟨fun hb => start_box S hb P.mid P.bef P.bd.bed F hd (U hb), fun hb => ?_⟩
  have e := path_flank S hb P.mid P.bef P.bd.bed F hd
  obtain ⟨r, hr, h1, h2, h3⟩ := leg_path S (lane P.bef P.mid.1 P.bd.bed) (e ▸ hd.hit)
  refine ⟨r, hr.le, h1, h2, N11_4Shb.front_ext ?_⟩
  rw [h3, ← e]; exact path_path S.geo hd.hit

theorem spot_fair (S : N11_4Sch.Site Φ Dm) (P : Spot Φ n B x y w φ) : ∀ᵐ c ∂wlk Φ w φ, Fair x (sd Φ) w φ c :=
  fair_ae S.hk P.bd.bed.valid (lane P.bef P.mid.1 P.bd.bed)

/-- **`EnvStep` holds.** -/
theorem envStep (i : Bool) (k : ℝ) (p : Profile) : EnvStep i k p := by
  intro n B _ _ _
  refine Eventually.of_forall fun L A _ J₀ J₁ _ _ s => ⟨(), 0, fun C D D₀ D₁ => ?_⟩
  intro Φ S x y w φ P
  have h : ∀ᵐ c ∂wlk Φ w φ, Boxed Φ.i Φ.a Φ.u → c ∈ Hit (frs Φ) → ∃ c' z b d, Under (sd Φ) w φ (frs Φ) (c.through (gt (frs Φ))) c' z b d := by
    by_cases hb : Boxed Φ.i Φ.a Φ.u
    · exact (under_ae S hb P.mid P.bef P.bd.bed).mono fun c h _ => h
    · exact Eventually.of_forall fun c h => absurd h hb
  filter_upwards [spot_fair S P, h] with c F U hd
  exact start_of S P F hd U

end IGBlueprint.Lib.N11_4Shm

end
