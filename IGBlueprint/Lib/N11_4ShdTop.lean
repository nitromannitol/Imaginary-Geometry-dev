import IGBlueprint.Lib.N11_4ShdWay
import IGBlueprint.Lib.N79_1Nest

/-! # Node 11.4, the middle of a walk: the start at an end without a box

`arc_prefix`: a simple curve on a simple curve with the same start is an initial part of it. `leg_path`: the way along the flank to the second gate is the path
of `Dep`. `firstStep`: **`FirstStep`**. -/

set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Shd
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sch
open IGBlueprint.Lib.N11_4Sdm (Pt wal rdg wnd core Way Sofar)
open IGBlueprint.Lib.N11_4Sdg (Cht BedOf sd)
open IGBlueprint.Lib.N11_4Sdj (Geo Before)
open IGBlueprint.Lib.N11_4Sha
open IGBlueprint.Lib.N7_3Fin (realPt_mem map_facts trace_join)

local notation "I" => unitInterval

/-- A simple curve on a simple curve, with the same start, is an initial part. -/
theorem arc_prefix {P D : Curve} (hP : P.Simple) (hD : D.Simple) (h0 : P.start = D.start) (hs : P.trace ⊆ D.trace) : P.Prefix D := by
  let F : I → Sph := fun t => D.run t
  have cF : Continuous F := (N11_3Fin.run_cont D).comp_continuous continuous_subtype_val fun t => t.2
  have iF : Function.Injective F := fun a b e => Subtype.ext (hD a.2 b.2 e)
  have E := (cF.isClosedEmbedding iF).isEmbedding
  have hm : ∀ t : I, P.run t ∈ range F := fun t => by
    obtain ⟨s, hs, e⟩ := hs (mem_image_of_mem P.run t.2)
    exact ⟨⟨s, hs⟩, e⟩
  let g : I → I := fun t => E.toHomeomorph.symm ⟨P.run t, hm t⟩
  have cg : Continuous g := E.toHomeomorph.symm.continuous.comp
    (((N11_3Fin.run_cont P).comp_continuous continuous_subtype_val fun t => t.2).subtype_mk _)
  have eg : ∀ t : I, D.run (g t) = P.run t := fun t => congrArg Subtype.val (E.toHomeomorph.apply_symm_apply ⟨P.run t, hm t⟩)
  have g0 : g 0 = 0 := iF ((eg 0).trans h0)
  obtain ⟨m, -, hmax⟩ := isCompact_univ.exists_isMaxOn univ_nonempty (cg.continuousOn (s := univ))
  have hmx : ∀ t, g t ≤ g m := fun t => hmax (mem_univ t)
  have pos : (0 : ℝ) < g m := by
    refine lt_of_le_of_ne (g m).2.1 fun e => ?_
    have h1 : g 1 = 0 := le_antisymm ((hmx 1).trans (Subtype.ext e.symm).le) (g 1).2.1
    have h2 := (eg 1).symm.trans ((congrArg (fun q : I => D.run q) (h1.trans g0.symm)).trans (eg 0))
    exact one_ne_zero (hP ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩ h2)
  have im : P.run '' Icc 0 1 = D.run '' Icc 0 (g m : ℝ) := by
    ext q; constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨g ⟨t, ht⟩, ⟨(g _).2.1, hmx _⟩, eg ⟨t, ht⟩⟩
    · rintro ⟨s, hs, rfl⟩
      have sI : s ∈ I := ⟨hs.1, hs.2.trans (g m).2.2⟩
      obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge cg (c := (⟨s, sI⟩ : I)) ⟨0, by rw [g0]; exact hs.1⟩ ⟨m, hs.2⟩
      exact ⟨t, t.2, by rw [← eg t, ht]⟩
  have := N79_1Nest.part_eq_part hP hD ⟨one_pos, le_rfl⟩ ⟨pos, (g m).2.2⟩ im h0
  rw [N79_1Nest.part_one] at this
  exact ⟨g m, (g m).2, this.symm⟩

variable {A : Scheme} {Φ : Strand A} {x y : Curve} {w : Wall} {φ : SphereMap} {n : ℕ} {B : ℝ} {Dm : ℝ}

theorem leg_simple (b : BedOf Φ x y w φ) (cφ : ContinuousOn φ (closure half)) {r r' : ℝ} (h : r < r') : (leg (sd Φ) φ r r').Simple :=
  N7_3Fin.simple_map (line_simple _ h) (by rw [(line_facts (sd Φ) r r').2.2 h.le]; rintro _ ⟨q, -, rfl⟩; exact realPt_mem _) cφ b.cht.inj

theorem leg_join (cφ : ContinuousOn φ (closure half)) (t : Side) {r r' r'' : ℝ} (h : r ≤ r') (h' : r' ≤ r'') :
    (leg t φ r r').join (leg t φ r' r'') = leg t φ r r'' := by
  have sub : ∀ {a b : ℝ}, a ≤ b → (linePiece (t.sign * a) (t.sign * b)).trace ⊆ closure half := fun {a b} h => by
    rw [(line_facts t a b).2.2 h]; rintro _ ⟨q, -, rfl⟩; exact realPt_mem _
  show ((linePiece _ _).map φ).join ((linePiece _ _).map φ) = (linePiece _ _).map φ
  rw [← N8_2Fin.map_join' ((line_facts t r r').2.1.trans (line_facts t r' r'').1.symm) (sub h) (sub h') cφ, line_join t h h']

theorem fp_zero (b : BedOf Φ x y w φ) : fp (sd Φ) φ 0 = Φ.a.turn (pt 0) := by
  show φ (realPt (_ * 0)) = _; rw [mul_zero, N7_3Fin.realPt_zero]; exact b.zero

/-- The gate `W` of an end does not contain the end. -/
theorem end_off (G : Geo Φ) : Φ.a.turn (pt 0) ∉ Φ.W Φ.a := fun h => by
  have two : Φ.a.turn (pt 0) = pt 0 ∨ Φ.a.turn (pt 0) = pole := (ends_two Φ.a).imp And.left And.left
  by_cases ha : Φ.a.activePart Φ.u Φ.i
  · rw [(N11_4Sdj.V_act ha).2] at h
    have h1 := (G.tube Φ.a (N11_4Sdj.act_ne ha)).area (image_mono (fun _ h => h.1) (N11_4Sdj.mem_gateW.1 h))
    rcases two with e | e
    · rw [e] at h1
      refine h1.2 ?_
      rw [show N11_4Rdn.zm Φ.a (Φ.h Φ.a) (pt 0) = pt 0 from by show pt (_ * 0) = _; rw [mul_zero]]
      exact Or.inl rfl
    · rw [e] at h1
      exact h1.1 (Or.inl rfl)
  · rw [(N11_4Sdj.V_flat ha).2] at h
    obtain ⟨h1, h2, -⟩ := N12_2Fin.level_iff.1 h
    exact two.elim h1 h2

/-- The way along the flank to the second gate is the path of `Dep`. -/
theorem leg_path (G : Geo Φ) (b : BedOf Φ x y w φ) (cφ : ContinuousOn φ (closure half)) {r₀ : ℝ} (h0 : 0 < r₀) (hW : fp (sd Φ) φ r₀ ∈ Φ.W Φ.a)
    (hf : ∀ q, 0 ≤ q → q < r₀ → fp (sd Φ) φ q ∉ Φ.W Φ.a) : Φ.path (leg (sd Φ) φ 0 r₀) = leg (sd Φ) φ 0 r₀ := by
  obtain ⟨l1, l2, l3⟩ := leg_facts (sd Φ) cφ 0 r₀
  have sP := leg_simple b cφ h0
  have hc := N11_3Fin.run_cont (leg (sd Φ) φ 0 r₀)
  have h1 := N11_3Fin.hit_up hc (a := 0) (b := 1) (s := 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ ⟨zero_le_one, le_rfl⟩ (G.W_closed Φ.a)
    (fun t ht _ hlt hm => by
      have h2 : (leg (sd Φ) φ 0 r₀).run t ∈ (leg (sd Φ) φ 0 r₀).trace := mem_image_of_mem _ ht
      rw [l3 h0.le] at h2
      obtain ⟨q, hq, e⟩ := h2
      rcases hq.2.eq_or_lt with rfl | h3
      · exact hlt.ne (sP ht ⟨zero_le_one, le_rfl⟩ (e.symm.trans l2.symm))
      · exact hf q hq.1 h3 (by rw [show fp (sd Φ) φ q = _ from e]; exact hm)) (by
      rw [show (leg (sd Φ) φ 0 r₀).run 1 = _ from l2]; exact hW)
  rwa [← N11_3Fin.seg_run] at h1

/-- At an end without a box the flank is dead. -/
theorem free_rdg (T : N11_4Sch.Site Φ Dm) (hb : ¬N11_4Sde.Boxed Φ.i Φ.a Φ.u) {q : Sph} (hn : q ∈ wnd Φ Φ.a) (hw : q ∈ wal Φ y) (h0 : q ≠ pt 0) (h1 : q ≠ pole) :
    rdg Φ q ≤ -2 := by
  unfold N11_4Sde.Boxed at hb; unfold rdg
  rcases Bool.eq_false_or_eq_true Φ.i with hi | hi
  · rw [hi, ite_eq_left rfl, not_lt] at hb
    rw [wal_up hi] at hw
    rw [ite_eq_left hi, prof_val T.hp T.geo T.ok hw hn h0 h1]; linarith
  · rw [hi, ite_eq_right Bool.false_ne_true, not_lt] at hb
    rw [hi, ite_eq_right Bool.false_ne_true]
    split_ifs with h2
    · rw [prof_val T.hp T.geo T.ok h2 hn h0 h1, max_eq_left (by linarith), add_zero]
    · exact le_rfl

/-- The flank up to the second gate is the path which `Dep` asks for. -/
theorem leg_dep (T : N11_4Sch.Site Φ Dm) (hy : Before Φ y) (hx : Middle x) (b : BedOf Φ x y w φ) (hb : ¬N11_4Sde.Boxed Φ.i Φ.a Φ.u) {r₀ : ℝ} (h0 : 0 < r₀)
    (hW : fp (sd Φ) φ r₀ ∈ Φ.W Φ.a) (hf : ∀ q, 0 ≤ q → q < r₀ → fp (sd Φ) φ q ∉ Φ.W Φ.a) : Φ.Dep y (leg (sd Φ) φ 0 r₀) := by
  have cφ := (lane_of hx b).chart.2
  obtain ⟨l1, l2, l3⟩ := leg_facts (sd Φ) cφ 0 r₀
  have e := leg_path T.geo b cφ h0 hW hf
  have sP := leg_simple b cφ h0
  have sw := leg_wal hx b le_rfl h0.le
  refine ⟨by rw [e, l2]; exact hW, fun h => absurd h hb, fun h => ?_, fun h => ?_⟩
  · rw [e]
    rcases Bool.eq_false_or_eq_true Φ.i with hi | hi
    · rw [← wal_up hi y]; exact sw
    · have h2 : Φ.W Φ.a = extendedLevel Φ.a (Φ.h Φ.a) := (N11_4Sdj.V_flat (N11_4Sdj.act_flat h)).2
      have h3 : Φ.a.wallValue Φ.u ≤ 0 := by unfold Flat at h; rw [hi] at h; exact le_of_eq h
      have L0 := T.geo.pos
      intro q hq
      refine ((ray_wal hy fun _ => h3).subset ⟨sw hq, ?_⟩).1
      obtain ⟨t, ht, rfl⟩ := hq
      by_cases h4 : (leg (sd Φ) φ 0 r₀).run t ∈ Φ.a.near (Φ.h Φ.a)
      · exact N11_4Rdn.near_mono (by linarith) h4
      · obtain ⟨v, hv, h5⟩ := N11_4Sdj.meets' (N11_3Fin.run_cont _) (l1.trans ((fp_zero b).trans (N11_4Sdj.turn_zero Φ.a))) ht h4
        have vI : v ∈ I := ⟨hv.1, hv.2.trans ht.2⟩
        have h6 : (leg (sd Φ) φ 0 r₀).run v ∈ (leg (sd Φ) φ 0 r₀).trace := mem_image_of_mem _ vI
        rw [l3 h0.le] at h6
        obtain ⟨q, hq, e6⟩ := h6
        have h7 : q = r₀ := hq.2.eq_or_lt.resolve_right fun h7 => hf q hq.1 h7 (by rw [show fp (sd Φ) φ q = _ from e6, h2]; exact h5)
        have h8 : v = 1 := sP vI ⟨zero_le_one, le_rfl⟩ (e6.symm.trans (by rw [h7]; exact l2.symm))
        rw [show t = v from le_antisymm (by rw [h8]; exact ht.2) hv.2]
        exact N12_2Fin.level_near (by linarith) h5
  · have hF := hy h.1
    have o := N11_4Rdn.outward_ends (e := Φ.a) hF.2.1
    have pf : (leg (sd Φ) φ 0 r₀).Prefix (Φ.a.outward y) := by
      refine arc_prefix sP (N12_2Fin.out_simple hF.1) (l1.trans ((fp_zero b).trans o.1.symm)) ?_
      rw [out_tr]; exact sw.trans (wal_down h.1 y).subset
    exact (path_ext T.geo pf (by rw [e, l2]; exact hW)).symm

/-- **`FirstStep`.** -/
theorem firstStep (i : Bool) (k : ℝ) (p : Profile) : FirstStep i k p := by
  intro n B hk hp h1
  refine Eventually.of_forall fun L A _ J₀ J₁ _ _ s => ⟨(), 0, fun C D D₀ D₁ => ?_⟩
  intro Φ T hb x y w φ r₀ r₁ hx hy hd b h00 hW hf S hV u hK
  have hx' : Middle x := hx.1
  have cφ := (lane_of hx' b.bed).chart.2
  have h0 : 0 < r₀ := lt_of_le_of_ne h00 fun e => end_off T.geo (by rw [← fp_zero b.bed, e]; exact hW)
  have h1 : 0 < r₁ := h0.trans_le S.le
  have L0 := ln_of hy hx' b.bed
  obtain ⟨l1, l2, l3⟩ := leg_facts (sd Φ) cφ 0 r₀
  obtain ⟨m1, m2, m3⟩ := leg_facts (sd Φ) cφ r₀ r₁
  have dep := leg_dep T hy hx' b.bed hb h0 hW hf
  have e := leg_path T.geo b.bed cφ h0 hW hf
  have sP := leg_simple b.bed cφ h0
  have sQ := leg_simple b.bed cφ h1
  obtain ⟨g1, g2⟩ := front_path T.geo (leg (sd Φ) φ 0 r₀)
  rw [e] at g1 g2
  have eQ : way u (leg (sd Φ) φ r₀ r₁) = leg (sd Φ) φ 0 r₁ := by
    show ((Φ.out _).join (Φ.cross _)).join _ = _
    rw [g1, leg_join cφ _ h0.le S.le]
  have p1 : (leg (sd Φ) φ 0 r₀).Prefix (leg (sd Φ) φ 0 r₁) := by
    rw [← leg_join cφ (sd Φ) h0.le S.le]; exact N10_9Fin.prefix_join (l2.trans m1.symm)
  have pe := path_ext T.geo p1 dep.hit
  have hh : (leg (sd Φ) φ 0 r₀).trace ⊆ closure half := by
    have L := lane_of hx' b.bed
    have up : MapsTo φ half half := fun p hp => L.sub (mem_image_of_mem φ hp)
    rw [l3 h0.le]
    rintro _ ⟨q, -, rfl⟩
    exact closure_mono up.image_subset (cφ.image_closure ⟨_, realPt_mem _, rfl⟩)
  have near := near_a T.geo T.base₀ hy sP (l1.trans (fp_zero b.bed)) hh dep
  rw [e, l3 h0.le] at near
  -- the wall is dead up to the gate
  have dead : ∀ q, 0 < q → q < r₀ → w.val q ≤ 0 := fun q hq hq' => by
    have hn := near (mem_image_of_mem _ ⟨hq.le, hq'.le⟩)
    obtain ⟨c1, c2⟩ := fp_ends hx' b.bed hq
    have h2 := val_read T.hp hx' b hq (win_cst T.hp T.geo T.ok hy hx' b hq hn)
    linarith [free_rdg T hb hn (wal_mem hx' b.bed hq.le) c1 c2]
  have dead' : ∀ q, 0 ≤ q → q < r₁ → w.val q ≤ 0 := fun q hq hq' => by
    rcases le_or_gt r₀ q with h2 | h2
    · exact (S.first q h2 hq').1
    rcases hq.eq_or_lt with rfl | h3
    · obtain ⟨z, h4, h5, h6⟩ := ((N7_3Fin.val_right w 0).and (((gt_mem_nhds h0).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin)).exists
      rw [← h4]; exact dead z h6 h5
    · exact dead q h3 h2
  -- the cursor
  obtain ⟨c', c1, c2, c3⟩ := advance (t := sd Φ) T.hk b.bed.valid _ _ (.zero 0) le_rfl 0 r₁
    (by rw [mul_zero, N7_3Fin.realPt_zero]; exact const_finish _) h1.le (S.mem.resolve_right hV) dead'
  have c4 : strokePath φ c' = leg (sd Φ) φ 0 r₁ := by
    show c'.past.map φ = _
    rw [c3]
    have := N7_4Fin.const_join_all (linePiece ((sd Φ).sign * 0) ((sd Φ).sign * r₁))
    rw [(line_facts (sd Φ) 0 r₁).1, mul_zero, N7_3Fin.realPt_zero] at this
    show ((Curve.const (pt 0)).join _).map φ = _
    rw [mul_zero, this, show leg (sd Φ) φ 0 r₁ = (linePiece ((sd Φ).sign * 0) ((sd Φ).sign * r₁)).map φ from rfl, mul_zero]
  refine ⟨⟨x, y, .launch, u, leg (sd Φ) φ r₀ r₁, tidyData φ c'⟩, ⟨rfl, rfl, rfl, rfl⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, fun h => absurd h hb, ?_⟩
  · rw [eQ]; exact sQ
  · rw [eQ]; exact (leg_facts (sd Φ) cφ 0 r₁).1.trans (fp_zero b.bed)
  · rw [eQ]; exact L0.dj.mono_left (leg_wal hx' b.bed le_rfl h1.le)
  · rw [eQ]; exact dep_ext pe dep
  · rw [eQ]; exact front_ext pe
  · exact m1.trans (l2.symm.trans g2.symm)
  · exact Or.inr ⟨rfl, fun h => hb h.1, hK.resolve_left fun h => hb h.1, c', c1, c2, c4.trans eQ.symm, rfl⟩

end IGBlueprint.Lib.N11_4Shd
