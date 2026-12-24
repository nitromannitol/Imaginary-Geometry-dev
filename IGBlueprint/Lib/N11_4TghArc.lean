import IGBlueprint.Lib.N11_4TggFlk
import IGBlueprint.Lib.N11_4TgjPth
import IGBlueprint.Lib.N11_4SraFam

/-! # Node 11.4, `TrimGateStmt`, L4: the clocks of the crossing and of a flank at one chord

`tail_clock`: what follows the last visit of a closed set, on the clock of the curve. `Cross`: the crossing of the key after its last visit of the hull, and the rest of the path.
`Flank`: a flank on its clock; `b` is the last visit of the hull, `τ` the end of the arc of the key. After `b` it does not meet the path (`Flank.off`), from `τ` on it lies in `C`. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Tgh
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg
  IGBlueprint.Lib.N11_4Tfa IGBlueprint.Lib.N11_4Tga IGBlueprint.Lib.N11_4Tgf IGBlueprint.Lib.N11_4Tgj
open IGBlueprint.Lib.N11_4Rdn (seg_mem near_mono)
open IGBlueprint.Lib.N11_4Tgg (Turns flank_near)
open IGBlueprint.Lib.N11_4Sqg (Pair)

local notation "I" => unitInterval

/-- The last visit of a closed set. -/
theorem last_visit {F : ℝ → Sph} (hF : ContinuousOn F I) {Z : Set Sph} (hZ : IsClosed Z) (h : ∃ u ∈ I, F u ∈ Z) :
    ∃ q ∈ I, F q ∈ Z ∧ ∀ u ∈ I, q < u → F u ∉ Z := by
  have cA : IsCompact (I ∩ F ⁻¹' Z) := isCompact_Icc.of_isClosed_subset (hF.preimage_isClosed_of_isClosed isClosed_Icc hZ) inter_subset_left
  obtain ⟨u, hu, hz⟩ := h
  have m := cA.sSup_mem ⟨u, hu, hz⟩
  exact ⟨_, m.1, m.2, fun v hv hqv k => absurd (le_csSup cA.bddAbove ⟨hv, k⟩) (not_le.2 hqv)⟩

/-- **What follows the last visit**, on the clock of the curve. -/
theorem tail_clock {F : ℝ → Sph} (hF : ContinuousOn F I) (hi : InjOn F I) {Z : Set Sph} (hZ : IsClosed Z) {a q b : ℝ} (ha : 0 ≤ a) (haq : a ≤ q) (hqb : q < b)
    (hb : b ≤ 1) (hq : F q ∈ Z) (ho : ∀ u ∈ I, q < u → F u ∉ Z) :
    ∃ θ : ℝ → ℝ, ContinuousOn θ I ∧ StrictMonoOn θ I ∧ MapsTo θ I (Icc q b) ∧ θ 0 = q ∧ θ 1 = b ∧ (∀ r ∈ I, (tailOf Z (seg F a b)).run r = F (θ r)) ∧
      (tailOf Z (seg F a b)).trace = F '' Icc q b := by
  have q0 := ha.trans haq
  obtain ⟨θ, h1, h2, h3, h4, h5, h6⟩ := run_seg hF hi q0 hqb hb
  have e : tailOf Z (seg F a b) = seg F q b := tail_seg hF hZ ⟨ha, haq.trans (hqb.le.trans hb)⟩ ⟨q0.trans hqb.le, hb⟩ ⟨haq, hqb.le⟩ hq ho
  refine ⟨θ, ?_, h1, h2, h4, h5, fun r hr => by rw [e]; exact h6 r hr, ?_⟩
  · -- a monotone surjection has no jumps
    intro r hr
    show Tendsto θ _ (𝓝 (θ r))
    refine tendsto_order.2 ⟨fun y hy => ?_, fun y hy => ?_⟩
    · rcases lt_or_ge y q with h | h
      · filter_upwards [self_mem_nhdsWithin] with v hv using h.trans_le (h2 hv).1
      · obtain ⟨v, hv, rfl⟩ := h3 ⟨h, hy.le.trans (h2 hr).2⟩
        have hvr := (h1.lt_iff_lt hv hr).1 hy
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hvr)] with w hw hw' using h1 hv hw hw'
    · rcases lt_or_ge b y with h | h
      · filter_upwards [self_mem_nhdsWithin] with v hv using (h2 hv).2.trans_lt h
      · obtain ⟨v, hv, rfl⟩ := h3 ⟨(h2 hr).1.trans hy.le, h⟩
        have hvr := (h1.lt_iff_lt hr hv).1 hy
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hvr)] with w hw hw' using h1 hw hv hw'
  · rw [e, seg_trace hF ⟨q0, hqb.le.trans hb⟩ ⟨q0.trans hqb.le, hb⟩, uIcc_of_le hqb.le]

variable {J J₀ J₁ : Junction} {x : MidChord} {r₀ r₁ : Side → ℝ} {ρ : Side → Sph → ℝ} {N₀ : ℕ} {B₀ : ℝ} {N C : Set Sph} {KA : Set Curve} {KB : Side → Set Curve}

theorem scl_inj (J : Junction) (x : MidChord) : Function.Injective (dilation (scl J x)) := N6_5.dilation_inj (Real.exp_pos _).ne'

/-! ## The crossing -/

/-- **The path at one chord.** `E` is the path up to the last visit of the hull, in the picture. -/
structure Cross (J₀ J₁ : Junction) (x : MidChord) (N : Set Sph) (E : Set Sph) : Prop where
  closed : IsClosed E
  conn : IsPreconnected E
  sub : E ⊆ x.P.trace
  cross : dilation (scl J₀ x) '' (crossA J₀ .redraw (x.key J₀ J₁ .redraw).2.1).trace ⊆ x.P.trace
  cover : x.P.trace ⊆ E ∪ dilation (scl J₀ x) '' (arcA J₀ .redraw (x.key J₀ J₁ .redraw).2.1).trace
  arc : (arcA J₀ .redraw (x.key J₀ J₁ .redraw).2.1).trace ⊆ (crossA J₀ .redraw (x.key J₀ J₁ .redraw).2.1).trace
  start : dilation (scl J₀ x) ((arcA J₀ .redraw (x.key J₀ J₁ .redraw).2.1).run 0) ∈ E
  out : ∀ r ∈ Ioc (0 : ℝ) 1, dilation (scl J₀ x) ((arcA J₀ .redraw (x.key J₀ J₁ .redraw).2.1).run r) ∉ E
  back : E ∩ closure half ⊆ dilation (scl J₀ x) '' N

theorem crossA_run_mem {J : Junction} {k : Key} {u : ℝ} (hu : u ∈ I) : (crossA J .redraw k).run u ∈ (crossA J .redraw k).trace := ⟨u, hu, rfl⟩

/-- The crossing of the key lies near the level 0, in the half plane. -/
theorem crossA_near (hJ : J₀.OK) (ok : x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀) :
    (crossA J₀ .redraw (x.key J₀ J₁ .redraw).2.1).trace ⊆ J₀.e.near (-J₀.L) ∩ half := by
  have e : (crossA J₀ .redraw (x.key J₀ J₁ .redraw).2.1).trace = dilation (Real.exp (J₀.e.sign * (J₀.box .redraw).off)) '' (x.cross J₀ .redraw).trace := N11_4Sra.moved_trace _ _ _
  rw [e]
  rintro _ ⟨q, hq, rfl⟩
  obtain ⟨z, hz, rfl⟩ := (N11_4F.cross_crosses (κ := .redraw) hJ trivial ok).2.2.2 hq
  have hA : (J₀.box .redraw).F.box.F z ∈ (J₀.box .redraw).F.box.area := ⟨z, hz.1.1, rfl⟩
  have h0 : (0 : ℝ) ≤ (J₀.box .redraw).off := mul_nonneg (Nat.cast_nonneg J₀.a) hJ.pos.le
  refine ⟨(dilP_near _ _ _ _).2 (band_sub J₀.e ?_ (N11_4Tff.box_area hJ (κ := .redraw) trivial hA)), (dilP_half (Real.exp_pos _) _).2 ((N11_4F.tip_facts (κ := .redraw) hJ trivial ok).2.1 hA)⟩
  linarith [hJ.pos]

theorem crossA_simple (hJ : J₀.OK) (ok : x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀) : (crossA J₀ .redraw (x.key J₀ J₁ .redraw).2.1).Simple :=
  N6_5.simple_map_dilation (N11_4F.cross_crosses (κ := .redraw) hJ trivial ok).1 (Real.exp_pos _)

theorem cross_of (hJ : J₀.OK) (ok : x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀) (hP : Pair N C) (H : Hull J₀ .redraw (x.key J₀ J₁ .redraw).2.1 N C KA KB) :
    ∃ E, Cross J₀ J₁ x N E := by
  set k := (x.key J₀ J₁ .redraw).2.1 with hk
  set X := crossA J₀ .redraw k with hX
  have Xc := N11_3Fin.run_cont X
  have Xs : X.Simple := crossA_simple hJ ok
  have ds : Continuous (dilation (scl J₀ x)) := dil_ct _
  have dh : Continuous (dilation (Real.exp (J₀.e.sign * x.height₀ J₀ .redraw))) := dil_ct _
  have hV := (box_data hJ (κ := .redraw) trivial).1.valid
  obtain ⟨T, σ, K, -⟩ := N11_3Fin.exists_cut hV.1 (x.past J₀ .redraw)
  have zr := N11_3Fin.run_cont (x.past J₀ .redraw)
  have hσ : σ ∈ I := ⟨K.σ_mem.1, K.σ_mem.2.trans K.T_mem.2⟩
  have tV : ((J₀.box .redraw).F.box.toV (x.past J₀ .redraw)).trace = (x.past J₀ .redraw).run '' Icc 0 σ := by
    rw [K.toV, seg_trace zr N11_3Fin.I0 hσ, uIcc_of_le hσ.1]
  -- the start of the crossing
  have hs : (x.cross J₀ .redraw).start = (x.past J₀ .redraw).run σ := by
    show ((J₀.box .redraw).F.box.crossing (x.past J₀ .redraw)).start = _
    rw [K.cross]; exact (seg_ends zr hσ K.T_mem).1
  have X0 : X.run 0 = dilation (Real.exp (J₀.e.sign * (J₀.box .redraw).off)) ((x.past J₀ .redraw).run σ) := by
    rw [← hs]; exact N62_6Fin.start_map' (dil_ct _).continuousOn
  have X0' : dilation (scl J₀ x) (X.run 0) = dilation (Real.exp (J₀.e.sign * x.height₀ J₀ .redraw)) ((x.past J₀ .redraw).run σ) := by rw [X0, dil_box]
  have Xh : ∀ u ∈ I, X.run u ∈ closure half := fun u hu => subset_closure (crossA_near hJ ok (crossA_run_mem hu)).2
  have hin : X.run 0 ∈ backN J₀ .redraw := by
    have h1 : (x.past J₀ .redraw).run σ ∈ ((J₀.box .redraw).F.box.toV (x.past J₀ .redraw)).trace := by rw [tV]; exact ⟨σ, ⟨hσ.1, le_rfl⟩, rfl⟩
    have h2 : (x.past J₀ .redraw).run σ ∈ closure half := (dil_cl' _).1 (X0 ▸ Xh 0 N11_3Fin.I0)
    obtain ⟨p, hp, e⟩ := past_back hJ ok h1 h2
    exact scl_inj J₀ x (e.trans X0'.symm) ▸ hp
  obtain ⟨q, hq, q1, q2⟩ := last_visit Xc (backN_closed J₀) ⟨0, N11_3Fin.I0, hin⟩
  have aE : arcA J₀ .redraw k = tailOf (backN J₀ .redraw) (seg X.run 0 1) := by rw [← seg_run X]; rfl
  have q1' : q < 1 := lt_of_le_of_ne hq.2 fun h => by
    have h1 : (arcA J₀ .redraw k).finish ∈ C := H.isA.finish
    have h2 : (arcA J₀ .redraw k).finish = X.finish := (N31_6.finish_rev _).trans ((N31_6.start_part _ _ _).trans (N31_6.start_rev X))
    rw [h2] at h1
    exact disjoint_left.1 hP.disj (H.back (show X.run 1 ∈ _ by rw [← h]; exact q1)) h1
  obtain ⟨θ, -, t2, t3, t4, -, t6, t7⟩ := tail_clock Xc Xs (backN_closed J₀) le_rfl hq.1 q1' le_rfl q1 q2
  rw [← aE] at t6 t7
  have pP : (x.past J₀ .redraw).trace = dilation (Real.exp (-(J₀.e.sign * x.height₀ J₀ .redraw))) '' x.P.trace := N30_2Trace.trace_map _ (dil_ct _)
  have xP : dilation (scl J₀ x) '' X.trace ⊆ x.P.trace := by
    rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    have e1 : X.run u ∈ dilation (Real.exp (J₀.e.sign * (J₀.box .redraw).off)) '' (x.cross J₀ .redraw).trace := by
      rw [← N11_4Sra.moved_trace]; exact ⟨u, hu, rfl⟩
    obtain ⟨p, hp, e⟩ := e1
    have h1 : p ∈ (x.past J₀ .redraw).trace := by
      unfold MidChord.cross at hp
      rw [K.cross] at hp
      obtain ⟨v, hv, rfl⟩ := (seg_mem zr hσ K.T_mem K.σ_mem.2).1 hp
      exact ⟨v, ⟨hσ.1.trans hv.1, hv.2.trans K.T_mem.2⟩, rfl⟩
    rw [pP] at h1
    obtain ⟨p', hp', rfl⟩ := h1
    rw [← e, dil_box, dil_neg]; exact hp'
  refine ⟨dilation (Real.exp (J₀.e.sign * x.height₀ J₀ .redraw)) '' ((x.past J₀ .redraw).run '' Icc 0 σ) ∪ dilation (scl J₀ x) '' (X.run '' Icc 0 q), ?_, ?_, ?_, xP, ?_, ?_, ?_, ?_, ?_⟩
  · exact ((isCompact_Icc.image_of_continuousOn (zr.mono (Icc_subset_Icc_right hσ.2))).image dh).isClosed.union
      ((isCompact_Icc.image_of_continuousOn (Xc.mono (Icc_subset_Icc_right hq.2))).image ds).isClosed
  · exact ((isPreconnected_Icc.image _ (zr.mono (Icc_subset_Icc_right hσ.2))).image _ dh.continuousOn).union (dilation (scl J₀ x) (X.run 0))
      (X0' ▸ ⟨_, ⟨σ, ⟨hσ.1, le_rfl⟩, rfl⟩, rfl⟩) ⟨_, ⟨0, ⟨le_rfl, hq.1⟩, rfl⟩, rfl⟩ ((isPreconnected_Icc.image _ (Xc.mono (Icc_subset_Icc_right hq.2))).image _ ds.continuousOn)
  · rintro _ (⟨_, ⟨u, hu, rfl⟩, rfl⟩ | ⟨_, ⟨u, hu, rfl⟩, rfl⟩)
    · have h1 : (x.past J₀ .redraw).run u ∈ (x.past J₀ .redraw).trace := ⟨u, ⟨hu.1, hu.2.trans hσ.2⟩, rfl⟩
      rw [pP] at h1
      obtain ⟨p, hp, e⟩ := h1
      rw [← e, dil_neg]; exact hp
    · exact xP ⟨_, ⟨u, ⟨hu.1, hu.2.trans hq.2⟩, rfl⟩, rfl⟩
  · intro p hp
    rcases path_parts hJ ok hp with ⟨p', hp', rfl⟩ | ⟨p', hp', rfl⟩
    · rw [tV] at hp'; exact Or.inl (Or.inl ⟨p', hp', rfl⟩)
    · rw [← dil_box]
      have h1 : dilation (Real.exp (J₀.e.sign * (J₀.box .redraw).off)) p' ∈ X.trace := by
        show _ ∈ (movedTo _ _ _).trace
        rw [N11_4Sra.moved_trace]; exact ⟨p', hp', rfl⟩
      obtain ⟨u, hu, e⟩ := h1
      rw [← e]
      rcases le_total u q with h | h
      · exact Or.inl (Or.inr ⟨_, ⟨u, ⟨hu.1, h⟩, rfl⟩, rfl⟩)
      · refine Or.inr ⟨_, ?_, rfl⟩
        rw [t7]; exact ⟨u, ⟨h, hu.2⟩, rfl⟩
  · rw [t7]; rintro _ ⟨u, hu, rfl⟩; exact ⟨u, ⟨hq.1.trans hu.1, hu.2⟩, rfl⟩
  · rw [t6 0 N11_3Fin.I0, t4]; exact Or.inr ⟨_, ⟨q, ⟨hq.1, le_rfl⟩, rfl⟩, rfl⟩
  · intro r hr
    have hr' : r ∈ I := ⟨hr.1.le, hr.2⟩
    have h1 : q < θ r := t4 ▸ t2 N11_3Fin.I0 hr' hr.1
    have h2 : θ r ∈ I := ⟨hq.1.trans h1.le, (t3 hr').2⟩
    rw [t6 r hr']
    rintro (⟨p, hp, e⟩ | ⟨_, ⟨u, hu, rfl⟩, e⟩)
    · rw [← tV] at hp
      have h3 : p ∈ closure half := (dil_cl' _).1 (e ▸ (dil_cl' _).2 (Xh _ h2))
      obtain ⟨p', hp', e'⟩ := past_back hJ ok hp h3
      exact q2 _ h2 h1 (scl_inj J₀ x (e'.trans e) ▸ hp')
    · have := Xs ⟨hu.1, hu.2.trans hq.2⟩ h2 (scl_inj J₀ x e)
      linarith [hu.2]
  · rintro _ ⟨⟨p, hp, rfl⟩ | ⟨_, ⟨u, hu, rfl⟩, rfl⟩, hc⟩
    · rw [← tV] at hp
      exact image_mono H.back (past_back hJ ok hp ((dil_cl' _).1 hc))
    · refine mem_image_of_mem _ ?_
      have hu' : u ∈ I := ⟨hu.1, hu.2.trans hq.2⟩
      rcases H.earlyA (crossA_run_mem hu') with h | h
      · exact h
      · rw [t7] at h
        obtain ⟨v, hv, e⟩ := h
        have := Xs ⟨hq.1.trans hv.1, hv.2⟩ hu' e
        have e2 : u = q := le_antisymm hu.2 (this ▸ hv.1)
        exact H.back (e2 ▸ q1)

/-! ## A flank -/

/-- The flank in the picture, from the first end. -/
def leg (J : Junction) (c : Curve) (u : ℝ) : Sph := c.run (N11_4Tfa.dir J u)

theorem leg_cont (J : Junction) (c : Curve) : ContinuousOn (leg J c) I :=
  (N11_3Fin.run_cont c).comp (by unfold N11_4Tfa.dir; split_ifs <;> fun_prop) fun _ hu => dir_mem J hu

theorem leg_inj {c : Curve} (sc : c.Simple) : InjOn (leg J c) I := fun u hu v hv h => by
  have := sc (dir_mem J hu) (dir_mem J hv) h
  rw [← dir_dir (J := J) u, this, dir_dir]

theorem base_inj {D : ℝ} {c : Curve} (sc : c.Simple) : InjOn (base J D c) I := fun u hu v hv h => leg_inj (J := J) sc hu hv (by
  show c.run _ = c.run _
  rw [← back_base D c u, ← back_base D c v, h])

/-- **One flank at one chord**: `b` is the last visit of the hull, `τ` the end of the arc of the key. -/
structure Flank (J₀ J₁ : Junction) (x : MidChord) (t : Side) (N C : Set Sph) (b τ : ℝ) : Prop where
  b0 : 0 ≤ b
  bτ : b < τ
  τ1 : τ < 1
  clock : ∃ θ : ℝ → ℝ, ContinuousOn θ I ∧ StrictMonoOn θ I ∧ MapsTo θ I (Icc b τ) ∧ θ 0 = b ∧ θ 1 = τ ∧
    ∀ r ∈ I, dilation (scl J₀ x) ((arcB J₀ .redraw (x.key J₀ J₁ .redraw).2.1 t).run r) = leg J₀ (x.c t) (θ r)
  early : ∀ u ∈ Icc 0 b, leg J₀ (x.c t) u ∈ dilation (scl J₀ x) '' N
  late : ∀ u ∈ Icc τ 1, leg J₀ (x.c t) u ∈ dilation (scl J₀ x) '' C
  /-- it does not meet the crossing -/
  off : ∀ u ∈ I, leg J₀ (x.c t) u ∉ dilation (scl J₀ x) '' (crossA J₀ .redraw (x.key J₀ J₁ .redraw).2.1).trace
  /-- after `b` it does not meet the path -/
  path : ∀ u ∈ Ioc b 1, leg J₀ (x.c t) u ∉ x.P.trace

theorem flank_of (E : MidChord.Ends J₀ J₁) (ok : x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀) (hx : HalfFlanks x) (hP : Pair N C)
    (H : Hull J₀ .redraw (x.key J₀ J₁ .redraw).2.1 N C KA KB) (hT : Turns J₀ .redraw (x.key J₀ J₁ .redraw).2.1 C) (t : Side) :
    ∃ b τ, Flank J₀ J₁ x t N C b τ := by
  have hJ := E.ok₀
  have hL := hJ.pos
  obtain ⟨hc, sc⟩ := hx t
  set k := (x.key J₀ J₁ .redraw).2.1 with hk
  set B := base J₀ x.D₀ (x.c t) with hB
  have Bc : ContinuousOn B I := base_cont _ _
  have Bi : InjOn B I := base_inj sc
  have lg : ∀ u, dilation (scl J₀ x) (B u) = leg J₀ (x.c t) u := fun u => back_base _ _ _
  obtain ⟨N', ε, Y⟩ := fixed₀ E ok hx
  obtain ⟨s, τ, T, S, hs, vs, os⟩ := chord_strand hJ Y t hc sc (ok.flanks₀ t)
  have nk : k.1 t = J₀.nearArc (J₀.deep x.D₀) (x.c t) := rfl
  have nk' : k.1 t = seg (path J₀ x.D₀ (x.c t)) 0 τ := near_eq S.τI S.reach S.top
  have fB : (flankB J₀ k t).trace = B '' Icc 0 τ := by
    rw [flankB_seg N11_3Fin.I0 S.τI nk', seg_trace Bc N11_3Fin.I0 S.τI, uIcc_of_le S.τI.1]
  have cB : cutB J₀ .redraw k t = seg B s τ := cutB_seg hJ le_rfl S.s0 S.sτ S.τI.2 nk' vs os
  have Bh : ∀ u ∈ I, B u ∈ closure half := fun u hu => (dil_cl' (J₀.e.sign * x.D₀)).1 (by
    rw [show dilation (Real.exp (J₀.e.sign * x.D₀)) (B u) = leg J₀ (x.c t) u from lg u]
    exact (dil_cl' (-(J₀.e.sign * J₀.deep x.D₀))).1 (S.half u hu))
  -- the cut lies in the hull
  have hsN : B s ∈ backN J₀ .redraw := by
    have h1 : leg J₀ (x.c t) s ∈ hull J₀ .redraw x.D₀ := by
      rw [hull_eq]
      show (x.c t).run _ ∈ _
      rw [← up_path]
      exact mem_image_of_mem _ (Or.inr (mem_iUnion.2 ⟨t, S.early s ⟨S.s0, le_rfl⟩⟩))
    obtain ⟨p, hp, e⟩ := hull_back hJ h1 (lg s ▸ (dil_cl' _).2 (Bh s S.sI))
    exact scl_inj J₀ x (e.trans (lg s).symm) ▸ hp
  obtain ⟨b, hb, b1, b2⟩ := last_visit Bc (backN_closed J₀) ⟨s, S.sI, hsN⟩
  have sb : s ≤ b := not_lt.1 fun h => b2 s S.sI h hsN
  have aB : (arcB J₀ .redraw k t).finish = B τ :=
    (N31_6.finish_rev _).trans ((N31_6.start_part _ _ _).trans ((N31_6.start_rev _).trans (by rw [cB]; exact (seg_ends Bc S.sI S.τI).2)))
  -- what follows lies in `C`
  have hl : ∀ u ∈ Icc τ 1, B u ∈ C := fun u hu => by
    rcases hu.1.eq_or_lt with h | h
    · subst h; exact aB ▸ (H.isB t).finish
    · have hu' : u ∈ I := ⟨S.τI.1.trans hu.1, hu.2⟩
      by_cases hn : B u ∈ J₀.e.near (-(14 * J₀.L))
      · refine (flank_near hJ hc sc (ok.flanks₀ t) nk hT hn (by rw [show dilation (Real.exp (J₀.e.sign * x.D₀)) (B u) = leg J₀ (x.c t) u from lg u]; exact ⟨_, dir_mem J₀ hu', rfl⟩)).resolve_left fun h' => ?_
        rw [fB] at h'
        obtain ⟨v, hv, e⟩ := h'
        have := Bi ⟨hv.1, hv.2.trans S.τI.2⟩ hu' e
        linarith [hv.2]
      · exact H.far ⟨Bh u hu', hn⟩
  have bτ : b < τ := by
    by_contra h
    exact disjoint_left.1 hP.disj (H.back b1) (hl b ⟨not_lt.1 h, hb.2⟩)
  have τ1 : τ < 1 := lt_of_le_of_ne S.τI.2 fun h => by
    have := S.top'.1.1
    rw [h] at this; exact this S.fin
  obtain ⟨θ, t1, t2, t3, t4, t5, t6, t7⟩ := tail_clock Bc Bi (backN_closed J₀) S.s0 sb bτ S.τI.2 b1 b2
  have aE : arcB J₀ .redraw k t = tailOf (backN J₀ .redraw) (seg B s τ) := by rw [← cB]; rfl
  rw [← aE] at t6 t7
  have off : ∀ u ∈ I, B u ∉ (crossA J₀ .redraw k).trace := fun u hu hX => by
    rcases le_total u τ with h | h
    · exact disjoint_left.1 (H.apart t) hX (fB ▸ ⟨u, ⟨hu.1, h⟩, rfl⟩)
    · have h8 : path J₀ x.D₀ (x.c t) τ ∉ lev J₀ 8 := fun h' => S.top'.2 (lev_mono hL (by norm_num) h')
      refine S.late τ S.τI u hu h h8 ((dn_near _ _ _ _).2 ?_)
      have h1 := (crossA_near hJ ok hX).1
      have h2 : leg J₀ (x.c t) u ∈ J₀.e.near (-J₀.L + x.D₀) := by
        rw [← lg u]
        refine (dilP_near _ _ _ _).2 ?_
        rwa [add_sub_cancel_right]
      exact near_mono (by linarith [deep_le hJ x.D₀]) h2
  have off' : ∀ u ∈ I, leg J₀ (x.c t) u ∉ dilation (scl J₀ x) '' (crossA J₀ .redraw k).trace := fun u hu h => by
    rw [← lg u] at h
    exact off u hu ((scl_inj J₀ x).mem_set_image.1 h)
  refine ⟨b, τ, hb.1, bτ, τ1, ⟨θ, t1, t2, t3, t4, t5, fun r hr => by rw [t6 r hr, lg]⟩, fun u hu => ?_, fun u hu => lg u ▸ mem_image_of_mem _ (hl u hu), off', fun u hu hp => ?_⟩
  · rw [← lg u]
    refine mem_image_of_mem _ ?_
    have hu' : u ∈ I := ⟨hu.1, hu.2.trans hb.2⟩
    rcases H.earlyB t (show B u ∈ _ by rw [fB]; exact ⟨u, ⟨hu.1, hu.2.trans bτ.le⟩, rfl⟩) with h | h
    · exact h
    · rw [t7] at h
      obtain ⟨v, hv, e⟩ := h
      have := Bi ⟨hb.1.trans hv.1, hv.2.trans S.τI.2⟩ hu' e
      have e2 : u = b := le_antisymm hu.2 (this ▸ hv.1)
      exact H.back (e2 ▸ b1)
  · have hu' : u ∈ I := ⟨hb.1.trans hu.1.le, hu.2⟩
    rcases path_parts hJ ok hp with ⟨p, hp', e⟩ | h
    · have h3 : p ∈ closure half := (dil_cl' _).1 (e ▸ lg u ▸ (dil_cl' _).2 (Bh u hu'))
      obtain ⟨p', hp'', e'⟩ := past_back hJ ok hp' h3
      exact b2 u hu' hu.1 (scl_inj J₀ x (e'.trans (e.trans (lg u).symm)) ▸ hp'')
    · obtain ⟨p, hp', e⟩ := h
      refine off' u hu' ⟨dilation (Real.exp (J₀.e.sign * (J₀.box .redraw).off)) p, ?_, by rw [dil_box, e]⟩
      show _ ∈ (movedTo _ _ _).trace
      rw [N11_4Sra.moved_trace]; exact ⟨p, hp', rfl⟩

end IGBlueprint.Lib.N11_4Tgh
