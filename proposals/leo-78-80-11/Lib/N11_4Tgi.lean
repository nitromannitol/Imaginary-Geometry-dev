import IGBlueprint.Lib.N11_4TgiOut
import IGBlueprint.Lib.N11_4TgiTip
import IGBlueprint.Lib.N11_4TtpFin

/-! # Node 11.4, `TrimGateStmt`, L5: the tip and the goal are joined over `C`

`exit_at`: at one chord, from the order on the line (`Ordered`, the clause of `OrderStep`). The way out of `Hull.exit` is followed up to the first point on a flank or at the level
`top J`, where the arcs of the flanks end. In the second case the half circle at this level leads on to the bank. From there the line stays over `C` (`out_of`). -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Tgi
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg
  IGBlueprint.Lib.N11_4Rdn IGBlueprint.Lib.N11_4Tfa IGBlueprint.Lib.N11_4Tga IGBlueprint.Lib.N11_4Tgf

local notation "I" => unitInterval

/-- A component is closed in its set. -/
theorem comp_near {W U : Set Sph} (hU : IsComp W U) {p : Sph} (hp : p ∈ closure U) (hW : p ∈ W) : p ∈ U := by
  obtain ⟨z, hz, e⟩ := hU
  have h1 : IsPreconnected (insert p U) := by
    rw [e]
    exact isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _) (insert_subset (e ▸ hp) subset_closure)
  have h2 : z ∈ U := e ▸ mem_connectedComponentIn hz
  have h3 := h1.subset_connectedComponentIn (Or.inr h2) (insert_subset hW (e ▸ connectedComponentIn_subset _ _))
  exact e ▸ h3 (Or.inl rfl)

/-- The other end lies beyond all levels. -/
theorem other_far {J J' : Junction} (h : J.e ≠ J'.e) : J'.e.turn (pt 0) ∈ farC J := by
  have h1 : J.e.turn (J'.e.turn (pt 0)) = pole ∧ J'.e.turn (pt 0) ∈ closure half := by
    revert h
    cases J.e <;> cases J'.e <;> intro h
    · exact absurd rfl h
    · exact ⟨N33_1Fin.exchange_zero, (show exchange (pt 0) ∈ _ from N33_1Fin.exchange_zero ▸ N4_5.pole_mem_closure_half)⟩
    · exact ⟨N33_1Fin.exchange_zero, zero_mem_closure_half⟩
    · exact absurd rfl h
  refine ⟨h1.2, fun k => ?_⟩
  have k : low (-(-(14 * J.L))) (J.e.turn (J'.e.turn (pt 0))) := k
  rw [h1.1] at k
  exact k.elim (fun k => OnePoint.infty_ne_coe 0 k) fun k => k.1 rfl

variable {J₀ J₁ : Junction} {x : MidChord} {r₀ r₁ : Side → ℝ} {ρ : Side → Sph → ℝ} {N₀ : ℕ} {B₀ : ℝ}

/-- **L5 at one chord.** -/
theorem exit_at (E : MidChord.Ends J₀ J₁) (hm : (J₀.midK J₀.i).Nonempty) (ok : x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀) (hx : HalfFlanks x) {N C : Set Sph}
    (hk : Fits J₀ .redraw (x.key J₀ J₁ .redraw).2.1) (hN : Disjoint N C) (hC : IsClosed C) (far : farC J₀ ⊆ C)
    (tip : ∀ u ∈ closure half, x.d.f u = x.d.launch → u = pt 0) (simB : ∀ t, (arcB J₀ .redraw (x.key J₀ J₁ .redraw).2.1 t).Simple) (hO : Ordered J₀ x (x.key J₀ J₁ .redraw).2.1 N C)
    {q : Curve} (q0 : q.start = (crossA J₀ .redraw (x.key J₀ J₁ .redraw).2.1).finish) (qC : q.trace ⊆ half ∩ C) (q1 : q.finish ∉ J₀.e.near (top J₀))
    (qA : ∀ r ∈ Ioc (0 : ℝ) 1, q.run r ∉ (crossA J₀ .redraw (x.key J₀ J₁ .redraw).2.1).trace) (qN : Disjoint q.trace (backN J₀ .redraw))
    (qB : ∀ t, Disjoint q.trace (flankB J₀ (x.key J₀ J₁ .redraw).2.1 t).trace) :
    ∃ D : Set Sph, IsPreconnected D ∧ D ⊆ closure half ∧ (∀ p ∈ D, x.d.f p ∈ dilation (scl J₀ x) '' C) ∧ pt 0 ∈ D ∧ pole ∈ D := by
  have hJ := E.ok₀
  have hL := hJ.pos
  set k := (x.key J₀ J₁ .redraw).2.1 with hkd
  set δ : SphereMap := dilation (scl J₀ x) with hδ
  have dc : Continuous δ := N17_2Rev.continuous_dilation (Real.exp_pos _)
  have dh : ∀ p, δ p ∈ half ↔ p ∈ half := fun p => dilP_half (Real.exp_pos _) p
  have di : Function.Injective δ := N6_5.dilation_inj (Real.exp_pos _).ne'
  have ds : ∀ p, ∃ p', δ p' = p := fun p => ⟨_, N11_4Tgj.dil_neg _ p⟩
  set F : Set Sph := (⋃ t, (x.c t).trace) ∪ x.P.trace with hF
  have cl : ∀ c : Curve, IsClosed c.trace := fun c => (N4_1.isCompact_trace c).isClosed
  have cX : IsClosed (⋃ t, (x.c t).trace) := isClosed_iUnion_of_finite fun t => cl _
  -- the crossing is the end of the path
  have hA : ∀ p ∈ (crossA J₀ .redraw k).trace, δ p ∈ x.P.trace := fun p hp =>
    N11_4Tgg.cross_path hJ ok ((N11_4Tgg.cross_pic J₀ J₁ x).subset (mem_image_of_mem _ hp))
  have t1 : δ q.start = x.P.finish := by
    rw [q0, ← N11_4Tgg.cross_tip hJ ok]
    have : (crossA J₀ .redraw k).finish = dilation (Real.exp (J₀.e.sign * (J₀.box .redraw).off)) (x.cross J₀ .redraw).finish :=
      N62_6Fin.finish_map' (N11_4Tgj.dil_ct _).continuousOn
    rw [this]; exact N11_4Tgj.dil_box J₀ x _
  have tq : q.start ∈ q.trace := ⟨0, I0, rfl⟩
  have th : q.start ∈ half := (qC tq).1
  have tf : ∀ t, δ q.start ∉ (x.c t).trace := fun t => t1 ▸ tip_flank hJ hm ok hx t
  have tl : x.d.launch = δ q.start := ok.tip.trans t1.symm
  have hR : x.d.region ⊆ half \ F := by obtain ⟨z, -, e⟩ := ok.region; exact e ▸ connectedComponentIn_subset _ _
  have hl : x.d.launch ∉ x.d.region := fun h => (hR h).2 (Or.inr (ok.tip ▸ ⟨1, I1, rfl⟩))
  -- the way out up to its first point on a flank or at the level `top`
  set O : Set Sph := J₀.e.near (top J₀) ∩ δ ⁻¹' (⋃ t, (x.c t).trace)ᶜ with hOd
  have oO : IsOpen O := (N10_9Fin.isOpen_near _ _).inter (cX.isOpen_compl.preimage dc)
  have qc := N11_3Fin.run_cont q
  have s0 : q.run 0 ∈ O := by
    refine ⟨?_, fun h => ?_⟩
    · show q.start ∈ _
      rw [q0]; exact cross_top hJ ok ⟨1, I1, rfl⟩
    · obtain ⟨t, h⟩ := mem_iUnion.1 h; exact tf t h
  obtain ⟨T, hT, T1, T2, T3⟩ := N11_4Avt.first_exit zero_le_one qc oO s0 fun h => q1 h.1
  have hTI : Icc 0 T ⊆ I := Icc_subset_Icc_right hT.2
  have mq : ∀ r ∈ Icc 0 T, q.run r ∈ q.trace := fun r hr => ⟨r, hTI hr, rfl⟩
  have mP : ∀ r ∈ Ioc 0 T, δ (q.run r) ∉ x.P.trace := fun r hr h => by
    have hr' : r ∈ Icc 0 T := Ioc_subset_Icc_self hr
    rcases N11_4Tgg.path_in hJ ok (subset_closure (qC (mq r hr')).1) h with k1 | k1
    · exact disjoint_left.1 qN (mq r hr') k1
    · exact qA r ⟨hr.1, hr.2.trans hT.2⟩ k1
  have off : MapsTo (fun r => δ (q.run r)) (Ioo 0 T) (half \ F) := fun r hr =>
    ⟨(dh _).2 (qC (mq r (Ioo_subset_Icc_self hr))).1, fun h => h.elim (T2 r (Ioo_subset_Ico_self hr)).2 (mP r (Ioo_subset_Ioc_self hr))⟩
  have gc : ContinuousOn (fun r => δ (q.run r)) (Icc 0 T) := dc.comp_continuousOn (qc.mono hTI)
  -- it lies in the domain
  have reg : MapsTo (fun r => δ (q.run r)) (Ioo 0 T) x.d.region := by
    have cs : (crossA J₀ .redraw k).Simple := N6_5.simple_map_dilation (N11_4F.cross_crosses (κ := .redraw) hJ trivial ok).1 (Real.exp_pos _)
    have fl : ∀ u ∈ I, (1 : ℝ) - u ∈ I := fun u hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have c0 : δ ((crossA J₀ .redraw k).run (1 - 0)) = δ q.start := by rw [sub_zero, q0]; rfl
    have cN : IsClosed (δ '' backN J₀ .redraw) := ((isClosed_closure (s := _)).isCompact.image dc).isClosed
    refine tip_region (F := F) (O := (half \ δ '' backN J₀ .redraw) \ ⋃ t, (x.c t).trace) (c := fun u => δ ((crossA J₀ .redraw k).run (1 - u))) ok.region
      (dc.comp_continuousOn ((N11_3Fin.run_cont _).comp (by fun_prop) fl)) (fun u hu v hv h => by have := cs (fl u hu) (fl v hv) (di h); linarith) ?_
      ((N17_2Far.isOpen_half.sdiff cN).sdiff cX) (fun p hp => hp.1.1) ?_ ?_ ?_ hT.1 gc c0.symm off
    · rintro _ ⟨u, hu, rfl⟩; exact Or.inr (hA _ ⟨_, fl u hu, rfl⟩)
    · show δ ((crossA J₀ .redraw k).run (1 - 0)) ∈ _
      rw [c0]
      refine ⟨⟨(dh _).2 th, ?_⟩, fun h => ?_⟩
      · rintro ⟨p, hp, e⟩; exact disjoint_left.1 qN tq (di e ▸ hp)
      · obtain ⟨t, h⟩ := mem_iUnion.1 h; exact tf t h
    · rintro p ⟨⟨h1, h2⟩, h3⟩ h4
      obtain ⟨p, rfl⟩ := ds p
      rcases N11_4Tgg.path_in hJ ok (subset_closure ((dh _).1 h1)) (h4.resolve_left h3) with k1 | ⟨u, hu, rfl⟩
      · exact absurd ⟨p, k1, rfl⟩ h2
      · refine ⟨1 - u, fl u hu, ?_⟩
        show δ ((crossA J₀ .redraw k).run (1 - (1 - u))) = _
        rw [sub_sub_cancel]
    · show δ ((crossA J₀ .redraw k).run (1 - 0)) ∈ _
      rw [c0, ← tl]
      exact ((N11_4Tff.chart_cont ok.good _ zero_mem_closure_half).mono subset_closure).mem_closure_image zero_mem_closure_half
  -- the set over which we stay
  have cC : IsClosed (δ '' C) := (hC.isCompact.image dc).isClosed
  have qCT : MapsTo (fun r => δ (q.run r)) (Icc 0 T) (δ '' C) := fun r hr => mem_image_of_mem _ (qC (mq r hr)).2
  have hg : x.d.f pole ∈ δ '' C := by
    rw [show x.d.f pole = J₁.e.turn (pt 0) from ok.goal]
    exact ⟨_, far (other_far E.other), N11_4Tgg.dil_turn _ _⟩
  have hTT : T ∈ Icc 0 T := ⟨hT.1.le, le_rfl⟩
  by_cases hfl : δ (q.run T) ∈ ⋃ t, (x.c t).trace
  · -- the way comes to a flank
    have W := way_one ok.good cC tip hl hT.1 gc tl.symm reg qCT fun h => (hR h).2 (Or.inl hfl)
    refine W.exit hg (out_of hO hN (qC (mq T hTT)).2 (qA T hT) fun t r hr e => ?_)
    exact absurd (tail_sub _ _ (tail_sub _ _ ⟨r, hr, e⟩)) (disjoint_left.1 (qB t) (mq T hTT))
  · -- the way comes to the level `top`
    have hn : q.run T ∉ J₀.e.near (top J₀) := fun h => T1 ⟨h, hfl⟩
    have hlv : q.run T ∈ extendedLevel J₀.e (top J₀) := by
      refine level_of_exit hL hn (closure_mono ?_ T3)
      rintro _ ⟨r, hr, rfl⟩; exact (T2 r hr).1
    have hT1 : δ (q.run T) ∈ x.d.region := by
      refine comp_near ok.region ?_ ⟨(dh _).2 (qC (mq T hTT)).1, fun h => h.elim hfl (mP T ⟨hT.1, le_rfl⟩)⟩
      refine closure_mono reg.image_subset (((gc T hTT).mono Ioo_subset_Icc_self).mem_closure_image ?_)
      rw [closure_Ioo hT.1.ne]; exact hTT
    obtain ⟨θ, hθ, eθ⟩ := arcAt_onto (qC (mq T hTT)).1 hlv
    have aC : ∀ θ ∈ Icc 0 Real.pi, arcAt J₀.e (top J₀) θ ∈ C := fun θ h => far ⟨arcAt_cl h, arcAt_far (top_le hJ) θ⟩
    obtain ⟨e, he, -, D, W⟩ := way_two ok.good cC tip hl hT.1 gc tl.symm reg qCT hT1 (β := fun θ => δ (arcAt J₀.e (top J₀) θ)) hθ.2
      (dc.comp arcAt_cont).continuousOn (congrArg δ eθ) (fun h => arcAt_pi ((dh _).1 (hR h).1)) fun θ' h => mem_image_of_mem _ (aC θ' ⟨hθ.1.trans h.1, h.2⟩)
    have ht : arcAt J₀.e (top J₀) e ∉ J₀.e.near (top J₀) := arcAt_far le_rfl e
    refine W.exit hg (out_of hO hN (aC e ⟨hθ.1.trans he.1, he.2⟩) (fun h => ht (cross_top hJ ok h)) fun t r hr e' => ?_)
    exact simB t hr I1 (flank_end hJ hk t hr (e' ▸ ht))

/-- The clause `exit` of `Hull` with the end of the way at the level where the arcs of the flanks end (TEXT CHANGE in F114L5.md): `max a b * L - 20 L` in place of `-19 L`. -/
def ExitTop (J : Junction) (κ : Shape) (k : Key) (C : Set Sph) : Prop :=
  ∃ q : Curve, q.start = (crossA J κ k).finish ∧ q.trace ⊆ half ∩ C ∧ q.finish ∉ J.e.near (((max J.a J.b : ℕ) : ℝ) * J.L - 20 * J.L) ∧
    (∀ r ∈ Ioc (0 : ℝ) 1, q.run r ∉ (crossA J κ k).trace) ∧ Disjoint q.trace (backN J κ) ∧ ∀ t, Disjoint q.trace (flankB J k t).trace

/-- **L5 from L4**, over the corrected clause `exit`. -/
theorem exit_top (h4 : OrderStep .redraw) : MidSetupAt .redraw fun J₀ J₁ r₀ r₁ ρ N₀ B₀ => J₀.LabelRoom .redraw →
    ∀ (x : MidChord), x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀ → HalfFlanks x → Fits J₀ .redraw (x.key J₀ J₁ .redraw).2.1 →
    ∀ (N C : Set Sph) (KA : Set Curve) (KB : Side → Set Curve), N11_4Sqg.Pair N C → Hull J₀ .redraw (x.key J₀ J₁ .redraw).2.1 N C KA KB →
      ExitTop J₀ .redraw (x.key J₀ J₁ .redraw).2.1 C →
      ∃ D : Set Sph, IsPreconnected D ∧ D ⊆ closure half ∧ (∀ p ∈ D, x.d.f p ∈ dilation (scl J₀ x) '' C) ∧ pt 0 ∈ D ∧ pole ∈ D := by
  intro J₀ J₁ E a₀ a₁ r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀ hL x ok hx hk N C KA KB P H ⟨q, q1, q2, q3, q4, q5, q6⟩
  obtain ⟨c, hc, -⟩ := hL.1
  exact exit_at E ⟨c, hc⟩ ok hx hk P.disj P.cClosed H.far (N11_4Ttp.trimTip .redraw J₀ J₁ E a₀ a₁ r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀ x ok hx) (fun t => (H.isB t).simple)
    (h4 J₀ J₁ E a₀ a₁ r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀ hL x ok hx hk N C KA KB P H) q1 q2 q3 q4 q5 q6

/-- **`ExitStep .redraw`**, in its exact words. When the clause `exit` of `Hull` has the new number, `hT` is `fun _ _ _ _ _ _ H => H.exit`. -/
theorem exitStep_of (h4 : OrderStep .redraw)
    (hT : ∀ (J : Junction) (k : Key) (N C : Set Sph) (KA : Set Curve) (KB : Side → Set Curve), Hull J .redraw k N C KA KB → ExitTop J .redraw k C) : ExitStep .redraw :=
  fun J₀ J₁ E a₀ a₁ r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀ hL x ok hx hk N C KA KB P H =>
    exit_top h4 J₀ J₁ E a₀ a₁ r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀ hL x ok hx hk N C KA KB P H (hT _ _ _ _ _ _ H)

end IGBlueprint.Lib.N11_4Tgi
