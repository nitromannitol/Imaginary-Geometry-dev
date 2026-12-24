import IGBlueprint.Lib.N11_4TgnSet
import IGBlueprint.Lib.N11_4TgnVis
import IGBlueprint.Lib.N11_4TgdFin
import IGBlueprint.Lib.N11_4Tgj

/-! # Node 11.4, the banks of the alternative chord: each side sees its own flank late

`late_seen`: on each side the chord sees a point of its trimmed flank in the window of the other end. Otherwise (`N11_4Tgd.Ch.link`, for the outside of the window and the closed level `8 L`) a
gate would have a foot in that level, but the gates stay away from the window. `seeStep : TrimSeeStep .redraw` carries this point over to the alternative chord (`carry`). -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Tgn
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Tfr
open IGBlueprint.Lib.N11_4Tgd (Ch Up Wp Cr Tr cr_closed cr_conn cr_hull trim_end path_split tr_iff ch_of alt_off mem_ray rp0)
open IGBlueprint.Lib.N11_4Tfa (lev cap dn cap_lev lev_cap lev_mono deep_le le_deep arcQ_disj)

variable {J₀ J₁ : Junction} {x : MidChord} {r₀ r₁ : Side → ℝ} {ρ : Side → Sph → ℝ} {N₀ : ℕ} {B₀ : ℝ}

/-- The trimmed flanks do not meet in the window of the other end. -/
theorem flanks_apart (E : MidChord.Ends J₀ J₁) (ok : x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀) (hx : HalfFlanks x) {t t' : Side} (h : t ≠ t') {p : Sph}
    (h1 : p ∈ ((trim J₀ J₁ .redraw x).2.1 t).trace) (h2 : p ∈ ((trim J₀ J₁ .redraw x).2.1 t').trace) : p ∉ N11_4Tgm.win J₁ x.D₁ 10 := by
  intro k
  have hL := E.ok₁.pos
  have k' : dn J₁ x.D₁ p ∈ lev J₁ 15 := lev_mono hL (by norm_num) (N11_4Tgm.mem_win.1 k)
  have key : ∀ t, p ∈ ((trim J₀ J₁ .redraw x).2.1 t).trace → dn J₁ x.D₁ p ∈ N11_4Tfa.arcQ J₁ t := fun t ht => by
    obtain ⟨s, α, β, r, τ, σ, T⟩ := N11_4Tgm.exists_times E ok hx t
    rw [(T.trimmed E hx).1] at ht
    obtain ⟨u, hu, rfl⟩ := ht
    rw [← T.flk₁ E] at k' ⊢
    exact T.low₁.arc _ ⟨by linarith [hu.2], by linarith [hu.1, T.s0]⟩ k'
  exact disjoint_left.1 (arcQ_disj E.ok₁ h) (key t h1) (key t' h2)

/-- **Each side sees its trimmed flank in the window of the other end.** -/
theorem late_seen (E : MidChord.Ends J₀ J₁) (ok : x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀) (hx : HalfFlanks x) {P g : Fin 2 → ℂ → Sph}
    (c₀ : Ch x.d.f x.d.region P g (hull J₁ .redraw x.D₁) (Cr J₀ x) (J₁.e.turn (pt 0)))
    (away : ∀ i, Disjoint (P i '' withRails) (window J₁ x.D₁)) (off : ∀ s, Disjoint (Tr J₀ J₁ x s) x.d.region)
    (see : ∀ s : Side, ∀ r : ℝ, 0 < r → x.d.f (realPt (s.sign * r)) ∈ closure (Up x.d.region P (hull J₁ .redraw x.D₁)) →
      x.d.f (realPt (s.sign * r)) ∈ Cr J₀ x ∪ Tr J₀ J₁ x s ∪ hull J₁ .redraw x.D₁) (s : Side) :
    ∃ r > 0, (∀ᶠ z in 𝓝[half] (realPt (s.sign * r)), x.d.f z ∈ Up x.d.region P (hull J₁ .redraw x.D₁)) ∧
      x.d.f (realPt (s.sign * r)) ∈ Tr J₀ J₁ x s ∧ x.d.f (realPt (s.sign * r)) ∈ N11_4Tgm.win J₁ x.D₁ 10 ∧
      x.d.f (realPt (s.sign * r)) ∉ hull J₁ .redraw x.D₁ := by
  set H := hull J₁ .redraw x.D₁ with hH
  set V := x.d.region
  have hL := E.ok₁.pos
  have d1 := deep_le E.ok₁ x.D₁
  have d0 := le_deep E.ok₁ x.D₁
  have H6 : H ⊆ N11_4Tgm.win J₁ x.D₁ 6 := (N11_4Tgj.hull_near E.ok₁ x.D₁).trans (N11_4Rdn.near_mono (by linarith))
  have w9 : N11_4Tgm.win J₁ x.D₁ 9 ⊆ window J₁ x.D₁ := N11_4Rdn.near_mono (by linarith)
  have crw : Disjoint (Cr J₀ x) (N11_4Tgm.win J₁ x.D₁ 10) := disjoint_left.2 fun q hq k =>
    N11_4Tff.path_off (κ := .redraw) E trivial ok ((path_split E.ok₀ ok).2.1 hq) (subset_closure (N11_4Tgd.cr_box E.ok₀ ok hq).2.1) (N11_4Rdn.near_mono (by linarith) k)
  set K : Set Sph := {p | dn J₁ x.D₁ p ∈ cap J₁ 8} with hK
  have K9 : K ⊆ N11_4Tgm.win J₁ x.D₁ 9 := fun p hp => N11_4Tgm.mem_win.2 (cap_lev hL (by norm_num) hp)
  have clK : IsClosed K := (N11_4Tfa.cap_closed J₁ 8).preimage (N17_2Rev.continuous_dilation (Real.exp_pos _))
  -- a visible point in the band
  obtain ⟨r, r0, vr, wr, kr, hr⟩ : ∃ r : ℝ, 0 < r ∧ x.d.f (realPt (s.sign * r)) ∈ closure (Up V P H) ∧ x.d.f (realPt (s.sign * r)) ∈ N11_4Tgm.win J₁ x.D₁ 10 ∧
      x.d.f (realPt (s.sign * r)) ∉ K ∧ x.d.f (realPt (s.sign * r)) ∉ H := by
    by_contra k
    have c' : Ch x.d.f V P g H (N11_4Tgm.win J₁ x.D₁ 10)ᶜ (J₁.e.turn (pt 0)) := { c₀ with tip := fun h => disjoint_left.1 crw c₀.tip h }
    obtain ⟨i, -, -, w, hw, -, -, -, hw'⟩ := c'.link (T := K) (s := s) (N11_4Tgm.win_open _ _ _).isClosed_compl clK
      (disjoint_left.2 fun p h1 h2 => h1 (N11_4Tgm.win_mono hL (by norm_num) (H6 h2))) (disjoint_left.2 fun p h1 h2 => h1 (N11_4Tgm.win_mono hL (by norm_num) (K9 h2)))
      fun r r0 vr => by
        by_contra m
        simp only [mem_union, not_or, mem_compl_iff, not_not] at m
        exact k ⟨r, r0, vr, m.1.1, m.1.2, m.2⟩
    exact disjoint_left.1 (away i) ⟨w, trans_sub hw.1, rfl⟩ (w9 (K9 hw'))
  have on : ∀ s' (r' : ℝ), 0 < r' → x.d.f (realPt (s'.sign * r')) ∈ closure (Up V P H) → x.d.f (realPt (s'.sign * r')) ∈ N11_4Tgm.win J₁ x.D₁ 10 →
      x.d.f (realPt (s'.sign * r')) ∉ H → x.d.f (realPt (s'.sign * r')) ∈ Tr J₀ J₁ x s' := fun s' r' h0 h1 h2 h3 =>
    ((see s' r' h0 h1).resolve_right h3).resolve_left fun h => disjoint_left.1 crw h h2
  have pT := on s r r0 vr wr hr
  -- its lift
  obtain ⟨y, hy, ey⟩ := lift_vis c₀ vr (disjoint_left.1 (off s) pT) fun h => trim_end E ok hx _ (h ▸ pT)
  have y0 : y ≠ 0 := by
    rintro rfl
    rw [rp0] at ey
    exact disjoint_left.1 crw c₀.tip (ey ▸ wr)
  obtain ⟨s', r', r'0, rfl⟩ := N11_4Tgd.side_of y0
  have pT' := on s' r' r'0 (ey ▸ vr) (ey ▸ wr) (ey ▸ hr)
  have es : s' = s := by
    by_contra k
    refine flanks_apart E ok hx (t := departSide J₀.e s') (t' := departSide J₀.e s) (fun h => k ?_) (ey ▸ pT') pT wr
    unfold departSide at h
    revert h; cases J₀.e <;> cases s <;> cases s' <;> simp [Side.opp]
  subst es
  refine ⟨r', r'0, c₀.vis hy (fun j => ?_) (ey ▸ hr), pT', ey ▸ wr, ey ▸ hr⟩
  rintro ⟨w, hw, e⟩
  have h1 : P j w = x.d.f (realPt (s'.sign * r)) := by rw [← c₀.eq j w (trans_sub hw), e, ey]
  refine disjoint_left.1 (away j) ⟨w, trans_sub hw, rfl⟩ (h1 ▸ N11_4Rdn.near_mono ?_ wr)
  linarith

/-- What is late near the other end. -/
theorem late_mem (E : MidChord.Ends J₀ J₁) (ok : x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀) (hx : HalfFlanks x) {s : Side} {p : Sph} (h : p ∈ Tr J₀ J₁ x s)
    (hw : p ∈ N11_4Tgm.win J₁ x.D₁ 10) : p ∈ lateSet J₀ x.D₀ (x.c (departSide J₀.e s)) ((trim J₀ J₁ .redraw x).2.1 (departSide J₀.e s)) := by
  refine ⟨h, fun k => ?_⟩
  obtain ⟨s, α, β, r, τ, σ, T⟩ := N11_4Tgm.exists_times E ok hx (departSide J₀.e s)
  rw [N11_4Tgm.low_piece T.low₀] at k
  obtain ⟨u, hu, rfl⟩ := k
  exact disjoint_left.1 (N11_4Tgm.win_disj E ok (a := 11) (b := 10) (by norm_num)) (N11_4Tgm.mem_win.2 (T.low₀.to_α hu)) hw

/-- **Each side sees its own flank late.** -/
theorem seeStep : TrimSeeStep .redraw := by
  intro J₀ J₁ E hκ₀ hκ₁ r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀ N B phys W x₀ R Φ setup x ok hx hw hreg s
  set a := farAlt J₀ J₁ .redraw ρ r₀ r₁ N Φ (trim J₀ J₁ .redraw x) with ha
  have gate := setup.gates x ok hx
  have hn := setup.normal x ok hx
  obtain ⟨ga, ra⟩ := farAlt_good (J₀ := J₀) (J₁ := J₁) (κ := .redraw) (ρ := ρ) (q₀ := r₀) (r₁ := r₁) (N := N) (Φ := Φ) (x₀ := x₀) (R := R (trim J₀ J₁ .redraw x))
    hn (isRegion_dilation (Real.exp_pos _) hn.1.1.2.1) hw.ready
  have hsg := farAlt_start_goal (J₀ := J₀) (J₁ := J₁) (κ := .redraw) (ρ := ρ) (q₀ := r₀) (r₁ := r₁) (N := N) (Φ := Φ) (x₀ := x₀)
    (R := R (trim J₀ J₁ .redraw x)) ok hn
  obtain ⟨G, pic, -, -, -, hG⟩ := N11_4Tfa.farGateStepW_redraw J₀ J₁ E hκ₀ hκ₁ r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀
  have late := (hG x ok hx).2.late
  obtain ⟨-, crP, -, tipC⟩ := path_split E.ok₀ ok
  have offH : ∀ i, Disjoint (phys (x.key J₀ J₁ .redraw) i '' withRails) (hull J₁ .redraw x.D₁) := fun i => (gate.offHull i).mono_right subset_union_right
  -- the two charts, as in `N11_4Tgd.trimAltRead_redraw`
  have u₀ : ∀ w ∈ closure half, x.d.f w = x.d.f (pt 0) → w = pt 0 := fun w hw e =>
    N11_4Ttp.trimTip_redraw J₀ J₁ E hκ₀ hκ₁ r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀ x ok hx w hw e
  have u₁ : ∀ w ∈ closure half, a.f w = a.f (pt 0) → w = pt 0 := fun u hu h => by
    have h : dilation (Real.exp (-midS J₁ .redraw (trim J₀ J₁ .redraw x))) (Φ (trim J₀ J₁ .redraw x) u) =
        dilation (Real.exp (-midS J₁ .redraw (trim J₀ J₁ .redraw x))) (Φ (trim J₀ J₁ .redraw x) (pt 0)) := h
    have h'' := congrArg (dilation (Real.exp (midS J₁ .redraw (trim J₀ J₁ .redraw x)))) h
    have one : ∀ p : Sph, dilation 1 p = p := fun p => by
      induction p using OnePoint.rec with
      | infty => rfl
      | coe v => show ((((1 : ℝ) : ℂ) * v : ℂ) : Sph) = (v : Sph); rw [Complex.ofReal_one, one_mul]
    rw [dilation_dilation, dilation_dilation, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one, one, hn.2.1] at h''
    exact fibre_unique_of_local hn.1 (trimU_subset J₀ J₁ .redraw x₀ _ _) (setup.done x ok hx).geom.tip hu zero_mem_closure_half h'' hn.2.1
  have tip₀ : x.d.f (pt 0) ∈ Cr J₀ x := by rw [show x.d.f (pt 0) = x.P.finish from ok.tip]; exact tipC
  have tips : x.d.f (pt 0) = a.f (pt 0) := hsg.1.symm
  have cH := N11_4Tff.hull_closed E.ok₁ .redraw x.D₁
  have eH := N11_4Tff.end_hull J₁ .redraw x.D₁
  obtain ⟨g₀, c₀⟩ := ch_of (C := Cr J₀ x) ok.good gate.clear gate.disj cH offH gate.sides ok.goal eH gate.far₀ gate.near₀ tip₀ u₀
  have same : Up a.region (phys (x.key J₀ J₁ .redraw)) (hull J₁ .redraw x.D₁) = Up x.d.region (phys (x.key J₀ J₁ .redraw)) (hull J₁ .redraw x.D₁) := hreg.same
  obtain ⟨g₁, c₁⟩ := ch_of (d := a) (C := Cr J₀ x) ga hreg.clearAlt gate.disj cH offH hreg.sidesAlt hsg.2 eH hreg.far₁ (same.symm ▸ hreg.near₁) (tips ▸ tip₀) u₁
  have regS : x.d.region ⊆ half \ ((⋃ t, (x.c t).trace) ∪ x.P.trace) := by
    obtain ⟨z, -, e⟩ := ok.region; rw [e]; exact connectedComponentIn_subset _ _
  have off₀ : ∀ s, Disjoint (Cr J₀ x ∪ Tr J₀ J₁ x s) x.d.region := fun s => disjoint_left.2 fun q hq k =>
    (regS k).2 (hq.elim (fun h => Or.inr (crP h)) fun h => Or.inl (mem_iUnion.2 ⟨_, trim_flank_sub J₀ J₁ .redraw x _ h⟩))
  have off₁ : ∀ s, Disjoint (Cr J₀ x ∪ Tr J₀ J₁ x s) a.region := fun s => disjoint_left.2 fun q hq k =>
    alt_off (ra ▸ k) (hq.imp id fun h => mem_iUnion.2 ⟨s, h⟩)
  have CH : Disjoint (Cr J₀ x) (hull J₁ .redraw x.D₁) := disjoint_left.2 fun q hq => cr_hull E ok hq
  have see : ∀ s : Side, ∀ r : ℝ, 0 < r → x.d.f (realPt (s.sign * r)) ∈ closure (Up x.d.region (phys (x.key J₀ J₁ .redraw)) (hull J₁ .redraw x.D₁)) →
      x.d.f (realPt (s.sign * r)) ∈ Cr J₀ x ∪ Tr J₀ J₁ x s ∪ hull J₁ .redraw x.D₁ := fun s r hr hcl => by
    rcases ok.banks s ⟨_, ⟨_, mem_ray hr, rfl⟩, rfl⟩ with h | h
    · exact (gate.short₀ _ ⟨closure_mono Ch.up_wp hcl, h⟩).elim (fun k => Or.inl (Or.inr k)) fun k => Or.inr (late _ k)
    · exact Or.inl (Or.inl (gate.pathOnly ⟨hcl, h⟩))
  -- the point
  obtain ⟨r, r0, hg, pT, pw, -⟩ := late_seen E ok hx c₀ gate.away (fun s => (off₀ s).mono_left subset_union_right) see s
  obtain ⟨Q, Qc, Qp, sQ, Q₀, Q₁, eQ⟩ := joined (V₁ := a.region) c₀ cr_closed cr_conn (N4_1.isCompact_trace _).isClosed
    (isPreconnected_Icc.image _ (N1_2.continuousOn_run _)) CH (trim_end E ok hx _) (off₀ s) (off₁ s) (see s)
  have hre : ∀ᶠ r : ℝ in 𝓝 0, x.d.f (realPt r) ∉ a.region := by
    refine (germ_near c₀ (y := 0) (by rw [rp0]; exact c₀.near) (by rw [rp0]; exact disjoint_left.1 CH tip₀)).mono fun r k k' => ?_
    by_cases h : r = 0
    · subst h; rw [rp0] at k'; exact disjoint_left.1 (off₁ s) (Or.inl tip₀) k'
    · obtain ⟨s', r', h', rfl⟩ := N11_4Tgd.side_of h
      exact disjoint_left.1 (off₁ s') ((see s' r' h' k.1).resolve_right k.2) k'
  obtain ⟨b, b0, eb⟩ := carry c₀ c₁ same tips Qc Qp (sQ (Or.inl tip₀)) Q₀ Q₁ eQ hre r0 hg (sQ (Or.inr pT)) (disjoint_left.1 (off₁ s) (Or.inr pT))
  exact ⟨b, b0, by rw [eb]; exact late_mem E ok hx pT pw⟩

/-- **What the alternative chord sees on each side.** -/
theorem trimBankStep : N11_4Tgb.TrimBankStep .redraw := trimBankStep_of_parts setsStep seeStep

end IGBlueprint.Lib.N11_4Tgn
