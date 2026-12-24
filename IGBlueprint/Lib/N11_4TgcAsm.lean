import IGBlueprint.Lib.N11_4TgcStp
import IGBlueprint.Lib.N11_4TgcAlt
import IGBlueprint.Lib.N11_4TgcMat
import IGBlueprint.Lib.N11_4TffLev
import IGBlueprint.Lib.N11_4TgcTwo
import IGBlueprint.Lib.N11_4TgcHng
import IGBlueprint.Lib.N11_4TgmTwo
import IGBlueprint.Lib.N11_4Tgl
import IGBlueprint.Lib.N11_4TgnSee

/-! # The locality clause `TrimAltAgreeStep .redraw` (node 11.4) from `TrimBankStep .redraw`

In the window of the key the two alternative chords lie in a common lane (`lane_both`); outside it each of them is the same as its chord (`mid_same`), and the chords agree in `Z`. -/

set_option autoImplicit false
open MeasureTheory Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Tgc
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Tgb

variable {J₀ J₁ : Junction} {r₀ r₁ : Side → ℝ} {ρ : Side → Sph → ℝ} {N₀ : ℕ} {B₀ : ℝ} {x y : MidChord}

/-- **The path before the tip lies in the window of the first end.** -/
theorem path_win (E : MidChord.Ends J₀ J₁) (hκ : J₀.allows .redraw) (ok : x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀) {q : Sph} (hq : q ∈ x.P.trace)
    (hh : q ∈ closure half) : q ∈ J₀.e.near (J₀.deep x.D₀ - 6 * J₀.L) := by
  have hd : Continuous (dilation (Real.exp (-(J₀.e.sign * x.height₀ J₀ .redraw)))) := N17_2Rev.continuous_dilation (Real.exp_pos _)
  have h1 : dilation (Real.exp (-(J₀.e.sign * x.height₀ J₀ .redraw))) q ∈ (x.past J₀ .redraw).trace := by
    show _ ∈ (x.P.map (dilation (Real.exp (-(J₀.e.sign * x.height₀ J₀ .redraw))))).trace
    rw [N30_2Trace.trace_map _ hd]
    exact ⟨q, hq, rfl⟩
  have h2 := N11_4Tff.front_level E.ok₀ hκ ok.front h1 (N11_4Tff.dil_cl (Real.exp_pos _) hh)
  rw [N11_4F.near_dil] at h2
  refine N11_4Rdn.near_mono ?_ h2
  have h3 := N11_4Tfa.deep_le E.ok₀ x.D₀
  have h4 : x.D₀ ≤ x.height₀ J₀ .redraw := by
    show x.D₀ ≤ x.D₀ + _
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) J₀.a) E.ok₀.pos.le
    exact le_add_of_nonneg_right this
  have := E.ok₀.pos
  linarith

/-- The levels `5L` and the path: off this set a chord sees its trimmed flanks only. -/
def nearSet (J₀ J₁ : Junction) (x : MidChord) : Set Sph :=
  closure (J₀.e.near (J₀.deep x.D₀ - 5 * J₀.L)) ∪ closure (J₁.e.near (J₁.deep x.D₁ - 5 * J₁.L)) ∪ x.P.trace ∩ closure half

theorem nearSet_closed (J₀ J₁ : Junction) (x : MidChord) : IsClosed (nearSet J₀ J₁ x) :=
  (isClosed_closure.union isClosed_closure).union ((isClosed_trace _).inter isClosed_closure)

theorem nearSet_sub (E : MidChord.Ends J₀ J₁) (hκ : J₀.allows .redraw) (ok : x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀) : nearSet J₀ J₁ x ⊆ keyWin J₀ J₁ x := by
  have h0 := E.ok₀.pos
  have h1 := E.ok₁.pos
  rintro p ((h | h) | h)
  · exact Or.inl (N11_4Rfl.closure_near_sub (by linarith) h)
  · exact Or.inr (N11_4Rfl.closure_near_sub (by linarith) h)
  · exact Or.inl (path_win E hκ ok h.1 h.2)

theorem image_cl {d : ChordData} (hd : d.good) {u : Sph} (hu : u ∈ closure half) : d.f u ∈ closure half :=
  closure_mono (show d.f '' half ⊆ half from hd.2.2) (((hd.2.1.2 _ hu).mono subset_closure).mem_closure_image hu)

/-- **What the alternative chord sees off the ends is a trimmed flank.** -/
theorem sees_trim (E : MidChord.Ends J₀ J₁) (ok : x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀) (hx : HalfFlanks x) {a : ChordData} (ha : a.good) {C : Set Sph} (hC : IsClosed C)
    (m : a.region \ C = x.d.region \ C) (l : a.launch = x.d.launch) (g : a.goal = x.d.goal) {u : Sph} (hu : u ∈ closure half \ half) (h0 : a.f u ≠ a.launch) (h1 : a.f u ≠ a.goal)
    (hz : a.f u ∉ C) (hn : a.f u ∉ nearSet J₀ J₁ x) : a.f u ∈ ⋃ t, ((trim J₀ J₁ .redraw x).2.1 t).trace := by
  obtain ⟨v, hv, e, -⟩ := partner (O := Cᶜ) ha ok.good hC.isOpen_compl (by rw [← sdiff_eq, ← sdiff_eq]; exact m) hu hz
  obtain ⟨s, z, hs, rfl⟩ := on_side (a := x.d) hv (by rw [e, ← l]; exact h0) (by rw [e, ← g]; exact h1)
  have hb : a.f u ∈ (x.c (departSide J₀.e s)).trace ∪ x.P.trace := ok.banks s ⟨realPt z, ⟨z, hs, rfl⟩, e⟩
  rcases hb with hb | hb
  · exact mem_iUnion.2 ⟨_, trim_out E ok hx _ hb (fun k => hn (Or.inl (Or.inl (subset_closure k)))) fun k => hn (Or.inl (Or.inr (subset_closure k)))⟩
  · exact absurd (Or.inr ⟨hb, e ▸ image_cl ok.good hv.1⟩) hn

/-- The window of the key is the window `6L` of the strips. -/
theorem key_win (J₀ J₁ : Junction) (x : MidChord) : N11_4Tgm.win J₀ x.D₀ 6 ∪ N11_4Tgm.win J₁ x.D₁ 6 = keyWin J₀ J₁ x := by
  unfold N11_4Tgm.win keyWin
  rw [neg_add_eq_sub, neg_add_eq_sub]

/-- What the two alternative chords and the two chords have to do with each other. -/
structure Both (a a' d d' : ChordData) (e₀ e₁ : End) (h₀ h₁ : ℝ) (K₀ : Set Sph) (K₁ : Side → Set Sph) (p q : Side → ℝ → Sph) (W : Set Sph) : Prop where
  lane : N11_4Tgb.Lane a a' e₀ e₁ h₀ h₁ K₀ K₁ p q
  room : LaneRoom a e₀ e₁ h₀ h₁ K₀ K₁ p q
  win : e₀.near h₀ ∪ e₁.near h₁ = W
  mid : ∃ C, IsClosed C ∧ C ⊆ W ∧ Mid a d C K₀
  mid' : ∃ C, IsClosed C ∧ C ⊆ W ∧ Mid a' d' C K₀

/-- **The common lane of two alternative chords, and each with its chord.** -/
theorem lane_both (E : MidChord.Ends J₀ J₁) (hfar : J₀.FarArc .redraw) {phys : (ℝ × ℝ) × Key × Key → Fin 2 → ℂ → Sph} {W : (ℝ × ℝ) × Key → Fin 2 → ℂ → Sph}
    {x₀ : MidChord} {R : MidRec → Curve} {Φ : MidRec → SphereMap} {N : ℕ} {B : ℝ} (S : NearSetup J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀ phys W x₀ R Φ)
    (all : ∀ x : MidChord, x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀ → HalfFlanks x →
      TrimWordAt J₀ J₁ .redraw ρ r₀ r₁ N B Φ (trim J₀ J₁ .redraw x) ∧
      TrimRegionAt J₀ J₁ .redraw phys (farAlt J₀ J₁ .redraw ρ r₀ r₁ N Φ (trim J₀ J₁ .redraw x)) x ∧
      BanksAt J₀ J₁ .redraw x₀ (R (trim J₀ J₁ .redraw x)) (farAlt J₀ J₁ .redraw ρ r₀ r₁ N Φ (trim J₀ J₁ .redraw x)) x)
    (ox : x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀) (oy : y.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀) (hx : HalfFlanks x) (hy : HalfFlanks y)
    (e : x.key J₀ J₁ .redraw = y.key J₀ J₁ .redraw) :
    ∃ (h₀ h₁ : ℝ) (K₀ : Set Sph) (K₁ : Side → Set Sph) (p q : Side → ℝ → Sph),
      Both (farAlt J₀ J₁ .redraw ρ r₀ r₁ N Φ (trim J₀ J₁ .redraw x)) (farAlt J₀ J₁ .redraw ρ r₀ r₁ N Φ (trim J₀ J₁ .redraw y)) x.d y.d J₀.e J₁.e h₀ h₁ K₀ K₁ p q (keyWin J₀ J₁ x) := by
  have hκ : J₀.allows .redraw := trivial
  choose s α β r τ σ T using fun t => N11_4Tgm.exists_times E ox hx t
  choose s' α' β' r' τ' σ' T' using fun t => N11_4Tgm.exists_times E oy hy t
  have Sx := N11_4Tgm.strip_of E S ox hx (all x ox hx).1 (all x ox hx).2.2 T
  have Sy := N11_4Tgm.strip_of E S oy hy (all y oy hy).1 (all y oy hy).2.2 T'
  have mx := N11_4Tgm.base_mem S ox hx (all x ox hx).1
  have my := N11_4Tgm.base_mem S oy hy (all y oy hy).1
  have lx := (farAlt_start_goal (ρ := ρ) (q₀ := r₀) (r₁ := r₁) (N := N) ox (S.normal x ox hx)).1
  have ly := (farAlt_start_goal (ρ := ρ) (q₀ := r₀) (r₁ := r₁) (N := N) oy (S.normal y oy hy)).1
  have pw : ∀ {z : MidChord}, z.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀ → z.P.trace ∩ closure half ⊆ N11_4Tgm.win J₀ z.D₀ 6 := fun oz q hq => by
    unfold N11_4Tgm.win
    rw [neg_add_eq_sub]; exact path_win E hκ oz hq.1 hq.2
  obtain ⟨C, hC, sC, m, ms⟩ := mid_same E hfar S.base S.simple ox hx T (S.done x ox hx) (S.gates x ox hx) (all x ox hx).2.1 Sx lx (pw ox)
  obtain ⟨C', hC', sC', m', ms'⟩ := mid_same E hfar S.base S.simple oy hy T' (S.done y oy hy) (S.gates y oy hy) (all y oy hy).2.1 Sy ly (pw oy)
  have hung := hung_low₀ E S.base S.simple hx T (S.done x ox hx).fit
  have d0 : x.D₀ = y.D₀ := congrArg (fun k => k.1.1) e
  have d1 : x.D₁ = y.D₁ := congrArg (fun k => k.1.2) e
  have hc : x.cross J₀ .redraw = y.cross J₀ .redraw := congrArg (fun k => k.2.1.2) e
  have hh : x.height₀ J₀ .redraw = y.height₀ J₀ .redraw := by unfold MidChord.height₀; rw [d0]
  have sm := (N11_4Tgm.same_of E hx hy e T T').1
  have el : N11_4Tgm.low₀ (N11_4Tgm.base₀ J₀ J₁ x₀ (R (trim J₀ J₁ .redraw y)) y) (N11_4Tgm.flk J₀ y) s' α' =
      N11_4Tgm.low₀ (N11_4Tgm.base₀ J₀ J₁ x₀ (R (trim J₀ J₁ .redraw x)) x) (N11_4Tgm.flk J₀ x) s α := by
    rw [← S.key x y ox oy hx hy e, ← N11_4Tgm.base₀_eq E hx hy e T T']
    unfold N11_4Tgm.low₀
    rw [iUnion_congr sm.low, iUnion_congr sm.cut]
  rw [el] at ms'
  rw [← d0, ← d1] at sC'
  rw [← S.key x y ox oy hx hy e, ← N11_4Tgm.base₀_eq E hx hy e T T', ← N11_4Tgm.base₁_eq E hx hy e T T', ← d0, ← d1] at Sy
  have hms : midS J₁ .redraw (trim J₀ J₁ .redraw y) = midS J₁ .redraw (trim J₀ J₁ .redraw x) := by
    show -(J₁.e.sign * (y.D₁ + _)) = -(J₁.e.sign * (x.D₁ + _)); rw [d1]
  rw [hms] at my
  have hl : x.d.launch = y.d.launch := by
    rw [ox.tip, oy.tip, ← N11_4Tgg.cross_tip E.ok₀ ox, ← N11_4Tgg.cross_tip E.ok₀ oy, hc, hh]
  have mt := fun t => N11_4Tgm.match_flk (J₀ := J₀) (match_key E ox oy hx hy e t)
  have L := N11_4Tgm.lane_of_strips (h₀ := -(6 * J₀.L) + J₀.deep x.D₀) (h₁ := -(6 * J₁.L) + J₁.deep x.D₁) (Z := J₀.e.near (J₀.deep x.D₀ - 6 * J₀.L)) Sx Sy sm E.other rfl
    (lx.trans (hl.trans ly.symm)) ⟨_, mx, my⟩
    (union_subset (subset_union_right.trans subset_union_left) subset_union_right) mt
  refine ⟨_, _, _, _, _, _, L, ⟨hung, ?_, fun t => ?_, fun t => ?_⟩, key_win J₀ J₁ x, ⟨C, hC, sC.trans (key_win J₀ J₁ x).subset, ⟨m, ms⟩⟩, ⟨C', hC', sC'.trans (key_win J₀ J₁ x).subset, ⟨m', ms'⟩⟩⟩
  · exact Or.inl (Sx.A₀V (Sx.SlA Sx.launch))
  · rw [Sx.side_eq]; exact fun k => Sx.side_off k (Sx.A₀V (Sx.SlA Sx.launch))
  · have et : N11_4Tgm.top₁ (N11_4Tgm.base₁ J₀ J₁ x₀ x) (N11_4Tgm.flk J₀ x) β r = N11_4Tgm.top₁ (N11_4Tgm.base₁ J₀ J₁ x₀ x) (N11_4Tgm.flk J₀ y) β' r' := by
      funext t; unfold N11_4Tgm.top₁; rw [sm.cut' t]
    rw [et, Sy.side_eq]; exact fun k => Sy.side_off k (Sx.A₀V (Sx.SlA Sx.launch))

/-- **The locality clause** from what the alternative chords see. -/
theorem trimAltAgreeStep_of_bank (hB : TrimBankStep .redraw) :
    TrimAltAgreeStep .redraw := by
  intro J₀ J₁ E hκ₀ hκ₁ r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀ hR₀ hR₁ N B phys W x₀ R Φ S both
  have all := fun u oku hu => And.intro (both u oku hu).1 (And.intro (both u oku hu).2
    (hB J₀ J₁ E hκ₀ hκ₁ r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀ N B phys W x₀ R Φ S u oku hu (both u oku hu).1 (both u oku hu).2))
  have way : ∀ x y : MidChord, x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀ → y.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀ →
      HalfFlanks x → HalfFlanks y → x.key J₀ J₁ .redraw = y.key J₀ J₁ .redraw → ∀ Z : Region, IsOpen Z → x.d.agrees y.d Z →
      let a := farAlt J₀ J₁ .redraw ρ r₀ r₁ N Φ (trim J₀ J₁ .redraw x)
      let a' := farAlt J₀ J₁ .redraw ρ r₀ r₁ N Φ (trim J₀ J₁ .redraw y)
      a.region ∩ Z = a'.region ∩ Z ∧ ∀ u ∈ closure half \ half, a.f u ∈ Z → a.matchesAt a' u := by
    intro x y ox oy hx hy e Z hZ ag a a'
    obtain ⟨k0, k1, k2, -⟩ := key_parts e
    have wx := (both x ox hx).1
    have wy := (both y oy hy).1
    have fx : AltFacts J₁ a x := alt_facts S ox hx wx
    have fy : AltFacts J₁ a' y := alt_facts S oy hy wy
    obtain ⟨F, hF⟩ := alt_cum wx
    obtain ⟨F', hF'⟩ := alt_cum wy
    have kw : keyWin J₀ J₁ y = keyWin J₀ J₁ x := by unfold keyWin; rw [k0, k1]
    obtain ⟨h₀, h₁, K₀, K₁, p, q, lane, room, win, ⟨C, hC, sC, m⟩, C', hC', sC', m'⟩ := lane_both E hR₀.1 S all ox oy hx hy e
    have hW := N11_4Tgl.laneAgree _ _ _ _ _ _ _ _ _ _ lane
    have l : a.launch = a'.launch := lane.launch
    have g : a.goal = a'.goal := fx.goal.trans fy.goal.symm
    have tw : a.launch ∈ keyWin J₀ J₁ x := by
      rw [fx.launch]
      exact Or.inl (path_win E hκ₀ ox (ox.tip ▸ ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩) (image_cl ox.good zero_mem_closure_half))
    refine compare fx.good fy.good ox.good oy.good (W := keyWin J₀ J₁ x) (window_open _ _ _ _) hZ hC hC'
      ((nearSet_closed J₀ J₁ x).union (nearSet_closed J₀ J₁ y)) sC sC' (union_subset (nearSet_sub E hκ₀ ox) (kw ▸ nearSet_sub E hκ₀ oy)) m m' ?_ ag l g
      fx.launch.symm (ox.goal.trans fx.goal.symm) (fy.launch.symm.trans l.symm) (oy.goal.trans fx.goal.symm) tw ?_ fx.tip_one fx.goal_one fy.tip_one fy.goal_one
      ?_ (fun s s' u v hu hv hz ef hm hm' => low_side lane room hW fx.tip_one fy.tip_one fx.goal_one fy.goal_one hu hv hz ef hm hm') hF hF' ?_
    · rw [← win]; exact hW
    · rw [fx.goal]; exact Or.inr (end_near _ _)
    · intro s s' u v hu hv hz ef hm
      exact lane_side lane room hW fx.tip_one fy.tip_one fx.goal_one fy.goal_one hu hv (win ▸ hz) ef hm
    · intro s u v hu hv ef h
      have nl : a.f (realPt u) ≠ a.launch := fun k => ray_ne hu (fx.tip_one _ (N7_3Fin.realPt_mem u) k)
      have ng : a.f (realPt u) ≠ a.goal := fun k => OnePoint.coe_ne_infty _ (fx.goal_one _ (N7_3Fin.realPt_mem u) k)
      refine farG_congr (z := trim J₀ J₁ .redraw x) (z' := trim J₀ J₁ .redraw y) (Prod.ext k0 k1) k2 hu hv ef ?_
      change a.f (realPt u) ∈ farWin J₁ _ ∨ (a.f (realPt u) ∈ _ ↔ a.f (realPt u) ∈ _)
      by_cases w1 : a.f (realPt u) ∈ J₁.e.near (J₁.deep x.D₁ - 6 * J₁.L)
      · refine Or.inl (N11_4Rdn.near_mono ?_ w1)
        have := E.ok₁.pos
        have := N11_4Tfa.le_deep E.ok₁ x.D₁
        show x.D₁ - 12 * J₁.L ≤ _
        linarith
      by_cases w0 : a.f (realPt u) ∈ J₀.e.near (J₀.deep x.D₀ - 6 * J₀.L)
      · refine Or.inr ?_
        simp only [mem_iUnion]
        exact ⟨fun ⟨t, h⟩ => ⟨t, trim_same E ox oy hx hy e t h w0⟩, fun ⟨t, h⟩ => ⟨t, trim_same E oy ox hy hx e.symm t h (k0 ▸ w0)⟩⟩
      rcases h with h | h
      · exact (h.elim w0 w1).elim
      have h1 : a.f (realPt u) ∉ C := fun k => h (Or.inl (Or.inl k))
      have h2 : a.f (realPt u) ∉ C' := fun k => h (Or.inl (Or.inr k))
      have h3 : a.f (realPt u) ∉ nearSet J₀ J₁ x := fun k => h (Or.inr (Or.inl k))
      have h4 : a.f (realPt u) ∉ nearSet J₀ J₁ y := fun k => h (Or.inr (Or.inr k))
      have ef : a'.f (realPt v) = a.f (realPt u) := ef
      have i1 := sees_trim E ox hx fx.good hC m.region fx.launch (fx.goal.trans ox.goal.symm) (bdry_real u) nl ng h1 h3
      have i2 := sees_trim E oy hy fy.good hC' m'.region fy.launch (fy.goal.trans oy.goal.symm) (bdry_real v) (by rw [ef, ← l]; exact nl) (by rw [ef, ← g]; exact ng)
        (ef ▸ h2) (ef ▸ h4)
      rw [ef] at i2
      exact Or.inr ⟨fun _ => i2, fun _ => i1⟩
  intro x y ox oy hx hy e Z hZ ag
  obtain ⟨h1, h2⟩ := way x y ox oy hx hy e Z hZ ag
  exact ⟨h1, h2, (way y x oy ox hy hx e.symm Z hZ ⟨ag.1.symm, ag.2.2, ag.2.1⟩).2⟩

/-- **The locality clause of node 11.4.** -/
theorem trimAltAgreeStep : TrimAltAgreeStep .redraw := trimAltAgreeStep_of_bank N11_4Tgn.trimBankStep

end IGBlueprint.Lib.N11_4Tgc
