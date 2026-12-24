import IGBlueprint.Lib.N11_4TgmAsm
import IGBlueprint.Lib.N11_4TrimCommon

/-! # Node 11.4, `TrimLaneStep`: the alternative chord is a strip chord

`strip_of`: the alternative chord of `x`, with what it sees (`BanksAt`), is a chord between its flanks in the sense of `Strip`. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Tgm
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg
  IGBlueprint.Lib.N11_4Rdn IGBlueprint.Lib.N11_4Tfa IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4BorelChart

local notation "I" => unitInterval

variable {J₀ J₁ : Junction} {x x₀ : MidChord} {r₀ r₁ : Side → ℝ} {ρ : Side → Sph → ℝ} {N₀ : ℕ} {B₀ : ℝ} {s α β r τ σ : Side → ℝ}

theorem piece_conn {t' : Side} (hF : ContinuousOn (flk J₀ x t') I) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) : IsPathConnected (flk J₀ x t' '' Icc a b) :=
  img_path (hF.mono (Icc_subset_Icc ha hb)) ((convex_Icc a b).isPathConnected (nonempty_Icc.2 hab))

/-- What hangs from the wall near the first end. -/
theorem hang_of (E : MidChord.Ends J₀ J₁) (ok₀ : x₀.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀) (hx₀ : HalfFlanks x₀) (hx : HalfFlanks x)
    (T : ∀ t, Times J₀ J₁ x t (s t) (α t) (β t) (r t) (τ t) (σ t)) {R : Curve} {l : Sph} (S : SlitOK J₀ x (N11_4Tgb.slitSet J₀ .redraw R x) l) :
    IsPreconnected (base₀ J₀ J₁ x₀ R x ∪ (⋃ t, flk J₀ x t '' Icc (s t) (α t)) ∪ halfᶜ) := by
  have cw : IsPreconnected (halfᶜ : Set Sph) := 
    IGBlueprint.R11w.Rrd.below_conn.subset_closure (fun _ hq h1 => disjoint_left.1 IGBlueprint.R11w.Rrd.below_half hq (subset_closure h1)) IGBlueprint.R11w.Rrd.compl_below
  have pw : pole ∈ (halfᶜ : Set Sph) := N17_2Comp.pole_not_mem_half
  set K : Side → Set Sph := fun t => closing J₀ .redraw (x₀.c t) x₀.D₀ x.D₀ t ((trim J₀ J₁ .redraw x).2.1 t) with hK
  have cS : IsPreconnected (N11_4Tgb.slitSet J₀ .redraw R x ∪ halfᶜ) := by
    obtain ⟨p, h1, h2⟩ := S.wall
    exact S.conn.union p h1 h2 cw
  have cU : ∀ t, IsPreconnected (K t ∪ flk J₀ x t '' Icc (s t) (α t) ∪ halfᶜ) := fun t => by
    have cP := (piece_conn (flk_cont J₀ x t) (T t).s0 (T t).sα.le (T t).low₀.αI.2).isConnected.isPreconnected
    have ms : flk J₀ x t (s t) ∈ flk J₀ x t '' Icc (s t) (α t) := ⟨_, ⟨le_rfl, (T t).sα.le⟩, rfl⟩
    by_cases h : J₀.e.wallValue (J₀.p.wall t) = 0
    · have e : K t = ∅ := closing_none h _ _ _ _
      rw [e, empty_union]
      refine cP.union _ ms (ray_off t ((dn_ray J₀ x.D₀ t).1 ?_)) cw
      exact (T t).low₀.wall h (s t) ⟨(T t).s0, (T t).low₀.sτ.le⟩
    · have C := (T t).clo₀ E ok₀ hx₀ hx h
      exact (C.path.union _ C.mem ms cP).union _ (Or.inl C.tip) (turn_off' _) cw
  have e : base₀ J₀ J₁ x₀ R x ∪ (⋃ t, flk J₀ x t '' Icc (s t) (α t)) ∪ halfᶜ =
      ((N11_4Tgb.slitSet J₀ .redraw R x ∪ halfᶜ) ∪ (K .left ∪ flk J₀ x .left '' Icc (s .left) (α .left) ∪ halfᶜ)) ∪ (K .right ∪ flk J₀ x .right '' Icc (s .right) (α .right) ∪ halfᶜ) := by
    have two : ∀ (A : Side → Set Sph), (⋃ t, A t) = A .left ∪ A .right := fun A => by
      ext p; rw [mem_iUnion]
      constructor
      · rintro ⟨t, h⟩; cases t
        · exact Or.inl h
        · exact Or.inr h
      · rintro (h | h)
        · exact ⟨_, h⟩
        · exact ⟨_, h⟩
    unfold base₀
    rw [two, two]
    ext p
    simp only [mem_union, mem_inter_iff, hK]
    tauto
  rw [e]
  exact (cS.union pole (Or.inr pw) (Or.inr pw) (cU .left)).union pole (Or.inl (Or.inr pw)) (Or.inr pw) (cU .right)

open N11_4Tgb in
/-- **The alternative chord between its flanks.** -/
theorem strip_of (E : MidChord.Ends J₀ J₁) {phys : (ℝ × ℝ) × Key × Key → Fin 2 → ℂ → Sph} {W : (ℝ × ℝ) × Key → Fin 2 → ℂ → Sph} {R : MidRec → Curve} {Φ : MidRec → SphereMap}
    {N : ℕ} {B : ℝ} (S : NearSetup J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀ phys W x₀ R Φ) (ok : x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀) (hx : HalfFlanks x)
    (hw : TrimWordAt J₀ J₁ .redraw ρ r₀ r₁ N B Φ (trim J₀ J₁ .redraw x))
    (hb : BanksAt J₀ J₁ .redraw x₀ (R (trim J₀ J₁ .redraw x)) (N11_4F.farAlt J₀ J₁ .redraw ρ r₀ r₁ N Φ (trim J₀ J₁ .redraw x)) x)
    (T : ∀ t, Times J₀ J₁ x t (s t) (α t) (β t) (r t) (τ t) (σ t)) :
    Strip (N11_4F.farAlt J₀ J₁ .redraw ρ r₀ r₁ N Φ (trim J₀ J₁ .redraw x)) J₀.e (J₁.e.turn (pt 0)) (win J₀ x.D₀ 6) (win J₁ x.D₁ 6)
      (slitSet J₀ .redraw (R (trim J₀ J₁ .redraw x)) x) (base₀ J₀ J₁ x₀ (R (trim J₀ J₁ .redraw x)) x) (base₁ J₀ J₁ x₀ x) (flk J₀ x) s α β r := by
  have hL₀ := E.ok₀.pos
  have hL₁ := E.ok₁.pos
  have ok₀ := S.base
  have hx₀ := S.simple
  have D := S.done x ok hx
  have hS := slit_facts E ok D.fit (S.near x ok hx)
  set z := trim J₀ J₁ .redraw x with hz
  have hN := S.normal x ok hx
  have hsg := farAlt_start_goal (ρ := ρ) (q₀ := r₀) (r₁ := r₁) (N := N) ok hN
  have C₁ := fun t => (T t).clo₁ E ok₀ hx₀ hx
  have hreg : IsRegion (trimU J₀ J₁ .redraw x₀ (R z) z) := hN.1.1.2.1
  have hgood := farAlt_good (ρ := ρ) (q₀ := r₀) (r₁ := r₁) (N := N) hN (N11_4F.isRegion_dilation (Real.exp_pos _) hreg) hw.ready
  have hcut := trimAlt_cut J₀ J₁ .redraw x₀ (R z) x
  have trc := fun t => ((T t).trimmed E hx).1
  have hset := cut_set (x₀ := x₀) (R z) trc
  have W0 : IsClosed (halfᶜ ∩ dn J₀ x.D₀ ⁻¹' cap J₀ 5 : Set Sph) :=
    N17_2Far.isOpen_half.isClosed_compl.inter ((cap_closed J₀ 5).preimage (N17_2Rev.continuous_dilation (Real.exp_pos _)))
  have clw : ∀ t, closing J₀ .redraw (x₀.c t) x₀.D₀ x.D₀ t (z.2.1 t) ⊆ win J₀ x.D₀ 6 ∧ IsCompact (closing J₀ .redraw (x₀.c t) x₀.D₀ x.D₀ t (z.2.1 t)) := fun t => by
    by_cases h : J₀.e.wallValue (J₀.p.wall t) = 0
    · rw [closing_none h]; exact ⟨empty_subset _, isCompact_empty⟩
    · have C := (T t).clo₀ E ok₀ hx₀ hx h
      exact ⟨C.win, C.comp⟩
  have := fin_side
  refine
    { cont := flk_cont J₀ x
      inj := flk_inj J₀ hx
      half := flk_half J₀ hx
      s0 := fun t => (T t).s0
      sα := fun t => (T t).sα
      αβ := fun t => (T t).αβ
      βr := fun t => (T t).βr
      r1 := fun t => (T t).r1
      comp₀ := (hS.comp.union (isCompact_iUnion fun t => (clw t).2)).union W0.isCompact
      comp₁ := fun t => (C₁ t).comp
      far := win_disj E ok (by norm_num)
      open₁ := win_open _ _ _
      A₀V := ?_
      SlA := fun p hp => Or.inl (Or.inl hp)
      A₁V := fun t => (C₁ t).win
      A₁h := fun t => (C₁ t).half
      gA := fun t => (C₁ t).tip
      gh := turn_off' _
      late := fun t u hu => (T t).late hu
      early := fun t u hu => (T t).early E hu
      cross := fun t t' h u hu v hv => (T t).cross E.ok₀ (T t') h hu hv
      slit := hS.conn
      slitw := hS.wall
      launch := hsg.1 ▸ hS.tip
      hang := hang_of E ok₀ hx₀ hx T hS
      conn := ?_
      punct := ?_
      good := hgood.1
      goal := hsg.2
      tight := ?_
      region := ?_
      banks := ?_ }
  · rintro p ((hp | hp) | hp)
    · exact hS.win hp
    · obtain ⟨t, hp⟩ := mem_iUnion.1 hp
      exact (clw t).1 hp
    · exact mem_win.2 (cap_lev hL₀ (by norm_num) hp.2)
  · intro t
    exact (C₁ t).path.union _ (C₁ t).mem ⟨r t, ⟨(T t).βr.le, le_rfl⟩, rfl⟩ (piece_conn (flk_cont J₀ x t) (T t).βI.1 (T t).βr.le (T t).r1).isConnected.isPreconnected
  · intro t
    have hr : flk J₀ x t (r t) ≠ J₁.e.turn (pt 0) := (C₁ t).ne
    have hr1 : r t < 1 := (T t).r1.lt_of_ne fun k => hr (by rw [k]; exact (T t).goal_one E hx)
    have ha := (T t).low₀.αI.1
    have har : α t ≤ r t := ((T t).αβ.trans (T t).βr).le
    have e : (flk J₀ x t '' Icc (α t) (r t) ∪ base₁ J₀ J₁ x₀ x t) \ {J₁.e.turn (pt 0)} = flk J₀ x t '' Icc (α t) (r t) ∪ base₁ J₀ J₁ x₀ x t \ {J₁.e.turn (pt 0)} := by
      rw [union_sdiff_distrib]
      congr 1
      refine sdiff_singleton_eq_self ?_
      rintro ⟨u, hu, k⟩
      have := flk_inj J₀ hx t ⟨ha.trans hu.1, hu.2.trans (T t).r1⟩ I1 (k.trans ((T t).goal_one E hx).symm)
      linarith [hu.2]
    rw [e]
    exact (piece_conn (flk_cont J₀ x t) ha har (T t).r1).union (C₁ t).punct ⟨_, ⟨r t, ⟨har, le_rfl⟩, rfl⟩, (C₁ t).mem, hr⟩
  · rw [hgood.2]
    have h1 := N11_4Sqd.local_image (N14_2.dilationHomeo (Real.exp_pos (-midS J₁ .redraw z))) D.geom.other
    have h2 : N14_2.dilationHomeo (Real.exp_pos (-midS J₁ .redraw z)) (J₁.e.turn (pt 0)) = J₁.e.turn (pt 0) := dilation_turn_zero _ _
    rw [h2] at h1; exact h1
  · have h1 := hgood.2.trans hcut.1
    rw [hcut.2, hset] at h1
    refine isComp_of h1 ?_
    rw [hgood.2]; exact (hreg.2.nonempty).image _
  · intro s'
    refine (hb s').trans ?_
    rintro p ((((k | k) | k) | (k | k)) | ⟨k1, k2, k3⟩)
    · exact Or.inl (Or.inl (Or.inl (Or.inl k)))
    · obtain ⟨t, k | k⟩ := mem_iUnion.1 k
      · exact Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.2 ⟨t, k⟩))))
      · exact Or.inl (Or.inr (mem_iUnion.2 ⟨t, by rw [low_piece (T t).low₀] at k; exact k⟩))
    · refine Or.inl (Or.inl (Or.inr ⟨k.1, lev_cap J₀ _ ?_⟩))
      refine (dn_near _ _ _ _).2 (N11_4Rdn.near_mono ?_ k.2)
      linarith
    · exact Or.inr (Or.inl (trc _ ▸ k))
    · refine Or.inr (Or.inr ?_)
      unfold base₁
      by_cases h : J₁.e.wallValue (J₁.p.wall (departSide J₀.e s')) = 0
      · rw [closing_none h] at k; exact k.elim
      · rw [ite_eq_right h]; exact k
    · refine Or.inr (Or.inr ?_)
      have h : J₁.e.wallValue (J₁.p.wall (departSide J₀.e s')) = 0 := by
        by_contra h; rw [flank_some h] at k1; cases k1
      unfold base₁
      rw [ite_eq_left h]
      refine ⟨k2, lev_cap J₁ _ ((dn_near _ _ _ _).2 (N11_4Rdn.near_mono ?_ k3))⟩
      linarith

open N11_4Tgb in
/-- The point at which the region is taken lies in the region. -/
theorem base_mem {phys : (ℝ × ℝ) × Key × Key → Fin 2 → ℂ → Sph} {W : (ℝ × ℝ) × Key → Fin 2 → ℂ → Sph} {R : MidRec → Curve} {Φ : MidRec → SphereMap}
    {N : ℕ} {B : ℝ} (S : NearSetup J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀ phys W x₀ R Φ) (ok : x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀) (hx : HalfFlanks x)
    (hw : TrimWordAt J₀ J₁ .redraw ρ r₀ r₁ N B Φ (trim J₀ J₁ .redraw x)) :
    dilation (Real.exp (-midS J₁ .redraw (trim J₀ J₁ .redraw x))) (pt (midBasePoint J₁ .redraw)) ∈ (farAlt J₀ J₁ .redraw ρ r₀ r₁ N Φ (trim J₀ J₁ .redraw x)).region := by
  have hN := S.normal x ok hx
  have hreg : IsRegion (trimU J₀ J₁ .redraw x₀ (R (trim J₀ J₁ .redraw x)) (trim J₀ J₁ .redraw x)) := hN.1.1.2.1
  have hgood := farAlt_good (ρ := ρ) (q₀ := r₀) (r₁ := r₁) (N := N) hN (isRegion_dilation (Real.exp_pos _) hreg) hw.ready
  have h1 := (trimAlt_cut J₀ J₁ .redraw x₀ (R (trim J₀ J₁ .redraw x)) x).1
  rw [hgood.2, h1]
  exact mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 (h1 ▸ (hreg.2.nonempty).image _))

end IGBlueprint.Lib.N11_4Tgm
