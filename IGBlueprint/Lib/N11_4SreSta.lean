import IGBlueprint.Lib.N11_4SrcPth
import IGBlueprint.Lib.N11_4SreLab
import IGBlueprint.Lib.N11_4SrhTop
import IGBlueprint.Lib.N11_4SqnRed

/-! # Node 11.4, the order for the gate `0`: the facts at a state

`Hm`: the state in the coordinates of the shields. `mid_walls`: the times of the middle there. `spine_at`: the launch point, the goal and any set of the line which the
chart sends beyond the level `-10L` are joined over `C`. -/

set_option autoImplicit false
open Set Filter Topology
open scoped Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Sre
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdn IGBlueprint.Lib.N11_4Rdg IGBlueprint.Lib.N11_4Sde
open IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sdm IGBlueprint.Lib.N11_4Sqg
open IGBlueprint.Lib.N11_4Src (zt)
open IGBlueprint.Lib.N11_4Sdj (oth)
open IGBlueprint.Lib.N11_3Fin (I0 I1 seg)
open IGBlueprint.Lib.N12_2Fin (tip)

local notation "I" => unitInterval

/-- The middle in the coordinates of the shields. -/
theorem mid_walls {J : Junction} (hJ : J.OK) {D h : ℝ} {t : Side} {x : Curve} (hx : J.flankOK (some J.midPiece) t D h x) :
    let F := pth J.e (J.deep D) x.run
    ContinuousOn F I ∧ F 0 ∉ half ∧ F 0 ∈ J.e.near (-(9 * J.L)) ∧ F 1 ∉ J.e.near (-(9 * J.L)) ∧
      ∀ u ∈ I, ∀ v ∈ I, u ≤ v → F u ∉ J.e.near (-(9 * J.L)) → F v ∉ J.e.near (-(6 * J.L)) := by
  intro F
  have hL := hJ.pos
  obtain ⟨l0, l1⟩ := N11_4Rfl.lag_mem hJ
  obtain ⟨⟨u1, u2, u3⟩, h2⟩ := hx
  have e1 := N11_4ProtectedStroke.zoom_cancel_neg J.e (D + J.midPiece.off) x
  have u1' : halfChord x := e1 ▸ N6_5.halfChord_map_dilation u1 (Real.exp_pos _)
  have u2' : x.Simple := e1 ▸ N11_4ProtectedStroke.simple_zoom J.e _ u2
  have hB := hJ.models.midBox J.i
  obtain ⟨σ, T, P⟩ := N11_4Wlk.flankPath_of hJ.pos (hB.box ▸ hB.valid.1) (hJ.models.midThrough J.i).1
    (fun y hy => ((hJ.central.midCompact J.i).2 y hy).2.2.2.2.1) u1' u2' u3 h2
  have es : ∀ u, N11_4Rdg.shiftH J (F u) = N11_4Rdn.pth J.e (D + J.midPiece.off) x.run u := fun u => N11_4Rfl.shift_zm J D _
  have nr : ∀ u r, N11_4Rdn.pth J.e (D + J.midPiece.off) x.run u ∈ J.e.near r ↔ F u ∈ J.e.near (r - N11_4Rfl.lag J) := fun u r => by
    rw [← es]; exact N11_4Rfl.shift_near J _ _
  refine ⟨N11_4Rdn.pth_cont _ _ (N11_3Fin.run_cont x), ?_, ?_, ?_, fun u hu v hv huv k k' => ?_⟩
  · rw [← N11_4Rfl.shift_half J, es, P.start]
    exact fun k => (N7_3Fin.realPt_zero ▸ N7_3Fin.realPt_not_half 0 : pt 0 ∉ half) ((N11_4F.turn_mem_half _ _).1 k)
  · exact near_mono (by linarith) ((nr 0 _).1 (P.near 0 ⟨le_rfl, P.s_mem.1⟩))
  · exact fun k => P.far 1 ⟨P.t_mem.2, le_rfl⟩ ((nr 1 _).2 (near_mono (by linarith) k))
  · exact P.late u hu v hv huv (fun q => k (near_mono (by linarith) ((nr u _).1 q))) ((nr v _).2 (near_mono (by linarith) k'))

theorem pth_im (e : End) (h : ℝ) (c : Curve) : pth e h c.run '' I = zm e h '' c.trace := by
  ext p; constructor
  · rintro ⟨u, hu, rfl⟩
    cases e
    · exact ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    · exact ⟨_, ⟨1 - u, flip_mem hu, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    cases e
    · exact ⟨u, hu, rfl⟩
    · refine ⟨1 - u, flip_mem hu, ?_⟩
      show zm _ h (c.run (1 - (1 - u))) = _
      rw [sub_sub_cancel]

/-- A dilation takes components to components. -/
theorem zm_comp {K U : Set Sph} (e : End) (h : ℝ) (hU : IsComp (half \ K) U) : IsComp (half \ (zm e h '' K)) (zm e h '' U) := by
  set H : Sph ≃ₜ Sph := dilationHomeo (Real.exp_pos (-(e.sign * h))).ne' with hH
  have e1 : ⇑H = zm e h := rfl
  have e2 : H '' (half \ K) = half \ (zm e h '' K) := by
    rw [image_sdiff H.injective, e1]
    congr 1
    ext p; constructor
    · rintro ⟨q, hq, rfl⟩; exact (dilationHomeo_mem_half (Real.exp_pos _) q).2 hq
    · intro hp
      obtain ⟨q, rfl⟩ := H.surjective p
      exact ⟨q, (dilationHomeo_mem_half (Real.exp_pos _) q).1 hp, rfl⟩
  obtain ⟨p, hp, rfl⟩ := hU
  refine ⟨H p, e2 ▸ mem_image_of_mem H hp, ?_⟩
  rw [← e1] at e2 ⊢
  rw [H.image_connectedComponentIn hp, e2]

variable {A : Scheme} {Φ : Strand A} {N₀ : ℕ} {B₀ : ℝ} {z : Pt} {N C : Set Sph}

/-- What `lab_arm` asks of the strokes. -/
theorem cen_of {J : Junction} {i : Bool} {s : Side} (H : HullA J i s N C) (hb : Boxed i J.e (J.p.wall s)) :
    ∀ c ∈ J.edgeK J.h s, c.start ∈ (J.edge J.h s).box.v → c.trace ⊆ closure half → c.run 1 ∉ J.e.near (-(20 * J.L)) → ∀ r₀ ∈ I,
      c.run r₀ ∈ N11_4Sqg.inner (J.edge J.h s) → (∀ r ∈ Icc r₀ 1, c.run r ∉ N11_4Sqg.outer (J.edge J.h s)) → c.run '' Icc r₀ 1 ⊆ C :=
  fun c hc hv ht hn r₀ hr hi ho => H.cen hb c hc hv r₀ hr 1 ⟨hr.2, le_rfl⟩ hi hn fun r hq => ⟨ht ⟨r, ⟨hr.1.trans hq.1, hq.2⟩, rfl⟩, ho r hq⟩

section
variable (T : N11_4Src.Sit Φ N₀ B₀ z N C) (hz : z.μ = .fresh)
include T hz

omit T in
theorem busy : z.μ ≠ .idle := by rw [hz]; exact Mode.noConfusion

theorem hbox : Boxed Φ.i Φ.a Φ.u := (T.r.1.fresh hz).1

theorem P_tr : z.P.trace = z.u.2.trace ∪ z.u.1.trace := by
  rw [N11_4Sqf.P_trace T.r.1 (busy hz), (T.r.1.fresh hz).2.1, N7_3Base.curve_trace_const]
  exact union_eq_left.2 (singleton_subset_iff.2 (Or.inr ⟨1, I1, rfl⟩))

theorem P_fin : z.P.finish = z.d.launch := by
  obtain ⟨h1, h2⟩ := N11_4Sqf.P_eq T.r.1 (busy hz)
  rw [h1, ← h2]
  exact N1_1.join_finish _ _ (N11_4Ssn.way_links T.r.1).2

/-- The crossing in the box. -/
theorem cross_box : ∀ p ∈ z.u.1.trace, ∃ w ∈ EndBox.strip, w.re ∈ Icc 0 2 ∧ (Φ.J₀.edge Φ.J₀.h Φ.s).box.F w = zt Φ p := by
  have hb := hbox T hz
  obtain ⟨g1, g2⟩ := N11_4Sdj.act_box hb
  have f := (N11_4Srd.front_out T.geo T.S.ok T.S.b₀ T.r.1 hb).1
  have hw' : Φ.J₀.e.wallValue (Φ.J₀.p.wall Φ.s) ≠ 0 := by rw [T.S.b₀.prof, T.S.b₀.at_]; exact g2
  have V := (T.S.b₀.ok.models.edgeBox Φ.J₀.h Φ.s hw').valid
  have e1 : z.u.1 = Φ.cross (way z.u z.m) := (congrArg Prod.fst T.r.1.way.front).symm
  have inK : zoomEnd Φ.a (Φ.h Φ.a) z.u.1 ∈ (Φ.J₀.edge Φ.J₀.h Φ.s).K := by
    rw [e1, (N11_4Src.front_zoom T.S g1 _).2.1]; exact f.2.2.1
  intro p hp
  obtain ⟨w, hw, e⟩ := (N11_4Srd.crosses V inK).2.2 (show zt Φ p ∈ _ by rw [N11_4Srd.zoom_trace]; exact ⟨p, hp, rfl⟩)
  exact ⟨w, hw.1, hw.2, e⟩

theorem fin_box : ∃ w : ℂ, w.re = 2 ∧ |w.im| < 1 ∧ (Φ.J₀.edge Φ.J₀.h Φ.s).box.F w = zt Φ z.u.1.finish := by
  have hb := hbox T hz
  obtain ⟨g1, g2⟩ := N11_4Sdj.act_box hb
  have f := (N11_4Srd.front_out T.geo T.S.ok T.S.b₀ T.r.1 hb).1
  have hw' : Φ.J₀.e.wallValue (Φ.J₀.p.wall Φ.s) ≠ 0 := by rw [T.S.b₀.prof, T.S.b₀.at_]; exact g2
  have V := (T.S.b₀.ok.models.edgeBox Φ.J₀.h Φ.s hw').valid
  have e1 : z.u.1 = Φ.cross (way z.u z.m) := (congrArg Prod.fst T.r.1.way.front).symm
  have inK : zoomEnd Φ.a (Φ.h Φ.a) z.u.1 ∈ (Φ.J₀.edge Φ.J₀.h Φ.s).K := by
    rw [e1, (N11_4Src.front_zoom T.S g1 _).2.1]; exact f.2.2.1
  obtain ⟨w, hw, e⟩ := (N11_4Srd.crosses V inK).2.1
  have e2 : (zoomEnd Φ.a (Φ.h Φ.a) z.u.1).finish = zt Φ z.u.1.finish := N62_6Fin.finish_map' (zm_cont _ _).continuousOn
  rw [e2] at e
  obtain ⟨w', h1, -, h2⟩ := cross_box T hz _ ⟨1, I1, rfl⟩
  have : w = w' := V.1.2.1 hw.1 h1.1 (e.trans h2.symm)
  exact ⟨w, hw.2, this ▸ h1.2, e⟩

/-- The path so far lies above the level `-4L`. -/
theorem P_near : ∀ p ∈ z.P.trace, zt Φ p ∈ Φ.a.near (-(4 * Φ.L)) := by
  have hb := hbox T hz
  have L0 := T.L0
  have b := T.S.b₀
  obtain ⟨f1, f2, -, -⟩ := N11_4Srd.front_out T.geo T.S.ok b T.r.1 hb
  obtain ⟨g1, g2⟩ := N11_4Sdj.act_box hb
  have hs : Φ.J₀.e.wallValue (Φ.J₀.p.wall Φ.s) ≠ 0 := by rw [b.prof, b.at_]; exact g2
  have hbx := b.ok.models.edgeBox Φ.J₀.h Φ.s hs
  intro p hp
  rw [P_tr T hz] at hp
  rcases hp with hp | hp
  · have hT := b.ok.models.edgeThrough Φ.J₀.h Φ.s hs
    rw [← hbx.outer] at hT
    have cl : (zoomEnd Φ.a (Φ.h Φ.a) (Φ.path (way z.u z.m))).trace ⊆ closure half := by
      rw [N11_4Srd.zoom_trace]
      rintro _ ⟨p, hp, rfl⟩
      exact N11_4Sqm.zm_half _ _ (N11_4Ssa.way_half T.r.1 (N11_4Scw.pre_sub (N11_4Scw.cut_prefix _ _) hp))
    have := (N11_4Sra.front_in hbx.valid.1 (b.ok.models.edgeInner Φ.J₀.h Φ.s hs) hT cl f1).1 _ (f2 ⟨p, hp, rfl⟩)
    rw [b.at_, b.len] at this
    exact this.1
  · obtain ⟨w, hw, -, e⟩ := cross_box T hz p hp
    have hval := b.ok.valid.2.1 Φ.J₀.h Φ.s hs
    have ar : zt Φ p ∈ (Φ.J₀.edge Φ.J₀.h Φ.s).box.area := e ▸ mem_image_of_mem _ hw.1
    have hband : (Φ.J₀.edge Φ.J₀.h Φ.s).box.area ⊆ band 0 (Φ.J₀.L / 2) := by rw [hbx.box]; exact hval.2.1
    have := N11_4F.Front.band_near Φ.J₀.e b.ok.pos (hbx.valid.1.2.2 ar) (hband ar)
    rw [b.at_, b.len] at this
    exact near_mono (by linarith) this

/-- The wall near the end. -/
theorem wal_ray {p : Sph} (hp : p ∈ wal Φ z.y) (hn : zt Φ p ∈ Φ.a.near (-(20 * Φ.L))) : p ∈ closure Φ.s.physicalRay := by
  have L0 := T.L0
  have h := N11_4Sha.ray_wal (T.r.1.around.first) (N11_4Sqq.boxed_le (hbox T hz))
  exact (h.subset ⟨hp, near_mono (by linarith) ((N11_4Src.zt_near _ _ _).1 hn)⟩).1

theorem spine_at {B : Set Sph} (hB : B ⊆ closure half) (hfB : ∀ b ∈ B, zt Φ (z.d.f b) ∈ (oth Φ.a).near (10 * Φ.L)) :
    ∃ D, IsPreconnected D ∧ D ⊆ closure half ∧ (∀ p ∈ D, zt Φ (z.d.f p) ∈ C) ∧ pt 0 ∈ D ∧ B ⊆ D := by
  have hb := hbox T hz
  have L0 := T.L0
  have h := T.r.1
  have b := T.S.b₀
  have hb' := T.boxJ hb
  obtain ⟨g1, g2⟩ := N11_4Sdj.act_box hb
  have hs : Φ.J₀.e.wallValue (Φ.J₀.p.wall Φ.s) ≠ 0 := by rw [b.prof, b.at_]; exact g2
  have bx := T.box hb
  have hx := h.around.mid
  have ok := T.S.ok
  have W := mid_walls b.ok (N11_4Sdp.mid_flank b ok hx 0 .left)
  obtain ⟨w1, w2, w3, w4, w5⟩ := W
  set F := pth Φ.J₀.e (Φ.J₀.deep Φ.D₀) z.x.run with hF
  have eF : F '' I = zt Φ '' z.x.trace := by rw [hF, pth_im, b.at_, ← T.h_eq]
  set π := zoomEnd Φ.a (Φ.h Φ.a) z.P with hπ
  have πt : π.trace = zt Φ '' z.P.trace := N11_4Srd.zoom_trace _ _ _
  have πf : π.finish = zt Φ z.d.launch := by rw [← P_fin T hz]; exact N62_6Fin.finish_map' (zm_cont _ _).continuousOn
  have lf : z.d.launch = z.u.1.finish := (h.fresh hz).2.2
  have e' := b.at_
  have l' := b.len
  have hfe : Extended (zt Φ ∘ z.d.f) half (zt Φ '' z.d.region) := (N16_1Fin.mob_dilation (Real.exp_pos _) : N16_1Fin.Mob (zt Φ)).post h.good.2.2 h.good.2.1
  have hWc : IsClosed (zt Φ '' wal Φ z.y) := ((N4_1.isCompact_trace _).image (zm_cont _ _)).isClosed
  have line : ∀ p ∈ zt Φ '' wal Φ z.y, p ∈ Φ.J₀.e.near (-(20 * Φ.J₀.L)) → p ∉ half := by
    rintro _ ⟨p, hp, rfl⟩ k
    rw [e', l'] at k
    exact N11_4Sqq.ray_flat (N11_4Src.ray_zm.2 (wal_ray T hz hp k))
  have wl : Walls Φ.J₀.e Φ.J₀.L (zt Φ '' z.d.region) (zt Φ '' wal Φ z.y) π.trace F := by
    refine ⟨b.ok.pos, ?_, hWc, line, ?_, w1, w2, w3, w4, w5⟩
    · have := zm_comp Φ.a (Φ.h Φ.a) h.region
      rw [N11_4Ssn.flks, image_union, image_union] at this
      rw [eF, πt]; exact this
    · rw [πt]; rintro _ ⟨p, hp, rfl⟩
      rw [e', l']; exact near_mono (by linarith) (P_near T hz p hp)
  obtain ⟨ζ, z1, z2, z3⟩ := fin_box T hz
  have A := lab_arm (W := zt Φ '' wal Φ z.y) (F := F) (π := π) (ζ := ζ) b.ok hs T.H.pair.disj (T.H.box hb') (cen_of T.H hb') ⟨_, (b.edge Φ.s hs).choose_spec⟩ w1
    (fun u hu k => ?_) (fun p hp => ?_) z1 z2 (by rw [πf, lf]; exact z3) line
  · obtain ⟨D, d1, d2, d3, d4, d5⟩ := spine wl hfe T.H.pair.cClosed T.H.far (N11_4ProtectedStroke.simple_zoom _ _ ((N11_4Sqf.P_eq h (busy hz)).1 ▸ h.way.simple))
      (by rw [πf]; exact rfl) (by
        rw [πf, lf]; exact fun k => N15_6P.pole_not_half (k ▸ (N7_3Pocket.dil_half (Real.exp_pos _)).mapsTo (bx.half _ ⟨1, I1, rfl⟩))) A.1 A.2 hB
      (fun p hp => by rw [e', l']; exact hfB p hp)
    exact ⟨D, d1, d2, fun p hp => d3 ⟨p, hp, rfl⟩, d4, d5⟩
  · obtain ⟨x1, x2, x3⟩ := hx.1
    have mem : F u ∈ zm Φ.J₀.e (Φ.J₀.deep Φ.D₀) '' z.x.trace := by rw [← pth_im]; exact mem_image_of_mem _ hu
    obtain ⟨q, hq, e⟩ := mem
    rw [← e] at k ⊢
    have := N11_4Sdp.mid_hold b.ok (N11_4Sdp.mid_flank b ok hx 0 .left) hq k
    rcases this with k' | k'
    · left
      rw [N7_4.trace_eq_ends_union_openTrace] at hq
      obtain ⟨φ, V, Ln, -⟩ := h.lane
      have hm : z.x.openTrace ⊆ half := Ln.mid.2.2
      rcases hq with hq | hq
      · refine subset_closure ?_
        have tp : ∀ e₁ : End, q = tip e₁ → zm Φ.J₀.e (Φ.J₀.deep Φ.D₀) q ∈ Φ.J₀.e.near (5 * Φ.J₀.L) := fun e₁ hq => by
          rw [hq, N11_4Ssa.zm_tip] at k ⊢
          by_cases he : e₁ = Φ.J₀.e
          · rw [he]; exact N12_2Fin.tip_near _ _
          · have : e₁ = oth Φ.J₀.e := by revert he; cases e₁ <;> cases Φ.J₀.e <;> simp [oth]
            rw [this] at k
            have k2 := N11_4Ssa.tip_far (oth Φ.J₀.e) (-(14 * Φ.J₀.L))
            rw [show oth (oth Φ.J₀.e) = Φ.J₀.e by cases Φ.J₀.e <;> rfl] at k2
            exact absurd k k2
        rcases hq with hq | hq
        · exact tp .bottom (hq.trans x1.1)
        · exact tp .top (hq.trans x1.2.1)
      · exact absurd ((dilationHomeo_mem_half (Real.exp_pos _) q).2 (hm hq)) k'
    · exact Or.inr k'
  · rw [πt] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    rw [P_tr T hz] at hq
    rcases hq with hq | hq
    · exact Or.inl (bx.out q hq)
    · obtain ⟨w, hw, h1, e⟩ := cross_box T hz q hq
      exact Or.inr ⟨w, hw.1, h1.2, hw.2, e⟩

end

end IGBlueprint.Lib.N11_4Sre
