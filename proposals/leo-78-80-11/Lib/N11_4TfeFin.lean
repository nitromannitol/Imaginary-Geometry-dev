import IGBlueprint.Lib.N11_4TfePic
import IGBlueprint.Lib.N11_4TfaWrd
import IGBlueprint.Lib.ExtWangWuLevelFollow
import IGBlueprint.Lib.N11_4RdnCore

/-! # Node 11.4, the third gate: `ReadStepW`, the clauses of `FarGateW` from a good gate -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Tfe
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfa

theorem dn_cont (J : Junction) (D : ℝ) : Continuous (dn J D) := N17_2Rev.continuous_dilation (Real.exp_pos _)
theorem up_cont (J : Junction) (D : ℝ) : Continuous (up J D) := N17_2Rev.continuous_dilation (Real.exp_pos _)
theorem dn_half {J : Junction} {D : ℝ} {p : Sph} : dn J D p ∈ half ↔ p ∈ half := dilP_half (Real.exp_pos _) p
theorem up_half {J : Junction} {D : ℝ} {p : Sph} : up J D p ∈ half ↔ p ∈ half := dilP_half (Real.exp_pos _) p
theorem up_mem {J : Junction} {D : ℝ} {A : Set Sph} {p : Sph} : up J D p ∈ up J D '' A ↔ p ∈ A := by rw [mem_up, dn_up]

/-- A flank from the end, in the coordinates of the shields. -/
def wh (J : Junction) (D : ℝ) (c : Curve) : Curve := J.e.outward (zoomEnd J.e (J.deep D) c)

theorem wh_trace (J : Junction) (D : ℝ) (c : Curve) : (wh J D c).trace = dn J D '' c.trace := by
  rw [wh, N11_4Rdn.trace_outward]
  exact N30_2Trace.trace_map _ (dn_cont J D)

theorem wh_spec (J : Junction) (D : ℝ) {c : Curve} (h : halfChord c) (hs : c.Simple) :
    (wh J D c).Simple ∧ (wh J D c).run 0 = endPt J ∧ (wh J D c).run 1 = farPt J := by
  have hi : Function.Injective (dn J D) := fun p q e => by rw [← up_dn J D p, e, up_dn]
  obtain ⟨h1, h2, h3⟩ := ExtWangWuLevel.map_simple hs (dn_cont J D) hi
  rw [show c.run 0 = pt 0 from h.1] at h2
  rw [show c.run 1 = pole from h.2.1] at h3
  have e0 : dn J D (pt 0) = pt 0 := congrArg pt (mul_zero _)
  rw [e0] at h2
  have h3 : (c.map (dn J D)).run 1 = pole := h3
  have hr := N11_3Fin.seg_ends (N11_3Fin.run_cont (c.map (dn J D))) N11_3Fin.I1 N11_3Fin.I0
  refine ⟨N11_4Rdn.simple_outward _ h1, ?_⟩
  unfold wh endPt farPt
  show (J.e.outward (c.map (dn J D))).run 0 = _ ∧ (J.e.outward (c.map (dn J D))).run 1 = _
  cases J.e
  · exact ⟨h2, h3⟩
  · exact ⟨hr.1.trans (h3.trans N15_7.stripChart_exchange.1.2.1.symm), hr.2.trans (h2.trans (by
      show pt 0 = exchange pole
      rw [← N15_7.stripChart_exchange.1.2.1]; exact (N3_2.exchange_exchange _).symm))⟩

section
variable {J₀ J₁ : Junction} {κ : Shape} {r₀ r₁ : Side → ℝ} {ρ : Side → Sph → ℝ} {N₀ : ℕ} {B₀ : ℝ} {N : Set Sph} {Q : Side → Set Sph} {ε : ℝ} {x : MidChord}
  {f : SphereMap} {p q : Side → ℝ} {δ H : ℝ} {γ : Gate} {a b : ℝ → ℝ}

theorem setup (hL : 0 < J₁.L) (hF : Fat J₁ N Q) (hε : 0 < ε) (hh : HalfFlanks x) (R : ReadsW J₀ J₁ κ N Q ε x) (hm : Meet J₁ (keyArcs J₁ x))
    (C : Cht J₁ N ε (keyArcs J₁ x) f p q) (hA : Arch γ a b) (T : N11_4Tfa.Test J₁ N ε δ H (keyArcs J₁ x) f γ a b) :
    Setup J₁ N Q ε (keyArcs J₁ x) (fun t => (wh J₁ x.D₁ (x.c t)).run)
      (fun t => (wh J₁ x.D₁ (x.c t)).firstTime (extendedLevel J₁.e (-(20 * J₁.L)))) f p q δ H γ a b := by
  have sp := fun t => wh_spec J₁ x.D₁ (hh t).1 (hh t).2
  have t1 : ∀ t, (wh J₁ x.D₁ (x.c t)).firstTime (extendedLevel J₁.e (-(20 * J₁.L))) ∈ Icc (0 : ℝ) 1 := fun t => by
    have hb : ∀ u ∈ insert 1 {u ∈ unitInterval | (wh J₁ x.D₁ (x.c t)).run u ∈ extendedLevel J₁.e (-(20 * J₁.L))}, 0 ≤ u := by
      rintro u (rfl | h)
      · exact zero_le_one
      · exact h.1.1
    exact ⟨le_csInf ⟨1, Or.inl rfl⟩ hb, csInf_le ⟨0, hb⟩ (Or.inl rfl)⟩
  have pre : ∀ t, keyArcs J₁ x t = N11_3Fin.seg (wh J₁ x.D₁ (x.c t)).run 0 ((wh J₁ x.D₁ (x.c t)).firstTime (extendedLevel J₁.e (-(20 * J₁.L)))) := fun _ => rfl
  have mem : ∀ t, ∀ u ∈ Icc (0 : ℝ) 1, up J₁ x.D₁ ((wh J₁ x.D₁ (x.c t)).run u) ∈ (x.c t).trace := fun t u hu => by
    have h : (wh J₁ x.D₁ (x.c t)).run u ∈ dn J₁ x.D₁ '' (x.c t).trace := wh_trace J₁ x.D₁ (x.c t) ▸ ⟨u, hu, rfl⟩
    obtain ⟨z, hz, e⟩ := h
    rwa [← e, up_dn]
  refine ⟨hL, hF, hε, R.flk, hm, fun t => N11_3Fin.run_cont _, fun t => (sp t).1, fun t u hu => ?_, fun t => (sp t).2.1, fun t => (sp t).2.2, pre,
    fun t => (t1 t).1.lt_of_ne fun e => ?_, fun t => (t1 t).2, fun t u hu h15 => ?_, C, hA, T⟩
  · have : dn J₁ x.D₁ (up J₁ x.D₁ ((wh J₁ x.D₁ (x.c t)).run u)) ∈ closure half := N11_4Tff.dil_cl (Real.exp_pos _) ((hh t).1.2.2 (mem t u hu))
    have e : dn J₁ x.D₁ (up J₁ x.D₁ ((wh J₁ x.D₁ (x.c t)).run u)) = _ := dn_up J₁ x.D₁ _
    rw [← e]; exact this
  · have h1 := R.flk.finish t
    rw [pre t, ← e] at h1
    rw [(N11_3Fin.seg_ends (N11_3Fin.run_cont _) N11_3Fin.I0 N11_3Fin.I0).2, (sp t).2.1] at h1
    exact N11_4Arv.level_off h1 (end_lev J₁ 20)
  · exact up_mem.1 (R.back t ⟨mem t u hu, _, h15, rfl⟩)

theorem gate_cl {g : Side → Curve} {F : Side → ℝ → Sph} {τ : Side → ℝ} {J : Junction} (S : Setup J N Q ε g F τ f p q δ H γ a b) {z : ℂ} (hz : z ∈ full) :
    f (γ z) ∈ closure half := by
  have h := S.cht.normal.1.2.image_closure ⟨_, S.γ_cl hz, rfl⟩
  rw [S.cht.normal.1.1.2.2.1.image_eq] at h
  exact closure_mono Setup.dom_half h

/-- The box meets the domain of the chord. -/
theorem boxPt (ok : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀) : (midArea J₁ κ x ∩ x.d.region).Nonempty := by
  obtain ⟨_, ⟨u, hu, rfl⟩, h⟩ := ok.meets₁
  refine ⟨x.d.f u, ⟨_, h, ?_⟩, u, hu, rfl⟩
  have := N11_4Rdn.zm_dil J₁.e (-(x.height₁ J₁ κ)) (x.d.f u)
  simpa [N11_4Rdn.zm, zoomData] using this

theorem lev_window (hJ : J₁.OK) (D : ℝ) : up J₁ D '' lev J₁ 12 ⊆ N11_4Tfg.window J₁ D := by
  rintro _ ⟨z, hz, rfl⟩
  refine (up_near J₁ D _ z).2 ((mem_near J₁).2 ⟨((mem_lev J₁).1 hz).1, ((mem_lev J₁).1 hz).2.trans_le (Real.exp_le_exp.2 ?_)⟩)
  linarith [le_deep hJ D]

/-- **The clauses of the third gate**, for every shape. -/
theorem readStepW (κ : Shape) : ReadStepW κ := by
  intro J₀ J₁ hE ha₀ ha₁ r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀ N Q ε hF hε x ok hh R hm hI f p q C δ H γ a b hδ hA T
  have hJ := hE.ok₁
  have hL := hJ.pos
  have S := setup hL hF hε hh R hm C hA T
  obtain ⟨r, P⟩ := S.pic
  set U := up J₁ x.D₁ with hU
  set V := dn J₁ x.D₁ with hV
  set G : ℂ → Sph := U ∘ f ∘ γ with hG
  set K : Set Sph := ⋃ t, (x.c t).trace with hK
  set Φ : SphereMap := fun z => J₁.e.turn (V z) with hΦ
  have hΦc : Continuous Φ := (N11_4Rfl.turn_cont _).comp (dn_cont _ _)
  have hΦh : ∀ {z}, Φ z ∈ half ↔ z ∈ half := fun {z} => turn_half.trans dn_half
  have hΦi : Function.Injective Φ := fun z w e => by
    have := N11_4Tfa.turn_inj J₁.e e
    rw [← up_dn J₁ x.D₁ z, show dn J₁ x.D₁ z = dn J₁ x.D₁ w from this, up_dn]
  have hΦG : ∀ w, Φ (G w) = ((J₁.e.turn ∘ f) ∘ γ) w := fun w => congrArg J₁.e.turn (dn_up J₁ x.D₁ _)
  have memK : ∀ s, ∀ u ∈ Icc (0 : ℝ) 1, ∀ z, fl J₁ (fun t => (wh J₁ x.D₁ (x.c t)).run) s u = Φ z → z ∈ K := fun s u hu z e => by
    have e := N11_4Tfa.turn_inj J₁.e e
    have h : V z ∈ V '' (x.c (departSide J₁.e s)).trace := wh_trace J₁ x.D₁ _ ▸ ⟨u, hu, e⟩
    obtain ⟨w, hw, e⟩ := h
    have : w = z := by rw [← up_dn J₁ x.D₁ w, show dn J₁ x.D₁ w = dn J₁ x.D₁ z from e, up_dn]
    exact mem_iUnion.2 ⟨_, this ▸ hw⟩
  have Kmem : ∀ z ∈ K, ∃ s, ∃ u ∈ Icc (0 : ℝ) 1, fl J₁ (fun t => (wh J₁ x.D₁ (x.c t)).run) s u = Φ z := fun z hz => by
    obtain ⟨t, hz⟩ := mem_iUnion.1 hz
    have h : V z ∈ (wh J₁ x.D₁ (x.c t)).trace := wh_trace J₁ x.D₁ _ ▸ ⟨z, hz, rfl⟩
    obtain ⟨u, hu, e⟩ := h
    have hs : ∃ s, departSide J₁.e s = t := by
      unfold departSide
      cases J₁.e
      · exact ⟨t, rfl⟩
      · exact ⟨t.opp, by cases t <;> rfl⟩
    obtain ⟨s, rfl⟩ := hs
    exact ⟨s, u, hu, congrArg J₁.e.turn e⟩
  -- the window
  have win : ∀ z ∈ half, ‖value (Φ z)‖ ≤ Real.exp (11 * J₁.L) → z ∈ N11_4Tfg.window J₁ x.D₁ := fun z hz h => by
    refine lev_window hJ x.D₁ (mem_up.2 (cap_lev hL (by norm_num) (⟨fun e => ?_, h⟩ : dn J₁ x.D₁ z ∈ cap J₁ 11)))
    exact N17_2Comp.pole_not_mem_half (by rw [← (turn_pole_iff J₁).2 e]; exact hΦh.2 hz)
  have winG : ∀ w ∈ withRails, G w ∈ N11_4Tfg.window J₁ x.D₁ := fun w hw =>
    lev_window hJ x.D₁ ⟨_, cap_lev hL (by norm_num) (S.gate_cap (rails_full hw)), rfl⟩
  -- the parts of the half plane off the flanks and the gate
  have inG : ∀ w ∈ rect, G w ∈ half \ K := fun w hw => by
    refine ⟨up_half.2 (Setup.dom_half (S.gate_dom hw)), fun k => ?_⟩
    obtain ⟨s, u, hu, e⟩ := Kmem _ k
    exact P.ring.off w hw s u hu (e.trans (hΦG w)).symm
  have injG : InjOn G withRails := fun z hz w hw e => P.ring.fi hz hw (by rw [← hΦG, ← hΦG, e])
  have offG : ∀ w ∈ rect, w.re ≠ 0 → G w ∈ N11_4Tfg.offGate x G := fun w hw h0 => by
    refine ⟨(inG w hw).1, fun k => k.elim (inG w hw).2 ?_⟩
    rintro ⟨z, hz, e⟩
    exact h0 (injG (N11_4Tfr.trans_sub hz) (rect_rails hw) e ▸ hz.2)
  have part : ∀ w, IsPreconnected (Φ '' connectedComponentIn (N11_4Tfg.offGate x G) (G w)) ∧ Φ '' connectedComponentIn (N11_4Tfg.offGate x G) (G w) ⊆ half ∧
      Disjoint (Φ '' connectedComponentIn (N11_4Tfg.offGate x G) (G w)) (((J₁.e.turn ∘ f) ∘ γ) '' transverse) ∧
      ∀ s, ∀ u ∈ Icc (0 : ℝ) 1, fl J₁ (fun t => (wh J₁ x.D₁ (x.c t)).run) s u ∉ Φ '' connectedComponentIn (N11_4Tfg.offGate x G) (G w) := fun w => by
    have hs : connectedComponentIn (N11_4Tfg.offGate x G) (G w) ⊆ N11_4Tfg.offGate x G := connectedComponentIn_subset _ _
    refine ⟨isPreconnected_connectedComponentIn.image _ hΦc.continuousOn, ?_, disjoint_left.2 ?_, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩; exact hΦh.2 (hs hz).1
    · rintro _ ⟨z, hz, rfl⟩ ⟨v, hv, e⟩
      exact (hs hz).2 (Or.inr ⟨v, hv, hΦi ((hΦG v).trans e)⟩)
    · rintro s u hu ⟨z, hz, e⟩
      exact (hs hz).2 (Or.inl (memK s u hu z e.symm))
  have m1 := N11_4Tfr.mid_lo
  have m2 := N11_4Tfr.mid_hi
  -- the box
  have boxD : ∀ z ∈ midArea J₁ κ x ∩ x.d.region, z ∈ half \ K := fun z hz => by
    obtain ⟨w, -, e⟩ := ok.region
    have h : z ∈ half \ (K ∪ x.P.trace) := connectedComponentIn_subset _ _ (e ▸ hz.2)
    exact ⟨h.1, fun k => h.2 (Or.inl k)⟩
  have seat : midArea J₁ κ x ∩ x.d.region ⊆ connectedComponentIn ((half \ K) ∩ N11_4Tfg.window J₁ x.D₁) (G ⟨-2, 1/2⟩) := fun z hz => by
    have h2 : V z ∈ lev J₁ 2 := mem_up.1 (R.boxNear hz.1)
    have h6 : V z ∈ lev J₁ 6 := lev_mono hL (by norm_num) h2
    have hd : V z ∈ dom J₁ ∅ (keyArcs J₁ x) := mem_up.1 (hI z hz ⟨mem_connectedComponentIn (boxD z hz), mem_up.2 h6⟩)
    obtain ⟨Y, y1, y2, y3, y4, y5, y6⟩ := P.seat (p := Φ z) (mem_turn.2 hd) ((mem_lev J₁).1 h6).2
    set Ψ : SphereMap := fun w => U (J₁.e.turn w) with hΨ
    have hΨc : Continuous Ψ := (up_cont _ _).comp (N11_4Rfl.turn_cont _)
    have ΨΦ : ∀ w, Ψ (Φ w) = w := fun w => by show U (J₁.e.turn (J₁.e.turn (V w))) = w; rw [N11_4Tfa.turn_turn]; exact up_dn _ _ _
    have ΦΨ : ∀ w, Φ (Ψ w) = w := fun w => by show J₁.e.turn (dn J₁ x.D₁ (up J₁ x.D₁ (J₁.e.turn w))) = w; rw [dn_up, N11_4Tfa.turn_turn]
    have hG' : G ⟨-2, 1/2⟩ ∈ Ψ '' Y := ⟨_, y6, by rw [← hΦG, ΨΦ]⟩
    refine (y1.image _ hΨc.continuousOn).subset_connectedComponentIn hG' ?_ ⟨_, y5, ΨΦ z⟩
    rintro _ ⟨w, hw, rfl⟩
    have hh : Ψ w ∈ half := hΦh.1 (by rw [ΦΨ]; exact y2 hw)
    refine ⟨⟨hh, fun k => ?_⟩, win _ hh (by rw [ΦΨ]; exact y4 w hw)⟩
    obtain ⟨s, u, hu, e⟩ := Kmem _ k
    rw [ΦΨ] at e
    exact y3 s u hu (e ▸ hw)
  refine ⟨?_, injG, ?_, fun w hw => ?_, ?_, ?_, ?_, ?_, seat, R.boxOff, R.late, fun m hm => ?_⟩
  · exact (up_cont _ _).comp_continuousOn (S.gate_cont.mono rails_full)
  · rintro _ ⟨w, hw, rfl⟩; exact inG w hw
  · obtain ⟨t, h⟩ := S.rail_front hw
    exact ⟨t, R.trimmed t ⟨_, h, rfl⟩⟩
  · rintro _ ⟨w, hw, rfl⟩; exact winG w hw
  · obtain ⟨O, -, h1, h2⟩ := R.hull
    rw [disjoint_left]
    rintro _ ⟨w, hw, rfl⟩ h
    have hc : G w ∈ closure half := N11_4Tff.dil_cl (Real.exp_pos _) (gate_cl S (rails_full hw))
    exact S.gate_N (rails_full hw) (up_mem.1 (h2 ⟨h1 h, hc⟩))
  · obtain ⟨O, hO, h1, h2⟩ := R.hull
    rw [disjoint_left]
    intro z hz h
    obtain ⟨y, hyO, hy⟩ := mem_closure_iff.1 hz O hO (h1 h)
    have hs := connectedComponentIn_subset _ _ hy
    have hN : V y ∈ N := mem_up.1 (h2 ⟨hyO, subset_closure hs.1⟩)
    obtain ⟨b₀, hb⟩ := boxPt (J₀ := J₀) ok
    have e1 : connectedComponentIn (half \ K) (G ⟨-2, 1/2⟩) = connectedComponentIn (half \ K) b₀ :=
      connectedComponentIn_eq (connectedComponentIn_mono _ inter_subset_left (seat hb))
    have h3 : y ∈ connectedComponentIn (half \ K) b₀ := e1 ▸ connectedComponentIn_mono _ (show N11_4Tfg.offGate x G ⊆ half \ K from fun _ h => ⟨h.1, fun k => h.2 (Or.inl k)⟩) hy
    have h4 : V y ∈ dom J₁ ∅ (keyArcs J₁ x) := mem_up.1 (hI b₀ hb ⟨h3, mem_up.2 (lev_mono hL (by norm_num) (hF.near hN))⟩)
    obtain ⟨p1, p2, p3, p4⟩ := part ⟨-2, 1/2⟩
    have hc := P.closes p1 p2 p3 p4 ⟨_, mem_connectedComponentIn (offG _ m1.1 (ne_of_lt m1.2)), hΦG _⟩
    have hy' : Φ y ∈ Φ '' connectedComponentIn (N11_4Tfg.offGate x G) (G ⟨-2, 1/2⟩) := ⟨y, hy, rfl⟩
    exact disjoint_left.1 hc ⟨hy', mem_turn.2 h4⟩ (mem_turn.2 hN)
  · obtain ⟨p1, p2, p3, p4⟩ := part ⟨2, 1/2⟩
    have h := P.cap p1 p2 p3 p4 ⟨_, mem_connectedComponentIn (offG _ m2.1 (ne_of_gt m2.2)), hΦG _⟩
    exact fun z hz => win z (connectedComponentIn_subset _ _ hz).1 (P.ring.ins_rad (h ⟨z, hz, rfl⟩))
  · rw [disjoint_left]
    rintro _ h ⟨w, hw, rfl⟩
    exact S.no_str (rails_full hw) (up_mem.1 (R.arcs m hm ⟨h, _, cap_lev hL (by norm_num) (S.gate_cap (rails_full hw)), rfl⟩))

end

end IGBlueprint.Lib.N11_4Tfe
