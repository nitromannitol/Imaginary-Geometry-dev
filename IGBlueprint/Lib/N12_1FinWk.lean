import IGBlueprint.Lib.N12_1FinDbl
import IGBlueprint.Lib.N12_1FinBtw
import IGBlueprint.Lib.N12_1FinGl
import IGBlueprint.Lib.N12_1FinJ
import IGBlueprint.Lib.N9_4FinCnjB
import IGBlueprint.S12Data

/-!
# Node 12.1: the walks and the redraw

`wk_tt`: the walks drawn beside two middle paths with the same small stubs have the same trivial tail.
`rd_tt`: the same for the redraw between shields with the same small stubs.
(`IGBlueprint.S12` is used for its definitions only.)
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped Classical NNReal ENNReal

namespace IGBlueprint.Lib.N12_1Fin

open IGBlueprint
open IGBlueprint.Lib.N6_3 (stubSeq rad rad_pos)
open IGBlueprint.Lib.N9_3Fin (Cht cht_exchange Shield)
open IGBlueprint.Lib.N9_4Fin (rd wk GP Fam)
open IGBlueprint.Lib.N5_3Fin (Good)

variable {k : ℝ}

/-! ### Agreement of the stubs -/

theorem near_part {C : Curve} (hC : C.Simple) {a : ℝ} (h1 : 0 < a) (h2 : a ≤ 1) :
    Near C.start (C.part 0 a).trace C.trace := by
  have e : (C.part 0 a).trace = C.run '' Icc 0 a := N15_1.trace_part C le_rfl h1.le h2
  have hK : IsCompact (C.run '' Icc a 1) :=
    isCompact_Icc.image_of_continuousOn ((N1_2.continuousOn_run C).mono (Icc_subset_Icc_left h1.le))
  have e2 : C.trace = C.run '' Icc 0 a ∪ C.run '' Icc a 1 := by
    rw [← image_union, Icc_union_Icc_eq_Icc h1.le h2]; rfl
  rw [e, e2]
  refine (near_union hK.isClosed ?_).symm
  rintro ⟨t, ht, he⟩
  have := hC (⟨h1.le.trans ht.1, ht.2⟩ : t ∈ unitInterval) (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ unitInterval) he
  linarith [ht.1]

theorem prefix_near {b C : Curve} (hC : C.Simple) (hb : Curve.Nontrivial b) (h : b.Prefix C) :
    b.start = C.start ∧ Near C.start b.trace C.trace := by
  obtain ⟨t, ht, rfl⟩ := h
  refine ⟨N1_1J.part_start _ _ _, near_part hC (lt_of_le_of_ne ht.1 fun e => ?_) ht.2⟩
  subst e
  unfold Curve.Nontrivial at hb
  rw [N15_1.trace_part C le_rfl le_rfl zero_le_one, Icc_self, image_singleton] at hb
  exact not_nontrivial_singleton hb

/-- An agreement of nontrivial prefixes fixes the small stubs. -/
theorem rel_of_agree {C D : Curve} (hC : C.Simple) (hD : D.Simple) (h : C.initialAgreement D) : Rel stubSeq C D := by
  obtain ⟨b, hb, h1, h2⟩ := h
  obtain ⟨e1, n1⟩ := prefix_near hC hb h1
  obtain ⟨e2, n2⟩ := prefix_near hD hb h2
  have e : C.start = D.start := e1.symm.trans e2
  refine rel_of_near hC hD e (n1.symm.trans ?_)
  rw [e]; exact n2

theorem same_tw {C D : Curve} (hC : C.Simple) (hD : D.Simple) (h : SameStubs C D) : Rel tw C D :=
  rel_tw.2 ⟨rel_of_agree hC hD h.1, rel_of_agree (N14_1.simple_rev hC) (N14_1.simple_rev hD) h.2⟩

theorem tw_rev {C D : Curve} (h : Rel tw C D) : Rel tw C.rev D.rev := by
  obtain ⟨h1, h2⟩ := rel_tw.1 h
  exact rel_tw.2 ⟨h2, by rwa [N14_1.rev_rev_curve, N14_1.rev_rev_curve]⟩

theorem near2_of {C D : Curve} (hC : Good C) (hD : Good D) (h : Rel tw C D) : Near2 C.trace D.trace := by
  obtain ⟨h1, h2⟩ := rel_tw.1 h
  have n1 := (near_of_rel hC.1 hD.1 h1).2
  have n2 := (near_of_rel (N14_1.simple_rev hC.1) (N14_1.simple_rev hD.1) h2).2
  rw [hC.2.1] at n1
  rw [N31_6.start_rev, hC.2.2.1, N14_1.trace_rev_eq, N14_1.trace_rev_eq] at n2
  exact ⟨n1, n2⟩

theorem mat_of {C D : Curve} (hC : Good C) (hD : Good D) (h : Rel tw C D) : ∃ H : ℝ, 0 < H ∧ Mat H C D := by
  obtain ⟨n, hn⟩ := h
  have hr : rad n ≤ 1 := by
    unfold N6_3.rad
    rw [div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  exact exists_mat hC hD (rad_pos n) hr hn

/-- A curve whose reversal is a good chord. -/
theorem mat_of_rev {C D : Curve} (hC : Good C.rev) (hD : Good D.rev) (h : Rel tw C D) :
    ∃ H : ℝ, 0 < H ∧ Mat H C D := by
  obtain ⟨H, h1, h2⟩ := mat_of hC hD (tw_rev h)
  have h3 := h2.rev hC.1 hD.1
  rw [N14_1.rev_rev_curve, N14_1.rev_rev_curve] at h3
  exact ⟨H, h1, h3⟩

theorem mid_good {M : Curve} (h : Middle M) : Good M := ⟨h.2.1, h.1⟩

/-! ### The walks -/

theorem inside_ends (u : Wall) (q : Pocket) : (u.inSide q).bottom = u.bottom ∧ (u.inSide q).top = u.top := by
  refine ⟨rfl, ?_⟩
  rw [top_list, top_list]
  simp [Wall.inSide, List.map_map, Function.comp_def]

theorem buf_tt (hk : ordinary k) (s : Side) {u : Wall} (hu : u.valid) {M M' : Curve} (hM : Middle M)
    (hM' : Middle M') (h : Rel tw M M') : TT (two tw tw) (bufferedWalks k s u M) (bufferedWalks k s u M') := by
  have hn := near2_of (mid_good hM) (mid_good hM') h
  have a1 := middle_side hM s
  have a2 := middle_side hM' s
  have hid : Cht id := N7_3Fin.Emb.id.cht
  have hL : LC2 (incident M s.sign).chart (incident M' s.sign).chart := by
    have := Reg.lc2 hid hid (LC2.refl id) (middle_reg hM s) (middle_reg hM' s) (by simpa using hn.1)
      (by simpa using hn.2)
    simpa using this
  obtain ⟨b1, t1⟩ := inside_ends u (incident M s.sign)
  obtain ⟨b2, t2⟩ := inside_ends u (incident M' s.sign)
  exact walk_tt hk (N9_4Fin.inSide_valid hM hu) (N9_4Fin.inSide_valid hM' hu) (b1.trans b2.symm) (t1.trans t2.symm)
    ⟨a1.emb.cht, a1.ends.1, a1.ends.2⟩ ⟨a2.emb.cht, a2.ends.1, a2.ends.2⟩ hL

/-- The stubs of the walks. -/
abbrev twW := two (two tw tw) (two tw tw)

theorem flt_twW : Flt twW := (flt_tw.two flt_tw).two (flt_tw.two flt_tw)

/-- **The walks beside two middle paths with the same stubs.** -/
theorem wk_tt (hk : ordinary k) {p : Profile} (hp : p.valid) {M M' : Curve} (hM : Middle M)
    (hM' : Middle M') (h : Rel tw M M') : TT twW (wk k p M) (wk k p M') :=
  TT.prod (flt_tw.two flt_tw) (flt_tw.two flt_tw) (buf_tt hk .left (hp.1 _) hM hM' h)
    (buf_tt hk .right (hp.1 _) hM hM' h)

/-- The good walks. -/
def SW : Set Walks := {W | ∃ M, Middle M ∧ SafeWalks .left M W.1 ∧ SafeWalks .right M W.2}

theorem wk_good (hk : ordinary k) {p : Profile} (hp : p.valid) {M : Curve} (hM : Middle M) :
    ∀ᵐ W ∂wk k p M, W ∈ SW ∧ (M, shields W) ∈ GP := by
  have H := N9_4Fin.fam hk
  obtain ⟨p1, q1⟩ := H.safe .left (p.wall .left) M (hp.1 _) hM
  obtain ⟨p2, q2⟩ := H.safe .right (p.wall .right) M (hp.1 _) hM
  have a1 := Measure.quasiMeasurePreserving_fst (μ := bufferedWalks k .left (p.wall .left) M)
    (ν := bufferedWalks k .right (p.wall .right) M) |>.ae q1
  have a2 := Measure.quasiMeasurePreserving_snd (μ := bufferedWalks k .left (p.wall .left) M)
    (ν := bufferedWalks k .right (p.wall .right) M) |>.ae q2
  filter_upwards [a1, a2, N9_4Fin.wk_safe H hp hM] with W b1 b2 b3 using ⟨⟨M, hM, b1, b2⟩, b3⟩

/-! ### The redraw -/

theorem mid_image {f : SphereMap} (hf : ChF f) {c : Curve} (hc : Middle c) : Middle (c.map f) := by
  have hsub : c.trace ⊆ closure half := hc.1.2.2
  obtain ⟨m1, m2, m3⟩ := N7_3Fin.map_facts hsub hf.cht.cont
  obtain ⟨s1, s2⟩ := sc_map hf.cht (c := c) ⟨hc.2.1, hsub⟩
  have e1 : (c.map f).start = pt 0 := by rw [m1, hc.1.1, hf.zero]
  have e2 : (c.map f).finish = pole := by rw [m2, hc.1.2.1, hf.inf]
  refine ⟨⟨e1, e2, s2⟩, s1, fun x hx => ?_⟩
  rw [N9_3Fin.openTrace_simple s1, m3, e1, e2] at hx
  obtain ⟨⟨y, hy, rfl⟩, hn⟩ := hx
  refine hf.cht.up (hc.2.2 ?_)
  rw [N9_3Fin.openTrace_simple hc.2.1]
  refine ⟨hy, ?_⟩
  rintro (h | h)
  · exact hn (.inl (by rw [h, hc.1.1, hf.zero]))
  · exact hn (.inr (by rw [show y = c.finish from h, hc.1.2.1, hf.inf]; rfl))

/-- The data of a redraw. -/
structure Rdr (k : ℝ) (P : Measure Curve) (f : SphereMap) : Prop where
  fix : ChF f
  eq : P = inChart f (adjLaw k (avoid k) (avoid k))

theorem Rdr.mid (hk : ordinary k) {P : Measure Curve} {f : SphereMap} (h : Rdr k P f) : ∀ᵐ c ∂P, Middle c := by
  have ha : ∀ᵐ c ∂adjLaw k (avoid k) (avoid k), Middle c := N9_4Fin.adj_mid hk
  rw [h.eq, law_cf f (ha.mono fun c hc => hc.1.2.2)]
  unfold inChart
  refine (ae_map_iff (measurable_cf h.fix.cht).aemeasurable N9_4Fin.measurableSet_middle).2 ?_
  filter_upwards [ha] with c hc
  rw [cf_map f hc.1.2.2]
  exact mid_image h.fix hc

theorem Rdr.tt (hk : ordinary k) {P P' : Measure Curve} {f f' : SphereMap} (h : Rdr k P f) (h' : Rdr k P' f')
    (hL : LC2 f f') : TT tw P P' := by
  have ha : ∀ᵐ c ∂adjLaw k (avoid k) (avoid k), Middle c := N9_4Fin.adj_mid hk
  rw [h.eq, h'.eq, law_cf f (ha.mono fun c hc => hc.1.2.2), law_cf f' (ha.mono fun c hc => hc.1.2.2)]
  exact chart_tt hk h.fix.cht h'.fix.cht hL (crit_ref (s := .left) hk) (crit_ref (s := .left) hk)

/-- **The redraw between shields with the same stubs.** -/
theorem rd_tt (hk : ordinary k) {S T : Shields} {M M' : Curve} (hS : (M, S) ∈ GP) (hT : (M', T) ∈ GP)
    (h1 : Rel tw S.1 T.1) (h2 : Rel tw S.2 T.2) :
    TT tw (rd k S) (rd k T) ∧ (∀ᵐ c ∂rd k S, Middle c) := by
  obtain ⟨⟨hM, a1⟩, ⟨-, a2⟩⟩ := hS
  obtain ⟨⟨hM', a1'⟩, ⟨-, a2'⟩⟩ := hT
  obtain ⟨f, f', c1, c2, hL, z1, z2, z3, z4, e1, e2⟩ := shield_lc hk hM a1 a2 hM' a1' a2'
    (near2_of ⟨a1.simple, a1.chord⟩ ⟨a1'.simple, a1'.chord⟩ h1)
    (near2_of ⟨a2.simple, a2.chord⟩ ⟨a2'.simple, a2'.chord⟩ h2)
  have r1 : Rdr k (rd k S) f := ⟨⟨c1, z1, z2⟩, e1⟩
  have r2 : Rdr k (rd k T) f' := ⟨⟨c2, z3, z4⟩, e2⟩
  exact ⟨r1.tt hk r2 hL, r1.mid hk⟩

theorem usable_gp {S : Shields} (h : usable S) : ∃ M, (M, S) ∈ GP := by
  obtain ⟨M, hM, a1, a2⟩ := usable_shields h
  exact ⟨M, ⟨hM, a1⟩, ⟨hM, a2⟩⟩

theorem shields_rel {W W' : Walks} (h : Rel twW W W') :
    Rel tw (shields W).1 (shields W').1 ∧ Rel tw (shields W).2 (shields W').2 := by
  obtain ⟨h1, h2⟩ := (rel_two (flt_tw.two flt_tw) (flt_tw.two flt_tw)).1 h
  exact ⟨tw_rev ((rel_two flt_tw flt_tw).1 h1).2, tw_rev ((rel_two flt_tw flt_tw).1 h2).2⟩

/-- The redraw after walks with the same stubs. -/
theorem rd_walk (hk : ordinary k) {W W' : Walks} (hW : ∃ M, (M, shields W) ∈ GP) (hW' : ∃ M, (M, shields W') ∈ GP)
    (h : Rel twW W W') : TT tw (rd k (shields W)) (rd k (shields W')) := by
  obtain ⟨M, hM⟩ := hW
  obtain ⟨M', hM'⟩ := hW'
  obtain ⟨h1, h2⟩ := shields_rel h
  exact (rd_tt hk hM hM' h1 h2).1

end IGBlueprint.Lib.N12_1Fin
