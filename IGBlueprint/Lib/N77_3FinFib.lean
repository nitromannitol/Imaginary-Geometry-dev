import IGBlueprint.Lib.N77_3FinInn
import IGBlueprint.Lib.N13_2FinWk

/-!
# Node 77.3: the second stop, for a fixed first path

`fibre`: fix the path up to the first stop. The path between the two stops, on the event that it stays in the open
half-plane, has the null events of the chord without weights in the domain between the two retained paths.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical Real

namespace IGBlueprint.Lib.N77_3Fin

open IGBlueprint IGBlueprint.Lib.StrongMarkov
open IGBlueprint.Lib.N13_1Fin (Sem Fine kor_shut kor_zero kor_pole kor_half exch_half)
open IGBlueprint.Lib.N7_3Fin (map_facts)
open IGBlueprint.Lib.N17_2Chart (mem_half pt_zero_mem pole_mem)
open IGBlueprint.Lib.N8_1Fin (fold continuous_fold fold_mem fold_eq)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

/-- The second stop is met by the rest `t` of the path, at an interior point which is not the tip of `b`. -/
def Ev (T : PrefixStop) (b t : Curve) : Prop :=
  t.rev ∈ T.hits ∧ (T.cut t.rev).finish ∈ half ∧ (T.cut t.rev).finish ≠ b.finish

/-- The part of `t` before the second stop. -/
def mid (T : PrefixStop) (t : Curve) : Curve := (T.tail t.rev).rev

namespace Sup

variable {k : ℝ} {w : Word} {b : Curve} {T : PrefixStop}

theorem c0_prefix {Y : Curve} (h : Y.start = pt 0) : c0.Prefix Y := by
  refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
  refine Eq.trans (N5_2.ofFun_congr fun s hs => ?_) (N42_1Fin.ofFun_run c0)
  simp only [zero_add, sub_zero, zero_mul]
  exact (show Y.run 0 = pt 0 from h).trans (N42_1Fin.const_run (pt 0) s hs).symm

/-- The two parts of the image of a path. -/
theorem parts_facts {C : Curve} (hC : C.Simple) {x : ℝ} (hx : x ∈ unitInterval) (hne : (C.part 0 x).finish ≠ C.finish) :
    (C.part x 1).Simple ∧ (C.part x 1).trace ∩ (C.part 0 x).trace ⊆ {(C.part 0 x).finish} ∧
      (C.part x 1).trace ⊆ C.trace ∧ C.finish ∉ (C.part 0 x).trace := by
  rw [N1_1J.part_finish] at hne ⊢
  have hx1 : x < 1 := lt_of_le_of_ne hx.2 fun e => hne (by rw [e]; rfl)
  rw [N15_1.trace_part C le_rfl hx.1 hx.2, N15_1.trace_part C hx.1 hx.2 le_rfl]
  refine ⟨N4_5B.simple_part hC hx.1 hx1 le_rfl, ?_, image_mono (Icc_subset_Icc_left hx.1), ?_⟩
  · rintro _ ⟨⟨s, hs, rfl⟩, ⟨s', hs', e⟩⟩
    have h1 := hC ⟨hs'.1, hs'.2.trans hx.2⟩ ⟨hx.1.trans hs.1, hs.2⟩ e
    have h2 : s = x := le_antisymm (h1 ▸ hs'.2) hs.1
    rw [h2]; rfl
  · rintro ⟨s, hs, e⟩
    have := hC ⟨hs.1, hs.2.trans hx.2⟩ ⟨zero_le_one, le_rfl⟩ e
    linarith [hs.2]

/-- **The second stop, for a fixed first path.** -/
theorem fibre (hk4 : flowing k) (hb : Cut w b) (hbh : b.finish ∈ half) (h1 : (segWord w b).atMostOne) (hT : T.Valid)
    (hA : ∀ᵐ Z ∂chordal k (segWord w b), (Z.map (segChart b)).Simple ∧
      (Z.map (segChart b)).trace ∩ b.trace ⊆ {b.finish})
    {N : Set (Curve × Curve)} (hN : MeasurableSet N) :
    (∀ᵐ Z ∂chordal k (segWord w b), Ev T b (Z.map (segChart b)) → (mid T (Z.map (segChart b))).openTrace ⊆ half →
        (T.cut (Z.map (segChart b)).rev, mid T (Z.map (segChart b))) ∈ N) ↔
      ∀ᵐ Z ∂chordal k (segWord w b), Ev T b (Z.map (segChart b)) →
        Tips (b, T.cut (Z.map (segChart b)).rev) ∧ ∃ ψ, Dom (b, T.cut (Z.map (segChart b)).rev) ψ ∧
          ∀ᵐ x ∂chordal k .bare, (T.cut (Z.map (segChart b)).rev, x.map ψ) ∈ N := by
  have hk : ordinary k := ⟨hk4.1, hk4.2.le⟩
  obtain ⟨U, hU, hfU⟩ := hb.chart
  set f := segChart b with hf₀
  have hf : Fine f := low_fine hb.simple hbh hb.pole hU hfU
  obtain ⟨hu, hu0, -⟩ := hb.word hbh
  set u := segWord w b with hu₀
  have hv := N7_1K.legal_check hu
  set g : SphereMap := f ∘ exchange with hg
  have hgf : Fine g := hf.comp Fine.exch
  set gf : SphereMap := g ∘ fold with hgf₀
  have hgc : Continuous gf := N13_2Fin.cont_fold hgf.cont
  have hge : ∀ {p : Sph}, p ∈ closure half → gf p = g p := fun {p} hp => by
    show g (fold p) = g p; rw [fold_eq hp]
  have hgm : ∀ {c : Curve}, c.trace ⊆ closure half → c.map gf = c.map g := fun {c} hc => N13_2Fin.map_fold hc
  have hg0 : g (pt 0) = pole := by show f (exchange (pt 0)) = _; rw [N7_1C.exchange_zero, hfU.2.2]
  have hg1 : g pole = b.finish := by show f (exchange pole) = _; rw [N17_2Ends.exchange_pole, hfU.2.1]
  have hgU : g '' half = U := by rw [hg, image_comp, exch_half]; exact hfU.1.1.2.2.1.image_eq
  have hbS : IsClosed b.trace := trace_shut b
  set S := pull gf T with hS₀
  have hS : S.Valid := pull_valid hgc hT
  -- the reversed path
  have flip : ∀ P : Curve → Prop, (∀ᵐ Z ∂chordal k u, P (Z.map f)) ↔ ∀ᵐ Y ∂chordal k u.check, P ((changeEnds Y).map f) := by
    intro P
    have := rev_iff hk4 hu h1 (P := fun c => P ((changeEnds c).map f))
    simpa only [N6_5Fin.changeEnds_invol] using this
  have hY : ∀ᵐ Y ∂chordal k u.check, N5_3Fin.Good Y ∧ (changeEnds Y).map f = (Y.map gf).rev ∧ (Y.map gf).Simple ∧
      (Y.map gf).trace ∩ b.trace ⊆ {b.finish} ∧ (Y.map gf).finish = b.finish := by
    filter_upwards [N5_3Fin.legal_good hk hv, (flip fun t => t.Simple ∧ t.trace ∩ b.trace ⊆ {b.finish}).1 hA] with Y a1 a2
    have hc := a1.2.2.2
    have e : (changeEnds Y).map f = (Y.map gf).rev := by
      show (Y.rev.map exchange).map f = _
      rw [map_two (sub_rev hc) Fine.exch hf, hgm hc, map_rev (hgf.cont.mono hc)]
    rw [e] at a2
    refine ⟨a1, e, ?_, ?_, ?_⟩
    · have := N14_1.simple_rev a2.1
      rwa [N14_1.rev_rev_curve] at this
    · have := a2.2
      rwa [N14_1.trace_rev_eq] at this
    · rw [hgm hc, (map_facts hc hgf.cont).2.1, show Y.finish = pole from a1.2.2.1, hg1]
  rw [flip fun t => Ev T b t → (mid T t).openTrace ⊆ half → (T.cut t.rev, mid T t) ∈ N,
    flip fun t => Ev T b t → Tips (b, T.cut t.rev) ∧ ∃ ψ, Dom (b, T.cut t.rev) ψ ∧
      ∀ᵐ x ∂chordal k .bare, (T.cut t.rev, x.map ψ) ∈ N]
  by_cases hc0 : c0 ∈ S.hits
  · -- the stop is met at once
    have hno : ∀ᵐ Y ∂chordal k u.check, ¬ Ev T b ((changeEnds Y).map f) := by
      filter_upwards [hY] with Y a hE
      obtain ⟨a1, a2, -⟩ := a
      rw [a2] at hE
      have h2 := hE.2.1
      rw [N14_1.rev_rev_curve] at h2
      have h3 : (c0.map gf).Prefix (Y.map gf) := N11_1Rep.prefix_map (c0_prefix a1.2.1) hgc.continuousOn
      obtain ⟨h4, h5⟩ := hT.2.2 _ hc0
      rw [(h5 _ (prefix_trans h4 h3)).2] at h2
      have h6 : (T.cut (c0.map gf)).finish ∈ (c0.map gf).trace := N11_1Rep.prefix_sub h4 ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
      have h7 : c0.trace ⊆ {pt 0} := by
        rintro _ ⟨s, hs, rfl⟩; exact N42_1Fin.const_run (pt 0) s hs
      rw [hgm (h7.trans (singleton_subset_iff.2 pt_zero_mem)),
        (map_facts (h7.trans (singleton_subset_iff.2 pt_zero_mem)) hgf.cont).2.2] at h6
      obtain ⟨p, hp, e⟩ := h6
      rw [mem_singleton_iff.1 (h7 hp), hg0] at e
      rw [hgm (h7.trans (singleton_subset_iff.2 pt_zero_mem))] at h2
      exact N17_2Comp.pole_not_mem_half (e ▸ h2)
    exact ⟨fun _ => hno.mono fun Y h h' => absurd h' h, fun _ => hno.mono fun Y h h' => absurd h' h⟩
  -- the event in terms of the pulled stop
  have hEv : ∀ᵐ Y ∂chordal k u.check, Ev T b ((changeEnds Y).map f) ↔
      Y ∈ S.live ∧ ((S.cut Y).map gf).finish ∈ half ∧ ((S.cut Y).map gf).finish ≠ b.finish := by
    filter_upwards [hY] with Y a
    obtain ⟨a1, a2, a3, a4, a5⟩ := a
    unfold Ev
    rw [a2, N14_1.rev_rev_curve]
    constructor
    · rintro ⟨h2, h3, h4⟩
      have h5 : Y ∈ S.hits := h2
      rw [pull_cut hgc hT h5]
      refine ⟨⟨h5, fun e => h4 ?_⟩, h3, h4⟩
      rw [← pull_cut hgc hT h5, show S.cut Y = Y from e, a5]
    · rintro ⟨h2, h3, h4⟩
      rw [pull_cut hgc hT h2.1] at h3 h4
      exact ⟨h2.1, h3, h4⟩
  set Q : Set (Curve × Curve) := {z | (z.1.map gf).finish ∈ half → (z.1.map gf).finish ≠ b.finish →
    ((z.2.map gf).rev).openTrace ⊆ half → (z.1.map gf, (z.2.map gf).rev) ∈ N} with hQ
  have hbs : BorelSpace Sph := ⟨rfl⟩
  have mg : Measurable fun c : Curve => c.map gf := (N17_2Chart.continuous_mapCurve hgc).measurable
  have hQm : MeasurableSet Q := by
    have m1 : Measurable fun z : Curve × Curve => (z.1.map gf).finish := (N1_1.measurable_run 1).comp (mg.comp measurable_fst)
    have m2 : Measurable fun z : Curve × Curve => (z.2.map gf).rev :=
      N17_2Rev.continuous_rev.measurable.comp (mg.comp measurable_snd)
    exact (m1 N17_2Far.isOpen_half.measurableSet).imp ((isClosed_singleton.measurableSet.preimage m1).compl.imp
      ((m2 (meas_open N17_2Far.isOpen_half)).imp (((mg.comp measurable_fst).prodMk m2) hN)))
  have step1 : (∀ᵐ Y ∂chordal k u.check, Ev T b ((changeEnds Y).map f) → (mid T ((changeEnds Y).map f)).openTrace ⊆ half →
      (T.cut ((changeEnds Y).map f).rev, mid T ((changeEnds Y).map f)) ∈ N) ↔
      ∀ᵐ Y ∂chordal k u.check, Y ∈ S.live → (S.cut Y, S.tail Y) ∈ Q := by
    refine eventually_congr ?_
    filter_upwards [hY, hEv] with Y a e
    obtain ⟨a1, a2, a3, a4, a5⟩ := a
    rw [e, a2]
    unfold mid
    rw [N14_1.rev_rev_curve]
    constructor
    · intro h hl h3 h4 h5
      have := h ⟨hl, h3, h4⟩
      rw [← pull_cut hgc hT hl.1, ← pull_tail hgc hT hl.1 a1.1 a3] at this
      exact this h5
    · rintro h ⟨hl, h3, h4⟩
      rw [← pull_cut hgc hT hl.1, ← pull_tail hgc hT hl.1 a1.1 a3]
      exact h hl h3 h4
  rw [step1, restart_ae hk hv hS hc0 hQm]
  -- what is known after the restart
  have hfwd := restart_fwd hk hv hS hc0 (Q := fun d t => d.trace ⊆ closure half ∧ ((d.map gf).finish ≠ b.finish →
      (t.map gf).Simple ∧ (t.map gf).trace ∩ kept (b, d.map gf) ⊆ {b.finish, (d.map gf).finish} ∧
        (d.map gf).finish ∉ b.trace ∧ b.finish ∉ (d.map gf).trace)) (by
    filter_upwards [hY] with Y a hl
    obtain ⟨a1, a2, a3, a4, a5⟩ := a
    obtain ⟨t, ht, e1, e2⟩ := live_cut hS hc0 a1 hl
    have ht' : t ∈ unitInterval := ⟨ht.1.le, ht.2.le⟩
    refine ⟨by rw [e1]; exact (N11_1Rep.prefix_sub ⟨t, ht', rfl⟩).trans a1.2.2.2, fun hne => ?_⟩
    obtain ⟨x, hx, e3, e4⟩ := map_split (c := Y) (F := gf) hgc.continuousOn ht'
    rw [e1, e3] at hne ⊢
    rw [e2, e4]
    rw [← a5] at hne
    obtain ⟨p1, p2, p3, p4⟩ := parts_facts a3 hx hne
    refine ⟨p1, ?_, fun h => ?_, a5 ▸ p4⟩
    · rintro p ⟨h2, h3 | h3⟩
      · exact .inl (a4 ⟨p3 h2, h3⟩)
      · exact .inr (p2 ⟨h2, h3⟩)
    · have h2 : ((Y.map gf).part 0 x).finish ∈ (Y.map gf).trace := by
        rw [N1_1J.part_finish]; exact ⟨x, hx, rfl⟩
      exact hne ((a4 ⟨h2, h⟩).trans a5.symm))
  refine eventually_congr ?_
  filter_upwards [hY, hEv, hfwd] with Y a e hfw
  obtain ⟨a1, a2, a3, a4, a5⟩ := a
  rw [e]
  by_cases hl : Y ∈ S.live
  swap
  · exact ⟨fun _ h => absurd h.1 hl, fun _ h => absurd h hl⟩
  by_cases htip : ((S.cut Y).map gf).finish ∈ half ∧ ((S.cut Y).map gf).finish ≠ b.finish
  swap
  · refine ⟨fun _ h => absurd h.2 htip, fun _ _ => .of_forall fun X h3 h4 => absurd ⟨h3, h4⟩ htip⟩
  obtain ⟨t1, t2⟩ := htip
  obtain ⟨hcut, hae⟩ := hfw hl
  have e0 : T.cut ((changeEnds Y).map f).rev = (S.cut Y).map gf := by
    rw [a2, N14_1.rev_rev_curve, pull_cut hgc hT hl.1]
  rw [e0]
  set d := S.cut Y with hd
  have hP : IsProbabilityMeasure (chordal k (segWord u.check d)) := by
    by_cases h : d.finish ∈ half
    · exact StageLaw.isProbabilityMeasure_chordal hk.1 (hcut.word h).1.1
    · exfalso
      obtain ⟨t, ht, e1, -⟩ := live_cut hS hc0 a1 hl
      have hdc : d.trace ⊆ closure half := by
        rw [hd, e1]; exact (N11_1Rep.prefix_sub ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩).trans a1.2.2.2
      obtain ⟨x, hx, e3, -⟩ := map_split (c := Y) (F := gf) hgc.continuousOn (x := t) ⟨ht.1.le, ht.2.le⟩
      have h5 : (d.map gf).finish ∉ b.trace := fun h6 => by
        rw [hd, e1, e3] at h6 t2
        have h2 : ((Y.map gf).part 0 x).finish ∈ (Y.map gf).trace := by
          rw [N1_1J.part_finish]; exact ⟨x, hx, rfl⟩
        exact t2 (a4 ⟨h2, h6⟩)
      refine h (fine_up hgf (A := half \ b.trace) (by rw [hgU]; exact hU) (hdc ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩) ?_)
      rw [← (map_facts hdc hgf.cont).2.1, ← hgm hdc]
      exact ⟨t1, h5⟩
  obtain ⟨X₀, hX₀⟩ := hae.exists
  have hdc := hX₀.1
  obtain ⟨-, -, h5, h6⟩ := hX₀.2 t2
  have hdh : d.finish ∈ half := by
    refine fine_up hgf (A := half \ b.trace) (by rw [hgU]; exact hU) (hdc ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩) ?_
    rw [← (map_facts hdc hgf.cont).2.1, ← hgm hdc]
    exact ⟨t1, h5⟩
  obtain ⟨U', hU', hhU⟩ := hcut.chart
  have hh : Fine (segChart d) := low_fine hcut.simple hdh hcut.pole hU' hhU
  obtain ⟨v1, v2, v3⟩ := hcut.word hdh
  have v4 : ∀ s, (segWord u.check d).total s = 0 := fun s => by
    rw [total_list, v3 s, ← total_list]
    have := total_check u s.opp
    rw [show s.opp.opp = s by cases s <;> rfl] at this
    rw [this, hu0]
  rw [hgm hdc] at t1 t2 h5 h6 ⊢
  have hXg := N5_3Fin.legal_good hk v1
  have hin := inner_iff hk4 hf hh hU hfU hdc hU' hhU v1 v2 v4 (by
    filter_upwards [hae, hXg] with X x1 x2
    obtain ⟨-, x3⟩ := x1
    rw [hgm hdc] at x3
    obtain ⟨x4, x5, -⟩ := x3 t2
    have hXc : (X.map (segChart d)).trace ⊆ closure half := by
      rw [(map_facts x2.2.2.2 hh.cont).2.2]
      rintro _ ⟨p, hp, rfl⟩
      exact hh.maps (x2.2.2.2 hp)
    rw [hgm hXc] at x4 x5
    exact ⟨x4, x5⟩) (N := {m | (d.map g, m) ∈ N})
  have hD : Dom (b, d.map g) (f ∘ exchange ∘ segChart d ∘ exchange) := dom_make hf hh hU hfU hdc hU' hhU
  have hTip : Tips (b, d.map g) := ⟨hb.simple, hbh, hb.pole, h6⟩
  have hl2 : (∀ᵐ X ∂chordal k (segWord u.check d), (d, X.map (segChart d)) ∈ Q) ↔
      ∀ᵐ X ∂chordal k (segWord u.check d), ((X.map (segChart d)).map g).rev.openTrace ⊆ half →
        (d.map g, ((X.map (segChart d)).map g).rev) ∈ N := by
    refine eventually_congr ?_
    filter_upwards [hXg] with X x2
    have hXc : (X.map (segChart d)).trace ⊆ closure half := by
      rw [(map_facts x2.2.2.2 hh.cont).2.2]
      rintro _ ⟨p, hp, rfl⟩
      exact hh.maps (x2.2.2.2 hp)
    show ((d.map gf).finish ∈ half → (d.map gf).finish ≠ b.finish → _ → _) ↔ _
    rw [hgm hdc, hgm hXc]
    exact ⟨fun h => h t1 t2, fun h _ _ => h⟩
  constructor
  · intro h _
    exact ⟨hTip, _, hD, hin.1 (hl2.1 (h hl))⟩
  · intro h _
    obtain ⟨-, ψ, hψ, h7⟩ := h ⟨hl, t1, t2⟩
    exact hl2.2 (hin.2 ((hψ.ae hk.1 hTip hD (N := {m | (d.map g, m) ∈ N}) (measurable_prodMk_left hN)).1 h7))

end Sup

end IGBlueprint.Lib.N77_3Fin
