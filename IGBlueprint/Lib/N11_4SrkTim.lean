import IGBlueprint.Lib.N11_4SrkOrd
import IGBlueprint.Lib.N11_4ShbPrg
import IGBlueprint.Lib.N11_4GeoMember

/-! # Node 11.4, `ProgStep`: the first time on the dead flank or at the gate of the other end

One fair walk `c` which meets the flank in order, with its arc `C = Φ.arc c`. `dd`: the times of the arc at which it is on the flank where the wall is not positive.
`seen`: a point of the arc on the flank or on the wall is a point `fp r`, `0 < r`. `early`: **in the window of an end without a box the arc is on the dead flank already
before.** `first_time`: there is a first time in `V b` or on the dead flank. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Srk
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sdg
open IGBlueprint.Lib.N7_3Fin (realPt_mem map_facts)
open IGBlueprint.Lib.N11_4Sch (fp wal_mem)
open IGBlueprint.Lib.N11_4Sdm (wnd wal)
open IGBlueprint.Lib.N11_4Shb (Spot pre_sub pre_start thr_pre arc_start rest_start simple_nt lc_pos gate_wnd wnd_dj)
open IGBlueprint.Lib.N11_4Shm (Fair lane flank fp_cont)
open IGBlueprint.Lib.N9_3Fin (Rim)
open IGBlueprint.Lib.N11_4Sdp (Lane eta)
open IGBlueprint.Lib.N7_3Fin (trace_join)
open IGBlueprint.Lib.N11_4Sdj (Geo Before act_box act_flat act_twin V_flat V_twin fst₁ all_times first_before first_test read_chord firstTest_iff)

local notation "I" => unitInterval

variable {A : Scheme} {Φ : Strand A} {x y c : Curve} {w : Wall} {φ : SphereMap} {Dm : ℝ} {n : ℕ} {B : ℝ}

/-- One walk with what is known of it. -/
structure Wk (Φ : Strand A) (n : ℕ) (B : ℝ) (x y : Curve) (w : Wall) (φ : SphereMap) (c : Curve) : Prop where
  sp : Spot Φ n B x y w φ
  fair : Fair x (sd Φ) w φ c
  ord : InOrder (sd Φ) φ c
  mid : Φ.Mid y c

/-- The dead points of the flank. -/
def Dd (Φ : Strand A) (w : Wall) (φ : SphereMap) (q : Sph) : Prop := ∃ r : ℝ, 0 < r ∧ q = fp (sd Φ) φ r ∧ w.val r ≤ 0

/-- The times of the arc in the walk. -/
theorem clock (S : N11_4Sch.Site Φ Dm) (W : Wk Φ n B x y w φ c) : ∃ a ∈ I, 0 < a ∧ a < 1 ∧ Φ.path c = c.part 0 a ∧ (Φ.arc c).Prefix (c.part a 1) ∧
    ∃ θ : ℝ → ℝ, MonotoneOn θ I ∧ MapsTo θ I (Icc a 1) ∧ ∀ u ∈ I, (Φ.arc c).run u = c.run (θ u) := by
  have hs := W.fair.simple
  have I1 : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  obtain ⟨a, ha, e⟩ := thr_pre c (Φ.W Φ.a)
  have e : Φ.path c = c.part 0 a := e.symm
  have eX : c.after (Φ.path c) = c.part a 1 := by rw [e]; exact N1_1.after_part c ha (lc_pos (simple_nt hs))
  have hC : (Φ.arc c).Prefix (c.part a 1) := by rw [← eX]; exact thr_pre _ _
  have a0 : 0 < a := by
    refine lt_of_le_of_ne ha.1 fun h => N11_4Shm.tip_W S.geo ?_
    have h1 := W.mid.dep.hit
    rw [e, N1_1J.part_finish, ← h] at h1
    have h2 : c.run 0 = Φ.a.turn (pt 0) := W.fair.start.trans (lane W.sp.bef W.sp.mid.1 W.sp.bd.bed).launch
    rwa [h2] at h1
  have a1 : a < 1 := by
    refine lt_of_le_of_ne ha.2 fun h => ?_
    have h1 : (Φ.arc c).trace ⊆ {c.run 1} := (pre_sub hC).trans (by rw [h, N15_1.trace_part c zero_le_one le_rfl le_rfl, Icc_self, image_singleton])
    exact not_nontrivial_iff.2 (subsingleton_singleton.anti h1) (simple_nt W.mid.simple)
  refine ⟨a, ha, a0, a1, e, hC, ?_⟩
  obtain ⟨b, hb, eb⟩ := hC
  obtain ⟨θ, m, mI, -, r⟩ := N11_4Me.run_part hs ha I1 a1
  have hbu : ∀ u ∈ I, b * u ∈ I := fun u hu => unitInterval.mul_mem hb hu
  refine ⟨fun u => a + (1 - a) * θ (b * u), fun u hu v hv h => ?_, fun u hu => ?_, fun u hu => ?_⟩
  · have := m.monotoneOn (hbu u hu) (hbu v hv) (mul_le_mul_of_nonneg_left h hb.1)
    have := mul_le_mul_of_nonneg_left this (sub_nonneg.2 a1.le)
    show a + (1 - a) * θ (b * u) ≤ a + (1 - a) * θ (b * v)
    linarith
  · have h1 := mI (hbu u hu)
    have h2 : 0 ≤ (1 - a) * θ (b * u) := mul_nonneg (sub_nonneg.2 a1.le) h1.1
    have h3 : (1 - a) * θ (b * u) ≤ (1 - a) * 1 := mul_le_mul_of_nonneg_left h1.2 (sub_nonneg.2 a1.le)
    exact ⟨by show a ≤ a + _; linarith, by show a + _ ≤ 1; linarith⟩
  · rw [← eb, N17_1Fin.part_run _ hb hu, r _ (hbu u hu)]

/-- The facts of the arc. -/
structure Arc (Φ : Strand A) (y : Curve) (w : Wall) (φ : SphereMap) (c : Curve) : Prop where
  sub : (Φ.arc c).trace ⊆ c.trace
  ord : InOrder (sd Φ) φ (Φ.arc c)
  tip : Φ.a.turn (pt 0) ∉ (Φ.arc c).trace
  goal : Φ.a.turn pole ∉ (Φ.arc c).trace
  meet : (Φ.path c).trace ∩ (Φ.arc c).trace ⊆ {(Φ.arc c).start}

theorem arc_facts (S : N11_4Sch.Site Φ Dm) (W : Wk Φ n B x y w φ c) : Arc Φ y w φ c := by
  have hs := W.fair.simple
  have K := lane W.sp.bef W.sp.mid.1 W.sp.bd.bed
  obtain ⟨a, ha, a0, a1, e, hC, θ, m, mI, r⟩ := clock S W
  have I0 : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  have I1 : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  have mI' : ∀ u ∈ I, θ u ∈ I := fun u hu => ⟨a0.le.trans (mI hu).1, (mI hu).2⟩
  refine ⟨?_, fun s hsI u hu r₀ r₁ h0 h1 e0 e1 hle => ?_, ?_, fun h => ?_, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    rw [r u hu]; exact ⟨_, mI' u hu, rfl⟩
  · exact W.ord _ (mI' s hsI) _ (mI' u hu) r₀ r₁ h0 h1 ((r s hsI).symm.trans e0) ((r u hu).symm.trans e1) (m hsI hu hle)
  · rintro ⟨u, hu, h⟩
    rw [r u hu, ← K.launch, ← W.fair.start] at h
    have h2 : θ u = 0 := hs (mI' u hu) I0 h
    linarith [(mI hu).1]
  · have sX : (c.part a 1).Simple := N4_5B.simple_part hs a0.le a1 le_rfl
    have fX : (c.part a 1).finish = Φ.a.turn pole := by
      rw [N1_1J.part_finish]; exact W.fair.fin.trans K.goal
    have h1 := N11_4Shb.pre_end sX hC (by rw [fX]; exact h)
    have h2 := W.mid.hit
    rw [h1, fX] at h2
    refine N11_4Shm.tip_V S.geo ?_
    have : Φ.b.turn (pt 0) = Φ.a.turn pole := by
      unfold Strand.a Strand.b endA endB
      cases Φ.i
      · exact N6_3.exchange_pole.symm
      · exact N17_2Ends.exchange_pt_zero
    rwa [this]
  · rintro q ⟨h1, u, hu, rfl⟩
    rw [e, N15_1.trace_part c le_rfl ha.1 ha.2] at h1
    obtain ⟨v, hv, h1⟩ := h1
    have h2 : v = θ u := hs ⟨hv.1, hv.2.trans ha.2⟩ (mI' u hu) (h1.trans (r u hu))
    have h3 : v = a := le_antisymm hv.2 (h2 ▸ (mI hu).1)
    rw [mem_singleton_iff, ← h1, h3, ← arc_start, e, N1_1J.part_finish]

/-- **A point of the arc on the flank or on the wall** is a point of the flank before the ends. -/
theorem seen (S : N11_4Sch.Site Φ Dm) (W : Wk Φ n B x y w φ c) {q : Sph} (hq : q ∈ (Φ.arc c).trace) (h : q ∈ wal Φ y ∨ q ∈ closure Φ.s.physicalRay) :
    ∃ r : ℝ, 0 < r ∧ q = fp (sd Φ) φ r := by
  have F := arc_facts S W
  have K := lane W.sp.bef W.sp.mid.1 W.sp.bd.bed
  suffices h : q ∈ φ '' Rim (sd Φ) by
    obtain ⟨p, hp, rfl⟩ := h
    rcases hp with rfl | rfl | ⟨v, hv, rfl⟩
    · exact absurd (K.launch ▸ hq) F.tip
    · exact absurd (K.goal ▸ hq) F.goal
    · refine ⟨(sd Φ).sign * v, hv, ?_⟩
      show _ = φ (realPt _)
      rw [← mul_assoc, N7_3Fin.sign_sq, one_mul]
  rcases h with h | h
  · have cl : (alongRay (sd Φ)).trace ⊆ closure half := by rw [N10_7Fin.rim_trace]; exact N9_3Fin.rim_sub _
    have e : wal Φ y = (flank Φ y).trace := by
      unfold wal flk flank eta
      rw [N11_4Rdn.trace_outward, ite_eq_left rfl]
    rw [e, ← show (alongRay (sd Φ)).map φ = flank Φ y from K.wall, N19_2.trace_map_eq cl K.chart.2, N10_7Fin.rim_trace] at h
    exact h
  · rw [N10_7Fin.closure_ray] at h
    have h0 : q ≠ pt 0 ∧ q ≠ pole := by
      have g1 : q ≠ Φ.a.turn (pt 0) := fun h => F.tip (h ▸ hq)
      have g2 : q ≠ Φ.a.turn pole := fun h => F.goal (h ▸ hq)
      cases ha : Φ.a
      · rw [ha] at g1 g2; exact ⟨g1, g2⟩
      · rw [ha] at g1 g2
        exact ⟨fun h => g2 (h.trans N6_3.exchange_pole.symm), fun h => g1 (h.trans N17_2Ends.exchange_pt_zero.symm)⟩
    obtain ⟨v, hv, rfl⟩ := (h.resolve_left h0.1).resolve_left h0.2
    exact N11_4Shm.fair_rim K W.fair (F.sub hq)

/-- What is left of the first walk at the other end. -/
theorem twin_sub (S : N11_4Sch.Site Φ Dm) (hy : Before Φ y) (hb : Twin Φ.i Φ.b Φ.u) {d : Curve}
    (h2 : d.Prefix ((Φ.b.outward y).after (N14_1.cutToRead Φ.b (Φ.V Φ.b) y))) : d.trace ⊆ y.trace := by
  have G := S.geo
  have hi : Φ.i = false := hb.1
  have hy := hy hi
  have sy : y.Simple := ((firstTest_iff y).1 hy).1
  have eb : Φ.b = .bottom := by unfold Strand.b; rw [hi]; rfl
  obtain ⟨θ, -, -, g2, -⟩ := all_times G.first first_before (first_test hy)
  have h4 := (read_chord (Φ := fst₁ Φ) (g := (fst₁ Φ).V) (fun _ => rfl) G.first sy g2).2 Φ.b
  have hθ : θ Φ.b ∈ I := (g2 Φ.b).memσ
  rw [(V_twin hb).1] at h4
  have h5 : N14_1.cutToRead Φ.b (Φ.V Φ.b) y = y.part 0 (θ Φ.b) := by
    refine Eq.trans h4 ?_
    rw [eb]; rfl
  have h6 : (Φ.b.outward y).after (N14_1.cutToRead Φ.b (Φ.V Φ.b) y) = y.part (θ Φ.b) 1 := by
    rw [h5, ← N1_1.after_part _ hθ (lc_pos (simple_nt sy)), eb]; rfl
  rw [h6] at h2
  refine (pre_sub h2).trans ?_
  rw [N15_1.trace_part y hθ.1 hθ.2 le_rfl]
  exact image_mono (Icc_subset_Icc hθ.1 le_rfl)

/-- **In the window of an end without a box** the arc is on the dead flank already before. -/
theorem early (S : N11_4Sch.Site Φ Dm) (W : Wk Φ n B x y w φ c) {e : End} (he : e = Φ.a ∨ e = Φ.b) (hb : ¬Boxed Φ.i e Φ.u) {τ t : ℝ} (h0 : 0 ≤ τ) (h1 : τ < t) (h2 : t ≤ 1)
    (hn : (Φ.arc c).run t ∈ wnd Φ e) : ∃ s, τ < s ∧ s < t ∧ Dd Φ w φ ((Φ.arc c).run s) := by
  have cr := N17_2Window.continuous_run (Φ.arc c)
  have e1 : ∀ᶠ s in 𝓝[<] t, (Φ.arc c).run s ∈ wnd Φ e := nhdsWithin_le_nhds (cr.continuousAt.eventually ((N12_2Fin.near_open _ _).mem_nhds hn))
  obtain ⟨s, h3, h4, h5⟩ := (e1.and (Ioo_mem_nhdsLT h1)).exists
  have hsC : (Φ.arc c).run s ∈ (Φ.arc c).trace := ⟨s, ⟨h0.trans h4.le, h5.le.trans h2⟩, rfl⟩
  have wy : Φ.i = false → wal Φ y = y.trace := fun hi => by unfold wal flk; rw [ite_eq_left rfl, hi, ite_eq_right Bool.false_ne_true]
  have aft : ∀ {p q : Curve}, p.Prefix q → q.trace ⊆ p.trace ∪ (q.after p).trace ∧ (q.after p).trace ⊆ q.trace := fun {p q} h => by
    obtain ⟨j1, j2⟩ := N64_2Fin.join_after h
    have := trace_join j2
    rw [j1] at this
    exact ⟨this.le, this ▸ subset_union_right⟩
  have key : (Φ.arc c).run s ∈ wal Φ y ∨ (Φ.arc c).run s ∈ closure Φ.s.physicalRay := by
    rcases he with rfl | rfl
    · obtain ⟨d, hd, g1, g2, g3⟩ := W.mid.free₀ hb
      have hsd := ((aft hd).1 hsC).resolve_right fun h => disjoint_left.1 g1 h h3
      rcases N11_4Sdj.states Φ.i Φ.a Φ.u with h | h | h
      · exact absurd h hb
      · exact Or.inr (g2 h hsd)
      · refine Or.inl ?_
        rw [wy h.1]
        have := (aft (thr_pre (Φ.a.outward y) (Φ.W Φ.a))).2 (pre_sub (g3 h) hsd)
        rwa [N11_4Rdn.trace_outward] at this
    · obtain ⟨d, hd, g1, g2, g3⟩ := W.mid.free₁ hb
      have hsd := ((aft hd).1 (by rw [N11_4Rdn.trace_rev']; exact hsC)).resolve_right fun h => disjoint_left.1 g1 h h3
      rcases N11_4Sdj.states Φ.i Φ.b Φ.u with h | h | h
      · exact absurd h hb
      · exact Or.inr (g2 h hsd)
      · refine Or.inl ?_
        rw [wy h.1]
        exact twin_sub S W.sp.bef h (g3 h) hsd
  obtain ⟨r, r0, er⟩ := seen S W hsC key
  have hd : Φ.p.clearEnds (Φ.h e - 40 * Φ.L) := by
    rcases he with rfl | rfl
    · exact (N11_4Shm.clear_a S).1
    · exact (N11_4Shm.clear_a S).2
  exact ⟨s, h4, h5, r, r0, er, N11_4Shm.bank_free S W.sp hd hb r0 (er ▸ h3)⟩

/-- **The first time at the gate of the other end or on the dead flank.** -/
theorem first_time (S : N11_4Sch.Site Φ Dm) (W : Wk Φ n B x y w φ c) {τ : ℝ} (hτ : τ ∈ I) (hV : (Φ.arc c).run τ ∉ Φ.V Φ.b) (hD : ¬Dd Φ w φ ((Φ.arc c).run τ)) :
    ∃ t ∈ I, τ < t ∧ ((Φ.arc c).run t ∈ Φ.V Φ.b ∨ Dd Φ w φ ((Φ.arc c).run t)) ∧
      ∀ s, τ ≤ s → s < t → (Φ.arc c).run s ∉ Φ.V Φ.b ∧ ¬Dd Φ w φ ((Φ.arc c).run s) := by
  have cr := N17_2Window.continuous_run (Φ.arc c)
  have F := arc_facts S W
  have hx := W.sp.mid.1
  have b := W.sp.bd.bed
  set C := Φ.arc c with hC
  set D : Set ℝ := {t | t ∈ Icc τ 1 ∧ (C.run t ∈ Φ.V Φ.b ∨ Dd Φ w φ (C.run t))} with hDd
  have bb : BddBelow D := ⟨τ, fun t ht => ht.1.1⟩
  have ne : D.Nonempty := ⟨1, ⟨hτ.2, le_rfl⟩, Or.inl W.mid.hit⟩
  set t := sInf D with ht
  have t1 : t ∈ Icc τ 1 := ⟨le_csInf ne fun s hs => hs.1.1, (csInf_le bb ne.choose_spec).trans ne.choose_spec.1.2⟩
  have tI : t ∈ I := ⟨hτ.1.trans t1.1, t1.2⟩
  have mem : t ∈ D := by
    by_contra hn
    have g1 : C.run t ∉ Φ.V Φ.b := fun h => hn ⟨t1, Or.inl h⟩
    -- near `t` the times of `D` are on the dead flank
    have fr : ∃ᶠ s in 𝓝 t, s ∈ D := mem_closure_iff_frequently.1 (csInf_mem_closure ne bb)
    have eV : ∀ᶠ s in 𝓝 t, C.run s ∉ Φ.V Φ.b := cr.continuousAt.eventually ((S.geo.V_closed _).isOpen_compl.mem_nhds g1)
    have g2 : C.run t ∈ wal Φ y := by
      have cw : IsClosed (wal Φ y) := (isCompact_Icc.image (N17_2Window.continuous_run _)).isClosed
      refine cw.closure_eq ▸ mem_closure_iff_frequently.2 ?_
      have : ∃ᶠ s in 𝓝 t, C.run s ∈ wal Φ y := (fr.and_eventually eV).mono fun s h => by
        obtain ⟨r, r0, er, -⟩ := h.1.2.resolve_left h.2
        rw [er]; exact wal_mem hx b r0.le
      exact cr.continuousAt.frequently this
    obtain ⟨r, r0, er⟩ := seen S W ⟨t, tI, rfl⟩ (Or.inl g2)
    obtain ⟨r', hr', h7⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 (N7_3Fin.val_right w r)
    have hr' : r < r' := hr'
    have nr : ∀ᶠ q in 𝓝 (C.run t), ∀ v, fp (sd Φ) φ v = q → |v - r| < r' - r := by
      have := N11_4Shj.fp_near hx b r (sub_pos.2 hr')
      rwa [← er] at this
    obtain ⟨s, ⟨hs, h1⟩, h2⟩ := ((fr.and_eventually eV).and_eventually (cr.continuousAt.eventually nr)).exists
    obtain ⟨v, v0, ev, hv⟩ := hs.2.resolve_left h1
    have hts : t ≤ s := csInf_le bb hs
    have h3 : r ≤ v := F.ord t tI s ⟨tI.1.trans hts, hs.1.2⟩ r v r0.le v0.le er ev hts
    have h4 := h2 v ev.symm
    refine hn ⟨t1, Or.inr ⟨r, r0, er, ?_⟩⟩
    rcases h3.eq_or_lt with h5 | h5
    · rw [h5]; exact hv
    · have h6 : w.val v = w.val r := h7 ⟨h5, by rw [abs_lt] at h4; linarith [h4.2]⟩
      rw [← h6]; exact hv
  refine ⟨t, tI, lt_of_le_of_ne t1.1 fun h => ?_, mem.2, fun s h1 h2 => ?_⟩
  · rcases mem.2 with h3 | h3
    · exact hV (h ▸ h3)
    · exact hD (h ▸ h3)
  · by_contra h3
    rw [not_and_or, not_not, not_not] at h3
    exact absurd (csInf_le bb (show s ∈ D from ⟨⟨h1, h2.le.trans t1.2⟩, h3⟩)) (not_le.2 h2)

end IGBlueprint.Lib.N11_4Srk

end
