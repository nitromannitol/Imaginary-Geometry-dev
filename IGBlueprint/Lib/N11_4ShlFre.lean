import IGBlueprint.Lib.N11_4ShlRst

/-! # Node 11.4, the middle of a walk, `MarkStep`: the mode `fresh`

The state is the first point of the walk on the second gate of the box at the first end; the pass comes to it within a stroke (`N11_4Sgl.At` for the strand
`frs Φ`), and the rest of this stroke is the chord of the domain. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Shl
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N7_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sch
open IGBlueprint.Lib.N11_4Sgl IGBlueprint.Lib.N11_4Shb
open IGBlueprint.Lib.N11_4Sdm (Pt Mode Ready Stroke strokeLaw Way)
open IGBlueprint.Lib.N11_4Sdg (sd Cht gt Hit thr aft Under)
open IGBlueprint.Lib.N11_4Sdj (Geo Before)
open IGBlueprint.Lib.N11_4Shk (Cvs Cnd Path)
open IGBlueprint.Lib.N8_1Fin (Reg st)

local notation "I" => unitInterval

variable {A : Scheme} {Φ : Strand A} {Dm : ℝ} {x y : Curve} {w : Wall} {φ : SphereMap} {n : ℕ} {B : ℝ}

theorem ite_iff {p q : Prop} {_ : Decidable p} {_ : Decidable q} {a b : ℝ≥0∞} (h : p ↔ q) : (if p then a else b) = if q then a else b := by
  by_cases hp : p
  · rw [ite_eq_left hp, ite_eq_left (h.1 hp)]
  · rw [ite_eq_right hp, ite_eq_right (mt h.2 hp)]

theorem ind_ite {T : Type} {V : Set T} {q : T} {p : Prop} (h : q ∈ V ↔ p) : V.indicator (1 : T → ℝ≥0∞) q = if p then 1 else 0 := by
  by_cases hp : p
  · rw [ite_eq_left hp]; exact indicator_of_mem (h.2 hp) _
  · rw [ite_eq_right hp]; exact indicator_of_notMem (mt h.1 hp) _

/-- The test at the gate, for a fixed path up to it. -/
theorem test_at {J ζ : Curve → Curve} (hζ : Measurable ζ) {Q : Set Curve} {W : Set (Curve × Curve)} (mW : MeasurableSet W) {u P : Curve} (e : P = J u) (μ : Measure Curve) :
    ∫⁻ q, ({x | J x.1 ∈ Q ∧ (J x.1, ζ x.2) ∈ W} : Set (Curve × Curve)).indicator 1 (u, q) ∂μ = if P ∈ Q then (μ.map ζ) {x | (P, x) ∈ W} else 0 := by
  subst e
  have m1 : MeasurableSet {x : Curve | (J u, x) ∈ W} := measurable_prodMk_left mW
  by_cases hq : J u ∈ Q
  · rw [ite_eq_left hq, Measure.map_apply hζ m1, ← lintegral_indicator_one (hζ m1)]
    refine lintegral_congr fun q => ?_
    by_cases hw : (J u, ζ q) ∈ W
    · exact (indicator_of_mem (s := {x : Curve × Curve | J x.1 ∈ Q ∧ (J x.1, ζ x.2) ∈ W}) ⟨hq, hw⟩ _).trans
        (indicator_of_mem (s := ζ ⁻¹' {x : Curve | (J u, x) ∈ W}) hw (1 : Curve → ℝ≥0∞)).symm
    · exact (indicator_of_notMem (s := {x : Curve × Curve | J x.1 ∈ Q ∧ (J x.1, ζ x.2) ∈ W}) (fun h => hw h.2) _).trans
        (indicator_of_notMem (s := ζ ⁻¹' {x : Curve | (J u, x) ∈ W}) hw (1 : Curve → ℝ≥0∞)).symm
  · rw [ite_eq_right hq, ← lintegral_zero (μ := μ)]
    exact lintegral_congr fun q => indicator_of_notMem (s := {x : Curve × Curve | J x.1 ∈ Q ∧ (J x.1, ζ x.2) ∈ W}) (fun h => hq h.1) _

/-- The state at which the stroke comes to the gate. -/
def fG (Ψ : Strand A) (φ : SphereMap) : Set (Cst × Curve) := {x | x.1 ∈ Rd Ψ φ ∧ wm φ x ∈ Hit Ψ}

section
variable {Ψ : Strand A} {t : Side}

theorem meas_fG (H : N11_4Sgl.Hyp Ψ t w φ) : MeasurableSet (fG Ψ φ) :=
  (measurable_fst (meas_rd H)).inter ((meas_wm H) (N11_4Sdg.meas_hit H.closed))

/-- **The law of the rest of the stroke after the gate.** -/
theorem one_gate (H : N11_4Sgl.Hyp Ψ t w φ) {c : Cursor} (hR : N11_4Sdg.Runs Ψ.k t w c) (hS : ∃ h, St Ψ.k t w h c) (hr : c.w.ready)
    (hm : Disjoint (c.past.map φ).trace (gt Ψ)) {Q : Set Curve} (mQ : MeasurableSet Q) {W : Set (Curve × Curve)} (mW : MeasurableSet W) {ψ : Curve → ℝ≥0∞}
    (hψ : ∀ P ∈ Q, ∀ z b d, Under t w φ Ψ P c z b d → ψ P = d.law Ψ.k {x | (P, x) ∈ W}) :
    ∫⁻ a, (if N11_4Sgl.whole φ c a.path ∈ Hit Ψ ∧ thr Ψ (N11_4Sgl.whole φ c a.path) ∈ Q ∧
        (thr Ψ (N11_4Sgl.whole φ c a.path), aft Ψ (N11_4Sgl.whole φ c a.path)) ∈ W then 1 else 0) ∂stageLaw Ψ.k c.w =
      ∫⁻ a, (if N11_4Sgl.whole φ c a.path ∈ Hit Ψ ∧ thr Ψ (N11_4Sgl.whole φ c a.path) ∈ Q then ψ (thr Ψ (N11_4Sgl.whole φ c a.path)) else 0) ∂stageLaw Ψ.k c.w := by
  have hd := zch_good H hS hr
  have mz := N11_4ProtectedStroke.meas_zoom Ψ.J₁.e (-(N11_4Sda.ht Ψ))
  have hst : c.past.finish = c.chart (pt 0) := by obtain ⟨h, S⟩ := hS; exact S.trav.tip
  have hpast : (zch Ψ φ c).launch ∉ Ψ.F₁.F.box.v := by
    intro h
    have h2 : φ (c.chart (pt 0)) ∈ (c.past.map φ).trace := by
      obtain ⟨h, S⟩ := hS
      rw [(map_facts S.trav.walk.sub H.cont).2.2, ← hst]
      exact ⟨_, finish_mem _, rfl⟩
    exact disjoint_left.1 hm h2 h
  have hgoal : (zch Ψ φ c).goal ∉ Ψ.F₁.F.box.v := by
    intro h
    have h' : φ (c.chart pole) ∈ gt Ψ := h
    obtain ⟨h, S⟩ := hS
    rw [S.trav.emb.inf] at h'
    exact H.inf (H.gt_half h')
  obtain ⟨L, hL, g1, g2⟩ := gate_test H.hk hd (zch_inj H hS) (N11_3Fin.v_closed H.box) H.sub hpast hgoal hr (zch_law H hS)
  let V : Set (Curve × Curve) := {x | jn Ψ φ c x.1 ∈ Q ∧ (jn Ψ φ c x.1, zoomEnd Ψ.J₁.e (-(N11_4Sda.ht Ψ)) x.2) ∈ W}
  have mV : MeasurableSet V := ((meas_jn.comp measurable_fst) mQ).inter (((meas_jn.comp measurable_fst).prodMk (mz.comp measurable_snd)) mW)
  let G : Curve × Curve → ℝ≥0∞ := V.indicator 1
  have hG : Measurable G := measurable_one.indicator mV
  have ae := ae_stg H hR hS hr
  refine Eq.trans (lintegral_congr_ae (ae.mono fun a ha => ?_)) ((g1 G hG).trans (lintegral_congr_ae ((ae.and g2).mono fun a ha => ?_)))
  · obtain ⟨f1, f2⟩ := stroke_facts H ha.2 ha.1 hm
    beta_reduce
    by_cases hh : N11_4Sgl.whole φ c a.path ∈ Hit Ψ
    · obtain ⟨-, k2, k3, -⟩ := f2 hh
      rw [indicator_of_mem (f1.2 hh)]
      refine Eq.trans ?_ (ind_ite (V := V) (p := thr Ψ (N11_4Sgl.whole φ c a.path) ∈ Q ∧
        (thr Ψ (N11_4Sgl.whole φ c a.path), aft Ψ (N11_4Sgl.whole φ c a.path)) ∈ W) (by rw [k3, k2]; exact Iff.rfl)).symm
      exact ite_iff (and_iff_right hh)
    · rw [indicator_of_notMem (mt f1.1 hh), ite_eq_right fun h => hh h.1]
  · obtain ⟨⟨hreg, S⟩, g3⟩ := ha
    obtain ⟨f1, f2⟩ := stroke_facts H S hreg hm
    beta_reduce
    by_cases hh : N11_4Sgl.whole φ c a.path ∈ Hit Ψ
    · obtain ⟨k1, k2, -, -⟩ := f2 hh
      rw [indicator_of_mem (f1.2 hh)]
      obtain ⟨b, d, U⟩ := under_of H S hm hh
      have hb : N11_4Rgd.Back (zch Ψ φ c) ((pic (zch Ψ φ c) a).through Ψ.F₁.F.box.v) b := by rw [k1]; exact U.back
      have e2 := g3 (f1.2 hh) b hb
      have law : d.law Ψ.k = ((N11_4Rgd.slit (zch Ψ φ c) b).law Ψ.k).map (zoomEnd Ψ.J₁.e (-(N11_4Sda.ht Ψ))) := by
        rw [U.stroke.dom]; exact N11_4ProtectedStroke.zoom_law' H.hk hb.good _ _
      refine (test_at (J := jn Ψ φ c) (Q := Q) mz mW k2 (L ((pic (zch Ψ φ c) a).through Ψ.F₁.F.box.v))).trans ?_
      rw [e2, ← law]
      by_cases hq : thr Ψ (N11_4Sgl.whole φ c a.path) ∈ Q
      · rw [ite_eq_left hq, ite_eq_left ⟨hh, hq⟩]; exact (hψ _ hq _ _ _ U).symm
      · rw [ite_eq_right hq, ite_eq_right fun h => hq h.2]
    · rw [indicator_of_notMem (mt f1.1 hh), ite_eq_right fun h => hh h.1]
end

/-- **What is asked of the mode `fresh`.** -/
theorem sees_fresh (T : N11_4Sch.Site Φ Dm) (Sp : Spot Φ n B x y w φ) (hb : Boxed Φ.i Φ.a Φ.u) {S : Set Qt} (mS : MeasurableSet S) {Z : Qt → Pt}
    (hZ : ∀ q ∈ S, Live Φ w φ x y q.1 q.2 (Z q) ∧ (Z q).μ = .fresh) :
    Sees Φ x y w φ S Z (fG (frs Φ) φ) (fun x => thr (frs Φ) (wm φ x)) fun x => aft (frs Φ) (wm φ x) := by
  have hk := T.hk
  have hw := Sp.bd.bed.valid
  have hφ := Sp.bd.bed.cht
  have H : N11_4Sgl.Hyp (frs Φ) (sd Φ) w φ := hyp_frs T hb Sp.mid Sp.bef Sp.bd.bed
  have cφ := H.cont
  have eW : Φ.W Φ.a = gt (frs Φ) := (gt_frs T hb).2
  have mode : ∀ q ∈ S, ∃ c z b, Under (sd Φ) w φ (frs Φ) (wy q) c z b (Z q).d := fun q hq => by
    obtain ⟨L, h⟩ := hZ q hq
    rcases L.mode with ⟨-, -, -, h1⟩ | ⟨h1, -⟩
    · exact h1
    · rw [h] at h1; exact absurd h1 (by decide)
  have good : ∀ q ∈ S, (Z q).d.good := fun q hq => (N11_4Sha.live_ready T Sp.mid Sp.bef Sp.dum Sp.bd (hZ q hq).1).good
  -- the way is the path up to the gate
  have way_gt : ∀ q ∈ S, thr (frs Φ) (wy q) = wy q ∧ wy q ∈ Hit (frs Φ) := fun q hq => by
    obtain ⟨L, h⟩ := hZ q hq
    have hc : q.2 = Curve.const q.1.1.finish := by
      rcases L.mode with ⟨-, -, h1, -⟩ | ⟨h1, -⟩
      · exact h1
      · rw [h] at h1; exact absurd h1 (by decide)
    have h1 := way_eq T.geo (wy q) q.2
    have h2 := (front_path T.geo (wy q)).2
    rw [show Φ.front (wy q) = q.1 from L.way.front] at h1 h2
    have e : wy q = Φ.path (wy q) := by
      refine h1.trans ?_
      rw [hc, h2, N42_1Fin.join_const]
    have e2 : Φ.path (wy q) = (wy q).through (gt (frs Φ)) := by rw [← eW]; rfl
    refine ⟨(e2.symm.trans e.symm), ?_⟩
    show ((wy q).through (gt (frs Φ))).finish ∈ gt (frs Φ)
    rw [← e2, ← eW]; exact L.way.dep.hit
  have isAt : ∀ {h : HField}, Nice Φ.k (sd Φ) w h → ∀ {n}, h ∈ lv Φ.k (sd Φ) w n → (sn Φ.k (sd Φ) w n h ∈ fG (frs Φ) φ ↔ At (frs Φ) (sd Φ) w φ h n) :=
    fun hN n hn => at_iff (Φ := frs Φ) H hN hn
  have eM : ∀ {h : HField}, Nice Φ.k (sd Φ) w h → ∀ {n}, At (frs Φ) (sd Φ) w φ h n →
      wm φ (sn Φ.k (sd Φ) w n h) = N11_4Sgl.whole φ (pc Φ.k (sd Φ) w h n) (sg Φ.k (sd Φ) w h n).path := fun hN n X => (sn_eq (Φ := frs Φ) H hN X.run X.ready).2
  refine ⟨meas_fG H, (N11_4Sdg.meas_thr H.closed).comp (meas_wm H), (N11_4Sdg.meas_aft H.closed).comp (meas_wm H), fun _ h => h.1.1, ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [ae_nice (t := sd Φ) hk hw] with h hN q hq hp
    obtain ⟨q1, q2⟩ := way_gt q hq
    have e : (wk Φ (sd Φ) w φ h).through (gt (frs Φ)) = wy q :=
      (N14_1FinTrcFwd.through_pre H.closed q2 (StrongMarkov.prefix_trans (N11_3Fin.through_pre _ _) hp)).trans q1
    have hh : (upPass (frs Φ).k (sd Φ) w h).arc.map φ ∈ Hit (frs Φ) := by
      show ((wk Φ (sd Φ) w φ h).through (gt (frs Φ))).finish ∈ gt (frs Φ)
      rw [e, ← q1]; exact q2
    obtain ⟨m, X⟩ := exists_at H hN hh
    refine ⟨m, X.run, (isAt hN X.run).2 X, ?_⟩
    show thr (frs Φ) (wm φ (sn Φ.k (sd Φ) w m h)) = wy q
    rw [eM hN X]
    exact (at_thr X H hN).1.symm.trans e
  · filter_upwards [ae_nice (t := sd Φ) hk hw] with h hN n m hn hm rn rm _
    exact at_unique ((isAt hN hn).1 rn) ((isAt hN hm).1 rm) H hN
  · filter_upwards [ae_nice (t := sd Φ) hk hw] with h hN n hn rn
    have X := (isAt hN hn).1 rn
    show (thr (frs Φ) (wm φ (sn Φ.k (sd Φ) w n h))).Prefix _
    rw [eM hN X]
    exact StrongMarkov.prefix_trans (N11_3Fin.through_pre _ _) (X.pre H hN)
  · filter_upwards [ae_nice (t := sd Φ) hk hw] with h hN n hn rn q hq e σ
    obtain ⟨L, hμ⟩ := hZ q hq
    have X := (isAt hN hn).1 rn
    have e : thr (frs Φ) (wm φ (sn Φ.k (sd Φ) w n h)) = wy q := e
    obtain ⟨p1, p2⟩ := whole_end hk hw cφ hN hn X.ready
    obtain ⟨r1, r2, r3, r4, z, b, d, U, r5⟩ := rest_facts H (X.stg H hN) (hN.reg n X.run X.ready) X.miss X.hit
    rw [eM hN X] at e ⊢
    obtain ⟨c', z', b', U'⟩ := mode q hq
    have e' : thr (frs Φ) (N11_4Sgl.whole φ (pc (frs Φ).k (sd Φ) w h n) (sg (frs Φ).k (sd Φ) w h n).path) = wy q := e
    rw [e'] at r2 r3 U
    have r3 : (wy q).join (aft (frs Φ) (N11_4Sgl.whole φ (pc Φ.k (sd Φ) w h n) (sg Φ.k (sd Φ) w h n).path)) =
      N11_4Sgl.whole φ (pc Φ.k (sd Φ) w h n) (sg Φ.k (sd Φ) w h n).path := r3
    have r4 : (aft (frs Φ) (N11_4Sgl.whole φ (pc Φ.k (sd Φ) w h n) (sg Φ.k (sd Φ) w h n).path)).finish =
      φ ((pc Φ.k (sd Φ) w h n).chart (sg Φ.k (sd Φ) w h n).path.finish) := r4
    obtain ⟨d1, d2⟩ := N11_4Sdg.under_dom N11_4Sgd.detStep (Φ := frs Φ) hk hw hφ U U'
    rw [← r3] at p1
    rw [← r3, ← r4] at p2
    exact next_of T Sp L (by rw [hμ]; decide) (path_dom r5 d1 d2) r1 r2 p1 p2 σ
  · intro c h hR hS hr F ψ mF mψ hψ
    by_cases hm : Disjoint (c.past.map φ).trace (gt (frs Φ))
    · have ae := ae_stg (Φ := frs Φ) H hR ⟨h, hS⟩ hr
      have hRd : st c ∈ Rd (frs Φ) φ := ⟨hr, by show Disjoint (mt φ c.past).trace _; rw [mt_past (Φ := frs Φ) hS]; exact hm⟩
      have mq := meas_qf T.geo
      have key := one_gate (Ψ := frs Φ) H hR ⟨h, hS⟩ hr hm (Q := {P | qf Φ P ∈ S ∧ wy (qf Φ P) = P}) (W := {x | (qf Φ x.1, x.2) ∈ F})
        ((mq mS).inter (measurableSet_eq_fun (meas_wy.comp mq) measurable_id))
        ((mq.comp measurable_fst).prodMk measurable_snd mF) (ψ := fun P => ψ (qf Φ P)) ?_
      · refine Eq.trans (lintegral_congr_ae (ae.mono fun a ha => ?_)) (key.trans (lintegral_congr_ae (ae.mono fun a ha => ?_)))
        all_goals
          have e1 : wm φ (st c, pth a) = N11_4Sgl.whole φ c a.path := by
            rw [pth_eq ha.1]; exact wm_eq (Φ := frs Φ) H hS ha.2.fit.walk.start ha.2.fit.walk.sub
          have e2 : (st c, pth a) ∈ fG (frs Φ) φ ↔ N11_4Sgl.whole φ c a.path ∈ Hit (frs Φ) := by
            unfold fG; rw [mem_ofPred_eq, e1]; exact and_iff_right hRd
          beta_reduce
          rw [e1]
        · exact ite_iff ⟨fun h => ⟨e2.1 h.1, ⟨h.2.1, h.2.2.1⟩, h.2.2.2⟩, fun h => ⟨e2.2 h.1, h.2.1.1, h.2.1.2, h.2.2⟩⟩
        · exact ite_iff ⟨fun h => ⟨e2.2 h.1, h.2.1, h.2.2⟩, fun h => ⟨e2.1 h.1, h.2.1, h.2.2⟩⟩
      · rintro P ⟨hP, eP⟩ z b d U
        obtain ⟨c', z', b', U'⟩ := mode _ hP
        rw [eP] at U'
        obtain ⟨d1, d2⟩ := N11_4Sdg.under_dom N11_4Sgd.detStep (Φ := frs Φ) hk hw hφ U' U
        rw [hψ _ hP]
        exact congrArg (fun m : Measure Curve => m {x | (qf Φ P, x) ∈ F}) (law_dom hk (good _ hP) d1 d2).symm
    · have h0 : ∀ a, (st c, pth a) ∉ fG (frs Φ) φ := fun a h => hm (by rw [← mt_past (Φ := frs Φ) hS]; exact h.1.2)
      refine lintegral_congr fun a => ?_
      rw [ite_eq_right fun h => h0 a h.1, ite_eq_right fun h => h0 a h.1]

end IGBlueprint.Lib.N11_4Shl
