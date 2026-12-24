import IGBlueprint.Lib.N11_4ShlGlu
import IGBlueprint.Lib.N11_4ShbPth
import IGBlueprint.Lib.N11_4ShbTip
import IGBlueprint.Lib.N11_4ShaTop
import IGBlueprint.Lib.N11_4SglLaw

/-! # Node 11.4, the middle of a walk, `MarkStep`: the join of the two modes

`Sees`: what is asked of a mode: `G` says that within the stroke the pass comes to a state, `Pf` is the path up to it, `Rf` the rest of the stroke.
`mark_of`: then the equation of `MarkStep` holds. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Shl
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N7_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sch
open IGBlueprint.Lib.N11_4Sgl IGBlueprint.Lib.N11_4Shb
open IGBlueprint.Lib.N11_4Sdm (Pt Mode Ready Stroke strokeLaw Way)
open IGBlueprint.Lib.N11_4Sdg (sd Cht)
open IGBlueprint.Lib.N11_4Sdj (Geo Before)
open IGBlueprint.Lib.N11_4Shk (Cvs Cnd exists_cut)
open IGBlueprint.Lib.N8_1Fin (Reg st)
open IGBlueprint.Lib.N11_4Strokes (upLaw)

local notation "I" => unitInterval

variable {A : Scheme} {Φ : Strand A} {Dm : ℝ} {x y : Curve} {w : Wall} {φ : SphereMap} {n : ℕ} {B : ℝ} {u : Curve × Curve} {m C P : Curve}

/-- A point of a walk: the crossing, the part before it, and the path from there. -/
abbrev Qt := (Curve × Curve) × Curve

abbrev wy (q : Qt) : Curve := way q.1 q.2

/-- The point is read from the path. -/
def qf (Φ : Strand A) (P : Curve) : Qt := (Φ.front P, P.after (Φ.path P))

theorem meas_wy : Measurable wy :=
  CurveMeas.measurable_join.comp ((CurveMeas.measurable_join.comp (measurable_fst.snd.prodMk measurable_fst.fst)).prodMk measurable_snd)

theorem meas_qf (G : Geo Φ) : Measurable (qf Φ) :=
  ((N11_4Sdj.meas_cross G).prodMk (N11_4Sdj.meas_out G)).prodMk (N11_4Sdj.meas_after G)

theorem qf_way (G : Geo Φ) (hw : Way Φ x y u m) (hl : m.start = u.1.finish) : qf Φ (way u m) = (u, m) := by
  have h1 := way_eq G (way u m) m
  have h2 := (front_path G (way u m)).2
  rw [hw.front] at h1 h2
  have h3 : (Φ.path (way u m)).finish = m.start := h2.symm.trans hl.symm
  refine Prod.ext hw.front ?_
  show (way u m).after (Φ.path (way u m)) = m
  have h4 := N11_4Shb.after_nc h3 (h1 ▸ N11_4Shb.simple_nt hw.simple)
  rw [← h1] at h4; exact h4

theorem goes_front (G : Geo Φ) (hw : Way Φ x y u m) (h : (way u m).Prefix C) : Φ.front C = u ∧ Φ.Dep y C := by
  have e := path_ext G h hw.dep.hit
  refine ⟨(front_ext e).trans hw.front, ?_⟩
  obtain ⟨a1, a2, a3, a4⟩ := hw.dep
  have e2 : Φ.cross C = Φ.cross (way u m) := congrArg Prod.fst (front_ext e)
  exact ⟨e.symm ▸ a1, fun hb => e.symm ▸ a2 hb, fun hb => e.symm ▸ a3 hb, fun hb => e.trans (a4 hb)⟩

theorem way_join (G : Geo Φ) (hw : Way Φ x y u m) (hl : m.start = u.1.finish) {σ : Curve} (hσ : m.finish = σ.start) :
    way u (m.join σ) = (way u m).join σ ∧ (way u m).finish = σ.start := by
  have h1 := way_eq G (way u m) m
  have h1' := way_eq G (way u m) (m.join σ)
  have h2 := (front_path G (way u m)).2
  rw [hw.front] at h1 h1' h2
  have h3 : (Φ.path (way u m)).finish = m.start := h2.symm.trans hl.symm
  refine ⟨?_, (way_fin G hw hl).trans hσ⟩
  rw [h1', ← N8_2Arc.join_assoc h3 hσ, ← h1]

section
attribute [-instance] curveTopology
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

/-- The law of the walk, as the image of the law of the field. -/
theorem wlk_eq (hk : ordinary Φ.k) (hw : w.valid) (hφ : Cht φ) : AEMeasurable (wk Φ (sd Φ) w φ) ((passWord Φ.k (sd Φ) w).field Φ.k) ∧
    wlk Φ w φ = ((passWord Φ.k (sd Φ) w).field Φ.k).map (wk Φ (sd Φ) w φ) := by
  have cφ : ContinuousOn φ (closure half) := by obtain ⟨V, hV, -⟩ := hφ.ext; exact hV.2
  have hmeas := (N8_1Fin.dbl_of (N7_3Fin.base Φ.k hk (sd Φ) w hw)).meas
  have ma : AEMeasurable (fun h => (upPass Φ.k (sd Φ) w h).arc) ((passWord Φ.k (sd Φ) w).field Φ.k) := hmeas.fst
  have hup : upLaw Φ.k (sd Φ) w = ((passWord Φ.k (sd Φ) w).field Φ.k).map (fun h => (upPass Φ.k (sd Φ) w h).arc) := by
    unfold upLaw directWalkLaw
    rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hmeas]
    rfl
  have hsub : ∀ᵐ c ∂upLaw Φ.k (sd Φ) w, c.trace ⊆ closure half := by
    rw [hup]
    refine (ae_map_iff ma (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet).2 ?_
    filter_upwards [ae_nice (t := sd Φ) hk hw] with h hN
    exact arc_sub hN hk hw
  have mm : AEMeasurable (fun c : Curve => c.map φ) (upLaw Φ.k (sd Φ) w) := N17_2Chart.aemeasurable_map half_cpt cφ hsub
  unfold wlk
  rw [hup] at mm ⊢
  exact ⟨mm.comp_aemeasurable ma, AEMeasurable.map_map_of_aemeasurable mm ma⟩
end

/-- **What is asked of a mode.** -/
structure Sees (Φ : Strand A) (x y : Curve) (w : Wall) (φ : SphereMap) (S : Set Qt) (Z : Qt → Pt) (G : Set (Cst × Curve)) (Pf Rf : Cst × Curve → Curve) :
    Prop where
  mG : MeasurableSet G
  mP : Measurable Pf
  mR : Measurable Rf
  rdy : ∀ x ∈ G, x.1.2.1.ready
  cov : ∀ᵐ h ∂(passWord Φ.k (sd Φ) w).field Φ.k, ∀ q ∈ S, (wy q).Prefix (wk Φ (sd Φ) w φ h) →
    ∃ n, h ∈ lv Φ.k (sd Φ) w n ∧ sn Φ.k (sd Φ) w n h ∈ G ∧ Pf (sn Φ.k (sd Φ) w n h) = wy q
  uni : ∀ᵐ h ∂(passWord Φ.k (sd Φ) w).field Φ.k, ∀ n m, h ∈ lv Φ.k (sd Φ) w n → h ∈ lv Φ.k (sd Φ) w m → sn Φ.k (sd Φ) w n h ∈ G →
    sn Φ.k (sd Φ) w m h ∈ G → Pf (sn Φ.k (sd Φ) w n h) = Pf (sn Φ.k (sd Φ) w m h) → n = m
  pre : ∀ᵐ h ∂(passWord Φ.k (sd Φ) w).field Φ.k, ∀ n, h ∈ lv Φ.k (sd Φ) w n → sn Φ.k (sd Φ) w n h ∈ G →
    (Pf (sn Φ.k (sd Φ) w n h)).Prefix (wk Φ (sd Φ) w φ h)
  nxt : ∀ᵐ h ∂(passWord Φ.k (sd Φ) w).field Φ.k, ∀ n, h ∈ lv Φ.k (sd Φ) w n → sn Φ.k (sd Φ) w n h ∈ G → ∀ q ∈ S,
    Pf (sn Φ.k (sd Φ) w n h) = wy q → ∀ σ, (Stroke Φ (Z q) σ ∧ ((wy q).join σ).Prefix (wk Φ (sd Φ) w φ h)) ↔
      ∃ t ∈ I, σ = (Rf (sn Φ.k (sd Φ) w n h)).part 0 t ∧ Cnd Φ x y q.1 q.2 σ
  one : ∀ (c : Cursor) (h : HField), N11_4Sdg.Runs Φ.k (sd Φ) w c → St Φ.k (sd Φ) w h c → c.w.ready → ∀ (F : Set (Qt × Curve)) (ψ : Qt → ℝ≥0∞),
    MeasurableSet F → Measurable ψ → (∀ q ∈ S, ψ q = (Z q).d.law Φ.k {x | (q, x) ∈ F}) →
    ∫⁻ a, (if (st c, pth a) ∈ G ∧ qf Φ (Pf (st c, pth a)) ∈ S ∧ wy (qf Φ (Pf (st c, pth a))) = Pf (st c, pth a) ∧
        (qf Φ (Pf (st c, pth a)), Rf (st c, pth a)) ∈ F then 1 else 0) ∂stageLaw Φ.k c.w =
      ∫⁻ a, (if (st c, pth a) ∈ G ∧ qf Φ (Pf (st c, pth a)) ∈ S ∧ wy (qf Φ (Pf (st c, pth a))) = Pf (st c, pth a) then
        ψ (qf Φ (Pf (st c, pth a))) else 0) ∂stageLaw Φ.k c.w

/-- **The equation of `MarkStep` for a mode.** -/
theorem mark_of (T : N11_4Sch.Site Φ Dm) (Sp : Spot Φ n B x y w φ) {μ : Mode} (hμ : μ ≠ .idle) {S : Set Qt} {Z : Qt → Pt} {St : Kernel Qt Curve} {Λ : Measure Qt}
    [IsFiniteKernel St] (mS : MeasurableSet S) (hZ : ∀ q ∈ S, Live Φ w φ x y q.1 q.2 (Z q) ∧ (Z q).μ = μ ∧ St q = strokeLaw Φ (Z q))
    (h1 : ∀ᵐ c ∂wlk Φ w φ, ∀ m m', (Φ.front c, m) ∈ S → (way (Φ.front c) m).Prefix c → (Φ.front c, m') ∈ S → (way (Φ.front c) m').Prefix c → m = m')
    (hΛ : ∀ E : Set Qt, MeasurableSet E → wlk Φ w φ {c | Φ.Dep y c ∧ ∃ m, (Φ.front c, m) ∈ S ∩ E ∧ (way (Φ.front c) m).Prefix c} = Λ (S ∩ E))
    {G : Set (Cst × Curve)} {Pf Rf : Cst × Curve → Curve} (H : Sees Φ x y w φ S Z G Pf Rf) {E : Set (Qt × Curve)} (hE : MeasurableSet E) :
    wlk Φ w φ {c | Φ.Dep y c ∧ ∃ m σ, (Φ.front c, m) ∈ S ∧ Stroke Φ (Z (Φ.front c, m)) σ ∧ (way (Φ.front c) (m.join σ)).Prefix c ∧ ((Φ.front c, m), σ) ∈ E} =
      ∫⁻ q in S, St q {σ | (q, σ) ∈ E} ∂Λ := by
  have hk := T.hk
  have hw := Sp.bd.bed.valid
  obtain ⟨mw, eL⟩ := wlk_eq (Φ := Φ) hk hw Sp.bd.bed.cht
  set μ₀ := (passWord Φ.k (sd Φ) w).field Φ.k with hμ₀
  have : IsProbabilityMeasure μ₀ := N7_1F.isProb_word Φ.k _
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  rw [eL] at h1 hΛ ⊢
  obtain ⟨D, g, mD, mg, hD, hg⟩ := exists_cut T (Z := Cvs) (c := id) measurable_id
  -- the point, the event and the test
  let q : Cst × Curve → Qt := fun z => qf Φ (Pf z)
  have mq : Measurable q := (meas_qf T.geo).comp H.mP
  let cv : Qt → Cvs := fun q => ((x, y), q)
  have mcv : Measurable cv := measurable_const.prodMk measurable_id
  let F : Set (Qt × Curve) := {z | (cv z.1, z.2) ∈ D ∧ (z.1, g (cv z.1, z.2)) ∈ E}
  have mcz : Measurable fun z : Qt × Curve => (cv z.1, z.2) := (mcv.comp measurable_fst).prodMk measurable_snd
  have mF : MeasurableSet F := (mcz mD).inter ((measurable_fst.prodMk (mg.comp mcz)) hE)
  let ψ : Qt → ℝ≥0∞ := fun q => St q {σ | (q, σ) ∈ E}
  have mψ : Measurable ψ := Kernel.measurable_kernel_prodMk_left hE
  have hψ : ∀ q ∈ S, ψ q = (Z q).d.law Φ.k {x | (q, x) ∈ F} := fun q hq => by
    obtain ⟨L, h2, h3⟩ := hZ q hq
    obtain ⟨e1, e2, e3, e4⟩ := L.env
    have R := N11_4Sha.live_ready T Sp.mid Sp.bef Sp.dum Sp.bd L
    have h4 := law_stroke T R (h2 ▸ hμ) mD mg hD hg (E := {σ | (q, σ) ∈ E}) (measurable_prodMk_left hE)
    rw [e1, e2, e3, e4] at h4
    show St q _ = _
    rw [h3]; exact h4
  let G' : Set (Cst × Curve) := {z | z ∈ G ∧ q z ∈ S ∧ wy (q z) = Pf z}
  have mG' : MeasurableSet G' := H.mG.inter ((mq mS).inter (measurableSet_eq_fun (meas_wy.comp mq) H.mP))
  let K : Set (Cst × Curve) := {z | (q z, Rf z) ∈ F}
  have mK : MeasurableSet K := (mq.prodMk H.mR) mF
  let N : ℕ → Set HField := fun n => lv Φ.k (sd Φ) w n ∩ sn Φ.k (sd Φ) w n ⁻¹' G'
  let M : ℕ → Set HField := fun n => sn Φ.k (sd Φ) w n ⁻¹' K
  have nl : ∀ n, NullMeasurableSet (lv Φ.k (sd Φ) w n) μ₀ := fun n => (ind (t := sd Φ) hk hw n).nul
  have ms : ∀ n, AEMeasurable (sn Φ.k (sd Φ) w n) (μ₀.restrict (lv Φ.k (sd Φ) w n)) := aemeas_sn hk hw
  have np : ∀ n {V : Set (Cst × Curve)}, MeasurableSet V → NullMeasurableSet (lv Φ.k (sd Φ) w n ∩ sn Φ.k (sd Φ) w n ⁻¹' V) μ₀ := fun n V hV => by
    rw [inter_comm]
    exact (nullMeasurableSet_restrict (nl n)).1 ((ms n).nullMeasurableSet_preimage hV)
  have eNM : ∀ n, N n ∩ M n = lv Φ.k (sd Φ) w n ∩ sn Φ.k (sd Φ) w n ⁻¹' (G' ∩ K) := fun n => by
    ext h; exact ⟨fun h => ⟨h.1.1, h.1.2, h.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩
  -- within a stroke of `N n` the walk goes through the point
  have at_N : ∀ᵐ h ∂μ₀, ∀ n, h ∈ N n → q (sn Φ.k (sd Φ) w n h) ∈ S ∧ Pf (sn Φ.k (sd Φ) w n h) = wy (q (sn Φ.k (sd Φ) w n h)) ∧
      (wy (q (sn Φ.k (sd Φ) w n h))).Prefix (wk Φ (sd Φ) w φ h) ∧ Φ.front (wk Φ (sd Φ) w φ h) = (q (sn Φ.k (sd Φ) w n h)).1 ∧ Φ.Dep y (wk Φ (sd Φ) w φ h) := by
    filter_upwards [H.pre] with h hp n hn
    obtain ⟨a1, a2, a3, a4⟩ := hn
    have p := a4 ▸ hp n a1 a2
    exact ⟨a3, a4.symm, p, goes_front T.geo (hZ _ a3).1.way p⟩
  have cov : ∀ᵐ h ∂μ₀, ∀ z ∈ S, (wy z).Prefix (wk Φ (sd Φ) w φ h) → ∃ n, h ∈ N n ∧ q (sn Φ.k (sd Φ) w n h) = z := by
    filter_upwards [H.cov] with h hc z hz hp
    obtain ⟨n, a1, a2, a3⟩ := hc z hz hp
    have e : q (sn Φ.k (sd Φ) w n h) = z := by
      show qf Φ (Pf _) = z
      rw [a3]; exact qf_way T.geo (hZ z hz).1.way (hZ z hz).1.link
    exact ⟨n, ⟨a1, a2, by rw [e]; exact hz, by rw [e]; exact a3.symm⟩, e⟩
  refine glue mw (N := N) (M := M) (q := fun n h => q (sn Φ.k (sd Φ) w n h)) (fun n => np n mG') (fun n => by rw [eNM]; exact np n (mG'.inter mK))
    (fun n => ?_) ?_ (S := S) (A₁ := fun E => {c | Φ.Dep y c ∧ ∃ m, (Φ.front c, m) ∈ S ∩ E ∧ (way (Φ.front c) m).Prefix c}) (fun E' _ => ?_) ?_ hΛ mψ fun n => ?_
  · refine (mq.comp_aemeasurable (ms n)).mono_measure (Measure.restrict_mono_set _ inter_subset_left)
  · filter_upwards [at_N, ae_of_ae_map mw h1, H.uni] with h a b d n m hn hm
    obtain ⟨n1, n2, n3, n4, -⟩ := a n hn
    obtain ⟨m1, m2, m3, m4, -⟩ := a m hm
    refine d n m hn.1 hm.1 hn.2.1 hm.2.1 ?_
    have e : (q (sn Φ.k (sd Φ) w n h)).2 = (q (sn Φ.k (sd Φ) w m h)).2 := by
      refine b _ _ ?_ ?_ ?_ ?_
      · rw [n4]; exact n1
      · rw [n4]; exact n3
      · rw [m4]; exact m1
      · rw [m4]; exact m3
    rw [n2, m2, Prod.ext (n4.symm.trans m4) e]
  · filter_upwards [at_N, cov] with h a b
    constructor
    · rintro ⟨-, m, ⟨h2, h3⟩, h4⟩
      obtain ⟨n, h5, h6⟩ := b _ h2 h4
      exact ⟨n, h5, by rw [h6]; exact h3⟩
    · rintro ⟨n, hn, h2⟩
      obtain ⟨n1, -, n3, n4, n5⟩ := a n hn
      refine ⟨n5, (q (sn Φ.k (sd Φ) w n h)).2, ?_, ?_⟩
      · rw [n4]; exact ⟨n1, h2⟩
      · rw [n4]; exact n3
  · filter_upwards [at_N, cov, H.nxt] with h a b d
    constructor
    · rintro ⟨-, m, σ, h2, h3, h4, h5⟩
      set z : Qt := (Φ.front (wk Φ (sd Φ) w φ h), m) with hz
      obtain ⟨L, -, -⟩ := hZ z h2
      have tip : m.finish = σ.start := ((live_tip T Sp.bd.bed L).symm.trans h3.start.symm)
      obtain ⟨j1, j2⟩ := way_join T.geo L.way L.link tip
      have h4' : ((wy z).join σ).Prefix (wk Φ (sd Φ) w φ h) := j1 ▸ h4
      obtain ⟨n, h6, h7⟩ := b z h2 (StrongMarkov.prefix_trans (N10_9Fin.prefix_join j2) h4')
      obtain ⟨-, n2, -⟩ := a n h6
      rw [h7] at n2
      obtain ⟨t, ht, e, hc⟩ := (d n h6.1 h6.2.1 z h2 n2 σ).1 ⟨h3, h4'⟩
      refine ⟨n, h6, ?_⟩
      show (cv (q _), Rf _) ∈ D ∧ (q _, g (cv (q _), Rf _)) ∈ E
      rw [h7]
      rw [e] at hc h5
      exact ⟨(hD (cv z, Rf (sn Φ.k (sd Φ) w n h))).2 ⟨t, ht, hc⟩, by rw [hg (cv z, Rf (sn Φ.k (sd Φ) w n h)) t ht hc]; exact h5⟩
    · rintro ⟨n, hn, h2, h3⟩
      obtain ⟨n1, n2, n3, n4, n5⟩ := a n hn
      set z : Qt := q (sn Φ.k (sd Φ) w n h) with hz
      obtain ⟨t, ht, hc⟩ := (hD (cv z, Rf (sn Φ.k (sd Φ) w n h))).1 h2
      rw [hg (cv z, Rf (sn Φ.k (sd Φ) w n h)) t ht hc] at h3
      obtain ⟨s1, s2⟩ := (d n hn.1 hn.2.1 z n1 n2 _).2 ⟨t, ht, rfl, hc⟩
      obtain ⟨L, -, -⟩ := hZ z n1
      have tip : z.2.finish = ((Rf (sn Φ.k (sd Φ) w n h)).part 0 t).start := ((live_tip T Sp.bd.bed L).symm.trans s1.start.symm)
      obtain ⟨j1, -⟩ := way_join T.geo L.way L.link tip
      refine ⟨n5, z.2, (Rf (sn Φ.k (sd Φ) w n h)).part 0 t, ?_, ?_, ?_, ?_⟩
      · rw [n4]; exact n1
      · rw [n4]; exact s1
      · rw [n4, j1]; exact s2
      · rw [n4]; exact h3
  · have key := int_two hk hw (E₁ := (G' ∩ K).indicator fun _ => 1) (E₂ := G'.indicator fun z => ψ (q z)) (measurable_const.indicator (mG'.inter mK))
      ((mψ.comp mq).indicator mG') (fun z hz => by
        have : z ∉ G' := fun h => hz (H.rdy z h.1)
        rw [indicator_of_notMem fun h => this h.1, indicator_of_notMem this]) (fun c h hR hS hr => by
        have := H.one c h hR hS hr F ψ mF mψ hψ
        refine Eq.trans (lintegral_congr fun a => ?_) (this.trans (lintegral_congr fun a => ?_))
        · by_cases h : (st c, pth a) ∈ G' ∩ K
          · rw [indicator_of_mem h, if_pos ⟨h.1.1, h.1.2.1, h.1.2.2, h.2⟩]
          · rw [indicator_of_notMem h, if_neg fun h' => h ⟨⟨h'.1, h'.2.1, h'.2.2.1⟩, h'.2.2.2⟩]
        · by_cases h : (st c, pth a) ∈ G'
          · rw [indicator_of_mem h, if_pos ⟨h.1, h.2.1, h.2.2⟩]
          · rw [indicator_of_notMem h, if_neg fun h' => h ⟨h'.1, h'.2.1, h'.2.2⟩]) n
    have n1 : NullMeasurableSet (sn Φ.k (sd Φ) w n ⁻¹' (G' ∩ K)) (μ₀.restrict (lv Φ.k (sd Φ) w n)) := (ms n).nullMeasurableSet_preimage (mG'.inter mK)
    have n2 : NullMeasurableSet (sn Φ.k (sd Φ) w n ⁻¹' G') (μ₀.restrict (lv Φ.k (sd Φ) w n)) := (ms n).nullMeasurableSet_preimage mG'
    have e1 : ∫⁻ h in lv Φ.k (sd Φ) w n, (G' ∩ K).indicator (fun _ => (1 : ℝ≥0∞)) (sn Φ.k (sd Φ) w n h) ∂μ₀ = μ₀ (N n ∩ M n) := by
      rw [eNM, inter_comm (lv Φ.k (sd Φ) w n), ← Measure.restrict_apply₀ n1, ← lintegral_indicator_one₀ n1]; rfl
    have e2 : ∫⁻ h in lv Φ.k (sd Φ) w n, G'.indicator (fun z => ψ (q z)) (sn Φ.k (sd Φ) w n h) ∂μ₀ = ∫⁻ h in N n, ψ (q (sn Φ.k (sd Φ) w n h)) ∂μ₀ := by
      have : (μ₀.restrict (N n)) = (μ₀.restrict (lv Φ.k (sd Φ) w n)).restrict (sn Φ.k (sd Φ) w n ⁻¹' G') := by
        rw [Measure.restrict_restrict₀ n2, inter_comm (sn Φ.k (sd Φ) w n ⁻¹' G')]
      rw [this, ← lintegral_indicator₀ n2]; rfl
    rw [← e1, ← e2]; exact key

end IGBlueprint.Lib.N11_4Shl
