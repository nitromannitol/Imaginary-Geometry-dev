import IGBlueprint.Lib.N11_4ShaSta

/-! # Node 11.4, a state is ready: the first stroke at a boxed end

`fre_ready`: a state with the mode `fresh` is `Ready`: the first stroke is under way at the second gate of the box. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Sha
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sch
open IGBlueprint.Lib.N7_3Fin
open IGBlueprint.Lib.StrongMarkov
open IGBlueprint.Lib.N11_4Sdm (wal rdg wnd core Way Pt Ready Readings)
open IGBlueprint.Lib.N11_4Sdg (Cht BedOf sd Under)
open IGBlueprint.Lib.N11_4Sdj (Geo Before)
open IGBlueprint.Lib.N11_4Sdo (Cuw cuw_of DrawnV WallV wall_up wall_down chart_v Stk)
open IGBlueprint.Lib.N11_4ProtectedStroke (cont_zoom inj_zoom)
open Strand (Based)

variable {A : Scheme} {Φ : Strand A} {x y : Curve} {w : Wall} {φ : SphereMap} {n : ℕ} {B : ℝ} {Dm : ℝ} {h : HField} {c : Cursor} {u : Curve × Curve} {m : Curve}
  {z' b : Curve} {d : ChordData}

/-- The arc of the stage is the path back. -/
theorem seg_back {e : End} {l : ℝ} {g : ChordData} {Z : Set Sph} (hc : ContinuousOn g.f (closure half)) (hi : InjOn g.f (closure half))
    (G : N11_4Rgd.GateBy (zoomData e l g) Z (zoomEnd e l z') b) {a : Stage} {t : ℝ≥0} (C : Cuw g z' d a t) : (a.segment t).trace = b.trace := by
  have h1 : (zoomEnd e l z').trace = dilation (Real.exp (-(e.sign * l))) '' z'.trace := N62_6Fin.trace_map' (cont_zoom e l).continuousOn
  have h2 : (zoomEnd e l z').trace = dilation (Real.exp (-(e.sign * l))) '' (g.f '' b.trace) := by
    have h3 : ContinuousOn (zoomData e l g).f b.trace := ((cont_zoom e l).comp_continuousOn hc).mono G.sub
    rw [← G.img, N14_4.mapOnTrace_apply G.sub, N62_6Fin.trace_map' h3, ← image_comp]
    rfl
  have h3 := (image_injective.2 (inj_zoom e l)) (h1.symm.trans h2)
  rw [C.tr] at h3
  exact (hi.image_eq_image_iff C.sub G.sub).1 h3

theorem wall_of (G : Geo Φ) (hp : Φ.p.valid) (hx : Middle x) (b : BedOf Φ x y w φ) : WallV Φ w φ := by
  rcases Bool.eq_false_or_eq_true Φ.i with hi | hi
  · obtain ⟨rfl, rfl⟩ := b.up hi
    exact wall_up G hp hi hx
  · obtain ⟨a, v, hB, rfl, rfl⟩ := b.down hi
    exact wall_down G hp hi hx hB

theorem fre_ready (K : Pas Φ Dm x y w φ n B h c) (B₀ : Based Φ.p Φ.L A Φ.a Φ.J₀) (hmid : x ∈ Φ.mids false) (hdm : Φ.i = true → y = default)
    (W : Way Φ x y u m) (hl : m.start = u.1.finish) (hT : Boxed Φ.i Φ.a Φ.u → N11_4Sdj.ThinAt Φ.a (Φ.h Φ.a - 40 * Φ.L) (way u m))
    (hbx : Boxed Φ.i Φ.a Φ.u) (hm : m = Curve.const u.1.finish) (U : Under (sd Φ) w φ (frs Φ) (way u m) c z' b d)
    {N : ℕ} {B' : ℝ} (hb : (tidyData φ c).bounded N B') : Ready Φ N B' ⟨x, y, .fresh, u, m, d⟩ := by
  have L := lane_of K.hx K.bd.bed
  have E := K.st.trav.emb
  have ho := K.st.ord
  have S : DrawnV (frs Φ) x y (way u m) d w h φ (φ '' half) c z' b := by
    have V := wall_of K.geo K.hp K.hx K.bd.bed
    exact ⟨⟨L.chart, L.inj, L.sub, L.comp, L.base, L.goal, L.banks⟩, ⟨V.on, V.off⟩, K.st, U.stroke⟩
  have CV := chart_v (Φ := frs Φ) K.pos S
  obtain ⟨a, t, Q⟩ := S.stk (Φ := frs Φ) K.pos
  have tr := (S.trace (Φ := frs Φ) K.pos).1
  have C := Q.cut
  rw [Q.tr] at tr
  have gc : ContinuousOn (tidyData φ c).f (closure half) := L.chart.2.comp E.cont E.maps
  have gi : InjOn (tidyData φ c).f (closure half) := L.inj.comp E.inj E.maps
  have sb : (a.segment t).trace = b.trace := seg_back gc gi U.stroke.gate C
  have good : d.good := CV.good
  obtain ⟨f1, f2⟩ := way_facts K.geo W hl
  have hsub : (way u m).trace ⊆ φ '' closure half := by
    rw [tr, union_subset_iff, C.tr]
    refine ⟨image_mono K.st.trav.walk.sub, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    exact mem_image_of_mem φ (E.maps (C.sub hp))
  have hh := hsub.trans (lane_half K.hx K.bd.bed)
  have hreg : d.region ⊆ φ '' half := by
    obtain ⟨V, hV, hV2⟩ := segChart_chord C.stage C.pos
    obtain ⟨q, -, eq⟩ := hV
    rintro _ ⟨p, hp, rfl⟩
    rw [C.df]
    have h1 : segChart (a.segment t) p ∈ V := hV2.1.1.2.2.1.mapsTo hp
    rw [eq] at h1
    exact mem_image_of_mem φ (E.up (connectedComponentIn_subset _ _ h1).1)
  have eP : (⟨x, y, .fresh, u, m, d⟩ : Pt).P = way u m := by
    show (way u m).through {d.launch} = _
    rw [CV.tip]; exact N11_4Ssn.thr_finish W.simple
  have fm : m.finish = u.1.finish := by rw [hm]; exact const_finish _
  have hPu : (Φ.path (way u m)).trace ∪ m.trace = (Φ.path (way u m)).trace := by
    refine union_eq_left.2 ?_
    rw [show m.trace = {u.1.finish} by rw [hm]; exact DefectA06.trace_const _, singleton_subset_iff]
    have h1 := (front_path K.geo (way u m)).2
    rw [show Φ.cross (way u m) = u.1 from congrArg Prod.fst W.front] at h1
    rw [h1]; exact finish_mem _
  have hPa : (way u m).trace ⊆ wnd Φ Φ.a := by
    rw [f1, hPu]
    exact near_a K.geo B₀ K.hy W.simple W.start hh W.dep
  have hPb : Disjoint (way u m).trace (core Φ Φ.b) := disjoint_left.2 fun q h1 h2 => disjoint_left.1 (wnd_dj K.geo) (hPa h1) (core_wnd K.geo h2)
  have p0 : φ '' c.past.trace ⊆ (way u m).trace := by rw [tr]; exact subset_union_left
  have p1 : z'.trace ⊆ (way u m).trace := by rw [tr]; exact subset_union_right
  have line : Continuous fun r : ℝ => d.f (realPt r) := N11_4Rmt.line_cont good.2.1
  have ev : ∀ {N : Set Sph}, IsOpen N → ∀ {v : ℝ}, d.f (realPt v) ∈ N → ∀ᶠ q : ℝ in 𝓝 v, d.f (realPt q) ∈ N := fun hN v hv =>
    line.continuousAt.eventually (hN.mem_nhds hv)
  have bk : ∀ (t : Side) (v : ℝ), v ∈ t.ray → d.f (realPt v) ∈ wal Φ y ∪ x.trace ∪ (way u m).trace := fun t v hv => by
    rcases CV.banks t (mem_image_of_mem d.f ⟨v, hv, rfl⟩) with h1 | h1
    · refine Or.inl ?_
      have h2 : d.f (realPt v) ∈ ⋃ t, (flk Φ x y t).trace := mem_iUnion.2 ⟨_, h1⟩
      rwa [N11_4Sdo.flk_union, flk_wal] at h2
    · exact Or.inr h1
  refine
    { around := ⟨hmid, hdm, K.hy⟩
      way := W
      lane := lane_cl K.hy K.hx K.bd.bed hsub hreg
      good := good
      bounded := by rw [U.stroke.dom]; exact U.stroke.gate.bounded N B' hb
      goal := CV.goal
      region := by rw [eP]; exact CV.region
      banks := fun t => by rw [eP, dep_arr]; exact CV.banks t
      readings := ⟨fun τ v hv _ hX => ?_, fun τ v hv hm _ hW hP => ?_, fun τ v hv _ hP hW => ?_, fun τ a b hab hI v hv hm => ?_⟩
      clean := fun v hv h0 => ?_
      link := hl
      thin := fun hbx a b hab hZ => by rw [eP]; exact thin_cl K.hy good hbx (hT hbx) a b hab hZ
      fresh := fun _ => ⟨hbx, hm, CV.tip.trans (f2.trans fm)⟩
      launch := fun h => by cases h
      idle := fun h => by cases h }
  · have hz : d.f (realPt v) ∉ z'.trace := fun h => disjoint_left.1 W.off (p1 h) hX
    obtain ⟨x₀, hx₀, e1, e2, -⟩ := Q.old hv hz
    have hX : d.f (realPt v) ∈ x.openTrace := hX
    rw [e1] at hX
    exact e2.trans (K.mid_cur hx₀ hX)
  · rw [eP] at hP
    have hz : d.f (realPt v) ∉ z'.trace := fun h => hP (p1 h)
    obtain ⟨x₀, hx₀, e1, e2, e3⟩ := Q.old hv hz
    have H : ∀ᶠ r in 𝓝 x₀, c.w.cum τ |r| = c.w.cum τ |x₀| := by
      have h1 := e3 (fun p => ∀ x' ∈ τ.ray, p = φ (c.chart (realPt x')) → c.w.cum τ |x'| = c.w.cum τ |x₀|) (by
        filter_upwards [cum_near good.1.1 hv hm, ev (N9_8.isClosed_trace z').isOpen_compl hz, ray_nhds hv] with r h1 h2 h3 x' hx' e
        obtain ⟨x₁, -, e4, e5, -⟩ := Q.old h3 h2
        have h4 : x₁ = x' := realPt_inj (gi (realPt_mem _) (realPt_mem _) (e4.symm.trans e))
        rw [← h4, ← e5, h1, e2])
      filter_upwards [h1, ray_nhds hx₀] with r h1 h2 using h1 r h2 rfl
    have hW : d.f (realPt v) ∈ wal Φ y := hW
    have hP : d.f (realPt v) ∉ (way u m).trace := hP
    show _ = rdg Φ (d.f (realPt v))
    rw [e1] at hW hP ⊢
    exact e2.trans (K.flank_cur hx₀ H hW fun h => hP (p0 h))
  · rw [eP] at hP
    have hW : d.f (realPt v) ∉ wal Φ y := hW
    have hP : d.f (realPt v) ∈ (way u m).trace := hP
    have hx' : d.f (realPt v) ∉ x.trace := fun h => by
      obtain ⟨e0, ei⟩ := K.ends_wal
      rcases x_open K.hx h with h | h | h
      · exact hW (h ▸ e0)
      · exact hW (h ▸ ei)
      · exact disjoint_left.1 W.off hP h
    have nW := ev (Pas.wal_closed y).isOpen_compl hW
    refine Q.rd_path hv (N := (wal Φ y)ᶜ) ?_ nW fun r hr h => absurd (K.ln.own r hr) h
    filter_upwards [nW, ev (N9_8.isClosed_trace x).isOpen_compl hx', ray_nhds hv] with r h1 h2 h3
    rw [Q.tr, ← tr]
    exact (bk τ r h3).resolve_left fun h => h.elim h1 h2
  · exfalso
    rw [eP] at hI
    obtain ⟨r, hr, h1⟩ := thin_cl K.hy good hbx (hT hbx) a b (hv.1.trans hv.2) fun r hr => hPa (hI r hr).1.2
    exact h1 ⟨(hI r hr).1.2, (hI r hr).2⟩
  · rw [eP]
    show (d.f (realPt v) ∈ _ → d.f (realPt v) = _ ∨ _ ∧ d.f (realPt v) ∈ _) ∧ d.f (realPt v) ∉ _
    have hv : v ∈ (a.reword (tidy c.w) t).marks := C.dw ▸ hv
    have onP : d.f (realPt v) ∈ (way u m).trace → d.f (realPt v) ∈ wal Φ y →
        (d.f (realPt v) ∈ wnd Φ Φ.a → d.f (realPt v) = Φ.a.turn (pt 0) ∨ (Boxed Φ.i Φ.a Φ.u ∧ d.f (realPt v) ∈ (way u m).trace ∩ wal Φ y)) ∧
          d.f (realPt v) ∉ core Φ Φ.b := fun h1 h2 => ⟨fun _ => Or.inr ⟨hbx, h1, h2⟩, disjoint_left.1 hPb h1⟩
    rcases N11_4GateGeom.bank_marks (tidy_ordered ho) C.stage C.word C.pos hv h0 with h1 | ⟨m₀, hm₀, h1⟩
    · have h2 : d.f (realPt v) ∈ z'.trace := by rw [C.tr, C.df]; exact mem_image_of_mem _ h1
      refine onP (p1 h2) ?_
      rw [C.df]
      show φ (c.chart _) ∈ _
      rcases closed_cases (C.sub h1) with h3 | h3 | ⟨r, h3⟩
      · exact absurd h3 (N11_4GateGeom.mark_off_half (tidy_ordered ho) C.stage C.word C.pos hv h0)
      · rw [h3, E.inf]; exact K.ln.inf
      · rw [h3] at h1 ⊢
        rcases lt_trichotomy ((sd Φ).sign * r) 0 with h4 | h4 | h4
        · exact absurd ⟨r, opp_ray.2 h4, rfl⟩ (disjoint_left.1 U.off (sb ▸ h1))
        · rw [(mul_eq_zero.1 h4).resolve_left (sign_ne _), realPt_zero]; exact K.tip_wal
        · obtain ⟨-, -, -, h5, -⟩ := own K.ln K.st K.pos (v := r) h4
          exact h5
    · have e1 : d.f (realPt v) = φ (c.chart (realPt m₀)) := by rw [C.df, h1]; rfl
      by_cases h2 : m₀ = 0
      · rw [h2, realPt_zero] at e1
        refine onP (p0 ?_) (e1 ▸ K.tip_wal)
        rw [e1, ← K.st.trav.tip]; exact mem_image_of_mem φ (finish_mem _)
      obtain ⟨t', h3, h4⟩ := tidy_jump ho hm₀ h2
      rw [e1]
      constructor
      · intro h5
        by_contra h6
        rw [not_or] at h6
        exact h4 (no_jump h3 (K.cst_cur h3 (hPb.mono_left p0) (fun h => absurd hbx h) (Or.inl ⟨h5, h6.1, fun h7 => h6.2 ⟨h7.1, p0 h7.2.1, h7.2.2⟩⟩)))
      · exact fun h5 => h4 (no_jump h3 (K.cst_cur h3 (hPb.mono_left p0) (fun h => absurd hbx h) (Or.inr h5)))

end IGBlueprint.Lib.N11_4Sha
