import IGBlueprint.Lib.N11_4ShaSta

/-! # Node 11.4, a state is ready: at the start of a stroke

`lau_ready`: a state with the mode `launch` is `Ready`. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Sha
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sch
open IGBlueprint.Lib.N7_3Fin
open IGBlueprint.Lib.N11_4Sdm (wal rdg wnd core Way Pt Ready Readings)
open IGBlueprint.Lib.N11_4Sdg (Cht BedOf sd)
open IGBlueprint.Lib.N11_4Sdj (Geo Before)
open Strand (Based)

variable {A : Scheme} {Φ : Strand A} {x y : Curve} {w : Wall} {φ : SphereMap} {n : ℕ} {B : ℝ} {Dm : ℝ} {h : HField} {c : Cursor} {u : Curve × Curve} {m : Curve}

theorem lau_ready (K : Pas Φ Dm x y w φ n B h c) (B₀ : Based Φ.p Φ.L A Φ.a Φ.J₀) (hmid : x ∈ Φ.mids false) (hdm : Φ.i = true → y = default)
    (W : Way Φ x y u m) (hl : m.start = u.1.finish) (hT : Boxed Φ.i Φ.a Φ.u → N11_4Sdj.ThinAt Φ.a (Φ.h Φ.a - 40 * Φ.L) (way u m)) (F : Far Φ y u m)
    (hr : c.w.ready) (e : strokePath φ c = way u m) {N : ℕ} {B' : ℝ} (hb : (tidyData φ c).bounded N B') :
    Ready Φ N B' ⟨x, y, .launch, u, m, tidyData φ c⟩ := by
  have L := lane_of K.hx K.bd.bed
  have E := K.st.trav.emb
  have ho := K.st.ord
  have tr : (way u m).trace = φ '' c.past.trace := by rw [← e]; exact (map_facts K.st.trav.walk.sub L.chart.2).2.2
  have fi : (way u m).finish = φ (c.chart (pt 0)) := by
    rw [← e]; show (c.past.map φ).finish = _
    rw [(map_facts K.st.trav.walk.sub L.chart.2).2.1, K.st.trav.tip]
  obtain ⟨f1, f2⟩ := way_facts K.geo W hl
  obtain ⟨h1, h2⟩ := extended_emb L.chart L.sub E
  obtain ⟨g5, g6⟩ := stroke_region K.st L.chart L.sub L.comp
  obtain ⟨-, t2, -⟩ := tidy_same K.pos ho
  have good : (tidyData φ c).good := ⟨t2.2 hr, h1, h2.trans L.sub⟩
  have hsub : (way u m).trace ⊆ φ '' closure half := by rw [tr]; exact image_mono K.st.trav.walk.sub
  have hh := hsub.trans (lane_half K.hx K.bd.bed)
  have eP : (⟨x, y, .launch, u, m, tidyData φ c⟩ : Pt).P = way u m := by
    show (way u m).through {φ (c.chart (pt 0))} = _
    rw [← fi]; exact N11_4Ssn.thr_finish W.simple
  have hPa := near_a K.geo B₀ K.hy W.simple W.start hh W.dep
  have hPb : Disjoint (φ '' c.past.trace) (core Φ Φ.b) := by
    rw [← tr, f1, disjoint_union_left]
    exact ⟨disjoint_left.2 fun q h1 h2 => disjoint_left.1 (wnd_dj K.geo) (hPa h1) (core_wnd K.geo h2), F.off⟩
  have cn : ∀ {t : Side} {v : ℝ}, v ∈ t.ray → v ∉ (tidyData φ c).w.marks → ∀ᶠ r in 𝓝 v, c.w.cum t |r| = c.w.cum t |v| := fun {t v} hv hm => by
    filter_upwards [cum_near (w := tidy c.w) (tidy_ordered ho) hv hm] with r h
    rwa [tidy_cum ho, tidy_cum ho] at h
  have cu : ∀ (t : Side) (r : ℝ), (tidyData φ c).w.cum t r = c.w.cum t r := fun t r => tidy_cum ho t r
  refine
    { around := ⟨hmid, hdm, K.hy⟩
      way := W
      lane := lane_cl K.hy K.hx K.bd.bed hsub h2
      good := good
      bounded := hb
      goal := by show φ (c.chart pole) = _; rw [E.inf, L.goal]
      region := by rw [eP, ← e]; exact g5
      banks := fun t => by
        rw [eP, ← e, dep_arr]
        exact (g6 t).trans (union_subset_union_left _ (L.banks t))
      readings := ⟨fun t v hv _ hX => (cu _ _).trans (K.mid_cur hv hX), fun t v hv hm _ hW hP => ?_, fun t v hv _ hP hW => ?_,
        fun t a b hab hI v hv hm => ?_⟩
      clean := fun v hv h0 => ?_
      link := hl
      thin := fun hbx a b hab hZ => by rw [eP]; exact thin_cl K.hy good hbx (hT hbx) a b hab hZ
      fresh := fun h => by cases h
      launch := fun _ => ⟨fi.symm.trans f2, ?_, F.fin, F.sofar, F.off⟩
      idle := fun h => by cases h }
  · rw [eP, tr] at hP
    exact (cu _ _).trans (K.flank_cur hv (cn hv hm) hW hP)
  · rw [eP, tr] at hP
    exact (cu _ _).trans (path_read K.ln K.st K.off K.pos hv hP hW)
  · refine (cu _ _).trans (K.both_cur (hab hv) (cn (hab hv) hm) ?_)
    filter_upwards [Ioo_mem_nhds hv.1 hv.2] with r hr
    have := hI r hr
    rw [eP, tr] at this
    exact ⟨this.1.2, this.2⟩
  · obtain ⟨t, h3, h4⟩ := tidy_jump ho hv h0
    rw [eP, tr]
    have ha : ¬Boxed Φ.i Φ.a Φ.u → φ '' c.past.trace ∩ wnd Φ Φ.a ⊆ wal Φ y := fun hbx => by
      rw [← tr]; exact way_wal K.geo B₀ K.hy W hh hl hbx F.sofar
    constructor
    · intro h5
      by_contra h6
      rw [not_or] at h6
      exact h4 (no_jump h3 (K.cst_cur h3 hPb ha (Or.inl ⟨h5, h6⟩)))
    · exact fun h5 => h4 (no_jump h3 (K.cst_cur h3 hPb ha (Or.inr h5)))
  · show m.finish ∈ wal Φ y
    rw [← f2, fi]; exact K.tip_wal

end IGBlueprint.Lib.N11_4Sha
