import IGBlueprint.Lib.N11_4ShaGeo
import IGBlueprint.Lib.N11_4SdoOkv
import IGBlueprint.Lib.N11_4SdgThn
import IGBlueprint.Lib.N11_4SdvLen

/-! # Node 11.4, a state is ready: what is read at a cursor of the pass

`Pas`: a cursor of the pass beside `x`, whose path keeps off `x`. `mid_cur`, `flank_cur`, `both_cur`: the readings. `cst_cur`: near the ends the word has no
jumps, but where the path has touched the flank at a boxed end. `thin_cl`: the clause `thin`. `lane_cl`: the clause `lane`. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Sha
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sch
open IGBlueprint.Lib.N7_3Fin
open IGBlueprint.Lib.N11_4Sdm (wal rdg wnd core)
open IGBlueprint.Lib.N11_4Sdg (Cht BedOf sd)
open IGBlueprint.Lib.N11_4Sdj (Geo Before)
open IGBlueprint.Lib.N11_4Sdo (ray_sign ray_eq)

variable {A : Scheme} {Φ : Strand A} {x y : Curve} {w : Wall} {φ : SphereMap} {n : ℕ} {B : ℝ} {Dm : ℝ} {h : HField} {c : Cursor} {t : Side} {v : ℝ}

/-- A cursor of the pass beside `x`. -/
structure Pas (Φ : Strand A) (Dm : ℝ) (x y : Curve) (w : Wall) (φ : SphereMap) (n : ℕ) (B : ℝ) (h : HField) (c : Cursor) : Prop where
  hk : ordinary Φ.k
  hp : Φ.p.valid
  geo : Geo Φ
  ok : Φ.OK Dm
  hy : Before Φ y
  hx : Middle x
  bd : Bd Φ w φ n B x y
  st : St Φ.k (sd Φ) w h c
  off : Disjoint (φ '' c.past.trace) x.openTrace

namespace Pas
variable (K : Pas Φ Dm x y w φ n B h c)
include K

theorem ln : Ln (sd Φ) φ (wal Φ y) x.openTrace := ln_of K.hy K.hx K.bd.bed

theorem pos : 0 < Φ.k := K.hk.1

omit K in
theorem wal_closed (y : Curve) : IsClosed (wal Φ y) := N9_8.isClosed_trace _

theorem line : Continuous fun u : ℝ => φ (c.chart (realPt u)) :=
  (K.ln.cont.comp K.st.trav.emb.cont K.st.trav.emb.maps).comp_continuous (OnePoint.continuous_coe.comp Complex.continuous_ofReal) realPt_mem

/-- The tip lies on the flank. -/
theorem tip_wal : φ (c.chart (pt 0)) ∈ wal Φ y := by
  have hc : Continuous fun r : ℝ => φ (c.chart (realPt ((sd Φ).sign * r))) := K.line.comp (continuous_const.mul continuous_id)
  have h1 : Tendsto (fun r : ℝ => φ (c.chart (realPt ((sd Φ).sign * r)))) (𝓝[>] 0) (𝓝 (φ (c.chart (pt 0)))) := by
    have := hc.tendsto 0
    rw [mul_zero, realPt_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine (wal_closed y).mem_of_tendsto h1 ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  obtain ⟨q, hq, e⟩ := trav_ray K.st.trav (ray_sign (s := sd Φ) hr).1
  rw [← e]; exact K.ln.own q hq

/-- The two common points of the flank and the middle. -/
theorem ends_wal : pt 0 ∈ wal Φ y ∧ pole ∈ wal Φ y := by
  have L := lane_of K.hx K.bd.bed
  have h1 := K.ln.zero
  have h2 := K.ln.inf
  rw [L.base] at h1; rw [L.goal] at h2
  rcases ends_two Φ.a with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rw [e1] at h1; rw [show Φ.b = N11_4Sdj.oth Φ.a from (N11_4Sdj.oth_A _).symm, e2] at h2; exact ⟨h1, h2⟩
  · rw [e1] at h1; rw [show Φ.b = N11_4Sdj.oth Φ.a from (N11_4Sdj.oth_A _).symm, e2] at h2; exact ⟨h2, h1⟩

/-- The end points of the middle. -/
theorem x_ends {q : Sph} (hq : q ∈ x.trace) (hX : q ∉ x.openTrace) : q = Φ.a.turn (pt 0) ∨ q = Φ.b.turn (pt 0) := by
  have h0 : q = pt 0 ∨ q = pole := by
    rcases x_open K.hx hq with h | h | h
    exacts [Or.inl h, Or.inr h, absurd h hX]
  rcases ends_two Φ.a with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, show Φ.b = N11_4Sdj.oth Φ.a from (N11_4Sdj.oth_A _).symm, e2]
  · exact h0
  · exact h0.symm

theorem ne_goal (v : ℝ) : φ (c.chart (realPt v)) ≠ Φ.b.turn (pt 0) := fun e => by
  have h1 := K.ln.inj (K.st.trav.emb.maps (realPt_mem v)) N17_2Chart.pole_mem (e.trans (lane_of K.hx K.bd.bed).goal.symm)
  exact OnePoint.coe_ne_infty _ (K.st.trav.emb.inj (realPt_mem v) N17_2Chart.pole_mem (h1.trans K.st.trav.emb.inf.symm))

/-! ### The readings -/

theorem mid_cur (hv : v ∈ t.ray) (hX : φ (c.chart (realPt v)) ∈ x.openTrace) : c.w.cum t |v| = avoid Φ.k := by
  rcases side_two (sd Φ) t with rfl | rfl
  · obtain ⟨-, -, -, -, h1, -⟩ := own K.ln K.st K.pos hv
    exact absurd hX h1
  · rcases opp_cases K.ln K.st K.off K.pos hv with ⟨-, -, h1⟩ | ⟨-, h1⟩
    · exact h1
    · exact absurd hX h1

omit K in
theorem fp_ray {q : ℝ} (hq : q ∈ (sd Φ).ray) : fp (sd Φ) φ |q| = φ (realPt q) := by unfold fp; rw [← (ray_eq hq).1]

theorem flank_cur (hv : v ∈ t.ray) (H : ∀ᶠ u in 𝓝 v, c.w.cum t |u| = c.w.cum t |v|) (hW : φ (c.chart (realPt v)) ∈ wal Φ y)
    (hP : φ (c.chart (realPt v)) ∉ φ '' c.past.trace) : c.w.cum t |v| = rdg Φ (φ (c.chart (realPt v))) := by
  rcases side_two (sd Φ) t with rfl | rfl
  · obtain ⟨q, hq, e, -, -, -, h1⟩ := own K.ln K.st K.pos hv
    have h2 := val_read K.hp K.hx K.bd (ray_eq hq).2 (cst_own K.st K.pos hv e hq H)
    rw [fp_ray hq, ← e] at h2
    rw [h1, h2]; ring
  · rcases opp_cases K.ln K.st K.off K.pos hv with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact absurd h1 (disjoint_left.1 K.ln.dj hW)
    · exact absurd (mem_image_of_mem φ h1) hP

theorem both_cur (hv : v ∈ t.ray) (H : ∀ᶠ u in 𝓝 v, c.w.cum t |u| = c.w.cum t |v|)
    (hW : ∀ᶠ u : ℝ in 𝓝 v, φ (c.chart (realPt u)) ∈ φ '' c.past.trace ∩ wal Φ y) : c.w.cum t |v| = -2 - rdg Φ (φ (c.chart (realPt v))) := by
  rcases side_two (sd Φ) t with rfl | rfl
  · obtain ⟨-, -, -, -, -, h1, -⟩ := own K.ln K.st K.pos hv
    exact absurd hW.self_of_nhds.1 h1
  · obtain ⟨q, hq, e, h1, h2⟩ := cst_opp K.ln K.st K.pos hv H (hW.mono fun _ h => h.2)
    have h3 := val_read K.hp K.hx K.bd (ray_eq hq).2 h1
    rw [fp_ray hq, ← e] at h3
    rw [h2, h3]; ring

/-! ### No marks near the ends -/

/-- **Near the ends the word has no jumps**, but where the path has touched the flank at a boxed end. -/
theorem cst_cur (hv : v ∈ t.ray) (hb : Disjoint (φ '' c.past.trace) (core Φ Φ.b))
    (ha : ¬Boxed Φ.i Φ.a Φ.u → φ '' c.past.trace ∩ wnd Φ Φ.a ⊆ wal Φ y)
    (hq : (φ (c.chart (realPt v)) ∈ wnd Φ Φ.a ∧ φ (c.chart (realPt v)) ≠ Φ.a.turn (pt 0) ∧
      ¬(Boxed Φ.i Φ.a Φ.u ∧ φ (c.chart (realPt v)) ∈ φ '' c.past.trace ∩ wal Φ y)) ∨ φ (c.chart (realPt v)) ∈ core Φ Φ.b) :
    ∀ᶠ u in 𝓝 v, c.w.cum t |u| = c.w.cum t |v| := by
  have near : ∀ {U : Set Sph}, IsOpen U → φ (c.chart (realPt v)) ∈ U → ∀ᶠ u : ℝ in 𝓝 v, φ (c.chart (realPt u)) ∈ U := fun hU h =>
    K.line.continuousAt.eventually (hU.mem_nhds h)
  have hwin : ∃ e, φ (c.chart (realPt v)) ∈ wnd Φ e := hq.elim (fun h => ⟨_, h.1⟩) fun h => ⟨_, core_wnd K.geo h⟩
  obtain ⟨e, he⟩ := hwin
  have cst : ∀ q ∈ (sd Φ).ray, c.chart (realPt v) = realPt q → ∀ᶠ r in 𝓝 |q|, w.val r = w.val |q| := fun q hq e1 =>
    win_cst K.hp K.geo K.ok K.hy K.hx K.bd (ray_eq hq).2 (e := e) (by rw [fp_ray hq, ← e1]; exact he)
  rcases side_two (sd Φ) t with rfl | rfl
  · obtain ⟨q, hq, e1, -⟩ := own K.ln K.st K.pos hv
    exact own_cst K.st K.pos hv e1 (cst q hq e1)
  rcases opp_cases K.ln K.st K.off K.pos hv with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
  · have cp : IsClosed (φ '' c.past.trace) := by
      rw [← (map_facts K.st.trav.walk.sub K.ln.cont).2.2]; exact N9_8.isClosed_trace _
    filter_upwards [near cp.isOpen_compl h2, ray_nhds hv] with u h4 h5
    rcases opp_cases K.ln K.st K.off K.pos h5 with ⟨-, -, h6⟩ | ⟨h6, -⟩
    · rw [h6, h3]
    · exact absurd (mem_image_of_mem φ h6) h4
  have hP := mem_image_of_mem φ h1
  rcases hq with ⟨h3, h4, h5⟩ | h3
  swap
  · exact absurd h3 (disjoint_left.1 hb hP)
  have hx' : φ (c.chart (realPt v)) ∉ x.trace := fun h => (K.x_ends h h2).elim h4 (K.ne_goal v)
  have nx := near (N9_8.isClosed_trace x).isOpen_compl hx'
  have onP : ∀ᶠ u : ℝ in 𝓝 v, φ (c.chart (realPt u)) ∈ φ '' c.past.trace := by
    filter_upwards [nx, ray_nhds hv] with u h6 h7
    rcases opp_cases K.ln K.st K.off K.pos h7 with ⟨h8, -⟩ | ⟨h8, -⟩
    · exact absurd (by rw [N7_4.trace_eq_ends_union_openTrace x]; exact Or.inr h8) h6
    · exact mem_image_of_mem φ h8
  by_cases hW : φ (c.chart (realPt v)) ∈ wal Φ y
  · have hbx : ¬Boxed Φ.i Φ.a Φ.u := fun h => h5 ⟨h, hP, hW⟩
    refine opp_cst K.ln K.st K.pos hv ?_ cst
    filter_upwards [onP, near (N10_9Fin.isOpen_near _ _) h3] with u h6 h7 using ha hbx ⟨h6, h7⟩
  · have h6 := path_read K.ln K.st K.off K.pos hv hP hW
    filter_upwards [onP, near (wal_closed y).isOpen_compl hW, ray_nhds hv] with u h7 h8 h9
    rw [h6, path_read K.ln K.st K.off K.pos h9 h7 h8]

end Pas

/-! ### Two clauses -/

/-- The clause `lane`. -/
theorem lane_cl {u : Curve × Curve} {m : Curve} {d : ChordData} (hy : Before Φ y) (hx : Middle x) (b : BedOf Φ x y w φ)
    (h1 : (way u m).trace ⊆ φ '' closure half) (h2 : d.region ⊆ φ '' half) :
    ∃ φ V, N11_4Sdp.Lane Φ.a Φ.s (flk Φ x y Φ.s) x (N11_4Sdp.chartSide Φ.i Φ.s) φ V ∧ (way u m).trace ⊆ closure V ∧ d.region ⊆ V :=
  ⟨φ, _, lane_sdp hy hx b, h1.trans (ContinuousOn.image_closure (lane_of hx b).chart.2), h2⟩

theorem lane_half (hx : Middle x) (b : BedOf Φ x y w φ) : φ '' closure half ⊆ closure half :=
  (ContinuousOn.image_closure (lane_of hx b).chart.2).trans (closure_mono (lane_of hx b).sub)

/-- The clause `thin`. -/
theorem thin_cl {P : Curve} {d : ChordData} (hy : Before Φ y) (hd : d.good) (hb : Boxed Φ.i Φ.a Φ.u)
    (h : N11_4Sdj.ThinAt Φ.a (Φ.h Φ.a - 40 * Φ.L) P) (a b : ℝ) (hab : a < b) (hZ : ∀ r ∈ Ioo a b, d.f (realPt r) ∈ wnd Φ Φ.a) :
    ∃ r ∈ Ioo a b, d.f (realPt r) ∉ P.trace ∩ wal Φ y := by
  by_contra hc
  push Not at hc
  have hr : ∀ r ∈ Ioo a b, d.f (realPt r) ∈ closure Φ.s.physicalRay := fun r h1 =>
    ((ray_wal hy fun hi => by unfold N11_4Sde.Boxed at hb; rw [hi] at hb; exact le_of_lt hb).subset ⟨(hc r h1).2, hZ r h1⟩).1
  obtain ⟨p, q, hpq, hs⟩ := N11_4Sdg.real_span (F := fun t => d.f (realPt t)) (N11_4Rmt.line_cont hd.2.1)
    (fun p x ρ hρ => N11_4.fibre_no_interval hd.2.1 hd.2.2 p hρ) hab fun t ht => by
      rcases N11_4.closure_ray Φ.s (hr t ht) with h1 | ⟨-, ⟨r, -, rfl⟩, h1⟩
      · exact Or.inl h1
      · exact Or.inr ⟨r, h1.symm⟩
  obtain ⟨z, hz, h1⟩ := h p q hpq (by
    rintro - ⟨z, hz, rfl⟩
    obtain ⟨t, ht, e⟩ := hs z hz
    rw [← e]; exact hZ t ht)
  obtain ⟨t, ht, e⟩ := hs z hz
  exact h1 (e ▸ (hc t ht).1)

end IGBlueprint.Lib.N11_4Sha
