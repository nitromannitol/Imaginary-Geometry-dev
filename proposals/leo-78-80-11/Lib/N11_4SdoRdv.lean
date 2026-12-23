import IGBlueprint.Lib.N11_4SdoRds
import IGBlueprint.Lib.N11_4SdoFlk
import IGBlueprint.Lib.N9_4Conjugate

/-! # Node 11.4, the end of a side: the readings of `FineV`

`rO`, `rW`: the readings off the wall and along the wall. `reads_v`: `ReadsV` as far as the marks are clear. `readings_v`: the clause `readings` of `OKV`. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Classical NNReal

namespace IGBlueprint.Lib.N11_4Sdo
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda
open IGBlueprint.Lib.N7_3Fin (St)
open IGBlueprint.Lib.N11_4Sdj (Geo Before)
open Strand (Based)

variable {A : Scheme} {Φ : Strand A} {x y : Curve} {u : Curve × Curve} {m : Curve} {d : ChordData} {W : Wall} {h : HField} {φ : SphereMap} {V : Region}
  {c : Cursor} {z b : Curve} {Dm : ℝ}

def rO (Φ : Strand A) (t : Side) : ℝ := if t = sd Φ then -2 else avoid Φ.k
def rW (Φ : Strand A) (t : Side) : ℝ := if t = sd Φ then wv Φ - 2 else avoid Φ.k

theorem wv_pos (hb : N11_4Sde.Boxed Φ.i Φ.b Φ.u) : 0 < wv Φ := by
  unfold N11_4Sde.Boxed at hb; unfold wv
  split_ifs at hb ⊢
  · exact hb
  · linarith

theorem rW_gt (hk : ordinary Φ.k) (hb : N11_4Sde.Boxed Φ.i Φ.b Φ.u) (t : Side) : -2 < rW Φ t := by
  unfold rW
  split_ifs
  · linarith [wv_pos hb]
  · exact N9_4.conj_avoid_gt hk

theorem arrive_sd (Φ : Strand A) : arriveSide Φ.b (sd Φ) = Φ.s := by
  unfold Strand.b sd
  rcases Bool.eq_false_or_eq_true Φ.i with hi | hi
  · rw [hi]; rfl
  · rw [hi]; show Φ.s.opp.opp = Φ.s
    cases Φ.s <;> rfl

theorem ne_sd {t : Side} (h : t ≠ sd Φ) : t = (sd Φ).opp := by
  revert h; cases sd Φ <;> cases t <;> intro h <;> first | rfl | exact absurd rfl h

theorem DrawnV.stk (hk : 0 < Φ.k) (S : DrawnV Φ x y (way u m) d W h φ V c z b) :
    ∃ (a : Stage) (t : ℝ≥0), Stk Φ.k (sd Φ) W h c φ z d a t := by
  obtain ⟨a, t, C⟩ := S.cut (stroke_v hk S).good.2.1.2
  exact ⟨a, t, hk, S.st, S.lane.chart.2, S.lane.inj, C⟩

/-- **The readings as far as the marks are clear.** -/
theorem reads_v (hk : 0 < Φ.k) (ho : d.w.ordered) (S : DrawnV Φ x y (way u m) d W h φ V c z b) {R : ℝ} (hR : 0 ≤ R) (hc : Φ.p.clearEnds (Φ.D - 2*R)) :
    ReadsV (Φ.b.near (Φ.h Φ.b - R)) Φ.s (rO Φ) (rW Φ) (chd Φ x y u m (tid d)) := by
  obtain ⟨a, t, K⟩ := S.stk hk
  have tr := (S.trace hk).1
  have CV := chart_v hk S
  have hO := N10_9Fin.isOpen_near Φ.b (Φ.h Φ.b - R)
  have dc : Continuous fun q : ℝ => d.f (realPt q) := N11_4Rmt.line_cont CV.good.2.1
  have ev : ∀ {N : Set Sph}, IsOpen N → ∀ {v : ℝ}, d.f (realPt v) ∈ N → ∀ᶠ q : ℝ in 𝓝 v, d.f (realPt q) ∈ N := fun hN v hv =>
    dc.continuousAt.eventually (hN.mem_nhds hv)
  have hw : IsOpen (closure Φ.s.physicalRay)ᶜ := isClosed_closure.isOpen_compl
  refine ⟨fun τ v hv hZ hP hr => ?_, fun τ v hv hZ hP hr => ?_, fun τ v hv hZ hP hr => ?_⟩
  · change d.f (realPt v) ∉ (way u m).trace at hP
    rw [tr, mem_union, not_or] at hP
    show (tidy d.w).cum τ |v| = _
    rw [tidy_cum ho]
    by_cases hs : τ = sd Φ
    · subst hs
      rw [rO, ite_eq_left rfl]
      refine (K.rd_wall (r := 0) hv hP.2 (Q := fun p => p ∈ Φ.b.near (Φ.h Φ.b - R) ∧ p ∉ closure Φ.s.physicalRay) ((ev hO hZ).and (ev hw hr)) fun q hq h => ?_).trans (by ring)
      exact S.wall.off R hR hc q hq h.self_of_nhds.1 h.self_of_nhds.2
    · rw [rO, ite_eq_right hs]
      obtain rfl := ne_sd hs
      exact K.rd_opp hv hP.2 hP.1
  · change d.f (realPt v) ∉ (way u m).trace at hP
    rw [tr, mem_union, not_or] at hP
    show (tidy d.w).cum τ |v| = _
    rw [tidy_cum ho]
    by_cases hs : τ = sd Φ
    · subst hs
      rw [rW, ite_eq_left rfl]
      refine K.rd_wall hv hP.2 (Q := fun p => p ∈ Φ.b.near (Φ.h Φ.b - R) ∧ p ∈ closure Φ.s.physicalRay) ((ev hO hZ).and hr) fun q hq h => ?_
      exact S.wall.on R hR hc q hq h.self_of_nhds.1 (h.mono fun _ h => h.2)
    · rw [rW, ite_eq_right hs]
      obtain rfl := ne_sd hs
      exact K.rd_opp hv hP.2 hP.1
  · show (tidy d.w).cum τ |v| = _
    rw [tidy_cum ho]
    refine K.rd_path hv (N := Φ.b.near (Φ.h Φ.b - R) ∩ (closure Φ.s.physicalRay)ᶜ) ?_ (ev (hO.inter hw) ⟨hZ, hr⟩) fun q hq h => ?_
    · rw [← tr]; exact hP
    · exact S.wall.off R hR hc q hq h.1 h.2

/-- **The readings in the window.** -/
theorem readings_v (hk : 0 < Φ.k) (ho : d.w.ordered) (S : DrawnV Φ x y (way u m) d W h φ V c z b) (hL : 0 < Φ.L)
    (hb : N11_4Sde.Boxed Φ.i Φ.b Φ.u) (hy : Before Φ y) (hc : Φ.p.clearEnds (Φ.D - 40 * Φ.L)) {τ : Side} {v : ℝ} (hv : v ∈ τ.ray)
    (hN : d.f (realPt v) ∈ Φ.b.near (Φ.h Φ.b - 20 * Φ.L)) :
    (d.f (realPt v) ∉ (way u m).trace → (tidy d.w).cum τ |v| = rW Φ τ) ∧
      (d.f (realPt v) ∉ ⋃ t, (flk Φ x y t).trace → (tidy d.w).cum τ |v| = 0) := by
  obtain ⟨a, t, K⟩ := S.stk hk
  have tr := (S.trace hk).1
  have CV := chart_v hk S
  have hO := N10_9Fin.isOpen_near Φ.b (Φ.h Φ.b - 20 * Φ.L)
  have dc : Continuous fun q : ℝ => d.f (realPt q) := N11_4Rmt.line_cont CV.good.2.1
  have hray : ∀ {s : Side} {v : ℝ}, v ∈ s.ray → ∀ᶠ q : ℝ in 𝓝 v, q ∈ s.ray := fun hv => (isOpen_lt continuous_const (continuous_const.mul continuous_id)).mem_nhds hv
  have hflk : ∀ q ∈ (sd Φ).ray, φ (realPt q) ∈ (flk Φ x y Φ.s).trace := fun q hq => by
    have := S.lane.banks (sd Φ) (mem_image_of_mem φ ⟨q, hq, rfl⟩)
    rwa [arrive_sd] at this
  rw [tidy_cum ho]
  constructor
  · intro hP
    rw [tr, mem_union, not_or] at hP
    by_cases hs : τ = sd Φ
    · subst hs
      rw [rW, ite_eq_left rfl]
      refine K.rd_wall hv hP.2 (Q := fun p => p ∈ Φ.b.near (Φ.h Φ.b - 20 * Φ.L)) (dc.continuousAt.eventually (hO.mem_nhds hN)) fun q hq h => ?_
      refine S.wall.on (20 * Φ.L) (by linarith) (by rwa [show Φ.D - 2 * (20 * Φ.L) = Φ.D - 40 * Φ.L by ring]) q hq h.self_of_nhds ?_
      filter_upwards [h, hray hq] with q' h1 h2
      exact flat_b (x := x) hb hy (by linarith) ⟨hflk q' h2, h1⟩
    · rw [rW, ite_eq_right hs]
      obtain rfl := ne_sd hs
      exact K.rd_opp hv hP.2 hP.1
  · intro hF
    have hFo : IsOpen (⋃ t, (flk Φ x y t).trace)ᶜ := (isClosed_iUnion_of_finite fun t => N9_8.isClosed_trace _).isOpen_compl
    have e1 := dc.continuousAt.eventually (hFo.mem_nhds hF)
    refine K.rd_path hv (N := (⋃ t, (flk Φ x y t).trace)ᶜ) ?_ e1 fun q hq h => (h (mem_iUnion.2 ⟨Φ.s, hflk q hq⟩)).elim
    rw [← tr]
    filter_upwards [e1, hray hv] with q h1 h2
    exact (CV.banks τ (mem_image_of_mem d.f ⟨q, h2, rfl⟩)).resolve_left fun h3 => h1 (mem_iUnion.2 ⟨_, h3⟩)

end IGBlueprint.Lib.N11_4Sdo
