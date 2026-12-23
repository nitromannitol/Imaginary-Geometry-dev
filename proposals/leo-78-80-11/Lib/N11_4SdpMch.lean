import IGBlueprint.Lib.N11_4SdpLaw
import IGBlueprint.Lib.N11_4SdpKer
import IGBlueprint.Lib.N11_4SdcMat

/-!
# Node 11.4, the departure of a walk at a boxed end: what matches

`eta_match`: views with the same missing ends whose records match near the end have walls which match there. `arc_match`: the pieces in the
key agree then. `reads_lane`: the readings of the first chord in the window.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N11_4Sdp

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdn IGBlueprint.Lib.N11_4Sdj
open IGBlueprint.Lib.N11_4Sde

variable {A : Scheme} {Φ : Strand A} {x y : Curve} {n : ℕ} {B : ℝ} {μ : Measure Curve} {w : Wall} {φ : SphereMap} {V : Region}

/-- **The walls match where the records do.** -/
theorem eta_match (H : Geo Φ) {G : Set (Curve × Curve)} {v v' : View} (hv : v ∈ goodV Φ G) (hv' : v' ∈ goodV Φ G) (he : v.2 = v'.2) {R : ℝ}
    {r r' : Curve} (hm : Φ.Match R v.1 v'.1 r r') :
    resX v = resX v' ∧ OrderedMatch (Φ.a.near (Φ.h Φ.a - R)) (eta Φ.i Φ.s (resY Φ.i v)) (eta Φ.i Φ.s (resY Φ.i v')) := by
  refine ⟨?_, ?_⟩
  · unfold resX
    rw [hm.1, he]
  · rcases Bool.eq_false_or_eq_true Φ.i with hi | hi
    · unfold eta
      rw [ite_eq_left hi, ite_eq_left hi]
      exact N11_4Rdp.ordered_refl _ _
    · have h1 := match_first hi hm
      have s0 : ∀ y, Φ.seen y = read₁ (Φ.C.wCut Φ.p Φ.L Φ.D Φ.s true) y := fun y => by unfold Strand.seen; rw [hi]; rfl
      have e1 : ∀ v ∈ goodV Φ G, read₁ (Φ.C.wCut Φ.p Φ.L Φ.D Φ.s true) (resY Φ.i v) = (v.1.2, v.2.2) := fun v hv => (s0 _).symm.trans hv.2.2.2.2
      have a1 := e1 v hv
      have a2 := e1 v' hv'
      unfold eta
      rw [ite_eq_right (by rw [hi]; exact Bool.false_ne_true), ite_eq_right (by rw [hi]; exact Bool.false_ne_true)]
      refine N11_4Sdc.first_match H (hv.2.1 hi) (hv'.2.1 hi) ?_ ?_
      · rw [a1, a2]; exact congrArg (fun q : Ends × Ends => q.2) he
      · rw [a1, a2]; exact h1

theorem zoom_out (e : End) (h : ℝ) (c : Curve) : e.outward (zoomEnd e h c) = zoomEnd e h (e.outward c) := by
  cases e
  · rfl
  · exact (N11_4Sdj.zoom_rev .top h c).symm

/-- A half chord away from an end, in any coordinates, starts in this end and stops in the other. -/
theorem out_ends (e : End) (h : ℝ) {c : Curve} (hc : halfChord c) :
    dilation (Real.exp (-(e.sign * h))) ((e.outward c).run 0) = N12_2Fin.tip e ∧
      dilation (Real.exp (-(e.sign * h))) ((e.outward c).run 1) = N12_2Fin.tip (oth e) := by
  have z0 : ∀ r : ℝ, dilation r (pt 0) = pt 0 := fun r => by show pt (_ * 0) = pt 0; rw [mul_zero]
  have r0 : c.run 0 = pt 0 := hc.1
  have r1 : c.run 1 = pole := hc.2.1
  cases e
  · refine ⟨?_, ?_⟩
    · show dilation _ (c.run 0) = pt 0
      rw [r0, z0]
    · show dilation _ (c.run 1) = pole
      rw [r1]; rfl
  · have s0 : c.rev.run 0 = pole := (seg_ends (N11_3Fin.run_cont c) I1 I0).1.trans r1
    have s1 : c.rev.run 1 = pt 0 := (seg_ends (N11_3Fin.run_cont c) I1 I0).2.trans r0
    refine ⟨?_, ?_⟩
    · show dilation _ (c.rev.run 0) = pole
      rw [s0]; rfl
    · show dilation _ (c.rev.run 1) = pt 0
      rw [s1, z0]

theorem out_match {e : End} {Z : Set Sph} {c c' : Curve} (sc : c.Simple) (sc' : c'.Simple) (hm : OrderedMatch Z c c') :
    OrderedMatch Z (e.outward c) (e.outward c') := by
  cases e
  · exact hm
  · exact orderedMatch_rev sc sc' hm

/-- **The pieces in the key agree** for half chords which match near the end to a depth beyond `20 L`. -/
theorem arc_match {J : Junction} {h r : ℝ} (hr : r < h - 20 * J.L) {c c' : Curve} (sc : c.Simple) (sc' : c'.Simple) (hc : halfChord c)
    (hc' : halfChord c') (hm : OrderedMatch (J.e.near r) c c') : J.nearArc h c = J.nearArc h c' := by
  obtain ⟨a1, a2⟩ := out_ends J.e h hc
  obtain ⟨b1, b2⟩ := out_ends J.e h hc'
  unfold Junction.nearArc
  rw [zoom_out, zoom_out]
  refine N11_4Sdc.end_through (r := r) (by linarith) (out_match sc sc' hm) ?_ ?_ ?_ ?_
  · rw [a1]; exact N12_2Fin.tip_near _ _
  · rw [b1]; exact N12_2Fin.tip_near _ _
  · rw [a2]; exact N12_2Fin.tip_near _ _
  · rw [b2]; exact N12_2Fin.tip_near _ _

/-- The readings of the first chord in a window without marks. -/
theorem reads_lane (K : Carry Φ n B μ x y w φ V) {ρ : ℝ} (hρ : Φ.p.clearEnds ρ) :
    ReadsD (Φ.a.near ρ) Φ.s (fun t => if t = chartSide Φ.i Φ.s then -2 + wv Φ.i Φ.a Φ.u else avoid Φ.k)
      (fun t => if t = chartSide Φ.i Φ.s then -2 else avoid Φ.k) (datD Φ w φ).w φ := by
  have habs : ∀ (t : Side) (u : ℝ), u ∈ t.ray → 0 < |u| ∧ t.sign * |u| = u := fun t u hu => by
    have h0 : 0 < t.sign * u := hu
    cases t
    · have : 0 < -1 * u := h0
      have h : |u| = -u := abs_of_neg (by linarith)
      exact ⟨by rw [h]; linarith, by show -1 * |u| = u; rw [h]; ring⟩
    · have : 0 < 1 * u := h0
      have h : |u| = u := abs_of_pos (by linarith)
      exact ⟨by rw [h]; linarith, by show 1 * |u| = u; rw [h]; ring⟩
  refine ⟨fun t u hu hz hw => ?_, fun t u hu hz hw => ?_⟩
  · obtain ⟨h1, h2⟩ := habs t u hu
    rw [cum_dat K.valid t h1.le]
    by_cases ht : t = chartSide Φ.i Φ.s
    · subst ht
      rw [ite_eq_left rfl, ite_eq_left rfl, (K.read ρ hρ |u| h1 (by rw [h2]; exact hz)).1 (by rw [h2]; exact hw)]
    · rw [ite_eq_right ht, ite_eq_right ht]
  · obtain ⟨h1, h2⟩ := habs t u hu
    rw [cum_dat K.valid t h1.le]
    by_cases ht : t = chartSide Φ.i Φ.s
    · subst ht
      rw [ite_eq_left rfl, ite_eq_left rfl, (K.read ρ hρ |u| h1 (by rw [h2]; exact hz)).2 (by rw [h2]; exact hw), add_zero]
    · rw [ite_eq_right ht, ite_eq_right ht]

end IGBlueprint.Lib.N11_4Sdp
