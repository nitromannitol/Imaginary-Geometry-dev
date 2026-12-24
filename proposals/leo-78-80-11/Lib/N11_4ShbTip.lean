import IGBlueprint.Lib.N11_4ShbPth
import IGBlueprint.Lib.S2_N11_4ProtectedStroke
import IGBlueprint.Lib.N11_4SdgTop
import IGBlueprint.Lib.N62_6FinGlu
import IGBlueprint.Lib.N14_4ChartLaw
import IGBlueprint.Lib.N17_2Rev

/-! # Node 11.4, the middle of a walk, `LawPart`: a stroke starts at the end of the path

The proofs of `under_tip` and `live_tip` are those of `Lib/N11_4ShdWay`, (which imports the geometry of the ready states). `stroke_cut'`: a stroke from a state is a `Cut`. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Shb
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sch
open IGBlueprint.Lib.N11_4Sdm (Pt Way Stroke)
open IGBlueprint.Lib.N11_4Sdg (Cht BedOf sd Under runs_st)
open IGBlueprint.Lib.N11_4Sdj (Geo)
open IGBlueprint.Lib.N7_3Fin (map_facts trace_join)

variable {A : Scheme} {Φ : Strand A} {x y : Curve} {w : Wall} {φ : SphereMap} {Dm : ℝ} {u : Curve × Curve} {m σ : Curve}

theorem way_fin (G : Geo Φ) (hw : Way Φ x y u m) (hl : m.start = u.1.finish) : (way u m).finish = m.finish := by
  have h1 := way_eq G (way u m) m
  rw [hw.front] at h1
  have h2 := (front_path G (way u m)).2
  rw [hw.front] at h2
  exact (congrArg Curve.finish h1).trans (join_finish (h2.symm.trans hl.symm))

/-- The domain of `Under` begins at the end of the path. -/
theorem under_tip {Φ : Strand A} {t : Side} {P : Curve} {c : Cursor} {z b : Curve} {d : ChordData} (hk : ordinary Φ.k) (hw : w.valid) (hφ : Cht φ)
    (H : Under t w φ Φ P c z b d) : d.launch = P.finish := by
  have cφ : ContinuousOn φ (closure half) := by obtain ⟨V, hV, -⟩ := hφ.ext; exact hV.2
  obtain ⟨h, S⟩ := runs_st hk hw H.runs
  have I := H.back.inner
  have hz : zoomEnd Φ.J₁.e (ht Φ) (b.map (φ ∘ c.chart)) = zoomEnd Φ.J₁.e (ht Φ) z := by
    have K : IsCompact (closure half) := isClosed_closure.isCompact
    have h1 := H.back.img
    rw [N14_4.mapOnTrace_apply H.back.sub] at h1
    have h2 : b.map (dilation (Real.exp (-(Φ.J₁.e.sign * ht Φ))) ∘ (φ ∘ c.chart)) = zoomEnd Φ.J₁.e (ht Φ) z := h1
    rwa [← N17_2Chart.map_map K isCompact_univ H.back.sub (cφ.comp S.trav.emb.cont S.trav.emb.maps) (mapsTo_univ _ _)
      (N17_2Rev.continuous_dilation (Real.exp_pos _)).continuousOn] at h2
  have hz' : z = b.map (φ ∘ c.chart) := by
    rw [← N11_4ProtectedStroke.zoom_cancel_neg Φ.J₁.e (ht Φ) z, ← hz, N11_4ProtectedStroke.zoom_cancel_neg]
  have h3 : z.start = (strokePath φ c).finish := by
    rw [hz', (map_facts H.back.sub (cφ.comp S.trav.emb.cont S.trav.emb.maps)).1, I.2.1]
    exact ((map_facts S.trav.walk.sub cφ).2.1.trans (congrArg φ S.trav.tip)).symm
  rw [H.stroke.path, N42_1Fin.finish_join h3.symm, H.stroke.dom]
  have h4 : ∀ (h : ℝ) (a : Curve), (zoomEnd Φ.J₁.e h a).finish = dilation (Real.exp (-(Φ.J₁.e.sign * h))) a.finish := fun h a =>
    N62_6Fin.finish_map' (N17_2Rev.continuous_dilation (Real.exp_pos _)).continuousOn
  show dilation (Real.exp (-(Φ.J₁.e.sign * -(ht Φ)))) (N11_4Rgd.slit (zoomData Φ.J₁.e (ht Φ) (tidyData φ c)) b).launch = _
  rw [H.stroke.gate.launch, ← h4, N11_4ProtectedStroke.zoom_cancel_neg]

/-- A stroke from a live state begins at the end of the path. -/
theorem live_tip (T : N11_4Sch.Site Φ Dm) (b : BedOf Φ x y w φ) {z : Pt} (h : Live Φ w φ x y u m z) : z.d.launch = m.finish := by
  have e := way_fin T.geo h.way h.link
  rcases h.mode with ⟨-, -, -, c, z', b', h1⟩ | ⟨-, -, -, c, h1, h2, h3, h4⟩
  · rw [← e]; exact under_tip (Φ := frs Φ) T.hk b.valid b.cht h1
  · have cφ : ContinuousOn φ (closure half) := by obtain ⟨V, hV, -⟩ := b.cht.ext; exact hV.2
    obtain ⟨h, S⟩ := runs_st T.hk b.valid h1
    rw [h4, ← e, ← h3]
    exact ((map_facts S.trav.walk.sub cφ).2.1.trans (congrArg φ S.trav.tip)).symm

/-- **A stroke from a state** is a `Cut`. -/
theorem stroke_cut' (T : N11_4Sch.Site Φ Dm) (b : BedOf Φ x y w φ) {z : Pt} (h : Live Φ w φ x y u m z) (hs : Stroke Φ z σ) : Cut Φ x y u m σ := by
  have e := live_tip T b h
  obtain ⟨e1, e2, e3, e4⟩ := h.env
  have eP : z.P = (way u m).through {m.finish} := by unfold Pt.P; rw [e, e3, e4]
  exact ⟨hs.simple, hs.start.trans e, e1 ▸ hs.mid, eP ▸ hs.meet, e2 ▸ hs.first, e2 ▸ e3 ▸ e4 ▸ hs.sofar, by
    have := hs.stop; rwa [e2, e3, e4] at this⟩

end IGBlueprint.Lib.N11_4Shb
