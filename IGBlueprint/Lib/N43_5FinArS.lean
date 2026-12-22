import IGBlueprint.Lib.N43_5FinArG
import IGBlueprint.Lib.N42_1FinCutGeo

/-!
# Node 43.5: a regular stage as a stopped chord

`chd_of`: a regular stage, up to a time at which it is at a real point, is a stopped chord (`Chd`), and the domain in front of it
is the complement of the hull. `dom_conf`: this domain is the image of the unzip map.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Function
open scoped Real NNReal ENNReal
open QuantumZipper (fwdHull fwdMap fwdMapInv)
open SupercriticalConformalCovariance (IsConformalBijection)

namespace IGBlueprint.Lib.N43_5Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N6_4Fin (cut_of dom)

variable {w : Word} {a : Stage}

/-- The domain in front of the stage. -/
def ahead (a : Stage) (u : ℝ≥0) : Set ℂ := IGBlueprint.H \ fwdHull a.toDrive.realDriver u

theorem ahead_anti (a : Stage) {u v : ℝ≥0} (h : u ≤ v) : ahead a v ⊆ ahead a u := fun _ hz =>
  ⟨hz.1, fun h' => hz.2 ⟨h'.1, h'.2.trans (ENNReal.ofReal_le_ofReal (by exact_mod_cast h))⟩⟩

/-- **A regular stage is a stopped chord.** -/
theorem chd_of (hr : Reg w a) {S : ℝ≥0} (hS : 0 < S) (hSl : (S : ℝ≥0∞) ≤ a.life) (him : (a.η S).im = 0) :
    Chd a.η S (ahead a) := by
  obtain ⟨b, hb, hbW, hbη, -⟩ := hr.exists_fine hS hSl
  have hdr : b.toDrive.realDriver = a.toDrive.realDriver := by
    funext s
    show b.W _ = a.W _
    rw [hbW]
  have himg : ∀ {u : ℝ≥0}, u ≤ S → b.η '' Icc 0 u = a.η '' Icc 0 u := fun {u} hu =>
    image_congr fun t ht => hbη t (ht.2.trans hu)
  have hWc : Continuous a.toDrive.realDriver := hr.fr.1.comp continuous_real_toNNReal
  have h0 : ahead a 0 = IGBlueprint.H := by
    unfold ahead
    rw [NNReal.coe_zero, QuantumZipper.RS.fwdHull_zero_eq_empty hWc, sdiff_empty]
  have hη0 : a.η 0 = 0 := hr.gen.1.1
  refine ⟨hr.cont, hr.inj.mono fun t ht => (ENNReal.coe_le_coe.2 ht.2).trans hSl, hS, by rw [hη0]; rfl, him, fun u => sdiff_subset,
    h0, fun u v h => ahead_anti a h, fun u hu huS => ?_, fun u t hut ht => ?_⟩
  · obtain ⟨z, hz, e⟩ := (cut_of hb.good hu).comp
    have h2 := (cut_of hb.good hu).dom_sub
    unfold dom at hz h2 e
    rw [hdr, himg huS] at e
    rw [hdr] at hz
    rw [hdr, himg huS] at h2
    exact ⟨z, h2 hz, e.symm⟩
  · rcases (show (0 : ℝ≥0) ≤ t from bot_le).eq_or_lt with h | h
    · have hu : u = 0 := le_antisymm (hut.trans h.symm.le) bot_le
      rw [hu, ← h, h0, hη0]
      rw [show closure IGBlueprint.H = QuantumZipper.Hbar from InteractingSLE.closure_H]
      simp [QuantumZipper.Hbar]
    · refine closure_mono (ahead_anti a hut) ?_
      have hc := cut_of hb.good h
      obtain ⟨-, -, -, h4⟩ := N4_6PostPhys.zipChart_geom hb.good.1 hb.good.2.2.1.1 hb.good.2.2.2 h
        (by rw [hb.good.2.1]; exact ENNReal.coe_lt_top)
      have h5 : MapsTo (b.zipChart t) half (pt '' ahead a t) := by
        rintro _ ⟨z, hz, rfl⟩
        rw [hc.inv z hz]
        have h6 := QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull hc.cont hc.zero hc.pos.le hz
        rw [hdr] at h6 ⊢
        exact ⟨_, h6, rfl⟩
      have h6 := (h5.closure_of_continuousOn hc.chart) N6_6.pt_zero_mem_closure_half
      rw [h4, hbη t ht] at h6
      rw [(OnePoint.isOpenEmbedding_coe (X := ℂ)).isInducing.closure_eq_preimage_closure_image]
      exact h6

/-- **The unzip map onto the domain in front.** -/
theorem dom_conf (hr : Reg w a) (u : ℝ≥0) : IsConformalBijection (a.unzip u) IGBlueprint.H (ahead a u) := by
  have hW : Continuous a.toDrive.realDriver := hr.fr.1.comp continuous_real_toNNReal
  have hW0 : a.toDrive.realDriver 0 = 0 := by
    unfold Drive.realDriver
    rw [Real.toNNReal_zero]
    exact hr.zero
  exact InteractingSLE.isConformalBijection_fwdMapInv hW hW0 u.coe_nonneg

end IGBlueprint.Lib.N43_5Fin
