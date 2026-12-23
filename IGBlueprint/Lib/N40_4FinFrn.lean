import IGBlueprint.Lib.N40_4FinOwn

/-!
# Node 40.4: the image of the own chart

`Fro G P`: the points of the half-plane in the frontier of the image of the chart `G` belong to `P`. `Fro.cut`: this is kept by a cut of the
strand, where the new points of the strand are added to `P`. `front_comp`: frontiers under a homeomorphism.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_4Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin (Conf Reg)
open InteractingSLE

/-- An injective holomorphic function is open. -/
theorem open_im {F : ℂ → ℂ} {V : Set ℂ} (hF : DifferentiableOn ℂ F H) (hi : InjOn F H) (hV : IsOpen V) (hVH : V ⊆ H) : IsOpen (F '' V) :=
  N24_3Fin.isOpen_image hV (hF.mono hVH) (hi.mono hVH)

theorem oH : IsOpen H := QuantumZipper.isOpen_H

/-- **Frontiers under a conformal chart.** -/
theorem front_comp {F : ℂ → ℂ} {V : Set ℂ} (hF : DifferentiableOn ℂ F H) (hi : InjOn F H) (hV : IsOpen V) (hVH : V ⊆ H) {w : ℂ}
    (hw : w ∈ frontier (F '' V)) : w ∈ frontier (F '' H) ∨ ∃ y ∈ H, y ∈ frontier V ∧ F y = w := by
  have o1 := open_im hF hi hV hVH
  have o2 := open_im hF hi oH subset_rfl
  rw [o1.frontier_eq] at hw
  by_cases h : w ∈ F '' H
  · right
    obtain ⟨y, hy, rfl⟩ := h
    refine ⟨y, hy, ?_, rfl⟩
    rw [hV.frontier_eq]
    refine ⟨mem_closure_iff.2 fun U hU hyU => ?_, fun h => hw.2 ⟨y, h, rfl⟩⟩
    have o3 := open_im hF hi (hU.inter QuantumZipper.isOpen_H) inter_subset_right
    obtain ⟨_, ⟨u, hu, rfl⟩, v, hv, e⟩ := mem_closure_iff.1 hw.1 _ o3 ⟨y, ⟨hyU, hy⟩, rfl⟩
    exact ⟨u, hu.1, by rwa [← hi (hVH hv) hu.2 e]⟩
  · left
    rw [o2.frontier_eq]
    exact ⟨closure_mono (image_mono hVH) hw.1, h⟩

/-- The frontier of the image of the unzip map consists of points of the trace. -/
theorem unzip_front {w : Word} {a : Stage} {t : ℝ≥0} (hr : Reg w a) {y : ℂ} (hy : y ∈ H) (hf : y ∈ frontier (a.unzip t '' H))
    (ht : (t : ℝ≥0∞) ≤ a.life) : y ∈ a.η '' Icc 0 t := by
  have ho := open_im (N40_1Fin.conf_unzip hr ht).hol (N40_1Fin.conf_unzip hr ht).inj oH subset_rfl
  rw [ho.frontier_eq] at hf
  obtain ⟨b, hb, hbW, hbη⟩ := reg_full hr
  by_contra hn
  have hcl : IsClosed (a.track t) := (isCompact_Icc.image_of_continuousOn hr.cont.continuousOn).isClosed
  have h1 : a.unzip t '' H = H \ fillH (a.track t) := by
    rw [show a.unzip t '' H = _ from QuantumZipper.RS.image_fwdMapInv_H hr.drv hr.drv0 t.coe_nonneg]
    have h2 := Sec7.SideHeight.fwdHull_eq_fillH_of_isGeneratingTrace hb.1.1 (t := t) (show ((t : ℝ≥0) : ℝ≥0∞) < b.life by rw [hb.2.1]; exact ENNReal.coe_lt_top)
    have h3 : b.η '' Icc 0 t = a.track t := image_congr fun u hu => hbη u ((ENNReal.coe_le_coe.2 hu.2).trans ht)
    rw [h3] at h2
    rw [← h2]
    unfold Drive.realDriver; rw [hbW]; rfl
  rw [h1] at hf
  have hO : IsOpen (H \ a.track t) := QuantumZipper.isOpen_H.sdiff hcl
  have hyV : y ∈ H \ a.track t := ⟨hy, hn⟩
  have h4 := hO.connectedComponentIn (x := y)
  obtain ⟨z, hz, hz'⟩ := mem_closure_iff.1 hf.1 _ h4 (mem_connectedComponentIn hyV)
  have h2 := HalfPlaneSep.connectedComponentIn_subset_H_diff_fillH hcl hz'
  refine hf.2 (h2 ?_)
  rw [show QuantumZipper.H \ a.track t = H \ a.track t from rfl, ← connectedComponentIn_eq hz]
  exact mem_connectedComponentIn hyV

/-- The frontier of the image of the chart. -/
def Fro (G : ℂ → ℂ) (P : Set Sph) : Prop := ∀ w ∈ H, w ∈ frontier (G '' H) → pt w ∈ P

theorem fro_id (P : Set Sph) : Fro id P := fun w hw h => by
  rw [image_id, oH.frontier_eq] at h
  exact absurd hw h.2

theorem Fro.cut {G : ℂ → ℂ} {P P' : Set Sph} {f : SphereMap} (h : Fro G P) (hG : Conf G) (hf : ∀ z ∈ H, f (pt z) = pt (G z))
    {w : Word} {a : Stage} {t : ℝ≥0} (hr : Reg w a) (ht : (t : ℝ≥0∞) ≤ a.life) (hP : P ⊆ P')
    (hP' : ∀ r ≤ t, f (pt (a.η r)) ∈ P') : Fro (G ∘ a.unzip t) P' := by
  intro w hw hf'
  have hc := N40_1Fin.conf_unzip hr ht
  rw [image_comp] at hf'
  rcases front_comp hG.hol hG.inj (open_im hc.hol hc.inj oH subset_rfl) (image_subset_iff.2 hc.maps) hf' with h1 | ⟨y, hy, h1, rfl⟩
  · exact hP (h w hw h1)
  · obtain ⟨r, hr', e⟩ := unzip_front hr hy h1 ht
    have := hP' r hr'.2
    rwa [e, hf y hy] at this

end IGBlueprint.Lib.N40_4Fin
