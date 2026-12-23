import IGBlueprint.Lib.N62_8FinBkStage
import IGBlueprint.Lib.N62_8FinDetGrm

/-!
# `EdgeFieldStep`: a half disc at the path of a stage, also after contacts with the real line

* `later_off`: a later point of the path in the open half-plane is off the hull.
* `flap`: the zipper of a regular stage at any time is a chart in the sense of `Flap`.
* `chart_off`: a half disc off the path, whose wall contains a later point of the path in the open half-plane, is off the hull.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N79_1Rul.Lau

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N62_8Fin IGBlueprint.Lib.N27_4Fin IGBlueprint.Lib.N42_1Fin
open QuantumZipper (fwdHull fwdMap fwdMapInv)

variable {w : Word} {a : Stage} {t u : ℝ≥0}

/-- The path up to a time. -/
theorem path_compact (h : Reg w a) (t : ℝ≥0) : IsCompact (a.η '' Icc 0 t) := isCompact_Icc.image h.cont

theorem compl_open (h : Reg w a) (t : ℝ≥0) : IsOpen (H \ fwdHull a.toDrive.realDriver t) :=
  QuantumZipper.FwdHolo.isOpen_compl_fwdHull (drv_cont h) t.coe_nonneg

/-- The tip is the image of the origin. -/
theorem zip_tip (h : Reg w a) (ht0 : 0 < t) (ht : (t : ℝ≥0∞) ≤ a.life) : zipMap a t 0 = a.η t := by
  have hgeo := h.geo ht0 ht
  have h2 := pt_zip hgeo (z := 0) (show (0 : ℝ) ≤ (0 : ℂ).im by simp)
  rw [hgeo.tip] at h2
  obtain ⟨R, hR, hRu⟩ := h.segment_eq t
  have h3 : (a.segment t).finish = pt (a.η t) := by
    have h4 := hRu 1
    rw [show ((t : ℝ) * ((1 : unitInterval) : ℝ)).toNNReal = t by simp] at h4
    rw [← h4, hR, N4_3Rep.finish_ofRaw]
  exact OnePoint.coe_injective (h2.trans h3)

/-- **A later point of the path in the open half-plane is off the hull.** -/
theorem later_off (h : Reg w a) (htu : t < u) (hu : (u : ℝ≥0∞) ≤ a.life) (hup : a.η u ∈ H) :
    a.η u ∉ fwdHull a.toDrive.realDriver t := by
  intro hin
  have hW := drv_cont h
  have hW0 := drv_zero h
  have hu0 : 0 < u := bot_le.trans_lt htu
  have htl : (t : ℝ≥0∞) < a.life := (ENNReal.coe_lt_coe.2 htu).trans_le hu
  have hfill := N10_4Fin.hull_fill h.gen htl
  have hK := path_compact h t
  have hcl := hK.isClosed.closure_eq
  have hnK : a.η u ∉ a.η '' Icc 0 t := by
    rintro ⟨r, hr, he⟩
    have h1 := h.inj (show (r : ℝ≥0∞) ≤ a.life from (ENNReal.coe_le_coe.2 hr.2).trans htl.le) hu he
    exact absurd (h1 ▸ hr.2) (not_le.2 htu)
  have hin' := hin
  rw [hfill] at hin'
  obtain ⟨-, h1 | h1⟩ := hin'
  · rw [hcl] at h1; exact hnK h1
  set C := connectedComponentIn (H \ closure (a.η '' Icc 0 t)) (a.η u) with hC
  have hmem : a.η u ∈ H \ closure (a.η '' Icc 0 t) := ⟨hup, by rw [hcl]; exact hnK⟩
  have hCo : IsOpen C := (N59_2Fin.isOpen_uh.sdiff isClosed_closure).connectedComponentIn
  have hCs : C ⊆ fwdHull a.toDrive.realDriver t := fun z hz => by
    rw [hfill]
    have h7 : C = connectedComponentIn (H \ closure (a.η '' Icc 0 t)) z := connectedComponentIn_eq hz
    exact ⟨(connectedComponentIn_subset _ _ hz).1, Or.inr (by
      show Bornology.IsBounded (connectedComponentIn (H \ closure (a.η '' Icc 0 t)) z)
      rw [← h7]; exact h1)⟩
  -- the tip is approached from outside
  have hP := zip_plate h hu0 hu
  have hgeo := h.geo hu0 hu
  have htip := zip_tip h hu0 hu
  have hc : Tendsto (zipMap a u) (𝓝[H] 0) (𝓝 (a.η u)) := by
    rw [← htip]
    exact (hP.cont 0 (show (0 : ℝ) ≤ (0 : ℂ).im by simp)).tendsto.mono_left (nhdsWithin_mono _ fun z hz => le_of_lt (show (0 : ℝ) < z.im from hz))
  have hne : (𝓝[H] (0 : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (N59_2Fin.mem_closure_uh (show (0 : ℝ) ≤ (0 : ℂ).im by simp))
  obtain ⟨z, h4, h5⟩ := ((hc.eventually (hCo.mem_nhds (mem_connectedComponentIn hmem))).and self_mem_nhdsWithin).exists
  rw [zip_eq h hu h5] at h4
  have h6 := QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull hW hW0 u.coe_nonneg h5
  exact h6.2 (InteractingSLE.fwdHull_mono' (NNReal.coe_le_coe.2 htu.le) (hCs h4))

/-- **The zipper of a regular stage**, with its inverse. -/
theorem flap (h : Reg w a) (ht0 : 0 < t) (ht : (t : ℝ≥0∞) ≤ a.life) :
    Flap (H \ fwdHull a.toDrive.realDriver t) (zipMap a t) (fwdMap a.toDrive.realDriver t) := by
  have hW := drv_cont h
  have hW0 := drv_zero h
  have h0 := t.coe_nonneg
  have hP := zip_plate h ht0 ht
  refine ⟨hP.cont, hP.hol, fun z hz => ?_, QuantumZipper.FwdHolo.differentiableOn_fwdMap hW h0,
    QuantumZipper.FwdHolo.mapsTo_fwdMap hW h0, fun z hz => ?_, fun z hz => ?_, fun C => ?_⟩
  · rw [zip_eq h ht hz]; exact QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull hW hW0 h0 hz
  · rw [zip_eq h ht hz]; exact QuantumZipper.RS.fwdMap_fwdMapInv hW hW0 h0 hz
  · rw [zip_eq h ht (QuantumZipper.FwdHolo.mapsTo_fwdMap hW h0 hz)]
    exact QuantumZipper.RS.fwdMapInv_fwdMap hW hW0 h0 hz
  · have h1 := hP.far.eventually_gt_atTop C
    rw [eventually_inf_principal, ← Metric.comap_dist_left_atTop (0 : ℂ), eventually_comap] at h1
    obtain ⟨M, hM⟩ := eventually_atTop.1 h1
    refine ⟨max M 0, fun z hz hC => ?_⟩
    by_contra h2
    have h3 := hM ‖z‖ ((le_max_left _ _).trans (not_le.1 h2).le) z (by simp) (N59_2Fin.H_sub hz)
    exact absurd hC (not_le.2 h3)

/-- **A half disc off the path is off the hull**, when its wall contains a later point of the path in the open half-plane. -/
theorem chart_off (h : Reg w a) (htu : t < u) (hu : (u : ℝ≥0∞) ≤ a.life) (hup : a.η u ∈ H) {Φ : ℂ → ℂ} {r x : ℝ}
    (hc : ContinuousOn Φ (closure (halfDisk r))) (hm : MapsTo Φ (halfDisk r) H) (hoff : ∀ z ∈ halfDisk r, ∀ v ≤ t, Φ z ≠ a.η v)
    (hx : (x : ℂ) ∈ closure (halfDisk r)) (he : Φ x = a.η u) : MapsTo Φ (halfDisk r) (H \ fwdHull a.toDrive.realDriver t) := by
  have htl : (t : ℝ≥0∞) < a.life := (ENNReal.coe_lt_coe.2 htu).trans_le hu
  have h1 : a.η u ∈ H \ fwdHull a.toDrive.realDriver t := ⟨hup, later_off h htu hu hup⟩
  have h2 : Tendsto Φ (𝓝[halfDisk r] (x : ℂ)) (𝓝 (a.η u)) := by
    rw [← he]; exact (hc _ hx).tendsto.mono_left (nhdsWithin_mono _ subset_closure)
  have : (𝓝[halfDisk r] (x : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hx
  obtain ⟨z, h3, h4⟩ := ((h2.eventually ((compl_open h t).mem_nhds h1)).and self_mem_nhdsWithin).exists
  have h5 := off_hull (path_compact h t) (N10_4Fin.hull_fill h.gen htl) ((half_convex r).isPreconnected.image _ (hc.mono subset_closure))
    (image_subset_iff.2 hm) (by rintro _ ⟨y, hy, rfl⟩ ⟨v, hv, e⟩; exact hoff y hy v hv.2 e.symm) (mem_image_of_mem Φ h4) h3.2
  exact fun y hy => h5 (mem_image_of_mem Φ hy)

end IGBlueprint.Lib.N79_1Rul.Lau
