import IGBlueprint.Lib.N30_1PastRadial

/-! The exact stopped plane representative used by Ray.atClock retains
all geometric assertions through its cut. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal

namespace IGBlueprint.Lib.N30_1PastGeometry

/-- Stopping at an earlier time preserves generated geometry on that
shorter time interval. -/
theorem geometricTo_mono {a : PlaneRay} {S T : ℝ} (h : a.geometricTo T) (hST : S ≤ T) :
    a.geometricTo S := by
  refine ⟨h.1,h.2.1.mono (Iic_subset_Iic.2 hST),h.2.2.1.mono (Iic_subset_Iic.2 hST),?_⟩
  intro s hs
  obtain ⟨hX,hTip,hCont,hStep⟩ := h.2.2.2 s (hs.trans hST)
  exact ⟨hX,hTip,hCont.mono (fun u hu => hu.trans hST),fun u hu => hStep u (hu.trans hST)⟩

/-- Agreement of the three plane coordinates on a past half-line
preserves all the geometric equations there. -/
theorem geometricTo_congr_past {a b : PlaneRay} {T : ℝ}
    (hU : EqOn a.U b.U (Iic T)) (hX : EqOn a.X b.X (Iic T)) (hη : EqOn a.η b.η (Iic T))
    (ha : a.geometricTo T) : b.geometricTo T := by
  have htrace (s : ℝ) (hs : s ≤ T) : a.trace s = b.trace s := by
    unfold PlaneRay.trace
    rw [(hη.mono (Iic_subset_Iic.2 hs)).image_eq]
  have hinv (s : ℝ) (hs : s ≤ T) : a.inv s = b.inv s := by
    unfold PlaneRay.inv
    rw [htrace s hs]
  have hw (s : ℝ) (hs : s ≤ T) : a.w s = b.w s := by
    unfold PlaneRay.w
    rw [hU hs]
  have hW (s : ℝ) (hs : s ≤ T) (t : ℝ≥0) (ht : s+t ≤ T) :
      EqOn (a.inward s).W (b.inward s).W (Icc 0 t) := by
    intro u hu
    have huT : s+(u : ℝ) ≤ T := by linarith [show (u : ℝ) ≤ t from hu.2]
    change a.w s - (a.U (s+u) - a.U s) = b.w s - (b.U (s+u) - b.U s)
    rw [hw s hs,hU huT,hU hs]
  have hTip s (hs : s ≤ T) (t : ℝ≥0) (ht : s+t ≤ T) :
      (a.inward s).tip t = (b.inward s).tip t := (N30_1PastRadial.radial_congr_past (hW s hs t ht)).2.2.2
  refine ⟨ha.1.congr' ?_,ha.2.1.congr hU.symm,ha.2.2.1.congr hη.symm,?_⟩
  · filter_upwards [eventually_le_atBot T] with s hs
    exact hη hs
  · intro s hs
    obtain ⟨hXs,hat,hcont,hstep⟩ := ha.2.2.2 s hs
    refine ⟨hX hs ▸ hXs,?_ ,hcont.congr (fun t ht => (hTip s hs t ht).symm),?_⟩
    · unfold PlaneRay.atTip at hat ⊢
      rwa [← htrace s hs,← hinv s hs,← hw s hs,← hη hs]
    · intro t ht
      obtain ⟨hgen,hend,hall⟩ := hstep t ht
      refine ⟨(N30_1PastRadial.diskGenerated_congr_past (hW s hs t ht)).1 hgen,?_ ,?_⟩
      · rw [← hinv s hs,← hTip s hs t ht,← hη ht]
        exact hend
      · intro z hz
        have hi : (a.inward s).inv t = (b.inward s).inv t :=
          (N30_1PastRadial.radial_congr_past (hW s hs t ht)).2.2.1
        rw [← hinv (s+t) ht,← hinv s hs,← hi]
        exact hall z hz

/-- In particular, taking the frozen absolute prefix at a time within
the interval of generated geometry preserves geometricTo. -/
theorem geometricTo_absolute {a : PlaneRay} {s T : ℝ} (h : a.geometricTo T) (hs : s ≤ T) :
    (a.absolute s).geometricTo s := by
  refine geometricTo_congr_past (a := a) ?_ ?_ ?_ (geometricTo_mono h hs)
  · intro t ht
    change a.U t = a.U (min s t)
    rw [min_eq_right ht]
  · intro t ht
    change a.X t = a.X (min s t)
    rw [min_eq_right ht]
  · intro t ht
    change a.η t = a.η (min s t)
    rw [min_eq_right ht]

end IGBlueprint.Lib.N30_1PastGeometry
