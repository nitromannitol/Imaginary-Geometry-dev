import IGBlueprint.Lib.N29_4MarkRead

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open scoped NNReal

namespace IGBlueprint.Lib.N29_4
open IGBlueprint InteractingSLE QuantumZipper

/-- A capacity-continuous actual driver has a continuous clamped
extension matching all the hulls up to any finite original cut. -/
theorem clamped_hull_of_driven {a : HalfPath} (ha : a.valid) {V w : ℝ≥0 → ℝ}
    (hd : a.driven V) (hw : ContinuousOn w (range a.cap)) (hVw : V = w ∘ a.cap)
    (T : ℝ≥0) {t : ℝ≥0} (ht : t ≤ T) :
    fwdHull (fun r : ℝ => w (min r.toNNReal (a.cap T))) (a.cap t) = fillH (a.track t) := by
  obtain ⟨v,hVv,hv⟩ := hd.2.2
  have he (u : ℝ≥0) (hu : u ∈ range a.cap) : w u = v u := by
    obtain ⟨s,rfl⟩ := hu
    exact (congrFun hVw s).symm.trans (congrFun hVv s)
  obtain ⟨s,hs⟩ := cap_has_later ha T
  let W := fun r : ℝ => v r.toNNReal
  let WT := fun r : ℝ => w (min r.toNNReal (a.cap T))
  let WS := fun r : ℝ => w (min r.toNNReal (a.cap s))
  have hc (u : ℝ≥0) : Continuous (fun r : ℝ => w (min r.toNNReal (a.cap u))) :=
    hw.comp_continuous (continuous_real_toNNReal.min continuous_const) fun r => by
      obtain ⟨v,_,hv⟩ := cap_range_Icc ha (min_le_right r.toNNReal (a.cap u))
      exact ⟨v,hv⟩
  have hct := (n29_3 a ha).2.2.2.1 ht
  have h1 : fwdHull WT (a.cap t) = fwdHull WS (a.cap t) :=
    YuanCorollary13.fwdHull_eq_of_eqOn_Icc (hc T) (hc s) (a.cap t).coe_nonneg fun r hr => by
      have hr' := (Real.toNNReal_le_iff_le_coe.2 hr.2).trans hct
      simp [WT,WS,min_eq_left hr',min_eq_left (hr'.trans hs.le)]
  have h2 : fwdHull WS (a.cap t) = fwdHull W (a.cap t) :=
    fwdHull_eq_of_eqOn (a.cap t).coe_nonneg (by exact_mod_cast hct.trans_lt hs) fun r hr => by
      have h := Real.toNNReal_le_iff_le_coe.2 hr.2
      obtain ⟨u,_,hu⟩ := cap_range_Icc ha h
      simpa [WS,W,min_eq_left h] using he _ ⟨u,hu⟩
  have hh := hv t
  rw [exterior_eq_fill ha] at hh
  have hK : fillH (a.track t) = fwdHull W (a.cap t) := by
    ext z
    have hK := (prefix_hull ha t).1
    have hF : fwdHull W (a.cap t) ⊆ QuantumZipper.H := fun z hz => hz.1
    by_cases hz : z ∈ QuantumZipper.H
    · have h := Set.ext_iff.1 hh z
      change (z ∈ QuantumZipper.H ∧ z ∉ fillH (a.track t)) ↔ (z ∈ QuantumZipper.H ∧ z ∉ fwdHull W (a.cap t)) at h
      simp only [hz,true_and] at h
      exact not_iff_not.mp h
    · exact iff_of_false (fun h => hz (hK h)) (fun h => hz (hF h))
  exact h1.trans (h2.trans hK.symm)

/-- On the clamped capacity window, the force image at a sampled
capacity equals the actual mark at every original cut of that capacity. -/
theorem clamped_mark_read {a : HalfPath} (ha : a.valid) {V w : ℝ≥0 → ℝ}
    (hd : a.driven V) (hw : ContinuousOn w (range a.cap)) (hVw : V = w ∘ a.cap)
    (T : ℝ≥0) {t : ℝ≥0} (ht : t ≤ T) {W : ℝ≥0 → ℝ}
    (hW : Continuous W) (hW0 : W 0 = 0) (hWw : ∀ u, W u = w (min u (a.cap T)))
    (side : Side) (x : ℝ) (hx : 0 ≤ side.sign*x) :
    side.sign*a.mark side x t =
      MartChar.RealFlow.rightImg (fun u : ℝ => side.sign*W u.toNNReal) (side.sign*x) (a.cap t) := by
  have hWc : Continuous (fun u : ℝ => W u.toNNReal) := hW.comp continuous_real_toNNReal
  have hW0' : W (0:ℝ).toNNReal = 0 := by simpa using hW0
  by_cases ht0 : t = 0
  · subst t
    rw [((n29_3 a ha).2.2.2.2.2.1 side).2.2.2 x hx |>.1,(n29_3 a ha).2.1]
    exact (MartChar.RealFlow.rightImg_zero (continuous_const.mul hWc) (by simp [hW0]) hx).symm
  · have hK := clamped_hull_of_driven ha hd hw hVw T ht
    have hK' : fwdHull (fun u : ℝ => W u.toNNReal) (a.cap t) = fillH (a.track t) := by
      simpa only [hWw] using hK
    exact actual_mark_eq_signed_rightImg ha (lt_of_le_of_ne zero_le (Ne.symm ht0)) hWc hW0' hK' side hx

end IGBlueprint.Lib.N29_4
