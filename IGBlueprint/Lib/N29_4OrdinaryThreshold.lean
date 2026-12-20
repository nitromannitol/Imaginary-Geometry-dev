import IGBlueprint.Lib.N29_4ForceWindow
import IGBlueprint.Lib.N29_4ColliderRead

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N29_4
open IGBlueprint InteractingSLE InteractingSLE.MartChar InteractingSLE.Sec7.PocketTraversal

/-- Ordered legal words have no continuation threshold anywhere in an
actual clamped capacity window. This uses the complete cumulative
groups, including coincident marks. -/
theorem actual_clamped_threshold {a : HalfPath} (ha : a.valid) {w : Word} (hw : w.legal)
    {V c : ℝ≥0 → ℝ} (hd : a.driven V) (hc : ContinuousOn c (range a.cap)) (hVc : V = c ∘ a.cap)
    (T : ℝ≥0) {W : ℝ≥0 → ℝ} (hW : Continuous W) (hW0 : W 0 = 0)
    (hWc : ∀ u, W u = c (min u (a.cap T)))
    (hV : ∀ t ≤ T, V t ∈ Icc (a.edge .left t) (a.edge .right t)) :
    ((a.cap T : ℝ≥0) : ℝ≥0∞) < thresholdTime (augRho w .left 0) (augRho w .right 0) W
      (fun i u => geomLW (fun t (_ : Unit) => W t) (fun _ => augX w .left) i u ())
      (fun j u => geomRW (fun t (_ : Unit) => W t) (fun _ => augX w .right) j u ()) := by
  let VL := fun i u => geomLW (fun t (_ : Unit) => W t) (fun _ => augX w .left) i u ()
  let VR := fun j u => geomRW (fun t (_ : Unit) => W t) (fun _ => augX w .right) j u ()
  have hsum (side : Side) (t : ℝ≥0) (ht : t ≤ T) :
      -2 < ∑ i ∈ Finset.univ.filter (fun i : Fin ((w.atSide side).length+1) =>
        a.mark side (augX w side i) t = V t), augRho w side 0 i := by
    have hσ : side.sign = 1 ∨ side.sign = -1 := by cases side <;> simp [Side.sign]
    have hB := N29_3M.extent_nonneg ha.1 ha.2.1 hσ t
    by_cases ht0 : t = 0
    · subst t
      have hv0 := hd.1
      rw [hv0]
      have he (i : Fin ((w.atSide side).length+1)) : a.mark side (augX w side i) 0 = 0 ↔
          |augX w side i| ≤ 0 := by
        rw [(((n29_3 a ha).2.2.2.2.2.1 side).2.2.2 _ (augX_side hw side i)).1]
        constructor
        · intro h; simp [h]
        · intro h; rw [abs_le] at h; linarith
      rw [Finset.sum_filter]
      simp_rw [he]
      rw [Fin.sum_univ_succ]
      simp only [augX,augRho,Fin.cases_zero,Fin.cases_succ,abs_zero,le_rfl,if_true,mul_zero,zero_add]
      rw [←Word.cum]
      exact hw.2 side 0 le_rfl
    · have ht' : 0 < t := lt_of_le_of_ne zero_le (Ne.symm ht0)
      let W' := fun u : ℝ => W u.toNNReal
      have hK : QuantumZipper.fwdHull W' (a.cap t) = fillH (a.track t) := by
        simpa only [W',hWc] using clamped_hull_of_driven ha hd hc hVc T ht
      have h := actual_augmented_collider ha hw ht' (hW.comp continuous_real_toNNReal)
        (by simpa using hW0) hK (V t) 0 (hV t ht) side
      rw [h]; split_ifs
      · simp only [mul_zero,zero_add]
        exact hw.2 side (a.extent side t) hB
      · norm_num
  have hnot (u : ℝ≥0) (hu : u ≤ a.cap T) :
      u ∉ thresholdSet (augRho w .left 0) (augRho w .right 0) W VL VR := by
    obtain ⟨t,ht,he⟩ := cap_range_Icc ha hu
    have hWv : W u = V t := by
      rw [hWc,hVc]
      change c (min u (a.cap T)) = c (a.cap t)
      rw [he,min_eq_left hu]
    have hl (i : Fin ((w.atSide .left).length+1)) : VL i u = a.mark .left (augX w .left i) t := by
      have h := clamped_mark_read ha hd hc hVc T ht hW hW0 hWc .left (augX w .left i) (augX_side hw .left i)
      change -MartChar.RealFlow.rightImg (fun u : ℝ => -W u.toNNReal) (-augX w .left i) u = _
      rw [he] at h
      simp [Side.sign] at h
      linarith
    have hr (i : Fin ((w.atSide .right).length+1)) : VR i u = a.mark .right (augX w .right i) t := by
      have h := clamped_mark_read ha hd hc hVc T ht hW hW0 hWc .right (augX w .right i) (augX_side hw .right i)
      change MartChar.RealFlow.rightImg (fun u : ℝ => W u.toNNReal) (augX w .right i) u = _
      rw [he] at h
      simpa [Side.sign] using h.symm
    rw [thresholdSet_eq_union,mem_union]
    simp only [sideThreshold,mem_setOf_eq]
    simp_rw [hl,hr,hWv]
    exact not_or.mpr ⟨not_le.mpr (hsum .left t ht),not_le.mpr (hsum .right t ht)⟩
  have hle : ((a.cap T : ℝ≥0) : ℝ≥0∞) ≤ thresholdTime (augRho w .left 0) (augRho w .right 0) W VL VR := by
    unfold thresholdTime
    split_ifs with h
    · apply ENNReal.coe_le_coe.2
      apply le_csInf h
      intro u hu
      by_contra! hlt
      exact hnot u hlt.le hu
    · exact le_top
  refine lt_of_le_of_ne hle (fun he => hnot _ le_rfl ?_)
  exact thresholdTime_mem_thresholdSet hW
    (fun i => (isForcePath_geomLW (fun _ : Unit => hW) (fun _ => augX w .left) () i).1)
    (fun j => (isForcePath_geomRW (fun _ : Unit => hW) (fun _ => augX w .right) () j).1)
    (fun i j s t hst h => geomLW_merge (fun _ : Unit => hW) (fun _ => augX w .left) () i j s t hst h)
    (fun i j s t hst h => geomRW_merge (fun _ : Unit => hW) (fun _ => augX w .right) () i j s t hst h) he.symm

end IGBlueprint.Lib.N29_4
