import InteractingSLE.WangWu.SideValues
import InteractingSLE.Spec.Sec2.MartingaleFinalGeom
import InteractingSLE.Spec.Sec7.Lemma71BStop

/-! The full finite stopped driver determines the force paths by
the geometric real Loewner images and the Brownian innovation by
the integrated equations. The reading includes the terminal point. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
open InteractingSLE
namespace IGBlueprint.Lib.N4_1
open InteractingSLE.Sec7.Lemma71B InteractingSLE.MartChar.RealFlow

variable {nL nR : ℕ} {q : ℝ} {xL ρL : Fin nL → ℝ} {xR ρR : Fin nR → ℝ}
    {w b : ℝ≥0 → ℝ} {vL : Fin nL → ℝ≥0 → ℝ} {vR : Fin nR → ℝ≥0 → ℝ}
    {ζ : ℝ≥0∞} {T : ℝ≥0}

theorem stopped_force_read (hp : IsIntegratedSLEPath q xL xR ρL ρR w vL vR b ζ)
    (hW : Continuous w) (hLc : ∀ i, Continuous (vL i)) (hRc : ∀ i, Continuous (vR i))
    (hT : 0<T) (hTl : (T:ℝ≥0∞)≤ζ) {w' : ℝ≥0 → ℝ} (hW' : Continuous w')
    (he : EqOn w' w (Icc 0 T)) :
    (∀ i : Fin nL, EqOn (vL i) (fun t : ℝ≥0 => -rightImg (fun s => -Ito.rpath w' s) (-xL i) t) (Icc 0 T)) ∧
    (∀ i : Fin nR, EqOn (vR i) (fun t : ℝ≥0 => rightImg (Ito.rpath w') (xR i) t) (Icc 0 T)) := by
  have hc : Continuous (Ito.rpath w') := hW'.comp continuous_real_toNNReal
  have he' (t : ℝ≥0) (ht : t≤T) : EqOn (Ito.rpath w) (Ito.rpath w') (Icc 0 (t:ℝ)) := by
    intro s hs
    exact (he ⟨bot_le,(Real.toNNReal_le_iff_le_coe.2 hs.2).trans ht⟩).symm
  constructor
  · intro i
    have hEq : EqOn (vL i) (fun t : ℝ≥0 => -rightImg (fun s => -Ito.rpath w' s) (-xL i) t) (Ico 0 T) := by
      intro t ht
      rw [WangWu.vL_eq_neg_rightImg hp hW ((ENNReal.coe_lt_coe.2 ht.2).trans_le hTl) i]
      congr 1
      exact rightImg_congr hc.neg t.coe_nonneg (fun s hs => congrArg Neg.neg (he' t ht.2.le hs)) _
    have hcont : Continuous (fun t : ℝ≥0 => -rightImg (fun s => -Ito.rpath w' s) (-xL i) t) :=
      (MartChar.isForcePath_rightImg hc.neg (-xL i)).1.neg
    have h := hEq.closure (hLc i) hcont
    rwa [closure_Ico hT.ne] at h
  · intro i
    have hEq : EqOn (vR i) (fun t : ℝ≥0 => rightImg (Ito.rpath w') (xR i) t) (Ico 0 T) := by
      intro t ht
      rw [WangWu.vR_eq_rightImg hp hW ((ENNReal.coe_lt_coe.2 ht.2).trans_le hTl) i]
      exact rightImg_congr hc t.coe_nonneg (he' t ht.2.le) _
    have h := hEq.closure (hRc i) (MartChar.isForcePath_rightImg hc (xR i)).1
    rwa [closure_Ico hT.ne] at h

def recordInnovation (q : ℝ) (xL ρL : Fin nL → ℝ) (xR ρR : Fin nR → ℝ)
    (w : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  (w t - (∑ i, (-ρL i/2)*(-rightImg (fun s => -Ito.rpath w s) (-xL i) t - xL i)) -
    (∑ i, (-ρR i/2)*(rightImg (Ito.rpath w) (xR i) t - xR i))) / Real.sqrt q

theorem record_innovation_of_stopped_driver (hq : 0<q)
    (hp : IsIntegratedSLEPath q xL xR ρL ρR w vL vR b ζ)
    (hW : Continuous w) (hB : Continuous b)
    (hLc : ∀ i, Continuous (vL i)) (hRc : ∀ i, Continuous (vR i))
    (hT : 0<T) (hTl : (T:ℝ≥0∞)≤ζ) {w' : ℝ≥0 → ℝ} (hW' : Continuous w')
    (he : EqOn w' w (Icc 0 T)) :
    EqOn (recordInnovation q xL ρL xR ρR w') b (Icc 0 T) := by
  obtain ⟨hVL,hVR⟩ := stopped_force_read hp hW hLc hRc hT hTl hW' he
  have hread (t : ℝ≥0) (ht : t∈Icc 0 T) : recordInnovation q xL ρL xR ρR w' t =
      (w t - (∑ i, (-ρL i/2)*(vL i t-xL i)) - (∑ i, (-ρR i/2)*(vR i t-xR i))) / Real.sqrt q := by
    unfold recordInnovation
    rw [he ht]
    simp_rw [← hVL _ ht, ← hVR _ ht]
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hw, hL, hR, -, -, -, -, -⟩ := hp
  let G := fun t : ℝ≥0 => (w t - (∑ i, (-ρL i/2)*(vL i t-xL i)) -
    (∑ i, (-ρR i/2)*(vR i t-xR i))) / Real.sqrt q
  have hEq : EqOn G b (Ico 0 T) := by
    intro t ht
    have hlt := (ENNReal.coe_lt_coe.2 ht.2).trans_le hTl
    have hL' (i : Fin nL) : (∫ s in (0:ℝ)..t,ρL i/(w s.toNNReal-vL i s.toNNReal)) =
        (-ρL i/2)*(vL i t-xL i) := by
      rw [hL t hlt i,add_sub_cancel_left,←intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro s _
      dsimp only
      rw [← neg_sub (w s.toNNReal) (vL i s.toNNReal),div_neg]
      ring
    have hR' (i : Fin nR) : (∫ s in (0:ℝ)..t,ρR i/(w s.toNNReal-vR i s.toNNReal)) =
        (-ρR i/2)*(vR i t-xR i) := by
      rw [hR t hlt i,add_sub_cancel_left,←intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro s _
      dsimp only
      rw [← neg_sub (w s.toNNReal) (vR i s.toNNReal),div_neg]
      ring
    unfold G
    rw [hw t hlt]
    simp_rw [hL',hR']
    apply (div_eq_iff (Real.sqrt_pos.2 hq).ne').2
    ring
  have hG : Continuous G := by
    unfold G
    fun_prop
  have h := hEq.closure hG hB
  rw [closure_Ico hT.ne] at h
  intro t ht
  exact (hread t ht).trans (h ht)

theorem measurable_record_innovation {X : Type*} [mX : MeasurableSpace X]
    {W : ℝ≥0 → X → ℝ} (hW : ∀ t, Measurable (W t)) (hWc : ∀ x, Continuous (W · x))
    (q : ℝ) (xL ρL : Fin nL → ℝ) (xR ρR : Fin nR → ℝ) (t : ℝ≥0) :
    Measurable fun x => recordInnovation q xL ρL xR ρR (W · x) t := by
  have hL (i : Fin nL) : Measurable (fun x => -rightImg (fun s => -Ito.rpath (W · x) s) (-xL i) t) :=
    (MartChar.measurable_rightImg_realPath (𝓕 := Filtration.const ℝ≥0 mX le_rfl)
      (fun u => (hW u).neg) (fun x => (hWc x).neg) (-xL i) t).neg
  have hR (i : Fin nR) : Measurable (fun x => rightImg (Ito.rpath (W · x)) (xR i) t) :=
    MartChar.measurable_rightImg_realPath (𝓕 := Filtration.const ℝ≥0 mX le_rfl) hW hWc (xR i) t
  unfold recordInnovation
  exact (((hW t).sub (Finset.measurable_sum _ fun i _ =>
    measurable_const.mul ((hL i).sub measurable_const))).sub
    (Finset.measurable_sum _ fun i _ => measurable_const.mul ((hR i).sub measurable_const))).div_const _

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.record_innovation_of_stopped_driver
#print axioms IGBlueprint.Lib.N4_1.measurable_record_innovation
