import IGBlueprint.Lib.N4_1ProtectedCompensator
import IGBlueprint.Lib.N4_1ProtectedChartDrift
import IGBlueprint.Lib.N4_1TiltedRegionTrades

/-! The true compensated image path satisfies the local Taylor trades
after the Girsanov correction, with sample-dependent spatial constants. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric MeasureTheory
open scoped NNReal ENNReal
open InteractingSLE QuantumZipper ConformalImage Zhan.Retarget
namespace IGBlueprint.Lib.N4_1
variable {W : ℝ → ℝ} {T : ℝ≥0} {a l r : ℝ} {K : Set ℂ} {φ : ℂ → ℂ}

set_option maxHeartbeats 700000 in
theorem ProtectedChartGeometry.region_trades {ι Ω : Type} [Fintype ι] {ω : Ω}
    (hW : Continuous W) (hW0 : W 0=0)
    (p : ProtectedChartGeometry W T a l r K φ) (hl : l<0) (hr : 0<r) (hra : r<a)
    (hK : IsHPHull K) (hφ : IsMapOut K φ)
    {X : ℝ → ι → ℝ} (hXc : ∀ i, Continuous (X · i))
    (hX : ∀ i t, t∈Icc 0 (T:ℝ) → X t i∈Icc (gmap W t l).re (gmap W t r).re)
    (hforce : ∀ i, ClosedForce W (X · i) T)
    {q : ℝ} (hq : 0<q) (b : ι → ℝ) {R : ℝ → ℝ} (hR : ContinuousOn R (Icc 0 (T:ℝ)))
    {β : ℝ≥0 → ℝ} {M Q D H G : ℝ≥0 → Ω → ℝ}
    (hMc : Continuous (M · ω)) (hMstop : ∀ t, M (min t T) ω=M t ω)
    (hQ : ∀ t, Q t ω=M t ω^2-↑(min t T))
    (hWβ : ∀ t : ℝ≥0, t≤T → W t/Real.sqrt q=β t+
      ∫ u in (0:ℝ)..t,((∑ i,b i/(W u-X u i))+R u)/Real.sqrt q)
    (hMβ : ∀ t : ℝ≥0, t≤T → M t ω=β t+∫ u in (0:ℝ)..t,
      chartDrift q b (canonicalChart a K (fun v => W v) u.toNNReal) (W u) (fun i => (X u i:ℂ)) (R u))
    (hD : ∀ t, D t ω=(deriv (canonicalChart a K (fun v => W v) (min t T)) (W (min t T:ℝ≥0))).re)
    (hH : ∀ t, H t ω=Real.sqrt q *
      (deriv (deriv (canonicalChart a K (fun v => W v) (min t T))) (W (min t T:ℝ≥0))).re/2)
    (hG : ∀ t, G t ω=
      ((canonicalChart a K (fun v => W v) (min t T) (W (min t T:ℝ≥0))).re-
        (canonicalChart a K (fun v => W v) 0 (W 0)).re)/Real.sqrt q -
      chartCompensator q b (fun u => canonicalChart a K (fun v => W v) u.toNNReal) X (min t T:ℝ≥0))
    {L : ℝ} (hL : 0≤L)
    (hMK : ∀ t, |M t ω|≤L) (hDK : ∀ t, |D t ω|≤L)
    (hHK : ∀ t, |H t ω|≤L) (hGK : ∀ t, |G t ω|≤L) :
    ∃ A B, 0≤A ∧ 0≤B ∧ ControlledTrades M Q (fun t x => D t x-2*H t x*M t x) H G A B ω := by
  let k := Real.sqrt q
  have hk : 0<k := Real.sqrt_pos.2 hq
  let F := fun u : ℝ => canonicalChart a K (fun v => W v) u.toNNReal
  let Y := fun t : ℝ≥0 => W (min t T:ℝ≥0)/k
  let J := fun t : ℝ≥0 => chartCompensator q b F X (min t T:ℝ≥0)
  let C := fun t : ℝ≥0 => chartDrift q b (F (min t T:ℝ≥0)) (W (min t T:ℝ≥0))
    (fun i => (X (min t T:ℝ≥0) i:ℂ)) (R (min t T:ℝ≥0))
  let c₀ := fun u : ℝ => ((∑ i,b i/(W u-X u i))+R u)/k
  let y := (F 0 (W 0)).re
  let f := fun t : ℝ≥0 => fun x : ℝ => ((F (min t T:ℝ≥0) (k*x:ℝ)).re-y)/k
  let d := fun t : ℝ≥0 => fun x : ℝ => (deriv (F (min t T:ℝ≥0)) (k*x:ℝ)).re
  let h := fun t : ℝ≥0 => fun x : ℝ => k*(deriv (deriv (F (min t T:ℝ≥0))) (k*x:ℝ)).re/2
  let j := fun t : ℝ≥0 => fun x : ℝ => k^2*(deriv (deriv (deriv (F (min t T:ℝ≥0)))) (k*x:ℝ)).re/2
  let V := fun z : ℝ≥0 × ℝ => (chartVelocity (F (min z.1 T:ℝ≥0)) (W (min z.1 T:ℝ≥0)) (k*z.2:ℝ)).re/k
  obtain ⟨O,hO,hgraph⟩ := p.scaled_region hW hW0 hl hr hra hK hφ hk y
  have hO' : RealChartRegion T f d h j V O := by
    simpa only [f,d,h,j,V,F,Real.toNNReal_coe] using hO
  have hgraph' (t : ℝ≥0) (ht : t∈Icc 0 T) : (t,Y t)∈O := by
    simpa only [Y,min_eq_left ht.2] using hgraph t ht
  obtain ⟨hDc,hEc,_,_,_⟩ := p.clock_read hW hW0 hl hr hra hK hφ
  have hclamp : Continuous (fun t : ℝ≥0 => ((min t T:ℝ≥0):ℝ)) :=
    NNReal.continuous_coe.comp (continuous_id.min continuous_const)
  have hmem : ∀ t : ℝ≥0, ((min t T:ℝ≥0):ℝ)∈Icc 0 (T:ℝ) :=
    fun t => ⟨(min t T).coe_nonneg,NNReal.coe_le_coe.2 (min_le_right _ _)⟩
  have hD' : Continuous (D · ω) := by
    have hc := hDc.comp_continuous hclamp hmem
    convert hc using 1
    funext t
    simpa only [Function.comp_apply,Real.toNNReal_coe] using hD t
  have hH' : Continuous (H · ω) := by
    have hc := ((continuousOn_const (c:=k)).mul hEc |>.div_const 2).comp_continuous hclamp hmem
    convert hc using 1
    funext t
    simpa only [Function.comp_apply,Pi.mul_apply,Pi.div_apply,k,Real.toNNReal_coe] using hH t
  have hC : Continuous C := (p.drift_continuous hW hW0 hl hr hra hK hφ hXc hX q b hR).comp_continuous hclamp hmem
  have hi (i : ι) : IntervalIntegrable (fun u => b i/(W u-X u i)) volume 0 T := by
    have he : (fun u => b i/(W u-X u i))=fun u => (-b i/2)*(2/(X u i-W u)) := by
      funext u
      rw [←neg_sub (W u) (X u i),div_neg]
      ring
    rw [he]
    exact (hforce i).integral.const_mul _
  have hb₀ : IntervalIntegrable c₀ volume 0 T := by
    simpa only [c₀,Finset.sum_fn] using ((IntervalIntegrable.sum Finset.univ (fun i _ => hi i)).add
      (hR.intervalIntegrable_of_Icc T.coe_nonneg)).div_const k
  have hYc : Continuous Y := (hW.comp hclamp).div_const _
  have hYβ (t : ℝ≥0) (ht : t≤T) : Y t=β t+∫ u in (0:ℝ)..t,c₀ u := by
    simpa only [Y,min_eq_left ht,c₀,k] using hWβ t ht
  have hMβ' (t : ℝ≥0) (ht : t≤T) : M t ω=β t+∫ u in (0:ℝ)..t,C u.toNNReal := by
    rw [hMβ t ht]
    congr 1
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le t.coe_nonneg] at hu
    have hle : u.toNNReal≤T := (Real.toNNReal_le_iff_le_coe.2 hu.2).trans ht
    simp only [C,F,min_eq_left hle,Real.toNNReal_coe,Real.coe_toNNReal _ hu.1]
  have hG' (t : ℝ≥0) : G t ω=f t (Y t)-J t := by
    have he : k*Y t=W (min t T:ℝ≥0) := by unfold Y; field_simp
    rw [hG t]
    simp only [f,J,F,y,he,Real.toNNReal_coe,Real.toNNReal_zero,k]
  have hD'' (t : ℝ≥0) : D t ω=d t (Y t) := by
    have he : k*Y t=W (min t T:ℝ≥0) := by unfold Y; field_simp
    rw [hD t]
    simp only [d,F,he,Real.toNNReal_coe]
  have hH'' (t : ℝ≥0) : H t ω=h t (Y t) := by
    have he : k*Y t=W (min t T:ℝ≥0) := by unfold Y; field_simp
    rw [hH t]
    simp only [h,F,he,Real.toNNReal_coe,k]
  have hJ (t : ℝ≥0) (ht : t≤T) : J t-J 0=∫ u in (0:ℝ)..t,
      V (u.toNNReal,Y u.toNNReal)+D u.toNNReal ω*(c₀ u-C u.toNNReal)+H u.toNNReal ω := by
    have hj0 : J 0=0 := by simp [J,chartCompensator]
    rw [hj0,sub_zero,show J t=chartCompensator q b F X t from by simp only [J,min_eq_left ht]]
    rw [(p.compensator hW hW0 hl hr hra hK hφ hXc hX hforce hq b R).2 t
      ⟨t.coe_nonneg,NNReal.coe_le_coe.2 ht⟩]
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le t.coe_nonneg] at hu
    have hle : u.toNNReal≤T := (Real.toNNReal_le_iff_le_coe.2 hu.2).trans ht
    have he : k*Y u.toNNReal=W u := by
      unfold Y
      rw [min_eq_left hle,Real.coe_toNNReal _ hu.1]
      field_simp
    dsimp only
    rw [hD'' u.toNNReal,hH'' u.toNNReal]
    simp only [V,d,h,C,F,he,min_eq_left hle,Real.toNNReal_coe,Real.coe_toNNReal _ hu.1,c₀,k]
  exact tilted_region_trades hO' hgraph' hYc hMc hD' hH' hC hb₀ hYβ hMβ' hQ
    hG' hD'' hH'' (fun t => by simp [Y]) (fun t => by simp [J]) hMstop
    (fun t => by rw [hD (min t T),hD t];simp)
    (fun t => by rw [hH (min t T),hH t];simp)
    (fun t => by funext x; simp [f]) hJ hL hMK hDK hHK hGK

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.ProtectedChartGeometry.region_trades
