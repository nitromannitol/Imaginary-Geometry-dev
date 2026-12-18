import IGBlueprint.Lib.N21_1DiskCovTransport
import SupercriticalConformalCovariance.TV.DiskCovariance
import QuantumZipper.Proofs.GFF.K3.KernelForm4

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N21_1Pair

open QuantumZipper (dualNormSq zeroSpace isAdmissibleH_withDensity measurable_greenH)
open QuantumZipper.K3 LQGMetric SupercriticalConformalCovariance

/-- Translation carries an arbitrary measurable density by the inverse
translation, including densities meeting the boundary. -/
theorem map_density_translate (g : ℂ → ℝ≥0∞) (hg : Measurable g) (w : ℂ) :
    (volume.withDensity g).map (fun z => z+w) = volume.withDensity (fun z => g (z-w)) := by
  have hm : Measurable (fun z : ℂ => z+w) := by fun_prop
  have hmp : MeasurePreserving (fun z : ℂ => z+w) volume volume := ⟨hm,MeasureTheory.map_add_right_eq_self volume w⟩
  ext S hS
  rw [Measure.map_apply hm hS,withDensity_apply _ (hm hS),withDensity_apply _ hS,
    ← lintegral_indicator (hm hS),← lintegral_indicator hS]
  have hM : Measurable (fun z => g (z-w)) := hg.comp (measurable_id.sub_const w)
  rw [← hmp.lintegral_comp (hM.indicator hS)]
  apply lintegral_congr
  intro z
  by_cases hz : z+w∈S <;> simp [hz,Set.mem_preimage]

/-- An enclosing translated half-plane Green energy controls the dual
norm of every bounded density carried by the unit disk. -/
theorem disk_density_bound {g : ℂ → ℝ≥0∞} (hg : Measurable g) {M : ℝ≥0∞} (hM : M<⊤)
    (hgb : ∀ z,g z≤M) (hgD : ∀ z∉D,g z=0) {w : ℂ}
    (hw : ((affOpens 1 w dWin : Window):Set ℂ)⊆QuantumZipper.H) :
    dualNormSq D (zeroSpace D) (volume.withDensity g) ≤
      (∫⁻ p : ℂ × ℂ,g (p.1-w)*(g (p.2-w)*ENNReal.ofReal (QuantumZipper.greenH p.1 p.2)) ∂((volume : Measure ℂ).prod volume)) ∧
      (∫⁻ p : ℂ × ℂ,g (p.1-w)*(g (p.2-w)*ENNReal.ofReal (QuantumZipper.greenH p.1 p.2)) ∂((volume : Measure ℂ).prod volume)) < ⊤ := by
  let V := affOpens 1 w dWin
  let g' (z : ℂ) := g (z-w)
  have hgm : Measurable g' := hg.comp (measurable_id.sub_const w)
  have hV : (V:Set ℂ)⊆QuantumZipper.H := hw
  have hVb : ∀ z∉V,g' z=0 := by
    intro z hz
    apply hgD
    intro hzD
    apply hz
    change affMap 1 w z∈points dWin
    rw [points_diskWin]
    simpa [affMap,sub_eq_add_neg] using hzD
  have hVeq : (V:Set ℂ)=Metric.ball w 1 := by
    ext z
    change affMap 1 w z∈points dWin ↔ _
    rw [points_diskWin,D]
    simp [affMap,Metric.mem_ball,dist_eq_norm,sub_eq_add_neg]
  have hK : IsCompact (closure (V:Set ℂ)) := by
    rw [hVeq,closure_ball _ one_ne_zero]
    exact isCompact_closedBall _ _
  have hAdm := isAdmissibleH_withDensity hgm hM (fun z => hgb (z-w)) hK
    ((closure_mono hV).trans closure_H_K3.subset) (fun z hz => hVb z (fun h => hz (subset_closure h)))
  have hf : IsFiniteMeasure (volume.withDensity g) := isFiniteMeasure_withDensity_bdd hM hgb (R := 1) fun z hz =>
    hgD z (fun h => hz (Metric.ball_subset_closedBall h))
  have he : dualNormSq D (zeroSpace D) (volume.withDensity g)=dualNormSq V (zeroSpace V) (volume.withDensity g') := by
    have hc := dualNormSq_conformal (isConformalOnto_affFwd (r := 1) (z := w) one_ne_zero dWin) (volume.withDensity g)
    change dualNormSq (points dWin) (zeroSpace (points dWin)) _=dualNormSq V (zeroSpace V)
      (((volume.withDensity g).restrict (points dWin)).map (affFwd 1 w)) at hc
    rw [points_diskWin,withDensity_restrict_eq_self RadGen.isOpen_D.measurableSet hgD,
      show affFwd 1 w=(fun z : ℂ => z+w) by funext z;simp [affFwd],map_density_translate g hg w] at hc
    exact hc
  rw [he]
  exact ⟨(dualNormSq_zeroSpace_mono V.isOpen hV).trans_eq (dualNormSq_H_withDensity hgm hAdm),
    (dualNormSq_H_withDensity hgm hAdm) ▸ (isAdmissibleDual_H_of_isAdmissibleH hAdm).2.2⟩

/-- Bounded nonnegative densities supported in D which vanish pointwise
in the limit have vanishing dual norms, uniformly under restriction of
the test space to any open subdomain. -/
theorem disk_dualNormSq_tendsto_zero {O : Set ℂ} (hO : IsOpen O) (hOD : O⊆D)
    {g : ℕ → ℂ → ℝ≥0∞} (hgm : ∀ n,Measurable (g n)) {M : ℝ≥0∞} (hM : M<⊤)
    (hgb : ∀ n z,g n z≤M) (hgD : ∀ n,∀ z∉D,g n z=0)
    (hlim : ∀ z,Tendsto (fun n => g n z) atTop (𝓝 0)) :
    Tendsto (fun n => dualNormSq O (zeroSpace O) (volume.withDensity (g n))) atTop (𝓝 0) := by
  obtain ⟨w,hw⟩ := exists_affOpens_one_subset_H (U := dWin) (by rw [show (dWin:Set ℂ)=D from points_diskWin,D];exact Metric.isBounded_ball)
  let G (z : ℂ) := D.indicator (fun _ => M) (z-w)
  have hGm : Measurable G := (measurable_const.indicator RadGen.isOpen_D.measurableSet).comp (measurable_id.sub_const w)
  have hGle : ∀ n z,g n (z-w)≤G z := by
    intro n z
    by_cases hz : z-w∈D
    · simpa only [G,indicator_of_mem hz] using hgb n (z-w)
    · simp [G,hz,hgD n (z-w) hz]
  let K : Set ℂ := Metric.closedBall w 1
  have hK : IsCompact K := isCompact_closedBall _ _
  have hKH : K⊆QuantumZipper.Hbar := by
    have he : ((affOpens 1 w dWin : Window):Set ℂ)=Metric.ball w 1 := by
      ext z
      change affMap 1 w z∈points dWin ↔ _
      rw [points_diskWin,D]
      simp [affMap,Metric.mem_ball,dist_eq_norm,sub_eq_add_neg]
    change Metric.closedBall w 1⊆QuantumZipper.Hbar
    rw [← closure_ball _ one_ne_zero,← he]
    exact (closure_mono hw).trans closure_H_K3.subset
  have hGz : ∀ z∉K,G z=0 := by
    intro z hz
    have hz' : z-w∉D := by
      intro h
      apply hz
      exact Metric.ball_subset_closedBall (by simpa [D,Metric.mem_ball,dist_eq_norm] using h : z∈Metric.ball w 1)
    exact indicator_of_notMem hz' _
  have hAdm := isAdmissibleH_withDensity hGm hM (fun z => indicator_le_self _ _ _) hK hKH hGz
  let F (n : ℕ) (p : ℂ × ℂ) := g n (p.1-w)*(g n (p.2-w)*ENNReal.ofReal (QuantumZipper.greenH p.1 p.2))
  let B (p : ℂ × ℂ) := G p.1*(G p.2*ENNReal.ofReal (QuantumZipper.greenH p.1 p.2))
  have hfin : ∫⁻ p,B p ∂((volume : Measure ℂ).prod volume) ≠ ⊤ := by
    change ∫⁻ p,G p.1*(G p.2*ENNReal.ofReal (QuantumZipper.greenH p.1 p.2)) ∂((volume : Measure ℂ).prod volume) ≠ ⊤
    rw [← dualNormSq_H_withDensity hGm hAdm]
    exact (isAdmissibleDual_H_of_isAdmissibleH hAdm).2.2.ne
  have hFm (n : ℕ) : Measurable (F n) := by
    have h := hgm n
    have hK : Measurable fun p : ℂ × ℂ => ENNReal.ofReal (QuantumZipper.greenH p.1 p.2) := ENNReal.measurable_ofReal.comp measurable_greenH
    unfold F
    fun_prop
  have hFle : ∀ n,∀ᵐ p ∂((volume : Measure ℂ).prod volume),F n p≤B p := fun n =>
    ae_of_all _ fun p => mul_le_mul' (hGle n p.1) (mul_le_mul' (hGle n p.2) le_rfl)
  have hzero : ∀ᵐ p ∂((volume : Measure ℂ).prod volume),Tendsto (fun n => F n p) atTop (𝓝 0) := by
    refine ae_of_all _ fun p => ?_
    have hK : ENNReal.ofReal (QuantumZipper.greenH p.1 p.2)≠⊤ := ENNReal.ofReal_ne_top
    have h₂ := ENNReal.Tendsto.mul (hlim (p.2-w)) (Or.inr hK)
      (tendsto_const_nhds (x := ENNReal.ofReal (QuantumZipper.greenH p.1 p.2))) (Or.inr (by simp))
    have h₂' : Tendsto (fun n => g n (p.2-w)*ENNReal.ofReal (QuantumZipper.greenH p.1 p.2)) atTop (𝓝 0) := by simpa using h₂
    have h := ENNReal.Tendsto.mul (hlim (p.1-w)) (Or.inr (by simp)) h₂' (Or.inr (by simp))
    simpa [F] using h
  have hF := tendsto_lintegral_of_dominated_convergence (μ := (volume : Measure ℂ).prod volume) (f := fun _ => 0)
    B hFm hFle hfin hzero
  have hb (n : ℕ) : dualNormSq O (zeroSpace O) (volume.withDensity (g n))≤ ∫⁻ p,F n p ∂((volume : Measure ℂ).prod volume) :=
    (dualNormSq_zeroSpace_mono hO hOD).trans (disk_density_bound (hgm n) hM (hgb n) (hgD n) hw).1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using hF) (fun n => bot_le) hb

end IGBlueprint.Lib.N21_1Pair
