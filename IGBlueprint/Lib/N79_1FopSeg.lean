import IGBlueprint.Lib.N79_1FopTip
import IGBlueprint.Lib.N79_1FopGir
import IGBlueprint.Lib.N21_1PairAllPathwise
import IGBlueprint.Lib.N21_1PairCanonicalLaw

/-!
# Node 79.1, `PathMoveStep`: the second path on the space of the first one

`exists_moved`: on the space of a path for the mark `w`, there is a path whose law is absolutely continuous for the mark `w'` and which has the same driver up to `T`
if the tip of the first path stays off the closed disc. The noise is changed by the drift of `N79_1FopDrf` (Girsanov); the moved path is a segment up to the time at
which the tip comes near the disc; this segment is extended to a solution, and by pathwise uniqueness the solution does not depend on how near.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Fop

open IGBlueprint IGBlueprint.Lib.N79_1F IGBlueprint.Lib.N79_1Fom IGBlueprint.Lib.N21_1Pair IGBlueprint.Lib.N6_1
open InteractingSLE InteractingSLE.Girsanov

/-- The moved path. -/
def movedPath (w w' q : ℝ) (r : Radial) (I : Angle) : Radial :=
  ⟨r.W, fun i => if i = 1 then fun t => w' - w + r.V 1 t + Real.sqrt q * I t else r.V i, ⊤⟩

theorem movedPath_frozen {q α β w w' v : ℝ} {r : Radial} {I : Angle} (hr : r.frozen (forceWord w v α β)) (hI : Continuous I) :
    (movedPath w w' q r I).frozen (forceWord w' v α β) := by
  refine ⟨hr.1, fun i => ?_, fun i hi => ?_, fun t ht => absurd ht (not_le.2 ENNReal.coe_lt_top)⟩
  · by_cases h : i = 1
    · simp only [movedPath, h, ite_true]
      exact (continuous_const.add (hr.2.1 1)).add (continuous_const.mul hI)
    · simp only [movedPath, h, ite_false]
      exact hr.2.1 i
  · have h3 : 3 ≤ i := hi
    have h : i ≠ 1 := by omega
    simp only [movedPath, h, ite_false]
    exact hr.2.2.1 i hi

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} {X : Ω → Radial}
  {B : ℝ≥0 → Ω → ℝ} {N : Set Ω} {q α β w w' v ε : ℝ} {T : ℝ≥0} {φ : ℕ → DiskTest}

theorem tendsto_diag (G : ℕ → ℕ → ℝ) {c : ℝ} (h : Tendsto (fun p : ℕ × ℕ => G p.1 p.2) atTop (𝓝 c)) : Tendsto (fun n => G n n) atTop (𝓝 c) :=
  h.comp tendsto_atTop_diagonal

/-- The drift is continuous at almost every time. -/
theorem ae_continuousAt_th (hG : ∀ ω ∉ N, Good q α β w v (X ω) (B · ω)) (hR : TipReg N v X) (h2 : KernelStep) (h3 : FlowStep)
    (hw : w - v ∈ Ioo 0 (2 * π)) (hw' : w' - v ∈ Ioo 0 (2 * π)) (hd : |w' - w| < ε) (hφ : Layer q w w' ε φ) (ω : Ω) :
    ∀ᵐ u : ℝ, 0 < u → ContinuousAt (fun s => th N v w ε φ X T s ω) u.toNNReal := by
  by_cases hω : ω ∈ N
  · refine ae_of_all _ fun u _ => ?_
    simp only [th, hω, ite_true]
    exact continuousAt_const
  have h4 : ∀ c : ℚ, (c : ℝ).toNNReal < hit N v w X T ε ω → ∀ᵐ u : ℝ, 0 < u → u.toNNReal < (c : ℝ).toNNReal → ContinuousAt (dr φ (X ω)) u.toNNReal := by
    intro c hc
    have hoff := off_of_lt hR hω hc
    obtain ⟨V', hV, -⟩ := (hG ω hω).exists_flow h3 hw hw' hd hoff
    exact ae_continuousAt_dr (hG ω hω) h2 hw hw' hd hoff hφ hV
  have h5 := ae_all_iff.2 fun c : ℚ => ae_all_iff.2 (h4 c)
  have h6 : ∀ᵐ u : ℝ, u ≠ (hit N v w X T ε ω : ℝ) := by
    rw [ae_iff]; simp
  filter_upwards [h5, h6] with u hu hne h0
  have hne' : u.toNNReal ≠ hit N v w X T ε ω := fun hh => hne (by rw [← hh, Real.coe_toNNReal _ h0.le])
  rcases lt_or_gt_of_ne hne' with hlt | hgt
  · obtain ⟨c, -, hc1, hc2⟩ := (NNReal.lt_iff_exists_rat_btwn _ _).1 hlt
    refine (hu c hc2 h0 hc1).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt] with s hs
    simp only [th, hω, ite_false, le_of_lt (show s < _ from hs), ite_true]
  · refine (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hgt] with s hs
    simp only [th, hω, ite_false, not_le.2 (show _ < s from hs)]

/-- Off the disc the cut drift is the drift. -/
theorem cut_eq (hG : ∀ ω ∉ N, Good q α β w v (X ω) (B · ω)) (h2 : KernelStep) (h3 : FlowStep)
    (hw : w - v ∈ Ioo 0 (2 * π)) (hw' : w' - v ∈ Ioo 0 (2 * π)) (hd : |w' - w| < ε) (hφ : Layer q w w' ε φ) {c : ℝ}
    (hc : Tendsto (fun n => greenCov D (φ n) (φ n)) atTop (𝓝 c)) {ω : Ω} (hω : ω ∉ N) {S : ℝ≥0} (hS : S ≤ T) (hoff : Off (X ω).W w ε S)
    {s : ℝ≥0} (hs : s ≤ S) : eCut c univ (th N v w ε φ X T) s ω = dr φ (X ω) s := by
  have h1 : ∀ s ≤ S, th N v w ε φ X T s ω = dr φ (X ω) s := fun s hs => by
    simp only [th, hω, ite_false, hs.trans (le_hit hω hS hoff), ite_true]
  obtain ⟨V', hV, -⟩ := (hG ω hω).exists_flow h3 hw hw' hd hoff
  have h4 : eAcc (th N v w ε φ X T) S ω ≤ ENNReal.ofReal c := by
    refine le_trans (le_of_eq ?_) (energy_dr (hG ω hω) h2 hw hw' hd hoff hφ hV hc)
    refine setLIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
    rw [h1 _ (Real.toNNReal_le_iff_le_coe.2 hu.2)]
  rw [eCut_eq (mem_univ ω) h4 hs, h1 s hs]

/-- The change of the noise; `I` is the integral of the drift while the tip is off the disc. -/
structure Shift (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → ℝ) (X : Ω → Radial) (N : Set Ω) (φ : ℕ → DiskTest) (w ε : ℝ) (T : ℝ≥0)
    (Q : Measure Ω) (I : ℝ≥0 → Ω → ℝ) : Prop extends Noise P F B Q I where
  read : ∀ ω ∉ N, ∀ S ≤ T, Off (X ω).W w ε S → ∀ t ≤ S, I t ω = ∫ u in (0 : ℝ)..t, dr φ (X ω) u.toNNReal

omit [IsProbabilityMeasure P] in
theorem read_cut (hG : ∀ ω ∉ N, Good q α β w v (X ω) (B · ω)) (h2 : KernelStep) (h3 : FlowStep)
    (hw : w - v ∈ Ioo 0 (2 * π)) (hw' : w' - v ∈ Ioo 0 (2 * π)) (hd : |w' - w| < ε) (hφ : Layer q w w' ε φ) {c : ℝ}
    (hc : Tendsto (fun n => greenCov D (φ n) (φ n)) atTop (𝓝 c)) (ω : Ω) (hω : ω ∉ N) (S : ℝ≥0) (hS : S ≤ T) (hoff : Off (X ω).W w ε S)
    (t : ℝ≥0) (ht : t ≤ S) : drift (eCut c univ (th N v w ε φ X T)) t ω = ∫ u in (0 : ℝ)..t, dr φ (X ω) u.toNNReal := by
  unfold drift
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [uIcc_of_le t.coe_nonneg] at hu
  exact cut_eq hG h2 h3 hw hw' hd hφ hc hω hS hoff ((Real.toNNReal_le_iff_le_coe.2 hu.2).trans ht)

omit [IsProbabilityMeasure P] in
/-- **The change of the noise exists.** -/
theorem exists_shift (hB : IsFilteredBrownianReal F B P) (hBc : ∀ ω, Continuous (B · ω)) (hNF : MeasurableSet[F 0] N)
    (hX : Adapted F (fun t ω => (X ω).past t)) (hR : TipReg N v X) (hG : ∀ ω ∉ N, Good q α β w v (X ω) (B · ω)) (h2 : KernelStep) (h3 : FlowStep)
    (hw : w - v ∈ Ioo 0 (2 * π)) (hw' : w' - v ∈ Ioo 0 (2 * π)) (hd : |w' - w| < ε) (hφ : Layer q w w' ε φ) :
    ∃ Q I, Shift P F B X N φ w ε T Q I := by
  obtain ⟨c, hc'⟩ := hφ.cauchy
  have hc : Tendsto (fun n => greenCov D (φ n) (φ n)) atTop (𝓝 c) := tendsto_diag (fun m n => greenCov D (φ m) (φ n)) hc'
  have hc0 : 0 ≤ c := ge_of_tendsto' hc fun n => disk_greenCov_self_nonneg RadGen.isOpen_D subset_rfl (φ n)
  have a1 : IsStronglyProgressive F (th N v w ε φ X T) := th_progressive hR hNF hX φ
  have a2 : ∀ ω, Measurable fun u : ℝ => th N v w ε φ X T u.toNNReal ω := measurable_th hR φ
  have a3 : ∀ ω, ∀ᵐ u : ℝ, 0 < u → ContinuousAt (fun s => th N v w ε φ X T s ω) u.toNNReal := ae_continuousAt_th hG hR h2 h3 hw hw' hd hφ
  obtain ⟨Q, hQ⟩ := exists_noise hc0 hB hBc a1 a2 a3
  exact ⟨Q, _, ⟨hQ, read_cut hG h2 h3 hw hw' hd hφ hc⟩⟩

section Ext

variable {Q : Measure Ω} {I : ℝ≥0 → Ω → ℝ}

omit [IsProbabilityMeasure P] in
theorem moved_adapted (h : Shift P F B X N φ w ε T Q I) (hX : Adapted F (fun t ω => (X ω).past t)) :
    Adapted F (fun t ω => (movedPath w w' q (X ω) (I · ω)).past t) := by
  have hXc := radial_adapted_coordinates hX
  refine adapted_radial_of_coordinates hXc.1 (fun i t => ?_) fun t => ?_
  · by_cases h' : i = 1
    · simp only [movedPath, h', ite_true]
      exact ((hXc.2 1 t).const_add _).add ((h.meas t).const_mul _)
    · simp only [movedPath, h', ite_false]
      exact hXc.2 i t
  · simp only [movedPath, top_le_iff, ENNReal.coe_ne_top, ite_false]
    exact measurable_const

omit [IsProbabilityMeasure P] in
theorem moved_measurable (h : Shift P F B X N φ w ε T Q I) (hX : Adapted F (fun t ω => (X ω).past t))
    (hXf : ∀ ω, (X ω).frozen (forceWord w v α β)) : Measurable fun ω => movedPath w w' q (X ω) (I · ω) := by
  have hc := radial_adapted_coordinates (moved_adapted (w' := w') (q := q) h hX)
  refine measurable_radial_of_frozen_coordinates (fun t => (hc.1 t).mono (F.le t) le_rfl) (fun i t => (hc.2 i t).mono (F.le t) le_rfl)
    measurable_const fun ω => ?_
  have hf := movedPath_frozen (w' := w') (q := q) (hXf ω) (h.cont ω)
  exact ⟨hf.1, hf.2.1⟩

omit [IsProbabilityMeasure P] in
/-- The extension of the moved segment up to the hitting time of a larger disc. -/
theorem exists_ext [F.IsRightContinuous] (hq : 0 < q) (hα : -2 < α) (hβ : -2 < β) (h : Shift P F B X N φ w ε T Q I)
    (hBc : ∀ ω, Continuous (B · ω)) (hB₀ : ∀ ω, B 0 ω = 0) (hnull : ∀ S : Set Ω, MeasurableSet S → P S = 0 → MeasurableSet[F 0] S)
    (hX : Adapted F (fun t ω => (X ω).past t)) (hXf : ∀ ω, (X ω).frozen (forceWord w v α β))
    (hNF : MeasurableSet[F 0] N) (hN0 : P N = 0) (hR : TipReg N v X) (hG : ∀ ω ∉ N, Good q α β w v (X ω) (B · ω)) (h2 : KernelStep) (h3 : FlowStep)
    (hw : w - v ∈ Ioo 0 (2 * π)) (hw' : w' - v ∈ Ioo 0 (2 * π)) (hd : |w' - w| < ε) (hφ : Layer q w w' ε φ) (hT : 0 < T)
    {δ : ℝ} (hδ : ε < δ) (hv : cis v ∉ closedBall (cis w) δ) : ∃ X' : Ω → Radial,
      RadialSDE q 0 (forceWord w' v α β) Q F X' (fun t ω => B t ω + I t ω) ∧ (∀ ω, (X' ω).frozen (forceWord w' v α β)) ∧
        ∀ᵐ ω ∂Q, ∀ t ≤ hit N v w X T δ ω, (X ω).W t = (X' ω).W t := by
  have := h.prob
  have hthr : ∀ᵐ ω ∂Q, 0 < hit N v w X T δ ω ∧ RawThrough q 0 (forceWord w' v α β) (fun t => B t ω + I t ω) (wordRawStart (forceWord w' v α β))
      (movedPath w w' q (X ω) (I · ω)) (hit N v w X T δ ω) := by
    filter_upwards [h.le.ae_le (measure_eq_zero_iff_ae_notMem.1 hN0)] with ω hω
    have hoff := off_hit (T := T) hR hδ hv hω
    exact ⟨hit_pos hR hT hv ω, through_moved hq hα hβ (hG ω hω) h2 h3 hw hw' hd hoff hφ (I := (I · ω)) (h.read ω hω _ (hit_le δ ω) hoff)
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)⟩
  obtain ⟨X', h4, h5, h6⟩ := exists_radialSDE_from hq h.bm (fun ω => (hBc ω).add (h.cont ω)) (fun ω => by rw [hB₀, h.zero, add_zero])
    (fun S hS h' => hnull S hS (h.ge h'))
    (⟨fun ω => movedPath w w' q (X ω) (I · ω), hit N v w X T δ, moved_measurable h hX hXf, moved_adapted h hX, fun ω => movedPath_frozen (hXf ω) (h.cont ω),
      hit_stop hR hNF hX δ, hit_le δ, hthr⟩ : BoundedRadialSegment Q F q 0 (forceWord w' v α β) (fun t ω => B t ω + I t ω)
        (fun _ => wordRawStart (forceWord w' v α β)) T)
  exact ⟨X', h4, h5, h6.mono fun ω hω t ht => (hω t ht).1⟩

end Ext

omit [IsProbabilityMeasure P] in
/-- **The second path.** -/
theorem exists_moved [F.IsRightContinuous] (hq : 0 < q) (hα : -2 < α) (hβ : -2 < β) (hB : IsFilteredBrownianReal F B P)
    (hBc : ∀ ω, Continuous (B · ω)) (hB₀ : ∀ ω, B 0 ω = 0) (hnull : ∀ S : Set Ω, MeasurableSet S → P S = 0 → MeasurableSet[F 0] S)
    (hX : Adapted F (fun t ω => (X ω).past t)) (hXf : ∀ ω, (X ω).frozen (forceWord w v α β))
    (hNm : MeasurableSet N) (hN0 : P N = 0) (hG : ∀ ω ∉ N, Good q α β w v (X ω) (B · ω)) (h2 : KernelStep) (h3 : FlowStep)
    (hw : w - v ∈ Ioo 0 (2 * π)) (hw' : w' - v ∈ Ioo 0 (2 * π)) (hd : |w' - w| < ε) (hφ : Layer q w w' ε φ) (hT : 0 < T)
    (h0 : cis v ∉ closedBall (cis w) ε) :
    ∃ X' : Ω → Radial, Measurable X' ∧ (∀ ω, (X' ω).frozen (forceWord w' v α β)) ∧ P.map X' ≪ radial q 0 (forceWord w' v α β) ∧
      ∀ᵐ ω ∂P, Off (X ω).W w ε T → ∀ t ≤ T, (X ω).W t = (X' ω).W t := by
  have hNF := hnull N hNm hN0
  have hR : TipReg N v X := ⟨fun ω => (hXf ω).1, fun ω hω => (hG ω hω).gen, fun ω hω => (hG ω hω).tip, fun ω hω => (hG ω hω).start⟩
  obtain ⟨Q, I, hS⟩ := exists_shift (T := T) hB hBc hNF hX hR hG h2 h3 hw hw' hd hφ
  have := hS.prob
  -- a sequence of discs
  let m : ℝ := dist (cis v) (cis w) - ε
  have hm : 0 < m := sub_pos.2 (not_le.1 fun hh => h0 (mem_closedBall.2 hh))
  have hδ1 (k : ℕ) : ε < ε + m / (k + 2) := lt_add_of_pos_right _ (by positivity)
  have hδ2 (k : ℕ) : cis v ∉ closedBall (cis w) (ε + m / (k + 2)) := fun hh => by
    have h4 := mem_closedBall.1 hh
    have h5 : m / ((k : ℝ) + 2) < m := div_lt_self hm (by have := (k.cast_nonneg : (0 : ℝ) ≤ k); linarith)
    simp only [m] at h4 h5
    linarith
  choose Xs hs1 hs2 hs3 using fun k : ℕ => exists_ext hq hα hβ hS hBc hB₀ hnull hX hXf hNF hN0 hR hG h2 h3 hw hw' hd hφ hT (hδ1 k) (hδ2 k)
  have huniq (k : ℕ) : Xs k =ᵐ[Q] Xs 0 := radial_pathwise_same_brownian hq hS.bm (fun ω => (hBc ω).add (hS.cont ω)) (fun ω => by rw [hB₀, hS.zero, add_zero]) (hs1 k).2.2.2.1 (hs1 0).2.2.2.1
    (hs1 k).2.2.2.2 (hs1 0).2.2.2.2 (fun S hS' h' => hnull S hS' (hS.ge h'))
  have hlaw : Q.map (Xs 0) = radial q 0 (forceWord w' v α β) :=
    radialLaw_unique hq ⟨⟨Ω, mΩ, Q⟩, F, Xs 0, (fun t ω => B t ω + I t ω), hs1 0, (hs1 0).2.1.aemeasurable, rfl⟩
      (Classical.epsilon_spec (existsUnique_radialLaw_all hq (forceWord_ordered ⟨hw'.1.le, hw'.2.le⟩)).exists)
  refine ⟨Xs 0, (hs1 0).2.1, hs2 0, hlaw ▸ hS.ge.map (hs1 0).2.1, ?_⟩
  refine hS.ge.ae_le ?_
  filter_upwards [hS.le.ae_le (measure_eq_zero_iff_ae_notMem.1 hN0), ae_all_iff.2 huniq, ae_all_iff.2 hs3] with ω hω hu h4 hoff t ht
  obtain ⟨η, hη, h5⟩ := exists_hit_eq hR hω hoff
  obtain ⟨k, hk⟩ := exists_nat_gt (m / η)
  have h6 : m / ((k : ℝ) + 2) < η := by
    rw [div_lt_iff₀ hη] at hk
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have h7 := h4 k t (by rw [h5 _ (by linarith)]; exact ht)
  rw [h7, hu k]

end IGBlueprint.Lib.N79_1Fop
