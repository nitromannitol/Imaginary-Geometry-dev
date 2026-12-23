import IGBlueprint.Lib.N6_4FinStage
import IGBlueprint.Lib.N7_3FinWall
import InteractingSLE.Spec.Supplement.GW2GmSlit
import InteractingSLE.Spec.Supplement.GW2SwBCat

/-!
# Node 7.3: a stage that dies in finite time, continued forever

`exists_ext`: a stage with a finite lifetime `T` is the part up to `T` of a good stage of infinite life.
Its completed path is the segment of the longer stage, and the chart at `T` is the same.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Bornology
open scoped Classical Real NNReal ENNReal

namespace IGBlueprint.Lib.N7_3Fin

open IGBlueprint InteractingSLE MartChar.RealFlow IGBlueprint.Lib.StrongMarkov
open IGBlueprint.Lib.N6_4Fin (Fine Cut Lands Al img posL posR)
open QuantumZipper (fwdHull fwdMap fwdMapInv IsForwardSol)
open InteractingSLE.LoewnerConcat InteractingSLE.Sec7.StripSideHeightProb
open InteractingSLE.Theorem14.GW2TipSystem.Gm

/-- The force points of the word `w` along the driver `W`. -/
def points' (w : Word) (W : ℝ≥0 → ℝ) (s : Side) (i : ℕ) (t : ℝ≥0) : ℝ :=
  match s with
  | .right => if h : i < w.right.length then
      rightImg (fun r => W r.toNNReal) (w.xR ⟨i, h⟩) t else 0
  | .left => if h : i < w.left.length then
      -rightImg (fun r => -W r.toNNReal) (-w.xL ⟨i, h⟩) t else 0

theorem continuous_points' (w : Word) {W : ℝ≥0 → ℝ} (hW : Continuous W) (s : Side) (i : ℕ) :
    Continuous (points' w W s i) := by
  have h1 : Continuous fun r : ℝ => W r.toNNReal := hW.comp continuous_real_toNNReal
  cases s
  · by_cases h : i < w.left.length
    · have h2 : points' w W .left i = fun t : ℝ≥0 =>
          -rightImg (fun r => -W r.toNNReal) (-w.xL ⟨i, h⟩) t := funext fun t => dite_eq_left h
      rw [h2]
      exact ((continuousOn_rightImg h1.neg _).comp_continuous NNReal.continuous_coe
        fun t => t.coe_nonneg).neg
    · have h2 : points' w W .left i = fun _ => 0 := funext fun t => dite_eq_right h
      rw [h2]
      exact continuous_const
  · by_cases h : i < w.right.length
    · have h2 : points' w W .right i = fun t : ℝ≥0 =>
          rightImg (fun r => W r.toNNReal) (w.xR ⟨i, h⟩) t := funext fun t => dite_eq_left h
      rw [h2]
      exact (continuousOn_rightImg h1 _).comp_continuous NNReal.continuous_coe
        fun t => t.coe_nonneg
    · have h2 : points' w W .right i = fun _ => 0 := funext fun t => dite_eq_right h
      rw [h2]
      exact continuous_const

/-- The stage of infinite life with the driver and the trace of `a`. -/
def longer (w : Word) (a : Stage) (η : ℝ≥0 → ℂ) : Stage :=
  ⟨⟨a.W, points' w a.W, ⊤⟩, η⟩

theorem exists_ext (w : Word) {a : Stage} (hW : Continuous a.W) (h0 : a.W 0 = 0)
    (hg : a.generated) {T : ℝ≥0} (hl : a.life = T) (hfr : ∀ t, T ≤ t → a.W t = a.W T) :
    ∃ η : ℝ≥0 → ℂ, (∀ u ≤ T, η u = a.η u) ∧ Fine w (longer w a η) := by
  have hη₀ : IsGeneratingTrace a.W T a.η := by
    have := hg.1
    rwa [hl] at this
  have hc : Continuous (Ito.rpath a.W) := hW.comp continuous_real_toNNReal
  have hc0 : Ito.rpath a.W 0 = 0 := by simpa only [Ito.rpath, Real.toNNReal_zero] using h0
  have hcat : catPath a.W T (fun _ => 0) = a.W := by
    funext t
    rcases le_total t T with h | h
    · exact catPath_of_le h
    · unfold catPath
      split_ifs with h1
      · rfl
      · rw [add_zero, hfr t h]
  have hslit0 : ∀ s : ℝ≥0, 0 < s → slitTrace s ∈ QuantumZipper.H := fun s hs => by
    show 0 < (slitTrace s).im
    rw [slitTrace_im]
    have := Real.sqrt_pos.2 (NNReal.coe_pos.2 hs)
    linarith
  set η : ℝ≥0 → ℂ := joinedTrace a.W a.η T slitTrace with hη
  have hgen : IsGeneratingTrace a.W ⊤ η := by
    have := isGeneratingTrace_catPath hW h0 continuous_const rfl hη₀ isGeneratingTrace_zero_slit hslit0
    rwa [hcat] at this
  have hlate : ∀ s : ℝ≥0, 0 < s → η (T + s) = fwdMapInv (Ito.rpath a.W) T (slitTrace s) := by
    intro s hs
    rw [hη, joinedTrace_add hs]
    exact extendFrom_H_eq (continuousOn_fwdMapInv hc hc0 T.coe_nonneg) (hslit0 s hs)
  have hagree : ∀ u ≤ T, η u = a.η u := fun u hu => joinedTrace_of_le hu
  refine ⟨η, hagree, ⟨⟨⟨hgen, fun t _ => ?_, fun t ht => ?_, fun _ => ?_⟩, rfl,
    ⟨hW, fun s i => continuous_points' w hW s i⟩, h0⟩, fun j t => ?_, fun i t => ?_⟩⟩
  · show 0 ≤ (η t).im
    rcases le_or_gt t T with h | h
    · rw [hagree t h]
      exact hg.2.1 t (by rw [hl]; exact ENNReal.coe_le_coe.2 h)
    · obtain ⟨s, hs⟩ : ∃ s, t = T + s := ⟨t - T, (add_tsub_cancel_of_le h.le).symm⟩
      have hs0 : 0 < s := by
        rw [hs] at h
        exact pos_of_lt_add_right h
      rw [hs, hlate s hs0]
      exact (QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull hc hc0 T.coe_nonneg (hslit0 s hs0)).1.le
  · exact absurd ht (not_le.2 ENNReal.coe_lt_top)
  · show Tendsto (pt ∘ η) atTop (𝓝 pole)
    obtain ⟨C, hC⟩ := exists_norm_fwdMapInv_sub_le hc hc0 T.coe_nonneg
    have h1 : Tendsto (fun t : ℝ≥0 => ‖η t‖) atTop atTop := by
      have h2 : Tendsto (fun t : ℝ≥0 => 2 * Real.sqrt ((t - T : ℝ≥0) : ℝ) - C) atTop atTop := by
        refine tendsto_atTop_add_const_right _ _ ((Real.tendsto_sqrt_atTop.comp ?_).const_mul_atTop
          two_pos)
        refine NNReal.tendsto_coe_atTop.2 ?_
        refine tendsto_atTop.2 fun b => ?_
        filter_upwards [eventually_ge_atTop (b + T)] with t ht
        exact le_tsub_of_add_le_right ht
      refine tendsto_atTop_mono' _ ?_ h2
      filter_upwards [eventually_gt_atTop T] with t ht
      have h3 : 0 < t - T := tsub_pos_of_lt ht
      have h4 := hlate _ h3
      rw [add_tsub_cancel_of_le ht.le] at h4
      rw [h4]
      have h5 := hC _ (hslit0 _ h3)
      have h6 : ‖slitTrace (t - T)‖ = 2 * Real.sqrt ((t - T : ℝ≥0) : ℝ) := by
        unfold slitTrace
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have h7 := norm_sub_norm_le (slitTrace (t - T)) (fwdMapInv (Ito.rpath a.W) T (slitTrace (t - T)))
      rw [norm_sub_rev] at h7
      linarith
    exact pole_of_norm h1
  · show points' w a.W .right j t = _
    exact dite_eq_left j.2
  · show points' w a.W .left i t = _
    exact dite_eq_left i.2

section Longer

variable {w : Word} {a : Stage} {η : ℝ≥0 → ℂ} {T : ℝ≥0}

theorem longer_zipChart (t : ℝ≥0) : (longer w a η).zipChart t = a.zipChart t := rfl

theorem longer_reword (hR : ∀ j, a.toDrive.right w j T = rightImg a.toDrive.realDriver (w.xR j) T)
    (hL : ∀ i, a.toDrive.left w i T =
      -rightImg (fun s => -a.toDrive.realDriver s) (-w.xL i) T) :
    (longer w a η).reword w T = a.reword w T := by
  have h1 : ∀ i, (longer w a η).toDrive.left w i T = a.toDrive.left w i T := fun i =>
    (dite_eq_left i.2).trans (hL i).symm
  have h2 : ∀ i, (longer w a η).toDrive.right w i T = a.toDrive.right w i T := fun i =>
    (dite_eq_left i.2).trans (hR i).symm
  unfold Stage.reword
  simp only [h1, h2]
  rfl

/-- **The completed path of a stage of finite life is a segment of the longer stage.** -/
theorem longer_segment (hg : a.generated) (hT : 0 < T) (hl : a.life = T)
    (hη : Continuous η) (h : ∀ u ≤ T, η u = a.η u) :
    (longer w a η).segment T = a.path := by
  set F : ℝ → Sph := fun u => pt (η ((T : ℝ) * u).toNNReal) with hF
  have hFc : Continuous F := OnePoint.continuous_coe.comp (hη.comp (continuous_real_toNNReal.comp
    (continuous_const.mul continuous_id)))
  have hT' : (0 : ℝ) < T := NNReal.coe_pos.2 hT
  -- the time change `u ↦ min 1 (u / (T (1 - u)))`, continuous on the interval
  set φ : ℝ → ℝ := fun u => u / max u (T * (1 - u)) with hφ
  have hden : ∀ u ∈ unitInterval, 0 < max u (T * (1 - u)) := by
    intro u hu
    rcases eq_or_lt_of_le hu.1 with h0 | h0
    · rw [← h0]
      exact lt_max_of_lt_right (by simpa using hT)
    · exact lt_max_of_lt_left h0
  have hmap : ∀ u ∈ unitInterval, φ u ∈ unitInterval := fun u hu =>
    ⟨div_nonneg hu.1 (hden u hu).le, div_le_one_of_le₀ (le_max_left _ _) (hden u hu).le⟩
  have hcont : ContinuousOn φ unitInterval := ContinuousOn.div continuousOn_id
    (continuous_id.max (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn
    fun u hu => (hden u hu).ne'
  have hmono : MonotoneOn φ unitInterval := by
    intro x hx y hy hxy
    simp only [hφ]
    rw [div_le_div_iff₀ (hden x hx) (hden y hy)]
    rcases le_total y (T * (1 - y)) with h1 | h1
    · rw [max_eq_right h1, max_eq_right (by nlinarith [hx.1, hy.1])]
      nlinarith [hx.1, hy.1]
    · rw [max_eq_left h1]
      have h2 : x * y ≤ y * x := by linarith [mul_comm x y]
      exact h2.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hy.1)
  have h0 : φ 0 = 0 := by simp [hφ]
  have h1 : φ 1 = 1 := by simp [hφ]
  have h2 : (longer w a η).segment T = Curve.ofFun F := rfl
  rw [h2, ← ofFun_comp' hFc.continuousOn hmap hcont hmono h0 h1]
  unfold Stage.path
  refine N17_2Chart.ofFun_congr fun u => ?_
  have hu := u.2
  by_cases h3 : (u : ℝ) < 1
  · rw [Stage.fromTime, ite_eq_left h3]
    simp only [hF, hφ, Function.comp_apply]
    have h4 : (0 : ℝ) < 1 - u := by linarith
    rcases le_total (u : ℝ) (T * (1 - u)) with h5 | h5
    · rw [max_eq_right h5]
      have h6 : (T : ℝ) * (u / (T * (1 - u))) = u / (1 - u) := by field_simp
      rw [h6, h]
      refine Real.toNNReal_le_iff_le_coe.2 ?_
      rwa [div_le_iff₀ h4]
    · have h6 : (0 : ℝ) < u := lt_of_lt_of_le (mul_pos hT' h4) h5
      rw [max_eq_left h5, div_self h6.ne', mul_one, Real.toNNReal_coe, h T le_rfl]
      have h7 : T ≤ ((u : ℝ) / (1 - u)).toNNReal := by
        exact NNReal.le_toNNReal_of_coe_le ((le_div_iff₀ h4).2 h5)
      rw [hg.2.2.1 ((u : ℝ) / (1 - u)).toNNReal (by rw [hl]; exact ENNReal.coe_le_coe.2 h7), hl, ENNReal.toNNReal_coe]
  · have h4 : (u : ℝ) = 1 := le_antisymm hu.2 (not_lt.1 h3)
    rw [Stage.fromTime, ite_eq_right h3, Function.comp_apply, h4, h1, Stage.endPoint,
      ite_eq_right (by rw [hl]; exact ENNReal.coe_ne_top), hl, ENNReal.toNNReal_coe]
    simp only [hF, mul_one, Real.toNNReal_coe, h T le_rfl]

end Longer

end IGBlueprint.Lib.N7_3Fin
