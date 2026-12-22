import IGBlueprint.Lib.N29_4FinLevy
import IGBlueprint.Lib.N2_3Stage

/-! # Node 29.4: the evolution in the capacity clock and its stage -/

set_option autoImplicit false
noncomputable section

open Set Metric Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N29_4Fin

open InteractingSLE InteractingSLE.Restart InteractingSLE.Ito InteractingSLE.MartChar InteractingSLE.MartChar.RealFlow
local notation "QH" => QuantumZipper.H

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
  {X : Ω → HalfPath} {w : Word} {G : Set Ω} {Wb : Ω → ℝ≥0 → ℝ} {e : Ω → ℝ} {M : ℝ} {ω : Ω}
  {q b : ℝ} {f : Ω → ℝ≥0 → ℝ}

/-- One side of a legal word never reaches the continuation threshold. -/
theorem no_side {n : ℕ} {ρ x : Fin n → ℝ} {v : Fin n → ℝ} {y : ℝ} (hx : ∀ i, 0 ≤ x i)
    (hle : ∀ i, y ≤ v i) (hmono : ∀ i j, x i ≤ x j → v i ≤ v j)
    (hcum : ∀ r, 0 ≤ r → -2 < ∑ i, if x i ≤ r then ρ i else 0) :
    -2 < ∑ i ∈ Finset.univ.filter (fun i => v i = y), ρ i := by
  by_cases hne : (Finset.univ.filter fun i => v i = y).Nonempty
  · obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_max_image _ x hne
    have h0 : v i₀ = y := (Finset.mem_filter.1 hi₀).2
    have h1 := hcum (x i₀) (hx i₀)
    rw [← Finset.sum_filter] at h1
    convert h1 using 2
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hj; exact hmax j (Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩)
    · intro hj; exact le_antisymm ((hmono j i₀ hj).trans h0.le) (hle j)
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne]; norm_num

namespace Glob
variable (h : Glob P F X q w b G Wb) (hWc : ∀ ω ∈ G, Continuous (Wb ω)) (hw : w.legal) (hq : 0 < q)
  (hF : F.IsRightContinuous)
include h hWc hw

theorem no_thr (ω : Ω) (t : ℝ≥0) : ¬ ForceWord.ThresholdCondition w.ρL w.ρR (Qp X G Wb t ω)
    (fun i => geomL (Qp X G Wb) w.xL i t ω) (fun j => geomR (Qp X G Wb) w.xR j t ω) := by
  have hc := Bessel.continuous_realPath (h.Qc hWc hw) ω
  have hc' : Continuous (Bessel.realPath (fun t ω => -Qp X G Wb t ω) ω) :=
    Bessel.continuous_realPath (fun ω => (h.Qc hWc hw ω).neg) ω
  obtain ⟨hxLa, hxL0, hxRm, hxR0⟩ := hw.1
  unfold ForceWord.ThresholdCondition
  rw [not_or, not_le, not_le]
  constructor
  · have h1 := no_side (ρ := w.ρL) (x := fun i => -w.xL i)
      (v := fun i => rightImg (Bessel.realPath (fun t ω => -Qp X G Wb t ω) ω) (-w.xL i) t)
      (y := -Qp X G Wb t ω) (fun i => neg_nonneg.2 (hxL0 i)) (fun i => by
        have := le_rightImg hc' (-w.xL i) t.coe_nonneg
        rwa [MartChar.realPath_coe] at this)
      (fun i j hij => rightImg_mono_index hc' t.coe_nonneg hij) (fun r hr => by
        have := hw.2 .left r hr
        have e1 : w.cum .left r = ∑ i, if -w.xL i ≤ r then w.ρL i else 0 := by
          unfold Word.cum
          refine Finset.sum_congr rfl fun i _ => ?_
          have : |w.xL i| = -w.xL i := abs_of_nonpos (hxL0 i)
          show (if |w.xL i| ≤ r then w.ρL i else 0) = _
          rw [this]
        rwa [e1] at this)
    have e2 : (Finset.univ.filter fun i => geomL (Qp X G Wb) w.xL i t ω = Qp X G Wb t ω) =
        Finset.univ.filter fun i => rightImg (Bessel.realPath (fun t ω => -Qp X G Wb t ω) ω) (-w.xL i) t =
          -Qp X G Wb t ω := by
      ext i
      unfold geomL
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor <;> intro h2 <;> linarith
    rw [e2]; exact h1
  · exact no_side (ρ := w.ρR) (x := w.xR)
      (v := fun i => rightImg (Bessel.realPath (Qp X G Wb) ω) (w.xR i) t)
      (y := Qp X G Wb t ω) hxR0 (fun i => by
        have := le_rightImg hc (w.xR i) t.coe_nonneg
        rwa [MartChar.realPath_coe] at this)
      (fun i j hij => rightImg_mono_index hc t.coe_nonneg hij) (fun r hr => by
        have := hw.2 .right r hr
        have e1 : w.cum .right r = ∑ i, if w.xR i ≤ r then w.ρR i else 0 := by
          unfold Word.cum
          refine Finset.sum_congr rfl fun i _ => ?_
          have : |w.xR i| = w.xR i := abs_of_nonneg (hxR0 i)
          show (if |w.xR i| ≤ r then w.ρR i else 0) = _
          rw [this]
        rwa [e1] at this)

include hq in
/-- **The capacity-parametrised driver is the full `SLE_q(ρ)` evolution.** -/
theorem evol [IsProbabilityMeasure P] : IsIntegratedSLEEvolution q w.xL w.xR w.ρL w.ρR P (h.Fc hF)
    (Qp X G Wb) (geomL (Qp X G Wb) w.xL) (geomR (Qp X G Wb) w.xR) (Bm X q w G Wb) (fun _ => ⊤) := by
  set W := Qp X G Wb with hWdef
  have hWcc : ∀ ω, Continuous fun t => W t ω := h.Qc hWc hw
  have hWa : StronglyAdapted (h.Fc hF) W := h.Qa hWc hw hF
  have hw1 : ∀ ω, Continuous (Bessel.realPath W ω) := Bessel.continuous_realPath hWcc
  have hw' : ∀ ω, Continuous (Bessel.realPath (fun t ω => -W t ω) ω) :=
    Bessel.continuous_realPath fun ω => (hWcc ω).neg
  have hW0 : ∀ ω, W 0 ω = 0 := fun ω => by
    by_cases hω : ω ∈ G
    · have := h.Qp_cap hω h.flatW 0
      rw [cap_zero (h.core.val ω hω), h.core.W0 hω] at this; exact this
    · simp [hWdef, Qp, hω]
  have hw0 : ∀ ω, Bessel.realPath W ω 0 = 0 := fun ω => by simp [Bessel.realPath, hW0 ω]
  have hw0' : ∀ ω, Bessel.realPath (fun t ω => -W t ω) ω 0 = 0 := fun ω => by
    simp [Bessel.realPath, hW0 ω]
  obtain ⟨hxLa, hxL0, hxRm, hxR0⟩ := hw.1
  have hVL0 : ∀ i ω, geomL W w.xL i 0 ω = w.xL i := fun i ω => by
    simp only [geomL, NNReal.coe_zero]
    rw [rightImg_zero (hw' ω) (hw0' ω) (neg_nonneg.2 (hxL0 i)), neg_neg]
  have hVR0 : ∀ i ω, geomR W w.xR i 0 ω = w.xR i := fun i ω => by
    simp only [geomR, NNReal.coe_zero]
    exact rightImg_zero (hw1 ω) (hw0 ω) (hxR0 i)
  have hVLa := stronglyAdapted_geomL hWa hWcc w.xL
  have hVRa := stronglyAdapted_geomR hWa hWcc w.xR
  have hordL : ∀ ω t i, geomL W w.xL i t ω ≤ W t ω := fun ω t i => by
    have h := le_rightImg (hw' ω) (-w.xL i) t.coe_nonneg
    rw [MartChar.realPath_coe] at h
    simp only [geomL]
    linarith
  have hordR : ∀ ω t i, W t ω ≤ geomR W w.xR i t ω := fun ω t i => by
    have h := le_rightImg (hw1 ω) (w.xR i) t.coe_nonneg
    rw [MartChar.realPath_coe] at h
    exact h
  have hpathL := isForcePath_geomL hWcc w.xL
  have hpathR := isForcePath_geomR hWcc w.xR
  have hantiL : ∀ ω i, Antitone fun t => geomL W w.xL i t ω := fun ω i a b hab => by
    simp only [geomL, neg_le_neg_iff]
    exact rightImg_mono_time (hw' ω) _ a.coe_nonneg hab
  have hmonoR : ∀ ω j, Monotone fun t => geomR W w.xR j t ω := fun ω j a b hab =>
    rightImg_mono_time (hw1 ω) _ a.coe_nonneg hab
  have hidxL : ∀ ω t, Antitone fun i => geomL W w.xL i t ω := fun ω t i j hij => by
    simp only [geomL, neg_le_neg_iff]
    exact rightImg_mono_index (hw' ω) t.coe_nonneg (neg_le_neg (hxLa hij))
  have hidxR : ∀ ω t, Monotone fun j => geomR W w.xR j t ω := fun ω t i j hij =>
    rightImg_mono_index (hw1 ω) t.coe_nonneg (hxRm hij)
  have hmergeL : ∀ ω i j s t, s ≤ t → geomL W w.xL i s ω = geomL W w.xL j s ω →
      geomL W w.xL i t ω = geomL W w.xL j t ω := fun ω i j s t hst h => by
    simp only [geomL, neg_inj] at h ⊢
    exact rightImg_eq_of_eq' (hw' ω) s.coe_nonneg hst h
  have hmergeR : ∀ ω i j s t, s ≤ t → geomR W w.xR i s ω = geomR W w.xR j s ω →
      geomR W w.xR i t ω = geomR W w.xR j t ω := fun ω i j s t hst h =>
    rightImg_eq_of_eq' (hw1 ω) s.coe_nonneg hst h
  have hsep : ∀ ω t, 0 < t → ∀ i j, geomL W w.xL i t ω = W t ω → geomR W w.xR j t ω ≠ W t ω :=
    fun ω t ht i j hL hR => by
      have hsum := rightImg_add_rightImg_neg_ge (hw1 ω) (w.xR j) (-w.xL i) t.coe_nonneg
      rw [← realPath_neg] at hsum
      simp only [geomL, geomR] at hL hR
      have hpos : 0 < Real.sqrt t := Real.sqrt_pos.2 (by exact_mod_cast ht)
      linarith
  have hB : IsFilteredBrownianReal (h.Fc hF) (Bm X q w G Wb) P := h.levy hWc hw hq hF
  have hBpre := LocalTime.isFilteredPreBrownian_of_isFilteredBrownianReal hB
  have hBc := h.Bc (q := q) hWc hw
  have hdec := fun t ω => driver_eq_sqrt_mul_sub (ρL := w.ρL) (ρR := w.ρR) hq hW0 hVL0 hVR0 t ω
  have hsk : Real.sqrt q ≠ 0 := (Real.sqrt_pos.2 hq).ne'
  have hL := ae_forceDefect_left_eq_zero hsk hBpre hBc hdec hWcc hWa hVLa hVRa hpathL hpathR
    hordL hantiL hmonoR hmergeL hidxL hsep
  have hR := ae_forceDefect_right_eq_zero hsk hBpre hBc hdec hWcc hWa hVLa hVRa hpathL hpathR
    hordR hantiL hmonoR hmergeR hidxR hsep
  have hnt := h.no_thr hWc hw
  have hTT : ∀ ω, thresholdTime w.ρL w.ρR (fun t => W t ω) (fun i t => geomL W w.xL i t ω)
      (fun j t => geomR W w.xR j t ω) = ⊤ := fun ω => by
    unfold thresholdTime
    rw [if_neg]
    rintro ⟨t, ht⟩
    exact hnt ω t ht
  have hζ : ∀ t : ℝ≥0, MeasurableSet[h.Fc hF t] {_ω : Ω | (⊤ : ℝ≥0∞) ≤ t} := fun t => by simp
  refine ⟨hB, adaptedBefore_of_stronglyAdapted hζ hWa,
    fun i => adaptedBefore_of_stronglyAdapted hζ (hVLa i),
    fun j => adaptedBefore_of_stronglyAdapted hζ (hVRa j), ?_⟩
  filter_upwards [hL, hR] with ω hLω hRω
  have h1 := isIntegratedSLEPath_of_forceDefect_eq_zero (hW0 ω) (fun i => hVL0 i ω)
    (fun j => hVR0 j ω) (hWcc ω) (hpathL ω) (hpathR ω) (hordL ω) (hordR ω) (hidxL ω) (hidxR ω)
    (hmergeL ω) (hmergeR ω) (fun t => hdec t ω) (fun t _ i => hLω t (fun u _ => hnt ω u) i)
    (fun t _ j => hRω t (fun u _ => hnt ω u) j)
  rw [hTT ω] at h1
  exact h1

/-- **The stage of the collapsed path**: its law is the stage law. -/
theorem stage [IsProbabilityMeasure P] (hq : 0 < q) (hF : F.IsRightContinuous) :
    ∃ Y : Ω → Stage, HasLawOn P Y (stageLaw q w) ∧
      ∀ᵐ ω ∂P, (Y ω).life = ⊤ ∧ (∀ t, (Y ω).W t = Qp X G Wb t ω) ∧ (Y ω).generated := by
  have hE := h.evol hWc hw hq hF
  set D := StageLaw.driveOf w (Qp X G Wb) (geomL (Qp X G Wb) w.xL) (geomR (Qp X G Wb) w.xR) (fun _ => ⊤) with hD
  have hDm : Measurable D := StageLaw.measurable_driveOf hE.2.1 hE.2.2.1 hE.2.2.2.1
  obtain ⟨hev, hfrz⟩ := StageLaw.evolves_driveOf hq hE
  obtain ⟨η, hηm, hηc, hgen⟩ := StageLaw.traceStep hq hw.1 Ω mΩ P _ D _ hDm hev hfrz
  set Y : Ω → Stage := fun ω => { toDrive := D ω, η := η ω } with hY
  have hYm : Measurable Y := by
    refine StageLaw.measurable_of_comap ?_
    simp only [Function.comp_def]
    refine hDm.prodMk (hηm.prodMk ?_)
    convert measurable_const (a := true) using 1
    funext ω
    exact decide_eq_true (hηc ω)
  have hlaw : IsStageLaw q w (P.map Y) := by
    refine ⟨⟨Ω, mΩ, P⟩, Y, ⟨hYm, ⟨_, _, hev⟩, ?_⟩, hYm.aemeasurable, rfl⟩
    filter_upwards [hfrz, hgen] with ω h1 h2 using ⟨h1, h2⟩
  have heq : P.map Y = stageLaw q w :=
    N2_3.isStageLaw_unique hq hw.1 hlaw (Classical.epsilon_spec ⟨_, hlaw⟩)
  refine ⟨Y, ⟨hYm.aemeasurable, heq⟩, ?_⟩
  filter_upwards [hgen] with ω h1
  refine ⟨rfl, fun t => ?_, h1⟩
  have h2 : StageLaw.frzVal 0 ⊤ (fun t => Qp X G Wb t ω) = fun t => Qp X G Wb t ω := by
    funext t; simp [StageLaw.frzVal]
  show StageLaw.frzPath 0 ⊤ (fun t => Qp X G Wb t ω) t = _
  rw [StageLaw.frzPath_eq (by rw [h2]; exact h.Qc hWc hw ω), h2]

end Glob

end IGBlueprint.Lib.N29_4Fin
