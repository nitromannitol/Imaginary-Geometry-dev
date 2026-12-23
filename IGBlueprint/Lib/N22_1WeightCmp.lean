import IGBlueprint.Lib.N22_1WeightPair

/-!
# Node 22.1, finite weights: the plane field against the proper field

`flat_le`: there is a finite constant `D` such that for every measurable `b : Fld O → [0,1]` and
every choice of positive numbers `l y`,
`∫ b(x|_O) d flat(x) ≤ ∫ min(1, (D + (exp (l y) - 1) E b(h|_O + y)) / l y) dy`,
where `h` is the proper field on `U`. Both fields split over a window `W` between `O` and `U` as
zero-boundary noise plus an independent harmonic field; the harmonic parts are compared at fixed
noise by the entropy bound of `N22_1WeightShift`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N22_1Weight

open IGBlueprint LQGMetric LQGMetric.MarkovZB InteractingSLE.GFF QuantumZipper
  IGBlueprint.Lib.N25_2 IGBlueprint.Lib.N22_1Fin

variable {U W O : Window} {m : ℂ → ℝ}

/-- the reading on `O` of a split plane field after a shift -/
theorem read_shift (hOW : O ≤ W) {h : Fld ⊤} {z k : Fld W} (hd : restrictDist W h = z + k) (c : ℝ) :
    restrictField O (shift h c) = restrictDist O (z + shift k c) := by
  rw [N25_2.restrictField_shift, restrictField_eq le_top,
    ← N25_2.restrictDist_restrictDist hOW le_top, hd]
  refine fld_ext fun φ => ?_
  rw [N25_2Pin.shift_apply, restrictDist_apply, restrictDist_apply]
  show z _ + k _ + _ = z _ + shift k c _
  rw [N25_2Pin.shift_apply]
  have : mass (testIncl O W φ) = mass φ := by unfold mass; rw [coe_testIncl hOW]
  rw [this]; ring

/-- **The two fields on one window.** -/
theorem compare (hU : properData U m) (hOU : insideCompactly O U) (h0 : (0 : ℂ) ∈ points O) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (h : Ω → Fld ⊤) (c : Ω → ℝ) (D : ℝ≥0∞), IsWholePlaneGFF h P ∧ Measurable c ∧ D < ⊤ ∧
      ∀ b : Fld O → ℝ≥0∞, Measurable b → (∀ f, b f ≤ 1) → ∀ l : ℝ, 0 ≤ l →
        ENNReal.ofReal l * ∫⁻ ω, b (restrictField O (shift (h ω) (c ω))) ∂P ≤
          D + ENNReal.ofReal (Real.exp l - 1) * ∫⁻ T, b (restrictField O T) ∂gffLaw U m := by
  obtain ⟨hOc, hOUs⟩ := hOU
  obtain ⟨W0, hW0o, hOW0, hW0U, hW0c⟩ :=
    exists_open_between_and_isCompact_closure hOc U.isOpen hOUs
  set W : Window := ⟨W0, hW0o⟩
  have hOW : closure (points O) ⊆ points W := hOW0
  have hWU : W ≤ U := fun z hz => hW0U (subset_closure hz)
  have hWb : Bornology.IsBounded (points W) := hW0c.isBounded.subset subset_closure
  have hW : ZBAdmissible W := zbAdmissible_of_isBounded hWb
  have hWne : (points W).Nonempty := ⟨0, hOW (subset_closure h0)⟩
  have hOW' : O ≤ W := fun z hz => hOW (subset_closure hz)
  have hPU := isProbabilityMeasure_gffLaw hU.1.2 (locallyIntegrableOn_of_proper hU)
  obtain ⟨X, mX, ν, ψ, M, K₃, hν, hK₃, hK₃W, hψM, hψ0, hψm, hcut⟩ := exists_probe hOc hOW
  have hψ : Measurable fun p : Fld W × X => p.1 (ψ p.2) := hψm measurable_id
  obtain ⟨Z', K', hZ'm, hK'm, hZ', hind', hharm', hdec'⟩ :=
    N25_2.proper_markov hU.1.2 hU.2.2.2.2 hWU
  obtain ⟨Ω, mΩ, P, hP, h, Z, K, hh, hZm, hKm, hZ, hind, hharm, hdec⟩ :=
    N25_2.exists_plane_split hWb
  have hχ₀ : mass (unitTest W) = 1 := N25_2Pin.mass_unitTest hWne
  have hsm : Measurable fun k : Fld W => shift k (-k (unitTest W)) :=
    N25_2.measurable_shiftMap.comp (measurable_id.prodMk (measurable_distOn_apply _).neg)
  have hK₁m : Measurable fun ω => shift (K ω) (-K ω (unitTest W)) := hsm.comp hKm
  have hind₁ : IndepFun Z (fun ω => shift (K ω) (-K ω (unitTest W))) P :=
    hind.comp measurable_id hsm
  refine ⟨Ω, mΩ, P, hP, h, fun ω => -K ω (unitTest W),
    ∫⁻ ω, sz ν ψ (shift (K ω) (-K ω (unitTest W))) ∂P + ∫⁻ T, sz ν ψ (K' T) ∂gffLaw U m, hh,
    ((measurable_distOn_apply _).comp hKm).neg,
    ENNReal.add_lt_top.2 ⟨plane_fin hK₃ hψM hψ0 hψ hh hZ hind hdec hχ₀ hK₁m,
      proper_fin hU hWU hK₃ hK₃W hψM hψ0 hψ hK'm hZ' hind' hdec'⟩, fun b hb hb1 l hl => ?_⟩
  have hE1 : ∫⁻ ω, b (restrictField O (shift (h ω) (-K ω (unitTest W)))) ∂P =
      ∫⁻ ω, nmean W O b (shift (K ω) (-K ω (unitTest W))) ∂P := by
    rw [← lintegral_split hW hZm hK₁m hZ hind₁ hb]
    exact lintegral_congr fun ω => congrArg b (read_shift hOW' (hdec ω) _)
  have hE2 : ∫⁻ T, b (restrictField O T) ∂gffLaw U m = ∫⁻ T, nmean W O b (K' T) ∂gffLaw U m := by
    rw [← lintegral_split hW hZ'm hK'm hZ' hind' hb]
    refine lintegral_congr fun T => ?_
    rw [← hdec' T, restrictField_eq hWU, N25_2.restrictDist_restrictDist hOW' hWU,
      restrictField_eq (hOW'.trans hWU)]
  rw [hE1, hE2]
  exact mixed_le hK₁m hK'm (measurable_nmean hW hb) (measurable_sz hψ)
    (hharm.mono fun ω hω => harm_shift hω _) hharm'
    fun k k' hk hk' => pair_le hW hOW' hψ hcut hb hb1 hl hk hk'

/-- **The flat field against the proper field.** -/
theorem flat_le (hU : properData U m) (hOU : insideCompactly O U) (h0 : (0 : ℂ) ∈ points O) :
    ∃ D : ℝ≥0∞, D < ⊤ ∧ ∀ b : Fld O → ℝ≥0∞, Measurable b → (∀ f, b f ≤ 1) → ∀ l : ℝ → ℝ,
      (∀ y, 0 < l y) → ∫⁻ x, b (restrictField O x) ∂flat ≤
        ∫⁻ y, min 1 ((ENNReal.ofReal (l y))⁻¹ * (D + ENNReal.ofReal (Real.exp (l y) - 1) *
          ∫⁻ T, b (shift (restrictField O T) y) ∂gffLaw U m)) ∂(volume : Measure ℝ) := by
  obtain ⟨Ω, mΩ, P, hP, h, c, D, hh, hc, hD, key⟩ := compare hU hOU h0
  refine ⟨D, hD, fun b hb hb1 l hl => ?_⟩
  have hres : Measurable (restrictField (U := ⊤) O) := N2_3R.measurable_restrictField le_top
  have hF : Measurable fun x : Fld ⊤ => b (restrictField O x) := hb.comp hres
  rw [lintegral_flat_of hh hF]
  have e1 : ∀ ω, ∫⁻ y, b (restrictField O (shift (h ω) y)) ∂(volume : Measure ℝ) =
      ∫⁻ y, b (shift (restrictField O (shift (h ω) (c ω))) y) ∂(volume : Measure ℝ) := fun ω => by
    rw [← lintegral_add_left_eq_self (fun y => b (restrictField O (shift (h ω) y))) (c ω)]
    refine lintegral_congr fun y => ?_
    rw [← N25_2.shift_fld_shift, N25_2.restrictField_shift]
  simp only [e1]
  have hm : Measurable fun q : Ω × ℝ => b (shift (restrictField O (shift (h q.1) (c q.1))) q.2) :=
    hb.comp (N25_2.measurable_shiftMap.comp ((hres.comp (N25_2.measurable_shiftMap.comp
      ((hh.measurable.prodMk hc).comp measurable_fst))).prodMk measurable_snd))
  rw [lintegral_lintegral_swap (f := fun ω y =>
    b (shift (restrictField O (shift (h ω) (c ω))) y)) hm.aemeasurable]
  refine lintegral_mono fun y => le_min ?_ ?_
  · refine (lintegral_mono fun ω => hb1 _).trans (le_of_eq ?_)
    rw [lintegral_const, measure_univ, mul_one]
  · have hs : Measurable fun f : Fld O => shift f y :=
      N25_2.measurable_shiftMap.comp (measurable_id.prodMk measurable_const)
    exact (ENNReal.mul_le_iff_le_inv (ENNReal.ofReal_pos.2 (hl y)).ne' ENNReal.ofReal_ne_top).1
      (key (fun f => b (shift f y)) (hb.comp hs) (fun f => hb1 _) (l y) (hl y).le)

end IGBlueprint.Lib.N22_1Weight
