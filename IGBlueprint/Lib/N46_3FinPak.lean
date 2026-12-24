import IGBlueprint.Lib.N46_3FinCht
import IGBlueprint.Lib.N46_3FinGiv
import IGBlueprint.Lib.N36_2FinReaCnd
import IGBlueprint.Lib.N30_2FinCond

/-!
# Node 46.3: the survey passes the tests of 34.2

`Env.given`: the conditional law of the field in the disk chart at a visit; `packStep : PackStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N46_3Fin

open scoped IGBlueprint.Lib.N46_2Fin

open IGBlueprint
open SupercriticalConformalCovariance (IsConformalBijection)
open LQGMetric (ZBAdmissible)
open IGBlueprint.Lib.N46_2Fin (Sight out outer Rec Mean)
open IGBlueprint.Lib.N34_5Fin (rec_ac rec_map rec_congr chart_val chart_diff chart_inj)
open IGBlueprint.Lib.N30_4Fin (Recovers.trans Recovers.pair)

/-! ### One chart -/

section One
variable {U : Window} {s : ℝ} {F : SphereMap}

theorem chart_conf (h : normalizedDisk U s F) : IsConformalBijection (localCoord F) D (points U) :=
  (N34_5FinDsk.coord_conf (S := D) (V := points U) h.1).2

theorem chart_adm (h : normalizedDisk U s F) : ZBAdmissible U ∧ (points U).Nonempty := by
  have h1 := InteractingSLE.isConformalBijection_invFunOn isOpen_ball (chart_conf h)
  exact ⟨SupercriticalConformalCovariance.ZBConformal.zbAdmissible_of_conf (V := ⟨ball 0 1, isOpen_ball⟩) h1
    (LQGMetric.zbAdmissible_of_isBounded isBounded_ball), _, (chart_val h (mem_ball_self one_pos)).1⟩

theorem logs_cont (h : normalizedDisk U s F) : ContinuousOn (logRatio D (localCoord F) (-s)) D ∧ ContinuousOn (logDeriv D (localCoord F) (-s)) D := by
  have h00 : (0 : ℂ) ∈ D := mem_ball_self one_pos
  have hd := chart_diff h
  have hF0 : localCoord F 0 = 0 := congrArg value h.2.1
  have h0 : deriv (localCoord F) 0 = Complex.exp ((-s : ℝ) : ℂ) := h.2.2.trans (Complex.ofReal_exp _)
  have hne : ∀ w ∈ D, deriv (localCoord F) w ≠ 0 := fun w hw => QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_ball hd (chart_inj h) hw
  have hq : DifferentiableOn ℂ (fun z => if z = 0 then deriv (localCoord F) 0 else localCoord F z / z) D := by
    have h1 : DifferentiableOn ℂ (dslope (localCoord F) 0) D := (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds h00)).2 hd
    refine h1.congr fun z _ => ?_
    by_cases hz : z = 0
    · rw [ite_eq_left hz, hz, dslope_same]
    · rw [ite_eq_right hz, dslope_of_ne _ hz, slope_def_field, hF0, sub_zero, sub_zero]
  refine ⟨(N21_1Pair.logAt_disk_spec hq (fun w hw => ?_) (by simpa using h0)).1.continuousOn,
    (N21_1Pair.logAt_disk_spec (hd.deriv isOpen_ball) hne h0).1.continuousOn⟩
  by_cases hz : w = 0
  · simp only [hz, ite_eq_left]; exact hne 0 h00
  · simp only [hz, ite_eq_right, not_false_eq_true]
    exact div_ne_zero (fun e => hz (chart_inj h hw h00 (e.trans hF0.symm))) hz

end One

/-! ### Multiples of a law -/

theorem known_iff {Ω : Type} {mΩ : MeasurableSpace Ω} {P Q : Measure Ω} (h : ∀ h' : Ω → Prop, (∀ᵐ x ∂Q, h' x) ↔ ∀ᵐ x ∂P, h' x) :
    ∀ (m : MeasurableSpace Ω) (A : Set Ω), @Known Ω mΩ Q m A ↔ @Known Ω mΩ P m A := fun _ _ =>
  exists_congr fun _ => and_congr_right fun _ => h _

section Smul
variable {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω} {c : ℝ≥0∞}

theorem ae_smul (hc : c ≠ 0) (h' : Ω → Prop) : (∀ᵐ x ∂(c • P), h' x) ↔ ∀ᵐ x ∂P, h' x := by
  rw [ae_iff, ae_iff, Measure.smul_apply, smul_eq_mul, mul_eq_zero]
  exact ⟨fun h => h.resolve_left hc, Or.inr⟩

theorem sigma_smul (hc : c ≠ 0) (Z : Ω → X) : readSigma (c • P) Z = readSigma P Z := by
  unfold readSigma
  congr 1; ext A
  exact and_congr_right fun _ => known_iff (ae_smul hc) _ _

theorem green_smul [IsFiniteMeasure P] (hc : c ≠ 0) (hc' : c ≠ ∞) {Z : Ω → X} {f M : Ω → PlaneField} {A : Ω → Set ℂ} (hf : AEMeasurable f P)
    (h : GreenGiven P (readSigma P Z) f M A) : GreenGiven (c • P) (readSigma (c • P) Z) f M A := by
  obtain ⟨h1, h2, h3⟩ := h
  rw [sigma_smul hc]
  refine ⟨h1.smul_measure c, fun B hB => (known_iff (ae_smul hc) _ _).2 (h2 B hB), fun φ => ?_⟩
  have hi : Integrable (fun x => cis (f x φ)) P := by
    refine Integrable.of_bound (C := 1) ?_ (ae_of_all _ fun x => ?_)
    · have h4 : Measurable fun T : PlaneField => cis (T φ) := by
        exact Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp (LQGMetric.measurable_distOn_apply φ)).mul_const _)
      exact (h4.comp_aemeasurable hf).aestronglyMeasurable
    · unfold cis; rw [Complex.norm_exp_ofReal_mul_I]
  have h5 := N30_2Fin.condExp_smul_measure' (P := P) (G := readSigma P Z) (N42_1Fin.readSigma_le (P := P) Z) hc hc' hi
  exact (ae_smul hc _).2 (h5.trans (h3 φ))

end Smul

/-! ### The test at a visit -/

variable {K : ℝ} {p : Seed} {z : ℕ → ℂ} {j : ℕ}

/-- The chart at the visit. -/
def Fj (K : ℝ) (p : Seed) (z : ℕ → ℂ) (j : ℕ) (g : WPField p.r) : ℂ → ℂ := localCoord ((chn K p g).f (tm K p z j g))

/-- The coordinate term at the visit. -/
def bj (K : ℝ) (p : Seed) (z : ℕ → ℂ) (j : ℕ) (g : WPField p.r) (ζ : ℂ) : ℝ :=
  (p.exteriorSeed K).a * (logRatio D (Fj K p z j g) (-tm K p z j g) ζ).im + (p.exteriorSeed K).b * (logRatio D (Fj K p z j g) (-tm K p z j g) ζ).re -
    (p.exteriorSeed K).σ * (logDeriv D (Fj K p z j g) (-tm K p z j g) ζ).im

theorem Geo.disk {g : WPField p.r} (h : Geo K p z g) : normalizedDisk (dom K p z j g) (tm K p z j g) ((chn K p g).f (tm K p z j g)) :=
  (chain_f h.clk _).1

theorem Geo.bj_cont {g : WPField p.r} (h : Geo K p z g) : ContinuousOn (bj K p z j g) D := by
  obtain ⟨h1, h2⟩ := logs_cont (h.disk (j := j))
  exact (((Complex.continuous_im.comp_continuousOn h1).const_mul _).add ((Complex.continuous_re.comp_continuousOn h1).const_mul _)).sub
    ((Complex.continuous_im.comp_continuousOn h2).const_mul _)

namespace Env

variable (E : Env K p z)
include E

/-- The chart and its coordinate term are read from the record. -/
theorem read_chart (j : ℕ) {ζ : ℂ} (hζ : ζ ∈ D) : Recovers ((sight K p z).law j) (rcd K p z j) (fun g => (Fj K p z j g ζ, bj K p z j g ζ)) := by
  obtain ⟨H, hH, h⟩ := exists_reads ζ hζ
  have h1 := E.good.dom j
  have h2 : Measurable fun U : Window => ((H U).2.1, (p.exteriorSeed K).a * (H U).2.2.1.im + (p.exteriorSeed K).b * (H U).2.2.1.re -
      (p.exteriorSeed K).σ * (H U).2.2.2.im) := by fun_prop
  refine rec_congr (Recovers.trans h1 (rec_map (N34_5Fin.Recovers.meas h1) h2)) (ae_of_all _ fun _ => rfl) ?_
  filter_upwards [E.at_ae j] with g hg
  have h3 := h _ _ _ (hg.geo.disk (j := j))
  show (fun y : ℝ × ℂ × ℂ × ℂ => (y.2.1, (p.exteriorSeed K).a * y.2.2.1.im + (p.exteriorSeed K).b * y.2.2.1.re - (p.exteriorSeed K).σ * y.2.2.2.im))
    (H (dom K p z j g)) = _
  rw [h3]
  rfl

/-- **The conditional law in the disk chart.** -/
theorem given (j : ℕ) {M : WPField p.r → PlaneField} (hM : Mean (sight K p z) j M) (hR : ∀ᵐ g ∂(sight K p z).law j, Reads K p z j (M g) g) :
    Given ((srv K p z).law (wpField p.r) j) ((srv K p z).Z j) ((srv K p z).chart j)
      fun y => gffLaw dWin (y.2.2.harmonic (p.exteriorSeed K).q ((p.exteriorSeed K).C + (p.exteriorSeed K).P)) := by
  have := E.prob
  set Q := (sight K p z).law j with hQ
  have hfQ : IsFiniteMeasure Q := by rw [hQ]; unfold N46_2Fin.Sight.law; infer_instance
  show Given Q _ _ _
  have hZs : ∀ᵐ g ∂Q, Zc K p z j g = (srv K p z).Z j g := (E.Z_ae j).mono fun _ h => h.symm
  have hMm : AEMeasurable M Q := hM.1.1
  have hZ : AEMeasurable (fun g => (rcd K p z j g, M g)) Q := (E.rcd_aem j).prodMk hMm
  have hf1 : Recovers Q (fun g => (rcd K p z j g, M g)) (rcd K p z j) := rec_map hZ measurable_fst
  by_cases h0 : Q univ = 0
  · have hz : Q = 0 := Measure.measure_univ_eq_zero.1 h0
    rw [hz]
    refine ⟨aemeasurable_zero_measure, aemeasurable_zero_measure, by rw [Measure.map_zero]; exact aemeasurable_zero_measure,
      by rw [Measure.map_zero]; exact ae_zero.symm ▸ Filter.eventually_bot, fun A B _ _ => by simp⟩
  have hc : (Q univ)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (measure_ne_top _ _)
  have hc' : (Q univ)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 h0
  have hP : IsProbabilityMeasure ((Q univ)⁻¹ • Q) := ⟨by rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel h0 (measure_ne_top _ _)]⟩
  have hac : (Q univ)⁻¹ • Q ≪ Q := Measure.smul_absolutelyContinuous
  have hrc {ζ : ℂ} (hζ : ζ ∈ D) := rec_ac (Recovers.trans hf1 (E.read_chart j hζ)) hac
  have hq := ext_good E.sector
  have key := given_disk (P := (Q univ)⁻¹ • Q) (D₀ := (sight K p z).f j) (M := M) ((E.f_aem j).mono_ac hac) (hZ.mono_ac hac)
    (A := dom K p z j) (F := Fj K p z j) (β := bj K p z j) (s := (srv K p z).Z j) (a := fun y => y.2.2) (q := (p.exteriorSeed K).q)
    (C := (p.exteriorSeed K).C + (p.exteriorSeed K).P) (ρ := (p.exteriorSeed K).ρ)
    ((ae_smul hc _).2 ((E.at_ae j).mono fun g h => chart_adm h.geo.disk)) (green_smul hc hc' (E.f_aem j) hM.1) ((ae_smul hc _).2 hM.2)
    ((ae_smul hc _).2 ((E.at_ae j).mono fun g h => ⟨chart_conf h.geo.disk, h.geo.bj_cont⟩))
    (fun ζ hζ => Recovers.trans (hrc hζ) (rec_map (N34_5Fin.Recovers.meas (hrc hζ)) measurable_fst))
    (fun ζ hζ => Recovers.trans (hrc hζ) (rec_map (N34_5Fin.Recovers.meas (hrc hζ)) measurable_snd))
    (rec_ac (rec_congr (Recovers.trans hf1 (E.read_Zs j)) (ae_of_all _ fun _ => rfl) hZs) hac)
    (measurable_snd.comp measurable_snd) hq.1 ((ae_smul hc _).2 ((E.at_ae j).mono fun g h => ?_)) ((ae_smul hc _).2 hR)
  · have h1 := N36_2Fin.given_smul key (Q univ)
    rw [smul_smul, ENNReal.mul_inv_cancel h0 (measure_ne_top _ _), one_smul] at h1
    convert h1 using 1
    funext g
    show (chn K p g).diskField _ _ ((srv K p z).field j g) = _
    rw [field_eq E.sector]
    rfl
  · refine N34_5Fin.mem_rcp ?_
    have h1 := (h.geo.marks.2.1.2.2 (tm K p z j g) (mem_univ _)).1
    rw [add_sub_add_right_eq_sub]
    exact h1

end Env

/-- **Step 5.** -/
theorem packStep : PackStep := by
  intro K p z h1 h2 _ h4 h5 h6 h7
  have E : Env K p z := ⟨h1, h2, h4, h5, h6⟩
  refine ⟨E.valid, fun j => ⟨E.proj j, ?_⟩⟩
  obtain ⟨M, m1, m2⟩ := h7 j
  exact E.given j m1 m2

end IGBlueprint.Lib.N46_3Fin
