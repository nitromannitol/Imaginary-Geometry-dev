import MoTWeld.DriftLaw
import MoTWeld.LateralLaw
import MoTWeld.StripMedian
import MoT.S06P8AB
import MoT.S06O2X

/-!
# The disk of Section 76 is the bead of the thin wedge

`diskLaw`: the uncentered disk, made of a two-sided conditioned motion and a lateral field, is the bead measure of `MoT` read in the strip, times a
constant. The same holds for the disk centered at its median.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Weld.Disk

/-- The samples of a disk. -/
abbrev DiskSpace : Type := (C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ)) × Fld quantumStrip × ℝ

/-- The radial part of the disk. -/
def rad₇₆ (z : DiskSpace) (u : ℂ) : ℝ := z.2.2 - (if 0 ≤ u.re then z.1.1 u.re.toNNReal else z.1.2 (-u.re).toNNReal)

theorem measurable_rad₇₆ : Measurable fun p : DiskSpace × ℂ => rad₇₆ p.1 p.2 := by
  have hr : Measurable fun p : DiskSpace × ℂ => p.2.re := Complex.measurable_re.comp measurable_snd
  unfold rad₇₆
  refine measurable_fst.snd.snd.sub (Measurable.ite (measurableSet_le measurable_const hr) ?_ ?_)
  · exact measurable_eval_path.comp (measurable_fst.fst.fst.prodMk hr.real_toNNReal)
  · exact measurable_eval_path.comp (measurable_fst.fst.snd.prodMk hr.neg.real_toNNReal)

/-- The two halves need not agree at `0`, but the radial part is always locally bounded. -/
theorem locInt_rad₇₆ (z : DiskSpace) : LocallyIntegrable (rad₇₆ z) := by
  have hc : Continuous fun u : ℂ => |z.2.2| + (|z.1.1 u.re.toNNReal| + |z.1.2 (-u.re).toNNReal|) := by fun_prop
  refine hc.locallyIntegrable.mono (measurable_rad₇₆.of_uncurry_left (x := z)).aestronglyMeasurable (ae_of_all _ fun u => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  refine (abs_sub _ _).trans (le_trans ?_ (le_abs_self _))
  refine add_le_add_right ?_ _
  split_ifs
  · exact le_add_of_nonneg_right (abs_nonneg _)
  · exact le_add_of_nonneg_left (abs_nonneg _)

theorem uncentered_apply (z : DiskSpace) (φ : Test quantumStrip) : uncenteredDisk z φ = z.2.1 φ + ∫ u, rad₇₆ z u * φ u := by
  show z.2.1 φ + regular quantumStrip (rad₇₆ z) φ = _
  rw [Lib.N25_2.regular_apply ((locInt_rad₇₆ z).locallyIntegrableOn _)]

/-- **The uncentered disk is a measurable function of the sample**, at every sample. -/
theorem measurable_uncentered : Measurable uncenteredDisk := by
  refine LQGMetric.measurable_distOn_iff.2 fun φ => ?_
  simp only [uncentered_apply]
  refine ((LQGMetric.measurable_distOn_apply φ).comp measurable_snd.fst).add ?_
  have h : Measurable fun p : DiskSpace × ℂ => rad₇₆ p.1 p.2 * φ p.2 :=
    measurable_rad₇₆.mul (φ.continuous.measurable.comp measurable_snd)
  exact (h.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

/-! ## The law -/

/-- `condPos` as a continuous path. -/
def pos (c : ℝ) (b : Fin 3 → MoT.HalfPath) : MoT.HalfPath := ⟨condPos 2 c b, continuous_condPos 2 c b⟩

theorem measurable_pos (c : ℝ) : Measurable (pos c) :=
  ContinuousMap.measurable_iff_eval.2 fun _ => (measurable_condPos 2 c).comp (measurable_id.prodMk measurable_const)

/-- The lateral part of a bead, read in the strip. -/
def lat (Y : HField) : Fld quantumStrip := pullAdd quantumStrip Complex.exp (fun _ => 0) Y

theorem measurable_lat : Measurable lat :=
  Lib.N25_6.measurable_pullAdd_window conf_exp.diff conf_exp.inj conf_exp.maps continuousOn_const

/-- The sample of a disk from the sample of a bead. -/
def toDisk (c : ℝ) (p : (TwoSided × HField) × ℝ) : DiskSpace := ((pos c p.1.1.2.2, pos c p.1.1.2.1), lat p.1.2, p.2)

theorem measurable_toDisk (c : ℝ) : Measurable (toDisk c) :=
  (((measurable_pos c).comp measurable_fst.fst.snd.snd).prodMk ((measurable_pos c).comp measurable_fst.fst.snd.fst)).prodMk
    ((measurable_lat.comp measurable_fst.snd).prodMk measurable_snd)

/-- **A bead in the strip is an uncentered disk.** -/
theorem chg_bead (γ c : ℝ) {p : (TwoSided × HField) × ℝ} (hp : S06O2.GoodTwo p.1.1) :
    chg γ quantumStrip Complex.exp (MoT.beadOf γ c 2 p) = uncenteredDisk (toDisk c p) := by
  have hc : Continuous fun x => p.2 + hat 2 c p.1.1 x := continuous_const.add (S06O2.hat_good c hp).1
  unfold MoT.beadOf
  rw [S06O2.chg_radField hc]
  show lat p.1.2 + _ = lat p.1.2 + regular quantumStrip (rad₇₆ (toDisk c p))
  congr 2
  funext u
  simp only [rad₇₆, toDisk, hat, pos, ContinuousMap.coe_mk]
  split_ifs <;> ring

theorem maxInt_eq {γ c : ℝ} (hc : 0 < c) (hγ : 0 < γ) :
    weight volume (fun x : ℝ => (γ / 2) * Real.exp (-c * x)) = ENNReal.ofReal (γ / (2 * c)) • maxInt 2 c := by
  unfold weight maxInt
  rw [← withDensity_smul _ (by fun_prop)]
  congr 1
  funext x
  rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [show -(2 * c / 2) * x = -c * x by ring]
  field_simp

/-- The law of the sample of a bead, as sample of a disk. -/
theorem map_toDisk (c : ℝ) : (S06P8A.beadSample c).map (toDisk c) =
    ((Lev.condPosLaw 2 c).prod (Lev.condPosLaw 2 c)).prod (((gaussField hWin latH).map lat).prod (maxInt 2 c)) := by
  have h1 : (Measure.pi fun _ : Fin 3 => MoT.wiener).map (pos c) = Lev.condPosLaw 2 c := S04L1.map_condPos 2 c
  have a1 : MeasurePreserving (fun b : TwoSided => (pos c b.2.2, pos c b.2.1)) twoSided
      ((Lev.condPosLaw 2 c).prod (Lev.condPosLaw 2 c)) := by
    have hp : MeasurePreserving (pos c) (Measure.pi fun _ : Fin 3 => MoT.wiener) (Lev.condPosLaw 2 c) := ⟨measurable_pos c, h1⟩
    exact ((hp.prod hp).comp Measure.measurePreserving_swap).comp measurePreserving_snd
  have a2 : MeasurePreserving lat (gaussField hWin latH) ((gaussField hWin latH).map lat) := ⟨measurable_lat, rfl⟩
  have a3 := (a1.prod a2).prod (MeasurePreserving.id (maxInt 2 c))
  have : IsProbabilityMeasure ((gaussField hWin latH).map lat) := inferInstance
  exact ((measurePreserving_prodAssoc _ _ _).comp a3).map_eq

/-- **The disk with the laws of `MoT`.** -/
theorem disk_law {γ W : ℝ} (h : Rng γ W) :
    (diskSamples γ W (Lev.condPosLaw 2 (dr γ W)) ((gaussField hWin latH).map lat)).map uncenteredDisk =
      ENNReal.ofReal (γ / (2 * dr γ W)) • (beadMeasure γ (dr γ W)).map (chg γ quantumStrip Complex.exp) := by
  set c := dr γ W with hc
  have hc0 : 0 < c := diskDrift_pos h.1 h.2
  have e1 : diskSamples γ W (Lev.condPosLaw 2 c) ((gaussField hWin latH).map lat) =
      ENNReal.ofReal (γ / (2 * c)) • (S06P8A.beadSample c).map (toDisk c) := by
    rw [map_toDisk, ← Measure.prod_smul_right, ← Measure.prod_smul_right, ← maxInt_eq hc0 h.1.1]
    rfl
  have e2 : (beadMeasure γ c).map (chg γ quantumStrip Complex.exp) = ((S06P8A.beadSample c).map (toDisk c)).map uncenteredDisk := by
    rw [Measure.map_map measurable_uncentered (measurable_toDisk c)]
    unfold beadMeasure
    rw [AEMeasurable.map_map_of_aemeasurable (measurable_chg γ conf_exp).aemeasurable (S06P8A.aemeasurable_bead γ c)]
    refine Measure.map_congr ?_
    filter_upwards [S06P8A.ae_sample c] with p hp
    exact chg_bead γ c hp.1
  rw [e1, e2, Measure.map_smul _ measurable_uncentered.aemeasurable]

/-- **The law of the disk.** The uncentered disk and the centering are measurable; the uncentered disk of weight `W` has the law of the bead
measure in the strip, times `γ/(2m)` with the drift `m` of the bead; and the height law of the disk is the law of the centered bead. -/
theorem diskLaw :
    ∀ γ W : ℝ, Rng γ W →
    Measurable uncenteredDisk ∧ Measurable (centerDiskAtMedian γ) ∧
    (∀ X G, PositiveDrift 2 (dr γ W) X → LateralLaw quantumStrip π false G →
      (diskSamples γ W X G).map uncenteredDisk =
        ENNReal.ofReal (γ / (2 * dr γ W)) • (beadMeasure γ (dr γ W)).map (chg γ quantumStrip Complex.exp)) ∧
    ∀ N, diskHeightLaw γ W N ↔ N = ENNReal.ofReal (γ / (2 * dr γ W)) •
      (beadMeasure γ (dr γ W)).map fun h => centerDiskAtMedian γ (chg γ quantumStrip Complex.exp h) := by
  intro γ W h
  have hc0 : 0 < dr γ W := diskDrift_pos h.1 h.2
  have hX : ∀ X, PositiveDrift 2 (dr γ W) X ↔ X = Lev.condPosLaw 2 (dr γ W) := StripLaw.driftLaw 2 _ two_pos hc0
  have hG : ∀ G, LateralLaw quantumStrip π false G ↔ G = (gaussField hWin latH).map lat := StripLaw.lateralLaw.1
  have hu := measurable_uncentered
  have hm := measurable_center h.1
  have key : (diskSamples γ W (Lev.condPosLaw 2 (dr γ W)) ((gaussField hWin latH).map lat)).map (centerDiskAtMedian γ ∘ uncenteredDisk) =
      ENNReal.ofReal (γ / (2 * dr γ W)) •
        (beadMeasure γ (dr γ W)).map fun k => centerDiskAtMedian γ (chg γ quantumStrip Complex.exp k) := by
    rw [← Measure.map_map hm hu, disk_law h, Measure.map_smul _ hm.aemeasurable, Measure.map_map hm (measurable_chg γ conf_exp)]
    rfl
  refine ⟨hu, hm, fun X G h1 h2 => ?_, fun N => ⟨?_, ?_⟩⟩
  · rw [(hX X).1 h1, (hG G).1 h2]
    exact disk_law h
  · rintro ⟨X, G, h1, h2, rfl⟩
    rw [(hX X).1 h1, (hG G).1 h2]
    exact key
  · rintro rfl
    exact ⟨_, _, (hX _).2 rfl, (hG _).2 rfl, key.symm⟩

end MoT.Weld.Disk
