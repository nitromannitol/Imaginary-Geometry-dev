import IGBlueprint.Lib.N21_1PartsRead
import IGBlueprint.Lib.N21_1DiskIto
import IGBlueprint.Lib.N21_1PairRest
import IGBlueprint.Lib.N4_6FieldRandom

/-!
# Node 21.1, Fact 6: the sums of the restarted path, read from the record and the rest

* `cutTest`: the Poisson factor after the cut, tested in the old disk, as a Borel function of the
  record and of the driver of the rest.
* `cutSum`: the predictable sums of the restarted path, jointly Borel in the record and the rest.
* `cutSum_eq_radSum`: for a test pushed from the active component they are the sums of the new word.
* `cutSum_eq_predSum`: along a path they are the sums of the restarted noise and integrand.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1RestartMean

open InteractingSLE.Sec2.Assembly (PCode enc)
open IGBlueprint.Lib.N2_2Ito IGBlueprint.Lib.N2_2Avg
open IGBlueprint.Lib.N21_1Pair IGBlueprint.Lib.N21_1Parts
open IGBlueprint.Lib.RMk (Rec)
open IGBlueprint.Lib.RadSew (contW radialDomain_subset_D)
open IGBlueprint.Lib.N2_3R (incl)
open SupercriticalConformalCovariance

/-! ## The active component of a record -/

/-- The driver of the record, decoded to a continuous path. -/
def recW (z : Rec) : Angle := decodeAngle (enc z.2.1.1)

theorem continuous_recW (z : Rec) : Continuous (recW z) := continuous_decodeAngle _

/-- The active component of the record. -/
def recDom (z : Rec) : Window :=
  ⟨radialDomain (recW z) z.1, RadGen.isOpen_radialDomain (contW (continuous_recW z) z.1)⟩

theorem recDom_le (z : Rec) : recDom z ≤ dWin := fun _ hw => by
  change _ ∈ points dWin
  rw [points_diskWin]
  exact radialDomain_subset_D hw

/-- The forward map of the record is conformal onto the disk window. -/
theorem recMap_conformal (z : Rec) :
    IsConformalBijection (radialMap (recW z) z.1) (recDom z) dWin := by
  rw [show (dWin : Set ℂ) = D from points_diskWin]
  exact radialMap_conformal (contW (continuous_recW z) z.1)

/-- Push of a test on the active component to the new disk. -/
def recPush (z : Rec) : Test (recDom z) →L[ℝ] DiskTest := confPushTest (recMap_conformal z)

/-! ## The Poisson factor after the cut -/

/-- The Poisson factor after the cut, at a point of the old disk. -/
def cutPoisson (p : Rec × (PCode × ℝ≥0)) (w : ℂ) : ℝ :=
  if w ∈ radialDomain (recW p.1) p.1.1 then
    diskPoissonRead (p.2.1, p.2.2, radialMap (recW p.1) p.1.1 w) else 0

/-- The Poisson factor after the cut, tested in the old disk. -/
def cutTest (ψ : DiskTest) (p : Rec × (PCode × ℝ≥0)) : ℝ := ∫ w, cutPoisson p w * ψ w

theorem measurable_recCode : Measurable fun z : Rec => enc z.2.1.1 :=
  IGBlueprint.Lib.OneStrong.measurable_enc.comp measurable_snd.fst.fst

theorem measurable_recInput : Measurable fun x : Rec × ℂ => ((enc x.1.2.1.1, x.1.1, x.2) : DiskFlowInput) :=
  (measurable_recCode.comp measurable_fst).prodMk (measurable_fst.fst.prodMk measurable_snd)

theorem measurableSet_recDom : MeasurableSet {x : Rec × ℂ | x.2 ∈ radialDomain (recW x.1) x.1.1} :=
  measurable_recInput measurableSet_diskSurvives

theorem measurable_cutPoisson :
    Measurable fun x : (Rec × (PCode × ℝ≥0)) × ℂ => cutPoisson x.1 x.2 := by
  have hz : Measurable fun x : (Rec × (PCode × ℝ≥0)) × ℂ => (x.1.1, x.2) :=
    measurable_fst.fst.prodMk measurable_snd
  have hg : Measurable fun x : (Rec × (PCode × ℝ≥0)) × ℂ =>
      diskMapRead (enc x.1.1.2.1.1, x.1.1.1, x.2) := measurable_diskMapRead.comp (measurable_recInput.comp hz)
  have hp : Measurable fun x : (Rec × (PCode × ℝ≥0)) × ℂ =>
      diskPoissonRead (x.1.2.1, x.1.2.2, diskMapRead (enc x.1.1.2.1.1, x.1.1.1, x.2)) :=
    measurable_diskPoissonRead.comp (measurable_fst.snd.fst.prodMk (measurable_fst.snd.snd.prodMk hg))
  have he : (fun x : (Rec × (PCode × ℝ≥0)) × ℂ => cutPoisson x.1 x.2) = fun x =>
      if x.2 ∈ radialDomain (recW x.1.1) x.1.1.1 then
        diskPoissonRead (x.1.2.1, x.1.2.2, diskMapRead (enc x.1.1.2.1.1, x.1.1.1, x.2)) else 0 := by
    funext x
    unfold cutPoisson
    split_ifs with h
    · rw [show diskMapRead (enc x.1.1.2.1.1, x.1.1.1, x.2) = radialMap (recW x.1.1) x.1.1.1 x.2 from ite_eq_left h]
    · rfl
  rw [he]
  exact Measurable.ite (hz measurableSet_recDom) hp measurable_const

theorem measurable_cutTest (ψ : DiskTest) : Measurable (cutTest ψ) := by
  have h : Measurable fun x : (Rec × (PCode × ℝ≥0)) × ℂ => cutPoisson x.1 x.2 * ψ x.2 :=
    measurable_cutPoisson.mul (ψ.continuous.measurable.comp measurable_snd)
  exact h.stronglyMeasurable.integral_prod_right'.measurable

/-- For a test supported in the active component the factor is the one of the new disk. -/
theorem cutTest_incl (z : Rec) (χ : Test (recDom z)) (c : PCode × ℝ≥0) :
    cutTest (incl (recDom z) dWin χ) (z, c) = diskTestPoissonRead (recPush z χ) c := by
  have hv (w : ℂ) : incl (recDom z) dWin χ w = χ w := by
    simp [incl, TestFunction.monoCLM_apply, recDom_le z]
  unfold cutTest diskTestPoissonRead recPush
  rw [ZBConformal.integral_mul_confPushTest (recMap_conformal z) χ fun y => diskPoissonRead (c.1, c.2, y)]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only [hv]
  by_cases hw : w ∈ radialDomain (recW z) z.1
  · rw [cutPoisson, ite_eq_left hw]
  · rw [show χ w = 0 from χ.zero_on_compl (show w ∉ (recDom z : Set ℂ) from hw), mul_zero, mul_zero]

/-! ## The sums -/

theorem measurable_predictableSum_family {Y : Type} [MeasurableSpace Y] {p : Y → ℝ≥0 → ℝ}
    {B : ℝ≥0 → Y → ℝ} {τ : Y → ℝ≥0∞} (hp : Measurable fun x : Y × ℝ≥0 => p x.1 x.2)
    (hB : Measurable fun x : Y × ℝ≥0 => B x.2 x.1) (hτ : Measurable τ) (n : ℕ) :
    Measurable (predictableSum p B τ n) := by
  let Δ (i : ℕ) := (i:ℝ)*((n:ℝ)+1)⁻¹
  have hV (i : ℕ) : Measurable fun y => B (min (τ y) (↑(Δ i).toNNReal:ℝ≥0∞)).toNNReal y :=
    hB.comp (measurable_id.prodMk (ENNReal.measurable_toNNReal.comp (hτ.min measurable_const)))
  have hK : Measurable fun x : Y × ℝ => p x.1 x.2.toNNReal :=
    hp.comp (measurable_fst.prodMk (continuous_real_toNNReal.measurable.comp measurable_snd))
  have hA (i : ℕ) : Measurable fun y => ∫ u in Δ (i-1)..Δ i, p y u.toNNReal := by
    have hle : Δ (i-1) ≤ Δ i := grid_mono n (Nat.sub_le i 1)
    have he : (fun y => ∫ u in Δ (i-1)..Δ i, p y u.toNNReal) =
        fun y => ∫ u, (univ ×ˢ Ioc (Δ (i-1)) (Δ i)).indicator (fun x : Y × ℝ => p x.1 x.2.toNNReal) (y,u) := by
      funext y
      rw [intervalIntegral.integral_of_le hle, ← integral_indicator measurableSet_Ioc]
      exact integral_congr_ae (ae_of_all _ fun u => by simp [Set.indicator_apply])
    rw [he]
    exact ((hK.indicator (MeasurableSet.univ.prod
      measurableSet_Ioc)).stronglyMeasurable.integral_prod_right').measurable
  change Measurable fun y => ∑ i ∈ Finset.range ((n+1)^2),
    (∫ u in Δ (i-1)..Δ i, p y u.toNNReal)/((n:ℝ)+1)⁻¹ *
      (B (min (τ y) (↑(Δ (i+1)).toNNReal:ℝ≥0∞)).toNNReal y - B (min (τ y) (↑(Δ i).toNNReal:ℝ≥0∞)).toNNReal y)
  exact Finset.measurable_sum _ fun i _ => ((hA i).div_const _).mul ((hV (i+1)).sub (hV i))

/-- The predictable sums of the restarted path up to its lifetime, for a test in the old disk. -/
def cutSum (q b : ℝ) (ψ : DiskTest) : ℕ → Rec × Radial → ℝ :=
  predictableSum (fun p t => cutTest ψ (p.1, (encodeRadial p.2).1, t))
    (fun t p => wordInnovation q b (p.1.2.2, (encodeRadial p.2, t))) (fun p => p.2.life)

theorem measurable_cutSum (q b : ℝ) (ψ : DiskTest) (n : ℕ) : Measurable (cutSum q b ψ n) := by
  have he : Measurable fun x : (Rec × Radial) × ℝ≥0 => encodeRadial x.1.2 :=
    measurable_encodeRadial.comp measurable_fst.snd
  refine measurable_predictableSum_family ?_ ?_ (IGBlueprint.Lib.OneUnique.measurable_life.comp measurable_snd) n
  · exact (measurable_cutTest ψ).comp (measurable_fst.fst.prodMk (he.fst.prodMk measurable_snd))
  · exact (measurable_wordInnovation q b).comp (measurable_fst.fst.snd.snd.prodMk (he.prodMk measurable_snd))

/-- For a test pushed from the active component, the sums are those of the new word. -/
theorem cutSum_eq_radSum (q b : ℝ) (z : Rec) (χ : Test (recDom z)) (n : ℕ) {r : Radial}
    (hr : r ∈ IGBlueprint.Lib.RadTransfer.Cont) :
    cutSum q b (incl (recDom z) dWin χ) n (z, r) =
      radSum q b z.2.2 Radial.life (recPush z χ) n r := by
  unfold cutSum radSum predictableSum wordInnovation
  dsimp only
  rw [decodeRadial_encode hr]
  have hp (t : ℝ≥0) : cutTest (incl (recDom z) dWin χ) (z, (encodeRadial r).1, t) =
      against (r.poisson t) (recPush z χ) :=
    (cutTest_incl z χ _).trans (diskTestPoissonRead_eq hr.1 t _)
  simp only [hp]

/-- A frozen predictable sum and a block-average sum agree when the noise agrees up to the stop
and the integrand agrees before the stop. -/
theorem predictableSum_eq_predSum_of_agree {Ω₁ Ω₂ : Type} {p : Ω₁ → ℝ≥0 → ℝ} {B₁ : ℝ≥0 → Ω₁ → ℝ}
    {τ₁ : Ω₁ → ℝ≥0∞} {B₂ : ℝ≥0 → Ω₂ → ℝ} {τ₂ : Ω₂ → ℝ≥0∞} {g : Ω₂ → ℝ → ℝ} {ω₁ : Ω₁} {ω₂ : Ω₂}
    (hτ : τ₁ ω₁ = τ₂ ω₂) (hB : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ τ₂ ω₂ → B₁ t ω₁ = B₂ t ω₂)
    (hg : ∀ u : ℝ, 0 < u → ENNReal.ofReal u < τ₂ ω₂ → p ω₁ u.toNNReal = g ω₂ u) (n : ℕ) :
    predictableSum p B₁ τ₁ n ω₁ = predSum (stoppedProcess B₂ τ₂) g n ω₂ := by
  rw [predictableSum_eq_predSum _ _ univ τ₁ n (mem_univ ω₁)]
  simp only [predSum, elemSum, coef]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hh (j : ℕ) : stoppedProcess (InteractingSLE.WholeField.noiseOn B₁ univ) τ₁ (gridT n j) ω₁ =
      stoppedProcess B₂ τ₂ (gridT n j) ω₂ := by
    simp only [stoppedProcess, InteractingSLE.WholeField.noiseOn, mem_univ, ite_true, hτ]
    have hne : min (gridT n j:ℝ≥0∞) (τ₂ ω₂) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _)
    have hle : ((min (gridT n j:ℝ≥0∞) (τ₂ ω₂)).toNNReal:ℝ≥0∞) ≤ τ₂ ω₂ := by
      rw [ENNReal.coe_toNNReal hne]
      exact min_le_right _ _
    have he := toNNReal_eq_untopA hne
    exact (congrArg (fun t : ℝ≥0 => B₁ t ω₁) he).symm.trans
      ((hB _ hle).trans (congrArg (fun t : ℝ≥0 => B₂ t ω₂) he))
  rw [hh, hh]
  by_cases hi : τ₂ ω₂ ≤ (gridT n i:ℝ≥0∞)
  · have hi' : τ₂ ω₂ ≤ (gridT n (i+1):ℝ≥0∞) := hi.trans (ENNReal.coe_le_coe.2 (gridT_mono n (Nat.le_succ i)))
    have he : min (gridT n (i+1):ℝ≥0∞) (τ₂ ω₂) = min (gridT n i:ℝ≥0∞) (τ₂ ω₂) :=
      (min_eq_right hi').trans (min_eq_right hi).symm
    have hzero : stoppedProcess B₂ τ₂ (gridT n (i+1)) ω₂ - stoppedProcess B₂ τ₂ (gridT n i) ω₂ = 0 :=
      sub_eq_zero.2 (congrArg (fun x : ℝ≥0∞ => B₂ ((x : WithTop ℝ≥0).untopA) ω₂) he)
    rw [hzero, mul_zero, mul_zero]
  · congr 1
    unfold avgB
    congr 1
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun u hu => ?_)
    rw [uIoc_of_le (grid_mono n (Nat.sub_le i 1))] at hu
    have hu' : ENNReal.ofReal u ≤ (gridT n i:ℝ≥0∞) := by
      rw [← ENNReal.ofReal_coe_nnreal, coe_gridT]
      exact ENNReal.ofReal_le_ofReal hu.2
    exact hg u ((grid_nonneg n (i-1)).trans_lt hu.1) (hu'.trans_lt (not_le.1 hi))

/-- Along a path the Poisson factor after the cut is the frozen one at the shifted time. -/
theorem cutTest_record {r : Radial} (hc : Continuous r.W) (a : CircleWord) (ψ : DiskTest) (s u : ℝ≥0) :
    cutTest ψ (r.record a s, enc (r.rest s).W, u) = against (r.poisson (s+u)) ψ := by
  have hpast : Continuous (r.past s).1 := hc.comp (continuous_const.min continuous_id)
  have hW : recW (r.record a s) = (r.past s).1 := decodeAngle_enc hpast
  have hE : EqOn (r.past s).1 r.W (Iic s) := fun v hv => congrArg r.W (min_eq_right hv)
  have hsol (w : ℂ) : DiskSol (recW (r.record a s)) s w = DiskSol r.W s w := by
    rw [hW]
    exact funext fun y => propext (diskSol_congr_driver hE)
  have hdom (w : ℂ) : w ∈ radialDomain (recW (r.record a s)) s ↔ w ∈ r.dom s := by
    change (∃ y, DiskSol (recW (r.record a s)) s w y) ↔ ∃ y, DiskSol r.W s w y
    rw [hsol]
  have hmap (w : ℂ) : radialMap (recW (r.record a s)) s w = r.g s w := by
    change (Classical.epsilon (DiskSol (recW (r.record a s)) s w)) s = (Classical.epsilon (DiskSol r.W s w)) s
    rw [hsol]
  have hcr : Continuous (r.rest s).W := hc.comp (continuous_const.add continuous_id)
  unfold cutTest against
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  change cutPoisson (r.record a s, enc (r.rest s).W, u) w * ψ w = r.poisson (s+u) w * ψ w
  congr 1
  unfold cutPoisson
  by_cases hw : w ∈ r.dom s
  · rw [ite_eq_left (show w ∈ radialDomain (recW (r.record a s)) (r.record a s).1 from (hdom w).2 hw),
      show radialMap (recW (r.record a s, enc (r.rest s).W, u).1) (r.record a s, enc (r.rest s).W, u).1.1 w = r.g s w from hmap w,
      radial_poisson_sew hw]
    exact diskPoissonRead_eq hcr u _
  · rw [ite_eq_right (show w ∉ radialDomain (recW (r.record a s)) (r.record a s).1 from fun h => hw ((hdom w).1 h)),
      radial_poisson_sew_zero hw]

/-- Along a path the sums are the block-average sums of the restarted noise and integrand. -/
theorem cutSum_eq_predSum {Ω : Type} {X : Ω → Radial} {q b : ℝ} (hq : 0 < q) {a : CircleWord}
    {B : ℝ≥0 → Ω → ℝ} {T : Ω → ℝ≥0} {ω : Ω} (hc : Continuous (X ω).W ∧ ∀ i, Continuous ((X ω).V i))
    (hg : radialValidityEvent a.data.length (X ω))
    (hs : (X ω).solves q (b/Real.sqrt q) a (fun t => B t ω)) (hT : (T ω : ℝ≥0∞) < (X ω).life)
    (ψ : DiskTest) (n : ℕ) :
    cutSum q b ψ n ((X ω).record a (T ω), (X ω).rest (T ω)) =
      predSum (stoppedProcess (fun s ω => B (T ω + s) ω - B (T ω) ω) (fun ω => (X ω).life - (T ω : ℝ≥0∞)))
        (fun ω u => if (T ω : ℝ≥0∞) < (X ω).life then
          diskIntegrand a.data.length X ψ ω (T ω + u) else 0) n ω := by
  have hcr : (X ω).rest (T ω) ∈ IGBlueprint.Lib.RadTransfer.Cont :=
    ⟨hc.1.comp (continuous_const.add continuous_id), fun i => (hc.2 i).comp (continuous_const.add continuous_id)⟩
  unfold cutSum
  refine predictableSum_eq_predSum_of_agree
    (ω₁ := ((X ω).record a (T ω), (X ω).rest (T ω))) (ω₂ := ω) rfl (fun t ht => ?_) (fun u hu hu' => ?_) n
  · unfold wordInnovation
    dsimp only
    rw [decodeRadial_encode hcr]
    exact radial_innovation_eq hq (radial_rest_solves hs hT.le) ht
  · have hsum : ENNReal.ofReal ((T ω : ℝ) + u) = (T ω : ℝ≥0∞) + ENNReal.ofReal u := by
      rw [ENNReal.ofReal_add (T ω).coe_nonneg hu.le, ENNReal.ofReal_coe_nnreal]
    have hlt : ENNReal.ofReal ((T ω : ℝ) + u) < (X ω).life := by
      rw [hsum, add_comm]
      exact lt_tsub_iff_right.1 hu'
    have ht : ((T ω : ℝ) + u).toNNReal = T ω + u.toNNReal := by
      rw [Real.toNNReal_add (T ω).coe_nonneg hu.le, Real.toNNReal_coe]
    rw [ite_eq_left hT, diskIntegrand_eq hc.1 hg hlt, ht]
    exact cutTest_record hc.1 a ψ (T ω) u.toNNReal

end IGBlueprint.Lib.N21_1RestartMean
