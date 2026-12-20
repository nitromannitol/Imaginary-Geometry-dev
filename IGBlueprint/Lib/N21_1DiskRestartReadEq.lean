import IGBlueprint.Lib.N21_1DiskRestartCov
import IGBlueprint.Lib.N21_1DiskTerminalRead
import IGBlueprint.Lib.N21_1PairRest

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair
open IGBlueprint.Lib.N2_2Ito IGBlueprint.Lib.N2_2Avg

/-- A stopped noise shifted at a live cut is the stopped shifted noise. -/
theorem restart_stoppedNoise_eq {Ω : Type} (B : ℝ≥0 → Ω → ℝ) (τ : Ω → ℝ≥0∞)
    (T : Ω → ℝ≥0) (ω : Ω) (hT : (T ω:ℝ≥0∞)≤τ ω) (t : ℝ≥0) :
    stoppedProcess B τ (T ω+t) ω-stoppedProcess B τ (T ω) ω=
      stoppedProcess (fun u ω => B (T ω+u) ω-B (T ω) ω) (fun ω => τ ω-(T ω:ℝ≥0∞)) t ω := by
  unfold stoppedProcess
  have h1 : ((min (T ω:ℝ≥0∞) (τ ω)):WithTop ℝ≥0).untopA=T ω :=
    congrArg (fun v : ℝ≥0∞ => (v:WithTop ℝ≥0).untopA) (min_eq_left hT)
  have h2 : ((min ((T ω+t:ℝ≥0):ℝ≥0∞) (τ ω)):WithTop ℝ≥0).untopA =
      T ω+((min (t:ℝ≥0∞) (τ ω-(T ω:ℝ≥0∞))):WithTop ℝ≥0).untopA := by
    have hl : min ((T ω+t:ℝ≥0):ℝ≥0∞) (τ ω)=(T ω:ℝ≥0∞)+min (t:ℝ≥0∞) (τ ω-(T ω:ℝ≥0∞)) := by
      rw [add_min,ENNReal.coe_add,add_tsub_cancel_of_le hT]
    have hn : min (t:ℝ≥0∞) (τ ω-(T ω:ℝ≥0∞))≠⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _)
    rw [← ENNReal.coe_toNNReal hn] at hl
    have hr : ((min (t:ℝ≥0∞) (τ ω-(T ω:ℝ≥0∞))):WithTop ℝ≥0).untopA=(min (t:ℝ≥0∞) (τ ω-(T ω:ℝ≥0∞))).toNNReal := (toNNReal_eq_untopA hn).symm
    have he : min ((T ω+t:ℝ≥0):ℝ≥0∞) (τ ω)=((T ω+(min (t:ℝ≥0∞) (τ ω-(T ω:ℝ≥0∞))).toNNReal : ℝ≥0):ℝ≥0∞) := by rw [hl,ENNReal.coe_add]
    exact (congrArg (fun v : ℝ≥0∞ => (v:WithTop ℝ≥0).untopA) he).trans (congrArg (fun v : ℝ≥0 => T ω+v) hr.symm)
  exact congrArg₂ (·-·) (congrArg (fun v : ℝ≥0 => B v ω) h2) (congrArg (fun v : ℝ≥0 => B v ω) h1)

/-- The shifted stochastic sum of an actual pushed test has the exact
Borel continuation read. -/
theorem diskRestart_predSum_eq {Ω : Type} [MeasurableSpace Ω] {X : Ω → Radial} {B : ℝ≥0 → Ω → ℝ}
    {q b : ℝ} {a : CircleWord} (hq : 0<q) {T : Ω → ℝ≥0} {ω : Ω}
    (hc : Continuous (X ω).W ∧ ∀ i,Continuous ((X ω).V i))
    (hg : radialValidityEvent a.data.length (X ω)) (hs : (X ω).solves q (b/Real.sqrt q) a (B · ω))
    (hT : (T ω:ℝ≥0∞)<(X ω).life) (hgr : radialValidityEvent a.data.length ((X ω).rest (T ω)))
    {φ : DiskTest} {ψ : Ω → DiskTest}
    (hP : ∀ t : ℝ≥0,against ((X ω).poisson (T ω+t)) (ψ ω)=against (((X ω).rest (T ω)).poisson t) φ)
    (n : ℕ) :
    predSum (fun t ω => stoppedProcess B (Radial.life ∘ X) (T ω+t) ω-stoppedProcess B (Radial.life ∘ X) (T ω) ω)
      (fun ω u => diskIntegrand a.data.length X (ψ ω) ω ((T ω:ℝ)+u)) n ω=
      diskPredRead ((X ω).atCut a (T ω)) q b Radial.life φ n (encodeRadial ((X ω).rest (T ω))) := by
  let r := X ω
  let s := T ω
  let R := r.rest s
  let c := r.atCut a s
  let X' : Ω → Radial := fun w => (X w).rest (T w)
  let B' : ℝ≥0 → Ω → ℝ := fun t w => B (T w+t) w-B (T w) w
  have hsol : R.solves q (b/Real.sqrt q) c (B' · ω) := radial_rest_solves hs hT.le
  have hc' : Continuous R.W ∧ ∀ i,Continuous (R.V i) :=
    ⟨hc.1.comp (continuous_const.add continuous_id),fun i => (hc.2 i).comp (continuous_const.add continuous_id)⟩
  have hN : c.data.length=a.data.length := cutWord_length r a s
  have hG' : radialValidityEvent c.data.length (X' ω) := by simpa only [hN,X'] using hgr
  have he := radial_predictableSum_eq (X := X') (B := B') (G := univ) (mem_univ ω) hc'.1 hG' hq hsol (Radial.life ∘ X') le_rfl φ n
  have hn : WholeField.noiseOn B' univ=B' := by funext t w; simp [WholeField.noiseOn]
  rw [hn] at he
  rw [diskPredRead_encode c q b Radial.life φ n hc']
  change _=predictableSum (fun w t => against ((X' w).poisson t) φ) (fun t w => (X' w).innovation c q b t) (Radial.life ∘ X') n ω
  rw [he]
  simp only [predSum,elemSum,coef]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hnoise (t : ℝ≥0) : stoppedProcess B (Radial.life ∘ X) (T ω+t) ω-stoppedProcess B (Radial.life ∘ X) (T ω) ω=
      stoppedProcess B' (Radial.life ∘ X') t ω := restart_stoppedNoise_eq B (Radial.life ∘ X) T ω hT.le t
  rw [hnoise (gridT n (i+1)),hnoise (gridT n i)]
  congr 1
  unfold avgB
  congr 1
  apply intervalIntegral.integral_congr_ae
  exact ae_of_all _ fun u hu => by
    rw [uIoc_of_le (grid_mono n (Nat.sub_le i 1))] at hu
    have hu' : 0<u := (grid_nonneg _ _).trans_lt hu.1
    rw [hN]
    exact diskIntegrand_rest_eq hc.1 hg hT hgr hP hu'

end IGBlueprint.Lib.N21_1Pair
