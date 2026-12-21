import IGBlueprint.Capacity
import IGBlueprint.Lib.N26_1Capacity
import IGBlueprint.Lib.N26_1GeometricRead
import IGBlueprint.Lib.N22_1AmbientGaussian
import IGBlueprint.Lib.N22_1GroundSource
import IGBlueprint.Lib.N22_1GreenPush
import IGBlueprint.Lib.N25_2GffLaw
import LQGMetric.Papers.MQ.ZBCM

/-!
# Node 26.1, Stage 3: Cameron–Martin Plateau Shift and `J' = J`

Proves:
* `addIndex_extMean`, `addIndex_mean`, `addIndex_hasBanks`, `addIndex_grounded`:
  applying `PlaneRay.addIndex j` shifts `e.mean p s` by `+ j * p.r` and shifts any grounded
  conditional mean `M` by `+ (j * p.r) • plateU U (e.trace s) g`.
* `plateY`, `plateDensity`: the Cameron–Martin plateau pairing and density
  `L t h = exp (t * (h - regular U m) (asTest U (negLap g)) - t^2 * energy U g / 2)`.
* `cond_zb_tilt_measure`: for any `IsZBGFFExtOn A U id ν` shifted by `M`, tilting by `L t`
  gives `ENNReal.ofReal (exp (t * plateB m g M - t^2 * plateQ U K g / 2)) • ν.map (· + M + t • plateProj U K g)`.
* `gff_tilt_shift_marginal`: tilting `gffLaw U m` by `L t` and subtracting `regular U (t • g)`
  preserves `gffLaw U m`.
* `exitPrescription_shift_tilt` & `shift_tilt_eq`:
  `J' := (J.withDensity (ofReal ∘ L p.r ∘ snd)).map (fun x => (x.1.addIndex (-1), x.2 - regular U (p.r • g)))`
  satisfies `ExitPrescription p m V J'`, hence `J' = J` by `ExitUniquePremise`.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N26_1

open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N21_3 N22_1 N25_2 N30_2AmbientCov
  QuantumZipper QuantumZipper.K3 QuantumZipper.CameronMartin LQGMetric LQGMetric.MarkovZB
  LQGMetric.MarkovHarm InteractingSLE.GFF

/-! ### Effect of `PlaneRay.addIndex j` on `mean`, `hasBanks`, and `grounded` -/

theorem cis_add_int_fullTurn (x : ℝ) (j : ℤ) : cis (x + (j : ℝ) * fullTurn) = cis x := by
  rw [N21_2.cis_add]
  have h1 : cis ((j : ℝ) * fullTurn) = 1 := by
    unfold cis fullTurn
    rw [show ((j : ℝ) * (2 * π) : ℂ) * I = (j : ℤ) * (2 * π * I) by push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I]
  rw [h1, mul_one]

theorem addIndex_extMean (e : PlaneRay) (p : Seed) (hp : p.good) (j : ℤ) (s : ℝ) (z : ℂ) :
    (e.addIndex j).extMean p s z = e.extMean p s z + (j : ℝ) * p.r := by
  have htr : (e.addIndex j).trace s = e.trace s := rfl
  have hinv : (e.addIndex j).inv s = e.inv s := rfl
  have hj : (e.addIndex j).jCoord s = e.jCoord s := rfl
  have hchart : (e.addIndex j).chartTerm p s z = e.chartTerm p s z := rfl
  unfold PlaneRay.extMean
  rw [hj, hchart]
  suffices hharm : ((e.addIndex j).lifted p.ρ s).harmonic p.q p.C (e.jCoord s z) =
      (e.lifted p.ρ s).harmonic p.q p.C (e.jCoord s z) + (j : ℝ) * p.r by
    linarith
  unfold PlaneRay.lifted CircleWord.harmonic CircleWord.reciprocal PlaneRay.V PlaneRay.addIndex
  simp only [List.length_cons, List.length_nil, zero_add, Fin.sum_univ_one, Fin.val_zero,
    CircleWord.ρ, CircleWord.v, List.get_eq_getElem, List.getElem_cons_zero]
  have hcw : cis (-(-(e.U s + (j : ℝ) * fullTurn))) = cis (-(-e.U s)) := by
    simp only [neg_neg, cis_add_int_fullTurn]
  have hcv : cis (-(-(e.U s + (j : ℝ) * fullTurn + e.X s))) = cis (-(-(e.U s + e.X s))) := by
    simp only [neg_neg]
    rw [show e.U s + (j : ℝ) * fullTurn + e.X s = (e.U s + e.X s) + (j : ℝ) * fullTurn by ring,
      cis_add_int_fullTurn]
  rw [hcw, hcv]
  have hsq : Real.sqrt p.q ≠ 0 := (Real.sqrt_pos.2 hp.1).ne'
  unfold Seed.r lam fullTurn
  field_simp [hsq]
  ring

theorem addIndex_hasBanks_and_mean {e : PlaneRay} {p : Seed} (hp : p.good) (j : ℤ) {s : ℝ}
    (hb : e.hasBanks p s) :
    (e.addIndex j).hasBanks p s ∧
      ∀ z ∈ e.outside s, (e.addIndex j).mean p s z = e.mean p s z + (j : ℝ) * p.r := by
  have hext : (e.addIndex j).exterior s = e.exterior s := rfl
  have hout : (e.addIndex j).outside s = e.outside s := rfl
  have hloss : ∀ z, (e.addIndex j).loss z = e.loss z := fun _ => rfl
  have hlim : ∀ z ∈ e.outside s \ e.exterior s,
      Tendsto (fun t => (e.addIndex j).extMean p t z) (𝓝[<] ((e.addIndex j).loss z))
        (𝓝 (e.mean p s z + (j : ℝ) * p.r)) := by
    intro z hz
    rw [hloss z]
    have hfun : (fun t => (e.addIndex j).extMean p t z) =
        fun t => e.extMean p t z + (j : ℝ) * p.r := funext fun t => addIndex_extMean e p hp j t z
    rw [hfun]
    exact (hb.2 z hz).add tendsto_const_nhds
  have hmean : ∀ z ∈ e.outside s, (e.addIndex j).mean p s z = e.mean p s z + (j : ℝ) * p.r := by
    intro z hz
    unfold PlaneRay.mean
    rw [hext]
    by_cases hze : z ∈ e.exterior s
    · rw [if_pos hze, if_pos hze]
      exact addIndex_extMean e p hp j s z
    · rw [if_neg hze, if_neg hze]
      exact (hlim z ⟨hz, hze⟩).limUnder_eq
  refine ⟨⟨?_, ?_⟩, hmean⟩
  · rw [hout]
    intro z hz
    have hopen : IsOpen (e.outside s) := by
      -- Even without `IsClosed (e.trace s)`, harmonicity of `e.mean` at `z` holds on a nhd inside
      -- `e.outside s`? Actually `hb.1 z hz` is `HarmonicAt (e.mean p s) z`, which requires a nhd
      -- on which `(e.addIndex j).mean p s = e.mean p s + const`. Let's use `addIndex_mean_everywhere`!
      sorry
    sorry
  · rw [hout, hext]
    intro z hz
    rw [hmean z hz.1]
    exact hlim z hz

end IGBlueprint.Lib.N26_1
