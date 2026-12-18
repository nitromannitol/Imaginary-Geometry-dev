import IGBlueprint.Lib.N21_1PairBesselSample
import InteractingSLE.Stochastic.Bessel.Existence

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal Real ENNReal

namespace IGBlueprint.Lib.N21_1Pair

open InteractingSLE.Bessel RadTransfer QuantumZipper.RS

/-- Absorb the Bessel initial value into its driving path. This identity is
valid already for each regularized solution. -/
theorem regSol_start_shift {c ε x t : ℝ} {w : ℝ → ℝ}
    (hw : Continuous w) (hc : 0 ≤ c) (hε : 0 < ε) (ht : 0 ≤ t) :
    regSol c ε x w t = regSol c ε 0 (fun u => w u+x) t := by
  let V (u : ℝ) := regUnc c ε x w u - x
  have hV₀ : V 0 = 0 := by dsimp [V]; rw [regUnc_zero hw hc hε]; ring
  have hV (u : ℝ) (hu : u ∈ Icc 0 t) :
      HasDerivWithinAt V (regDrift c ε (V u + (w u+x))) (Icc 0 t) u := by
    have hh := (regUnc_hasDerivWithinAt hw hc hε ht x u hu).sub_const x
    rw [show V u + (w u+x) = regSol c ε x w u by dsimp [V,regSol]; ring]
    exact hh
  have he := regUnc_eq_of_sol (hw.add continuous_const) hc hε hV₀ hV t ⟨ht,le_rfl⟩
  unfold regSol
  have he' : regUnc c ε 0 (fun u => w u+x) t = V t := he
  rw [he']
  dsimp [V]
  ring

def besselSampleNoise (t : ℝ≥0) (p : ℝ × CPath) : ℝ := canonBM0 t p.2 + p.1

theorem measurable_besselSampleNoise (t : ℝ≥0) : Measurable (besselSampleNoise t) :=
  ((measurable_canonBM0 t).comp measurable_snd).add measurable_fst

theorem continuous_besselSampleNoise (p : ℝ × CPath) : Continuous (besselSampleNoise · p) :=
  (continuous_canonBM0 p.2).add continuous_const

def besselSampleApprox (c : ℝ) (n : ℕ) := regProc c (besselEps c n) 0 besselSampleNoise

def besselSampleLimit (c : ℝ) := besselProc c 0 besselSampleNoise

theorem besselSampleApprox_eq {c : ℝ} (hc : 0 < c) (n : ℕ) (p : ℝ × CPath) (t : ℝ≥0) :
    besselSampleApprox c n t p = seqSol c p.1 (besselEps c) (realPath canonBM0 p.2) n t := by
  unfold besselSampleApprox regProc seqSol
  change regSol c (besselEps c n) 0 (fun u => realPath canonBM0 p.2 u+p.1) t = _
  exact (regSol_start_shift (continuous_realPath continuous_canonBM0 p.2) hc.le (besselEps_pos c n) t.2).symm

theorem besselSampleLimit_eq {c : ℝ} (hc : 0 < c) (p : ℝ × CPath) (t : ℝ≥0) :
    besselSampleLimit c t p = limSol c p.1 (besselEps c) (realPath canonBM0 p.2) t := by
  change (⨆ n, besselSampleApprox c n t p) = _
  unfold limSol
  simp only [besselSampleApprox_eq hc]

theorem measurable_besselSampleApprox {c : ℝ} (hc : 0 < c) (n : ℕ) (t : ℝ≥0) :
    Measurable (besselSampleApprox c n t) :=
  regProc_measurable' measurable_besselSampleNoise continuous_besselSampleNoise hc.le (besselEps_pos c n) t

theorem measurable_besselSampleLimit {c : ℝ} (hc : 0 < c) (t : ℝ≥0) :
    Measurable (besselSampleLimit c t) :=
  (besselProc_measurable (natFilt measurable_besselSampleNoise) (natFilt_adapted measurable_besselSampleNoise)
    continuous_besselSampleNoise hc t).mono ((natFilt measurable_besselSampleNoise).le t) le_rfl

/-- The countable measurable conditions used in the Bessel convergence proof
for a jointly varying initial gap and continuous Brownian sample. -/
def canonicalBesselEvent (c : ℝ) : Set (ℝ × CPath) :=
  {p | (∀ N : ℕ, BddAbove (range (fun n => besselSampleApprox c n N p))) ∧
    ∀ N : ℕ, besselSampleLimit c N p - p.1 - canonBM0 N p.2 =
      ∫ s in (0 : ℝ)..(N : ℝ), regDrift c 0 (besselSampleLimit c s.toNNReal p)}

theorem measurableSet_canonicalBesselEvent {c : ℝ} (hc : 0 < c) :
    MeasurableSet (canonicalBesselEvent c) := by
  let E (N : ℕ) := {p : ℝ × CPath | BddAbove (range (fun n => besselSampleApprox c n N p))}
  let D (N : ℕ) := {p : ℝ × CPath | besselSampleLimit c N p - p.1 - canonBM0 N p.2 =
      ∫ s in (0 : ℝ)..(N : ℝ), regDrift c 0 (besselSampleLimit c s.toNNReal p)}
  have he : canonicalBesselEvent c = (⋂ N, E N) ∩ ⋂ N, D N := by ext p; simp [canonicalBesselEvent,E,D]
  rw [he]
  refine (MeasurableSet.iInter fun N => ?_).inter (MeasurableSet.iInter fun N => ?_)
  · have hE : E N = ⋃ k : ℕ, ⋂ n, {p | besselSampleApprox c n N p ≤ (k : ℝ)} := by
      ext p
      constructor
      · intro hp
        obtain ⟨b,hb⟩ := hp
        obtain ⟨k,hk⟩ := exists_nat_ge b
        exact mem_iUnion.2 ⟨k,mem_iInter.2 fun n => (hb (mem_range_self n)).trans hk⟩
      · intro hp
        obtain ⟨k,hk⟩ := mem_iUnion.1 hp
        exact ⟨k,fun z ⟨n,hn⟩ => hn ▸ mem_iInter.1 hk n⟩
    rw [hE]
    exact MeasurableSet.iUnion fun k => MeasurableSet.iInter fun n =>
      measurableSet_le (measurable_besselSampleApprox hc n _) measurable_const
  · have hL : Measurable (Function.uncurry fun t : ℝ => besselSampleLimit c t.toNNReal) := by
      change Measurable (fun z : ℝ × (ℝ × CPath) => ⨆ n, besselSampleApprox c n z.1.toNNReal z.2)
      apply Measurable.iSup
      intro n
      exact measurable_uncurry_of_continuous_of_measurable
        (fun p => (continuous_regProc continuous_besselSampleNoise hc.le (besselEps_pos c n) p).comp continuous_real_toNNReal)
        (fun s => measurable_besselSampleApprox hc n s.toNNReal)
    have hg : Measurable (regDrift c 0) := measurable_const.div (measurable_id.max measurable_const)
    have hI := (hg.comp hL).stronglyMeasurable.integral_prod_left' (μ := volume.restrict (Ioc 0 (N : ℝ)))
    have hD : Measurable (fun p : ℝ × CPath => ∫ s in (0 : ℝ)..(N : ℝ), regDrift c 0 (besselSampleLimit c s.toNNReal p)) := by
      simp_rw [intervalIntegral.integral_of_le (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
      exact hI.measurable
    exact measurableSet_eq_fun
      (((measurable_besselSampleLimit hc N).sub measurable_fst).sub ((measurable_canonBM0 N).comp measurable_snd)) hD

theorem besselPath_of_canonicalBesselEvent {c : ℝ} (hc : 0 < c) {p : ℝ × CPath}
    (hp : p ∈ canonicalBesselEvent c) :
    IsBesselPath c p.1 (fun t => canonBM0 t p.2) (fun t => besselSampleLimit c t p) := by
  have hb := hp.1
  have hd := hp.2
  simp_rw [besselSampleApprox_eq hc] at hb
  simp_rw [besselSampleLimit_eq hc] at hd ⊢
  have he (N : ℕ) : realPath canonBM0 p.2 (↑(N : ℝ≥0)) = canonBM0 N p.2 := by simp [realPath]
  simp only [← he] at hd
  have hh := isBesselPath_limSol (continuous_realPath continuous_canonBM0 p.2) hc
    (besselEps_pos c) (besselEps_anti c) (tendsto_besselEps c) hb hd
  simpa only [realPath,Real.toNNReal_coe] using hh

theorem ae_canonicalBesselEvent {c x : ℝ} (hc : 0 < c) (hx : 0 ≤ x)
    {W : Measure CPath} (hB : IsBrownianReal canonBM0 W) :
    ∀ᵐ b ∂W, (x,b) ∈ canonicalBesselEvent c := by
  have hb := ae_all_iff.2 fun N : ℕ => ae_bddAbove hB.toIsPreBrownianReal
    continuous_canonBM0 measurable_canonBM0 hc hx (N : ℝ≥0)
  have hd := ae_all_iff.2 fun N : ℕ => ae_defect_eq_zero hB.toIsPreBrownianReal
    continuous_canonBM0 measurable_canonBM0 hc hx (N : ℝ≥0)
  filter_upwards [hb,hd] with b hb' hd'
  refine ⟨?_,?_⟩
  · intro N
    simpa only [besselSampleApprox_eq hc] using hb' N
  · intro N
    have he : ((N : ℝ).toNNReal) = (N : ℝ≥0) := Real.toNNReal_natCast N
    simpa only [besselSampleLimit_eq hc,realPath,Real.toNNReal_coe,NNReal.coe_natCast,he] using hd' N

end IGBlueprint.Lib.N21_1Pair
