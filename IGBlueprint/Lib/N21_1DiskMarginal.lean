import IGBlueprint.Lib.N21_1DiskKilled
import IGBlueprint.Lib.N21_1PairRecordCode

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open LQGMetric InteractingSLE.GFF

/-- The finite word is read using its actual list length. Outside the
list its mark and weight reads are both zero. -/
def wordV (a : CircleWord) (i : ℕ) : ℝ := (a.data[i]?).elim 0 Prod.fst
def wordRho (a : CircleWord) (i : ℕ) : ℝ := (a.data[i]?).elim 0 (fun x => x.2.1)

theorem measurable_wordV (i : ℕ) : Measurable fun a => wordV a i :=
  (IGBlueprint.Lib.RMk.measurable_elim measurable_fst 0).comp (IGBlueprint.Lib.RMk.measurable_getElem i)

theorem measurable_wordRho (i : ℕ) : Measurable fun a => wordRho a i :=
  (IGBlueprint.Lib.RMk.measurable_elim measurable_snd.fst 0).comp (IGBlueprint.Lib.RMk.measurable_getElem i)

/-- A measurable weighted sum over all labels of a random finite
word. The zero-padded partial sums are eventually exactly the finite sum. -/
theorem measurable_wordSum {X : Type} [MeasurableSpace X] {a : X → CircleWord} (ha : Measurable a)
    {f : X → ℝ → ℝ} (hf : ∀ n : ℕ,Measurable (fun x => f x (wordV (a x) n))) :
    Measurable fun x => ∑ i : (a x).Idx,(a x).ρ i*f x ((a x).v i) := by
  let S (N : ℕ) (x : X) := ∑ i∈Finset.range N, wordRho (a x) i*f x (wordV (a x) i)
  have hS (N : ℕ) : Measurable (S N) := Finset.measurable_sum _ fun i _ =>
    ((measurable_wordRho i).comp ha).mul (hf i)
  apply measurable_of_tendsto_metrizable hS
  rw [tendsto_pi_nhds]
  intro x
  have he : ∀ᶠ N in atTop,S N x=∑ i : (a x).Idx,(a x).ρ i*f x ((a x).v i) := by
    filter_upwards [eventually_ge_atTop (a x).data.length] with N hN
    have hs : S N x = S (a x).data.length x := by
      symm
      apply Finset.sum_subset (Finset.range_mono hN)
      intro i _ hi
      have hge : (a x).data.length ≤ i := by simpa only [Finset.mem_range,not_lt] using hi
      simp [wordRho,List.getElem?_eq_none hge]
    rw [hs]
    change (∑ i∈Finset.range (a x).data.length,wordRho (a x) i*f x (wordV (a x) i))= _
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i _
    simp [wordV,wordRho,CircleWord.v,CircleWord.ρ,i.isLt,List.getElem?_eq_getElem]
  exact tendsto_const_nhds.congr' (he.mono fun _ h => h.symm)

/-- The initial harmonic profile is jointly measurable in the complete
finite labelled word and disk evaluation point. -/
theorem measurable_wordHarmonic (q C : ℝ) : Measurable (fun p : CircleWord × ℂ => p.1.harmonic q C p.2) := by
  have hw := IGBlueprint.Lib.RMk.measurable_cw.comp (measurable_fst : Measurable (Prod.fst : CircleWord × ℂ → CircleWord))
  have hc (g : CircleWord × ℂ → ℝ) (hg : Measurable g) :
      Measurable fun p : CircleWord × ℂ => (1-p.2*cis (-g p)).arg := by
    exact Complex.measurable_arg.comp (measurable_const.sub (measurable_snd.mul
      (Complex.continuous_exp.measurable.comp ((Complex.continuous_ofReal.measurable.comp hg.neg).mul_const Complex.I))))
  have hS := measurable_wordSum (a := (Prod.fst : CircleWord × ℂ → CircleWord)) measurable_fst
    (f := fun _ v => v) (fun n => (measurable_wordV n).comp measurable_fst)
  have hF := measurable_wordSum (a := (Prod.fst : CircleWord × ℂ → CircleWord)) measurable_fst
    (f := fun p v => (1-p.2*cis (-v)).arg/Real.sqrt q)
    (fun n => (hc _ ((measurable_wordV n).comp measurable_fst)).div_const _)
  have he : (fun p : CircleWord × ℂ => p.1.harmonic q C p.2)=fun p =>
      C-(p.1.w+(∑ i : p.1.Idx,p.1.ρ i*p.1.v i)/2)/Real.sqrt q-
      2/Real.sqrt q*(1-p.2*cis (-p.1.w)).arg-
      ∑ i : p.1.Idx,p.1.ρ i*((1-p.2*cis (-p.1.v i)).arg/Real.sqrt q) := by
    funext p
    unfold CircleWord.harmonic
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [he]
  exact ((measurable_const.sub ((hw.add (hS.div_const 2)).div_const _)).sub
    (measurable_const.mul (hc _ hw))).sub hF

/-- The regular disk Gaussian law is the zero-boundary law translated
by its deterministic harmonic mean. -/
theorem diskGffLaw_eq_map_add {m : ℂ → ℝ} (hm : LocallyIntegrableOn m (points dWin)) :
    gffLaw dWin m=(gffLaw dWin fun _ => 0).map (fun h => h+regular dWin m) := by
  have h0 := IGBlueprint.Lib.N25_2.isZeroBoundaryGFF_gffLaw_zero diskWin_admissible
  have h1 := IGBlueprint.Lib.N25_2.isZeroBoundaryGFF_gffLaw diskWin_admissible hm
  have he := h0.map_eq h1
  rw [Measure.map_id] at he
  rw [he,Measure.map_map (IGBlueprint.Lib.N25_2.measurable_add_fld _) (IGBlueprint.Lib.N25_2.measurable_sub_fld _)]
  simp [Function.comp_def]

/-- The initial regular disk-field marginal is a genuine measurable
probability kernel on all finite words. -/
theorem measurable_diskGffLaw (q C : ℝ) : Measurable fun a : CircleWord => gffLaw dWin (a.harmonic q C) := by
  let ν := gffLaw dWin fun _ => (0:ℝ)
  haveI : IsProbabilityMeasure ν := IGBlueprint.Lib.N25_2.isProbabilityMeasure_gffLaw diskWin_admissible locallyIntegrableOn_zero
  have hr : Measurable (fun a : CircleWord => regular dWin (a.harmonic q C)) := by
    apply measurable_distOn_iff.2
    intro φ
    have he : (fun a : CircleWord => regular dWin (a.harmonic q C) φ)=fun a : CircleWord => ∫ z,a.harmonic q C z*φ z :=
      funext fun a => IGBlueprint.Lib.N25_2.regular_apply (locallyIntegrable_diskHarmonic a q C) φ
    rw [he]
    exact ((measurable_wordHarmonic q C).mul (φ.continuous.measurable.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable
  have hj : Measurable (fun p : CircleWord × DiskField => p.2+regular dWin (p.1.harmonic q C)) := by
    apply measurable_distOn_iff.2
    intro φ
    exact ((measurable_distOn_apply φ).comp measurable_snd).add ((measurable_distOn_apply φ).comp (hr.comp measurable_fst))
  rw [show (fun a : CircleWord => gffLaw dWin (a.harmonic q C))=
    fun a => ν.map (fun h => h+regular dWin (a.harmonic q C)) from funext fun a => diskGffLaw_eq_map_add (locallyIntegrable_diskHarmonic a q C)]
  refine Measure.measurable_of_measurable_coe _ fun E hE => ?_
  have he : (fun a => (ν.map fun h => h+regular dWin (a.harmonic q C)) E)=
      fun a => ν (Prod.mk a ⁻¹' ((fun p : CircleWord × DiskField => p.2+regular dWin (p.1.harmonic q C)) ⁻¹' E)) :=
    funext fun a => by rw [Measure.map_apply (IGBlueprint.Lib.N25_2.measurable_add_fld _) hE];rfl
  rw [he]
  exact measurable_measure_prodMk_left (hj hE)

end IGBlueprint.Lib.N21_1Pair
