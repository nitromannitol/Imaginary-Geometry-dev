import IGBlueprint.Lib.N40_2RepStaA
import IGBlueprint.Lib.N28_3AbsoluteUniform

/-!
# Node 40.2, repaired form: the good disk samples at the start

`GoodS`: the pairs of a record and a disk sample for which every lift avoids the null set `N`, the choice `F` reads the turned
path of the sample, and the field in the chart at the later time `v` has good banks. `ae_goodS`: this set is Borel and has full
mass for the kernel of the disk at the word of the record.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_2Rep
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N40_2Cor LQGMetric LQGMetric.MarkovZB
open IGBlueprint.Lib.N29_1 (ExteriorRecord)
open IGBlueprint.Lib.N21_2Fin (radC radC_of_mem measurable_radC)

variable {p : Seed} {K θ : ℝ} {F : CircleWord → DiskField → Radial} {N : Set (St × DiskField)} {E : Set DiskField}

/-- The word of the path at the time `v`, read from the continuous version. -/
def wdV (ρ : ℝ) (v : ℝ≥0) (d : Radial) : CircleWord := CircleWord.reciprocal ((radC d).W v) ((radC d).V 0 v) ρ

/-- The field in the later chart without its mean. -/
def noise (p : Seed) (v : ℝ≥0) (x : DiskPair) : DiskField :=
  (radC x.1).rechart p.a p.σ p.b v x.2 - regular dWin ((wdV p.ρ v x.1).harmonic p.q p.C)

def GoodS (p : Seed) (F : CircleWord → DiskField → Radial) (s : ℝ) (v : ℝ≥0) (N : Set (St × DiskField))
    (E : Set DiskField) : Set (ExteriorRecord × DiskPair) :=
  {x | (∀ m : ℤ, (stR p.ρ s m x.1, shift x.2.2 (m * p.r)) ∉ N) ∧
    (∀ m : ℤ, (F (stR p.ρ s m x.1).2.2.2.2 (shift x.2.2 (m * p.r)), turnA 1 (2 * π * (-m : ℤ)) x.2.1) ∈ RadEq) ∧
    noise p v x.2 ∈ E}

theorem measurable_subD : Measurable fun x : DiskField × DiskField => x.1 - x.2 :=
  N25_2.measurable_fld_iff.2 fun φ => ((N25_2.measurable_eval φ).comp measurable_fst).sub
    ((N25_2.measurable_eval φ).comp measurable_snd)

theorem measurable_noise (p : Seed) (v : ℝ≥0) : Measurable (noise p v) := by
  have h1 : Measurable fun x : DiskPair => (radC x.1).rechart p.a p.σ p.b v x.2 :=
    N24_2Fin.measurable_rechart' p.a p.σ p.b v measurable_fst measurable_snd
  have h2 : Measurable fun x : DiskPair => wdV p.ρ v x.1 :=
    (N20_0.measurable_reciprocalWord p.ρ).comp ((measurable_atRW measurable_fst measurable_const).prodMk
      (measurable_atRV measurable_fst measurable_const 0))
  exact measurable_subD.comp (h1.prodMk ((measurable_harm p).comp h2))

theorem measurableSet_goodS (hF : Choice p F) (hN : MeasurableSet N) (hE : MeasurableSet E) (s : ℝ) (v : ℝ≥0) :
    MeasurableSet (GoodS p F s v N E) := by
  have hb (m : ℤ) : Measurable fun x : ExteriorRecord × DiskPair => shift x.2.2 (m * p.r) :=
    (measurable_shiftD _).comp measurable_snd.snd
  have hs (m : ℤ) : Measurable fun x : ExteriorRecord × DiskPair => stR p.ρ s m x.1 :=
    (measurable_stR _ _ _).comp measurable_fst
  refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ((measurable_noise p v).comp measurable_snd hE))
  · exact measurableSet_setOfPred.2 (Measurable.forall fun m => measurableSet_setOfPred.1
      (((hs m).prodMk (hb m)) hN.compl))
  · exact measurableSet_setOfPred.2 (Measurable.forall fun m => measurableSet_setOfPred.1
      (((hF.meas.comp ((hs m).snd.snd.snd.snd.prodMk (hb m))).prodMk
        ((measurable_turnA _ _).comp measurable_snd.fst)) measurableSet_RadEq))

/-- The word of the state is the turned word of the record. -/
theorem stR_word {ρ : ℝ} (s : ℝ) (m : ℤ) {z : ExteriorRecord}
    (hz : z.2.2 = CircleWord.reciprocal z.2.2.w (RMk.headV z.2.2) ρ) :
    (stR ρ s m z).2.2.2.2 = tw (2 * π * (-m : ℤ)) z.2.2 := by
  conv_rhs => rw [hz, tw_reciprocal]
  show CircleWord.reciprocal _ _ ρ = _
  congr 1 <;> · unfold fullTurn; push_cast; ring

theorem shape_reciprocal (w v ρ : ℝ) : shape (CircleWord.reciprocal w v ρ) = [(ρ, 1)] := rfl

theorem atCut_reciprocal {a : CircleWord} {ρ : ℝ} (h : shape a = [(ρ, 1)]) (d : Radial) (v : ℝ≥0) :
    d.atCut a v = CircleWord.reciprocal (d.W v) (d.V 0 v) ρ := by
  rw [atCut_eq_wd h]
  unfold wd CircleWord.reciprocal
  simp

/-- Almost every field in the chart at the time `v` has its noise in the event `E`. -/
theorem ae_noise (hp : p.sector K) (hθ : θ ∈ strictAngles) {a : CircleWord} (hS : shape a = [(p.ρ, 1)]) (ho : a.ordered)
    (hE : MeasurableSet E) (hEa : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {g : Ω → DiskField}, IsZeroBoundaryGFF dWin g P → ∀ᵐ sample ∂P, g sample ∈ E) (v : ℝ≥0) :
    ∀ᵐ x ∂dlaw p a, noise p v x ∈ E := by
  have hq : 0 < p.q := hp.2.2.1.1
  have hs := stage_one (p := p) hθ
  have hfr := ae_dlaw_fst hq ho (hs.ae_from hp hS ho)
  have := isProb_dlaw (p := p) hq ho
  obtain ⟨-, -, M, -, hM⟩ := (RepDisk.diskKernels_diskK (b := p.b) (C := p.C) hq).2 a ho
  have hG := (hM _ (N21_2Fin.recordStop_const v)).2.2
  have hu : (dlaw p a).restrict {x | (v : ℝ≥0∞) < x.1.life} = dlaw p a := by
    rw [Measure.restrict_congr_set (t := univ) (eventuallyEqSet_univ.2 ?_), Measure.restrict_univ]
    filter_upwards [hfr] with x hx
    show _ < x.1.life
    rw [hx.reg.life]; exact ENNReal.coe_lt_top
  simp only [hu] at hG
  let Q : Set ((ℝ≥0 × PastR × CircleWord) × DiskPair) :=
    {x | x.2.2 - regular dWin (x.1.2.2.harmonic p.q p.C) ∈ E}
  have hQ : MeasurableSet Q :=
    (measurable_subD.comp (measurable_snd.snd.prodMk ((measurable_harm p).comp measurable_fst.snd.snd))) hE
  have h1 := ae_given hG hQ (by
    filter_upwards [hfr] with x hx
    have ho' : (x.1.atCut a v).ordered := by rw [atCut_eq_wd hS]; exact hx.reg.ord v
    have hm : LocallyIntegrableOn ((x.1.atCut a v).harmonic p.q p.C) (points dWin) :=
      (contOn_harmonic _ p.q p.C).locallyIntegrableOn dWin.isOpen.measurableSet
    have := N25_2.isProbabilityMeasure_gffLaw N21_1Pair.diskWin_admissible hm
    have h2 := hEa (N25_2.isZeroBoundaryGFF_gffLaw N21_1Pair.diskWin_admissible hm)
    have h3 : (dlaw p (x.1.atCut a v)).map Prod.snd = gffLaw dWin ((x.1.atCut a v).harmonic p.q p.C) :=
      (dlaw_coupling hq ho').2
    rw [← h3] at h2
    exact ae_of_ae_map measurable_snd.aemeasurable h2)
  filter_upwards [h1, hfr] with x hx hx'
  have h2 : x.1.rechart (a.strength p.q) (chi p.q) p.b v x.2 - regular dWin ((x.1.atCut a v).harmonic p.q p.C) ∈ E := hx
  unfold noise wdV
  rw [radC_of_mem hx'.reg.cont, ← atCut_reciprocal hS]
  rwa [hs.strength hS] at h2

/-- **The good disk samples have full mass.** -/
theorem ae_goodS (hp : p.sector K) (hθ : θ ∈ strictAngles) (hF : Choice p F) (hN : Nul p [(p.ρ, 1)] 0 N)
    (hE : MeasurableSet E) (hEa : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {g : Ω → DiskField}, IsZeroBoundaryGFF dWin g P → ∀ᵐ sample ∂P, g sample ∈ E) (s : ℝ) (v : ℝ≥0)
    {z : ExteriorRecord} (hz : z.2.2 = CircleWord.reciprocal z.2.2.w (RMk.headV z.2.2) p.ρ) (ho : z.2.2.ordered)
    (hy : ∀ m : ℤ, GoodSt [(p.ρ, 1)] 0 (stR p.ρ s m z)) : ∀ᵐ x ∂dlaw p z.2.2, (z, x) ∈ GoodS p F s v N E := by
  have hq : 0 < p.q := hp.2.2.1.1
  have hs := stage_one (p := p) hθ
  have hS : shape z.2.2 = [(p.ρ, 1)] := by rw [hz]; rfl
  have hl := (hs.strict hp hS ho).legal
  have hr (m : ℤ) : -(((-m : ℤ) : ℝ) * p.r) = m * p.r := by push_cast; ring
  have hsnd {q : DiskField → Prop} (h : ∀ᵐ b ∂fieldLaw p z.2.2, q b) : ∀ᵐ x ∂dlaw p z.2.2, q x.2 := by
    rw [← (dlaw_coupling hq ho).2] at h
    exact ae_of_ae_map measurable_snd.aemeasurable h
  have h1 : ∀ᵐ x ∂dlaw p z.2.2, ∀ m : ℤ, (stR p.ρ s m z, shift x.2 (m * p.r)) ∉ N := by
    refine ae_all_iff.2 fun m => hsnd (q := fun b => (stR p.ρ s m z, shift b (m * p.r)) ∉ N) ?_
    have h2 := hN.2 _ (hy m)
    rw [stR_word s m hz, fieldLaw_tw hq hs hS] at h2
    have h3 := ae_of_ae_map (measurable_shiftD _).aemeasurable h2
    simpa only [hr] using h3
  have h2 : ∀ᵐ x ∂dlaw p z.2.2, ∀ m : ℤ,
      F (stR p.ρ s m z).2.2.2.2 (shift x.2 (m * p.r)) = turnA 1 (2 * π * (-m : ℤ)) (F z.2.2 x.2) := by
    refine ae_all_iff.2 fun m => hsnd (q := fun b => F (stR p.ρ s m z).2.2.2.2 (shift b (m * p.r)) =
      turnA 1 (2 * π * (-m : ℤ)) (F z.2.2 b)) ?_
    have h3 := turn_read hF hp hs hS ho (-m)
    simp only [hr] at h3
    rw [stR_word s m hz]
    exact h3
  filter_upwards [h1, h2, (hF.ver _ hl).2, ae_dlaw_fst hq ho (hs.ae_from hp hS ho), ae_noise hp hθ hS ho hE hEa v]
    with x hx1 hx2 hx3 hx4 hx5
  refine ⟨hx1, fun m => ?_, hx5⟩
  show (F _ _, turnA 1 _ x.1) ∈ RadEq
  rw [hx2 m, hx3]
  exact radEq_refl (continuous_turnA_iff.2 hx4.reg.cont)

end IGBlueprint.Lib.N40_2Rep
