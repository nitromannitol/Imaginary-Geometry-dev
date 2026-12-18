import IGBlueprint.Lib.OneStrong
import IGBlueprint.Radial

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open InteractingSLE.Sec2.Assembly (PCode enc dec UC)

abbrev RadialCode := PCode × ((ℕ → PCode) × ℝ≥0∞)
abbrev RadialExperimentCode := PCode × RadialCode

instance : StandardBorelSpace RadialCode := by
  letI : StandardBorelSpace (ℕ → PCode) := StandardBorelSpace.pi_countable
  letI : StandardBorelSpace ((ℕ → PCode) × ℝ≥0∞) := StandardBorelSpace.prod
  exact StandardBorelSpace.prod

/-- A total decoder into continuous real paths, using the existing
dyadic code. -/
def decodeAngle (c : PCode) : Angle :=
  if ∀ N : ℕ, UC c N then dec c else fun _ => 0

theorem continuous_decodeAngle (c : PCode) : Continuous (decodeAngle c) := by
  unfold decodeAngle
  split_ifs with h
  · refine continuous_iff_continuousAt.2 fun t => ?_
    obtain ⟨N,hN⟩ := exists_nat_gt t
    exact ((h N).continuousOn).continuousAt (Iic_mem_nhds hN)
  · exact continuous_const

theorem decodeAngle_enc {f : Angle} (hf : Continuous f) : decodeAngle (enc f)=f := by
  unfold decodeAngle
  rw [if_pos (fun N => InteractingSLE.Sec2.Assembly.uc_enc hf.continuousOn)]
  funext t
  exact InteractingSLE.Sec2.Assembly.dec_enc hf.continuousWithinAt

theorem measurable_decodeAngle_eval : Measurable (fun p : PCode × ℝ≥0 => decodeAngle p.1 p.2) := by
  have hU : MeasurableSet {c : PCode | ∀ N : ℕ, UC c N} := by
    simp only [Set.setOf_forall]
    exact MeasurableSet.iInter fun N => InteractingSLE.Sec2.Assembly.measurableSet_UC (N:ℝ≥0)
  have he : (fun p : PCode × ℝ≥0 => decodeAngle p.1 p.2) =
      fun p => if p.1 ∈ {c : PCode | ∀ N : ℕ, UC c N} then dec p.1 p.2 else 0 := by
    funext p
    by_cases h : ∀ N : ℕ, UC p.1 N <;> simp [decodeAngle,h]
  rw [he]
  exact Measurable.ite (measurable_fst hU) InteractingSLE.Sec2.Assembly.measurable_dec measurable_const

theorem measurable_decodeAngle : Measurable decodeAngle :=
  Measurable.of_eval fun t => measurable_decodeAngle_eval.comp (measurable_id.prodMk measurable_const)

def encodeRadial (r : Radial) : RadialCode := (enc r.W,(fun i => enc (r.V i),r.life))

def decodeRadial (c : RadialCode) : Radial :=
  ⟨decodeAngle c.1,fun i => decodeAngle (c.2.1 i),c.2.2⟩

theorem decodeRadial_continuous (c : RadialCode) :
    Continuous (decodeRadial c).W ∧ ∀ i, Continuous ((decodeRadial c).V i) :=
  ⟨continuous_decodeAngle c.1,fun i => continuous_decodeAngle (c.2.1 i)⟩

theorem decodeRadial_encode {r : Radial} (hr : Continuous r.W ∧ ∀ i, Continuous (r.V i)) :
    decodeRadial (encodeRadial r)=r := by
  have hW : (decodeRadial (encodeRadial r)).W=r.W := decodeAngle_enc hr.1
  have hV : (decodeRadial (encodeRadial r)).V=r.V := funext fun i => decodeAngle_enc (hr.2 i)
  have hl : (decodeRadial (encodeRadial r)).life=r.life := rfl
  cases h : decodeRadial (encodeRadial r)
  cases r
  simp_all only [Radial.mk.injEq]

theorem measurable_encodeRadial : Measurable encodeRadial := by
  have h : Measurable fun r : Radial => (r.W,r.V,r.life,decide (Continuous r.W ∧ ∀ i, Continuous (r.V i))) :=
    Measurable.of_comap_le le_rfl
  exact (IGBlueprint.Lib.OneStrong.measurable_enc.comp h.fst).prodMk
    ((Measurable.of_eval fun i => IGBlueprint.Lib.OneStrong.measurable_enc.comp ((measurable_pi_apply i).comp h.snd.fst)).prodMk h.snd.snd.fst)

theorem measurable_decodeRadial : Measurable decodeRadial := by
  apply measurable_comap_iff.2
  have he (c : RadialCode) : decide (Continuous (decodeRadial c).W ∧ ∀ i, Continuous ((decodeRadial c).V i))=true :=
    decide_eq_true (decodeRadial_continuous c)
  change Measurable (fun c : RadialCode => ((decodeRadial c).W,(decodeRadial c).V,(decodeRadial c).life,
    decide (Continuous (decodeRadial c).W ∧ ∀ i, Continuous ((decodeRadial c).V i))))
  simp only [he]
  exact (measurable_decodeAngle.comp measurable_fst).prodMk
    ((Measurable.of_eval fun i => measurable_decodeAngle.comp ((measurable_pi_apply i).comp measurable_snd.fst)).prodMk
      (measurable_snd.snd.prodMk measurable_const))

theorem measurable_decodeRadial_W : Measurable (fun p : RadialCode × ℝ≥0 => (decodeRadial p.1).W p.2) :=
  measurable_decodeAngle_eval.comp (measurable_fst.fst.prodMk measurable_snd)

theorem measurable_decodeRadial_V (i : ℕ) : Measurable (fun p : RadialCode × ℝ≥0 => (decodeRadial p.1).V i p.2) :=
  measurable_decodeAngle_eval.comp (((measurable_pi_apply i).comp (measurable_fst.snd.fst : Measurable (fun p : RadialCode × ℝ≥0 => p.1.2.1))).prodMk measurable_snd)

theorem measurable_decodeRadial_gap (a : CircleWord) (i : a.Idx) :
    Measurable (fun p : RadialCode × ℝ≥0 => (decodeRadial p.1).gap a i p.2) :=
  ((measurable_decodeRadial_V i.val).add_const (a.offset i)).sub measurable_decodeRadial_W

/-- Encode a stopped path using only the stopped time evaluations. -/
def stopAngleCode (t : ℝ≥0) (c : PCode) : PCode :=
  enc (fun s => decodeAngle c (min t s))

def stopRadialCode (t : ℝ≥0) (c : RadialCode) : RadialCode :=
  (stopAngleCode t c.1,(fun i => stopAngleCode t (c.2.1 i),if c.2.2 ≤ (t:ℝ≥0∞) then c.2.2 else ⊤))

theorem measurable_stopAngleCode (t : ℝ≥0) : Measurable (stopAngleCode t) :=
  IGBlueprint.Lib.OneStrong.measurable_enc.comp (Measurable.of_eval fun s =>
    measurable_decodeAngle_eval.comp (measurable_id.prodMk (measurable_const (a := min t s))))

theorem measurable_stopRadialCode (t : ℝ≥0) : Measurable (stopRadialCode t) :=
  ((measurable_stopAngleCode t).comp measurable_fst).prodMk
    ((Measurable.of_eval fun i => (measurable_stopAngleCode t).comp ((measurable_pi_apply i).comp measurable_snd.fst)).prodMk
      (Measurable.ite (measurableSet_le measurable_snd.snd measurable_const) measurable_snd.snd measurable_const))

end IGBlueprint.Lib.N21_1Pair
