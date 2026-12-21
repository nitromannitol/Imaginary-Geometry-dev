import IGBlueprint.Lib.N42_1ForceCode
import IGBlueprint.Lib.N42_1RegularWord
import IGBlueprint.Lib.N42_1CanonRun
import IGBlueprint.Lib.N2_8Transfer

/-! The actual driver certificate, generated stage and closed injective
geometry together are a Borel carrier uniform in the finite word
size. This allows the conditional-law mixture at a random launch. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1GeomCarrier

open N42_1ForceCode N42_1RegularWord N42_1CanonRun
open InteractingSLE InteractingSLE.Exist.Staged N2_3KK

def certified (k : ℝ) (w : Word) (a : Stage) : Prop :=
  validCode k (wdOf w,a)

theorem measurableSet_certified (k : ℝ) : MeasurableSet {p : Word×Stage | certified k p.1 p.2} := by
  have he : {p : Word×Stage | certified k p.1 p.2} =
      ⋃ n : ℕ,⋃ m : ℕ,
      {p : Word×Stage | p.1.left.length=n ∧ p.1.right.length=m} ∩
        (fun p : Word×Stage=>(encN n m p.1,p.2)) ⁻¹'
          {q : WordData n m×Stage | validCode k q} := by
    ext p
    simp only [mem_setOf_eq,mem_iUnion,mem_inter_iff,mem_preimage]
    constructor
    · intro h
      exact ⟨p.1.left.length,p.1.right.length,⟨rfl,rfl⟩,by rw [encN_self];exact h⟩
    · rintro ⟨n,m,⟨hn,hm⟩,h⟩
      subst n m
      rw [encN_self] at h
      exact h
  rw [he]
  exact MeasurableSet.iUnion fun n=>MeasurableSet.iUnion fun m=>
    ((measurableSet_eq_fun ((N2_3KK.measurable_length N2_3KK.measurable_left_get).comp measurable_fst)
      measurable_const).inter
      (measurableSet_eq_fun ((N2_3KK.measurable_length N2_3KK.measurable_right_get).comp measurable_fst)
        measurable_const)).inter
      (((measurable_encN n m).comp measurable_fst).prodMk measurable_snd (measurableSet_validCode k))

def Good (k : ℝ) (p : Word×Stage) : Prop :=
  regularCode p.1 p.2 ∧ certified k p.1 p.2 ∧ p.2∈N2_8Transfer.G8 ∧ 0<p.2.life

theorem measurableSet_good (k : ℝ) : MeasurableSet {p : Word×Stage | Good k p} :=
  measurableSet_regularCode.inter ((measurableSet_certified k).inter
    ((measurable_snd N2_8Transfer.measurableSet_G8).inter
      (measurableSet_lt measurable_const (PathMeasurable.measurable_life.comp measurable_snd))))

theorem ae_sample_good {k : ℝ} (hk : flowing k) {w : Word} (hw : w.ready) :
    ∀ᵐ g∂w.field k,Good k (w,sampleStage (k,w,g)) := by
  apply ae_sample_of_runs (show ordinary k from ⟨hk.1,hk.2.le⟩) hw
    (fun a=>Good k (w,a))
  intro e X hR
  have hI := N2_8.ae_inj_of_runs hk.1 hk.2 hw.1 hR
  obtain ⟨-,⟨F,B,hP,hE⟩,hfg⟩ := hR
  obtain ⟨B',-,hBc,-,hBe⟩ := Sec2.Restart.exists_continuous_version hE.1
  filter_upwards [hI,hfg,hE.2.2.2.2,hBe] with ω hi hf hp hb
  have hr : N2_3.Regular w (X ω) :=
    ⟨hf.1,hf.2,hp.isForcePath.w_zero,hp.isForcePath.vL_zero,hp.isForcePath.vR_zero⟩
  have hp' : IsIntegratedSLEPath k w.xL w.xR w.ρL w.ρR (X ω).W
    (fun i=>(X ω).toDrive.left w i) (fun j=>(X ω).toDrive.right w j) (fun t=>B' t ω) (X ω).life := by
    rw [show (fun t=>B' t ω)=(fun t=>B t ω) from funext hb]
    exact hp
  exact ⟨code_of_regular hr,validCode_of_path hk.1 hr (hBc ω) hp',
    N2_8Transfer.mem_G8 hf.1 hf.2 hp.1 hi,
    pos_iff_ne_zero.2 fun h=>hw.2 (hp.isForcePath.threshold_of_eq_zero h)⟩

/-- Decode every simultaneously certified stage and its actual force
path, preserving the closed-lifetime real record geometry. -/
theorem good_spec {k : ℝ} {w : Word} {a : Stage} (h : Good k (w,a)) :
    N2_3.Regular w a ∧ 0<a.life ∧
    (∃ β : ℝ≥0→ℝ,IsIntegratedSLEPath k w.xL w.xR w.ρL w.ρR a.W
      (fun i=>a.toDrive.left w i) (fun j=>a.toDrive.right w j) β a.life) ∧
    IGBlueprint.SimpleStage a ∧
    InjOn a.η {t : ℝ≥0 | (t:ℝ≥0∞)≤a.life} ∧
    ∀ t : ℝ≥0,0<t→(t:ℝ≥0∞)≤a.life→(a.η t).im=0→∃ s,N2_8.NewRecord a s t := by
  obtain ⟨hr,hc,hg,hl⟩ := h
  have hreg := regular_of_code hr
  have hgen := hreg.2.1
  have hi := N2_8Transfer.injOn_of_injCond (N4_3Start.eta_continuous hgen) hg.2.2.2.2.2.2
  refine ⟨hreg,hl,path_of_validCode hreg hc,N2_8Transfer.simpleStage_of_mem hg,hi,?_⟩
  exact fun t ht htl him=>N2_8.exists_record hgen.1 hreg.1.1 hreg.2.2.1 hi ht htl him

end IGBlueprint.Lib.N42_1GeomCarrier

#print axioms IGBlueprint.Lib.N42_1GeomCarrier.measurableSet_good
#print axioms IGBlueprint.Lib.N42_1GeomCarrier.ae_sample_good
#print axioms IGBlueprint.Lib.N42_1GeomCarrier.good_spec
