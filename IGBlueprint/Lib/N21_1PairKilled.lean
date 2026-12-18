import IGBlueprint.Lib.N21_1PairCanonicalLaw
import IGBlueprint.Lib.RadTransfer

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

/-- The frozen sample of an initially killed word retains all raw angles
and freezes every used label at time zero. -/
def killedRadial (a : CircleWord) : Radial :=
  ⟨fun _ => a.w, fun i _ => if h : i < a.data.length then a.v ⟨i,h⟩ else 0, 0⟩

theorem killedRadial_atCut (a : CircleWord) (t : ℝ≥0) : (killedRadial a).atCut a t=a := by
  change CircleWord.mk a.w (List.ofFn fun i : a.Idx =>
    ((killedRadial a).V i.val t,a.ρ i,a.turns i))=a
  have he : (List.ofFn fun i : a.Idx =>
      ((killedRadial a).V i.val t,a.ρ i,a.turns i))=a.data := by
    apply List.ext_getElem
    · simp
    · intro n hn hn'
      let i : a.Idx := ⟨n,hn'⟩
      simp only [List.getElem_ofFn]
      change ((killedRadial a).V i.val t,a.ρ i,a.turns i)=a.data.get i
      simp only [killedRadial,dif_pos i.isLt]
      rcases h : a.data.get i with ⟨v,ρ,k⟩
      simp [CircleWord.v,CircleWord.ρ,CircleWord.turns,h]
      exact h
  rw [he]

/-- Initial killing satisfies the exact equation, including its
non-strict finite-lifetime endpoint test. -/
theorem killedRadial_solves {q μ : ℝ} {a : CircleWord} (ha : a.ordered) (hk : a.killed)
    {B : Angle} (hB0 : B 0=0) : (killedRadial a).solves q μ a B := by
  refine ⟨⟨continuous_const,fun _ => continuous_const,?_,fun _ _ => ⟨rfl,fun _ => rfl⟩⟩,?_⟩
  · intro i hi
    funext t
    simp [killedRadial,not_lt.2 hi]
  · intro t ht
    have ht' : t=0 := by
      change (t:ℝ≥0∞) ≤ 0 at ht
      exact_mod_cast le_antisymm ht zero_le
    subst t
    rw [killedRadial_atCut]
    refine ⟨ha,by simpa [killedRadial] using hk,fun i => ⟨?_,?_⟩,?_⟩
    · simp [noCollisionTime,Measure.restrict_singleton,measure_singleton]
    · simp [killedRadial,cotInt]
    · simp [killedRadial,cotInt,hB0]

/-- The Dirac law at the frozen sample is a genuine radial law on a
Brownian experiment. It exists for every ordered initially killed word. -/
theorem killedRadial_law {q μ : ℝ} {a : CircleWord} (ha : a.ordered) (hk : a.killed) :
    RadialLaw q μ a (Measure.dirac (killedRadial a)) := by
  obtain ⟨Ω,mΩ,P,hP,B,hB,hBm,hBc,hB0⟩ := IGBlueprint.Lib.OneUnique.exists_goodBM
  letI : IsProbabilityMeasure P := hP
  let F := InteractingSLE.Bessel.natFilt hBm
  have hf : IsFilteredBrownianReal F B P := InteractingSLE.OneForce.isFilteredBrownianReal_natFilt hB hBm
  refine ⟨⟨Ω,mΩ,P⟩,F,fun _ => killedRadial a,B,⟨hP,measurable_const,hf,fun _ => measurable_const,
    ae_of_all _ fun ω => killedRadial_solves ha hk (hB0 ω)⟩,measurable_const.aemeasurable,?_⟩
  simp [Measure.map_const]

theorem radial_eq_dirac_of_killed {q μ : ℝ} (hq : 0 < q) {a : CircleWord}
    (ha : a.ordered) (hk : a.killed) :
    radial q μ a=Measure.dirac (killedRadial a) :=
  radialLaw_unique hq (Classical.epsilon_spec ⟨_,killedRadial_law ha hk⟩) (killedRadial_law ha hk)

theorem killedRadial_valid (a : CircleWord) : (killedRadial a).valid := by
  have h : {t : ℝ≥0 | (t:ℝ≥0∞) < (killedRadial a).life}=∅ := by
    ext t; simp [killedRadial]
  refine ⟨?_,?_⟩
  · rw [h]; exact continuousOn_empty _
  · intro t ht
    exact (not_lt_of_ge (show 0 ≤ (t:ℝ≥0∞) from zero_le) ht).elim

/-- The initially killed word has no live record stop. The exact
frozen conditional restart assertion holds on its zero restricted law. -/
theorem radialMarkov_killed {q μ : ℝ} (hq : 0 < q) {a : CircleWord}
    (ha : a.ordered) (hk : a.killed) : RadialMarkov q μ a := by
  intro τ _
  dsimp only
  rw [radial_eq_dirac_of_killed hq ha hk]
  have hz : (Measure.dirac (killedRadial a)).restrict {r | (τ r:ℝ≥0∞)<r.life}=0 := by
    apply Measure.restrict_eq_zero.2
    have hsub : {r : Radial | (τ r:ℝ≥0∞)<r.life} ⊆ {r : Radial | 0<r.life} :=
      fun r hr => show 0 < r.life from zero_le.trans_lt (show (τ r:ℝ≥0∞) < r.life from hr)
    have hS : MeasurableSet {r : Radial | 0<r.life} :=
      IGBlueprint.Lib.OneUnique.measurable_life measurableSet_Ioi
    have hzero : Measure.dirac (killedRadial a) {r : Radial | 0<r.life}=0 := by
      rw [Measure.dirac_apply' _ hS]
      simp [killedRadial]
    exact le_antisymm ((measure_mono hsub).trans_eq hzero) zero_le
  rw [hz]
  refine ⟨by simp,?_⟩
  unfold Given
  rw [Measure.map_zero]
  exact ⟨aemeasurable_zero_measure,aemeasurable_zero_measure,aemeasurable_zero_measure,
    by simp,by simp⟩

/-- All four radial probability and lifetime clauses of 21.1 for an
initial threshold word, with the exact frozen stopping convention. -/
theorem radial_clauses_killed {q μ : ℝ} (hq : 0 < q) {a : CircleWord}
    (ha : a.ordered) (hk : a.killed) :
    (∃! ν, RadialLaw q μ a ν) ∧ RadialStrong q μ a ∧ RadialMarkov q μ a ∧
      ∀ᵐ r ∂radial q μ a, r.valid ∧ (r.life=0 ↔ a.killed) := by
  refine ⟨existsUnique_radialLaw_of_exists hq ⟨_,killedRadial_law ha hk⟩,radialStrong_all hq a,
    radialMarkov_killed hq ha hk,?_⟩
  rw [radial_eq_dirac_of_killed hq ha hk]
  have hc : killedRadial a ∈ IGBlueprint.Lib.RadTransfer.Cont :=
    ⟨continuous_const,fun _ => continuous_const⟩
  have hm : MeasurableSet {r : Radial | r=killedRadial a} := by
    have he : {r : Radial | r=killedRadial a} =
        {r | r ∈ IGBlueprint.Lib.RadTransfer.Cont ∧ (fun _ : Radial => killedRadial a) r=r} := by
      ext r
      constructor
      · intro h; change r=killedRadial a at h; subst r; exact ⟨hc,rfl⟩
      · exact fun h => h.2.symm
    rw [he]
    exact IGBlueprint.Lib.RadTransfer.measurableSet_fixed measurable_const (fun _ => hc)
  have hae : ∀ᵐ r ∂Measure.dirac (killedRadial a), r=killedRadial a := by
    rw [ae_iff]
    have he : {r : Radial | ¬ r=killedRadial a} = {r : Radial | r=killedRadial a}ᶜ := rfl
    rw [he,Measure.dirac_apply' _ hm.compl]
    simp
  filter_upwards [hae] with r hr
  rw [hr]
  exact ⟨killedRadial_valid a,by simp [killedRadial,hk]⟩

end IGBlueprint.Lib.N21_1Pair
