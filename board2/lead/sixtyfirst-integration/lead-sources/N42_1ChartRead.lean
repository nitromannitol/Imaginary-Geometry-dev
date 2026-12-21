import IGBlueprint.Lib.N4_6ChartCode
import IGBlueprint.Lib.N4_6HistoryInverse
import InteractingSLE.Spec.Exist.StagedLawStmt

/-! Read the closed zipping chart from the recorded driver by taking limits
from the open half-plane. A record with a continuous closed extension has
exactly that extension as its Borel continuous-map code. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Classical

namespace IGBlueprint.Lib.N42_1ChartRead

open InteractingSLE InteractingSLE.Exist.StagedLaw
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

abbrev K := (closure half : Set Sph)

local instance : CompactSpace K := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
local instance : Nonempty K := ⟨⟨pole,N1_1.pole_mem_closure_half⟩⟩

/-- A countable interior approach to each point in the closed half-plane
provides a jointly observable chart on all its actual continuous fibers. -/
theorem exists_closed_code {A : Type} [MeasurableSpace A] {g : A → ℂ → ℂ}
    (hm : ∀ z ∈ H, Measurable fun a => g a z) :
    ∃ F : A → C(K,Sph), Measurable F ∧ ∀ a (f : SphereMap),
      ContinuousOn f (closure half) → (∀ z ∈ H, f (pt z) = pt (g a z)) →
      ∀ z : K, F a z = f z := by
  have hseq (z : K) : ∃ u : ℕ → ℂ, (∀ n, u n ∈ H) ∧ Tendsto (fun n => pt (u n)) atTop (𝓝 (z:Sph)) := by
    obtain ⟨s,hs,ht⟩ := mem_closure_iff_seq_limit.1 z.2
    choose u hu he using fun n => hs n
    exact ⟨u,hu,ht.congr fun n => (he n).symm⟩
  choose u hu ht using hseq
  let G (a : A) (z : K) := limUnder atTop fun n => pt (g a (u z n))
  have hG (z : K) : Measurable (fun a => G a z) :=
    (StronglyMeasurable.limUnder fun n => (OnePoint.continuous_coe.measurable.comp (hm _ (hu z n))).stronglyMeasurable).measurable
  obtain ⟨F,hFm,hF⟩ := N4_6ChartCode.exists_continuous_code hG
  refine ⟨F,hFm,?_⟩
  intro a f hf he z
  have hEq (p : K) : G a p = f p := by
    have ht' : Tendsto (fun n => pt (u p n)) atTop (𝓝[closure half] (p:Sph)) :=
      tendsto_inf.2 ⟨ht p,tendsto_principal.2 (Eventually.of_forall fun n => subset_closure ⟨u p n,hu p n,rfl⟩)⟩
    exact ((hf p p.2).tendsto.comp ht').congr (fun n => he _ (hu p n)) |>.limUnder_eq
  have hCont : Continuous (G a) := by
    have h := continuousOn_iff_continuous_restrict.1 hf
    convert h using 1
    funext p
    exact hEq p
  exact (hF a hCont z).trans (hEq z)

/-- The actual inverse Loewner chart depends Borel measurably on the
retained driver samples and the recorded duration. -/
theorem exists_record_code : ∃ F : RecData → C(K,Sph), Measurable F ∧ ∀ r (f : SphereMap),
    ContinuousOn f (closure half) → (∀ z ∈ H, f (pt z) = pt ((recChart r).2.1 z)) →
    ∀ z : K, F r z = f z :=
  exists_closed_code (g := fun r z => (recChart r).2.1 z) fun z hz =>
    (N4_6HistoryInverse.measurable_histInv_interior hz).comp measurable_recHist

/-- For all observations the chart code is a measurable function of the
record. It agrees on every sample with a continuous closed chart. -/
def recordCode : RecData → C(K,Sph) := Classical.choose exists_record_code

theorem measurable_recordCode : Measurable recordCode :=
  (Classical.choose_spec exists_record_code).1

theorem recordCode_eq (r : RecData) (f : SphereMap) (hf : ContinuousOn f (closure half))
    (he : ∀ z ∈ H, f (pt z) = pt ((recChart r).2.1 z)) (z : K) :
    recordCode r z = f z := (Classical.choose_spec exists_record_code).2 r f hf he z

/-- Evaluate a chart at a spherical point, using the pole outside the closed
half-plane so that arbitrary records have a total measurable read. -/
def eval (f : C(K,Sph)) (z : Sph) : Sph := if h : z ∈ closure half then f ⟨z,h⟩ else pole

theorem measurable_eval : Measurable fun p : C(K,Sph) × Sph => eval p.1 p.2 := by
  let D : Set (C(K,Sph) × Sph) := {p | p.2 ∈ closure half}
  have hD : MeasurableSet D := measurable_snd isClosed_closure.measurableSet
  let q : D → C(K,Sph) × K := fun p => (p.1.1,⟨p.1.2,p.2⟩)
  have hq : Measurable q := (measurable_fst.comp measurable_subtype_coe).prodMk
    ((measurable_snd.comp measurable_subtype_coe).subtype_mk)
  exact Measurable.dite (continuous_eval.measurable.comp hq) measurable_const hD

/-- Composition agrees with ordinary chart composition whenever the inner
map takes values in the closed half-plane. -/
theorem exists_comp_code : ∃ G : C(K,Sph) × C(K,Sph) → C(K,Sph), Measurable G ∧
    ∀ f g : C(K,Sph), (∀ z, g z ∈ closure half) → ∀ z, G (f,g) z = eval f (g z) := by
  let F (p : C(K,Sph) × C(K,Sph)) (z : K) := eval p.1 (p.2 z)
  have hFm (z : K) : Measurable fun p => F p z :=
    measurable_eval.comp (measurable_fst.prodMk ((ContinuousMap.measurable_eval z).comp measurable_snd))
  obtain ⟨G,hGm,hG⟩ := N4_6ChartCode.exists_continuous_code hFm
  refine ⟨G,hGm,?_⟩
  intro f g hg z
  have hc : Continuous (F (f,g)) := by
    have he : F (f,g) = fun z => f ⟨g z,hg z⟩ := by
      funext z
      simp [F,eval,hg z]
    rw [he]
    exact f.continuous.comp (g.continuous.subtype_mk _)
  exact hG (f,g) hc z

end IGBlueprint.Lib.N42_1ChartRead

#print axioms IGBlueprint.Lib.N42_1ChartRead.exists_record_code
#print axioms IGBlueprint.Lib.N42_1ChartRead.recordCode_eq
#print axioms IGBlueprint.Lib.N42_1ChartRead.measurable_eval
#print axioms IGBlueprint.Lib.N42_1ChartRead.exists_comp_code
