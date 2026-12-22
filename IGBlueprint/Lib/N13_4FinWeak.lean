import IGBlueprint.Lib.N13_4FinUlim
import IGBlueprint.Lib.N9_4Fin
import IGBlueprint.Lib.N7_4Proof
import IGBlueprint.Lib.N9_4FinCnjE

/-!
# Node 13.4, first part: a common weak limit for arbitrary choices

`limU_equiv`: the limit law is equivalent to the signed law of the profile. `part_one`: the first statement of the node.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical

namespace IGBlueprint.Lib.N13_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N13_1Fin IGBlueprint.Lib.N7_2Fin IGBlueprint.Lib.N9_4Fin

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

/-- The signed weight is finite. -/
theorem weight_fin {k : ℝ} (hk : ordinary k) {p : Profile} (hp : p.valid) (hw : p.one = none) :
    p.weighted k univ < ⊤ :=
  (wt_univ hk hp).2 (n9_4_of N7_4Proof.n7_4 k p hk hp hw).1.1.1

/-- The limit law of the profile. -/
def lawL (p : Profile) (hp : p.valid) (k : ℝ) : Measure Curve := limU (dS p hp none) (dV p hp k none) k

theorem lawL_eq {k : ℝ} {p : Profile} (hp : p.valid) : lawL p hp k = reverseLaw (p.turned.reference k) := by
  rw [ref_eq (N7_2Fin.turned_valid hp), protected_turned hp]; rfl

/-- **The limit law is equivalent to the signed law.** -/
theorem limU_equiv {k : ℝ} (hk : ordinary k) {p : Profile} (hp : p.valid) (hw : p.one = none) :
    Equivalent (lawL p hp k) (p.Q k) := by
  have ht := N7_2Fin.turned_valid hp
  have hw' : p.turned.one = none := by show p.one.map Side.opp = none; rw [hw]; rfl
  have hf := weight_fin hk ht hw'
  have h1 : reverseLaw (p.turned.Q k) = p.Q k := by
    rw [← rev_Q N6_5Fin.Closed.n6_5 hk hp, reverse_invol]
  have hm := N17_2Rev.measurable_changeEnds
  rw [lawL_eq hp, ← h1]
  exact ⟨(ref_Q hk ht hf).map hm, (Q_facts hk ht hf).2.1.map hm⟩

theorem data_none {k : ℝ} {p : Profile} (hp : p.valid) (hw : p.one = none) :
    Dat id k (whole.data p k) (dS p hp none) (dV p hp k none) :=
  dat hp hw k (G := none) fun s h => by cases h

theorem lawL_prob {k : ℝ} (hk : ordinary k) {p : Profile} (hp : p.valid) (hw : p.one = none) :
    IsProbabilityMeasure (lawL p hp k) := limU_prob hk (data_none hp hw).ge

/-- The laws `U` are probability measures. -/
theorem U_prob {k : ℝ} (hk : ordinary k) {p : Profile} (hp : p.valid) (hw : p.one = none) {n : ℝ} {e : StubPair}
    (he : e.inside half n) : IsProbabilityMeasure (whole.U p k e) := by
  have hG : whole.good := fun s h => by cases h
  obtain ⟨a, b, h₁, h₂, r₁, r₂, T₀⟩ := exists_two hG he
  have T : Two id e (whole.chartA e) (whole.chartB e) a b h₁ h₂ r₁ r₂ := T₀
  have hD := data_none (k := k) hp hw
  rw [T.U_eq hG he (image_id _) hk hD]
  have hP : IsProbabilityMeasure (T.law k (dV p hp k none)) := by
    rw [law_wdA]
    exact (av_jw (str_mid T) (fun s => rfl) (by
      rw [← vals_mid T]; exact (T.σ₂_ge hk hD.ge).2)).prob hk
  exact (Measure.isProbabilityMeasure_map_iff (T.aem_xi (T.law_mid hk hD.ge)).2.2).2 hP

/-- Convergence along sequences, for bounded continuous functions. -/
theorem U_seq {k : ℝ} (hk : ordinary k) {p : Profile} (hp : p.valid) (hw : p.one = none) {n : ℕ → ℝ}
    (hn : Tendsto n atTop atTop) {E : ℕ → StubPair} (hE : ∀ j, (E j).inside half (n j)) {f : Curve → ℝ}
    (hf : Continuous f) {C : ℝ} (hC : ∀ c, |f c| ≤ C) :
    Tendsto (fun j => ∫ c, f c ∂whole.U p k (E j)) atTop (𝓝 (∫ c, f c ∂lawL p hp k)) := by
  have p1 := fun j => U_prob hk hp hw (hE j)
  have p2 : IsProbabilityMeasure (limU (dS p hp none) (dV p hp k none) k) := lawL_prob hk hp hw
  have p3 : IsProbabilityMeasure (lawL p hp k) := p2
  exact weak_good (G := univ) (fun g hg => lip_of_test (fun Φ M T => U_test hk (data_none hp hw) hn hE T) hg)
    (fun _ => .of_forall fun _ => mem_univ _) (.of_forall fun _ => mem_univ _) hf.continuousOn fun x _ => hC x

/-- **The first statement of the node.** -/
theorem part_one {k : ℝ} (hk : ordinary k) {p : Profile} (hp : p.valid) (hw : p.one = none) :
    IsProbabilityMeasure (lawL p hp k) ∧ Equivalent (lawL p hp k) (p.Q k) ∧ ∀ f : ℝ → StubPair,
      (∀ᶠ n : ℝ in atTop, (f n).inside half n) →
      WeakFor Curve.fd atTop (fun n => whole.U p k (f n)) (lawL p hp k) := by
  refine ⟨lawL_prob hk hp hw, limU_equiv hk hp hw, fun f hf g hg ⟨C, hC⟩ => ?_⟩
  have hgc := N8_1Fin.cont_of_fd hg
  refine tendsto_of_seq_tendsto fun u hu => ?_
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hu.eventually hf)
  refine (tendsto_add_atTop_iff_nat N).1 ?_
  exact U_seq hk hp hw (n := fun j => u (j + N)) (hu.comp (tendsto_add_atTop_nat N)) (E := fun j => f (u (j + N)))
    (fun j => hN _ (Nat.le_add_left _ _)) hgc hC

end IGBlueprint.Lib.N13_4Fin
