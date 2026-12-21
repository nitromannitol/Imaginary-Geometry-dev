import InteractingSLE.Foundations.Loewner.YuanCharacterisationSimple
import Mathlib.Topology.UniformSpace.HeineCantor
import InteractingSLE.Spec.Sec6.DrivingCriterion

/-! Uniform simple approximations pass through a conformal coordinate
defined on a compact relative neighborhood of the closed trace.
The resulting nonsimple curve has a continuous Loewner driver
whenever its filled prefixes are strictly increasing. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open InteractingSLE QuantumZipper
namespace IGBlueprint.Lib.N4_1

theorem mapped_simple_approx {η : ℝ → ℂ} {T : ℝ} (hη : Sec6.HasSimpleApproxOn η T)
    {D : Set ℂ} (hD : IsCompact D) (hηD : MapsTo η (Icc 0 T) D)
    {g : ℂ → ℂ} (hg : ContinuousOn g D) (hi : InjOn g D)
    (hg0 : g 0=0) (hgH : MapsTo g (D∩H) H)
    (hcollar : ∃ ε>0, ∀ z∈Hbar, ∀ t∈Icc 0 T, dist z (η t)<ε → z∈D) :
    Sec6.HasSimpleApproxOn (g ∘ η) T := by
  obtain ⟨γ,hγ,hlim⟩ := hη
  obtain ⟨ε,hε,hεD⟩ := hcollar
  obtain ⟨N,hN⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 hlim ε hε)
  have hγH (n : ℕ) (t : ℝ) (ht : t∈Icc 0 T) : γ n t∈Hbar := by
    by_cases ht0 : t=0
    · subst t
      rw [(hγ n).2.2.1]
      exact show 0≤(0:ℂ).im by simp
    · exact QuantumZipper.H_subset_Hbar ((hγ n).2.2.2 ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0),ht.2⟩)
  have hγD (n : ℕ) (t : ℝ) (ht : t∈Icc 0 T) : γ (N+n) t∈D :=
    hεD _ (hγH _ t ht) _ ht (by rw [dist_comm]; exact hN _ (Nat.le_add_right _ _) t ht)
  refine ⟨fun n => g ∘ γ (N+n),?_ ,?_⟩
  · intro n
    refine ⟨hg.comp (hγ (N+n)).1 (hγD n),?_,?_,?_⟩
    · exact hi.comp (hγ (N+n)).2.1 (hγD n)
    · simp [Function.comp_def,(hγ (N+n)).2.2.1,hg0]
    · intro t ht
      exact hgH ⟨hγD n t ⟨ht.1.le,ht.2⟩,(hγ (N+n)).2.2.2 ht⟩
  · have hu := hD.uniformContinuousOn_of_continuous hg
    rw [Metric.uniformContinuousOn_iff] at hu
    refine Metric.tendstoUniformlyOn_iff.2 fun e he => ?_
    obtain ⟨δ,hδ,hδg⟩ := hu e he
    obtain ⟨n,hn⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 hlim δ hδ)
    filter_upwards [eventually_ge_atTop n] with k hk t ht
    exact hδg _ (hηD ht) _ (hγD k t ht) (hn _ (hk.trans (Nat.le_add_left _ _)) t ht)

theorem mapped_loewner_of_simple_approx {η : ℝ → ℂ} {T : ℝ} (hT : 0<T)
    (hη : Sec6.HasSimpleApproxOn η T) (hηc : ContinuousOn η (Icc 0 T)) (hη0 : η 0=0)
    {D : Set ℂ} (hD : IsCompact D) (hηD : MapsTo η (Icc 0 T) D)
    {g : ℂ → ℂ} (hg : ContinuousOn g D) (hi : InjOn g D)
    (hg0 : g 0=0) (hgH : MapsTo g (D∩H) H)
    (hcollar : ∃ ε>0, ∀ z∈Hbar, ∀ t∈Icc 0 T, dist z (η t)<ε → z∈D)
    (hmono : StrictMonoOn (fun t => fillH ((g ∘ η) '' Icc 0 t)) (Icc 0 T)) :
    ∃ W : ℝ → ℝ, Continuous W ∧ W 0=0 ∧ ∃ s : ℝ → ℝ, s 0=0 ∧ StrictMonoOn s (Icc 0 T) ∧
      ContinuousOn s (Icc 0 T) ∧ ∀ t∈Icc 0 T, fwdHull W (s t)=fillH ((g ∘ η) '' Icc 0 t) := by
  obtain ⟨γ,hγ,hlim⟩ := mapped_simple_approx hη hD hηD hg hi hg0 hgH hcollar
  exact YuanCharacterisation.exists_loewner_of_simpleApprox hT (hg.comp hηc hηD)
    (by simp [Function.comp_def,hη0,hg0]) hmono hγ hlim

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.mapped_loewner_of_simple_approx
