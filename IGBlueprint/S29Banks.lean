import IGBlueprint.S29BanksData
import IGBlueprint.Lenses
import IGBlueprint.Lib.N29_5Link
import IGBlueprint.Lib.N29_6Defs
import IGBlueprint.Lib.N29_6Separation
import IGBlueprint.Lib.N29_6Mesh
import IGBlueprint.Lib.N29_6Early
import IGBlueprint.Lib.N29_6Clip
import IGBlueprint.Lib.N29_6Arms
import IGBlueprint.Lib.N29_6Plain
import IGBlueprint.Lib.N28_1_StationaryWindows
import IGBlueprint.Lib.N25_6SeparatedCuts

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- 29.5. The projection of the open gap is one-to-one, even when
different points of a boundary project to the same physical point. -/
theorem n29_5 {Ω : Type} [MeasurableSpace Ω] (p : Seed) (P : Measure Ω)
    (θ : Fin 2 → ℝ) (h : Ω → PlaneField) (γ : Ω → Fin 2 → Ray)
    (hp : p.good) (hk : p.q < 4) (hg : conicPair p P θ h γ)
    (hd : θ 1 - θ 0 ∈ Ioo 0 (p.r/p.σ)) :
    ∀ᵐ x ∂P,
      let a := sheets p (θ 0) (γ x 0)
      let b := sheets p (θ 1) (γ x 1)
      logPartition (a 0) (b 0) (a 1) := by
  exact Lib.N29_5.n29_5_link p P θ h γ hp hk hg hd

/-- 29.6. The force access is specified by the two incident
circle arcs, in their outward order, starting at the same access. -/
theorem n29_6 (p : Seed) (hp : p.good) (hk : p.q < 4) :
    (∀ᵐ e ∂p.rayLaw, ∀ t, e.freshTip t → e.banksAt t) ∧
    ∀ U m, properData U m → ∀ V, exitWindow V U →
    ∀ᵐ x ∂exitJoint p m V U, ∀ t ≤ x.1.exitTime V, x.1.freshTip t → x.1.banksAt t := by
  open Lib Lib.N23_1 Lib.N22_1 in
  have plane : ∀ᵐ e ∂p.rayLaw, ∀ t, e.freshTip t → e.banksAt t := by
    filter_upwards [(N24_5.planeLaw_rayLaw hp).2.1,
      N28_1StationaryWindows.ae_actual_windows hp hk, (n23_1 p hp hk).1]
      with e he hw ho
    intro t hf
    have hx := Lib.N29_6.separation he.1 he.2.1 hw hf
    have hm := Lib.N29_6.mesh he.1 he.2.1 hw hx
    refine ⟨hx, ?_⟩
    by_cases hr : Lib.N29_6.Repeats e t = ∅
    · exact Or.inl ⟨hr, Lib.N29_6.plain he.1 (ho t) hf hx hm hr⟩
    obtain ⟨a, ha, hsep⟩ := Lib.N29_6.early he.1 (ho t) hr
    obtain ⟨u,v,s,huv,hvt,heq,hinj,hlate,hforce,h₁,h₂⟩ :=
      Lib.N29_6.arms he.1 (ho t) hf hx hm ha hsep
    refine Or.inr ⟨v,u,s,⟨⟨hvt,u,huv,heq⟩,?_⟩,⟨⟨huv,heq⟩,?_⟩,hforce,h₁,h₂⟩
    · intro r hr
      apply le_of_not_gt
      intro h
      obtain ⟨z,hz,hz'⟩ := hr.2
      exact (hlate r h hr.1).2 ⟨z,hz,hz'⟩
    · intro r hr
      apply le_of_not_gt
      intro h
      exact hr.1.ne (hinj ⟨h,hr.1.le.trans hvt.le⟩ ⟨huv,hvt.le⟩ hr.2)
  refine ⟨plane, ?_⟩
  intro U m hu V hv
  obtain ⟨Ω,mΩ,bΩ,nΩ,ν,sν,nν,Φ,g,hΦ,hg,hProb,hLaw,hAC,hRead⟩ :=
    exitFullWitness p hp U V m hu hv
  letI := mΩ
  letI := bΩ
  letI := nΩ
  letI := hProb
  letI : IsProbabilityMeasure (ν.map Φ) :=
    (Measure.isProbabilityMeasure_map_iff hΦ.aemeasurable).2 inferInstance
  have hGen : ∀ᵐ ω ∂ν, (g ω).generated :=
    ae_of_ae_map hg.aemeasurable (hAC.ae_le
      ((N24_5.planeLaw_rayLaw hp).2.1.mono fun _ h => h.1))
  have hSource : ∀ᵐ ω ∂ν, ∀ t ≤ (Φ ω).1.exitTime V,
      (Φ ω).1.freshTip t → (Φ ω).1.banksAt t := by
    filter_upwards [hRead, hGen, ae_of_ae_map hg.aemeasurable (hAC.ae_le plane)]
      with ω hR hG hP
    obtain ⟨i,hi⟩ := hR.2
    rw [hi]
    exact Lib.N29_6.clip hG hP hv i
  rw [← hLaw]
  exact ae_map_continuous_pair_sigmaFinite hΦ.aemeasurable
    (hRead.mono fun _ h => h.1) hSource

end IGBlueprint
