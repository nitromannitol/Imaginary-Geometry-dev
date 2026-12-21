import IGBlueprint.Lib.N4_1Seg

set_option autoImplicit false
noncomputable section
open Set Topology Filter
open scoped NNReal
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib

/-- Relative compact-neighborhood containment through a finite first
edge hit. The ambient path may subsequently leave that neighborhood. -/
theorem first_hit_within {X : Type*} [TopologicalSpace X] {F E D : Set X}
    (hF : IsClosed F) (hE : IsClosed E) (hEF : E⊆F)
    (hloc : ∀ p∈F,p∉E→∃ O : Set X,IsOpen O ∧ p∈O ∧ O∩D⊆F)
    {a : ℝ≥0→X} (ha : Continuous a) (hD : ∀ t,a t∈D)
    (h0 : a 0∈F) (h0E : a 0∉E) {S : ℝ≥0} (hS : a S∉F) :
    let T := sInf {t|a t∈E}
    0<T ∧ T<S ∧ a T∈E ∧ (∀ t<T,a t∉E) ∧ ∀ t≤T,a t∈F := by
  let W := ⋃₀ {O : Set X|IsOpen O ∧ O∩D⊆F}
  have hWo : IsOpen W := isOpen_sUnion fun O hO=>hO.1
  have hWF : W∩D⊆F := by
    rintro p ⟨⟨O,hO,hpO⟩,hpD⟩
    exact hO.2 ⟨hpO,hpD⟩
  have hkeep {t : ℝ≥0} (h : ∀ u≤t,a u∉E) : a t∈F := by
    let K := a '' Icc 0 t
    have hp : IsPreconnected K := isPreconnected_Icc.image _ ha.continuousOn
    have hKD : K⊆D := by rintro _ ⟨u,hu,rfl⟩;exact hD u
    have hsub : K⊆W∪Fᶜ := by
      rintro _ ⟨u,hu,rfl⟩
      by_cases huF : a u∈F
      · obtain ⟨O,hOo,huO,hOF⟩ := hloc _ huF (h u hu.2)
        exact Or.inl ⟨O,⟨hOo,hOF⟩,huO⟩
      · exact Or.inr huF
    have hdisj : K∩(W∩Fᶜ)=∅ := by
      ext p
      exact ⟨fun ⟨hpK,hpW,hpF⟩=>hpF (hWF ⟨hpW,hKD hpK⟩),fun hp=>hp.elim⟩
    rcases (isPreconnected_iff_subset_of_disjoint.1 hp) W Fᶜ hWo hF.isOpen_compl hsub hdisj with hW|hFc
    · exact hWF ⟨hW ⟨t,⟨zero_le,le_rfl⟩,rfl⟩,hD _⟩
    · exact False.elim (hFc ⟨0,⟨le_rfl,zero_le⟩,rfl⟩ h0)
  let B := {t|a t∈E}
  have hB : B.Nonempty := by
    by_contra h
    exact hS (hkeep (fun u hu huE=>h ⟨u,huE⟩))
  have hb : BddBelow B := ⟨0,fun _ _=>zero_le⟩
  have hBc : IsClosed B := hE.preimage ha
  let T := sInf B
  have hTE : a T∈E := hBc.csInf_mem hB hb
  have hT0 : 0<T := bot_lt_iff_ne_bot.mpr (fun h=>h0E (by simpa [show T=0 from h] using hTE))
  have hp (u : ℝ≥0) (hu : u<T) : a u∉E := fun h=>hu.not_ge (csInf_le hb h)
  have hTF : T<S := by
    by_contra! h
    rcases h.eq_or_lt with he|hlt
    · exact hS (hEF (he ▸ hTE))
    · exact hS (hkeep (fun u hu=>hp u (hu.trans_lt hlt)))
  refine ⟨hT0,hTF,hTE,hp,?_⟩
  intro u hu
  rcases hu.eq_or_lt with he|hlt
  · exact he.symm ▸ hEF hTE
  · exact hkeep (fun v hv=>hp v (hv.trans_lt hlt))

end IGBlueprint.Lib.N25_6
