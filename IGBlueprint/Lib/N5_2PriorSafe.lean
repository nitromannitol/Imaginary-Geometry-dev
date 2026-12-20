import IGBlueprint.Lib.N5_2PocketSafe
import IGBlueprint.Lib.N5_2L

set_option autoImplicit false
noncomputable section
open Set Filter Topology

namespace IGBlueprint.Lib.N5_2
open IGBlueprint IGBlueprint.Lib.N5_2L

/-- A path beginning at a genuine base point remains in the incident
pocket or on its base until its first actual holder contact. -/
theorem prior_safe {p : Pocket} {c b : Curve} (hp : p.ofChord c) {y t : ℝ}
    (hy : realPt y∈p.base) (hb0 : b.start=pt 0) (hb : b.trace⊆closure half)
    (ht : t∈Ioc (0:ℝ) 1)
    (havoid : ∀ r∈Ico 0 t,translate (y:ℂ) (b.run r)∉c.trace) :
    ∀ r∈Ico 0 t,translate (y:ℂ) (b.run r)∈onSphere p.dom∪p.base := by
  let J := Ico (0:ℝ) t
  have hJ : IsPreconnected J := isPreconnected_Ico
  letI : PreconnectedSpace J := isPreconnected_iff_preconnectedSpace.mp hJ
  let f : J→closure half := fun r=>⟨b.run r, hb ⟨r,⟨r.2.1,r.2.2.le.trans ht.2⟩,rfl⟩⟩
  have hf : Continuous f := ((N17_2Window.continuous_run b).comp continuous_subtype_val).subtype_mk _
  let V : Set (closure half) := {z|translate (y:ℂ) z.val∈onSphere p.dom∪p.base}
  have hV : IsOpen V := translated_safe_open hp y
  have hS : IsPreconnected (range f) := isPreconnected_range hf
  have h0 : (range f∩V).Nonempty := by
    let r : J := ⟨0,⟨le_rfl,ht.1⟩⟩
    refine ⟨f r,mem_range_self _,?_⟩
    change translate (y:ℂ) (b.run 0)∈onSphere p.dom∪p.base
    rw [show b.run 0=b.start from rfl,hb0]
    have he : translate (y:ℂ) (pt 0)=realPt y := by change pt (0+(y:ℂ))=pt (y:ℂ); rw [zero_add]
    exact Or.inr (he.symm ▸ hy)
  have hcl : closure V⊆{z : closure half | translate (y:ℂ) z.val∈closure (onSphere p.dom)} := by
    apply closure_minimal
    · intro z hz
      exact (union_subset subset_closure (N6_6Region.base_closure hp)) (show translate (y:ℂ) z.val∈onSphere p.dom∪p.base from hz)
    · exact isClosed_closure.preimage ((N5_2.continuous_translate _).comp continuous_subtype_val)
  have hsub : range f⊆V := hS.subset_of_closure_inter_subset hV h0 (fun z hz=>by
    obtain ⟨r,hr⟩ := hz.2
    have h := hcl hz.1
    rcases N6_6Region.closed_cases hp h with h|h|⟨u,hu,he⟩
    · exact Or.inl h
    · exact Or.inr h
    · exfalso
      apply havoid r r.2
      have hh : translate (y:ℂ) (b.run r)=c.run u := by change translate (y:ℂ) (f r).val=c.run u; rw [hr]; exact he.symm
      exact ⟨u,⟨hp.1.trans hu.1,hu.2.trans hp.2.2.1⟩,hh.symm⟩)
  intro r hr
  exact hsub (mem_range_self (⟨r,hr⟩:J))

end IGBlueprint.Lib.N5_2
