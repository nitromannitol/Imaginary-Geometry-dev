import IGBlueprint.Lib.N21_2FinPush
import IGBlueprint.Lib.N25_6WindowReadMeas
import IGBlueprint.Lib.N73_1FinSym
import IGBlueprint.S76QuantumData

/-!
# Words for the numbered statements of Section 12 (text §12, "Matching through contacts")

* `LocRem Ω c`: `c` is locally removable in `Ω`, in the strong form which Lemma 12.1 proves and Sections 14 to
  17 use; `LocRemHomeo Ω c`: the weaker property which the text defines, and which is all that 12.2 needs.
* `Weld`, `Weldable`: the "configuration" of §12.2.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Anc

/-! ## Local removability -/

/-- `c` is **locally removable** in `Ω`: on every open patch `U ⊆ Ω`, a map which is continuous on `U`, and
holomorphic and injective on `U ∖ c`, is holomorphic and injective on `U`. (Text 12.1, second and third
sentence.) -/
def LocRem (Ω c : Set ℂ) : Prop :=
  ∀ U ⊆ Ω, IsOpen U → ∀ S : ℂ → ℂ, ContinuousOn S U → DifferentiableOn ℂ S (U \ c) → InjOn S (U \ c) →
    DifferentiableOn ℂ S U ∧ InjOn S U

/-- The definition of the text: "a homeomorphism on any open patch, conformal off the set there, is conformal
throughout the patch". (A continuous injective map of an open set of the plane is a homeomorphism onto its
open image.) -/
def LocRemHomeo (Ω c : Set ℂ) : Prop :=
  ∀ U ⊆ Ω, IsOpen U → ∀ S : ℂ → ℂ, ContinuousOn S U → InjOn S U → DifferentiableOn ℂ S (U \ c) →
    DifferentiableOn ℂ S U

theorem LocRem.homeo {Ω c : Set ℂ} (h : LocRem Ω c) : LocRemHomeo Ω c :=
  fun U hU ho S hS hi hd => (h U hU ho S hS hd (hi.mono sdiff_subset)).1

/-- A smaller domain, and a part of the set. (No closedness is needed.) -/
theorem LocRem.mono {Ω Ω' c c' : Set ℂ} (h : LocRem Ω c) (hΩ : Ω' ⊆ Ω) (hc : c' ⊆ c) : LocRem Ω' c' :=
  fun U hU ho S hS hd hi => h U (hU.trans hΩ) ho S hS (hd.mono (sdiff_subset_sdiff_right hc))
    (hi.mono (sdiff_subset_sdiff_right hc))

/-- Two sets, the second relatively closed. With `LocRem.mono` this covers finite unions of parts of curves
(frontiers in Section 17). -/
theorem LocRem.union {Ω c c' : Set ℂ} (h : LocRem Ω c) (h' : LocRem Ω c') (hc : IsClosed c') :
    LocRem Ω (c ∪ c') := by
  intro U hU ho S hS hd hi
  have he : (U \ c') \ c = U \ (c ∪ c') := by rw [sdiff_sdiff, union_comm]
  obtain ⟨h1, h2⟩ := h (U \ c') (sdiff_subset.trans hU) (ho.sdiff hc) S (hS.mono sdiff_subset)
    (by rwa [he]) (by rwa [he])
  exact h' U hU ho S hS h1 h2

/-- Injectivity passes to the whole patch if the closed set has no interior: the open mapping argument at the
end of the proof of 12.1. -/
theorem injOn_of_dense {U c : Set ℂ} (ho : IsOpen U) (hcl : IsClosed c) (hc : interior c = ∅)
    {S : ℂ → ℂ} (hd : DifferentiableOn ℂ S U) (hi : InjOn S (U \ c)) : InjOn S U := by
  have off : ∀ O : Set ℂ, IsOpen O → O.Nonempty → (O \ c).Nonempty := by
    intro O hO hn
    by_contra h
    have h1 : O ⊆ interior c := interior_maximal (fun x hx => by
      by_contra hxc; exact h ⟨x, hx, hxc⟩) hO
    rw [hc] at h1
    exact hn.ne_empty (subset_empty_iff.1 h1)
  have opn : ∀ O ⊆ U, IsOpen O → IsOpen (S '' O) := by
    intro O hOU hO
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨p, hp, rfl⟩
    rcases (hd.analyticAt (ho.mem_nhds (hOU hp))).eventually_constant_or_nhds_le_map_nhds with h | h
    · exfalso
      obtain ⟨W, hW, hWo, hpW⟩ := mem_nhds_iff.1 (inter_mem h (ho.mem_nhds (hOU hp)))
      obtain ⟨x, hx⟩ := off W hWo ⟨p, hpW⟩
      obtain ⟨y, hy, hyx⟩ := (infinite_of_mem_nhds x ((hWo.sdiff hcl).mem_nhds hx)).nontrivial.exists_ne x
      exact hyx (hi ⟨(hW hy.1).2, hy.2⟩ ⟨(hW hx.1).2, hx.2⟩ ((hW hy.1).1.trans (hW hx.1).1.symm))
    · exact h (image_mem_map (hO.mem_nhds hp))
  -- the values off `c` are dense among the values
  have dns : ∀ O ⊆ U, IsOpen O → ∀ A, IsOpen A → (A ∩ S '' O).Nonempty → (A ∩ S '' (O \ c)).Nonempty := by
    rintro O hOU hO A hA ⟨_, hA1, p, hp, rfl⟩
    have h1 : IsOpen (O ∩ S ⁻¹' A) := (hd.continuousOn.mono hOU).isOpen_inter_preimage hO hA
    obtain ⟨x, hx, hxc⟩ := off _ h1 ⟨p, hp, hA1⟩
    exact ⟨S x, hx.2, x, ⟨hx.1, hxc⟩, rfl⟩
  intro p hp q hq hpq
  by_contra hne
  obtain ⟨V, V', hV, hV', hpV, hqV, hdis⟩ := t2_separation hne
  have o1 := opn (V ∩ U) inter_subset_right (hV.inter ho)
  have o1' := opn ((V ∩ U) \ c) (sdiff_subset.trans inter_subset_right) ((hV.inter ho).sdiff hcl)
  have o2 := opn (V' ∩ U) inter_subset_right (hV'.inter ho)
  obtain ⟨v, hv, hv'⟩ := dns (V ∩ U) inter_subset_right (hV.inter ho) _ o2
    ⟨S p, ⟨q, ⟨hqV, hq⟩, hpq.symm⟩, p, ⟨hpV, hp⟩, rfl⟩
  obtain ⟨_, ⟨x, hx, rfl⟩, y, hy, hyx⟩ := dns (V' ∩ U) inter_subset_right (hV'.inter ho) _ o1' ⟨v, hv', hv⟩
  have := hi ⟨hx.1.2, hx.2⟩ ⟨hy.1.2, hy.2⟩ hyx.symm
  subst this
  exact disjoint_left.1 hdis hx.1.1 hy.1.1

theorem LocRem.empty (Ω : Set ℂ) : LocRem Ω ∅ :=
  fun U _ _ S _ hd hi => by rw [sdiff_empty] at hd hi; exact ⟨hd, hi⟩

/-- An isolated point is removable ("isolated removability of the tip", Section 17). -/
theorem LocRem.point (Ω : Set ℂ) (p : ℂ) : LocRem Ω {p} := by
  intro U _ ho S hS hd hi
  have h1 : DifferentiableOn ℂ S U := by
    by_cases hp : p ∈ U
    · exact (Complex.differentiableOn_compl_singleton_and_continuousAt_iff (ho.mem_nhds hp)).1
        ⟨hd, hS.continuousAt (ho.mem_nhds hp)⟩
    · rwa [sdiff_singleton_eq_self hp] at hd
  exact ⟨h1, injOn_of_dense ho isClosed_singleton (interior_singleton p) h1 hi⟩

/-- The word is not empty: an open set which is not empty is not removable. -/
theorem not_locRem_of_isOpen {Ω c : Set ℂ} (hc : IsOpen c) (hn : c.Nonempty) (h : c ⊆ Ω) : ¬ LocRem Ω c := by
  intro hr
  obtain ⟨p, hp⟩ := hn
  have h1 := (hr c h hc (fun _ => 0) continuousOn_const (differentiableOn_const 0) (by simp)).2
  obtain ⟨y, hy, hyp⟩ := (infinite_of_mem_nhds p (hc.mem_nhds hp)).nontrivial.exists_ne p
  exact hyp (h1 hy hp rfl)

end MoT.Anc
