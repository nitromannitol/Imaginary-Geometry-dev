import IGBlueprint.Lib.N72_8FinTsnDefs

/-!
# Node 72.8, `TubeExists`: one tube at a time

`TubeOne`: for one pair `S ⊆ N` there is a tube. `tubeExists_of`: then countably many tubes are enough. For each pair of finite unions of sets of a countable basis which has a tube, one
tube is chosen.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Tsn.Tte

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N72_8Fin

/-- The window of the tube covers the open set `M`. -/
def Covers (τ : Tube) (M : Set ℂ) : Prop := M ∩ H ⊆ τ.ψ '' points τ.V ∧ ∀ x : ℝ, (x : ℂ) ∈ M → ∃ y ∈ τ.J, τ.ψ y = x ∧ ∃ r > 0, H ∩ ball (y : ℂ) r ⊆ points τ.V

/-- **One tube for one pair.** The image of the closed half-plane lies in a compact part of `N`. -/
def TubeOne : Prop := ∀ S N : Set ℂ, IsCompact S → IsConnected S → (0 : ℂ) ∈ S → S ⊆ {z | 0 ≤ z.im} → IsConnected Sᶜ → IsOpen N → S ⊆ N →
  ∃ τ : Tube, τ.Good ∧ (∃ K : Set ℂ, IsCompact K ∧ K ⊆ N ∧ ∀ z : ℂ, 0 ≤ z.im → τ.ψ z ∈ K) ∧ ∃ M : Set ℂ, IsOpen M ∧ S ⊆ M ∧ Covers τ M

/-- Finite unions of sets of a countable basis. -/
def Fun : Set (Set ℂ) := sUnion '' {s | s.Finite ∧ s ⊆ TopologicalSpace.countableBasis ℂ}

theorem fun_countable : Fun.Countable := (Set.countable_ofPred_finite_subset (TopologicalSpace.countable_countableBasis ℂ)).image _

theorem exists_fun {K O : Set ℂ} (hK : IsCompact K) (hO : IsOpen O) (h : K ⊆ O) : ∃ P ∈ Fun, IsOpen P ∧ K ⊆ P ∧ P ⊆ O := by
  have hB := TopologicalSpace.isBasis_countableBasis ℂ
  have h1 : ∀ z ∈ K, ∃ B ∈ TopologicalSpace.countableBasis ℂ, z ∈ B ∧ B ⊆ O := fun z hz => hB.exists_subset_of_mem_open (h hz) hO
  choose! B hB1 hB2 hB3 using h1
  obtain ⟨t, ht, hc⟩ := hK.elim_nhds_subcover B fun z hz => (hB.isOpen (hB1 z hz)).mem_nhds (hB2 z hz)
  refine ⟨⋃₀ (B '' (t : Set ℂ)), ⟨_, ⟨t.finite_toSet.image _, ?_⟩, rfl⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩; exact hB1 z (ht z hz)
  · refine isOpen_sUnion ?_
    rintro _ ⟨z, hz, rfl⟩; exact hB.isOpen (hB1 z (ht z hz))
  · intro z hz
    obtain ⟨i, hi, h2⟩ := mem_iUnion₂.1 (hc hz)
    exact ⟨B i, ⟨i, hi, rfl⟩, h2⟩
  · rintro z ⟨_, ⟨i, hi, rfl⟩, h2⟩
    exact hB3 i (ht i hi) h2

/-- **Countably many tubes are enough.** -/
theorem tubeExists_of (h : TubeOne) : TubeExists := by
  let Q : Set ℂ × Set ℂ → Tube → Prop := fun a τ => τ.Good ∧ (∀ z : ℂ, 0 ≤ z.im → τ.ψ z ∈ a.2) ∧ Covers τ a.1
  let I : Set (Set ℂ × Set ℂ) := {a | a ∈ Fun ×ˢ Fun ∧ ∃ τ, Q a τ}
  have hI : I.Countable := (fun_countable.prod fun_countable).mono fun a ha => ha.1
  have hne : Nonempty Tube := by
    by_contra hcon
    have := h {0} univ isCompact_singleton isConnected_singleton rfl (by rintro _ rfl; simp)
      ⟨⟨1, by simp⟩, (isConnected_compl_singleton_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num) 0).isPreconnected⟩ isOpen_univ (subset_univ _)
    exact hcon ⟨this.choose⟩
  let f : Set ℂ × Set ℂ → Tube := fun a => Classical.epsilon (Q a)
  have hf : ∀ a ∈ I, Q a (f a) := fun a ha => Classical.epsilon_spec ha.2
  refine ⟨f '' I, hI.image _, ?_, fun S N hS hSc h0 hSH hSC hN hSN => ?_⟩
  · rintro _ ⟨a, ha, rfl⟩; exact (hf a ha).1
  · obtain ⟨τ, hτ, ⟨K, hK, hKN, hτK⟩, M, hM, hSM, hc⟩ := h S N hS hSc h0 hSH hSC hN hSN
    obtain ⟨P, hP, hPo, hSP, hPM⟩ := exists_fun hS hM hSM
    obtain ⟨R, hR, -, hKR, hRN⟩ := exists_fun hK hN hKN
    have ha : (P, R) ∈ I := ⟨⟨hP, hR⟩, τ, hτ, fun z hz => hKR (hτK z hz), fun z hz => hc.1 ⟨hPM hz.1, hz.2⟩, fun x hx => hc.2 x (hPM hx)⟩
    obtain ⟨-, k1, k2, k3⟩ := hf _ ha
    exact ⟨_, ⟨_, ha, rfl⟩, fun z hz => hRN (k1 z hz), P, hPo, hSP, k2, k3⟩

end IGBlueprint.Lib.N72_8Fin.Tsn.Tte
