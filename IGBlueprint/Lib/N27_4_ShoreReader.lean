import IGBlueprint.Lib.N27_4PocketCut
import IGBlueprint.Lib.N27_4CapFacts
import IGBlueprint.Lib.N27_4_DiskAtlas
import InteractingSLE.Foundations.Loewner.CapacityEstimates
import IGBlueprint.Lib.N27_4HeldExit
import IGBlueprint.Lib.N27_4_ShoreCompact
import IGBlueprint.Lib.N27_4_ShoreOpen

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.N27_4CapBoundary IGBlueprint.N27_4HeldCut
open QuantumZipper (Hbar)

theorem shore_reader {Q : Stage} {P f : ℂ → ℂ} {K S : Set ℂ}
    {a b : ℝ → ℂ} {X : ℝ → ℝ} {φ : ℝ → ℝ≥0} {s₀ t₀ t₁ σ : ℝ}
    (h : HeldCut σ Q P f K S a b X φ s₀ t₀ t₁)
    (hd : DifferentiableOn ℂ P H) {E : Set ℂ} {B : ℂ → ℂ} {p : ℂ}
    (hc : IsPreconnected E) (hB : ContinuousOn B E) (hk : MapsTo B E (f '' K))
    (hf : ∀ z ∈ E, ∀ x : ℝ, B z ≠ h.shore x)
    (hne : (B '' E ∩ h.shore '' H).Nonempty)
    (ht : Tendsto B (𝓝[E] p) (𝓝 (h.shore 0))) :
    ∃ L : ℂ → ℂ, MapsTo L E H ∧ (∀ z ∈ E, h.shore (L z) = B z) ∧
      Tendsto L (𝓝[E] p) (𝓝 0) := by
  set W : Set ℂ := {z | z ∈ Hbar ∧ h.shore z ∈ f '' K} with hW
  have hWc : IsCompact W := shore_compact h
  have hcont : ContinuousOn h.shore W := h.shore_cont.mono fun _ hz => hz.1
  have hinj : InjOn h.shore W := h.shore_inj
  have hNc : IsClosed (h.shore '' W) := (hWc.image_of_continuousOn hcont).isClosed
  have hup : ∀ z ∈ E, B z ∈ h.shore '' W → ∃ u ∈ W, u ∈ H ∧ h.shore u = B z := by
    rintro z hz ⟨u, hu, he⟩
    refine ⟨u, hu, ?_, he⟩
    rcases (show 0 ≤ u.im from hu.1).lt_or_eq with h0 | h0
    · exact h0
    · have hre : u = (u.re : ℂ) := Complex.ext (by simp) (by simpa using h0.symm)
      rw [hre] at he
      exact absurd he.symm (hf z hz u.re)
  have hUN : B '' E ⊆ h.shore '' W := by
    haveI : PreconnectedSpace (B '' E) := isPreconnected_iff_preconnectedSpace.1 (hc.image B hB)
    have heqS : (Subtype.val ⁻¹' (h.shore '' W) : Set (B '' E))
        = Subtype.val ⁻¹' (h.shore '' H) := by
      ext ⟨y, z, hz, rfl⟩
      constructor
      · intro hy
        obtain ⟨u, -, huH, he⟩ := hup z hz hy
        exact ⟨u, huH, he⟩
      · rintro ⟨u, huH, he⟩
        refine ⟨u, ⟨le_of_lt (show 0 < u.im from huH), ?_⟩, he⟩
        rw [show h.shore u = B z from he]
        exact hk hz
    have hop : IsOpen (Subtype.val ⁻¹' (h.shore '' W) : Set (B '' E)) := by
      rw [heqS]; exact (shore_open h hd).preimage continuous_subtype_val
    have hu : (Subtype.val ⁻¹' (h.shore '' W) : Set (B '' E)) = univ := by
      refine IsClopen.eq_univ ⟨hNc.preimage continuous_subtype_val, hop⟩ ?_
      obtain ⟨y, hyU, hyO⟩ := hne
      refine ⟨⟨y, hyU⟩, ?_⟩
      rw [heqS]; exact hyO
    intro y hy
    have : (⟨y, hy⟩ : B '' E) ∈ (Subtype.val ⁻¹' (h.shore '' W) : Set (B '' E)) := by
      rw [hu]; exact mem_univ _
    exact this
  set L : ℂ → ℂ := fun z => Function.invFunOn h.shore W (B z) with hL
  have hLz : ∀ z ∈ E, L z ∈ H ∧ h.shore (L z) = B z := by
    intro z hz
    obtain ⟨u, hu, huH, he⟩ := hup z hz (hUN ⟨z, hz, rfl⟩)
    have : L z = u := by
      simp only [hL, ← he]
      exact hinj.leftInvOn_invFunOn hu
    rw [this]; exact ⟨huH, he⟩
  refine ⟨L, fun z hz => (hLz z hz).1, fun z hz => (hLz z hz).2, ?_⟩
  have h0W : (0:ℂ) ∈ W := by
    refine ⟨show (0:ℝ) ≤ (0:ℂ).im by simp, ?_⟩
    rw [h.shore_zero]; exact ⟨_, h.land_mem, rfl⟩
  have hci : ContinuousWithinAt (Function.invFunOn h.shore W) (h.shore '' W) (h.shore 0) := by
    have hall : ContinuousOn (Function.invFunOn h.shore W) (h.shore '' W) := by
      rw [continuousOn_iff_isClosed]
      intro t ht
      refine ⟨h.shore '' (W ∩ t),
        ((hWc.inter_right ht).image_of_continuousOn (hcont.mono inter_subset_left)).isClosed, ?_⟩
      ext y
      constructor
      · rintro ⟨hy, u, hu, rfl⟩
        rw [mem_preimage, hinj.leftInvOn_invFunOn hu] at hy
        exact ⟨⟨u, ⟨hu, hy⟩, rfl⟩, u, hu, rfl⟩
      · rintro ⟨⟨u, ⟨hu, hut⟩, rfl⟩, -⟩
        refine ⟨?_, u, hu, rfl⟩
        rw [mem_preimage, hinj.leftInvOn_invFunOn hu]
        exact hut
    exact hall (h.shore 0) ⟨0, h0W, rfl⟩
  have hBN : Tendsto B (𝓝[E] p) (𝓝[h.shore '' W] (h.shore 0)) :=
    tendsto_nhdsWithin_iff.2 ⟨ht, eventually_mem_nhdsWithin.mono fun z hz => hUN ⟨z, hz, rfl⟩⟩
  have h2 := hci.tendsto.comp hBN
  rwa [hinj.leftInvOn_invFunOn h0W] at h2

end IGBlueprint.Lib.N27_4
