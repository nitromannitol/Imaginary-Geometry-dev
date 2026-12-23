import IGBlueprint.Lib.N61_4FinPot
import InteractingSLE.Foundations.PrimeEnd.Jordan

/-!
# Node 61.4: a boundary set which conformal maps do not see is polar

`polar_of_blind`: let `D` be a Jordan domain and `E` a subset of its boundary which misses one boundary point. If `E` is a null set for
every holomorphic map of the upper half-plane into `D` which is continuous up to the real line, then `E` is polar from `D`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open InteractingSLE
open QuantumZipper (Hbar)
open QuantumZipper.CA

namespace IGBlueprint.Lib.N61_4Fin

open IGBlueprint IGBlueprint.Lib.N52_1Fin

theorem unique_lim {φ ψ : ℂ → ℂ} {K : Set ℂ} (hK : IsCompact K) (hc : ContinuousOn φ K) (hi : InjOn φ K) {l : Filter ℂ} {e ζ : ℂ}
    (h1 : ∀ᶠ w in l, ψ w ∈ K ∧ φ (ψ w) = w) (hl : l ≤ 𝓝 e) (hζ : ζ ∈ K) (he : φ ζ = e) : Tendsto ψ l (𝓝 ζ) := by
  refine hK.le_nhds_of_unique_clusterPt (l := map ψ l) (h1.mono fun w hw => hw.1) fun y hy hcy => ?_
  refine hi hy hζ ?_
  rw [he]
  have h2 : map ψ l ≤ 𝓟 K := by
    rw [le_principal_iff]; exact h1.mono fun w hw => hw.1
  have h3 : Tendsto φ (𝓝 y ⊓ map ψ l) (𝓝 (φ y)) := (hc y hy).mono_left (inf_le_inf_left _ h2)
  have h4 : Tendsto φ (map ψ l) (𝓝 e) := by
    rw [tendsto_map'_iff]
    exact (tendsto_id.mono_left hl).congr' (h1.mono fun w hw => hw.2.symm)
  have : NeBot (𝓝 y ⊓ map ψ l) := hcy
  exact tendsto_nhds_unique h3 (h4.mono_left inf_le_right)

theorem polar_of_blind {D : Set ℂ} (hDo : IsOpen D) (hDc : IsConnected D) (hDb : Bornology.IsBounded D)
    (hJ : LQGMetric.JordanMap.IsJordanCurve (frontier D)) {p₀ : ℂ} (hp₀ : p₀ ∈ frontier D) {E : Set ℂ} (hE : E ⊆ frontier D)
    (hE0 : p₀ ∉ E) (hb : ∀ q : ℂ → ℂ, DifferentiableOn ℂ q H → ContinuousOn q Hc → MapsTo q H D →
      volume {x : ℝ | q x ∈ E} = 0) : Polar D E := by
  obtain ⟨a, ha⟩ := hDc.nonempty
  have hDeq := connectedComponentIn_compl_frontier_eq hDo hDc ha
  have haΓ : a ∈ (frontier D)ᶜ := by rw [← hDeq] at ha; exact connectedComponentIn_subset _ _ ha
  obtain ⟨φ₀, a1, a2, a3, -, a4, a5⟩ := Foundations.Schoenflies.schoenflies_disc hJ haΓ (by rw [hDeq]; exact hDb)
  rw [hDeq] at a4
  obtain ⟨ζ₀, hζ₀, hζp⟩ := (a5.symm ▸ hp₀ : p₀ ∈ φ₀ '' sphere 0 1)
  have hn : ‖ζ₀‖ = 1 := by simpa using hζ₀
  have hz0 : ζ₀ ≠ 0 := fun h => by simp [h] at hn
  -- the chart with the chosen point at `1`
  set φ : ℂ → ℂ := fun w => φ₀ (ζ₀ * w) with hφ
  have mB : ∀ w, ζ₀ * w ∈ closedBall (0 : ℂ) 1 ↔ w ∈ closedBall (0 : ℂ) 1 := fun w => by simp [hn]
  have mb : ∀ w, ζ₀ * w ∈ ball (0 : ℂ) 1 ↔ w ∈ ball (0 : ℂ) 1 := fun w => by simp [hn]
  have ms : ∀ w, ζ₀ * w ∈ sphere (0 : ℂ) 1 ↔ w ∈ sphere (0 : ℂ) 1 := fun w => by simp [hn]
  have b1 : ContinuousOn φ (closedBall 0 1) := a1.comp (by fun_prop) fun w hw => (mB w).2 hw
  have b2 : InjOn φ (closedBall 0 1) := fun x hx y hy h => mul_left_cancel₀ hz0 (a2 ((mB x).2 hx) ((mB y).2 hy) h)
  have b3 : DifferentiableOn ℂ φ (ball 0 1) := a3.comp (by fun_prop) fun w hw => (mb w).2 hw
  have hinv : ∀ w, ζ₀ * (ζ₀⁻¹ * w) = w := fun w => by rw [← mul_assoc, mul_inv_cancel₀ hz0, one_mul]
  have b4 : φ '' ball 0 1 = D := by
    rw [← a4]; ext y; constructor
    · rintro ⟨w, hw, rfl⟩; exact ⟨_, (mb w).2 hw, rfl⟩
    · rintro ⟨w, hw, rfl⟩; exact ⟨ζ₀⁻¹ * w, (mb _).1 (by rwa [hinv]), by simp only [hφ, hinv]⟩
  have b5 : φ '' sphere 0 1 = frontier D := by
    rw [← a5]; ext y; constructor
    · rintro ⟨w, hw, rfl⟩; exact ⟨_, (ms w).2 hw, rfl⟩
    · rintro ⟨w, hw, rfl⟩; exact ⟨ζ₀⁻¹ * w, (ms _).1 (by rwa [hinv]), by simp only [hφ, hinv]⟩
  have b6 : φ 1 = p₀ := by simp only [hφ, mul_one, hζp]
  -- the map of the half-plane and the potential
  set N : Set ℝ := {x : ℝ | φ (QuantumZipper.CA.cayley x) ∈ E} with hN
  have hHH : ∀ z ∈ Hbar, QuantumZipper.CA.cayley z ∈ closedBall (0 : ℂ) 1 := fun z hz => cayley_mem_closedBall hz
  have hN0 : volume N = 0 := by
    refine hb (φ ∘ QuantumZipper.CA.cayley) ?_ ?_ fun z hz => ?_
    · exact b3.comp (differentiableOn_cayley_Hbar.mono fun z (hz : 0 < z.im) => hz.le) fun z hz => cayley_mem_ball hz
    · exact b1.comp continuousOn_cayley_Hbar hHH
    · rw [← b4]; exact ⟨_, cayley_mem_ball hz, rfl⟩
  obtain ⟨V, v1, v2, v3⟩ := exists_pot hN0
  have b2' : InjOn φ (ball 0 1) := b2.mono ball_subset_closedBall
  set e := univalentOPH isOpen_ball b3 b2' with he
  have s1 : ∀ w ∈ D, e.symm w ∈ ball (0 : ℂ) 1 := fun w hw =>
    e.map_target (by rw [he, univalentOPH_target, b4]; exact hw)
  have s2 : ∀ w ∈ D, φ (e.symm w) = w := fun w hw =>
    univalentOPH_apply_symm_apply isOpen_ball b3 b2' (by rw [b4]; exact hw)
  have ne1 : ∀ w ∈ ball (0 : ℂ) 1, w ≠ 1 := by rintro w hw rfl; simp at hw
  have hψ : DifferentiableOn ℂ (cayleyInv ∘ e.symm) D := by
    have hs := differentiableOn_univalentOPH_symm isOpen_ball b3 b2'
    rw [b4] at hs
    exact fun w hw => ((differentiableAt_cayleyInv (ne1 _ (s1 w hw))).comp w
      ((hs w hw).differentiableAt (hDo.mem_nhds hw))).differentiableWithinAt
  have hψm : MapsTo (cayleyInv ∘ e.symm) D QuantumZipper.H := fun w hw => cayleyInv_mem_H (s1 w hw)
  refine ⟨hDo, V ∘ cayleyInv ∘ e.symm, LQGMetric.harmonicOnNhd_comp_holo QuantumZipper.isOpen_H hDo v1 hψ hψm,
    fun w hw => v2 _ (hψm hw), fun p hp => ?_⟩
  obtain ⟨ζ, hζ, hζe⟩ := (b5.symm ▸ hE hp : p ∈ φ '' sphere 0 1)
  have hζ1 : ζ ≠ 1 := by rintro rfl; exact hE0 (by rw [← b6, hζe]; exact hp)
  obtain ⟨x, hx⟩ : ∃ x : ℝ, cayleyInv ζ = x := ⟨(cayleyInv ζ).re, Complex.ext (by simp) (by
    rw [Complex.ofReal_im, im_cayleyInv]
    have : ‖ζ‖ = 1 := by simpa using hζ
    rw [this]; simp)⟩
  have hxH : (x : ℂ) ∈ Hbar := by show (0 : ℝ) ≤ (x : ℂ).im; simp
  have hcx : QuantumZipper.CA.cayley (x : ℂ) = ζ := by
    rw [← hx]; exact cayley_cayleyInv hζ1
  have hxN : x ∈ N := by show φ (QuantumZipper.CA.cayley x) ∈ E; rw [hcx, hζe]; exact hp
  have t1 : Tendsto e.symm (𝓝[D] p) (𝓝 ζ) := unique_lim (isCompact_closedBall 0 1) b1 b2
    (eventually_nhdsWithin_of_forall fun w hw => ⟨ball_subset_closedBall (s1 w hw), s2 w hw⟩) nhdsWithin_le_nhds
    (sphere_subset_closedBall hζ) hζe
  have t2 : Tendsto cayleyInv (𝓝 ζ) (𝓝 (x : ℂ)) := by
    rw [← hx]; exact (differentiableAt_cayleyInv hζ1).continuousAt.tendsto
  exact (v3 x hxN).comp (tendsto_nhdsWithin_iff.2 ⟨t2.comp t1, eventually_nhdsWithin_of_forall fun w hw => hψm hw⟩)

end IGBlueprint.Lib.N61_4Fin
