import IGBlueprint.Lib.N4_6PhysicalClosed
import IGBlueprint.Lib.N4_6ForwardCoord

/-! Continuity of the normalized observed future through its opening. The
physical inverse is permitted to have a slit access at the opening itself.
The remaining real contacts are on actual open forward collars. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N4_6NormalizedArc

open IGBlueprint IGBlueprint.Lib.N4_6PhysicalClosed IGBlueprint.Lib.N4_6LaunchGeometry
open IGBlueprint.Lib.N4_6CommonRotation IGBlueprint.Lib.N4_6ForwardCoord
open QuantumZipper (Hbar)

/-- A continuous observed path in a component and its genuine forward
collars has a continuous normalized coordinate, including the opening
recovered from its original access chart. -/
theorem normalized_arc {U : Set ℂ} (hU : IsOpen U) (hUH : U ⊆ QuantumZipper.H)
    {Q : ℂ → ℂ} (hQc : ContinuousOn Q U) {J : Set ℝ}
    (hext : ∀ y ∈ J, ∃ δ > 0, ∃ G : ℂ → ℂ,
      ContinuousOn G (ball (y : ℂ) δ ∩ Hbar) ∧ EqOn G Q (ball (y : ℂ) δ ∩ QuantumZipper.H))
    (hlim : ∀ y ∈ J, Tendsto Q (𝓝[QuantumZipper.H] (y : ℂ)) (𝓝 (realValue Q y : ℂ)))
    {a γ : ℝ≥0 → ℂ} {T : ℝ≥0} (ha : Continuous a) (ha0 : a 0 = 0)
    (haH : MapsTo a (Icc 0 T) Hbar) (hγ : ContinuousOn γ (Icc 0 T))
    (hdom : MapsTo γ (Ioc 0 T) (U ∪ Complex.ofReal '' J))
    {r : ℝ} (hr : 0 < r) {F G : ℂ → ℂ}
    (hFc : ContinuousOn F (ball (0 : ℂ) r ∩ Hbar))
    (hFm : MapsTo F (ball (0 : ℂ) r ∩ QuantumZipper.H) U)
    (hFb : ∀ p : ℝ, (p : ℂ) ∈ ball (0 : ℂ) r → F p ∉ U)
    (hGc : ContinuousOn G (ball (0 : ℂ) r)) (hG0 : G 0 = 0)
    (hGe : EqOn G (Q ∘ F) (ball (0 : ℂ) r ∩ QuantumZipper.H))
    (hγF : ∀ t ∈ Icc 0 T, γ t = F (a t)) :
    let ζ := fun t : ℝ≥0 => if t = 0 then 0 else closedValue Q (γ t)
    ContinuousOn ζ (Icc 0 T) := by
  let ζ := fun t : ℝ≥0 => if t = 0 then 0 else closedValue Q (γ t)
  have hQbar := continuousOn_partial_closed hU hUH hQc hext
  have hζpos : ContinuousOn ζ (Ioc 0 T) := by
    refine (hQbar.comp (hγ.mono Ioc_subset_Icc_self) hdom).congr ?_
    intro t ht
    exact if_neg ht.1.ne'
  change ContinuousOn ζ (Icc 0 T)
  intro t ht
  rcases (show (0 : ℝ≥0) ≤ t from ht.1).eq_or_lt with he | he
  · subst t
    have hsmall : ∀ᶠ t in 𝓝[Icc (0 : ℝ≥0) T] 0, a t ∈ ball (0 : ℂ) r := by
      have h := (ha.continuousAt (x := (0 : ℝ≥0))).tendsto
      rw [ha0] at h
      exact nhdsWithin_le_nhds (h.eventually (ball_mem_nhds _ hr))
    have hnear : ζ =ᶠ[𝓝[Icc (0 : ℝ≥0) T] 0] fun t => G (a t) := by
      filter_upwards [self_mem_nhdsWithin,hsmall] with t ht htr
      by_cases ht0 : t = 0
      · simp [ζ,ht0,ha0,hG0]
      · have ht' : t ∈ Ioc 0 T := ⟨pos_iff_ne_zero.2 ht0,ht.2⟩
        have htH := haH ht
        have hEqγ := hγF t ht
        rw [show ζ t = closedValue Q (γ t) from if_neg ht0]
        rcases (show 0 ≤ (a t).im from htH).eq_or_lt with hreal | hH
        · let p := (a t).re
          have hp : a t = (p : ℂ) := Complex.ext rfl (by simp [hreal.symm])
          have hpr : (p : ℂ) ∈ ball (0 : ℂ) r := hp ▸ htr
          have hnot : γ t ∉ U := by rw [hEqγ,hp]; exact hFb p hpr
          obtain ⟨y,hy,hyγ⟩ := (hdom ht').resolve_left hnot
          have hFy : F p = (y : ℂ) := (congrArg F hp.symm).trans (hEqγ.symm.trans hyγ.symm)
          have hvalue := extension_at_access hUH hFc hFm hGc hGe hpr hFy (hlim y hy)
          haveI : (𝓝[QuantumZipper.H] (y : ℂ)).NeBot := IGBlueprint.Lib.N4_5X.nhdsWithin_QH_neBot y
          rw [← hyγ,hp,closedValue,if_neg (by change ¬ 0 < (y : ℂ).im; simp),
            Tendsto.limUnder_eq (hlim y hy),hvalue]
        · have h := hFm ⟨htr,hH⟩
          have hγH : γ t ∈ QuantumZipper.H := hEqγ.symm ▸ hUH h
          rw [closedValue,if_pos hγH,hEqγ]
          exact (hGe ⟨htr,hH⟩).symm
    have hGc0 := (hGc _ (mem_ball_self hr)).continuousAt (ball_mem_nhds _ hr)
    have hGc' : ContinuousAt G (a 0) := ha0.symm ▸ hGc0
    have h := (hGc'.comp ha.continuousAt).continuousWithinAt (s := Icc 0 T)
    have he0 : ζ 0 = G (a 0) := by simp [ζ,ha0,hG0]
    exact h.congr_of_eventuallyEq hnear he0
  · have ht' : t ∈ Ioc 0 T := ⟨he,ht.2⟩
    have hEq : 𝓝[Icc (0 : ℝ≥0) T] t = 𝓝[Ioc (0 : ℝ≥0) T] t := by
      have hset : Ioc (0 : ℝ≥0) T = Ioi 0 ∩ Icc 0 T := by ext z; simp only [mem_Ioc,mem_inter_iff,mem_Ioi,mem_Icc]; exact ⟨fun h => ⟨h.1,h.1.le,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩
      rw [hset,nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (Ioi_mem_nhds he))]
    exact (show Tendsto ζ (𝓝[Icc (0 : ℝ≥0) T] t) (𝓝 (ζ t)) by rw [hEq]; exact (hζpos t ht').tendsto)

end IGBlueprint.Lib.N4_6NormalizedArc
