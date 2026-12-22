import IGBlueprint.Lib.N27_1Pieces
import IGBlueprint.Lib.N25_6GroundedRepresentative
import IGBlueprint.Lib.N22_1SeamCutoffs
import IGBlueprint.Lib.N22_1RepShift
import IGBlueprint.Lib.N26_2Hvalue

/-! # Node 27.1, piece 9.01: the mean at an early cut has the bank values of the ray -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1.Q025

open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 N25_6
open TipCut
open N22_1 InteractingSLE.GFF
open RefLaw RefScale RefSucc
open InteractingSLE.Chart (pullField)
open N25_2

namespace Items

/-- A harmonic representative on an open set can be replaced by the point values. -/
theorem hvalue_of_rep {U : Window} {M : Fld U} {A : Set ℂ} (hA : IsOpen A) (hAU : A ⊆ points U)
    {g : ℂ → ℝ} (hg : Harmonic A g) (hM : Represents M A g) :
    Harmonic A (hvalue M) ∧ Represents M A (hvalue M) ∧ EqOn (hvalue M) g A := by
  have he : EqOn (hvalue M) g A := fun z hz => N26_2.hvalue_eq hA hAU hg hM hz
  refine ⟨fun z hz => ?_, fun φ hφ => ?_, he⟩
  · exact (InnerProductSpace.harmonicAt_congr_nhds
      (he.eventuallyEq_of_mem (hA.mem_nhds hz))).2 (hg z hz)
  · rw [hM φ hφ]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    by_cases hz : z ∈ A
    · show g z * φ z = hvalue M z * φ z
      rw [he hz]
    · have h0 : φ z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz (hφ h)
      show g z * φ z = hvalue M z * φ z
      rw [h0, mul_zero, mul_zero]

/-- An odd harmonic extension tends to zero at the diameter. -/
theorem odd_tendsto_zero {r : ℝ} {u : ℂ → ℝ} (hu : oddAcross r u) {t : ℝ}
    (ht : t ∈ Ioo (-r) r) : Tendsto u (𝓝[halfDisk r] (t:ℂ)) (𝓝 0) := by
  obtain ⟨v, hv, he, ho⟩ := hu
  have htb : (t:ℂ) ∈ ball (0:ℂ) r := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
    exact abs_lt.2 ht
  have h0 : v t = 0 := by
    have h := ho t htb
    have hs : star (t:ℂ) = t := Complex.conj_ofReal t
    rw [hs] at h
    linarith
  have hc : Tendsto v (𝓝 (t:ℂ)) (𝓝 0) := by
    have h := (hv t htb).1.continuousAt.tendsto
    rwa [h0] at h
  exact (hc.mono_left nhdsWithin_le_nhds).congr' (eventually_nhdsWithin_of_forall he)

section
variable {k : ℝ} {U V : Window} {m : ℂ → ℝ} {J : Measure (ExitPair U)}
  {τ : PlaneRay → ℝ}

theorem earlyHeight (hk : flowing k) (hu : U = ⊤ ∨ properData U m)
    {x : ExitPair U} {q : ℚ} {M : Fld U}
    (h : ExitReg U x.1 (q:ℝ))
    (hm : actualMean k m (fun _ => (q:ℝ)) x M)
    (hbanks : x.1.hasBanks (Seed.flow k 0 0) q)
    {r : ℝ} {g : ℂ → ℂ}
    (hb : bankChart (points U \ x.1.trace q) r g)
    (hc : IsCompact (closure (g '' halfDisk r)))
    (hi : closure (g '' halfDisk r) ⊆ points U) :
    Harmonic (points U \ x.1.trace q) (hvalue M) ∧
    Represents M (points U \ x.1.trace q) (hvalue M) ∧
    ∀ t ∈ Ioo (-r) r, Tendsto
      (fun z => hvalue M (g z) - x.1.mean (Seed.flow k 0 0) q (g z))
      (𝓝[halfDisk r] (t:ℂ)) (𝓝 0) := by
  have hK : IsCompact (x.1.trace q) := h.2.1
  have hKU : x.1.trace q ⊆ points U := h.2.2.1
  have hopen : IsOpen (points U \ x.1.trace q) := U.isOpen.sdiff hK.isClosed
  by_cases hT : U = ⊤
  · have hm' : Represents M (points (remWin (fun _ => (q:ℝ)) x))
        (x.1.mean (Seed.flow k 0 0) q) := by
      simpa only [actualMean, if_pos hT] using hm
    have hp : points (remWin (fun _ => (q:ℝ)) x) = points U \ x.1.trace q := hopen.interior_eq
    rw [hp] at hm'
    have hh : Harmonic (points U \ x.1.trace q) (x.1.mean (Seed.flow k 0 0) q) :=
      hbanks.1.mono fun z hz => hz.2
    obtain ⟨h1, h2, h3⟩ := hvalue_of_rep hopen sdiff_subset hh hm'
    refine ⟨h1, h2, fun t _ => ?_⟩
    refine tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun z hz => ?_)
    show (0:ℝ) = hvalue M (g z) - x.1.mean (Seed.flow k 0 0) q (g z)
    rw [h3 (hb.2.2.2.1 hz), sub_self]
  · have hU : properData U m := hu.resolve_left hT
    have hm' : x.1.grounded (Seed.flow k 0 0) m q M := by
      simpa only [actualMean, if_neg hT] using hm
    let A : Window := ⟨points U \ x.1.trace q, hopen⟩
    have hAU : A ≤ U := fun z hz => hz.1
    obtain ⟨b, hb0, hbU⟩ := (hK.union hc).exists_thickening_subset_open U.isOpen
      (union_subset hKU hi)
    obtain ⟨ψ, hψ, hone, -⟩ := exists_supported_seam_plateau (hK.union hc)
      (subset_union_left (s := x.1.trace q)) (half_pos hb0) (half_lt_self hb0) hbU
    obtain ⟨u, hu1, hu2, hu3, -⟩ := grounded_common_banks (A := A) (Seed.flow k 0 0) q
      hU.1.1 hU.1.2 hAU rfl hU.2.2.2.2 hK hKU hψ hm'
    have hodd : oddAcross r ((u - x.1.mean (Seed.flow k 0 0) q) ∘ g) :=
      hu3 hb fun z hz => hone (self_subset_thickening (half_pos hb0) _
        (Or.inr (subset_closure hz)))
    obtain ⟨h1, h2, h3⟩ := hvalue_of_rep (A := points A) hopen sdiff_subset hu1 hu2
    refine ⟨h1, h2, fun t ht => ?_⟩
    refine (odd_tendsto_zero hodd ht).congr' (eventually_nhdsWithin_of_forall fun z hz => ?_)
    show u (g z) - x.1.mean (Seed.flow k 0 0) q (g z) =
      hvalue M (g z) - x.1.mean (Seed.flow k 0 0) q (g z)
    rw [h3 (hb.2.2.2.1 hz)]

end

end Items

end IGBlueprint.Lib.N27_1.Q025
