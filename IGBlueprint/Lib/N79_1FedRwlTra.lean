import IGBlueprint.Lib.N79_1FedRwlCht
import IGBlueprint.Lib.N79_1FedRwdSml
import IGBlueprint.Lib.N59_2FinBase

/-!
# `LinePart` of node 79.1: the two traces near a contact

`traces`: let a piece of the simple curve `K` about the time `σ`, read by the inverse of `Φ`, be an arc of the simple curve `N` of the closed half disc. Then near
`K σ` the trace of `K` is the image of the trace of `N`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N79_1FedRwl

attribute [-instance] curveTopology

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N79_1FedRwf (Inner)
open IGBlueprint.Lib.N79_1FedRwd (near_arc)

variable {Φ : ℂ → ℂ} {a : ℂ → ℝ} {c ε c₁ ε₁ x₀ δ : ℝ}

theorem read_cont {Υ : ℂ → ℂ} {B : Set ℂ} (hB : IsOpen B) (h : ContinuousOn Υ B) : ContinuousOn (fun x : Sph => pt (Υ (value x))) (pt '' B) := by
  rintro _ ⟨z, hz, rfl⟩
  exact (OnePoint.continuousAt_coe.2 (OnePoint.continuous_coe.continuousAt.comp (f := fun z => Υ z) (h.continuousAt (hB.mem_nhds hz)))).continuousWithinAt

theorem traces (I : Inner Φ a c ε) (hF : Fit Φ a c ε c₁ ε₁ x₀ δ) {K N : Curve} (hK : K.Simple) (hN : N.Simple)
    (hNt : N.trace ⊆ pt '' {ζ : ℂ | 0 ≤ ζ.im ∧ ‖ζ + c‖ ≤ ε}) {x₁ σ u v : ℝ} (hx : |x₁ + c| < ε) (hσ : K.run σ = pt (Φ x₁))
    (hu : 0 ≤ u) (huσ : u < σ) (hσv : σ < v) (hv : v ≤ 1) (hR : N79_1Fed.Runs (back Φ c ε) x₀ δ K N u v) :
    ∃ O ∈ 𝓝 (Φ x₁), ∀ z ∈ O, pt z ∈ K.trace ↔ ∃ ζ : ℂ, 0 ≤ ζ.im ∧ ‖ζ + c‖ < 2 * ε ∧ pt ζ ∈ N.trace ∧ z = Φ ζ := by
  have hε := I.pos
  have hx2 : ‖(x₁ : ℂ) + c‖ < 2 * ε := real_big (by linarith)
  obtain ⟨hR1, hR2⟩ := hR
  set Υ := back Φ c ε with hΥ
  set m : Sph → Sph := fun x => pt (Υ (value x)) with hm
  set A := K.part u v with hA
  have huv := huσ.trans hσv
  have hAt : A.trace = K.run '' Icc u v := N15_1.trace_part K hu huv.le hv
  have hAs : A.Simple := N4_5B.simple_part hK hu huv hv
  have hAb : A.trace ⊆ pt '' ball (x₀ : ℂ) δ := by
    rw [hAt]; rintro _ ⟨s, hs, rfl⟩
    obtain ⟨z, hz, -, e⟩ := hR1 s hs
    exact ⟨z, hz, e.symm⟩
  have hmc : ContinuousOn m A.trace := (read_cont isOpen_ball hF.cht.diff.continuousOn).mono hAb
  have hmi : InjOn m A.trace := fun p hp p' hp' h => by
    obtain ⟨z, hz, rfl⟩ := hAb hp
    obtain ⟨z', hz', rfl⟩ := hAb hp'
    rw [hF.cht.inj hz hz' (OnePoint.coe_injective h)]
  have hAc : IsCompact A.trace := N4_1.isCompact_trace A
  set R := A.map m with hRd
  have hRs : R.Simple := N59_2Fin.simple_map' hAc hAs subset_rfl hmc hmi
  obtain ⟨φ, hφ, hrun⟩ := N62_7Fin.map_clock hAs hmc
  have hRt : R.trace = m '' A.trace := by
    have h1 : ContinuousOn (fun s => m (A.run s)) (Icc 0 1) := hmc.comp (N17_2Window.continuous_run A).continuousOn fun s hs => ⟨s, hs, rfl⟩
    rw [hRd, show A.map m = Curve.ofFun fun s => m (A.run s) from rfl, N5_2.trace_ofFun h1]
    show _ = m '' (A.run '' _)
    rw [image_image]
  obtain ⟨p, hp, r, hr, hRN⟩ := id hR2
  have hRNt : R.trace ⊆ N.trace := by
    rw [← hRN, N15_1.trace_part N hp.1 hr.1 hr.2]
    exact image_mono (Icc_subset_Icc hp.1 hr.2)
  have hσA : pt (Φ x₁) ∈ A.trace := by rw [hAt]; exact ⟨σ, ⟨huσ.le, hσv.le⟩, hσ⟩
  have hmx : m (pt (Φ x₁)) = pt x₁ := congrArg pt (back_left I hx2)
  -- the contact is an inner point of the arc
  have hend : ∀ s ∈ Icc (0:ℝ) 1, s ≠ σ → s ∈ Icc u v → m (K.run s) ≠ pt x₁ := fun s hs hne hs' h => by
    rw [← hmx, ← hσ] at h
    exact hne (hK hs ⟨hu.trans huσ.le, hσv.le.trans hv⟩ (hmi (by rw [hAt]; exact ⟨s, hs', rfl⟩) (by rw [hσ]; exact hσA) h))
  obtain ⟨s₁, hs₁, hs₁e⟩ : pt (Φ x₁) ∈ A.trace := hσA
  have hτe : R.run (φ s₁) = pt x₁ := by rw [hrun s₁ hs₁, hs₁e]; exact hmx
  have hτI := hφ.maps hs₁
  have hσ1 : σ ∈ Icc (0:ℝ) 1 := ⟨hu.trans huσ.le, hσv.le.trans hv⟩
  have i0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hφ0 := hφ.zero
  have hφ1 := hφ.one
  have hτ0 : 0 < φ s₁ := hτI.1.lt_of_ne fun h => by
    rw [← h, ← hφ0, hrun 0 i0, show A.run 0 = K.run u from N31_6.start_part K u v] at hτe
    exact hend u ⟨hu, huv.le.trans hv⟩ huσ.ne ⟨le_rfl, huv.le⟩ hτe
  have hτ1 : φ s₁ < 1 := hτI.2.lt_of_ne fun h => by
    rw [h, ← hφ1, hrun 1 i1, show A.run 1 = K.run v from N31_6.finish_part K u v] at hτe
    exact hend v ⟨hu.trans huv.le, hv⟩ hσv.ne' ⟨huv.le, le_rfl⟩ hτe
  obtain ⟨t, ht, hte⟩ : pt x₁ ∈ N.trace := hRNt (hτe ▸ ⟨_, hτI, rfl⟩)
  obtain ⟨O', hO', hsub⟩ := near_arc hRs hN le_rfl hτ0 hτ1 le_rfl (by rw [N1_1.part_zero_one]; exact hR2) ht (hte.trans hτe.symm)
  rw [hτe] at hO'
  -- the far part of the closed half disc
  set C : Set ℂ := {ζ : ℂ | ‖ζ + c‖ ≤ ε} \ interior ((fun ζ : ℂ => pt ζ) ⁻¹' O') with hC
  have hCc : IsCompact C := by
    refine IsCompact.diff ?_ isOpen_interior
    have e : {ζ : ℂ | ‖ζ + c‖ ≤ ε} = closedBall (((-c : ℝ) : ℂ)) ε := by
      ext ζ; rw [mem_closedBall, dist_eq_norm, Complex.ofReal_neg, sub_neg_eq_add]; rfl
    rw [e]; exact isCompact_closedBall _ _
  have hCb : ∀ ζ ∈ C, ‖ζ + c‖ < 2 * ε := fun ζ hζ => by have h : ‖ζ + c‖ ≤ ε := hζ.1; linarith
  have hΦC : IsCompact (Φ '' C) := hCc.image_of_continuousOn (I.diff.continuousOn.mono hCb)
  have hx₁i : (x₁ : ℂ) ∈ interior ((fun ζ : ℂ => pt ζ) ⁻¹' O') :=
    mem_interior_iff_mem_nhds.2 (OnePoint.continuous_coe.continuousAt.preimage_mem_nhds hO')
  have hnC : Φ x₁ ∉ Φ '' C := by
    rintro ⟨ζ, hζ, e⟩
    rw [I.inj (hCb ζ hζ) hx2 e] at hζ
    exact hζ.2 hx₁i
  -- the far part of `K`
  set F : Set Sph := K.run '' (Icc 0 u ∪ Icc v 1) with hFd
  have hFc : IsCompact F := (isCompact_Icc.union isCompact_Icc).image (N17_2Window.continuous_run K)
  have hnF : pt (Φ x₁) ∉ F := by
    rintro ⟨s, hs, e⟩
    have hs1 : s ∈ Icc (0:ℝ) 1 := by
      rcases hs with hs | hs
      · exact ⟨hs.1, hs.2.trans (huv.le.trans hv)⟩
      · exact ⟨hu.trans (huv.le.trans hs.1), hs.2⟩
    have h1 := hK hs1 hσ1 (e.trans hσ.symm)
    rcases hs with hs | hs
    · linarith [hs.2]
    · linarith [hs.1]
  refine ⟨(Φ '' C)ᶜ ∩ (fun z : ℂ => pt z) ⁻¹' Fᶜ, inter_mem (hΦC.isClosed.isOpen_compl.mem_nhds hnC)
    (OnePoint.continuous_coe.continuousAt.preimage_mem_nhds (hFc.isClosed.isOpen_compl.mem_nhds hnF)), fun z hz => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨s, hs, e⟩ := h
    have hsI : s ∈ Icc u v := by
      by_contra hn
      refine hz.2 ⟨s, ?_, e⟩
      rcases lt_or_ge s u with h1 | h1
      · exact .inl ⟨hs.1, h1.le⟩
      · exact .inr ⟨(not_le.1 fun h2 => hn ⟨h1, h2⟩).le, hs.2⟩
    obtain ⟨z', hz', hi, e'⟩ := hR1 s hsI
    obtain rfl : z = z' := OnePoint.coe_injective (e.symm.trans e')
    obtain ⟨g1, g2⟩ := hF.pre hz'
    refine ⟨Υ z, nonneg_of I g1 (by rw [g2]; exact hi), g1, hRNt ?_, g2.symm⟩
    rw [hRt]
    exact ⟨pt z, by rw [hAt]; exact ⟨s, hsI, e⟩, rfl⟩
  · rintro ⟨ζ, -, hζ, hζN, rfl⟩
    have h1 : ‖ζ + c‖ ≤ ε := by
      obtain ⟨ζ', h2, e⟩ := hNt hζN
      rw [← OnePoint.coe_injective e]; exact h2.2
    have h2 : pt ζ ∈ O' := by
      by_contra hn
      exact hz.1 ⟨ζ, ⟨h1, fun h => hn (interior_subset (s := (fun ζ : ℂ => pt ζ) ⁻¹' O') h)⟩, rfl⟩
    have h3 := hsub ⟨hζN, h2⟩
    rw [hRt] at h3
    obtain ⟨x, hx, e⟩ := h3
    obtain ⟨z', hz', rfl⟩ := hAb hx
    have e2 : Υ z' = ζ := OnePoint.coe_injective e
    rw [← e2, (hF.pre hz').2]
    rw [hAt] at hx
    obtain ⟨s, hs, e⟩ := hx
    exact ⟨s, ⟨hu.trans hs.1, hs.2.trans hv⟩, e⟩

end IGBlueprint.Lib.N79_1FedRwl
