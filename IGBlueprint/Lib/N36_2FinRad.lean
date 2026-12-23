import IGBlueprint.Lib.N36_2FinRadLen
import IGBlueprint.Lib.N36_2FinRadUni
import IGBlueprint.Lib.N36_2FinReaDsk
import IGBlueprint.Lib.N36_2FinFie

/-!
# Node 36.2, step `RadStep`

`radStep`: the chain of 34.5 before the target continues, after the level of each mark, as the radial path of the field of the disk.
`len_match` gives this for the chosen disk of each mark; `lens_same` and `uns_same` carry it to each scaled disk of the mark.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N36_2Fin

open IGBlueprint IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N32_1Fin
open IGBlueprint.Lib.N32_3Fin (ctr)
open IGBlueprint.Lib.N34_5Fin hiding off fld

/-- A point of the half-plane over `u` puts `u` in the window. -/
theorem Rad.at_window {l : Lens} (hv : l.valid) {z u y : ℂ} (h : At l z u y) : u ∈ points (l.window z) := by
  have h1 : pt u ∈ l.chartAt z '' half := ⟨pt y, ⟨y, h.1, rfl⟩, h.2⟩
  rw [N34_5FinPrj.img_window hv z] at h1
  obtain ⟨w, hw, he⟩ := h1
  rwa [← OnePoint.coe_injective he]

/-- **Step `RadStep`: the chain after a mark is the radial path of the field of the disk.** -/
theorem radStep : RadStep := by
  intro h3 h4 h5 K hK u q L R hq hT
  have hk := flw hK
  have hP := isProb_plaw (good hk)
  obtain ⟨F, hF⟩ := exists_version hk
  obtain ⟨L₀, R₀, B, -, -⟩ := exists_base IGBlueprint.Lib.N32_3Fin.n32_3 h3 h4 hk hF hq
  obtain ⟨e, X, -, -, -, h6, h7⟩ := (h5 (dual K) (plaw (sd (dual K))) q (fun _ => u) id L₀ R₀ hk hP (fun i => (B.left i).2)
    (fun i => (B.right i).2)).2 0
  have hN : ∀ᵐ h ∂plaw (sd (dual K)), (e h).chain := h6.mono fun h h1 => h1.2.1.2.2
  refine ⟨e, X, ?_⟩
  -- the facts at the chosen disk of each mark, for almost every field
  have a1 : ∀ᵐ h ∂plaw (sd (dual K)), ∀ j, h ∈ act (dual K) u q j →
      (e h).identifies (lev (dual K) q e j h) (q j) u (len (dual K) u q L₀ R₀ j h) := by
    refine ae_all_iff.2 fun j => ?_
    have h8 : ∀ᵐ h ∂lawAt (dual K) u q j, (e h).identifies (lev (dual K) q e j h) (q j) u (len (dual K) u q L₀ R₀ j h) :=
      (h7 j).1.mono fun h h1 => h1.2.2
    exact (ae_act B j).1 h8
  have a2 : ∀ᵐ h ∂plaw (sd (dual K)), ∀ j, h ∈ act (dual K) u q j → ∀ a, At (len (dual K) u q L₀ R₀ j h) (q j) u a →
      Match K (e h) (lev (dual K) q e j h) (q j) u a (len (dual K) u q L₀ R₀ j h)
        (-(len (dual K) u q L₀ R₀ j h).unsigned (dual K) (q j) (sec (dual K) L₀ j h)) :=
    ae_all_iff.2 fun j => (ae_act B j).1 (Rad.len_match hK B hN j (h7 j))
  filter_upwards [B.geo, ae_all_iff.2 fun i => smp_eq hk (hT i).1 (B.left i).2, ae_all_iff.2 fun i => smp_eq hk (hT i).2 (B.right i).2,
    h6, a1, a2] with h G eL eR h8 h9 h10
  -- each scaled disk with the target is the chosen disk, up to the values off the half-plane
  have key : ∀ i l, (ctr (dual K) h).through (q i) < (ctr (dual K) h).through u → Fit (dual K) (L i h) (R i h) l →
      u ∈ points (l.window (q i)) → Fit (dual K) (L₀ i h) (R₀ i h) l ∧ Fit (dual K) (L₀ i h) (R₀ i h) (len (dual K) u q L₀ R₀ i h) ∧
        l.window (q i) = (len (dual K) u q L₀ R₀ i h).window (q i) := fun i l hi hl hu => by
    rw [eL i, eR i] at hl
    exact ⟨hl, Fie.fit_len hq G hi, (same_window G hl hu).2⟩
  refine ⟨⟨h8.1, h8.2.1, h8.2.2.1, h8.2.2.2, fun i hi l hl hu => ?_⟩, fun i l y hi hl hy => ?_⟩
  · obtain ⟨b1, b2, b3⟩ := key i l hi hl hu
    obtain ⟨-, c1, -⟩ := lens_same G b1 b2 b3
    obtain ⟨d1, T, d2, d3⟩ := h9 i hi
    exact ⟨d1, T, d2, fun x hx => (d3 hx).trans (c1 (subset_closure hx)).symm⟩
  · have hv := fit_valid hl
    obtain ⟨b1, b2, b3⟩ := key i l hi hl (Rad.at_window hv hy)
    obtain ⟨-, c1, -⟩ := lens_same G b1 b2 b3
    have hy' : At (len (dual K) u q L₀ R₀ i h) (q i) u y := ⟨hy.1, (c1 (subset_closure ⟨y, hy.1, rfl⟩)).symm.trans hy.2⟩
    have hf : fld (dual K) (q i) (L i) l h = -(len (dual K) u q L₀ R₀ i h).unsigned (dual K) (q i) (sec (dual K) L₀ i h) := by
      show -l.unsigned (dual K) (q i) (wallSection (dual K) (L i) id h) = _
      have hs : wallSection (dual K) (L i) id h = sec (dual K) L₀ i h := by
        unfold sec wallSection; rw [eL i]
      rw [hs, Rad.uns_same hk hq.dy G b1 b2 b3]
    rw [hf]
    obtain ⟨c, m1, m2⟩ := h10 i hi y hy'
    refine ⟨c, m1, fun ζ hζ => ?_⟩
    have hm : diskToHalf y (pt ζ) ∈ half := by
      rw [Rad.half_pt y hζ]
      exact ⟨_, N34_5FinDsk.im_bom hy.1 (mem_ball_zero_iff.1 hζ), rfl⟩
    rw [c1 (subset_closure hm)]; exact m2 ζ hζ

end IGBlueprint.Lib.N36_2Fin

#print axioms IGBlueprint.Lib.N36_2Fin.radStep
