import IGBlueprint.Lib.N64_2FinSlF
import IGBlueprint.Lib.N35_4FinCho

/-!
# Node 64.2: **`missStep : MissStep`**

The branch and the two walks lie in images of the chord of the frame under homeomorphisms of the half-plane, and the chord misses a fixed
interior point.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal Real Classical

namespace IGBlueprint.Lib.N64_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin IGBlueprint.Lib.N47_2FinLaw

variable {K : ℝ} {w : Word} {e : Sph} {g : HField} {u τ : ℂ}

/-- The two walks and the band of the frame, read in the half-plane of the target. -/
theorem Typ.off (h : Typ K w e g) (he : e ∈ frontier half) (h0 : e ≠ pt 0) (hτ : Over K w e u τ) (hm : exchange (pt τ) ∉ (crd K w e g).trace) :
    pt u ∉ (X (TargetFrame.mk K w e g)).trace ∪ (TargetFrame.mk K w e g).ambient.rim ∧
      pt u ∉ (TargetFrame.mk K w e g).toParent '' (TargetFrame.mk K w e g).Z.rim := by
  have hτc : pt τ ∈ closure half := subset_closure ⟨τ, hτ.1, rfl⟩
  have hinj := whole_inj (K := K) (w := w) (g := g) he h0
  have hcont : ContinuousOn ((TargetFrame.mk K w e g).toParent ∘ roundOut Complex.I) (closure half) :=
    (par_cont he h0).comp_continuousOn out_strip.1.1.2
  have hover : ((TargetFrame.mk K w e g).toParent ∘ roundOut Complex.I) (pt τ) = pt u := hτ.2
  have hTs : ((crd K w e g).map exchange).trace = exchange '' (crd K w e g).trace := by
    obtain ⟨σ, hσ⟩ := exists_seen (c := crd K w e g) N17_2Rev.continuous_exchange.continuousOn N7_1C.exchange_injective.injOn
    exact hσ.trace
  have hTc : ((crd K w e g).map exchange).trace ⊆ closure half := by
    rw [hTs]; exact image_subset_iff.2 fun x hx => N17_2Raw.mapsTo_exchange (h.crd_chord.2.2 hx)
  have hoff : pt τ ∉ ((crd K w e g).map exchange).trace := by
    rw [hTs]; rintro ⟨x, hx, e1⟩
    exact hm (by rw [← e1, N3_2.exchange_exchange]; exact hx)
  -- a set off the point has an image off the target
  have key : ∀ S ⊆ ((crd K w e g).map exchange).trace, pt u ∉ ((TargetFrame.mk K w e g).toParent ∘ roundOut Complex.I) '' S := by
    rintro S hS ⟨x, hx, e1⟩
    have h1 := hinj (hTc (hS hx)) hτc (e1.trans hover.symm)
    exact hoff (h1 ▸ hS hx)
  have hw : ∀ s, ((TargetFrame.mk K w e g).walks s).trace ⊆ ((crd K w e g).map exchange).trace := fun s => by
    cases s; exacts [h.tri.backL.1, h.tri.backR.1]
  have hZ : ∀ s, ((TargetFrame.mk K w e g).Z s).trace = roundOut Complex.I '' ((TargetFrame.mk K w e g).walks s).trace := fun s =>
    N19_2.trace_map_eq ((hw s).trans hTc) out_strip.1.1.2
  have hamb : ∀ s, ((TargetFrame.mk K w e g).ambient s).trace = ((TargetFrame.mk K w e g).toParent ∘ roundOut Complex.I) '' ((TargetFrame.mk K w e g).walks s).trace := fun s => by
    have h1 : Continuous ((TargetFrame.mk K w e g).f ∘ exchange) := (turn_f he h0).cont.comp N17_2Rev.continuous_exchange
    show (((TargetFrame.mk K w e g).walks s).map _).trace = _
    rw [N19_2.trace_map_eq ((hw s).trans hTc) h1.continuousOn]
    refine image_congr fun x hx => ?_
    show TargetFrame.f _ (exchange x) = TargetFrame.f _ (diskToHalf _ (roundIn _ (exchange x)))
    rw [(dth_roundIn I_mem (N17_2Raw.mapsTo_exchange (hTc (hw s hx)))).2]
  have hX : (X (TargetFrame.mk K w e g)).trace = ((TargetFrame.mk K w e g).toParent ∘ roundOut Complex.I) '' ((crd K w e g).map exchange).trace := by
    have hY : (TargetFrame.mk K w e g).Y.trace = roundOut Complex.I '' ((crd K w e g).map exchange).trace := by
      rw [h.y_eq]; exact N19_2.trace_map_eq hTc out_strip.1.1.2
    have hYc : (TargetFrame.mk K w e g).Y.trace ⊆ closure disc := by
      rw [hY, (N38_1Fin.frontier_strip out_strip).2.1]; exact image_mono hTc
    obtain ⟨σ, hσ⟩ := exists_seen (c := (TargetFrame.mk K w e g).Y) (par_cont he h0).continuousOn ((par_inj (d := TargetFrame.mk K w e g) he h0).mono hYc)
    rw [← h.x_map he h0, hσ.trace, hY, ← image_comp]
  refine ⟨?_, ?_⟩
  · rintro (h1 | h1 | h1)
    · rw [hX] at h1; exact key _ Subset.rfl h1
    · rw [hamb] at h1; exact key _ (hw _) h1
    · rw [hamb] at h1; exact key _ (hw _) h1
  · rintro ⟨x, h1 | h1, e1⟩
    · rw [hZ] at h1; obtain ⟨z, hz, rfl⟩ := h1; exact key _ (hw _) ⟨z, hz, e1⟩
    · rw [hZ] at h1; obtain ⟨z, hz, rfl⟩ := h1; exact key _ (hw _) ⟨z, hz, e1⟩

/-- **The target is off the band.** -/
theorem missStep : MissStep := by
  intro K w e u hK hw he h0 hu
  have hK0 : 0 < K := by linarith [hK.1]
  obtain ⟨τ, hτ⟩ := exists_over (K := K) (w := w) he h0 hu
  have hv := word_legal' hK.1 hw he h0
  have hA := N64_2Fin.frame_law (e := e) hK0 hw.1.1 he h0
  obtain ⟨z, hz, e1⟩ := N17_2Raw.mapsTo_exchange_half (show pt τ ∈ half from ⟨τ, hτ.1, rfl⟩)
  have h2 : ∀ᵐ c ∂chordal K (wordAt K w e), pt z ∉ c.trace := N35_4FinCho.ae_notMem_chordal hK0 hK.2 hv.1 (ne_of_gt (show 0 < z.im from hz))
  filter_upwards [typ_ae hK hw he h0, joint_ae hK0 hv.1 (measurableSet_setOfPred.2 (Wal.meas_on measurable_id measurable_const)).compl h2 hA]
    with g h3 h4
  exact h3.off he h0 hτ (e1 ▸ h4)

end IGBlueprint.Lib.N64_2Fin
