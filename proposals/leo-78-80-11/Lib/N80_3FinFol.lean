import IGBlueprint.Lib.N80_3FinFolRun

/-!
# Node 80.3: `FollowStep` from the reference line

`followStep_of`: the driven path read by `F` from the ring is a line of the field of the cut. The level `x₁` of `TipLine` lies above the ring, so the
collar of the other group contains the ring, and the lift of the tip up to time 1 stays below `x₁`. The law of the field of the cut in their collar is
absolutely continuous with respect to the reference (`QLines.collar_equivalent`), so almost every field has there the reading of a good disk field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N80_3Fin.Fol

open IGBlueprint IGBlueprint.Lib
open Clk Edg Cfd

/-- **Part 4 of `CollarStep`**: `FollowStep` from the reference line of the other group. -/
theorem followStep_of (h : TipLine) : Col.FollowStep := by
  intro p I e x F hp hI hs _ hR hw hF _ _
  obtain ⟨he, hst, ht, hx, hf⟩ := hR
  obtain ⟨x₀, h0, h0m, hl⟩ := exists_level hI he hst hw
  set x₁ : ℝ := (x₀ + I.modulus) / 2 with hx₁
  have h01 : x₀ < x₁ := by linarith
  have h1m : x₁ < I.modulus := by linarith
  have hmid : QLines.mid I x₁ ∈ Ioo 0 I.modulus := by unfold QLines.mid; exact ⟨by linarith, by linarith⟩
  have h0mid : x₀ < QLines.mid I x₁ := by unfold QLines.mid; linarith
  have hq : 0 < p.q := hp.1.1
  have hρ : -2 < p.ρ := (N81_3Fin.pair_facts hp).2.1
  -- the reference pair of path and field
  have hk := RepDisk.diskKernels_diskK (b := 0) (C := QLines.refC p) hq
  have T := h p I hp hI hs (tipRead hI) x₁ ⟨h0.trans h01, h1m⟩ _ hk
  have ho : (QLines.refWord p I).ordered := QLines.ref_ordered p I hp hI hs (tipRead hI)
  have hsnd : (diskK p.q 0 (QLines.refC p) (QLines.refWord p I)).map Prod.snd = QLines.refLaw p I := (hk.2 _ ho).1.2
  have hfst : (diskK p.q 0 (QLines.refC p) (QLines.refWord p I)).map Prod.fst = radial p.q 0 (QLines.refWord p I) := by
    have := N34_2.diskKernels_fst hk ho
    rwa [zero_div] at this
  have hprob : IsProbabilityMeasure (diskK p.q 0 (QLines.refC p) (QLines.refWord p I)) := hk.1.2 _ ho
  have hread := hF.2
  have hrun := Loc.ae_run (w := e.w I.time) hq hρ hx
  rw [← word_eq (p := p) hI hs he hst hx hf] at hread hrun
  rw [← const_eq] at hread
  rw [← hfst] at hrun
  have hrun' := ae_of_ae_map measurable_fst.aemeasurable hrun
  obtain ⟨-, hle, hac⟩ := QLines.collar_equivalent p I hp hI hs (tipRead hI) _ hmid
  -- a good pair serves every field with its collar
  have hgood : ∀ᵐ y ∂diskK p.q 0 (QLines.refC p) (QLines.refWord p I), ∀ k : Fld I.window,
      restrictField (QLines.collar I (QLines.mid I x₁)) k = QLines.toCollar p I (QLines.mid I x₁) y.2 →
        Col.Runs p I e k (F (Col.collarRead p I e k)) := by
    filter_upwards [T, hread, hrun'] with y ⟨τ, hτ, P, h1, h2, h3, h4, h5⟩ hy hr k hk'
    rw [field_read hI he hst hw hp hs h0mid hmid hl hle hk', hy]
    exact runs_of hr.cset hr.gen hr.zero hI he hst h0 h01 h1m hl ⟨hτ, h1, h2, h3, h4, fun u hu hu0 hpos => (h5 k hk' u hu hu0 hpos).1⟩
  obtain ⟨hd, hi, hm, hb⟩ := QLines.ref_chart p I hp hI hs (tipRead hI) _ hmid
  have hT : Measurable (QLines.toCollar p I (QLines.mid I x₁)) := N27_1.measurable_pullAdd_fixed hd hi hm hb
  have : StandardBorelSpace (Fld (QLines.collar I (QLines.mid I x₁))) := LQGMetric.standardBorelSpace_distOn _
  have h6 := QLines.ae_map_pair (hT.comp measurable_snd) (hrun'.mono fun y hy => hy.cset)
    (q := fun c => ∀ k : Fld I.window, restrictField (QLines.collar I (QLines.mid I x₁)) k = c → Col.Runs p I e k (F (Col.collarRead p I e k))) hgood
  rw [← Measure.map_map hT measurable_snd, hsnd] at h6
  have h7 := ae_of_ae_map (N37_3.measurable_restrictField hle).aemeasurable (hac.ae_le h6)
  exact h7.mono fun k hk' => hk' k rfl

end IGBlueprint.Lib.N80_3Fin.Fol
