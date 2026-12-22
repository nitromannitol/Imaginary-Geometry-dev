import IGBlueprint.Lib.N27_1HalfData
import IGBlueprint.Lib.N5_4ShearedPrefix
import IGBlueprint.Lib.N5_4WindowCut
import IGBlueprint.Lib.N6_4CapBank
import IGBlueprint.Lib.N4_1CapAnchor

/-! Piece 4.07 of the first half of node 27.1: the good caps are hit cofinally before the
landing time. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1.Q025.Half

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N27_1 IGBlueprint.Lib.N27_1.Q025 N25_6

variable {obs : Window} {J : Set ℝ}

theorem capCofinal {p : Set Cap} {G : SphereMap} {ε : ℝ}
    (hV : points obs ⊆ IGBlueprint.H)
    (hv : ∀ b ∈ p, b.N.valid ∧ b.B.valid b.N)
    (hf : flatMap obs J G ε) (hpc : chartCaps p G ε)
    {c : Curve} {t x' : ℝ} (h0 : c.start = pt 0) (hc : c.trace ⊆ closure half)
    (hl : Landing obs J c t x') :
    ∀ u ∈ Ico 0 t, ∃ b ∈ p, b.hit c ∈ Ioo u t := by
  intro u hu
  obtain ⟨hε, hG0, hGc, hGi, hGim, hG, hreal⟩ := hf
  obtain ⟨ht, hx', hrun, himg⟩ := hl
  have hpre : ∀ v ∈ Ioc 0 u, c.run v ∈ pt '' points obs := fun v hv' =>
    himg (mem_image_of_mem _ ⟨hv'.1, hv'.2.trans_lt hu.2⟩)
  obtain ⟨q, hq, hno⟩ := N5_4.exists_sheared_prefix hG0 hGc hGi hGim hG h0 hu.1 hε hpre
    (hu.2.le.trans ht.2)
  obtain ⟨b, hb, hclosure, hedge⟩ := hpc q hq
  have hafter : c.run t ∉ b.B.embed '' closure (onSphere b.N.inner.inside) := by
    rw [hclosure, hrun]
    rintro ⟨z, hz, hzG⟩
    obtain ⟨hN, hflat⟩ := N37_3Mu.pNest_valid hq
    obtain ⟨w, rfl, hw⟩ := N6_4.cap_closure_pt hN.1 hz
    rcases hw with hw | ⟨hwim, -⟩
    · have hzh : pt w ∈ closure half := subset_closure (mem_image_of_mem _ hw)
      obtain ⟨v, -, hvG⟩ := hGim ▸ mem_image_of_mem G hzh
      have h1 : localCoord G w ∈ points obs := hG.2.mapsTo hw
      have h2 : localCoord G w = (x':ℂ) := by
        show value (G (pt w)) = (x':ℂ)
        rw [hzG]
        rfl
      have h3 := hV h1
      rw [h2] at h3
      change (0:ℝ) < (x':ℂ).im at h3
      simp at h3
    · have h1 : pt w ∈ closure (onSphere (N37_3Mu.pNest q).outer.inside) :=
        closure_mono (image_mono (N4_1.inner_subset_outer hN)) hz
      obtain ⟨w', hww, hw'⟩ := N6_4.cap_closure_pt hN.2.2.1 h1
      obtain rfl : w = w' := OnePoint.coe_injective hww
      rcases hw' with hw' | ⟨-, hre⟩
      · exact absurd hw' (by rw [hwim]; exact lt_irrefl _)
      have hwre : realPt w.re = pt w := by
        refine congrArg pt (Complex.ext (Complex.ofReal_re _) ?_)
        rw [Complex.ofReal_im, hwim]
      exact hreal w.re (hflat hre) (by rw [hwre, hzG]; exact mem_image_of_mem _ hx')
  have h := N5_4.cap_cut_between (hv b hb).1 (hv b hb).2 h0 hc hu.1 hu.2 ht.2
    (fun v hv' => hedge ▸ hno v hv') hafter
  exact ⟨b, hb, h⟩

end IGBlueprint.Lib.N27_1.Q025.Half
