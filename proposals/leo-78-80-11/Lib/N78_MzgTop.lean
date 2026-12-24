import IGBlueprint.Lib.N78_MzgTxt
import IGBlueprint.Lib.N78_MzgOdd
import IGBlueprint.Lib.N78_MzgLoc
import IGBlueprint.Lib.N78_MzgWid
import IGBlueprint.Lib.N78_MzgAtt
import IGBlueprint.Lib.N78_MyyChr

/-!
# Node 78.1, `LineStepB`

The record and the whole boundary line `X` are joined (`N43_5Fin.joinStep`). The joint mean is odd at the banks of `X` (25.5) and, where the removed set of the record is attached, at the banks of
the record (`odd_on`). Near a run along `X` the joint set adds nothing, so both densities have the same boundary values there (`same_at`), and those of `X` are known (`line_wide`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Mzg

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N78_Mva IGBlueprint.Lib.N78_Mxf
open IGBlueprint.Lib.N78_Mse (triSet setRec_triSet)
open IGBlueprint.Lib.N78_Mct (SetRec setRec_trace)
open IGBlueprint.Lib.N78_Myr (text_rec rec_kern cut_open)

attribute [-instance] IGBlueprint.curveTopology

/-- Two densities with the same mean on the joint set have the same boundary values. -/
theorem same_at {R S : Set ℂ} {g gX : ℂ → ℝ} {M TR TX : HField} (hR : IsOpen (H \ R)) (hS : IsOpen (H \ S)) (h1 : Harmonic (H \ R) g) (h2 : Harmonic (H \ S) gX)
    (r1 : Represents TR (H \ R) g) (r2 : Represents TX (H \ S) gX) (hM : HarmonicDist M (H \ (R ∪ S))) (i1 : inheritsOn (H \ R) (H \ (R ∪ S)) TR M)
    (i2 : inheritsOn (H \ S) (H \ (R ∪ S)) TX M) : SameAt (H \ (R ∪ S)) R S g gX := by
  intro f hd hi hm s t hc hbS hbR x hx
  obtain ⟨g₁, h3, r3⟩ := hM
  have hD : IsOpen (H \ (R ∪ S)) := by rw [← sdiff_inter_sdiff]; exact hR.inter hS
  have dR : H \ (R ∪ S) ⊆ H \ R := sdiff_subset_sdiff_right subset_union_left
  have dS : H \ (R ∪ S) ⊆ H \ S := sdiff_subset_sdiff_right subset_union_right
  have hmp : N78_Mvq.Mp f s t := ⟨hd, hi, hc⟩
  have hev : ∀ᶠ u in 𝓝[H] (x : ℂ), f u ∈ H \ (R ∪ S) := by filter_upwards [self_mem_nhdsWithin] with u hu using hm hu
  have a1 := N78_Myy.bank_lim hmp hD dR sdiff_subset (fun u hu => dR (hm hu)) (fun y hy h => by
    rcases hbR y hy with h' | h'
    · exact h.2 h'
    · exact (show 0 < (f (y : ℂ)).im from h.1).ne' h') hx hev h1 h3 r1 r3 i1
  have a2 := N78_Myy.bank_lim hmp hD dS sdiff_subset (fun u hu => dS (hm hu)) (fun y hy h => h.2 (hbS y hy)) hx hev h2 h3 r2 r3 i2
  have a3 := a2.sub a1
  rw [sub_zero] at a3
  exact a3.congr fun u => by ring

/-- **The values along the boundary line, with contacts with the walls.** -/
theorem lineStepB : LineStepB := by
  intro p hp j σ zm zh hm hh Cn hCn S hS g hg
  set w := movingWord p j with hw
  have hq := hp.1
  have hl : w.legal := N78_Moc.moving_legal hp j
  have hrd : w.ready := N78_Mst.moving_ready p hp j
  have hgff := N78_Mco.gff_word p.q w
  have hP : IsProbabilityMeasure (w.field p.q) := hgff.1
  have hmn := N43_5Fin.mean_word p.q w
  have hchi : chi p.q ≠ 0 := (N27_5Fin.chi_pos hq).ne'
  obtain ⟨L, hL, hLe, k₂⟩ := rec_kern N78_Mys.repStep hp hm hh hCn hS hg
  have hte := text_rec (S := S) (Cn := Cn) (j := j) (σ := σ) hp hm hh
  obtain ⟨g₀, R₀, hval⟩ := line_wide hq hl
  have k₁ := R₀.kern
  obtain ⟨M, hM, k⟩ := N43_5Fin.joinStep (w.field p.q) (w.mean p.q) _ _ _ _ _ _ hmn hgff k₂ k₁
  have s₂ : readSigma (w.field p.q) L ≤ readSigma (w.field p.q) fun h => ((L h, graphPath p.q w h), M h) :=
    N26_1Fin.readSigma_mono (f := fun y => y.1.1) (measurable_fst.comp measurable_fst) (ae_of_all _ fun _ => rfl)
  have s₁ : readSigma (w.field p.q) (graphPath p.q w) ≤ readSigma (w.field p.q) fun h => ((L h, graphPath p.q w h), M h) :=
    N26_1Fin.readSigma_mono (f := fun y => y.1.2) (measurable_snd.comp measurable_fst) (ae_of_all _ fun _ => rfl)
  have odd₁ := N43_5Fin.oddStep (w.field p.q) (w.mean p.q) _ _ _ _ _ M hmn hgff k₁ k s₁ (R₀.thin.mono fun h a => ⟨subset_union_right, a.2⟩)
  -- the event that the continuation meets the seed line
  let B : Set (Three × Curve) := {y | (y.1.2.1.trace ∩ (N62_2Fin.curveOf zm y.1.1).trace).Nonempty}
  have hB : MeasurableSet B := N78_Mxu.meet_meas (SetRec.comp setRec_trace (measurable_fst.comp (measurable_snd.comp measurable_fst)))
    (SetRec.comp setRec_trace ((N62_2Fin.measurable_curveOf zm).comp (measurable_fst.comp measurable_fst)))
  have hA : MeasurableSet[readSigma (w.field p.q) L] (L ⁻¹' B) := N42_1Fin.observed_le_readSigma hL _ ⟨B, hB, rfl⟩
  have eL := N78_Mco.seedCurve_eq (w := w) (θ := 0) hq hm
  have endL := N78_Mys.ae_seed (θ := 0) (w := w) hq hm
  have endH := N78_Mys.ae_seed (θ := turn p j σ) (w := w) hq hh
  have hatt : ∀ᵐ h ∂w.field p.q, h ∈ L ⁻¹' B → IsConnected ((pt '' (H \ cutSet zm zh (L h)))ᶜ) := by
    filter_upwards [hLe, hte, eL, endL, endH] with h a b c d e hhB
    have h1 : ((L h).1.2.1.trace ∩ (N62_2Fin.curveOf zm (L h).1.1).trace).Nonempty := hhB
    rw [a] at h1 ⊢
    rw [← b.2.1]
    refine attached_rec d.2 e.2 ?_ ?_
    · have c' : N62_2Fin.curveOf zm (record p j σ zm zh Cn S h).1.1 = Ray.limitPath hWin zm (record p j σ zm zh Cn S h).1.1 := c
      rwa [c'] at h1
    · show ((S.head (graphPath p.q w h)).through _).start = pt 0
      rw [N78_Mct.start_through, N78_Myr.head_rule b.2.2.2, N78_Mxu.prefix_start (N78_Mxu.head_prefix (N78_Myr.rule_valid hS) _), b.2.2.2]
  have odd₂ := odd_on (w.field p.q) (w.mean p.q) _ _ _ _ _ M hgff k₂ k s₂ (ae_of_all _ fun h => subset_union_left) hA hatt
  filter_upwards [hLe, hte, eL, odd₁, odd₂, k.harm, R₀.harm, R₀.int, R₀.thin, hg.1.1, N78_Mys.repStep p hp j σ zm zh hm hh Cn hCn S hS g hg, hval, hCn.2.1]
    with h a b c o₁ o₂ f₁ f₂ f₃ f₄ f₅ f₆ v hmer hJ
  have hhB : h ∈ L ⁻¹' B := by
    show ((L h).1.2.1.trace ∩ (N62_2Fin.curveOf zm (L h).1.1).trace).Nonempty
    rw [a]
    have c' : N62_2Fin.curveOf zm (record p j σ zm zh Cn S h).1.1 = seedCurve p.q w zm 0 h := c
    rw [c']
    exact cont_meets v.1 hJ hmer
  have o₂' := o₂ hhB
  have hset : cutSet zm zh (L h) = recSet zm zh (record p j σ zm zh Cn S h) := by rw [a, ← b.2.1]
  have hTr : regular hWin (g (L h)) = regular hWin (g (record p j σ zm zh Cn S h)) := by rw [a]
  simp only [hset, hTr] at o₁ o₂' f₁
  have hRo : IsOpen (H \ recSet zm zh (record p j σ zm zh Cn S h)) := by rw [← hset]; exact cut_open zm zh _
  have hSo : IsOpen (H \ (graphPath p.q w h).finiteTrace) := QuantumZipper.isOpen_H.sdiff (ChartChoice.isClosed_finiteTrace _)
  have hsame := same_at hRo hSo f₅ f₂ (fun φ _ => f₆ φ) (fun φ _ => N25_2.regular_apply f₃ φ) f₁ o₂' o₁
  intro r φ α hch s t hst hc τ hτ
  exact run_val hchi v.1 f₄.2 hRo hsame v.2 hch hst hc hτ

end IGBlueprint.Lib.N78_Mzg
