import IGBlueprint.Lib.N15_4ActualTransfer
import IGBlueprint.Lib.N15_4LocalTest
import IGBlueprint.Lib.N15_4FlatBuffer

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory

namespace IGBlueprint.Lib.N15_4
open IGBlueprint N5_2 InteractingSLE

/-- Transfer the compact boundary test to the original legal chord, with
any strictly larger physical height bound. -/
theorem n15_4_of_launch41 (k b x r : ℝ) (hk : flowing k) (hw : 0<x) (hr : 0<r)
    (w : Word) (hlegal : w.legal) (hb : b∈Ioo 0 (2*lam k))
    (hd : Disjoint (Icc (x-r) (x+r)) (insert 0 w.marks))
    (hh : ∀ y∈Icc (x-r) (x+r),w.heights k y=b-lam k)
    (E : Set ℝ) (he : IsCompact E) (hs : E⊆Ioo x (x+r))
    (hit : 0 < inChart (translate x) (adjLaw k (-b/lam k) (b/lam k-2))
      {c | ∃ t∈unitInterval,c.run t∈realPt '' E ∧ c.run '' Icc 0 t⊆pt '' Metric.closedBall (x:ℂ) r})
    (h41 : ∀ q,flowing q → N4_6.Launch41 q) :
    ∀ H₀ : ℝ,r<H₀ → 0<chordal k w {c | ∃ t∈unitInterval,c.run t∈realPt '' E ∧ c.run '' Icc 0 t⊆pt '' {z : ℂ | z.im<H₀}} := by
  intro H₀ hH
  have hxr : r<x := by
    by_contra! h
    exact disjoint_left.1 hd (show (0:ℝ)∈Icc (x-r) (x+r) from ⟨by linarith,by linarith⟩) (mem_insert _ _)
  let D := wordSteps k w
  have hD : D.valid := wordSteps_valid k w
  have hdis : Disjoint (Icc (x-r) (x+r)) (D.changes:Set ℝ) := by
    rw [wordSteps_marks]
    exact hd.mono_right (subset_insert _ _)
  obtain ⟨R,hR,hRH,hflat⟩ := larger_flat hD hr hH hdis hh
  have htest := positive_centered_test hk (h41 k hk) hD hb hr hR hflat he hit
  have hv : (D.word k x 0).ready := local_seed_ready hk.1 hD hb ⟨by linarith,by linarith⟩ hflat
  obtain ⟨hord,hcum,hlaw⟩ := wordSteps_normalized hk.1 hlegal.1
  have hleg : (D.word k 0 0).legal := ⟨hord,fun s r hr=>by rw [hcum]; exact hlegal.2 s r hr⟩
  haveI : IsProbabilityMeasure (w.field k) := by
    haveI : IsProbabilityMeasure (paired k w) := N4_1.isProbabilityMeasure_paired hk.1 hlegal.1
    rw [←N4_1.paired_snd' hk.1 hlegal.1]
    infer_instance
  have hfield : IsGFFWithBoundaryData (w.field k) id D.value D.changes := gff_wordSteps hk.1 hlegal.1 measurable_id Measure.map_id
  obtain ⟨C,L,hC,hL,hClaw⟩ := actual_lines (x:=x) hk.1 hlegal
  have hK : IsClosed (realPt '' E) := (he.image (OnePoint.continuous_coe.comp Complex.continuous_ofReal)).isClosed
  have hT : IsClosed (pt '' Metric.closedBall (x:ℂ) r) := ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed
  have hactual := positive_actual_test hk hv hL hK hT htest
  have hres := actual_transfer hk h41 hr hxr hR hH hb hD hleg hflat hfield hC hL he hs hactual
  let S : Set Curve := {c | ∃ t∈unitInterval,c.run t∈realPt '' E ∧ c.run '' Icc 0 t⊆pt '' {z : ℂ | z.im<H₀}}
  change 0<(w.field k) (C ⁻¹' S) at hres
  change 0<chordal k w S
  rw [←hClaw]
  exact hres.trans_le (Measure.le_map_apply hC.1 S)

end IGBlueprint.Lib.N15_4
