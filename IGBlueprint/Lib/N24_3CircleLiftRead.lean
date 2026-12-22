import IGBlueprint.Lib.N24_3MarkedChartRead
import IGBlueprint.Lib.N24_3MarkTransport
import IGBlueprint.Lib.N20_2ColD

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open TopologicalSpace (NonemptyCompacts)
namespace IGBlueprint.Lib.N24_3
open IGBlueprint N21_3 N23_1
attribute [local instance] N21_3.ncSigma N21_3.ncBorel

/-- The normalized logarithm correction is read from the two actual
hulls and an interior disk point. The physical source/target
coordinates at that point are obtained from the actual chart and
its Borel inverse. -/
theorem exists_relative_argument_read (W : ℂ≃ₜℂ) {a : ℂ→ℝ} (ha : Measurable a) :
    ∃ R : (NonemptyCompacts ℂ×NonemptyCompacts ℂ)× ℂ→ℝ,Measurable R ∧
      ∀ (e e' : PlaneRay) (s t : ℝ) (K K' : NonemptyCompacts ℂ),
        K∈ExteriorHull→ K'∈ExteriorHull→(K:Set ℂ)=e.trace s→(K':Set ℂ)=e'.trace t→
        reciprocalDisk (e.trace s) s (e.inv s)→ reciprocalDisk (e'.trace t) t (e'.inv t)→
        ∀ w∈(puncDisc:Set ℂ),∀ v∈(puncDisc:Set ℂ),chart (e'.inv t) v=W (chart (e.inv s) w)→
          R ((K,K'),w)=2*(extQ e' t v-extQ e s w).im-
            (extL e' t v-extL e s w).im+a (W (chart (e.inv s) w)) := by
  obtain ⟨F,I,Q,L,hF,hI,hQ,hL,hE⟩ := exists_marked_hull_reads
  let A (x : (NonemptyCompacts ℂ×NonemptyCompacts ℂ)× ℂ) := (x.1.1,x.2)
  let Y x := W ((F (A x))⁻¹)
  let V x := I (x.1.2,(Y x)⁻¹)
  let B x := (x.1.2,V x)
  have hA : Measurable A := measurable_fst.fst.prodMk measurable_snd
  have hY : Measurable Y := W.continuous.measurable.comp (hF.comp hA).inv
  have hV : Measurable V := hI.comp (measurable_fst.snd.prodMk hY.inv)
  have hB : Measurable B := measurable_fst.snd.prodMk hV
  let R x := 2*(Q (B x)-Q (A x)).im-(L (B x)-L (A x)).im+a (Y x)
  have hR : Measurable R :=
    (((Complex.continuous_im.measurable.comp ((hQ.comp hB).sub (hQ.comp hA))).const_mul 2).sub
      (Complex.continuous_im.measurable.comp ((hL.comp hB).sub (hL.comp hA)))).add (ha.comp hY)
  refine ⟨R,hR,?_⟩
  intro e e' s t K K' hK hK' hKs hK't hf hf' w hw v hv hvEq
  obtain ⟨hFw,_,hQw,hLw⟩ := hE e s K hK hKs hf w hw.1
  obtain ⟨hFv,hIv,hQv,hLv⟩ := hE e' t K' hK' hK't hf' v hv.1
  have hy : Y ((K,K'),w)=W (chart (e.inv s) w) := by
    dsimp only [Y,A]
    rw [hFw,recipChart_eq hf hw,inv_inv]
  have hv' : V ((K,K'),w)=v := by
    dsimp only [V]
    rw [hy,←hvEq,←recipChart_eq hf' hv,←hFv,hIv]
  simp only [R,A,B,hv',hy,hQw,hLw,hQv,hLv]

/-- Boundary values of the same actual absolute argument are Borel
limits of the interior reads along a fixed radial sequence. -/
theorem exists_boundary_argument_read
    {R : (NonemptyCompacts ℂ×NonemptyCompacts ℂ)× ℂ→ℝ} (hR : Measurable R) :
    ∃ A : (NonemptyCompacts ℂ×NonemptyCompacts ℂ)× ℂ→ℝ,Measurable A ∧
      ∀ K K' q b,Tendsto (fun n=>R ((K,K'),N20_2.rseq q n)) atTop (𝓝 b)→
        A ((K,K'),q)=b := by
  have hr (n : ℕ) : Measurable
      (fun x : (NonemptyCompacts ℂ×NonemptyCompacts ℂ)× ℂ=>R (x.1,N20_2.rseq x.2 n)) :=
    hR.comp (measurable_fst.prodMk ((continuous_const.mul continuous_id).measurable.comp measurable_snd))
  obtain ⟨A,hA,hAe⟩ := exists_measurable_seq_limit (fun n=>Complex.continuous_ofReal.measurable.comp (hr n))
  exact ⟨fun x=>(A x).re,Complex.continuous_re.measurable.comp hA,fun K K' q b hb=>by
    show (A ((K,K'),q)).re=b
    rw [hAe ((K,K'),q) (b:ℂ) (Complex.continuous_ofReal.continuousAt.tendsto.comp hb),Complex.ofReal_re]⟩

end IGBlueprint.Lib.N24_3
