import IGBlueprint.Lib.N27_1Pieces
import IGBlueprint.Lib.N27_1_RegularPairs
import IGBlueprint.Lib.N21_2PlaneCode
import IGBlueprint.Lib.N22_1AeMapSourceSigma
import IGBlueprint.Lib.N20_0RecordMeas
import IGBlueprint.Lib.N1_1Cond

/-! Node 27.1, piece 14g: the actual sections of the prepared events. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 200000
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
namespace Bound
variable {Ω : Type} [MeasurableSpace Ω] {d : Exp Ω} {p : d.Plan}
  {k : ℝ} {j n : ℕ} {e : Side} {r : Rc} {c : Frame d.b}
  {W : HField → Measure Ray} {S : Set WallSample} {B : Set Ray}

/-- Under the resampled input, the section of the prepared event has the prepared probability and
reads the real trial. -/
theorem actualSection (hv : d.valid k) (hp : d.prepared k j p) :
    ∀ᵐ r ∂d.P.map d.rc, r ∈ p.E → ∀ᵐ x ∂p.R r, ∀ n,
      MeasurableSet (sectionAt d p x n) ∧
      measureAt d p r x n (sectionAt d p x n) = d.prob p x n ∧
      ∀ᵐ v ∂measureAt d p r x n, Transfer.regular d.b.U (d.z (r.2.2.2 n)) v ∧
        (v ∈ sectionAt d p x n ↔ d.realTrial k j r n x.2 v) := by
  have : IsProbabilityMeasure d.P := hv.1.2.2.1
  obtain ⟨hK, hg, -, -, -, -, -, hR, hG, -, -, hA, -, hae⟩ := hp
  have : IsMarkovKernel p.K := hK
  set good : Set (ℕ → Ray) := {w | ∀ i m, w i m ∈ N20_0.planeCont} with hgood
  have hgoodm : MeasurableSet good := by
    have h : good = ⋂ i, ⋂ m, (fun w : ℕ → Ray => w i m) ⁻¹' N20_0.planeCont := by
      ext w; simp [hgood]
    rw [h]
    exact .iInter fun i => .iInter fun m =>
      ((measurable_pi_apply m).comp (measurable_pi_apply i)) N20_0.measurableSet_planeCont
  have hγ : ∀ i, AEMeasurable (fun x => d.γ x i) d.P := fun i =>
    (measurable_pi_apply i).comp_aemeasurable hg.2.1
  have hcont : ∀ᵐ x ∂d.P, d.γ x ∈ good := by
    have h : ∀ i, ∀ᵐ x ∂d.P, ∀ m, d.γ x i m ∈ N20_0.planeCont := fun i =>
      (ae_of_ae_map (hγ i) (Versions.raySupport hv i).2).mono fun x hx m => (hx.2.1 m).1
    exact (ae_all_iff.2 h).mono fun x hx => hx
  set Gs : Set (Fld d.b.U) := {h | p.K h goodᶜ = 0} with hGs
  have hGm : MeasurableSet Gs :=
    measurableSet_eq_fun (p.K.measurable_coe hgoodm.compl) measurable_const
  have hGa : ∀ᵐ x ∂d.P, d.h x ∈ Gs := by
    obtain ⟨κ, hκm, hκK, hlaw⟩ := N1_1.map_pair_eq_compProd hg
    have h2 : ∀ᵐ z ∂d.P.map (fun x => (d.h x, d.γ x)), z.2 ∈ good := by
      refine (ae_map_iff (hg.1.prodMk hg.2.1) (measurable_snd hgoodm)).2 ?_
      exact hcont
    rw [hlaw] at h2
    have h3 : ∀ᵐ h ∂d.P.map d.h, h ∈ Gs := by
      filter_upwards [Measure.ae_ae_of_ae_compProd h2, hκK] with h hh he
      rw [he] at hh
      exact ae_iff.1 hh
    exact ae_of_ae_map hg.1 h3
  have hGR : ∀ᵐ r ∂d.P.map d.rc, ∀ᵐ x ∂p.R r, x.1 ∈ Gs := by
    have hSm : MeasurableSet {z : Rc × Input d.b | z.2.1 ∈ Gs} :=
      (measurable_fst.comp measurable_snd) hGm
    have hS' : ∀ᵐ z ∂d.P.map (fun x => (d.rc x, d.raw x)), z.2.1 ∈ Gs :=
      (ae_map_iff (hG.1.prodMk hG.2.1) hSm).2 hGa
    obtain ⟨κ, hκm, hκR, hlaw⟩ := N1_1.map_pair_eq_compProd hG
    rw [hlaw] at hS'
    filter_upwards [Measure.ae_ae_of_ae_compProd hS', hκR] with r hr he
    rw [he] at hr
    exact hr
  have hreg := ae_all_iff.2 fun n => (Versions.regularPairs hv hK hg hR hG n).2
  filter_upwards [hae, hreg, hGR] with r h1 h2 h3
  intro hE
  filter_upwards [h1 hE, ae_all_iff.2 h2, h3] with x hx hreg' hxG n
  obtain ⟨hjf, hit⟩ := hx
  have hsec : MeasurableSet (sectionAt d p x n) := measurable_prodMk_left (hA n)
  refine ⟨hsec, ?_, ?_⟩
  · have hev : Measurable (fun w : ℕ → Ray => w (r.2.2.2 n)) :=
      measurable_pi_apply (r.2.2.2 n)
    rw [measureAt, Measure.map_apply hev hsec]
    show p.K x.1 {w | (x.2, w (r.2.2.2 n)) ∈ p.A n} =
      p.K x.1 {w | (x.2, w (p.jf x.2 n)) ∈ p.A n}
    rw [hjf]
  set l := r.2.2.2 n with hl
  let Q : Ray → Prop := fun v => Transfer.regular d.b.U (d.z l) v ∧
    (v ∈ sectionAt d p x n ↔ d.realTrial k j r n x.2 v)
  set μ := p.K x.1 with hμ
  have hQ : ∀ᵐ w ∂μ, Q (w l) := by
    filter_upwards [hreg' n, hit n] with w hw1 hw2
    refine ⟨hw1.1.2.2, ?_⟩
    rw [hjf] at hw2
    exact hw2
  have hcontμ : ∀ᵐ w ∂μ, w ∈ good := ae_iff.2 hxG
  have : Nonempty (ℕ → Ray) := nonempty_of_isProbabilityMeasure μ
  let Φ : (ℕ → Ray) → (ℕ → ℕ → N21_2.PlaneCode) := fun w i m => N21_2.encodePlane (w i m)
  let Ψ : (ℕ → ℕ → N21_2.PlaneCode) → (ℕ → Ray) := fun c i m => N21_2.decodePlane (c i m)
  let Φ1 : Ray → (ℕ → N21_2.PlaneCode) := fun v m => N21_2.encodePlane (v m)
  have hΦ : Measurable Φ := Measurable.of_eval fun i => Measurable.of_eval fun m =>
    N21_2.measurable_encodePlane.comp ((measurable_pi_apply m).comp (measurable_pi_apply i))
  have hΨ : Measurable Ψ := Measurable.of_eval fun i => Measurable.of_eval fun m =>
    N21_2.measurable_decodePlane.comp ((measurable_pi_apply m).comp (measurable_pi_apply i))
  have hΦ1 : Measurable Φ1 := Measurable.of_eval fun m =>
    N21_2.measurable_encodePlane.comp (measurable_pi_apply m)
  have hid : (μ.map Φ).map Ψ = μ := by
    rw [Measure.map_map hΨ hΦ]
    refine (Measure.map_congr ?_).trans Measure.map_id
    filter_upwards [hcontμ] with w hw
    funext i m
    exact N21_2.decodePlane_encode (hw i m)
  have : Nonempty (ℕ → ℕ → N21_2.PlaneCode) := ⟨Φ (Classical.arbitrary _)⟩
  have hc : ∀ᵐ c ∂μ.map Φ, Q (Ψ c l) := by
    have h' : ∀ᵐ w ∂(μ.map Φ).map Ψ, Q (w l) := by rw [hid]; exact hQ
    exact ae_of_ae_map hΨ.aemeasurable h'
  have hevl : Measurable (fun w : ℕ → Ray => w l) := measurable_pi_apply l
  have hcc := N22_1.ae_map_pred_source_sigmaFinite
    (f := fun c : ℕ → ℕ → N21_2.PlaneCode => c l) (measurable_pi_apply l)
    (p := fun cc => Q (fun m => N21_2.decodePlane (cc m))) hc
  have h2' : ∀ᵐ cc ∂(μ.map (fun w => w l)).map Φ1, Q (fun m => N21_2.decodePlane (cc m)) := by
    rw [Measure.map_map hΦ1 hevl]
    rw [Measure.map_map (measurable_pi_apply l) hΦ] at hcc
    exact hcc
  have h3' := ae_of_ae_map hΦ1.aemeasurable h2'
  have h4 : ∀ᵐ v ∂μ.map (fun w => w l), ∀ m, v m ∈ N20_0.planeCont := by
    have hmS : MeasurableSet {v : Ray | ∀ m, v m ∈ N20_0.planeCont} := by
      have h : {v : Ray | ∀ m, v m ∈ N20_0.planeCont} =
          ⋂ m, (fun v : Ray => v m) ⁻¹' N20_0.planeCont := by
        ext v; simp
      rw [h]
      exact .iInter fun m => (measurable_pi_apply m) N20_0.measurableSet_planeCont
    exact (ae_map_iff hevl.aemeasurable hmS).2
      (hcontμ.mono fun w hw m => hw l m)
  show ∀ᵐ v ∂μ.map (fun w => w l), Q v
  filter_upwards [h3', h4] with v hv3 hv4
  have he : (fun m => N21_2.decodePlane (Φ1 v m)) = v :=
    funext fun m => N21_2.decodePlane_encode (hv4 m)
  rw [he] at hv3
  exact hv3

end Bound
end Items
end IGBlueprint.Lib.N27_1.Q025
