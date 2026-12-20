import IGBlueprint.Lib.N22_1CommonShiftGaussian
import IGBlueprint.Lib.N21_2AnchorRestrict
import IGBlueprint.Lib.N22_1CutCore
import IGBlueprint.Lib.N22_1ShiftedGaussianReader

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N25_2 LQGMetric InteractingSLE.GFF N21_2 LQGMetric

/-- Common Gaussian projection data identify a single conditional
kernel for a proper field and the real unpinned plane intensity. The
observed translate is retained in the reader at every real pin. -/
theorem common_shifted_conditional_gaussian_retained {Ω Ξ : Type}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω} [IsProbabilityMeasure P]
    {Q : Measure Ξ} [IsProbabilityMeasure Q] {A Y : Window} (hYA : Y≤A)
    {H : Ω→Fld A} {G : Ξ→Fld A} (hH : Measurable H) (hG : Measurable G)
    (φ : ℕ→Test Y) (k : ℝ) (hφ : ∀ n,mass (φ n)=k)
    (a b : ℕ→ℝ) (m n : ℝ) {X E : Ω→ℝ} {Z D L : Ξ→ℝ} {F : Ω×ℝ→ℝ}
    (hX : TendstoInMeasure P (fun i ω=>restrictDist Y (H ω) (φ i)-a i) atTop X)
    (hZ : TendstoInMeasure Q (fun i ω=>restrictDist Y (G ω) (φ i)-b i) atTop Z)
    (hDiff : Tendsto (fun i=>b i-a i) atTop (𝓝 (n-m)))
    (hE : Measurable E) (hD : Measurable D) (hEI : IndepFun H E P) (hDI : IndepFun G D Q)
    (v : ℝ≥0) (hEL : P.map E=gaussianReal 0 v) (hDL : Q.map D=gaussianReal 0 v)
    (hF : F=ᵐ[P.prod volume] fun x=>X x.1+E x.1+m+k*x.2)
    (hL : L=ᵐ[Q] fun ω=>Z ω+D ω+n) :
    ∃ r : Fld Y→ℝ,Measurable r ∧
      Given (P.prod volume) (fun x=>shift (H x.1) x.2) F (fun y=>gaussianReal (r (restrictDist Y y)) v) ∧
      Given Q G L (fun y=>gaussianReal (r (restrictDist Y y)) v) := by
  obtain ⟨r,hr,hPr,hQr⟩ := common_shift_predictor_read (H:=restrictDist Y ∘ H) (G:=restrictDist Y ∘ G) φ k hφ a b m n hX hZ hDiff
  refine ⟨r,hr,?_,?_⟩
  · have hRm : Measurable (fun z : Fld A×ℝ=>shift z.1 z.2) := measurable_shift_eval.comp measurable_swap
    apply given_shifted_gaussian_reader hH hE hEI hEL hRm (hr.comp (measurable_restrictDist Y))
    have hPr' : ∀ᵐ x∂P.prod (volume:Measure ℝ),∀ c,r (shift (restrictDist Y (H x.1)) c)=X x.1+m+k*c :=
      Measure.quasiMeasurePreserving_fst.ae hPr
    filter_upwards [hF,hPr'] with x hx hy
    have hshift : restrictDist Y (shift (H x.1) x.2)=shift (restrictDist Y (H x.1)) x.2 := by
      simpa only [restrictField_eq hYA] using N21_2.restrict_shift hYA (H x.1) x.2
    change F x=r (restrictDist Y (shift (H x.1) x.2))+E x.1
    rw [hshift,hx,hy]
    ring
  · apply given_gaussian_of_reader hG hD hDI hDL (hr.comp (measurable_restrictDist Y))
    filter_upwards [hL,hQr] with x hx hy
    change L x=r (restrictDist Y (G x))+D x
    simp only [Function.comp_apply] at hy
    rw [hx,hy]
    ring

end IGBlueprint.Lib.N22_1
