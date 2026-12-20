import IGBlueprint.Lib.N22_1CommonShiftReader
import IGBlueprint.Lib.N22_1ShiftedGaussianReader

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N21_2 LQGMetric

/-- Common Gaussian projection data identify a single conditional
kernel for a proper field and the real unpinned plane intensity. The
observed translate is retained in the reader at every real pin. -/
theorem common_shifted_conditional_gaussian {Ω Ξ : Type}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω} [IsProbabilityMeasure P]
    {Q : Measure Ξ} [IsProbabilityMeasure Q] {Y : Window}
    {H : Ω→Fld Y} {G : Ξ→Fld Y} (hH : Measurable H) (hG : Measurable G)
    (φ : ℕ→Test Y) (k : ℝ) (hφ : ∀ n,mass (φ n)=k)
    (a b : ℕ→ℝ) (m n : ℝ) {X E : Ω→ℝ} {Z D L : Ξ→ℝ} {F : Ω×ℝ→ℝ}
    (hX : TendstoInMeasure P (fun i ω=>H ω (φ i)-a i) atTop X)
    (hZ : TendstoInMeasure Q (fun i ω=>G ω (φ i)-b i) atTop Z)
    (hDiff : Tendsto (fun i=>b i-a i) atTop (𝓝 (n-m)))
    (hE : Measurable E) (hD : Measurable D) (hEI : IndepFun H E P) (hDI : IndepFun G D Q)
    (v : ℝ≥0) (hEL : P.map E=gaussianReal 0 v) (hDL : Q.map D=gaussianReal 0 v)
    (hF : F=ᵐ[P.prod volume] fun x=>X x.1+E x.1+m+k*x.2)
    (hL : L=ᵐ[Q] fun ω=>Z ω+D ω+n) :
    ∃ r : Fld Y→ℝ,Measurable r ∧
      Given (P.prod volume) (fun x=>shift (H x.1) x.2) F (fun y=>gaussianReal (r y) v) ∧
      Given Q G L (fun y=>gaussianReal (r y) v) := by
  obtain ⟨r,hr,hPr,hQr⟩ := common_shift_predictor_read φ k hφ a b m n hX hZ hDiff
  refine ⟨r,hr,?_,?_⟩
  · have hRm : Measurable (fun z : Fld Y×ℝ=>shift z.1 z.2) := measurable_shift_eval.comp measurable_swap
    apply given_shifted_gaussian_reader hH hE hEI hEL hRm hr
    have hPr' : ∀ᵐ x∂P.prod (volume:Measure ℝ),∀ c,r (shift (H x.1) c)=X x.1+m+k*c :=
      Measure.quasiMeasurePreserving_fst.ae hPr
    filter_upwards [hF,hPr'] with x hx hy
    rw [hx,hy]
    ring
  · apply given_gaussian_of_reader hG hD hDI hDL hr
    filter_upwards [hL,hQr] with x hx hy
    rw [hx,hy]
    ring

end IGBlueprint.Lib.N22_1
