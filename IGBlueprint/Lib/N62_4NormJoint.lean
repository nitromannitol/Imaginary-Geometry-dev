import IGBlueprint.Lib.N62_4NormPair
import IGBlueprint.Lib.N62_4NormFiltration
import IGBlueprint.Lib.N62_4NormReads
import IGBlueprint.Lib.N62_4NormWeight

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N62_4
open InteractingSLE N4_1 N7_1N
open InteractingSLE.LP (amRepL amRep)

/-- Equal weighted position reads and a transported evolution preserve the
actual joint optional coupling, using the driver-only killed filtration. -/
theorem optionalCoupling_same_weights {k : ℝ} {w v : Word} {Ω : Type}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
    {W B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {h : Ω → HField}
    {VL : Fin w.left.length → ℝ≥0 → Ω → ℝ} {VR : Fin w.right.length → ℝ≥0 → Ω → ℝ}
    {VL' : Fin v.left.length → ℝ≥0 → Ω → ℝ} {VR' : Fin v.right.length → ℝ≥0 → Ω → ℝ}
    (hC : IsOptionalHullCoupling k w.xL w.xR w.ρL w.ρR P F W VL VR B ζ h)
    (hE : IsIntegratedSLEEvolution k v.xL v.xR v.ρL v.ρR P F W VL' VR' B ζ)
    (hL : ∀ f : ℝ→ℝ,(∑ i,f (w.xL i)*w.ρL i)=(∑ i,f (v.xL i)*v.ρL i))
    (hR : ∀ f : ℝ→ℝ,(∑ i,f (w.xR i)*w.ρR i)=(∑ i,f (v.xR i)*v.ρR i)) :
    IsOptionalHullCoupling k v.xL v.xR v.ρL v.ρR P F W VL' VR' B ζ h := by
  have hX' := Coupling.IsIntegratedSLEEvolution.isMeasurableKilledDriving hE
  have hc := hC.1.2.2.2.2.mono fun ω hp=>hp.2.2.2.1
  have hread := hC.1.2.2.2.2.mono fun ω hp (t : ℝ≥0) (ht : (t : ℝ≥0∞)<ζ ω)=>force_record_reads hp ht
  have hread' := hE.2.2.2.2.mono fun ω hp (t : ℝ≥0) (ht : (t : ℝ≥0∞)<ζ ω)=>force_record_reads hp ht
  refine optionalCoupling_same_driver hC hE hX' (fun hX=>?_) ?_ ?_
  · rw [drivingFiltration_eq_driver hX hc hread,drivingFiltration_eq_driver hX' hc hread']
  · intro y hy
    exact congrFun (forceBoundaryData_same_sums id id hL hR) y
  · filter_upwards [hread,hread'] with ω hω hω' t ht
    obtain ⟨hWL,hWR⟩ := hω t ht
    obtain ⟨hVL,hVR⟩ := hω' t ht
    let fL (x : ℝ) := recordLeft x (W · ω) t-W t ω
    let fR (x : ℝ) := recordRight x (W · ω) t-W t ω
    have he := forceBoundaryData_same_sums (k := k) fL fR hL hR
    have eL : (fun i=>VL i t ω-W t ω)=fL ∘ w.xL := funext fun i=>congrArg (·-W t ω) (hWL i)
    have eR : (fun i=>VR i t ω-W t ω)=fR ∘ w.xR := funext fun i=>congrArg (·-W t ω) (hWR i)
    have eL' : (fun i=>VL' i t ω-W t ω)=fL ∘ v.xL := funext fun i=>congrArg (·-W t ω) (hVL i)
    have eR' : (fun i=>VR' i t ω-W t ω)=fR ∘ v.xR := funext fun i=>congrArg (·-W t ω) (hVR i)
    dsimp only
    rw [eL,eR,eL',eR']
    intro y hy
    exact congrFun he y

/-- The actual joint law of the Steps flow word equals the original joint
curve and field law, including passive marks and coincident force labels. -/
theorem paired_normalized {k : ℝ} (hk : 0<k) {w : Word} (hw : w.ordered) :
    paired k (fw k w)=paired k w := by
  let W := N6_3.seeded w
  let v := fw k w
  have hwW : W.ordered := N6_3.ordered_more hw
  have hv : v.ordered := (norm_word hk hw).1
  obtain ⟨e,X,h,⟨hXm,⟨F,B,hP,hC,-⟩,hae⟩,-⟩ := coupled_spec hk hwW
  letI := hP
  have hgen := hae.mono fun ω hω=>hω.2
  have hL : ∀ i, i ∉ range (Fin.succOrderEmb w.left.length) → W.ρL i=0 := by
    rintro ⟨n,hn⟩ hi
    cases n with
    | zero => rfl
    | succ m => exact absurd ⟨⟨m,Nat.lt_of_succ_lt_succ hn⟩,rfl⟩ hi
  have hR : ∀ i, i ∉ range (Fin.succOrderEmb w.right.length) → W.ρR i=0 := by
    rintro ⟨n,hn⟩ hi
    cases n with
    | zero => rfl
    | succ m => exact absurd ⟨⟨m,Nat.lt_of_succ_lt_succ hn⟩,rfl⟩ hi
  have hwE := N1_1.evo_congr (xL' := w.xL) (xR' := w.xR) (ρL' := w.ρL) (ρR' := w.ρR) rfl rfl rfl rfl
    (hC.1.compEmb (Fin.succOrderEmb w.left.length) (Fin.succOrderEmb w.right.length) hL hR)
  obtain ⟨eL,eR,h1L,h1R,h2L,h2R,h3L,h3R⟩ := norm_embeddings hk hw
  have hvE := N1_1.evo_congr (xL' := v.xL) (xR' := v.xR) (ρL' := v.ρL) (ρR' := v.ρR)
    (funext h1L) (funext h1R) (funext h2L) (funext h2R) ((hC.1.amalgamate hwW).compEmb eL eR h3L h3R)
  have hwC := optionalCoupling_same_weights hC hwE (fun f=>(seeded_weighted_sums w f).1)
    (fun f=>(seeded_weighted_sums w f).2)
  have hvC := optionalCoupling_same_weights hC hvE (fun f=>(normalized_weighted_sums hk hw f).1.symm)
    (fun f=>(normalized_weighted_sums hk hw f).2.symm)
  have hwLaw := pathOf_drop hk hw hwC hXm hgen
  have hvLaw := pathOf_drop hk hv hvC hXm hgen
  exact hvLaw.2.symm.trans hwLaw.2

end IGBlueprint.Lib.N62_4
