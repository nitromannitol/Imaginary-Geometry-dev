import IGBlueprint.Lib.N78_MocKer
import IGBlueprint.Lib.N78_KmvOff

/-!
# Node 78.1, `ContSidesStep`: the conditional mean in the fibres of the seed line

`fib_fib`: a conditional law of a conditional law. `path_mean`: the mean of a field given its boundary line is `flowMean`.
`fibre_mean`: in almost every fibre of the seed line the conditional mean `T` of the field, seen in the slit, is `flowMean` of the chord.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Mvc

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N78_Moc
open IGBlueprint.Lib.N42_1Fin (fib GaussOn condExp_readSigma)
open IGBlueprint.Lib.N62_7Fin (Slit)

/-- **The conditional laws of a conditional law** are those given the pair. -/
theorem fib_fib {Ω C R : Type} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace C] [StandardBorelSpace C] [MeasurableSpace R]
    [StandardBorelSpace R] {P : Measure Ω} [IsProbabilityMeasure P] {c : Ω → C} {r : Ω → R} (hc : Measurable c) (hr : Measurable r) :
    ∀ᵐ ω₀ ∂P, ∀ᵐ ω ∂fib P c ω₀, fib (fib P c ω₀) r ω = fib P (fun ω => (c ω, r ω)) ω := by
  have hcr : Measurable fun ω => (c ω, r ω) := hc.prodMk hr
  have h1 : ∀ᵐ ω₀ ∂P, ∀ s : Finset ℕ, (fib P c ω₀)[(AeFactor.piGen Ω s).indicator (fun _ => (1 : ℝ)) | observed r] =ᵐ[fib P c ω₀]
      P[(AeFactor.piGen Ω s).indicator (fun _ => (1 : ℝ)) | observed fun ω => (c ω, r ω)] :=
    ae_all_iff.2 fun s => N42_1Fin.tower_real hc hr ((integrable_const 1).indicator (AeFactor.measurableSet_piGen s))
  have h2 : ∀ᵐ ω₀ ∂P, ∀ᵐ ω ∂fib P c ω₀, ∀ s : Finset ℕ, (fib P (fun ω => (c ω, r ω)) ω).real (AeFactor.piGen Ω s) =
      (P[(AeFactor.piGen Ω s).indicator (fun _ => (1 : ℝ)) | observed fun ω => (c ω, r ω)]) ω :=
    CondKernelAe.ae_ae_condExpKernel (m := observed c) (ae_all_iff.2 fun s =>
      condExpKernel_ae_eq_condExp hcr.comap_le (AeFactor.measurableSet_piGen s))
  filter_upwards [h1, h2] with ω₀ a1 a2
  have h3 : ∀ᵐ ω ∂fib P c ω₀, ∀ s : Finset ℕ, (fib (fib P c ω₀) r ω).real (AeFactor.piGen Ω s) =
      ((fib P c ω₀)[(AeFactor.piGen Ω s).indicator (fun _ => (1 : ℝ)) | observed r]) ω :=
    ae_all_iff.2 fun s => condExpKernel_ae_eq_condExp hr.comap_le (AeFactor.measurableSet_piGen s)
  filter_upwards [a2, h3, ae_all_iff.2 a1] with ω b1 b2 b3
  refine AeFactor.ext_piGen fun s => ?_
  have h4 := (b2 s).trans ((b3 s).trans (b1 s).symm)
  rwa [measureReal_def, measureReal_def, ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)] at h4

variable {k q : ℝ} {v w : Word} {z : ℂ}

/-- **The mean given the curve**, for a field with the law of a word on another space. -/
theorem path_mean (hk : flowing k) (hv : v.ready) {κ : Measure HField} [IsProbabilityMeasure κ] {Y : HField → HField} (hY : Measurable Y)
    (hlaw : κ.map Y = v.field k) (φ : HTest) :
    κ[fun h => Y h φ | observed fun h => graphPath k v (Y h)] =ᵐ[κ] fun h => ∫ u, flowMean k v (graphPath k v (Y h)) u * φ u := by
  have hG := N47_3Fin.graph_spec hk.1 (ready_ordered hv)
  have hgff := N78_Mco.gff_word k v
  have hP : IsProbabilityMeasure (v.field k) := hgff.1
  have K := path_kern hk hv
  have hi : Integrable (fun h : HField => h φ) (v.field k) := N26_1Fin.gff_integrable hgff φ
  have hi' : Integrable (fun h => Y h φ) κ := (show Integrable (fun h : HField => h φ) (κ.map Y) by rw [hlaw]; exact hi).comp_measurable hY
  have hp : Measurable fun h => graphPath k v (Y h) := hG.1.comp hY
  obtain ⟨m1, m2, m3⟩ := N78_Kme.flowMean_stopped k hk.1 hk.2 v hv ∅ isClosed_empty
  simp only [N78_Kmn.through_none] at m2 m3
  rw [← graph_law hk hv] at m2
  have m2' := ae_of_ae_map (hG.1.prodMk measurable_id).aemeasurable m2
  have m4 : ∀ᵐ h ∂κ, regular hWin (flowMean k v (graphPath k v (Y h))) φ = ∫ u, flowMean k v (graphPath k v (Y h)) u * φ u :=
    ae_of_ae_map hY.aemeasurable (by rw [hlaw]; exact m2'.mono fun h a => N25_2.regular_apply a.1 φ)
  have a2 := N32_3Fin.condExp_pull (P := κ) hY.aemeasurable hlaw (F := graphPath k v) hG.1.aemeasurable
    (f := fun h : HField => ((h φ : ℝ) : ℂ)) hi.ofReal
  have b2 := condExp_readSigma hp hi'
  have c2 : ∀ᵐ h ∂κ, (v.field k)[fun h : HField => h φ | readSigma (v.field k) (graphPath k v)] (Y h) = regular hWin (flowMean k v (graphPath k v (Y h))) φ :=
    ae_of_ae_map hY.aemeasurable (by rw [hlaw]; exact K.condExp_apply hgff φ)
  have d1 := Complex.ofRealCLM.comp_condExp_comm (μ := v.field k) (m := readSigma (v.field k) (graphPath k v)) hi
  have d1' : ∀ᵐ h ∂κ, _ := ae_of_ae_map hY.aemeasurable (by rw [hlaw]; exact d1)
  have d2 := Complex.ofRealCLM.comp_condExp_comm (μ := κ) (m := readSigma κ fun h => graphPath k v (Y h)) hi'
  filter_upwards [a2, b2, c2, d1', d2, m4] with h a2 b2 c2 d1 d2 e
  rw [← b2, ← e, ← c2]
  have : ((κ[fun h => Y h φ | readSigma κ fun h => graphPath k v (Y h)] h : ℝ) : ℂ) =
      ((v.field k)[fun h : HField => h φ | readSigma (v.field k) (graphPath k v)] (Y h) : ℝ) := (d2.trans a2.symm).trans d1.symm
  exact_mod_cast this

/-- **The means given the seed line and its continuation**, for all tests at once, in the fibres of the seed line. -/
theorem fibre_all (hq : flowing q) (hz : z ∈ H) {C : HField → Curve} (hC : Measurable C) {T : HField → HField} {A : HField → Set ℂ}
    (hA : ∀ᵐ h ∂w.field q, IsOpen (A h) ∧ A h ⊆ H)
    (hG : ∀ φ : HTest, (w.field q)[fun h : HField => cis (h φ) | observed fun h => (cod q w z h, C h)] =ᵐ[w.field q]
      fun h => charGaussian (T h φ) (greenCov (A h) φ φ)) :
    ∀ᵐ h₀ ∂w.field q, ∀ᵐ h ∂fib (w.field q) (cod q w z) h₀, ∀ φ : HTest, ∫ h' : HField, h' φ ∂fib (fib (w.field q) (cod q w z) h₀) C h = T h φ := by
  have hsb : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have : StandardBorelSpace Curve := N56_3Fin.borel_curve
  have hd := meas_cod (w := w) hq hz
  filter_upwards [fib_fib (P := w.field q) hd hC, CondKernelAe.ae_ae_condExpKernel (m := observed (cod q w z)) (N43_5Fin.all_means (hd.prodMk hC) hA hG)]
    with h₀ a1 a2
  filter_upwards [a1, a2] with h b1 b2 φ
  rw [b1]; exact b2 φ

/-- **The mean in the slit**, against one test. -/
theorem fibre_mean (hq : flowing q) (hw : w.legal) {C : HField → Curve} (hC : Measurable C) {T : HField → HField} {h₀ : HField} (F : Fibre q w z h₀)
    (hG : Goes (arr q w z h₀)) (he : ∀ᵐ h ∂fib (w.field q) (cod q w z) h₀, C h = contLine q w z h)
    (hT : ∀ᵐ h ∂fib (w.field q) (cod q w z) h₀, ∀ φ : HTest, ∫ h' : HField, h' φ ∂fib (fib (w.field q) (cod q w z) h₀) C h = T h φ) (χ : HTest) :
    ∀ᵐ h ∂fib (w.field q) (cod q w z) h₀, pullAdd hWin (Uy (arr q w z h).stem (cor q w z h)) (my q (arr q w z h).stem (cor q w z h)) (T h) χ =
      ∫ u, flowMean q (contWord q w z h) (chd q w z h) u * χ u := by
  have hsb : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hκ : IsProbabilityMeasure (fib (w.field q) (cod q w z) h₀) := inferInstance
  set κ := fib (w.field q) (cod q w z) h₀
  set L := (arr q w z h₀).stem
  obtain ⟨S, hc, hl, hs⟩ := F.goes hG
  obtain ⟨r1, r2⟩ := corner_word hq hw S hG
  set y := cor q w z h₀
  obtain ⟨d1, d2, d3, d4⟩ := Dy_facts S y
  have cU := Uy_conf S y
  let Y : HField → HField := fun h => pullAdd hWin (Uy L y) (my q L y) h
  have hY : Measurable Y := cU.meas_pull hc
  let r : HField → Curve := fun h => graphPath q (contWord q w z h₀) (Y h)
  have hr : Measurable r := (N47_3Fin.graph_spec hq.1 r1.1).1.comp hY
  have hsame : ∀ᵐ h ∂κ, r h = chd q w z h ∧ Inn (r h) ∧ C h = (r h).map (Fy L y) := by
    filter_upwards [he, F.same, hs, chord_fib hq hw F hG] with h a1 ⟨_, a2, a3⟩ ⟨a4, _, _⟩ ⟨a5, a6⟩
    have e : r h = chd q w z h := a5.symm
    refine ⟨e, e ▸ a6, ?_⟩
    rw [a1, contLine_eq (a3.2 hG), a4, a2, e]
    exact Fy_map S y a6.sub
  have hinj : InjOn (fun c : Curve => c.map (Fy L y)) {c | Inn c} := fun c hc c' hc' h =>
    inn_inj (Fy_cont S y) (Fy_inj S y) (Fy_off S y) hc hc' h
  have : Nonempty Curve := ⟨Curve.const pole⟩
  have : StandardBorelSpace Curve := N56_3Fin.borel_curve
  have hsig : readSigma κ C = readSigma κ r := sig_eq hC hr (Φ := fun c => c.map (Fy L y))
    (Φ' := Function.invFunOn (fun c : Curve => c.map (Fy L y)) {c | Inn c}) (hsame.mono fun h a => a.2.2)
    (hsame.mono fun h a => by rw [a.2.2]; exact (hinj.leftInvOn_invFunOn a.2.1).symm)
  have hfree : GaussOn κ (Dy L ∪ Uy L y '' H) id := by rw [d4]; exact F.free
  have hint : ∀ φ : HTest, Integrable (fun h : HField => h φ) κ := fun φ => (hfree.memLp measurable_id (d1.union (cU.isOpen QuantumZipper.isOpen_H subset_rfl))
    (union_subset d3 (image_subset_iff.2 cU.maps)) φ).integrable one_le_two
  set ψ := cU.push χ
  have e1 : κ[fun h : HField => h ψ | observed C] =ᵐ[κ] fun h => ∫ h' : HField, h' ψ ∂fib κ C h :=
    condExp_ae_eq_integral_condExpKernel hC.comap_le (hint ψ)
  have e2 : κ[fun h : HField => h ψ | observed C] =ᵐ[κ] κ[fun h : HField => h ψ | observed r] := by
    have a := condExp_readSigma hC (hint ψ)
    rw [hsig] at a
    exact a.symm.trans (condExp_readSigma hr (hint ψ))
  have e3 := path_mean hq r1 hY hl χ
  have key : (fun h : HField => Y h χ) = (fun h : HField => h ψ) + fun _ => ∫ u, my q L y u * χ u := funext fun h => cU.pull hc h χ
  have e4 : κ[fun h : HField => Y h χ | observed r] =ᵐ[κ] fun h => (κ[fun h : HField => h ψ | observed r]) h + ∫ u, my q L y u * χ u := by
    rw [key]
    have hcst := condExp_const (μ := κ) hr.comap_le (∫ u, my q L y u * χ u)
    exact (condExp_add (hint ψ) (integrable_const _) _).trans (Eventually.of_forall fun h => congrArg (_ + ·) (congrFun hcst h))
  filter_upwards [hT, e1, e2, e3, e4, hsame, F.same, hs] with h a0 a1 a2 a3 a4 a5 ⟨_, a6, _⟩ ⟨a7, a8, _⟩
  rw [a6, a7, a8, ← a5.1]
  refine (cU.pull hc (T h) χ).trans ?_
  rw [show T h (cU.push χ) = (κ[fun h : HField => h ψ | observed r]) h by rw [← a0 ψ, ← a2, a1]]
  exact a4.symm.trans a3

end IGBlueprint.Lib.N78_Mvc
