import IGBlueprint.Lib.N6_4TwoTurn
import IGBlueprint.Lib.N62_4ActiveTransition

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex
open scoped NNReal
namespace IGBlueprint.Lib.N62_4
open InteractingSLE N4_5X
open QuantumZipper (H fwdMap fwdMapInv fwdHull logDerivFwd IsForwardSol)

/-- The exact continued argument of the actual stopped transition,
including both physical Loewner logarithms. -/
theorem stopped_transition_lift {a b : Stage}
    (haW : Continuous a.W) (ha0 : a.W 0=0)
    (hbW : Continuous b.W) (hb0 : b.W 0=0)
    {t u : ℝ≥0} {D V : Set ℂ} (hD : IsOpen D) (hV : IsOpen V) (hDH : D⊆H)
    {T G : ℂ→ℂ} {θ : ℂ→ℝ}
    (hTd : DifferentiableOn ℂ T V) (hθ : Lift V T θ)
    (hM : MapsTo (a.unzip t) D V)
    (hLive : MapsTo (T∘a.unzip t) D (H \ fwdHull b.toDrive.realDriver u))
    (hGE : EqOn G (fwdMap b.toDrive.realDriver u ∘ T ∘ a.unzip t) D) :
    Lift D G (fun z=>-N37_3.logTerm a.toDrive.realDriver t z+
      θ (a.unzip t z)+N37_3.logTerm b.toDrive.realDriver u (G z)) := by
  let W₁ := a.toDrive.realDriver
  let W₂ := b.toDrive.realDriver
  have hW₁ : Continuous W₁ := haW.comp continuous_real_toNNReal
  have hW₂ : Continuous W₂ := hbW.comp continuous_real_toNNReal
  have hW₁0 : W₁ 0=0 := by simpa [W₁,Drive.realDriver] using ha0
  have hW₂0 : W₂ 0=0 := by simpa [W₂,Drive.realDriver] using hb0
  have hd₁ := (QuantumZipper.RS.differentiableOn_fwdMapInv hW₁ hW₁0 t.coe_nonneg).mono hDH
  have hGd := ((QuantumZipper.FwdHolo.differentiableOn_fwdMap hW₂ u.coe_nonneg).comp
    (hTd.comp hd₁ hM) hLive).congr hGE
  have hGm : MapsTo G D H := fun z hz=>(hGE hz).symm ▸
    QuantumZipper.FwdHolo.mapsTo_fwdMap hW₂ u.coe_nonneg (hLive hz)
  refine ⟨(((N37_3.continuousOn_logTerm hW₁ hW₁0 t.coe_nonneg).mono hDH).neg.add
    (hθ.1.comp hd₁.continuousOn hM)).add
    ((N37_3.continuousOn_logTerm hW₂ hW₂0 u.coe_nonneg).comp hGd.continuousOn hGm),?_⟩
  intro z hz
  have h1 := N6_4.hasDerivAt_fwdMapInv' hW₁ hW₁0 t.coe_nonneg (hDH hz)
  have h2 := (hTd.differentiableAt (hV.mem_nhds (hM hz))).hasDerivAt
  have h3 := QuantumZipper.FwdHolo.hasDerivAt_fwdMap hW₂ u.coe_nonneg (hLive hz)
  have hder := h3.comp z (h2.comp z h1)
  have harg₁ := argOf_exp (-logDerivFwd W₁ t (a.unzip t z))
  have harg₂ := argOf_mul (hθ.2 _ (hM hz)) harg₁
  have harg₃ := argOf_mul (argOf_exp (logDerivFwd W₂ u (T (a.unzip t z)))) harg₂
  have hInv : b.unzip u (G z)=T (a.unzip t z) := by
    rw [hGE hz]
    exact QuantumZipper.RS.fwdMapInv_fwdMap hW₂ hW₂0 u.coe_nonneg (hLive hz)
  have hlog : N37_3.logTerm W₂ u (G z)=(logDerivFwd W₂ u (T (a.unzip t z))).im := by
    unfold N37_3.logTerm
    exact congrArg Complex.im (congrArg (logDerivFwd W₂ u) hInv)
  have hEq := hGE.deriv hD hz
  rw [hder.deriv] at hEq
  change ArgOf (-N37_3.logTerm W₁ t z+θ (a.unzip t z)+N37_3.logTerm W₂ u (G z)) (deriv G z)
  rw [hEq,hlog]
  convert harg₃ using 1 <;> try rfl <;> simp only [N37_3.logTerm,neg_im,Function.comp_apply,Stage.unzip] <;> ring
  change -(logDerivFwd W₁ t (a.unzip t z)).im + _ + _ = _
  rw [neg_im]
  ring

/-- The continued angle term of the actual stopped inverse tends to zero
along any approach whose physical image tends to a surviving real point. -/
theorem logTerm_limit_of_alive {a : Stage} (hW : Continuous a.W)
    {t : ℝ≥0} {y : ℝ} {v : ℝ→ℂ}
    (hy : IsForwardSol a.toDrive.realDriver (y:ℂ) t v)
    {X : Type} {f : X→ℂ} {L : Filter X}
    (hf : Tendsto (a.unzip t ∘ f) L (𝓝[H] (y:ℂ))) :
    Tendsto (fun z=>N37_3.logTerm a.toDrive.realDriver t (f z)) L (𝓝 0) :=
  (Sec6.tendsto_im_logDerivFwd_of_isForwardSol_real
    (hW.comp continuous_real_toNNReal) t.coe_nonneg hy).comp hf

end IGBlueprint.Lib.N62_4
