import IGBlueprint.Lib.N3_2ZhanFieldJets
import IGBlueprint.Lib.N3_2ZhanJetLift

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace IGBlueprint.Lib.N3_2

/-- All primitive scalar factors of the actual log-density prior to
composition with the moving two-hull geometry. Coordinates are the
three signed physical gaps, target derivative, determinant, cross
ratio, two image derivatives, image-driver gap, and Schwarzian integral. -/
def intermediateLogPrimitive (k ρ : ℝ) (z : Fin 10→ℝ) : ℝ :=
  intermediateOneLog k ρ (z 0) (z 1) (z 2) (z 3)-ρ*(k-4-ρ)/(4*k)*Real.log (z 4)+
    Real.log (intermediateV k ρ (z 5))+
    ((6-k)/(2*k)*(Real.log (z 6)+Real.log (z 7)-2*Real.log (z 8))-
      (8-3*k)*(6-k)/(2*k)*z 9)

/-- The open analytic domain of these primitive factors on positive
protected rectangles. The Schwarzian integral may have either sign. -/
def safeLogPrimitive : Set (Fin 10→ℝ) :=
  {z| (∀ i : Fin 9,z (Fin.castSucc i)≠0) ∧ z 5∈Ioo (0:ℝ) 1}

theorem isOpen_safeLogPrimitive : IsOpen safeLogPrimitive := by
  rw [show safeLogPrimitive=(⋂ i : Fin 9,{z : Fin 10→ℝ|z (Fin.castSucc i)≠0})∩
    (fun z : Fin 10→ℝ=>z 5)⁻¹' Ioo (0:ℝ) 1 by ext z;simp [safeLogPrimitive]]
  exact (isOpen_iInter_of_finite fun i=>isOpen_ne_fun (continuous_apply _) continuous_const).inter
    (isOpen_Ioo.preimage (continuous_apply _))

theorem intermediateLogPrimitive_smooth {k ρ : ℝ} (hk : 0<k) (hk4 : k<4) (hρ : 0≤ρ) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (intermediateLogPrimitive k ρ) safeLogPrimitive := by
  have hcoord (i : Fin 10) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z : Fin 10→ℝ=>z i) :=
    (ContinuousLinearMap.proj i).contDiff
  have hlog (i : Fin 9) : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun z : Fin 10→ℝ=>Real.log (z (Fin.castSucc i))) safeLogPrimitive :=
    (hcoord _).contDiffOn.log (fun _ hz=>hz.1 i)
  have hV : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (intermediateV k ρ) (Ioo (0:ℝ) 1) := by
    have hU := (intermediateU_smooth_positive hk hk4 hρ).1.mono
      (show Ioo (0:ℝ) 1⊆Ioo (-1:ℝ) 1 from fun t ht=>⟨by linarith [ht.1],ht.2⟩)
    exact (contDiffOn_id.rpow_const_of_ne (fun _ ht=>ht.1.ne') (p:=ρ/k)).mul hU
  have hVL := (hV.log (fun _ hz=>(intermediateV_pos hk hk4 hρ hz).ne')).comp
    (hcoord 5).contDiffOn (fun z hz=>hz.2)
  have h₀ := (hlog 0).const_mul (-ρ/k)
  have h₁ := (hlog 1).const_mul (-(k-6-ρ)/k)
  have h₂ := (hlog 2).const_mul (-ρ*(k-6-ρ)/(2*k))
  have h₃ := (hlog 3).const_mul ((ρ+2)*(k-6-ρ)/(4*k))
  have h₄ := (hlog 4).const_mul (ρ*(k-4-ρ)/(4*k))
  have h₆ := hlog 6
  have h₇ := hlog 7
  have h₈ := (hlog 8).const_mul 2
  have h₉ := (hcoord 9).contDiffOn.const_mul ((8-3*k)*(6-k)/(2*k))
  simpa [intermediateLogPrimitive,intermediateOneLog,Pi.add_apply,Pi.sub_apply] using
    (((((h₀.add h₁).add h₂).add h₃).sub h₄).add hVL).add
      (((h₆.add h₇).sub h₈).const_mul ((6-k)/(2*k)) |>.sub h₉)

/-- The primitive expression composes to the exact actual field. -/
theorem intermediateLogPrimitive_eq {k ρ P Q Z J D O O1 C B L A A1 x : ℝ} :
    intermediateLogPrimitive k ρ ![x-P,x-Q,Z,J,D,intermediateCross A B C O,A1,O1,A-O,L]=
      intermediateLogField k ρ P Q Z J D O O1 C B L A A1 x := by
  simp [intermediateLogPrimitive,intermediateLogField,intermediateNFLog]

end IGBlueprint.Lib.N3_2
