import IGBlueprint.Lib.N30_2ConditionalProjection

/-! A conditional noise constraint restricted to an arbitrary event is
closed in the energy norm. Hence the supported noise projection can be
removed from the conditional mean on that event. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace

namespace IGBlueprint.Lib.N30_2EventProjection

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Restriction to an event is a contraction of scalar L² spaces. -/
def restrictLp (s : Set Ω) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 (μ.restrict s) := by
  let T : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 (μ.restrict s) := {
    toFun f := ((Lp.memLp f).restrict s).toLp _
    map_add' f g := by
      rw [← MemLp.toLp_add]
      exact MemLp.toLp_congr _ _ (ae_restrict_of_ae (Lp.coeFn_add f g))
    map_smul' t f := by
      rw [RingHom.id_apply,← MemLp.toLp_const_smul]
      exact MemLp.toLp_congr _ _ (ae_restrict_of_ae (Lp.coeFn_smul t f)) }
  refine T.mkContinuous 1 (fun f => ?_)
  rw [one_mul,Lp.norm_def,Lp.norm_def]
  have hcoe : (T f : Ω → ℝ) =ᵐ[μ.restrict s] f := ((Lp.memLp f).restrict s).coeFn_toLp
  rw [eLpNorm_congr_ae hcoe]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) (eLpNorm_mono_measure _ Measure.restrict_le_self)

/-- The event-restricted L² representative agrees with the actual
original function on that event. -/
theorem coe_restrictLp (s : Set Ω) (f : Lp ℝ 2 μ) :
    (restrictLp (μ := μ) s f : Ω → ℝ) =ᵐ[μ.restrict s] f := ((Lp.memLp f).restrict s).coeFn_toLp

/-- Conditional zero on a fixed event is a closed condition for the
original isonormal process. -/
theorem isClosed_condExp_zero_on (X : E →ₗᵢ[ℝ] Lp ℝ 2 μ)
    {G : MeasurableSpace Ω} (hG : G ≤ mΩ) (s : Set Ω) :
    IsClosed {v : E | condExp G μ (fun ω => X v ω) =ᵐ[μ.restrict s] 0} := by
  let T (v : E) : Lp ℝ 2 (μ.restrict s) := restrictLp (μ := μ) s ((condExpL2 ℝ ℝ hG (X v)) : Lp ℝ 2 μ)
  have heq (v : E) : (condExp G μ (fun ω => X v ω) =ᵐ[μ.restrict s] 0) ↔ T v = 0 := by
    have hc := (Lp.memLp (X v)).condExpL2_ae_eq_condExp (𝕜 := ℝ) hG
    rw [Lp.toLp_coeFn] at hc
    have hT : (T v : Ω → ℝ) =ᵐ[μ.restrict s] condExp G μ (fun ω => X v ω) :=
      (coe_restrictLp s _).trans (ae_restrict_of_ae hc)
    constructor
    · intro hv
      apply Lp.ext
      exact hT.trans (hv.trans (Lp.coeFn_zero ℝ 2 (μ.restrict s)).symm)
    · intro hv
      rw [hv] at hT
      exact hT.symm.trans (Lp.coeFn_zero ℝ 2 (μ.restrict s))
  simp only [heq]
  have hC : Continuous (fun v : E => ((condExpL2 ℝ ℝ hG (X v)) : Lp ℝ 2 μ)) :=
    continuous_subtype_val.comp ((condExpL2 ℝ ℝ hG).continuous.comp X.continuous)
  have hTcont : Continuous T := (restrictLp (μ := μ) s).continuous.comp hC
  exact isClosed_eq hTcont continuous_const

/-- If the supported projection has conditional mean zero on the
event, removing it preserves the original conditional mean there. -/
theorem condExp_orthogonal_component_on (X : E →ₗᵢ[ℝ] Lp ℝ 2 μ)
    (S : Submodule ℝ E) (hS : IsClosed (S : Set E)) {G : MeasurableSpace Ω} {s : Set Ω}
    (hz : ∀ v : S, condExp G μ (fun ω => X v.1 ω) =ᵐ[μ.restrict s] 0) (q : E) :
    condExp G μ (fun ω => X ((Sᗮ).subtypeL ((Sᗮ).subtypeL.adjoint q)) ω) =ᵐ[μ.restrict s]
      condExp G μ (fun ω => X q ω) := by
  let H := Sᗮ
  let a : H := H.subtypeL.adjoint q
  have hd : q-(a : E) ∈ S := by
    have hh : q-(a : E) ∈ Hᗮ := by
      have ha : a = H.orthogonalProjectionOnto q := by dsimp only [a]; rw [H.adjoint_subtypeL]
      rw [ha]
      exact H.sub_starProjection_mem_orthogonal q
    rw [show Hᗮ = S from S.orthogonal_orthogonal_eq_closure.trans hS.submodule_topologicalClosure_eq] at hh
    exact hh
  let d : S := ⟨q-(a : E),hd⟩
  have he : X d.1 = X q-X (a : E) := X.map_sub q a.1
  have hfun : (fun ω => X d.1 ω) =ᵐ[μ] (fun ω => X q ω-X (a : E) ω) := by
    rw [he]
    exact Lp.coeFn_sub _ _
  have hcond := condExp_congr_ae (m := G) hfun
  have hsub := condExp_sub ((Lp.memLp (X q)).integrable one_le_two) ((Lp.memLp (X (a : E))).integrable one_le_two) G
  filter_upwards [hz d,ae_restrict_of_ae hcond,ae_restrict_of_ae hsub] with ω h0 h1 h2
  change condExp G μ (fun x => X (a : E) x) ω = condExp G μ (fun x => X q x) ω
  change condExp G μ (fun x => X d.1 x) ω = condExp G μ (fun x => X q x-X (a : E) x) ω at h1
  change condExp G μ (fun x => X q x-X (a : E) x) ω = condExp G μ (fun x => X q x) ω-condExp G μ (fun x => X (a : E) x) ω at h2
  change condExp G μ (fun x => X d.1 x) ω = 0 at h0
  linarith

end IGBlueprint.Lib.N30_2EventProjection
