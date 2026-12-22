import IGBlueprint.Lib.N29_1ExteriorStep
import IGBlueprint.Lib.N29_1OldTrack
import IGBlueprint.Lib.N25_6AbsoluteChartLift
import IGBlueprint.Lib.N29_1TurnConstant
import IGBlueprint.Lib.ArcTurn

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex
open scoped NNReal Real
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N21_3 N29_1

/-- The exact exterior phase in the centered disk. Its change on an
intact old bank is the transported absolute angular displacement, with
the real branch supplied by the normalized radial logarithms. -/
def diskExteriorPhase (e : PlaneRay) (s : ℝ) (w : ℂ) :=
  2*(extQ e s w).im-(extL e s w).im-π

theorem old_phase_transport {e : PlaneRay} (he : e.generated)
    {s t x y : ℝ} (hst : s<t) (hold : e.oldPoint s t x y) :
    let T := (t-s).toNNReal
    let G := radialInv (e.inward s).W T
    Tendsto (fun w=>diskExteriorPhase e t w-diskExteriorPhase e s (G w))
      (𝓝[D] (cis (y-e.U t))) (𝓝 ((y-e.U t)-(x-e.U s))) := by
  intro T G
  let q := logRatio D G (-(T:ℝ))
  let l := jacobianIntegral (e.inward s).W T
  let δ := (x-e.U s)-(y-e.U t)
  have hT : (T:ℝ)=t-s := Real.coe_toNNReal _ (sub_nonneg.2 hst.le)
  have hst' : s+(T:ℝ)=t := by rw [hT];ring
  have hstep := extLogs_step he s T
  rw [hst'] at hstep
  obtain ⟨hQ,hL,_⟩ := old_point_log_limits he hst hold
  have hQ' : Tendsto q (𝓝[D] (cis (y-e.U t))) (𝓝 ((δ:ℂ)*I)) := hQ
  have hL' : Tendsto (fun w=>(l w).im) (𝓝[D] (cis (y-e.U t))) (𝓝 δ) := hL
  have hQi := (Complex.continuous_im.tendsto _).comp hQ'
  have hQi' : Tendsto (fun w=>(q w).im) (𝓝[D] (cis (y-e.U t))) (𝓝 δ) := by
    simpa [Function.comp_def] using hQi
  have hlim := (hQi'.const_mul (-2 : ℝ)).add hL'
  have heq : -2*δ+δ=(y-e.U t)-(x-e.U s) := by dsimp [δ];ring
  rw [heq] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  obtain ⟨hq,hl⟩ := hstep w hw
  change extQ e t w=extQ e s (G w)-q w-(T:ℂ) at hq
  change extL e t w=extL e s (G w)-l w-(T:ℂ) at hl
  unfold diskExteriorPhase
  rw [hq,hl]
  simp only [Complex.sub_im,Complex.ofReal_im]
  ring

/-- Exact phase transport cancels the lifted disk angle shift and the
derivative angle shift at any surviving real anchor. This is the
normalization identity used to compare the two physical chart lifts. -/
theorem anchor_phase_cancel {B₁ B₂ δ₁ δ₂ θ₁ θ₂ : ℂ→ℝ}
    {L : Filter ℂ} {d : ℝ}
    (hB : Tendsto (fun z=>B₂ z-B₁ z) L (𝓝 d))
    (hδ : Tendsto (fun z=>δ₂ z-δ₁ z) L (𝓝 d))
    (hθ : Tendsto (fun z=>θ₂ z-θ₁ z) L (𝓝 d)) :
    Tendsto (fun z=>(B₂ z-2*δ₂ z+θ₂ z)-(B₁ z-2*δ₁ z+θ₁ z)) L (𝓝 0) := by
  have h := (hB.sub (hδ.const_mul 2)).add hθ
  have hd : d-2*d+d=0 := by ring
  rw [hd] at h
  refine h.congr' (Filter.Eventually.of_forall fun z=>?_ )
  ring

/-- Two continuous geometric lifts of a single derivative coincide on
the entire surviving slit domain if their difference tends to zero at one
protected boundary point. Neither lift must have an individual limit. -/
theorem phase_eq_of_boundary_cancel {X : Type} [TopologicalSpace X]
    {A : Set X} (hA : IsPreconnected A) {L : Filter X} [NeBot L]
    (hLA : A ∈ L) {a b : X→ℝ} {v : X→ℂ}
    (ha : ContinuousOn a A) (hb : ContinuousOn b A)
    (hArg : ∀ z∈A,ArgOf (a z) (v z) ∧ ArgOf (b z) (v z))
    (hlim : Tendsto (fun z=>a z-b z) L (𝓝 0)) : EqOn a b A := by
  intro x hx
  have hEq : (fun z=>a z-b z)=ᶠ[L] fun _=>a x-b x := by
    filter_upwards [hLA] with z hz
    exact connected_turn_constant hA (ha.sub hb)
      (fun w hw=>ArcTurn.argOf_sub (hArg w hw).1 (hArg w hw).2) hz hx
  have ht : Tendsto (fun z=>a z-b z) L (𝓝 (a x-b x)) :=
    tendsto_const_nhds.congr' hEq.symm
  exact sub_eq_zero.1 (tendsto_nhds_unique ht hlim)

end IGBlueprint.Lib.N25_6
