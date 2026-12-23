import IGBlueprint.Lib.N73_1FinKer

/-! Continuing a random generated ray, from a deterministic cut on, by the
dynamics of other parameters. After the cut the joined ray restarts with the
radial kernel of the new parameters at every deterministic time. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N73_1Fin

open IGBlueprint IGBlueprint.Lib.N20_0 QuantumZipper.RS RadTransfer

theorem measurable_past (v : ℝ) : Measurable fun a : PlaneRay => a.past v := by
  refine Measurable.of_eval fun r => ?_
  exact (measurable_cis.comp ((measurable_pi_apply _).comp measurable_planeU)).prodMk
    (((measurable_pi_apply _).comp measurable_planeX).prodMk ((measurable_pi_apply _).comp measurable_planeη))

theorem exists_recordKernel {q ρ : ℝ} (μ : ℝ) (hq : 0 < q) (hρ : -2 < ρ) :
    ∃ k : PlaneRecord → Measure Radial, Measurable k ∧ (∀ z, IsProbabilityMeasure (k z)) ∧
      ∀ z ∈ legalPlaneRecord ρ, k z = radial q (-μ) z.2.2 := by
  obtain ⟨W, hW, hB, -⟩ := exists_wiener
  haveI := hW
  have hΨ := measurable_planeSolver (μ := μ) hq hρ
  let k (z : PlaneRecord) := W.map fun b => planeSolver q ρ μ (z, b)
  have hb (z : PlaneRecord) : Measurable fun b => planeSolver q ρ μ (z, b) := hΨ.comp measurable_prodMk_left
  refine ⟨k, ?_, fun z => prob_map (hb z).aemeasurable, fun z hz => planeSolver_kernel_eq hρ hB hz⟩
  refine Measure.measurable_of_measurable_coe _ fun C hC => ?_
  have heq : (fun z => k z C) = fun z => W (Prod.mk z ⁻¹' (planeSolver q ρ μ ⁻¹' C)) :=
    funext fun z => Measure.map_apply (hb z) hC
  rw [heq]
  exact measurable_measure_prodMk_left (hΨ hC)

variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν] {J : Ω → PlaneRay}
  {ζ : Ω → ℂ × ℝ} {s : ℝ} {q ρ μ : ℝ} {K : Kernel (ℂ × ℝ) PlaneRay} [IsMarkovKernel K]

/-- The hypotheses for continuing the random ray `J` at the cut `s` with the
dynamics of the parameters `q ρ μ`. -/
structure Swit (ν : Measure Ω) (J : Ω → PlaneRay) (ζ : Ω → ℂ × ℝ) (s q ρ μ : ℝ)
    (K : Kernel (ℂ × ℝ) PlaneRay) : Prop where
  hq : 0 < q
  hρ : -2 < ρ
  hK : Disint (wpLaw q ρ μ) (st 0) K
  hJ : AEMeasurable J ν
  hg : ∀ᵐ ω ∂ν, (J ω).generated ∧ Continuous (J ω).X
  hζ : Measurable ζ
  hst : ∀ᵐ ω ∂ν, ζ ω = st s (J ω)
  hac : ν.map ζ ≪ (wpLaw q ρ μ).map (st 0)

/-- The joined ray. -/
def cj (J : Ω → PlaneRay) (s : ℝ) (x : Ω × PlaneRay) : PlaneRay := join (J x.1) s x.2

namespace Swit

variable (H : Swit ν J ζ s q ρ μ K)
include H

/-- Any almost sure property of the stationary ray holds for the continuation. -/
theorem ae_cont {p : PlaneRay → Prop} (hp : ∀ᵐ a ∂wpLaw q ρ μ, p a) : ∀ᵐ x ∂mix ν K H.hζ, p x.2 :=
  haveI := wp_prob (μ := μ) H.hq H.hρ
  H.hK.ae_snd (measurable_st 0) H.hac hp

theorem ae_good : ∀ᵐ x ∂mix ν K H.hζ, ((J x.1).generated ∧ Continuous (J x.1).X) ∧
    (x.2.generated ∧ Continuous x.2.X) ∧ st s (J x.1) = st 0 x.2 := by
  haveI := wp_prob (μ := μ) H.hq H.hρ
  filter_upwards [ae_fst H.hg, H.ae_cont (wp_gen H.hq H.hρ), H.hK.ae_state (measurable_st 0) H.hac,
    ae_fst (K := K) (hζ := H.hζ) H.hst] with x h1 h2 h3 h4
  exact ⟨h1, h2, h4.symm.trans h3⟩

theorem ae_join : ∀ᵐ x ∂mix ν K H.hζ, (cj J s x).generated ∧ Continuous (cj J s x).X := by
  filter_upwards [H.ae_good] with x ⟨h1, h2, h3⟩
  exact ⟨join_generated h1.1 h2.1 h3, continuous_joinX h1.2 h2.2 (congrArg Prod.snd h3)⟩

theorem aemeasurable_join : AEMeasurable (cj J s) (mix ν K H.hζ) := by
  let Jm := H.hJ.mk
  have hJm : Measurable Jm := H.hJ.measurable_mk
  have hJe : ∀ᵐ x ∂mix ν K H.hζ, J x.1 = Jm x.1 := ae_fst H.hJ.ae_eq_mk
  have hU1 (t : ℝ) : Measurable fun x : Ω × PlaneRay => (Jm x.1).U t :=
    (measurable_pi_apply t).comp (measurable_planeU.comp (hJm.comp measurable_fst))
  have hU2 (t : ℝ) : Measurable fun x : Ω × PlaneRay => x.2.U t :=
    (measurable_pi_apply t).comp (measurable_planeU.comp measurable_snd)
  have hU : Measurable fun x => (cj Jm s x).U := by
    refine Measurable.of_eval fun t => ?_
    change Measurable fun x : Ω × PlaneRay => joinU (Jm x.1).U s x.2.U t
    unfold joinU
    split_ifs
    · exact hU1 t
    · exact (hU1 s).add ((hU2 _).sub (hU2 0))
  have hX : Measurable fun x => (cj Jm s x).X := by
    refine Measurable.of_eval fun t => ?_
    change Measurable fun x : Ω × PlaneRay => joinX (Jm x.1).X s x.2.X t
    unfold joinX
    split_ifs
    · exact (measurable_pi_apply t).comp (measurable_planeX.comp (hJm.comp measurable_fst))
    · exact (measurable_pi_apply _).comp (measurable_planeX.comp measurable_snd)
  have hη : Measurable fun x => (cj Jm s x).η :=
    Measurable.of_eval fun t => (measurable_exteriorTipM t).comp hU
  have he : cj J s =ᵐ[mix ν K H.hζ] cj Jm s := hJe.mono fun x hx => by simp only [cj, hx]
  refine (aemeasurable_plane_of_paths hU hX hη ?_).congr he.symm
  filter_upwards [H.ae_join, he] with x hx hxe
  rw [← hxe]
  exact ⟨continuous_of_generated hx.1, hx.2⟩

theorem ae_past : ∀ᵐ x ∂mix ν K H.hζ, ∀ u ≤ s, (cj J s x).past u = (J x.1).past u := by
  filter_upwards [H.ae_good] with x ⟨h1, h2, _⟩ u hu
  exact join_past h1.1 h2.1 hu

/-- Restart of the joined ray at every deterministic time after the cut. -/
theorem restart {u : ℝ} (hu : s ≤ u) : PlaneRestart q ρ μ ((mix ν K H.hζ).map (cj J s)) (fun _ => u) := by
  obtain ⟨v, hv, rfl⟩ : ∃ v, 0 ≤ v ∧ u = s + v := ⟨u - s, sub_nonneg.2 hu, by ring⟩
  haveI := wp_prob (μ := μ) H.hq H.hρ
  let P := wpLaw q ρ μ
  let M := mix ν K H.hζ
  have hgen : ∀ᵐ a ∂P, a.generated ∧ Continuous a.X := wp_gen H.hq H.hρ
  let G (a : PlaneRay) : Radial := (planeContinuous a).inward v
  have hG : Measurable G := measurable_inward_of_cont measurable_planeContinuous planeContinuous_cont measurable_const
  have hGe : ∀ a : PlaneRay, a.generated ∧ Continuous a.X → a.inward v = G a := by
    intro a ha
    have hc : a ∈ planeCont := ⟨continuous_of_generated ha.1, ha.2⟩
    change _ = (planeContinuous a).inward v
    rw [planeContinuous, if_pos hc]
  have hg0 : Given P (fun a => a.past v) G (fun p => fut q ρ μ (stP v p)) :=
    RMk.given_congr (wp_given H.hq H.hρ v) (EventuallyEq.refl _ _) (hgen.mono hGe)
  have hg1 := H.hK.given (hζ := H.hζ) (measurable_st 0) H.hac (measurable_past v) hG
    ((measurable_fut H.hq H.hρ).comp (measurable_stP v)) (fun _ => fut_prob H.hq H.hρ _) (measurable_stP 0)
    (ae_of_all _ fun a => stP_past a hv) hg0
  obtain ⟨k, hk, hkp, hkr⟩ := exists_recordKernel μ H.hq H.hρ
  let Jm := H.hJ.mk
  have hJm : Measurable Jm := H.hJ.measurable_mk
  have hJe : ∀ᵐ x ∂M, J x.1 = Jm x.1 := ae_fst H.hJ.ae_eq_mk
  let g (y : Ω × PastP) : PlaneRecord := recOf ρ (s + v) (joinPast s (s + v) (Jm y.1, y.2))
  have hgm : Measurable g := (measurable_recOf ρ _).comp ((measurable_joinPast s _).comp
    ((hJm.comp measurable_fst).prodMk measurable_snd))
  have hrec : ∀ᵐ x ∂M, (cj J s x).record ρ (s + v) = g (x.1, x.2.past v) := by
    filter_upwards [H.ae_good, hJe] with x ⟨h1, h2, h3⟩ h4
    change _ = recOf ρ (s + v) (joinPast s (s + v) (Jm x.1, x.2.past v))
    rw [← h4, joinPast_eq h1.1 h2.1 h3 hv, recOf_past]
    rfl
  have hg2 : Given M (fun x => (cj J s x).record ρ (s + v)) (fun x => G x.2) k := by
    refine given_push hg1 hgm hrec hk hkp ?_
    filter_upwards [H.ae_good, hrec, H.ae_join] with x ⟨h1, h2, h3⟩ h4 h5
    rw [← h4, hkr _ (record_legalPlaneRecord h5.1 ρ _)]
    change _ = fut q ρ μ (stP v (x.2.past v))
    rw [stP_past _ le_rfl, fut_radial H.hq H.hρ (mem_Icc_of_generated h2.1 v)]
    change radial q (-μ) (word ρ (st (s + v) (join (J x.1) s x.2))) = _
    rw [st_join h3 hv]
  have hg3 : Given M (fun x => (cj J s x).record ρ (s + v)) (fun x => (cj J s x).inward (s + v)) k := by
    refine RMk.given_congr hg2 (EventuallyEq.refl _ _) ?_
    filter_upwards [H.ae_good] with x ⟨h1, h2, h3⟩
    rw [← hGe _ h2]
    exact (inward_join h3 hv).symm
  let R := H.aemeasurable_join.mk
  have hR : Measurable R := H.aemeasurable_join.measurable_mk
  have hRe : cj J s =ᵐ[M] R := H.aemeasurable_join.ae_eq_mk
  have hg4 : Given M ((fun a : PlaneRay => a.record ρ (s + v)) ∘ R) ((fun a : PlaneRay => a.inward (s + v)) ∘ R) k :=
    RMk.given_congr hg3 (hRe.mono fun x hx => by simp only [Function.comp, hx])
      (hRe.mono fun x hx => by simp only [Function.comp, hx])
  have hjg : ∀ᵐ a ∂M.map R, a ∈ planeCont := by
    refine (ae_map_iff hR.aemeasurable measurableSet_planeCont).2 ?_
    filter_upwards [H.ae_join, hRe] with x h1 h2
    rw [← h2]
    exact ⟨continuous_of_generated h1.1, h1.2⟩
  have hF := aemeasurable_plane_record hjg (s := fun _ => s + v) aemeasurable_const ρ
  have hI := aemeasurable_plane_inward hjg (s := fun _ => s + v) aemeasurable_const
  have hg5 := given_map_of_comp hR hF hI hk hg4
  have hmap : M.map (cj J s) = M.map R := Measure.map_congr hRe
  unfold PlaneRestart
  rw [hmap]
  refine given_kernel_congr hg5 ?_
  have hL : ∀ᵐ z ∂(M.map R).map (fun a => a.record ρ (s + v)), z ∈ legalPlaneRecord ρ := by
    rw [AEMeasurable.map_map_of_aemeasurable hF hR.aemeasurable]
    refine (ae_map_iff (hF.comp_aemeasurable hR.aemeasurable) (measurableSet_legalPlaneRecord ρ)).2 ?_
    filter_upwards [H.ae_join, hRe] with x h1 h2
    change (R x).record ρ (s + v) ∈ legalPlaneRecord ρ
    rw [← h2]
    exact record_legalPlaneRecord h1.1 ρ _
  exact hL.mono fun z hz => hkr z hz

end Swit

end IGBlueprint.Lib.N73_1Fin
