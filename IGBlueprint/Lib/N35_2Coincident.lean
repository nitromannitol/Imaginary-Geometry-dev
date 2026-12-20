import IGBlueprint.Lib.N35_2Contraction
import IGBlueprint.Lib.N21_1PairCoincidentLaw
import IGBlueprint.Lib.N20_1RadialConvergence
import IGBlueprint.Lib.N21_1Life

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N35_2
open IGBlueprint IGBlueprint.Lib.N21_1Pair IGBlueprint.Lib.OneRad IGBlueprint.Lib.OneLaw

/-- The entire labelled coincident-word law is obtained by expanding
the one-force law along the prescribed raw turn offsets. -/
theorem coincident_radial_map {q μ x : ℝ} (hq : 0 < q) {a : CircleWord}
    (ha : a.ordered) (hgap : ∀ i : a.Idx, a.gap i=x) (hρ : -2 < a.total)
    (hx : x ∈ Icc 0 (2*π)) :
    radial q μ a = (OneRadial q a.total μ a.w x).map (expandCoincident a) := by
  obtain ⟨Ω,mΩ,P,hP,B,hB,hBm,hBc,hB0⟩ := IGBlueprint.Lib.OneUnique.exists_goodBM
  letI : IsProbabilityMeasure P := hP
  let F := radFilt q a.total μ x hBm hBc hρ
  let X := radProc q a.total μ a.w x B
  have hS : RadialSDE q μ (.one a.w (a.w+x) a.total) P F X B :=
    radialSDE_radProc hB hBm hBc hB0 hρ hx
  let Y (ω : Ω) := expandCoincident a (X ω)
  have hY : Measurable Y := by
    have he : Y=(fun c => expandCoincident a (decodeRadial c)) ∘ encodeRadial ∘ X := by
      funext ω
      change expandCoincident a (X ω)=expandCoincident a (decodeRadial (encodeRadial (X ω)))
      rw [decodeRadial_encode (show Continuous (X ω).W ∧ ∀ i, Continuous ((X ω).V i) from continuous_radProc hBc hρ ω)]
    rw [he]
    exact (measurable_expandCoincident_decode a).comp (measurable_encodeRadial.comp hS.2.1)
  have hYa : Adapted F (fun t ω => (Y ω).past t) := by
    intro t
    have h := hS.2.2.2.1 t
    letI : MeasurableSpace Ω := F t
    refine h.fst.prodMk ((Measurable.of_eval fun i => ?_).prodMk h.snd.snd)
    apply Measurable.of_eval
    intro s
    by_cases hi : i < a.data.length
    · simp only [Y,expandCoincident,Radial.past,dif_pos hi]
      exact ((measurable_pi_apply s).comp ((measurable_pi_apply 0).comp h.snd.fst)).sub_const (a.offset ⟨i,hi⟩)
    · simp only [Y,expandCoincident,Radial.past,dif_neg hi]
      exact measurable_const
  have hLaw : RadialLaw q μ a (P.map Y) :=
    ⟨⟨Ω,mΩ,P⟩,F,Y,B,⟨hP,hY,hS.2.2.1,hYa,hS.2.2.2.2.mono fun ω hω =>
      expandCoincident_solves hgap hρ hω (radProc_life ω)⟩,hY.aemeasurable,rfl⟩
  have hU := existsUnique_radialLaw_all (μ := μ) hq ha
  have hrad := Classical.epsilon_spec hU.exists
  have he := hU.unique hrad hLaw
  change Classical.epsilon (RadialLaw q μ a) = (OneRadial q a.total μ a.w x).map (expandCoincident a)
  rw [he]
  have hX : P.map X = OneRadial q a.total μ a.w x :=
    (IGBlueprint.Lib.OneUnique.radialLaw_unique hρ hx
      (IGBlueprint.Lib.OneUnique.radialLaw_map hρ hx hB hBm hBc hB0)
      (IGBlueprint.Lib.OneUnique.radialLaw_radial hρ hx))
  rw [←hX]
  refine (AEMeasurable.map_map_of_aemeasurable (f := X) (g := expandCoincident a)
    ?_ hS.2.1.aemeasurable).symm
  have hgraph : ∀ᵐ r ∂P.map X, Continuous r.W ∧ ∀ i, Continuous (r.V i) :=
    (ae_map_iff hS.2.1.aemeasurable IGBlueprint.Lib.RadTransfer.measurableSet_cont).2
      (ae_of_all _ fun ω => continuous_radProc hBc hρ ω)
  exact ((measurable_expandCoincident_decode a).comp measurable_encodeRadial).aemeasurable.congr
    (hgraph.mono fun r hr => congrArg (expandCoincident a) (decodeRadial_encode hr))

/-- Coincident passive labels, including an empty passive word, share
the target convergence of the actual one-force law. -/
theorem coincident_tip_convergence {q μ x : ℝ} (hq : 0 < q) {a : CircleWord} (ha : a.legal)
    (hgap : ∀ i : a.Idx, a.gap i=x) (hρ : -2 < a.total) (hx : x ∈ Icc 0 (2*π)) :
    ∀ᵐ r ∂radial q μ a, Tendsto r.tip atTop (𝓝 0) := by
  have hLaw := coincident_radial_map (μ := μ) hq ha.1 hgap hρ hx
  have hOne := IGBlueprint.Lib.N20_1.n20_1_radial q a.total μ hq hρ a.w x hx
  have hG := IGBlueprint.Lib.N20_1G.good hq (w := a.w) (μ := μ) hρ hx
  have hEv : ∀ᵐ r ∂OneRadial q a.total μ a.w x, r.W ∈ IGBlueprint.Lib.N20_1P.EvAll := by
    filter_upwards [hOne,hG] with r h hr
    exact IGBlueprint.Lib.N20_1P.mem_EvAll hr.2.2.1 hr.2.1 hr.1 h.1
  have he (i : (CircleWord.one a.w (a.w+x) a.total).Idx) : (CircleWord.one a.w (a.w+x) a.total).gap i = x := by
    unfold CircleWord.gap
    rw [one_v,one_offset]
    change a.w+x+0-a.w = x
    ring
  have hOneord : (CircleWord.one a.w (a.w+x) a.total).ordered :=
    ⟨fun i j _ => le_of_eq ((he i).trans (he j).symm),fun i => by rw [he]; exact hx⟩
  have hcont : ∀ᵐ r ∂OneRadial q a.total μ a.w x, r∈IGBlueprint.Lib.RadTransfer.Cont :=
    (ae_radial_live_cuts (μ := μ) hq hOneord (IGBlueprint.Lib.N21_1.one_not_killed a.w x a.total hρ)).mono fun _ hr => hr.1
  have hMe : AEMeasurable (expandCoincident a) (OneRadial q a.total μ a.w x) :=
    ((measurable_expandCoincident_decode a).comp measurable_encodeRadial).aemeasurable.congr
      (hcont.mono fun r hr => congrArg (expandCoincident a) (decodeRadial_encode hr))
  have hEv' : ∀ᵐ r ∂radial q μ a, r.W ∈ IGBlueprint.Lib.N20_1P.EvAll := by
    rw [hLaw]
    exact (ae_map_iff hMe (IGBlueprint.Lib.N20_1R.measurable_W IGBlueprint.Lib.N20_1P.measurableSet_EvAll)).2
      (hEv.mono fun r hr => hr)
  have hD := legal_radial_global hq (μ := μ) ha
  have hC := ae_radial_live_cuts (μ := μ) hq ha.1 (legal_not_killed ha)
  filter_upwards [hEv',hD,hC] with r hEv hD hC
  exact IGBlueprint.Lib.N20_1P.tendsto_of_mem_EvAll hC.1.1 hD.2 hD.1 hEv

end IGBlueprint.Lib.N35_2
