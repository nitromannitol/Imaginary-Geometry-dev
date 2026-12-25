import IGBlueprint.S76Quantum
import IGBlueprint.S77Ordered
import MoT.SrfFan
import MoT.S05M6
import MoT.Sk16Def
import MoT.SrfGroup

/-!
# 16.Ra, part B: the charts `z ↦ a z` of the decorated plane

`measurable_mulDec`: `(a, p) ↦ mulDec γ a p` is Borel in both. `ray_mul`: the law of the ray `SLE_k(W-2)` from `0` to `∞` is invariant under `z ↦ a z` (dilation: `N73_1Fin.wpTrace_sc`; rotation:
`N50_2Fin.LowY.rot_law`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S16RA

theorem std_plane (n : ℕ) : StandardBorelSpace (Dec ⊤ n) := by
  have := Lib.N56_3Fin.borel_curve
  have : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn ⊤
  infer_instance

/-- A nonzero number, `1` in the place of `0`. -/
def nz (a : ℂ) : ℂ := if a = 0 then 1 else a

theorem nz_ne (a : ℂ) : nz a ≠ 0 := by unfold nz; split_ifs with h; exacts [one_ne_zero, h]
theorem nz_eq {a : ℂ} (h : a ≠ 0) : nz a = a := ite_eq_right h
theorem measurable_nz : Measurable nz := Measurable.ite (measurableSet_singleton 0) measurable_const measurable_id

/-! ## Joint measurability -/

section CurveMul

attribute [-instance] curveTopology
attribute [local instance] Lib.CurveBorel.sphMetric Lib.CurveBorel.sph_secondCountable Lib.PathMeasurable.sph_borel

theorem measurable_curveMul : Measurable fun p : ℂ × Curve => p.2.map (atInfinity (mulChart (nz p.1))) := by
  have hc : ∀ a : ℂ, Continuous (atInfinity (mulChart (nz a))) := fun a => continuous_mulSph (nz_ne a)
  have hK : IsCompact (univ : Set Sph) := isCompact_univ
  have : CompactSpace (univ : Set Sph) := isCompact_iff_compactSpace.1 hK
  let f : ℂ → C((univ : Set Sph), Sph) := fun a => ⟨fun z => atInfinity (mulChart (nz a)) z, (hc a).comp continuous_subtype_val⟩
  have hf : Measurable f := by
    refine ContinuousMap.measurable_iff_eval.2 fun u => ?_
    show Measurable fun a : ℂ => atInfinity (mulChart (nz a)) u
    obtain ⟨u, hu⟩ := u
    cases u using OnePoint.rec with
    | infty => exact measurable_const
    | coe z => exact OnePoint.continuous_coe.measurable.comp (measurable_nz.mul_const z)
  have h1 := (Lib.N4_6RandomMap.measurable_rawImage hK ⟨pole, trivial⟩).comp ((hf.comp measurable_fst).prodMk (measurable_snd (α := ℂ) (β := Curve)))
  have he : (fun p : ℂ × Curve => p.2.map (atInfinity (mulChart (nz p.1)))) = fun p => Curve.ofRaw (Lib.N4_6RandomMap.rawImage (f p.1) p.2) :=
    funext fun p => (Lib.N4_6RandomMap.rawImage_eq hK (hc p.1).continuousOn (fun _ => rfl) (subset_univ _)).symm
  rw [he]
  exact Lib.CurveBorel.continuous_ofRaw.measurable.comp h1

end CurveMul

/-- The decorated plane in the chart `z ↦ a z`; `a = 0` counts as `1`. -/
def act (γ : ℝ) {n : ℕ} (a : ℂ) (p : Dec ⊤ n) : Dec ⊤ n := mulDec γ (nz a) p

theorem measurable_mulDec {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) {n : ℕ} {a : Ω → ℂ} (ha : Measurable a) (h0 : ∀ ω, a ω ≠ 0) {p : Ω → Dec ⊤ n}
    (hm : Measurable p) : Measurable fun ω => mulDec γ (a ω) (p ω) := by
  refine Measurable.prodMk ?_ (measurable_pi_iff.2 fun i => ?_)
  · have h := S05M6.measurable_chg_family (Ω := Ω) γ (U := ⊤) (V := ⊤) (F := fun ω => mulChart (a ω)) (fun ω => conf_mul_plane (h0 ω))
      fun z _ => ha.mul_const z
    exact h.comp (hm.fst.prodMk measurable_id)
  · have h1 : Measurable fun ω => ((a ω)⁻¹, (p ω).2 i) := ha.inv.prodMk ((measurable_pi_apply i).comp hm.snd)
    have h := Measurable.comp (g := fun p : ℂ × Curve => p.2.map (atInfinity (mulChart (nz p.1)))) measurable_curveMul h1
    have e : (fun ω => ((p ω).2 i).map (atInfinity (mulChart (a ω)⁻¹))) =
        (fun p : ℂ × Curve => p.2.map (atInfinity (mulChart (nz p.1)))) ∘ fun ω => ((a ω)⁻¹, (p ω).2 i) := by
      funext ω; rw [Function.comp_apply, nz_eq (inv_ne_zero (h0 ω))]
    show Measurable fun ω => ((p ω).2 i).map (atInfinity (mulChart (a ω)⁻¹))
    rw [e]; exact h

theorem measurable_act (γ : ℝ) (n : ℕ) : Measurable fun q : ℂ × Dec ⊤ n => act γ q.1 q.2 :=
  measurable_mulDec γ (measurable_nz.comp measurable_fst) (fun _ => nz_ne _) measurable_snd

theorem act_act (γ : ℝ) {n : ℕ} {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (p : Dec ⊤ n) : act γ b (act γ a p) = act γ (a * b) p := by
  unfold act
  rw [nz_eq ha, nz_eq hb, nz_eq (mul_ne_zero ha hb), mulDec_mul γ ha hb (conf_mul_plane ha) (conf_mul_plane hb)]

/-! ## The law of the ray -/

variable {q ρ μ : ℝ}

open Lib.N50_2Fin.LowY in
/-- The path of the turned ray is the turned path. -/
theorem rot_path {e : PlaneRay} (hg : e.generated) (ht : Tendsto e.η atTop (Bornology.cobounded ℂ)) (α : ℝ) :
    (rot α e).path = e.path.map (atInfinity (mulChart (cis α))) := by
  have hc : ContinuousOn (atInfinity (mulChart (cis α))) univ := (continuous_mulSph (cis_ne α)).continuousOn
  rw [Lib.N24_5Ray.path_eq_ofRaw hg ht, Lib.N17_2Chart.map_ofRaw isCompact_univ (fun _ => mem_univ _) hc]
  refine Lib.N17_2Chart.ofFun_eq fun u => ?_
  show atInfinity (mulChart (cis α)) (Lib.N24_5Ray.rawPath hg ht u) = _
  rw [show Lib.N24_5Ray.rawPath hg ht u = (if (u : ℝ) ≤ 0 then pt 0 else if (u : ℝ) < 1 then pt (e.η (Real.log (u / (1 - u)))) else pole) from rfl]
  split_ifs
  · exact congrArg pt (mul_zero _)
  · rfl
  · rfl

theorem wpTrace_cis (hq : 0 < q ∧ q < 4) (hρ : -2 < ρ) (α : ℝ) :
    (wpTrace q ρ μ).map (fun c => c.map (atInfinity (mulChart (cis α)))) = wpTrace q ρ μ := by
  have hc : Continuous (atInfinity (mulChart (cis α))) := continuous_mulSph (Lib.N50_2Fin.LowY.cis_ne α)
  have hs : 0 < Real.sqrt q := Real.sqrt_pos.2 hq.1
  let p : Seed := ⟨q, ρ, -μ * Real.sqrt q⟩
  have hμ : p.μ = μ := by
    show -(-μ * Real.sqrt q) / Real.sqrt q = μ
    field_simp
  have hr : (wpLaw q ρ μ).map (Lib.N50_2Fin.LowY.rot α) = wpLaw q ρ μ := by
    have h := Lib.N50_2Fin.LowY.rot_law (p := p) ⟨hq.1, hρ⟩ α
    rw [show p.rayLaw = wpLaw q ρ μ by rw [← hμ]; rfl] at h
    exact h
  have hg := Lib.N73_1Fin.wp_ae_good (μ := μ) hq hρ
  have hp := Lib.N73_1Fin.aemeasurable_path hg
  have hp' : AEMeasurable PlaneRay.path ((wpLaw q ρ μ).map (Lib.N50_2Fin.LowY.rot α)) := by rw [hr]; exact hp
  unfold wpTrace
  rw [AEMeasurable.map_map_of_aemeasurable (Lib.N61_1.measurable_cmap hc).aemeasurable hp]
  conv_rhs => rw [← hr, AEMeasurable.map_map_of_aemeasurable hp' (Lib.N50_2Fin.LowY.measurable_rot α).aemeasurable]
  exact Measure.map_congr (hg.mono fun e he => (rot_path he.gen he.trans α).symm)

theorem wpTrace_mul (hq : 0 < q ∧ q < 4) (hρ : -2 < ρ) {a : ℂ} (ha : a ≠ 0) :
    (wpTrace q ρ μ).map (fun c => c.map (atInfinity (mulChart a))) = wpTrace q ρ μ := by
  have hn : 0 < ‖a‖ := norm_pos_iff.2 ha
  have h1 : Continuous (atInfinity (mulChart (cis a.arg))) := continuous_mulSph (Lib.N50_2Fin.LowY.cis_ne _)
  have h2 : Continuous (atInfinity (mulChart (‖a‖ : ℂ))) := continuous_mulSph (Complex.ofReal_ne_zero.2 hn.ne')
  have e : (fun c : Curve => c.map (atInfinity (mulChart a))) =
      (fun c => c.map (atInfinity (mulChart (cis a.arg)))) ∘ Lib.N73_1Fin.sc (Real.log ‖a‖) := by
    funext c
    have h3 : Lib.N73_1Fin.sc (Real.log ‖a‖) c = c.map (atInfinity (mulChart (‖a‖ : ℂ))) := by
      unfold Lib.N73_1Fin.sc; rw [Real.exp_log hn]; rfl
    rw [Function.comp_apply, h3, Lib.N73_1Fin.map_map_univ _ h2 h1, mulSph_comp]
    congr 3
    have := Complex.norm_mul_exp_arg_mul_I a
    rw [mul_comm] at this
    exact this.symm
  have hs : Measurable (Lib.N73_1Fin.sc (Real.log ‖a‖)) := Lib.N61_1.measurable_cmap (Lib.N17_2Rev.continuous_dilation (Real.exp_pos _))
  rw [e, ← Measure.map_map (Lib.N61_1.measurable_cmap h1) hs, Lib.N73_1Fin.wpTrace_sc hq hρ, wpTrace_cis hq hρ]

/-- **The law of the ray is invariant under `z ↦ a z`.** -/
theorem ray_mul {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) {a : ℂ} (ha : a ≠ 0) :
    MeasurePreserving (fun (c : Fin 1 → Curve) i => (c i).map (atInfinity (mulChart a))) (oneCurve (Sk16.outLaw γ W)) (oneCurve (Sk16.outLaw γ W)) := by
  have hq : 0 < γ ^ 2 ∧ γ ^ 2 < 4 := ⟨by have := hγ.1; positivity, by nlinarith [hγ.1, hγ.2]⟩
  have hm : Measurable fun c : Curve => c.map (atInfinity (mulChart a)) := Lib.N61_1.measurable_cmap (continuous_mulSph ha)
  have h1 : Measurable fun (c : Fin 1 → Curve) i => (c i).map (atInfinity (mulChart a)) := measurable_pi_iff.2 fun i => hm.comp (measurable_pi_apply i)
  have h2 : Measurable fun (c : Curve) (_ : Fin 1) => c := measurable_pi_iff.2 fun _ => measurable_id
  refine ⟨h1, ?_⟩
  unfold oneCurve
  rw [Measure.map_map h1 h2]
  have h3 : (Sk16.outLaw γ W).map (fun c => c.map (atInfinity (mulChart a))) = Sk16.outLaw γ W := wpTrace_mul hq (by linarith) ha
  conv_rhs => rw [← h3, Measure.map_map h2 hm]
  rfl

end MoT.S16RA
