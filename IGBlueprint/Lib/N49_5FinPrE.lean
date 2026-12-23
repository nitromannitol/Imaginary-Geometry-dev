import IGBlueprint.Lib.N49_5FinPrM
import IGBlueprint.Lib.N49_5FinSiz
import IGBlueprint.Lib.N56_9FinMap
import IGBlueprint.Lib.DefectA06Cut

/-!
# Node 49.5, `ProdStep`: the pieces of the paths to the near targets

`ypc v u η q (Z, X)`: the piece of `X` in the disk of the point `q`, read over the target `u`. `aem_ypc`: it is measurable. `aem_draw`: so is the path which a
field draws in a cell.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N49_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin
open IGBlueprint.Lib.N62_7Fin (up up_tendsto)

attribute [-instance] curveTopology

section Map

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

/-- **The image of a random curve under a map which is continuous on a closed set.** -/
theorem aem_on {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {A : Set Sph} (hA : IsClosed A) {F : SphereMap} (hF : ContinuousOn F A) {c : Ω → Curve}
    (hc : AEMeasurable c P) (h : ∀ᵐ ω ∂P, (c ω).trace ⊆ A) : AEMeasurable (fun ω => (c ω).map F) P := by
  have hm : Measurable (A.piecewise F fun _ => pole) := ContinuousOn.measurable_piecewise hF continuousOn_const hA.measurableSet
  have he : EqOn (A.piecewise F fun _ => pole) F A := fun x hx => piecewise_eq_of_mem _ _ _ hx
  refine (N56_9Fin.aem_map hm hc (h.mono fun ω hω => (hF.mono hω).congr fun x hx => he (hω hx))).congr (h.mono fun ω hω => ?_)
  exact N17_2Chart.map_congr hω he

end Map

variable {u v : ℂ} {η : ℝ}

/-- The part of the cover with the point over the target. -/
def Rez (η : ℝ) : Set Sph := insert (pt 0) (Reg η)

theorem rez_closed : IsClosed (Rez η) := by
  refine isClosed_of_closure_subset fun x hx => ?_
  by_cases h0 : x = pt 0
  · exact Or.inl h0
  · have h1 : x ∈ closure (Reg η) := by
      have h2 : x ∈ closure ({pt 0} ∪ Reg η) := hx
      rw [closure_union, closure_singleton] at h2
      rcases h2 with h | h
      · exact absurd h h0
      · exact h
    refine Or.inr ⟨?_, h0, ?_⟩
    · exact (closure_minimal (fun y hy => hy.1) isClosed_closure) h1
    · by_contra hlt
      have h2 : ∀ᶠ y in 𝓝 x, ‖N59_2Fin.ex y‖ < η := (N59_2Fin.continuousAt_ex h0).norm.eventually (gt_mem_nhds (not_le.1 hlt))
      obtain ⟨y, h3, h4⟩ := (mem_closure_iff_frequently.1 h1).and_eventually h2 |>.exists
      exact absurd h3.2.2 (not_le.2 h4)

theorem lg_inf : Tendsto (fun x => ‖lg x‖) (𝓝[≠] (pt 0)) atTop := by
  have h1 : Tendsto (fun y : Sph => ‖value y‖) (𝓝[≠] pole) atTop := by
    show Tendsto (fun y : Sph => ‖value y‖) (𝓝[≠] (OnePoint.infty)) atTop
    rw [OnePoint.nhdsNE_infty_eq, tendsto_map'_iff, coclosedCompact_eq_cocompact]
    exact tendsto_norm_cocompact_atTop.congr fun z => congrArg norm (N59_2Fin.value_pt z).symm
  have h2 : Tendsto exchange (𝓝[≠] (pt 0)) (𝓝[≠] pole) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := N17_2Rev.continuous_exchange.tendsto (pt 0)
      rw [N59_2Fin.exchange_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx e
      have : exchange (exchange x) = exchange pole := congrArg exchange e
      rw [N3_2.exchange_exchange, N59_2Fin.exchange_pole] at this
      exact hx this
  refine (h1.comp h2).congr fun x => ?_
  show ‖value (exchange x)‖ = ‖Complex.I * N59_2Fin.wc x‖
  rw [norm_mul, Complex.norm_I, one_mul]; rfl

/-- **The comparison map is continuous up to the point over the target.** -/
theorem mv_contz (hv : v ∈ H) (hN : Near v u η) : ContinuousOn (mv v u) (Rez η) := by
  rintro x (rfl | hx)
  · have hz : mv v u (pt 0) = pt 0 := by unfold mv; exact ite_eq_left rfl
    show Tendsto (mv v u) (𝓝[Rez η] (pt 0)) (𝓝 (mv v u (pt 0)))
    rw [hz]
    have h1 : Tendsto (mv v u) (𝓝[Reg η] (pt 0)) (𝓝 (pt 0)) := by
      have h2 : Tendsto (fun x => up (lg x + Complex.log (rat v u (N59_2Fin.ex x)))) (𝓝[Reg η] (pt 0)) (𝓝 (pt 0)) := by
        refine up_tendsto (ι := Sph) ?_
        have h3 : Tendsto (fun x => ‖lg x‖ - (Real.log 2 + π)) (𝓝[Reg η] (pt 0)) atTop :=
          tendsto_atTop_add_const_right _ _ (lg_inf.mono_left (nhdsWithin_mono _ fun x hx => hx.2.1))
        refine tendsto_atTop_mono' _ ?_ h3
        filter_upwards [self_mem_nhdsWithin] with x hx
        obtain ⟨-, a1, a2⟩ := slit_at hv hN hx
        have h4 : ‖Complex.log (rat v u (N59_2Fin.ex x))‖ ≤ Real.log 2 + π := by
          refine (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add ?_ ?_)
          · rw [Complex.log_re, abs_le]
            constructor
            · rw [← Real.log_inv]; exact Real.log_le_log (by norm_num) (by linarith)
            · exact Real.log_le_log (by linarith) (by linarith)
          · rw [Complex.log_im]; exact Complex.abs_arg_le_pi _
        have h5 := norm_sub_norm_le (lg x) (-Complex.log (rat v u (N59_2Fin.ex x)))
        rw [norm_neg, sub_neg_eq_add] at h5
        linarith
      refine h2.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx using (mv_def hx.2.1).symm
    unfold Rez
    rw [nhdsWithin_insert]
    exact tendsto_sup.2 ⟨by rw [tendsto_pure_left]; intro s hs; rw [hz]; exact mem_of_mem_nhds hs, h1⟩
  · exact (mv_at hx.2.1 (slit_at hv hN hx).1).continuousWithinAt

/-- A curve, if it stays in `A`. -/
def inA (A : Set Sph) (c : Curve) : Curve := if c.trace ⊆ A then c else Curve.const pole

theorem inA_sub {A : Set Sph} (hp : pole ∈ A) (c : Curve) : (inA A c).trace ⊆ A := by
  unfold inA; split_ifs with h
  · exact h
  · rw [DefectA06.trace_const]; exact singleton_subset_iff.2 hp

theorem meas_inA {A : Set Sph} (hA : IsClosed A) : Measurable (inA A) :=
  Measurable.ite (N17_2Chart.isClosed_traceIn hA).measurableSet measurable_id measurable_const

/-- **The piece of the path to a near target**, read over the fixed one. -/
def ypc (v u : ℂ) (η : ℝ) (q : ℂ) (p : BankPair × Curve) : Curve := (inA (Rez η) (pcs q p)).map (mv v u)

theorem aem_ypc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (hv : v ∈ H) (hN : Near v u η) (q : ℂ) {f : Ω → BankPair × Curve} (hf : AEMeasurable f P) :
    AEMeasurable (fun ω => ypc v u η q (f ω)) P :=
  aem_on rez_closed (mv_contz hv hN) ((meas_inA rez_closed).comp_aemeasurable ((measurable_pcs q).comp_aemeasurable hf))
    (ae_of_all _ fun _ => inA_sub (Or.inr (pole_reg hN.2.1)) _)

theorem ypc_eq {q : ℂ} {p : BankPair × Curve} (h : (pcs q p).trace ⊆ Reg η) : ypc v u η q p = (pcs q p).map (mv v u) := by
  unfold ypc inA; rw [ite_eq_left (show (pcs q p).trace ⊆ Rez η from h.trans (subset_insert _ _))]

end IGBlueprint.Lib.N49_5Fin
