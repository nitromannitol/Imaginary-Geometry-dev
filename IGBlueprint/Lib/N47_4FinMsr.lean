import IGBlueprint.Lib.N47_4FinDrs
import IGBlueprint.Lib.N51_1FinTreRea
import IGBlueprint.Lib.N28_2P3HlpTail

/-!
# Node 47.4: the radial path is measurable, and the event that the starts agree

`aem_path`: the radial path is a measurable function of the field (almost everywhere). `aem_fib`: also under the conditional laws. `once_piece`, `once_map`: the last
point of a piece and of the image of a graph is seen only at the end. `arc_small`: the images of the arcs shrink to the end of the cell.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real NNReal

namespace IGBlueprint.Lib.N47_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N6_3Nest (semiNest cdisk)
open IGBlueprint.Lib.N21_1Pair (decodeAngle)

variable {K : ℝ} {w : Word} {u : ℂ}

/-- The radial process is measurable. The proof is that of `N51_1Fin.Tre.law_rad`, which uses only `4 < K`. -/
theorem aem_rad (h35 : Open35_3) (hK : 4 < K) (hw : w.branching K) (hq : u ∈ H) : AEMeasurable (radialTarget K w u) (w.field K) := by
  have hK0 : 0 < K := by linarith
  have hc := N35_3.circular35 K w hK hw u hq
  have hl := N51_1Fin.diskLaw h35 K w hK hw u hq hc
  have hs := ((N35_2Fin.diskK_spec K 0 (w.diskConstant K u) hK0).2 _ hc.1.1).1
  have hv := (IGBlueprint.Lib.jointDisk_spec (b := 0) hK0).2 (w.diskConstant K u) _ hc.1
  exact hv.1.comp_aemeasurable hl.1

/-- **The radial path is measurable.** -/
theorem aem_path (h35 : Open35_3) (hK : 4 < K) (hw : w.branching K) (hq : u ∈ H) (hW : ∀ᵐ g ∂w.field K, Whole (radialTarget K w u g)) :
    AEMeasurable (radialPath K w u) (w.field K) := by
  have h0 := aem_rad h35 hK hw hq
  refine N28_2P3.aemeas_curve (E := fun s g => N47_2Fin.pathF (radialTarget K w u g) s) (fun s => ?_) (hW.mono fun g h => ?_)
  · by_cases hs : (s : ℝ) < 1
    · obtain ⟨f, hf, he⟩ := N20_1T.exists_measurable_tip ((s : ℝ) / (1 - s)).toNNReal
      refine (PathMeasurable.measurable_pt.comp_aemeasurable (hf.comp_aemeasurable h0)).congr (hW.mono fun g h => ?_)
      show pt (f (radialTarget K w u g)) = N47_2Fin.pathF _ _
      rw [he _ h.valid h.life h.cont]
      exact (ite_eq_left hs).symm
    · refine (aemeasurable_const (b := pt 0)).congr (ae_of_all _ fun g => ?_)
      exact (ite_eq_right hs).symm
  · exact h.cont_path.comp_continuous continuous_subtype_val fun s => s.2

/-- A measurable map under the conditional laws. -/
theorem aem_fib {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] [Nonempty Ω] {P : Measure Ω} [IsFiniteMeasure P] {F : Ω → X}
    {κ : X → Measure Ω} (h : Given P F id κ) {f : Ω → Y} (hf : AEMeasurable f P) : ∀ᵐ x ∂P.map F, AEMeasurable f (κ x) :=
  (N61_2Fin.ae_fib h hf.ae_eq_mk).mono fun _ hx => ⟨hf.mk f, hf.measurable_mk, hx⟩

/-- The last point of a piece is seen only at its end. -/
theorem once_piece {X : Curve} {T : Chamber} (hT : T.covered X) : ∀ t ∈ Icc (0 : ℝ) 1, (T.piece X).run t = T.leave → t = 1 := by
  intro t ht he
  have a1 := N4_1.firstTime_mem X {T.enter}
  have b1 := N4_1.firstTime_mem X {T.leave}
  have hab : X.firstTime {T.enter} < X.firstTime {T.leave} := hT.2.2.1
  obtain ⟨κ, hκ⟩ := N61_4Fin.part_clock X a1.1 hab.le b1.2
  obtain ⟨x, hx, rfl⟩ := intermediate_value_Icc zero_le_one hκ.cont.continuousOn (show t ∈ Icc (κ 0) (κ 1) by rw [hκ.zero, hκ.one]; exact ht)
  have h1 : X.run (X.firstTime {T.enter} + (X.firstTime {T.leave} - X.firstTime {T.enter}) * x) = T.leave := (hκ.run x hx).symm.trans he
  have hd : 0 < X.firstTime {T.leave} - X.firstTime {T.enter} := sub_pos.2 hab
  have h2 := mul_nonneg hd.le hx.1
  have h3 := mul_le_of_le_one_right hd.le hx.2
  have h4 := N4_1.firstTime_le (c := X) (A := {T.leave}) (t := X.firstTime {T.enter} + (X.firstTime {T.leave} - X.firstTime {T.enter}) * x)
    ⟨by linarith [a1.1], by linarith [b1.2]⟩ h1
  have h5 : x = 1 := le_antisymm hx.2 (not_lt.1 fun hlt => by nlinarith)
  rw [h5, hκ.one]

theorem piece_end {X : Curve} {T : Chamber} (hT : T.covered X) : (T.piece X).run 1 = T.leave :=
  (N60_4Fin.part_finish _ _ _).trans (N47_2Fin.first_run hT.2.1)

/-- The last point of the image of a graph is seen only at its end. -/
theorem once_map {J : Curve} (hJ : Gph J) {f : SphereMap} (hc : ContinuousOn f (closure half)) (hi : InjOn f (closure half)) :
    ∀ t ∈ Icc (0 : ℝ) 1, (J.map (f ∘ exchange)).run t = f (pt 0) → t = 1 := by
  intro t ht he
  have hF : ContinuousOn ((f ∘ exchange) ∘ J.run) (Icc (0 : ℝ) 1) :=
    ((fx_cont hc).mono hJ.half).comp (N17_2Window.continuous_run J).continuousOn fun t ht => ⟨t, ht, rfl⟩
  obtain ⟨κ, hκ⟩ := N61_4Fin.clock_all hF
  obtain ⟨x, hx, rfl⟩ := intermediate_value_Icc zero_le_one hκ.cont.continuousOn (show t ∈ Icc (κ 0) (κ 1) by rw [hκ.zero, hκ.one]; exact ht)
  have h1 : (f ∘ exchange) (J.run x) = f (pt 0) := (hκ.run x hx).symm.trans he
  have h2 : (f ∘ exchange) (J.run x) = (f ∘ exchange) pole := by rw [h1]; show _ = f (exchange pole); rw [N6_3.exchange_pole]
  rw [hJ.once x hx (fx_inj hi (hJ.half ⟨x, hx, rfl⟩) N17_2Chart.pole_mem h2), hκ.one]

/-- The arc lies on the circle. -/
theorem arcS_norm {ρ : ℝ} (hρ : 0 < ρ) {x : Sph} (hx : x ∈ arcS ρ) : ∃ z : ℂ, x = pt z ∧ ‖z‖ = ρ ∧ 0 ≤ z.im := by
  obtain ⟨s, hs, rfl⟩ := N6_3Nest.mem_arc_trace (show x ∈ (N6_3Nest.arc ρ).trace from hx)
  exact ⟨_, rfl, N6_3Nest.norm_arcF hρ.le s, N6_3Nest.arcF_im_nonneg hρ.le hs⟩

theorem arc_closed {R : RoundCell} (hc : ContinuousOn R.f (closure half)) {ρ : ℝ} (hρ : 0 < ρ) : IsClosed (Arc R ρ) := by
  have h1 : arcS ρ ⊆ closure half := fun x hx => by
    obtain ⟨z, rfl, -, hz⟩ := arcS_norm hρ hx
    exact N47_2FinLaw.pt_cl (clH.2 hz)
  exact ((N37_3.isCompact_trace _).image_of_continuousOn ((fx_cont hc).mono h1)).isClosed

/-- **The event that the starts agree is measurable.** -/
theorem thr_null {ν : Measure HField} {A : Set Sph} (hA : IsClosed A) {X : HField → Curve} (hX : AEMeasurable X ν) {f : SphereMap} (hf : ContinuousOn f (closure half))
    {h : HField → HField} (hh : AEMeasurable h ν) {v : Word} (hJ : ∀ᵐ g ∂ν, Gph (N47_2Fin.jointGraph ((K, v), h g))) (T : Chamber) :
    NullMeasurableSet {g | (T.piece (X g)).through A = ((N47_2Fin.jointGraph ((K, v), h g)).map (f ∘ exchange)).through A} ν := by
  have m1 : Measurable fun c : Curve => (T.piece c).through A := (N37_3.measurable_through hA).comp (N17_1Fin.measurable_piece T)
  have m2 : Measurable fun g : HField => (N27_5FinLR.mapOn (f ∘ exchange) (closure half) (N47_2Fin.jointGraph ((K, v), g))).through A :=
    (N37_3.measurable_through hA).comp ((N27_5FinLR.measurable_mapOn isClosed_closure.isCompact (fx_cont hf)).comp (N47_2FinLaw.meas_joint _))
  have h1 : MeasurableSet {g | (T.piece (hX.mk X g)).through A = (N27_5FinLR.mapOn (f ∘ exchange) (closure half) (N47_2Fin.jointGraph ((K, v), hh.mk h g))).through A} :=
    measurableSet_eq_fun (m1.comp hX.measurable_mk) (m2.comp hh.measurable_mk)
  refine h1.nullMeasurableSet.congr ?_
  filter_upwards [hX.ae_eq_mk, hJ, hh.ae_eq_mk] with g a b c
  apply propext
  show ((T.piece (hX.mk X g)).through A = (N27_5FinLR.mapOn (f ∘ exchange) (closure half) (N47_2Fin.jointGraph ((K, v), hh.mk h g))).through A) ↔ _
  rw [← c, N27_5FinLR.mapOn_eq b.half, ← a]

/-- **The images of the arcs shrink to the end of the cell.** -/
theorem arc_small {R : RoundCell} (hc : ContinuousOn R.f (closure half)) : ∀ V ∈ 𝓝 (R.f (pt 0)), ∀ᶠ n : ℕ in atTop, Arc R (n + 1) ⊆ V := by
  intro V hV
  have h1 : R.f ⁻¹' V ∈ 𝓝[closure half] (pt 0) := hc _ (N47_2Fin.real_cl 0) hV
  obtain ⟨W, hW, h2⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 h1
  have h3 : (fun z : ℂ => pt z) ⁻¹' W ∈ 𝓝 (0 : ℂ) := OnePoint.continuous_coe.continuousAt.preimage_mem_nhds hW
  obtain ⟨ε, hε, h4⟩ := Metric.mem_nhds_iff.1 h3
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  filter_upwards [eventually_ge_atTop k] with n hn
  rintro _ ⟨x, hx, rfl⟩
  have hn0 : (0 : ℝ) < n + 1 := by positivity
  obtain ⟨z, rfl, hz, hz'⟩ := arcS_norm hn0 hx
  have h0 : z ≠ 0 := norm_pos_iff.1 (by rw [hz]; exact hn0)
  show R.f (exchange (pt z)) ∈ V
  rw [N33_1Fin.exchange_pt h0]
  refine h2 ⟨h4 ?_, N47_2FinLaw.pt_cl (Jn_cl (clH.2 hz'))⟩
  rw [mem_ball_zero_iff, norm_neg, norm_inv, hz, ← one_div]
  exact (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)).trans_lt hk

end IGBlueprint.Lib.N47_4Fin
