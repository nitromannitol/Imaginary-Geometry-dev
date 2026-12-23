import IGBlueprint.Lib.N24_3FinPush
import Mathlib.Probability.Kernel.CondDistrib

/-! # Node 24.3: the image of the stopped trace, and conditional kernels

The stopped trace of the image ray is the image of the stopped trace as a directed curve
(`path_img`). One regular conditional law serves two spaces when the joint laws agree
(`given_of_law`). -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N24_3Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin

theorem starts_adm {p : Seed} {B : Window} {e : PlaneRay} (hA : Adm p B e) : e ∈ Starts := starts_of hA.good hA.tendsto

section Path
variable {U V : Window} {f g : ℂ → ℂ} {a : ℂ → ℝ} {C O : Set ℂ} {h : ℝ} {C' O' : Set ℂ} {h' : ℝ} {B : Window}
  (X : Ctx U V f g a C O h C' O' h' B) {p : Seed}

include X in
/-- **The stopped trace of the image ray is the image of the stopped trace.** -/
theorem path_img {e : PlaneRay} (hA : Adm p B e) :
    (imgE f a h B e).exitPath (win (f '' points B)) = (e.exitPath B).map (atInfinity f) := by
  have m := emb_of X hA
  set T := e.exitTime B with hT
  have hTi := (exit_img X hA).1
  have hKU : e.trace T ⊆ points U := X.S.cl.KU (m.sC le_rfl)
  have hKc : IsCompact (e.trace T) := (m.hull le_rfl).comp
  -- the stopped trace as a raw curve
  let q : RawCurve := ⟨fun u => exitFun B e u,(continuous_exitFun B (starts_adm hA)).comp continuous_subtype_val⟩
  have hq : e.exitPath B = Curve.ofRaw q := N17_2Chart.ofFun_eq (F := exitFun B e) fun _ => rfl
  have hqK : ∀ u, q u ∈ pt '' e.trace T := fun u => by
    show exitFun B e u ∈ _
    unfold exitFun
    split_ifs with hu
    · exact ⟨0,mem_insert _ _,rfl⟩
    · refine ⟨_,mem_insert_of_mem _ ⟨_,?_,rfl⟩,rfl⟩
      show T + Real.log u ≤ T
      linarith [Real.log_nonpos (not_le.1 hu).le u.2.2]
  have hfK : ContinuousOn (atInfinity f) (pt '' e.trace T) := by
    rintro _ ⟨z,hz,rfl⟩
    have h1 : ContinuousAt f z := X.S.c.fd.continuousOn.continuousAt (X.S.c.oU.mem_nhds (hKU hz))
    refine ContinuousAt.continuousWithinAt ?_
    show ContinuousAt (atInfinity f) ((z:ℂ) : OnePoint ℂ)
    rw [OnePoint.continuousAt_coe]
    exact (OnePoint.continuous_coe.continuousAt).comp h1
  have hKs : IsCompact (pt '' e.trace T) := hKc.image OnePoint.continuous_coe
  rw [hq,N17_2Chart.map_ofRaw hKs hqK hfK]
  set F : ℝ → Sph := fun t => atInfinity f (exitFun B e t) with hF
  have hFq : Curve.ofFun F = Curve.ofRaw (N17_2Chart.comp (atInfinity f) q hfK hqK) := N17_2Chart.ofFun_eq fun u => rfl
  rw [← hFq]
  have hFc : ContinuousOn F unitInterval := fun t ht => by
    have h1 : ContinuousWithinAt (exitFun B e) unitInterval t := (continuous_exitFun B (starts_adm hA)).continuousWithinAt
    have h2 : ContinuousWithinAt (atInfinity f) (pt '' e.trace T) (exitFun B e t) := hfK _ (hqK ⟨t,ht⟩)
    exact h2.comp h1 fun s hs => hqK ⟨s,hs⟩
  -- the change of clock
  let φ : ℝ → ℝ := fun t => if t ≤ 0 then 0 else Real.exp (back f e T (clk f e T + Real.log t) - T)
  have hφpos : ∀ t, 0 < t → φ t = Real.exp (back f e T (clk f e T + Real.log t) - T) := fun t ht => ite_eq_right (not_le.2 ht)
  have hφ0 : φ 0 = 0 := ite_eq_left le_rfl
  have hφ1 : φ 1 = 1 := by
    rw [hφpos 1 one_pos,Real.log_one,add_zero,back_clk X.S m le_rfl,sub_self,Real.exp_zero]
  have hφnn : ∀ t, 0 ≤ φ t := fun t => by
    show 0 ≤ ite _ _ _; split_ifs; exacts [le_rfl,(Real.exp_pos _).le]
  have hφle : ∀ t, φ t ≤ 1 := fun t => by
    show ite _ _ _ ≤ (1:ℝ); split_ifs
    · exact zero_le_one
    · exact Real.exp_le_one_iff.2 (by linarith [back_le X.S m (clk f e T + Real.log t)])
  have hφm : Monotone φ := fun s t hst => by
    rcases le_or_gt s 0 with hs | hs
    · exact (show φ s = 0 from ite_eq_left hs) ▸ hφnn t
    · rw [hφpos s hs,hφpos t (hs.trans_le hst)]
      exact Real.exp_le_exp.2 (sub_le_sub_right (back_mono X.S m (add_le_add_right (Real.log_le_log hs hst) _)) _)
  have hφc : ContinuousOn φ unitInterval := fun t ht => by
    rcases ht.1.eq_or_lt with h0 | h0
    · rw [← h0]
      refine ((continuousWithinAt_Ioi_iff_Ici (a := (0:ℝ))).1 ?_).mono fun s hs => hs.1
      show Tendsto φ (𝓝[>] 0) (𝓝 (φ 0))
      rw [hφ0]
      have h1 : Tendsto (fun s => back f e T (clk f e T + Real.log s) - T) (𝓝[>] 0) atBot :=
        tendsto_atBot_add_const_right _ _ ((back_bot X.S m).comp (tendsto_atBot_add_const_left _ _ Real.tendsto_log_nhdsGT_zero))
      refine (Real.tendsto_exp_atBot.comp h1).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs using (hφpos s hs).symm
    · refine ContinuousAt.continuousWithinAt ?_
      have h1 : ContinuousAt (fun s => Real.exp (back f e T (clk f e T + Real.log s) - T)) t :=
        Real.continuous_exp.continuousAt.comp ((((back_cont X.S m).continuousAt).comp
          (continuousAt_const.add (Real.continuousAt_log h0.ne'))).sub continuousAt_const)
      refine h1.congr ?_
      filter_upwards [lt_mem_nhds h0] with s hs using (hφpos s hs).symm
  rw [← N5_2.ofFun_comp hFc (fun u _ => ⟨hφnn u,hφle u⟩) hφc (hφm.monotoneOn _) hφ0 hφ1]
  show Curve.ofFun (exitFun (win (f '' points B)) (imgE f a h B e)) = _
  refine N17_2Chart.ofFun_congr fun u => ?_
  show exitFun _ _ (u:ℝ) = atInfinity f (exitFun B e (φ u))
  rcases le_or_gt (u:ℝ) 0 with hu | hu
  · rw [show φ u = 0 from ite_eq_left hu]
    unfold exitFun
    rw [ite_eq_left hu,ite_eq_left le_rfl]
    show pt 0 = pt (f 0)
    rw [X.S.c.f0]
  · unfold exitFun
    rw [ite_eq_right (not_le.2 hu),hφpos _ hu,ite_eq_right (not_le.2 (Real.exp_pos _)),Real.log_exp,hTi,← hT]
    show pt (f (e.η (back f e T (clk f e T + Real.log u)))) = pt (f (e.η _))
    congr 3
    ring

end Path

section Given
variable {Ω Ξ Y : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace Y] {P : Measure Ω} [IsProbabilityMeasure P]

theorem given_of_law {F : Ω → Ξ} {G : Ω → Y} (hF : AEMeasurable F P) (hG : AEMeasurable G P) (κ : Kernel Ξ Y) [IsMarkovKernel κ]
    (h : P.map (fun ω => (F ω,G ω)) = (P.map F) ⊗ₘ κ) : Given P F G κ := by
  refine ⟨hF,hG,κ.measurable.aemeasurable,Eventually.of_forall fun x => inferInstance,fun A B hA hB => ?_⟩
  have h1 : P {ω | F ω ∈ A ∧ G ω ∈ B} = P.map (fun ω => (F ω,G ω)) (A ×ˢ B) := by
    rw [Measure.map_apply_of_aemeasurable (hF.prodMk hG) (hA.prod hB)]; rfl
  have : IsProbabilityMeasure (P.map F) := ⟨by rw [Measure.map_apply_of_aemeasurable hF MeasurableSet.univ,preimage_univ]; exact measure_univ⟩
  rw [h1,h,Measure.compProd_apply_prod hA hB,Measure.restrict_map_of_aemeasurable hF hA,
    lintegral_map' (κ.measurable_coe hB).aemeasurable (hF.mono_measure Measure.restrict_le_self)]

end Given

/-- Laws on pairs of exit pairs with continuous rays are almost standard. -/
theorem stdAe_two {U V : Window} {P : Measure (ExitPair U × ExitPair V)} (h : ∀ᵐ x ∂P, x.1.1 ∈ Good ∧ x.2.1 ∈ Good) : StdAe P := by
  have : StandardBorelSpace (Fld U) := LQGMetric.standardBorelSpace_distOn U
  have : StandardBorelSpace (Fld V) := LQGMetric.standardBorelSpace_distOn V
  refine ⟨(RayPath × Fld U) × (RayPath × Fld V),inferInstance,inferInstance,fun x => ((rayCode x.1.1,x.1.2),(rayCode x.2.1,x.2.2)),
    fun s => ((rayDecode s.1.1,s.1.2),(rayDecode s.2.1,s.2.2)),?_,?_,?_⟩
  · exact ((measurable_rayCode.comp (measurable_fst.comp measurable_fst)).prodMk (measurable_snd.comp measurable_fst)).prodMk
      ((measurable_rayCode.comp (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd))
  · exact ((measurable_rayDecode.comp (measurable_fst.comp measurable_fst)).prodMk (measurable_snd.comp measurable_fst)).prodMk
      ((measurable_rayDecode.comp (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd))
  · filter_upwards [h] with x hx
    exact Prod.ext (Prod.ext (rayDecode_rayCode hx.1) rfl) (Prod.ext (rayDecode_rayCode hx.2) rfl)

end IGBlueprint.Lib.N24_3Fin
