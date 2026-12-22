import IGBlueprint.Lib.N27_5Defs
import IGBlueprint.Lib.CurvePartClock
import IGBlueprint.Lib.N22_1PrefixRead
import IGBlueprint.Lib.N22_1ExitRead
import IGBlueprint.Lib.N22_1Clip
import IGBlueprint.Lib.N22_1AdmissibleBall
import IGBlueprint.Lib.N21_2PlaneCode
import IGBlueprint.Lib.N27_1Lands
import IGBlueprint.Lib.N30_2AroundBase
import IGBlueprint.Lib.N4_6FieldCompose
import IGBlueprint.Lib.N27_1_FromFrame
import IGBlueprint.Lib.N2_3Restrict
import IGBlueprint.S22

/-! Node 27.5, sites: the exit path, the ray kernel, the maximal law
and the translation statements. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_5

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1 N25_2 N21_2 N21_3 N20_0 InteractingSLE.GFF

/-- The exit path read from a continuous version of the ray. -/
def pathAt (B : Window) (e : PlaneRay) : Curve :=
  prefixRead ((planeContinuous e).exitTime B, planeContinuous e)

theorem measurable_pathAt (B : Window) : Measurable (pathAt B) :=
  measurable_prefixRead.comp ((measurable_exitTime_version B).prodMk measurable_planeContinuous)

/-- A disintegration as a product of the field law and its kernel. -/
theorem given_compProd {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure (Y × X)}
    [IsFiniteMeasure μ] (L : Kernel X Y) [IsMarkovKernel L]
    (hG : Given μ Prod.snd Prod.fst L) :
    μ.map (fun x => (x.2, x.1)) = (μ.map Prod.snd) ⊗ₘ L := by
  have hm : Measurable fun x : Y × X => (x.2, x.1) := measurable_snd.prodMk measurable_fst
  haveI := Measure.isFiniteMeasure_map μ (fun x : Y × X => (x.2, x.1))
  refine Measure.ext_prod fun {A} {B} hA hB => ?_
  rw [Measure.map_apply hm (hA.prod hB), Measure.compProd_apply_prod hA hB,
    setLIntegral_map hA (L.measurable_coe hB) measurable_snd]
  exact hG.2.2.2.2 A B hA hB

/-- Almost sure properties pass to the conditional law. -/
theorem given_ae {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure (Y × X)}
    [IsFiniteMeasure μ] (L : Kernel X Y) [IsMarkovKernel L]
    (hG : Given μ Prod.snd Prod.fst L) {P : X → Y → Prop} (h : ∀ᵐ x ∂μ, P x.2 x.1) :
    ∀ᵐ f ∂μ.map Prod.snd, ∀ᵐ y ∂L f, P f y := by
  have hm : Measurable fun x : Y × X => (x.2, x.1) := measurable_snd.prodMk measurable_fst
  have hs : Measurable fun q : X × Y => (q.2, q.1) := measurable_snd.prodMk measurable_fst
  set N := toMeasurable μ {x : Y × X | ¬P x.2 x.1} with hN
  have hN0 : μ N = 0 := by
    rw [hN, measure_toMeasurable]
    exact ae_iff.1 h
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have h0 : ∀ᵐ q ∂(μ.map Prod.snd) ⊗ₘ L, (q.2, q.1) ∉ N := by
    rw [← given_compProd L hG]
    refine (ae_map_iff hm.aemeasurable (hNm.compl.preimage hs)).2 ?_
    exact measure_eq_zero_iff_ae_notMem.1 hN0
  filter_upwards [Measure.ae_ae_of_ae_compProd h0] with f hf
  filter_upwards [hf] with y hy
  by_contra hc
  exact hy (subset_toMeasurable _ _ hc)

/-- Mapping the second variable maps the conditional law. -/
theorem given_map {Ω X Y Z : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] {μ : Measure Ω} {F : Ω → X} {G : Ω → Y} {G' : Ω → Z} {L : X → Measure Y}
    (hG : Given μ F G L) {g : Y → Z} (hg : Measurable g) (he : G' =ᵐ[μ] fun ω => g (G ω)) :
    Given μ F G' (fun x => (L x).map g) := by
  refine ⟨hG.1, (hg.comp_aemeasurable hG.2.1).congr he.symm,
    (Measure.measurable_map g hg).comp_aemeasurable hG.2.2.1, ?_, fun A B hA hB => ?_⟩
  · filter_upwards [hG.2.2.2.1] with x hx
    exact (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).2 hx
  · have e : μ {ω | F ω ∈ A ∧ G' ω ∈ B} = μ {ω | F ω ∈ A ∧ G ω ∈ g ⁻¹' B} := by
      refine measure_congr ?_
      filter_upwards [he] with ω hω
      exact propext (show F ω ∈ A ∧ G' ω ∈ B ↔ F ω ∈ A ∧ g (G ω) ∈ B by rw [hω])
    rw [e, hG.2.2.2.2 A _ hA (hg hB)]
    simp only [Measure.map_apply hg hB]

/-- Two readings of the same joint law have the same kernel, compared through plane codes. -/
theorem given_exit_unique {W : Window} {μ : Measure (MaxPair W)} [IsProbabilityMeasure μ]
    (L : Kernel (Fld W) Ray) [IsMarkovKernel L] (hG : Given μ Prod.snd Prod.fst L)
    {g : Ray → PlaneRay} (hg : Measurable g) (hgc : ∀ γ, g γ ∈ planeCont)
    (κ : Kernel (Fld W) PlaneRay) [IsMarkovKernel κ] (hκc : ∀ f, ∀ᵐ e ∂κ f, e ∈ planeCont)
    {ν : Measure (ExitPair W)} (hν : HasLawOn μ (fun x => (g x.1, x.2)) ν)
    (hκ : Given ν Prod.snd Prod.fst κ) :
    ∀ᵐ f ∂μ.map Prod.snd, (L f).map g = κ f := by
  have hgm : Measurable fun x : MaxPair W => (g x.1, x.2) :=
    (hg.comp measurable_fst).prodMk measurable_snd
  haveI : IsProbabilityMeasure ν := hν.2 ▸ (Measure.isProbabilityMeasure_map_iff hgm.aemeasurable).2 inferInstance
  have hsnd : ν.map Prod.snd = μ.map Prod.snd := by
    rw [← hν.2, Measure.map_map measurable_snd hgm]
    rfl
  have he : Measurable fun γ => encodePlane (g γ) := measurable_encodePlane.comp hg
  haveI : IsMarkovKernel (L.map fun γ => encodePlane (g γ)) := Kernel.IsMarkovKernel.map L he
  haveI : IsMarkovKernel (κ.map encodePlane) := Kernel.IsMarkovKernel.map κ measurable_encodePlane
  haveI : IsProbabilityMeasure (μ.map Prod.snd) :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance
  have h1 : (μ.map Prod.snd) ⊗ₘ (L.map fun γ => encodePlane (g γ)) =
      (μ.map Prod.snd) ⊗ₘ (κ.map encodePlane) := by
    rw [Measure.compProd_map he, Measure.compProd_map measurable_encodePlane,
      ← given_compProd L hG, ← hsnd, ← given_compProd κ hκ, ← hν.2,
      Measure.map_map (measurable_snd.prodMk measurable_fst) hgm,
      Measure.map_map (measurable_id.prodMap he) (measurable_snd.prodMk measurable_fst),
      Measure.map_map (measurable_id.prodMap measurable_encodePlane)
        ((measurable_snd.prodMk measurable_fst).comp hgm)]
    rfl
  have h2 := Kernel.ae_eq_of_compProd_eq h1
  have hdec : ∀ m : Measure PlaneRay, (∀ᵐ e ∂m, e ∈ planeCont) →
      (m.map encodePlane).map decodePlane = m := by
    intro m hm
    rw [Measure.map_map measurable_decodePlane measurable_encodePlane]
    conv_rhs => rw [← Measure.map_id (μ := m)]
    exact Measure.map_congr (hm.mono fun e he => decodePlane_encode he)
  filter_upwards [h2] with f hf
  rw [Kernel.map_apply L he, Kernel.map_apply κ measurable_encodePlane] at hf
  have h3 : ((L f).map g).map encodePlane = (κ f).map encodePlane := by
    rw [Measure.map_map measurable_encodePlane hg]
    exact hf
  have h4 := congrArg (Measure.map decodePlane) h3
  rwa [hdec _ ((ae_map_iff hg.aemeasurable measurableSet_planeCont).2 (ae_of_all _ hgc)),
    hdec _ (hκc f)] at h4

/-- The maximal law and its exits. -/
theorem maximal_exit_law {p : Seed} (hp : p.good) {W : Window} {m : ℂ → ℝ}
    (hW : properData W m) :
    Exhausts W (exhauster W) ∧ IsProbabilityMeasure (maximal p W m) ∧
      (∀ᵐ x ∂maximal p W m, Ray.consistent (exhauster W) x.1 ∧
        ∀ i, x.1 i ∈ PrefixRegular ∧ (x.1 i).stoppedAt (exhauster W i)) ∧
      ∀ B i, exitWindow B W → insideCompactly B (exhauster W i) →
        HasLawOn (maximal p W m) (fun x => ((planeContinuous (x.1 i)).exitRay B, x.2))
          (exitJoint p m B W) := by
  obtain ⟨hloc, hexh, hmax, -⟩ := n22_1 p W m hp hW
  have hex : Exhausts W (exhauster W) := Classical.epsilon_spec hexh
  have hM : Maximal p W m (exhauster W) (maximal p W m) :=
    Classical.epsilon_spec (hmax _ hex).exists
  have hspec : ∀ i, ExitPrescription p m (exhauster W i) (exitJoint p m (exhauster W i) W) :=
    fun i => Classical.epsilon_spec (hloc _ (hex.1 i).1).1.exists
  have hreg := N27_1.ae_prefixRegular_of_exitLaws hM.2.2 hspec
  have hstop : ∀ᵐ x ∂maximal p W m, ∀ i, (x.1 i).stoppedAt (exhauster W i) := by
    refine ae_all_iff.2 fun i => ?_
    have h : ∀ᵐ z ∂exitJoint p m (exhauster W i) W, z.1.stoppedAt (exhauster W i) :=
      (hspec i).2.1.mono fun z hz => hz.1
    rw [← (hM.2.2 i).2] at h
    exact ae_of_ae_map (hM.2.2 i).1 h
  refine ⟨hex, hM.1, ?_, fun B i hB hBi => ?_⟩
  · filter_upwards [hM.2.1, hreg, hstop] with x h1 h2 h3
    exact ⟨h1, fun i => ⟨h2 i, h3 i⟩⟩
  have h1 := ((hloc B hB).2.2 (exhauster W i) (hex.1 i).1 hBi).1
  have h2 := hM.2.2 i
  have hg : Measurable fun z : ExitPair W => ((planeContinuous z.1).exitRay B, z.2) :=
    ((measurable_exitRay_version B).comp measurable_fst).prodMk measurable_snd
  have hcont : ∀ᵐ z ∂exitJoint p m (exhauster W i) W, z.1 ∈ planeCont := by
    filter_upwards [(hspec i).2.1] with z hz
    exact (N27_1.prefixRegular_of_stopped hz.1 hz.2.1).1
  have he : exitRestrict B =ᵐ[exitJoint p m (exhauster W i) W]
      fun z : ExitPair W => ((planeContinuous z.1).exitRay B, z.2) := by
    filter_upwards [hcont] with z hz
    rw [show planeContinuous z.1 = z.1 from if_pos hz]
    rfl
  refine ⟨hg.comp_aemeasurable h2.1, ?_⟩
  rw [← h1.2, Measure.map_congr he, ← h2.2,
    AEMeasurable.map_map_of_aemeasurable hg.aemeasurable h2.1]
  rfl

set_option synthInstance.maxSize 512 in
/-- A regular conditional law of the whole ray sequence, through plane codes. -/
theorem exists_ray_kernel {W : Window} (μ : Measure (MaxPair W)) [IsProbabilityMeasure μ]
    (hc : ∀ᵐ x ∂μ, ∀ i, x.1 i ∈ PrefixRegular) :
    ∃ L : Kernel (Fld W) Ray, IsMarkovKernel L ∧ Given μ Prod.snd Prod.fst L := by
  haveI : Nonempty PlaneCode := ⟨encodePlane ⟨fun _ => 0, fun _ => 0, fun _ => 0⟩⟩
  let c : MaxPair W → ℕ → PlaneCode := fun x i => encodePlane (x.1 i)
  have hcm : Measurable c := measurable_pi_iff.2 fun i =>
    measurable_encodePlane.comp ((measurable_pi_apply i).comp measurable_fst)
  let j := fun x : MaxPair W => (x.2, c x)
  have hsnd : Measurable fun x : MaxPair W => x.2 := measurable_snd
  have hm : Measurable j := hsnd.prodMk hcm
  set ρ := μ.map j with hρ
  haveI : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2
    inferInstance
  have hfst : ρ.fst = μ.map Prod.snd := by
    rw [hρ, Measure.fst, Measure.map_map measurable_fst hm]
    rfl
  let dec : (ℕ → PlaneCode) → Ray := fun d i => decodePlane (d i)
  have hdec : Measurable dec := measurable_pi_iff.2 fun i =>
    measurable_decodePlane.comp (measurable_pi_apply i)
  haveI : IsMarkovKernel (ρ.condKernel.map dec) := Kernel.IsMarkovKernel.map _ hdec
  refine ⟨ρ.condKernel.map dec, inferInstance, hsnd.aemeasurable,
    measurable_fst.aemeasurable, (ρ.condKernel.map dec).measurable.aemeasurable,
    ae_of_all _ fun _ => inferInstance, fun A B hA hB => ?_⟩
  have e : μ {x | x.2 ∈ A ∧ x.1 ∈ B} = ρ (A ×ˢ (dec ⁻¹' B)) := by
    rw [hρ, Measure.map_apply hm (hA.prod (hdec hB))]
    refine measure_congr ?_
    filter_upwards [hc] with x hx
    have h : dec (c x) = x.1 := funext fun i => decodePlane_encode (hx i).1
    exact propext (show x.2 ∈ A ∧ x.1 ∈ B ↔ x.2 ∈ A ∧ dec (c x) ∈ B by rw [h])
  rw [e]
  conv_lhs => rw [← ρ.disintegrate ρ.condKernel]
  rw [Measure.compProd_apply_prod hA (hdec hB), hfst,
    setLIntegral_map hA (ρ.condKernel.measurable_coe (hdec hB)) hsnd]
  refine lintegral_congr fun x => ?_
  rw [Kernel.map_apply' _ hdec _ hB]

/-- The exit path of the stopped ray is the exit path. -/
theorem pathAt_exitRay {B V : Window} {e : PlaneRay} (he : e ∈ PrefixRegular)
    (hs : e.stoppedAt V) (hB : 0 ∈ points B) (hBV : B ≤ V) :
    pathAt B ((planeContinuous e).exitRay B) = pathAt B e := by
  have hpc : planeContinuous e = e := if_pos he.1
  obtain ⟨-, hT, -⟩ := stoppedAt_restrict hB hBV hs he.1.1.2 (prefixRegular_tendsto he)
  have he' : e.exitRay B ∈ PrefixRegular := N27_1.absolute_mem_prefixRegular he _
  have hpc' : planeContinuous (e.exitRay B) = e.exitRay B := if_pos he'.1
  unfold pathAt
  rw [hpc, hpc', hT, prefixRead_eq he', prefixRead_eq he]
  unfold PlaneRay.prefixTo
  refine N5_2.ofFun_congr fun t ht => ?_
  split_ifs with h
  · rfl
  change pt (e.η (min (e.exitTime B) (e.exitTime B + Real.log t))) = _
  rw [min_eq_right (by linarith [Real.log_nonpos ht.1 ht.2])]

/-- Translating there and back restricts. -/
theorem moveField_back {W D A : Window} {z : ℂ} (f : Fld W)
    (hA : ∀ w ∈ points A, w + z ∈ points D) (hD : ∀ w ∈ points D, w - z ∈ points W) :
    moveField A z 0 (moveField D (-z) 0 f) = restrictDist A f := by
  have hAW : A ≤ W := fun w hw => by
    have h := hD _ (hA w hw)
    rwa [add_sub_cancel_right] at h
  have hfm : MapsTo (fun w => w + -z) (points D) (points W) := fun w hw => by
    show w + -z ∈ points W
    rw [← sub_eq_add_neg]
    exact hD w hw
  unfold moveField
  rw [N4_6FieldCompose.pullAdd_comp (f := fun w => w + -z) (g := fun w => w + z)
    (differentiable_id.add_const _).differentiableOn
    (add_left_injective (-z)).injOn hfm continuousOn_const
    (differentiable_id.add_const _).differentiableOn (add_left_injective z).injOn
    (fun w hw => hA w hw) continuousOn_const f]
  have hid : ((fun w : ℂ => w + -z) ∘ fun w => w + z) = id := funext fun w => by simp
  rw [hid]
  refine ContinuousLinearMap.ext fun φ => ?_
  have hz : (fun _ : ℂ => (0 : ℝ) + 0) = fun _ => (0 : ℝ) := by simp
  have e := N27_1.Q025.Items.Transfer.pullAdd_id_apply (b := fun _ : ℂ => (0 : ℝ)) hAW
    continuousOn_const f φ
  have h0 : (∫ w, (0 : ℝ) * φ w) = 0 := by simp
  rw [h0, add_zero, N2_3R.asTest_eq hAW] at e
  rw [← hz] at e
  exact e

/-- The translated disk is proper data for the flow seed. -/
theorem flow_data {k : ℝ} (hk : flowing k) {U D : Window} (hU : Disk U) (hDU : insideCompactly D U)
    {z : ℂ} (hz : z ∈ points D) (β : ℝ) :
    (Seed.flow k 0 0).good ∧ properData (around U z) (fun _ => β * chi k) ∧
      (∀ w ∈ points D, w - z ∈ points (around U z)) ∧
      (∀ S : Set ℂ, (∀ w ∈ S, w + z ∈ points D) → S ⊆ points (around U z)) := by
  have hp : (Seed.flow k 0 0).good := ⟨hk.1, by
    show -2 < 2 - k + fullTurn * 0 / lam k
    rw [mul_zero, zero_div]
    linarith [hk.2]⟩
  obtain ⟨c, r, hr, hUb⟩ := hU
  have hzU : z ∈ points U := hDU.2 (subset_closure hz)
  have htop : U ≠ ⊤ := by
    intro h
    have h1 : c + (r : ℂ) ∈ points U := by rw [h]; exact Set.mem_univ _
    rw [hUb, mem_ball, dist_eq_norm] at h1
    simp [abs_of_pos hr] at h1
  have hG : Greenian U := by
    refine ⟨⟨z, hzU⟩, zbAdmissible_of_disjoint_ball (c := c + (3 * r : ℝ)) hr ?_⟩
    rw [hUb]
    refine ball_disjoint_ball ?_
    rw [dist_self_add_right, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith
  have hconn : IsConnected (points U) := by
    rw [hUb]
    exact (convex_ball c r).isConnected (nonempty_ball.2 hr)
  have hdata := N30_2Around.properData_around (m := fun _ => (0 : ℝ)) (z := z) (β * chi k)
    hG htop hconn (fun x _ => InnerProductSpace.harmonicAt_const 0) hzU
  simp only [zero_add] at hdata
  have hpts := N30_2Around.points_around htop z
  refine ⟨hp, hdata, fun w hw => ?_, fun S hS w hw => ?_⟩
  · rw [hpts]
    show w - z + z ∈ points U
    rw [sub_add_cancel]
    exact hDU.2 (subset_closure hw)
  · rw [hpts]
    exact hDU.2 (subset_closure (hS w hw))

end IGBlueprint.Lib.N27_5
