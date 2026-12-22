import IGBlueprint.Lib.N27_5SeedRun
import IGBlueprint.Lib.N27_1_RegularPairs
import IGBlueprint.Lib.N27_1_ArcSample
import IGBlueprint.Lib.N27_1Lands
import IGBlueprint.Lib.N27_1Law
import IGBlueprint.Lib.N22_1ExitRead
import IGBlueprint.Lib.N1_1Cond
import IGBlueprint.Lib.N14_1Given
import IGBlueprint.Lib.N27_5SeedFamily
import IGBlueprint.Lib.N27_5_FreshBuffer

/-!
# Measurable subarcs, fresh windows and kernels for the seed rays
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_5

open IGBlueprint IGBlueprint.Lib

local instance : BorelSpace Sph := ⟨rfl⟩
local instance : SecondCountableTopology Sph := CurveBorel.sph_secondCountable

/-- A measurable version of the subarc `[r,s]` of the ray from `z = 0`. -/
theorem exists_piece_version (U : Window) (k r s : ℝ) (hrs : r ≤ s)
    (μ : Measure (MaxPair U)) :
    ∃ f : MaxPair U → RawCurve, Measurable f ∧
      ∀ᵐ x ∂μ, N27_1.Q025.Items.Transfer.regular U 0 x.1 →
        s ∈ (Passage.ray U 0 x.1 k 0).I →
        (Passage.ray U 0 x.1 k 0).piece r s = Curve.ofRaw (f x) ∧
          ∀ u : unitInterval,
            f x u = pt ((Passage.ray U 0 x.1 k 0).pos (r + (s - r) * (u : ℝ))) := by
  set W := around U 0 with hW
  set E : ℕ → MaxPair U → ℝ := fun n x =>
    (N20_0.planeContinuous (x.1 n)).exitTime (exhauster W n) with hE
  have hEm : ∀ n, Measurable (E n) := fun n =>
    (N22_1.measurable_exitTime_version (exhauster W n)).comp
      ((measurable_pi_apply n).comp measurable_fst)
  set T : unitInterval → ℝ := fun u => r + (s - r) * (u : ℝ) with hT
  set N : ℝ → MaxPair U → ℕ := fun t x => sInf {n | t ≤ E n x} with hN
  have hNm : ∀ t, Measurable (N t) := by
    intro t
    refine measurable_to_countable' fun m => ?_
    have hset : N t ⁻¹' {m} =
        ({x | t ≤ E m x} ∩ ⋂ j ∈ Set.Iio m, {x | t ≤ E j x}ᶜ) ∪
          ({x : MaxPair U | m = 0} ∩ ⋂ j, {x | t ≤ E j x}ᶜ) := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, mem_union, mem_inter_iff, mem_ofPred_eq,
        mem_iInter, mem_Iio, mem_compl_iff]
      constructor
      · intro h
        by_cases hne : {n | t ≤ E n x}.Nonempty
        · left
          rw [← h]
          exact ⟨Nat.sInf_mem hne, fun j hj => Nat.notMem_of_lt_sInf hj⟩
        · right
          have h0 : {n | t ≤ E n x} = ∅ := Set.not_nonempty_iff_eq_empty.1 hne
          refine ⟨?_, fun j hj => hne ⟨j, hj⟩⟩
          rw [← h]
          simp only [hN]
          rw [h0, Nat.sInf_empty]
      · rintro (⟨hm, hlt⟩ | ⟨hm, hall⟩)
        · refine le_antisymm (Nat.sInf_le hm) (le_csInf ⟨m, hm⟩ fun j hj => ?_)
          by_contra hc
          exact hlt j (not_le.1 hc) hj
        · have h0 : {n | t ≤ E n x} = ∅ :=
            Set.not_nonempty_iff_eq_empty.1 fun ⟨j, hj⟩ => hall j hj
          simp only [hN]
          rw [h0, Nat.sInf_empty, hm]
    rw [hset]
    have hS : ∀ j, MeasurableSet {x : MaxPair U | t ≤ E j x} := fun j =>
      measurableSet_le measurable_const (hEm j)
    exact ((hS m).inter (MeasurableSet.biInter (Set.to_countable _) fun j _ => (hS j).compl)).union
      ((MeasurableSet.const _).inter (MeasurableSet.iInter fun j => (hS j).compl))
  have heta : ∀ t : ℝ, Measurable fun x : MaxPair U =>
      (N20_0.planeContinuous (x.1 (N s x))).η t := by
    intro t
    have h1 : ∀ n, Measurable fun x : MaxPair U => (N20_0.planeContinuous (x.1 n)).η t := by
      intro n
      exact (N20_0.measurable_planeEval
        (R := fun x : MaxPair U => N20_0.planeContinuous (x.1 n))
        (N20_0.measurable_planeContinuous.comp ((measurable_pi_apply n).comp measurable_fst))
        (fun x => N20_0.planeContinuous_cont _) (s := fun _ => t) measurable_const).2.2
    have h2 : Measurable fun p : ℕ × MaxPair U => (N20_0.planeContinuous (p.2.1 p.1)).η t :=
      measurable_from_prod_countable_right h1
    exact h2.comp ((hNm s).prodMk measurable_id)
  have hTc : Continuous T := by
    simp only [hT]; fun_prop
  have hFc : ∀ x : MaxPair U,
      Continuous fun u => pt ((N20_0.planeContinuous (x.1 (N s x))).η (T u) + 0) := by
    intro x
    exact OnePoint.continuous_coe.comp
      (((N20_0.planeContinuous_cont (x.1 (N s x))).1.2.comp hTc).add_const 0)
  set f : MaxPair U → RawCurve := fun x =>
    ⟨fun u => pt ((N20_0.planeContinuous (x.1 (N s x))).η (T u) + 0), hFc x⟩ with hf
  have hfm : Measurable f := by
    refine ContinuousMap.measurable_iff_eval.2 fun u => ?_
    exact OnePoint.continuous_coe.measurable.comp ((heta (T u)).add_const 0)
  refine ⟨f, hfm, ae_of_all _ fun x hx hs => ?_⟩
  suffices h : ∀ u : unitInterval,
      f x u = pt ((Passage.ray U 0 x.1 k 0).pos (r + (s - r) * (u : ℝ))) by
    exact ⟨N1_2.ofFun_eq_ofRaw (q := f x) fun u => h u, h⟩
  intro u
  have hle : T u ≤ s := by
    have h1 : (u : ℝ) ≤ 1 := u.2.2
    have h2 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hrs)
    simp only [hT]
    linarith
  have hlive : Ray.live W x.1 s := hs
  have hord := N27_1.StageOrder hx.1 hx.2.1 hx.2.2.1
  have hmono : Monotone (Ray.endTime W x.1) :=
    monotone_nat_of_le_succ fun n => (hord n).1.le
  have hstep : ∀ n, ∀ t ≤ Ray.endTime W x.1 n, (x.1 (n+1)).η t = (x.1 n).η t := by
    intro n t ht
    have h := congrArg (fun a : PlaneRay => a.η t) ((hord n).2 t ht)
    simp only [PlaneRay.absolute, Function.comp_apply, min_self] at h
    exact h.symm
  have hTI : T u ∈ (Passage.ray U 0 x.1 k 0).I := by
    obtain ⟨n, hn⟩ := hlive
    exact ⟨n, hle.trans hn⟩
  obtain ⟨-, hpos⟩ := N27_1.ArcSample (z := 0) hx.2.2.2.2 k 0
  have hNs : N s x = sInf {n | s ≤ Ray.endTime (around U 0) x.1 n} := by
    have hEx : ∀ n, E n x = Ray.endTime W x.1 n := by
      intro n
      have hc : x.1 n ∈ N20_0.planeCont := (hx.2.2.1 n).1
      simp only [hE, Ray.endTime, N20_0.planeContinuous, if_pos hc]
    simp only [hN, hEx, ← hW]
  have hc : x.1 (N s x) ∈ N20_0.planeCont := (hx.2.2.1 _).1
  show pt ((N20_0.planeContinuous (x.1 (N s x))).η (T u) + 0) =
    pt ((Passage.ray U 0 x.1 k 0).pos (T u))
  rw [hpos (T u) hTI, N27_1.atPoint_agree_clock hmono hstep hlive hle]
  have hmin : (Ray.atClock W x.1 s).η (T u) = (x.1 (N s x)).η (T u) := by
    rw [hNs]
    show (x.1 (sInf {n | s ≤ Ray.endTime W x.1 n})).η (min s (T u)) = _
    rw [min_eq_right hle]
  rw [← hW, hmin]
  simp only [N20_0.planeContinuous, if_pos hc]

/-- The conditional law of an output which is a function of a second variable and the
conditioning field is the image of the kernel of that variable. -/
theorem given_eq_map_kernel {Ω F G Y : Type} [MeasurableSpace Ω] [MeasurableSpace F]
    [MeasurableSpace G] [MeasurableSpace Y] [MeasurableSpace.CountablyGenerated Y] [Nonempty Y]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {S : Ω → F} {R : Ω → G}
    (hS : Measurable S) (hR : Measurable R) (L : Kernel F G) [IsMarkovKernel L]
    (hL : μ.map (fun ω => (S ω, R ω)) = (μ.map S) ⊗ₘ L)
    {C : G × F → Y} (hC : Measurable C) {c : Ω → Y} (hc : c =ᵐ[μ] fun ω => C (R ω, S ω))
    {K : F → Measure Y} (hK : Given μ S c K) :
    ∀ᵐ f ∂μ.map S, K f = (L f).map (fun g => C (g, f)) := by
  haveI : IsProbabilityMeasure (μ.map S) :=
    (Measure.isProbabilityMeasure_map_iff hS.aemeasurable).2 inferInstance
  obtain ⟨κ, hκ, hκK⟩ := N1_1.exists_markov_version hK.2.2.1 hK.2.2.2.1
  haveI := hκ
  have hsw : Measurable fun p : F × G => (p.2, p.1) := measurable_snd.prodMk measurable_fst
  set K' : Kernel F Y := (Kernel.id ×ₖ L).map (fun p : F × G => C (p.2, p.1)) with hK'
  have hm : Measurable fun p : F × G => C (p.2, p.1) := hC.comp hsw
  have hK'a : ∀ f, K' f = (L f).map (fun g => C (g, f)) := by
    intro f
    rw [hK', Kernel.map_apply _ hm, Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod,
      Measure.map_map hm measurable_prodMk_left]
    rfl
  haveI : IsMarkovKernel K' := ⟨fun f => by
    rw [hK'a]
    have hCf : Measurable fun g => C (g, f) := hC.comp measurable_prodMk_right
    exact (Measure.isProbabilityMeasure_map_iff hCf.aemeasurable).2 inferInstance⟩
  have hcm : AEMeasurable c μ := hK.2.1
  set c' : Ω → Y := fun ω => C (R ω, S ω) with hc'
  have hc'm : Measurable c' := hC.comp (hR.prodMk hS)
  have hG' : Given μ S c' κ := by
    have h := N14_1.given_kernel_congr hK (hκK.mono fun _ h => h.symm)
    refine ⟨hS.aemeasurable, hc'm.aemeasurable, h.2.2.1, h.2.2.2.1, fun A B hA hB => ?_⟩
    rw [← h.2.2.2.2 A B hA hB]
    refine measure_congr ?_
    filter_upwards [hc] with ω hω
    exact propext (by
      show S ω ∈ A ∧ c' ω ∈ B ↔ S ω ∈ A ∧ c ω ∈ B
      rw [hω])
  have h1 : μ.map (fun ω => (S ω, c' ω)) = (μ.map S) ⊗ₘ κ :=
    map_swap_of_given hS hc'm κ hG'.2.2.2.2
  have h2 : μ.map (fun ω => (S ω, c' ω)) = (μ.map S) ⊗ₘ K' := by
    have h3 : μ.map (fun ω => (S ω, c' ω)) =
        ((μ.map S) ⊗ₘ L).map (fun p : F × G => (p.1, C (p.2, p.1))) := by
      rw [← hL, Measure.map_map (measurable_fst.prodMk hm) (hS.prodMk hR)]
      rfl
    rw [h3]
    refine Measure.ext_prod fun {A B} hA hB => ?_
    rw [Measure.map_apply (measurable_fst.prodMk hm) (hA.prod hB),
      Measure.compProd_apply ((measurable_fst.prodMk hm) (hA.prod hB)),
      Measure.compProd_apply_prod hA hB, ← lintegral_indicator hA]
    refine lintegral_congr fun f => ?_
    by_cases hf : f ∈ A
    · rw [indicator_of_mem hf, hK'a,
        Measure.map_apply (show Measurable fun g => C (g, f) from
          hC.comp measurable_prodMk_right) hB]
      congr 1
      ext g
      simp [hf]
    · rw [indicator_of_notMem hf]
      have : Prod.mk f ⁻¹' ((fun p : F × G => (p.1, C (p.2, p.1))) ⁻¹' A ×ˢ B) = (∅ : Set G) := by
        ext g
        simp [hf]
      rw [this, measure_empty]
  have h4 : κ =ᵐ[μ.map S] K' := Kernel.ae_eq_of_compProd_eq (h1.symm.trans h2)
  filter_upwards [hκK, h4] with f hf hf'
  rw [← hf, hf', hK'a]

/-- A fresh time of an arc has a whole fresh window in any open set around its position. -/
theorem exists_fresh_window {a : Passage} {t : ℝ} (ht : a.fresh t) {O : Set ℂ} (hO : IsOpen O)
    (htO : a.pos t ∈ O) :
    ∃ α β : ℝ, ∃ r s : ℚ, α < (r : ℝ) ∧ (r : ℝ) < t ∧ t < (s : ℝ) ∧ (s : ℝ) < β ∧
      a.freshInterval α β ∧ ContinuousOn a.pos (Icc α β) ∧ InjOn a.pos (Icc α β) ∧
      MapsTo a.pos (Icc α β) O := by
  obtain ⟨u, v, hut, htv, hI, hc, hinj, hiso⟩ := fresh_buffer ht
  have hcs : ContinuousAt a.pos t := hc.continuousAt (Icc_mem_nhds hut htv)
  have h1 : ∀ᶠ w in 𝓝 t, w ∈ Ioo u v ∧ a.pos w ∈ O :=
    (show ∀ᶠ w in 𝓝 t, w ∈ Ioo u v from Ioo_mem_nhds hut htv).and
      (hcs.eventually (hO.mem_nhds htO))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 h1
  have hmem : ∀ w ∈ Icc (t - ε/2) (t + ε/2), w ∈ Ioo u v ∧ a.pos w ∈ O := by
    intro w hw
    apply hball
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hw.1], by linarith [hw.2]⟩
  have hsub : Icc (t - ε/2) (t + ε/2) ⊆ Icc u v := fun w hw => Ioo_subset_Icc_self (hmem w hw).1
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show t - ε/2 < t by linarith)
  obtain ⟨s, hs1, hs2⟩ := exists_rat_btwn (show t < t + ε/2 by linarith)
  refine ⟨t - ε/2, t + ε/2, r, s, hr1, hr2, hs1, hs2,
    ⟨by linarith, hsub.trans hI, fun w hw => ?_⟩, hc.mono hsub, hinj.mono hsub,
    fun w hw => (hmem w hw).2⟩
  obtain ⟨hl, hw1, hw2⟩ := hiso w (hsub hw)
  refine ⟨hl, ⟨hw1.1, self_mem_Iic⟩, fun N hN h => hw2 N hN (closure_mono (image_mono ?_) h)⟩
  rintro x ⟨⟨hxI, hxw⟩, hxN⟩
  exact ⟨⟨hxI, le_trans hxw (hsub hw).2⟩, hxN⟩

/-- Rays of a proper maximal flow law are regular. -/
theorem ae_regular_maximal {k : ℝ} (hk : flowing k) {U : Window} {z : ℂ}
    (hp : (Seed.flow k 0 0).good) (hprop : properData (around U z) (fun _ => 0)) :
    ∀ᵐ v ∂(maximal (.flow k 0 0) (around U z) (fun _ => 0)).map Prod.fst,
      N27_1.Q025.Items.Transfer.regular U z v := by
  have hE : Exhausts (around U z) (exhauster (around U z)) :=
    N27_1.exhausts_exhauster (fun p V m => N25_1.n22_1_hyp p V m) hp hprop
  filter_upwards [N27_1.Q025.Items.Versions.proper_goodRay hp (show (Seed.flow k 0 0).q < 4 from hk.2) hprop hE]
    with v hv
  exact N27_1.Q025.Items.Versions.regular_of_goodRay hE hv

end IGBlueprint.Lib.N27_5
