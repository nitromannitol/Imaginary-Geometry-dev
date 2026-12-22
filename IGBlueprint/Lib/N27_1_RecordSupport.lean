import IGBlueprint.Lib.N27_1_StageSlice
import IGBlueprint.Lib.N27_1_FamilyStages
import IGBlueprint.Lib.N27_1_ClockLog
import IGBlueprint.Lib.N27_1_ReadLogStage
import IGBlueprint.Lib.N27_1_StageOrder
import IGBlueprint.Lib.N27_1LiveSecants
import IGBlueprint.Lib.N22_1ExitRead
import IGBlueprint.Lib.N22_1PrefixRead
import IGBlueprint.Lib.N22_1AeMapSigmaFinite
import IGBlueprint.Lib.N21_2PlaneCode
import IGBlueprint.Lib.PlaneIndex
import IGBlueprint.Lib.N5_3LiftBase
import IGBlueprint.Lib.N21_3Third

/-! Node 27.1, the conditional rays of a strict record follow its old cut. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 N25_6
open TipCut
open N22_1 InteractingSLE.GFF
open RefLaw RefScale RefSucc
open InteractingSLE.Chart (pullField)
open N25_2
open N20_0 N21_2

namespace IGBlueprint.Lib.N27_1.Q025

/-- An almost-everywhere property survives a map with a measurable left inverse. -/
theorem ae_map_retract {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
    {f : α → β} {g : β → α} (hf : Measurable f) (hg : Measurable g)
    (h : ∀ᵐ a ∂μ, g (f a) = a) {Q : α → Prop} (hQ : ∀ᵐ a ∂μ, Q a) :
    ∀ᵐ b ∂μ.map f, Q (g b) := by
  let M := toMeasurable μ {a | ¬ Q a}
  have hM : MeasurableSet M := measurableSet_toMeasurable _ _
  have h0 : μ M = 0 := by
    rw [measure_toMeasurable]
    exact ae_iff.1 hQ
  rw [ae_iff]
  refine measure_mono_null (t := g ⁻¹' M) (fun b hb => subset_toMeasurable μ {a | ¬ Q a} hb) ?_
  rw [Measure.map_apply hf (hg hM)]
  have he : f ⁻¹' (g ⁻¹' M) =ᵐ[μ] M := h.mono fun a ha => by
    change (g (f a) ∈ M) = (a ∈ M)
    rw [ha]
  rw [measure_congr he, h0]

/-- A property of the continuous rays of a standard Borel source holds on their law. -/
theorem ae_map_planeRay {Ω' : Type} [MeasurableSpace Ω'] [StandardBorelSpace Ω'] [Nonempty Ω']
    {ν : Measure Ω'} [IsFiniteMeasure ν] {g : Ω' → PlaneRay} (hg : AEMeasurable g ν)
    (hc : ∀ᵐ ω ∂ν, g ω ∈ planeCont) {Q : PlaneRay → Prop} (h : ∀ᵐ ω ∂ν, Q (g ω)) :
    ∀ᵐ w ∂ν.map g, Q w := by
  let f := fun ω => encodePlane (hg.mk g ω)
  have hf : Measurable f := measurable_encodePlane.comp hg.measurable_mk
  have hcm : ∀ᵐ ω ∂ν, decodePlane (f ω) = g ω := by
    filter_upwards [hg.ae_eq_mk, hc] with ω h1 h2
    simp only [f, ← h1]
    exact decodePlane_encode h2
  have h' : ∀ᵐ c ∂ν.map f, Q (decodePlane c) :=
    N22_1.ae_map_pred_sigmaFinite hf (p := fun c => Q (decodePlane c))
      (by filter_upwards [hcm, h] with ω h1 h2; rw [h1]; exact h2)
  let M := toMeasurable (ν.map f) {c | ¬ Q (decodePlane c)}
  have hM : MeasurableSet M := measurableSet_toMeasurable _ _
  have hM0 : (ν.map f) M = 0 := by
    rw [measure_toMeasurable]
    exact ae_iff.1 h'
  rw [ae_iff]
  refine measure_mono_null (t := encodePlane ⁻¹' M ∪ planeContᶜ) ?_
    (measure_union_null ?_ ?_)
  · intro w hw
    by_cases hw' : w ∈ planeCont
    · refine Or.inl (subset_toMeasurable (ν.map f) {c | ¬ Q (decodePlane c)} ?_)
      change ¬ Q (decodePlane (encodePlane w))
      rw [decodePlane_encode hw']
      exact hw
    · exact Or.inr hw'
  · rw [Measure.map_apply_of_aemeasurable hg (measurable_encodePlane hM)]
    have he : g ⁻¹' (encodePlane ⁻¹' M) =ᵐ[ν] f ⁻¹' M := hg.ae_eq_mk.mono fun ω hω => by
      change (encodePlane (g ω) ∈ M) = (encodePlane (hg.mk g ω) ∈ M)
      rw [← hω]
    rw [measure_congr he, ← Measure.map_apply hf hM, hM0]
  · exact ae_iff.1 ((ae_map_iff hg measurableSet_planeCont).2 hc)

theorem absolute_cont {a : PlaneRay} (ha : a ∈ planeCont) (t : ℝ) : a.absolute t ∈ planeCont :=
  ⟨⟨ha.1.1.comp (continuous_const.min continuous_id),
    ha.1.2.comp (continuous_const.min continuous_id)⟩,
    ha.2.comp (continuous_const.min continuous_id)⟩

theorem addIndex_cont {a : PlaneRay} (ha : a ∈ planeCont) (i : ℤ) : a.addIndex i ∈ planeCont :=
  ⟨⟨ha.1.1.add continuous_const, ha.1.2⟩, ha.2⟩

theorem measurable_evalU (s : ℝ) : Measurable fun a : PlaneRay => a.U s :=
  (measurable_pi_apply s).comp (measurable_fst.comp measurable_planeTuple)

theorem measurable_evalX (s : ℝ) : Measurable fun a : PlaneRay => a.X s :=
  (measurable_pi_apply s).comp (measurable_fst.comp (measurable_snd.comp measurable_planeTuple))

theorem measurable_evalη (s : ℝ) : Measurable fun a : PlaneRay => a.η s :=
  (measurable_pi_apply s).comp
    (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_planeTuple)))

theorem eq_of_rat_lt {E : Type*} [TopologicalSpace E] [T2Space E] {f g : ℝ → E}
    (hf : Continuous f) (hg : Continuous g) {T : ℝ}
    (h : ∀ q : ℚ, (q : ℝ) < T → f q = g q) : ∀ u ≤ T, f u = g u := by
  let s : Set ℝ := Iio T ∩ range ((↑) : ℚ → ℝ)
  have hs : EqOn f g s := by
    rintro x ⟨hx, q, rfl⟩
    exact h q hx
  have hd : Iio T ⊆ closure s := Rat.denseRange_cast.open_subset_closure_inter isOpen_Iio
  have hcl : Iic T ⊆ closure s := by
    rw [← closure_Iio]
    exact closure_minimal hd isClosed_closure
  intro u hu
  exact hs.closure hf hg (hcl hu)

theorem const_of_rat_gt {E : Type*} [TopologicalSpace E] [T2Space E] {f : ℝ → E}
    (hf : Continuous f) {T : ℝ} (h : ∀ q r : ℚ, T < q → T < r → f q = f r) :
    ∀ u, T ≤ u → f u = f T := by
  obtain ⟨q₀, hq₀⟩ := exists_rat_gt T
  let s : Set ℝ := Ioi T ∩ range ((↑) : ℚ → ℝ)
  have hs : EqOn f (fun _ => f q₀) s := by
    rintro x ⟨hx, q, rfl⟩
    exact h q q₀ hx hq₀
  have hd : Ioi T ⊆ closure s := Rat.denseRange_cast.open_subset_closure_inter isOpen_Ioi
  have hcl : Ici T ⊆ closure s := by
    rw [← closure_Ioi]
    exact closure_minimal hd isClosed_closure
  have hall : ∀ u, T ≤ u → f u = f q₀ := fun u hu => hs.closure hf continuous_const (hcl hu)
  intro u hu
  rw [hall u hu, hall T le_rfl]

/-- The normalized secant lift of a ray does not depend on the later part of the ray. -/
theorem logSecants_restrict {J : Set ℝ} {L L' : ℝ → ℂ} {T : ℝ} (hJo : IsOpen J)
    (hJne : J.Nonempty) (hJd : ∀ t ∈ J, Iic t ⊆ J) (hc : ContinuousOn L J) (hi : InjOn L J)
    (hlo : Tendsto (Complex.re ∘ L) atBot atBot) (hT : T ∈ J) (h : EqOn L' L (Iic T)) :
    ∀ u w, u < w → w ≤ T → logSecants (Iic T) L' u w = logSecants J L u w := by
  have hsp := N27_1.LiveSecants.logSecants_spec_of hJo hJne hJd hc hi hlo
  have hsub : Iic T ⊆ J := hJd T hT
  have hDsub : secantDomain (Iic T) ⊆ secantDomain J := fun p hp =>
    ⟨hsub hp.1, hsub hp.2.1, hp.2.2⟩
  have hres : liftedSecants (Iic T) L' (logSecants J L) ∧
      ∀ t ∈ Iic T, ∀ᶠ s in atBot, logSecants J L s t = (L' t - L' s).arg := by
    refine ⟨⟨hsp.1.1.mono hDsub, fun p hp => ?_⟩, fun t ht => ?_⟩
    · rw [h hp.1, h hp.2.1]
      exact hsp.1.2 p (hDsub hp)
    · filter_upwards [hsp.2 t (hsub ht), eventually_le_atBot T] with s h1 h2
      rw [h1, h (show s ∈ Iic T from h2), h ht]
  have hε : liftedSecants (Iic T) L' (logSecants (Iic T) L') ∧
      ∀ t ∈ Iic T, ∀ᶠ s in atBot, logSecants (Iic T) L' s t = (L' t - L' s).arg :=
    Classical.epsilon_spec (p := fun a : ℝ → ℝ → ℝ => liftedSecants (Iic T) L' a ∧
      ∀ t ∈ Iic T, ∀ᶠ s in atBot, a s t = (L' t - L' s).arg) ⟨_, hres⟩
  obtain ⟨s₀, ⟨h1, h2⟩, h3⟩ := (((hε.2 T self_mem_Iic).and (hres.2 T self_mem_Iic)).and
    (eventually_lt_atBot T)).exists
  have hD : IsPreconnected (secantDomain (Iic T)) := by
    have e : secantDomain (Iic T) = (Iic T ×ˢ Iic T) ∩
        {w : ℝ × ℝ | (LinearMap.fst ℝ ℝ ℝ - LinearMap.snd ℝ ℝ ℝ) w < 0} := by
      ext p
      simp only [secantDomain, mem_setOf_eq, mem_inter_iff, mem_prod, mem_Iic, LinearMap.sub_apply,
        LinearMap.fst_apply, LinearMap.snd_apply, sub_neg, and_assoc]
    rw [e]
    exact (((convex_Iic T).prod (convex_Iic T)).inter
      (convex_halfSpace_lt (LinearMap.isLinear _) 0)).isPreconnected
  have hmem : (s₀, T) ∈ secantDomain (Iic T) := ⟨h3.le, le_refl T, h3⟩
  have heq := N5_3LiftBase.arg_lifts_eqOn hD (f := fun p : ℝ × ℝ => L' p.2 - L' p.1)
    (a := Function.uncurry (logSecants (Iic T) L')) (b := Function.uncurry (logSecants J L))
    hε.1.1 hres.1.1 hε.1.2 hres.1.2 hmem (h1.trans h2.symm)
  intro u w huw hw
  exact heq (x := (u, w)) ⟨huw.le.trans hw, hw, huw⟩

namespace Items
variable {Ω : Type} [MeasurableSpace Ω] {k : ℝ} {d : Exp Ω} {j : ℕ} {p : d.Plan}

/-- On the law of the labelled ray, each stage is the exit of a logarithmically regular ray. -/
theorem law_logStage (hd : d.valid k) (n : ℕ) :
    ∀ᵐ w ∂d.P.map (fun x => d.γ x 0 n), logStage (exhauster (around d.b.U (d.z 0)) n) w := by
  have hf := hd.1
  have hExh := (LabelRegular hf 0).2.2
  obtain ⟨hk, hfits, hProb, _, hSam, _⟩ := hf
  haveI : IsProbabilityMeasure d.P := hProb
  let q : Seed := .flow k 0 0
  have hp : q.good := by
    refine ⟨hk.1, ?_⟩
    simp [q, Seed.flow]
    linarith [hk.2]
  have hq : q.q < 4 := by simpa [q, Seed.flow] using hk.2
  have hSi := hSam 0
  by_cases htop : d.b.U = ⊤
  · simp only [RaySample, htop, ↓reduceIte] at hSi
    obtain ⟨_, hγ, e, heLaw, hseq⟩ := hSi
    have hγn : AEMeasurable (fun x => d.γ x 0 n) d.P :=
      (measurable_pi_apply n).comp_aemeasurable hγ
    have har : around d.b.U (d.z 0) = ⊤ := by simp [around, htop]
    rw [har]
    have he1 : AEMeasurable e d.P := measurable_fst.comp_aemeasurable heLaw.1
    have heq : d.P.map e = q.rayLaw := by
      rw [← N24_5.map_fst_entrance hp, ← heLaw.2,
        AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable heLaw.1]
      rfl
    haveI : IsFiniteMeasure q.rayLaw := heq ▸ inferInstance
    have hcont : ∀ᵐ a ∂q.rayLaw, a ∈ planeCont :=
      (N21_3.rayLaw_planeLaw q hp).2.1.mono fun a h => ⟨continuous_of_generated h.1, h.2.1⟩
    have hsrc : ∀ᵐ a ∂q.rayLaw, N29_1.LogProps a ∧ Continuous a.tipLog :=
      (N29_1.ae_logProps hp hq).and (N29_1.ae_continuous_tipLog hp hq)
    have hcode : ∀ᵐ c ∂q.rayLaw.map encodePlane,
        N29_1.LogProps (decodePlane c) ∧ Continuous (decodePlane c).tipLog :=
      ae_map_retract measurable_encodePlane measurable_decodePlane
        (hcont.mono fun a h => decodePlane_encode h) hsrc
    let g : ℤ → PlaneCode → PlaneRay := fun i c =>
      (planeContinuous ((decodePlane c).addIndex i)).exitRay (exhauster ⊤ n)
    have hg : ∀ i, Measurable (g i) := fun i =>
      (measurable_exitRay_version _).comp
        ((IGBlueprint.Lib.PlaneTurn.measurable_planeRay_addIndex i).comp measurable_decodePlane)
    have hpc : ∀ (i : ℤ) (c : PlaneCode),
        planeContinuous ((decodePlane c).addIndex i) = (decodePlane c).addIndex i := fun i c => by
      rw [planeContinuous, if_pos (addIndex_cont (decodePlane_cont c) i)]
    have hlaw : ∀ i, ∀ᵐ w ∂(q.rayLaw.map encodePlane).map (g i),
        logStage (exhauster ⊤ n) w := fun i => by
      refine ae_map_planeRay (hg i).aemeasurable (Eventually.of_forall fun c => ?_) ?_
      · simp only [g, hpc]
        exact absolute_cont (addIndex_cont (decodePlane_cont c) i) _
      · filter_upwards [hcode] with c hc
        exact ⟨decodePlane c, i, hc.1, hc.2, by simp only [g, hpc]⟩
    have hac : d.P.map (fun x => d.γ x 0 n) ≪
        Measure.sum (fun i => (q.rayLaw.map encodePlane).map (g i)) := by
      refine Measure.AbsolutelyContinuous.mk fun N hN h0 => ?_
      rw [Measure.sum_apply _ hN, ENNReal.tsum_eq_zero] at h0
      rw [Measure.map_apply_of_aemeasurable hγn hN]
      have hsub : ((fun x => d.γ x 0 n) ⁻¹' N : Set Ω) ≤ᵐ[d.P]
          (⋃ i, e ⁻¹' (encodePlane ⁻¹' (g i ⁻¹' N)) : Set Ω) := by
        have hec : ∀ᵐ x ∂d.P, e x ∈ planeCont := ae_of_ae_map he1 (heq.symm ▸ hcont)
        filter_upwards [hseq, hec] with x hx hxc hxN
        obtain ⟨i, _, hγx⟩ := hx
        refine mem_iUnion.2 ⟨i, ?_⟩
        change g i (encodePlane (e x)) ∈ N
        have e1 : g i (encodePlane (e x)) = d.γ x 0 n := by
          simp only [g, hpc, decodePlane_encode hxc]
          exact (congrFun hγx n).symm
        rw [e1]
        exact hxN
      refine measure_mono_null_ae hsub (measure_iUnion_null fun i => ?_)
      have hS : MeasurableSet (encodePlane ⁻¹' (g i ⁻¹' N)) := measurable_encodePlane (hg i hN)
      rw [← Measure.map_apply_of_aemeasurable he1 hS, heq,
        ← Measure.map_apply measurable_encodePlane (hg i hN),
        ← Measure.map_apply (hg i) hN]
      exact h0 i
    exact hac.ae_le (Measure.ae_sum_iff.2 hlaw)
  · simp only [RaySample, htop, ↓reduceIte] at hSi
    obtain ⟨hzU, hγ, hLaw⟩ := hSi
    set V := around d.b.U (d.z 0) with hV
    set mV := fun w => d.b.m (w + d.z 0) + d.θ * q.σ with hmV
    have hprop : properData V mV :=
      N25_1.properData_around hfits.1 hfits.2.1 htop hzU (d.θ * q.σ)
    have h22 := N25_1.n22_1_hyp q V mV hp hprop
    have hMax : Maximal q V mV (exhauster V) (maximal q V mV) := by
      obtain ⟨J, hJ, _⟩ := h22.2.2.1 (exhauster V) hExh
      exact Classical.epsilon_spec ⟨J, hJ⟩
    obtain ⟨Ω', mΩ, hΩ, hne, ν, hν, hν0, Φ, g, hΦ, hg, hP, hLawΦ, hAC, hRead⟩ :=
      N22_1.exitFullWitness q hp V (exhauster V n) mV hprop (hExh.1 n).1
    letI := mΩ
    letI := hΩ
    letI := hne
    letI := hP
    have hgGood : ∀ᵐ ω ∂ν, N29_1.LogProps (g ω) ∧ Continuous (g ω).tipLog :=
      ae_of_ae_map (p := fun a : PlaneRay => N29_1.LogProps a ∧ Continuous a.tipLog)
        hg.aemeasurable
        (hAC.ae_le ((N29_1.ae_logProps hp hq).and (N29_1.ae_continuous_tipLog hp hq)))
    have hSource : ∀ᵐ ω ∂ν, logStage (exhauster V n) (Φ ω).1 := by
      filter_upwards [hRead, hgGood] with ω h hg'
      obtain ⟨i, hi⟩ := h.2
      exact ⟨g ω, i, hg'.1, hg'.2, hi⟩
    have hlaw := ae_map_planeRay (ν := ν) (g := fun ω => (Φ ω).1)
      (measurable_fst.comp hΦ).aemeasurable (hRead.mono fun _ h => h.1) hSource
    have e1 : d.P.map (fun x => d.γ x 0 n) = ν.map (fun ω => (Φ ω).1) := by
      have h1 : AEMeasurable (fun y : MaxPair V => (y.1 n, y.2)) (maximal q V mV) :=
        (hMax.2.2 n).1
      calc d.P.map (fun x => d.γ x 0 n)
          = (maximal q V mV).map (fun y => y.1 n) := by
            rw [← hLaw.2]
            exact (AEMeasurable.map_map_of_aemeasurable (g := fun y : MaxPair V => y.1 n)
              ((measurable_pi_apply n).comp measurable_fst).aemeasurable hLaw.1).symm
        _ = ((maximal q V mV).map (fun y => (y.1 n, y.2))).map Prod.fst := by
            rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable h1]
            rfl
        _ = (ν.map Φ).map Prod.fst := by rw [(hMax.2.2 n).2, ← hLawΦ]
        _ = ν.map (fun ω => (Φ ω).1) := by
            rw [Measure.map_map measurable_fst hΦ]
            rfl
    exact e1.symm ▸ hlaw

/-- The regularity of a labelled ray. -/
def RayOK (V : Window) (v : Ray) : Prop :=
  (∀ m, v m ∈ planeCont ∧ Tendsto (v m).η atBot (𝓝 0)) ∧
  (∀ n, Ray.endTime V v n < Ray.endTime V v (n+1) ∧
    ∀ t ≤ Ray.endTime V v n, (v n).absolute t = (v (n+1)).absolute t) ∧
  (∀ n, logStage (exhauster V n) (v n))

/-- The regularity of the labelled ray, as a property of its law. -/
theorem law_ray (hd : d.valid k) :
    ∀ᵐ v ∂d.P.map (fun x => d.γ x 0), RayOK (around d.b.U (d.z 0)) v := by
  set V := around d.b.U (d.z 0) with hV
  have hf := hd.1
  have hlab := LabelRegular hf 0
  have hγ : AEMeasurable (fun x => d.γ x 0) d.P := by
    have hSi := hf.2.2.2.2.1 0
    exact hSi.2.1
  let τ : Ray → ℕ → ℝ := fun v n => (planeContinuous (v n)).exitTime (exhauster V n)
  have hτ : ∀ n, Measurable fun v : Ray => τ v n := fun n =>
    (measurable_exitTime_version _).comp (measurable_pi_apply n)
  let G : Set Ray := {v | (∀ m, v m ∈ planeCont ∧ v m ∈ N22_1.PrefixRegular) ∧
    ∀ n, τ v n < τ v (n+1) ∧ ∀ q : ℚ, (q : ℝ) < τ v n →
      (v n).U q = (v (n+1)).U q ∧ (v n).X q = (v (n+1)).X q ∧ (v n).η q = (v (n+1)).η q}
  have hG : MeasurableSet G := by
    have hm : ∀ m, Measurable fun v : Ray => v m := fun m => measurable_pi_apply m
    refine measurableSet_setOfPred.2 (Measurable.and (Measurable.forall fun m => ?_)
      (Measurable.forall fun n => ?_))
    · exact (measurableSet_setOfPred.1 (measurableSet_planeCont.preimage (hm m))).and
        (measurableSet_setOfPred.1 (N22_1.measurableSet_prefixRegular.preimage (hm m)))
    · refine (measurableSet_setOfPred.1 (measurableSet_lt (hτ n) (hτ (n+1)))).and
        (Measurable.forall fun q => ?_)
      refine (measurableSet_setOfPred.1 (measurableSet_lt measurable_const (hτ n))).imp ?_
      refine (measurableSet_setOfPred.1 (measurableSet_eq_fun
        ((measurable_evalU q).comp (hm n)) ((measurable_evalU q).comp (hm (n+1))))).and ?_
      exact (measurableSet_setOfPred.1 (measurableSet_eq_fun
        ((measurable_evalX q).comp (hm n)) ((measurable_evalX q).comp (hm (n+1))))).and
        (measurableSet_setOfPred.1 (measurableSet_eq_fun
          ((measurable_evalη q).comp (hm n)) ((measurable_evalη q).comp (hm (n+1)))))
  have hτeq : ∀ v : Ray, (∀ m, v m ∈ planeCont) → ∀ n, τ v n = Ray.endTime V v n :=
    fun v hv n => by
      simp only [τ, planeContinuous, if_pos (hv n)]
      rfl
  have hGae : ∀ᵐ v ∂d.P.map (fun x => d.γ x 0), v ∈ G := by
    refine (ae_map_iff hγ hG).2 ?_
    filter_upwards [hlab.1, hlab.2.1] with x h1 h2
    refine ⟨fun m => ⟨(h1 m).1, N22_1.prefixRegular_of_cont (h1 m).1 (h1 m).2⟩, fun n => ?_⟩
    have ho := StageOrder hlab.2.2 h2 h1 n
    rw [hτeq _ (fun m => (h1 m).1), hτeq _ (fun m => (h1 m).1)]
    refine ⟨ho.1, fun q hq => ?_⟩
    have e := ho.2 _ le_rfl
    have hm : min (Ray.endTime V (d.γ x 0) n) (q : ℝ) = q := min_eq_right hq.le
    have eU := congrArg (fun a : PlaneRay => a.U q) e
    have eX := congrArg (fun a : PlaneRay => a.X q) e
    have eη := congrArg (fun a : PlaneRay => a.η q) e
    simp only [PlaneRay.absolute, Function.comp_apply] at eU eX eη
    rw [hm] at eU eX eη
    exact ⟨eU, eX, eη⟩
  have hLog : ∀ᵐ v ∂d.P.map (fun x => d.γ x 0), ∀ n, logStage (exhauster V n) (v n) := by
    rw [ae_all_iff]
    intro n
    have hm : AEMeasurable (fun v : Ray => v n) (d.P.map fun x => d.γ x 0) :=
      (measurable_pi_apply n).aemeasurable
    refine ae_of_ae_map (p := fun w : PlaneRay => logStage (exhauster V n) w) hm ?_
    rw [AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply n).aemeasurable hγ]
    exact law_logStage hd n
  filter_upwards [hGae, hLog] with v hv hs
  have hc : ∀ m, v m ∈ planeCont := fun m => (hv.1 m).1
  refine ⟨fun m => ⟨hc m, N22_1.prefixRegular_tendsto (hv.1 m).2⟩, fun n => ?_, hs⟩
  have h := hv.2 n
  rw [hτeq v hc, hτeq v hc] at h
  refine ⟨h.1, fun t ht => ?_⟩
  have hU : ∀ u ≤ Ray.endTime V v n, (v n).U u = (v (n+1)).U u :=
    eq_of_rat_lt (hc n).1.1 (hc (n+1)).1.1 fun q hq => (h.2 q hq).1
  have hX : ∀ u ≤ Ray.endTime V v n, (v n).X u = (v (n+1)).X u :=
    eq_of_rat_lt (hc n).2 (hc (n+1)).2 fun q hq => (h.2 q hq).2.1
  have hη : ∀ u ≤ Ray.endTime V v n, (v n).η u = (v (n+1)).η u :=
    eq_of_rat_lt (hc n).1.2 (hc (n+1)).1.2 fun q hq => (h.2 q hq).2.2
  have hm : ∀ s, min t s ≤ Ray.endTime V v n := fun s => (min_le_left t s).trans ht
  unfold PlaneRay.absolute
  congr 1
  · funext s
    exact hU _ (hm s)
  · funext s
    exact hX _ (hm s)
  · funext s
    exact hη _ (hm s)

/-- A regular ray whose `n`th absolute record is the old record follows the old cut. -/
theorem follows_of {v : Ray} {y : ℝ × PlaneRay} {n : ℕ}
    (hExh : Exhausts (around d.b.U (d.z 0)) (exhauster (around d.b.U (d.z 0))))
    (ho : ∀ n, Ray.endTime (around d.b.U (d.z 0)) v n <
        Ray.endTime (around d.b.U (d.z 0)) v (n+1) ∧
      ∀ t ≤ Ray.endTime (around d.b.U (d.z 0)) v n, (v n).absolute t = (v (n+1)).absolute t)
    (hs : ∀ n, logStage (exhauster (around d.b.U (d.z 0)) n) (v n))
    (hT : y.1 < Ray.endTime (around d.b.U (d.z 0)) v n)
    (he : y.2 = (v n).absolute y.1) : follows d k y v := by
  set V := around d.b.U (d.z 0) with hV
  have hreg := ClockLog ho hExh hs
  obtain ⟨hJo, hJne, hJd, hLc, hLi, hLlo, _⟩ := hreg
  have hlive : Ray.live V v y.1 := ⟨n, hT.le⟩
  have hlog : EqOn y.2.tipLog (Ray.logPath V v) (Iic y.1) := fun t ht => by
    rw [(ReadLogStage ho ((show t ≤ y.1 from ht).trans hT.le)).1, he]
    exact N29_1.tipLog_absolute ht
  have hdeck : deck 0 ∘ Ray.logPath V v = Ray.logPath V v := funext fun t => by simp [deck]
  have hpos : ∀ t ≤ y.1,
      (Passage.ray d.b.U (d.z 0) v k d.θ).pos t = Complex.exp (y.2.tipLog t) + d.z 0 := by
    intro t ht
    change Complex.exp ((deck 0 ∘ Ray.logPath V v) t) + d.z 0 = _
    rw [hdeck, hlog ht]
  refine ⟨hlive, fun t ht => ⟨n, (show t ≤ y.1 from ht).trans hT.le⟩, fun t ht => ?_,
    fun u w huw hw => ?_⟩
  · rw [hpos t ht]
    change _ = Complex.exp (y.2.tipLog t) + 0 + d.z 0
    rw [add_zero]
  · change logSecants {t | Ray.live V v t} (deck 0 ∘ Ray.logPath V v) u w +
        expTurn ((deck 0 ∘ Ray.logPath V v) u) ((deck 0 ∘ Ray.logPath V v) w) =
      logSecants (Iic y.1) y.2.tipLog u w + expTurn (y.2.tipLog u) (y.2.tipLog w)
    rw [hdeck, hlog (show u ∈ Iic y.1 from huw.le.trans hw), hlog (show w ∈ Iic y.1 from hw),
      logSecants_restrict hJo hJne hJd hLc hLi hLlo hlive hlog u w huw hw]

/-- The record of a strict slice is the restored old record, and the rays of its
conditional samples follow it. -/
theorem recordSupport (hd : d.valid k) (hp : d.prepared k j p)
    {n : ℕ} {A : Set Rc} {Y : Rc → ℝ × PlaneRay} {B : ℝ × PlaneRay → Rc}
    (ha : MeasurableSet A) (hy : Measurable Y) (hb : Measurable B)
    (hr : ∀ᵐ x ∂d.P, (d.rc x ∈ A ↔ strictAt d n x) ∧
        (d.rc x ∈ A → Y (d.rc x) = restored n (d.rc x) ∧
          B (Y (d.rc x)) = d.rc x)) :
    ∀ᵐ r ∂d.P.map d.rc, r ∈ A →
      Y r = restored n r ∧ (∀ᵐ x ∂p.R r, follows d k (restored n r) x.2) := by
  haveI : IsProbabilityMeasure d.P := hd.1.2.2.1
  haveI : IsMarkovKernel p.R := hp.2.2.2.2.2.2.2.1
  have hR : Given d.P d.rc d.raw p.R := hp.2.2.2.2.2.2.2.2.1
  set V := around d.b.U (d.z 0) with hV
  have hlab := LabelRegular hd.1 0
  have hrest : Measurable fun r : Rc => (restored n r).2 := by
    have h1 : Measurable fun q : PlaneRay × ℤ => q.1.addIndex q.2 :=
      measurable_from_prod_countable_left fun i => IGBlueprint.Lib.PlaneTurn.measurable_planeRay_addIndex i
    have h2 : Measurable fun r : Rc => r.1.2 n :=
      (measurable_pi_apply n).comp (measurable_snd.comp measurable_fst)
    have h3 : Measurable fun r : Rc => r.2.1 := measurable_fst.comp measurable_snd
    exact h1.comp (h2.prodMk h3)
  have hrc : ∀ x, (restored n (d.rc x)).2 = (d.γ x 0 n).absolute (d.T x) := fun x =>
    addIndex_neg_add ((d.γ x 0 n).absolute (d.T x)) (d.rc x).2.1
  have hT1 : Measurable fun r : Rc => r.1.1 := measurable_fst.comp measurable_fst
  -- the record itself
  let S : Set Rc := {r | r ∈ A → (Y r).2 ∈ planeCont ∧ (restored n r).2 ∈ planeCont ∧
    (Y r).1 = r.1.1 ∧ encodePlane (Y r).2 = encodePlane (restored n r).2}
  have hS : MeasurableSet S := by
    refine MeasurableSet.imp ha ?_
    refine (measurableSet_planeCont.preimage (measurable_snd.comp hy)).inter ?_
    refine (measurableSet_planeCont.preimage hrest).inter ?_
    exact (measurableSet_eq_fun (measurable_fst.comp hy) hT1).inter
      (measurableSet_eq_fun (measurable_encodePlane.comp (measurable_snd.comp hy))
        (measurable_encodePlane.comp hrest))
  have hSae : ∀ᵐ r ∂d.P.map d.rc, r ∈ S := by
    refine (ae_map_iff hR.1 hS).2 ?_
    filter_upwards [hr, hlab.1] with x hx h1 hA
    have hY := (hx.2 hA).1
    have hc : (restored n (d.rc x)).2 ∈ planeCont := by
      rw [hrc]
      exact absolute_cont (h1 n).1 _
    rw [hY]
    exact ⟨hc, hc, rfl, rfl⟩
  -- the conditional rays
  let M : Set (Rc × Input d.b) := {z | z.1 ∈ A →
    (restored n z.1).2 ∈ planeCont ∧
    z.1.1.1 < (planeContinuous (z.2.2 n)).exitTime (exhauster V n) ∧
    (∀ q : ℚ, (q : ℝ) < z.1.1.1 → (restored n z.1).2.U q = (z.2.2 n).U q ∧
      (restored n z.1).2.X q = (z.2.2 n).X q ∧ (restored n z.1).2.η q = (z.2.2 n).η q) ∧
    (∀ q s : ℚ, z.1.1.1 < q → z.1.1.1 < s →
      (restored n z.1).2.U q = (restored n z.1).2.U s ∧
      (restored n z.1).2.X q = (restored n z.1).2.X s ∧
      (restored n z.1).2.η q = (restored n z.1).2.η s)}
  have hM : MeasurableSet M := by
    have hv : Measurable fun z : Rc × Input d.b => z.2.2 n :=
      (measurable_pi_apply n).comp (measurable_snd.comp measurable_snd)
    have he : Measurable fun z : Rc × Input d.b => (restored n z.1).2 := hrest.comp measurable_fst
    have ht : Measurable fun z : Rc × Input d.b => z.1.1.1 := hT1.comp measurable_fst
    refine MeasurableSet.imp (ha.preimage measurable_fst) ?_
    refine (measurableSet_planeCont.preimage he).inter ?_
    refine (measurableSet_lt ht ((measurable_exitTime_version _).comp hv)).inter ?_
    have hq : ∀ (f : Rc × Input d.b → PlaneRay), Measurable f → ∀ q : ℚ,
        Measurable (fun z => (f z).U q) ∧ Measurable (fun z => (f z).X q) ∧
        Measurable (fun z => (f z).η q) := fun f hf q =>
      ⟨(measurable_evalU q).comp hf, (measurable_evalX q).comp hf, (measurable_evalη q).comp hf⟩
    refine MeasurableSet.inter (measurableSet_setOfPred.2 (Measurable.forall fun q => ?_))
      (measurableSet_setOfPred.2 (Measurable.forall fun q => Measurable.forall fun s => ?_))
    · refine (measurableSet_setOfPred.1 (measurableSet_lt measurable_const ht)).imp ?_
      refine (measurableSet_setOfPred.1 (measurableSet_eq_fun (hq _ he q).1 (hq _ hv q).1)).and ?_
      exact (measurableSet_setOfPred.1 (measurableSet_eq_fun (hq _ he q).2.1 (hq _ hv q).2.1)).and
        (measurableSet_setOfPred.1 (measurableSet_eq_fun (hq _ he q).2.2 (hq _ hv q).2.2))
    · refine (measurableSet_setOfPred.1 (measurableSet_lt ht measurable_const)).imp ?_
      refine (measurableSet_setOfPred.1 (measurableSet_lt ht measurable_const)).imp ?_
      refine (measurableSet_setOfPred.1 (measurableSet_eq_fun (hq _ he q).1 (hq _ he s).1)).and ?_
      exact (measurableSet_setOfPred.1 (measurableSet_eq_fun (hq _ he q).2.1 (hq _ he s).2.1)).and
        (measurableSet_setOfPred.1 (measurableSet_eq_fun (hq _ he q).2.2 (hq _ he s).2.2))
  have hjoint : d.P.map (fun x => (d.rc x, d.raw x)) = d.P.map d.rc ⊗ₘ p.R := given_pair_ae hR
  have hpair : AEMeasurable (fun x => (d.rc x, d.raw x)) d.P := hR.1.prodMk hR.2.1
  have hMae : ∀ᵐ z ∂d.P.map d.rc ⊗ₘ p.R, z ∈ M := by
    rw [← hjoint]
    refine (ae_map_iff hpair hM).2 ?_
    filter_upwards [hr, hlab.1] with x hx h1 hA
    have hst : d.T x < Ray.endTime V (d.γ x 0) n := hx.1.1 hA
    have e := hrc x
    change (restored n (d.rc x)).2 ∈ planeCont ∧
      d.T x < (planeContinuous (d.γ x 0 n)).exitTime (exhauster V n) ∧
      (∀ q : ℚ, (q : ℝ) < d.T x → (restored n (d.rc x)).2.U q = (d.γ x 0 n).U q ∧
        (restored n (d.rc x)).2.X q = (d.γ x 0 n).X q ∧
        (restored n (d.rc x)).2.η q = (d.γ x 0 n).η q) ∧
      (∀ q s : ℚ, d.T x < q → d.T x < s →
        (restored n (d.rc x)).2.U q = (restored n (d.rc x)).2.U s ∧
        (restored n (d.rc x)).2.X q = (restored n (d.rc x)).2.X s ∧
        (restored n (d.rc x)).2.η q = (restored n (d.rc x)).2.η s)
    rw [e]
    refine ⟨absolute_cont (h1 n).1 _, ?_, fun q hq => ?_, fun q s hq hs => ?_⟩
    · rw [planeContinuous, if_pos (h1 n).1]
      exact hst
    · simp only [PlaneRay.absolute, Function.comp_apply, min_eq_right hq.le, and_self]
    · simp only [PlaneRay.absolute, Function.comp_apply, min_eq_left hq.le, min_eq_left hs.le,
        and_self]
  have hraw : (d.P.map d.rc ⊗ₘ p.R).map (fun z => z.2.2) = d.P.map (fun x => d.γ x 0) := by
    rw [← hjoint]
    exact AEMeasurable.map_map_of_aemeasurable (g := fun z : Rc × Input d.b => z.2.2)
      (measurable_snd.comp measurable_snd).aemeasurable hpair
  have hReg : ∀ᵐ z ∂d.P.map d.rc ⊗ₘ p.R, RayOK V z.2.2 := by
    have hm : AEMeasurable (fun z : Rc × Input d.b => z.2.2) (d.P.map d.rc ⊗ₘ p.R) :=
      (measurable_snd.comp measurable_snd).aemeasurable
    exact ae_of_ae_map (p := RayOK V) hm (hraw.symm ▸ law_ray hd)
  filter_upwards [hSae, Measure.ae_ae_of_ae_compProd (hMae.and hReg)] with r h1 h2 hA
  have hY := h1 hA
  refine ⟨Prod.ext hY.2.2.1 ?_, ?_⟩
  · rw [← decodePlane_encode hY.1, hY.2.2.2, decodePlane_encode hY.2.1]
  filter_upwards [h2] with x hx
  obtain ⟨hm, hreg⟩ := hx
  change RayOK V x.2 at hreg
  obtain ⟨hc, ho, hs⟩ := hreg
  obtain ⟨hec, hτ, heq, hconst⟩ := hm hA
  change r.1.1 < (planeContinuous (x.2 n)).exitTime (exhauster V n) at hτ
  change ∀ q : ℚ, (q : ℝ) < r.1.1 → (restored n r).2.U q = (x.2 n).U q ∧
    (restored n r).2.X q = (x.2 n).X q ∧ (restored n r).2.η q = (x.2 n).η q at heq
  have hvn := (hc n).1
  rw [planeContinuous, if_pos hvn] at hτ
  have hU : (restored n r).2.U = (x.2 n).U ∘ min r.1.1 := by
    have h0 := eq_of_rat_lt hec.1.1 hvn.1.1 (T := r.1.1) fun q hq => (heq q hq).1
    funext u
    rcases le_total u r.1.1 with hu | hu
    · rw [Function.comp_apply, min_eq_right hu]
      exact h0 u hu
    · rw [Function.comp_apply, min_eq_left hu,
        const_of_rat_gt hec.1.1 (fun q s hq hs => (hconst q s hq hs).1) u hu]
      exact h0 _ le_rfl
  have hX : (restored n r).2.X = (x.2 n).X ∘ min r.1.1 := by
    have h0 := eq_of_rat_lt hec.2 hvn.2 (T := r.1.1) fun q hq => (heq q hq).2.1
    funext u
    rcases le_total u r.1.1 with hu | hu
    · rw [Function.comp_apply, min_eq_right hu]
      exact h0 u hu
    · rw [Function.comp_apply, min_eq_left hu,
        const_of_rat_gt hec.2 (fun q s hq hs => (hconst q s hq hs).2.1) u hu]
      exact h0 _ le_rfl
  have hη : (restored n r).2.η = (x.2 n).η ∘ min r.1.1 := by
    have h0 := eq_of_rat_lt hec.1.2 hvn.1.2 (T := r.1.1) fun q hq => (heq q hq).2.2
    funext u
    rcases le_total u r.1.1 with hu | hu
    · rw [Function.comp_apply, min_eq_right hu]
      exact h0 u hu
    · rw [Function.comp_apply, min_eq_left hu,
        const_of_rat_gt hec.1.2 (fun q s hq hs => (hconst q s hq hs).2.2) u hu]
      exact h0 _ le_rfl
  have he : (restored n r).2 = (x.2 n).absolute r.1.1 := by
    have e0 : (restored n r).2 =
        ⟨(restored n r).2.U, (restored n r).2.X, (restored n r).2.η⟩ := rfl
    rw [e0, hU, hX, hη]
    rfl
  exact follows_of (y := restored n r) (n := n) hlab.2.2 ho hs hτ he

end Items
end IGBlueprint.Lib.N27_1.Q025
