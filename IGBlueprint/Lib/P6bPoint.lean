import IGBlueprint.Lib.P6bPointField
import IGBlueprint.Lib.P6bTheorem
import IGBlueprint.Lib.N22_1FinCore
import IGBlueprint.Lib.N22_1FinMeas
import IGBlueprint.Lib.N22_1Fin
import IGBlueprint.Lib.N28_4FinTrace
import IGBlueprint.Lib.N28_2FinMove
import IGBlueprint.Lib.N25_1FinMove
import IGBlueprint.Lib.N25_1LocalExits
import IGBlueprint.Lib.N26_1GeometricRead
import IGBlueprint.Lib.N29_6FinStop
import IGBlueprint.Lib.N35_1ReadTools
import IGBlueprint.Lib.N27_5BankMatch
import IGBlueprint.Lib.N30_2Trace
import IGBlueprint.Lib.N30_1PrefixParts
import IGBlueprint.Lib.N31_6
import IGBlueprint.Lib.N31_3FinDefs
import IGBlueprint.Lib.N15_3G1Cut
import IGBlueprint.Lib.N15_8FinOut
import IGBlueprint.Lib.N11_4TwoGates
import IGBlueprint.Lib.N11_3FinArr
import IGBlueprint.Lib.N5_2P
import IGBlueprint.Lib.N27_5FinLR

/-!
# Theorem 1.10 for an isolated puncture

The field, the samples and the lines of a domain with one point put back are read from those of the
punctured domain (`puncture_back`); with P6b this gives the determination of the field on the
punctured domain (`p6b_point`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace InnerProductSpace
open scoped Real ENNReal NNReal

namespace IGBlueprint.Lib.P6b
open IGBlueprint IGBlueprint.Lib LQGMetric QuantumZipper

namespace Point

variable {U U' : Window} {a : ℂ} {V V' : Window} {b : ℂ}

/-! ### The exit law -/

theorem ae_push {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {J : Measure α}
    {Φ : α → β} {Ψ : β → α} (hΨ : Measurable Ψ) (h1 : (J.map Φ).map Ψ = J)
    (h2 : ∀ᵐ y ∂J.map Φ, Φ (Ψ y) = y) {q : β → Prop} (h : ∀ᵐ x ∂J, q (Φ x)) :
    ∀ᵐ y ∂J.map Φ, q y := by
  rw [← h1] at h
  filter_upwards [ae_of_ae_map hΨ.aemeasurable h, h2] with y h3 h4
  rwa [h4] at h3

theorem compact_trace {a : PlaneRay} (hc : Continuous a.η) (h0 : Tendsto a.η atBot (𝓝 0)) (t : ℝ) :
    IsCompact (a.trace t) := by
  refine isCompact_of_finite_subcover fun O hO hs => ?_
  obtain ⟨i0, hi0⟩ := mem_iUnion.1 (hs (mem_insert _ _))
  obtain ⟨s0, hs0⟩ := eventually_atBot.1 (h0.eventually ((hO i0).mem_nhds hi0))
  obtain ⟨F, hF⟩ := (isCompact_Icc.image (s := Icc s0 t) hc).elim_finite_subcover O hO
    ((image_mono fun _ h => h.2).trans ((subset_insert _ _).trans hs))
  classical
  refine ⟨insert i0 F, fun y hy => ?_⟩
  rw [Finset.set_biUnion_insert]
  rcases hy with rfl | ⟨s, hs, rfl⟩
  · exact Or.inl hi0
  · rcases le_total s s0 with h | h
    · exact Or.inl (hs0 s h)
    · exact Or.inr (hF ⟨s, ⟨h, hs⟩, rfl⟩)

theorem negLap_of_zero {f : ℂ → ℝ} {z : ℂ} (h : f =ᶠ[𝓝 z] fun _ => 0) : negLap f z = 0 := by
  rw [N22_1Fin.negLap_congr h]
  simp [negLap, d2]

/-- Grounding passes from the field with the point to the field without it. -/
theorem grounded_punct (h : Punct V V' b) {m m' : ℂ → ℝ} (he : ∀ v ∈ points V, m' v = m v)
    {a : PlaneRay} {p : Seed} {s : ℝ} (hcl : IsClosed (a.trace s)) {M : Fld V'}
    (hg : a.grounded p m' s M) : a.grounded p m s (restrictField V M) := by
  obtain ⟨hb, hM⟩ := hg
  refine ⟨hb, fun ψ hψ φ hφ => ?_⟩
  have hψ' : plateau (a.trace s) V' ψ 1 :=
    ⟨hψ.1, hψ.2.1, hψ.2.2.1.trans (sub_points h.eq), hψ.2.2.2⟩
  have hf : (N2_3R.incl V V' φ : ℂ → ℝ) = φ := funext (incl_apply h.le φ)
  have hφ' : tsupport (N2_3R.incl V V' φ) ⊆ points V' \ a.trace s := by
    rw [hf]; exact hφ.trans (diff_subset_diff_left (sub_points h.eq))
  have hmean : ψ * (a.mean p s - m') = ψ * (a.mean p s - m) := by
    funext z
    by_cases hz : z ∈ points V
    · simp only [Pi.mul_apply, Pi.sub_apply, he z hz]
    · rw [Pi.mul_apply, Pi.mul_apply,
        image_eq_zero_of_notMem_tsupport fun hh => hz (hψ.2.2.1 hh), zero_mul, zero_mul]
  have hsrc : a.sourceTerm p s m' ψ = a.sourceTerm p s m ψ := by
    unfold PlaneRay.sourceTerm
    rw [hmean]
  rw [restrict_incl h.le, hM ψ hψ' _ hφ', hsrc, hf]
  congr 1
  · unfold against
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ points V
    · simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, he z hz]
    · simp only [image_eq_zero_of_notMem_tsupport fun hh => hz (φ.tsupport_subset hh), mul_zero]
  · obtain ⟨ε, hε, h1⟩ := vanish_near h.not_mem φ
    have h2 : ∃ δ > 0, ∀ y ∈ ball b δ, a.sourceTerm p s m ψ y = 0 := by
      have hbψ : b ∉ tsupport ψ := fun hh => h.not_mem (hψ.2.2.1 hh)
      obtain ⟨δ, hδ, hs⟩ := Metric.isOpen_iff.1 (isClosed_tsupport ψ).isOpen_compl b hbψ
      refine ⟨δ, hδ, fun y hy => ?_⟩
      have h0 : (ψ * (a.mean p s - m)) =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds (hs hy)] with t ht
        rw [Pi.mul_apply, image_eq_zero_of_notMem_tsupport ht, zero_mul]
      unfold PlaneRay.sourceTerm
      refine Set.indicator_apply_eq_zero.2 fun _ => ?_
      change -negLap (ψ * (a.mean p s - m)) y = 0
      rw [negLap_of_zero h0, neg_zero]
    obtain ⟨δ, hδ, h2⟩ := h2
    change zeroGFFTestCov (points V' \ a.trace s) (a.sourceTerm p s m ψ) φ =
      zeroGFFTestCov (points V \ a.trace s) (a.sourceTerm p s m ψ) φ
    have hA : points V \ a.trace s = (points V' \ a.trace s) \ {b} := by
      rw [h.diff, diff_diff_comm]
    rw [hA]
    exact (cov_punct (V'.isOpen.sdiff hcl) b (lt_min hε hδ)
      (fun y hy => h2 y (ball_subset_ball (min_le_right _ _) hy))
      (fun y hy => h1 y (ball_subset_ball (min_le_left _ _) hy))).symm

/-- **The law at an exit window does not see the point.** -/
theorem exit_law (h : Punct V V' b) {p : Seed} (hp : p.good) {m m' : ℂ → ℝ}
    (he : ∀ v ∈ points V, m' v = m v) (hU : properData V m) (hU' : properData V' m')
    {W : Window} (hW : exitWindow W V) :
    (exitJoint p m' W V').map (fun x => (x.1, restrictField V x.2)) = exitJoint p m W V := by
  have hW' : exitWindow W V' := ⟨hW.1, hW.2.1, hW.2.2.1, hW.2.2.2.trans (sub_points h.eq)⟩
  have hm := N22_1Fin.locallyIntegrableOn_of_proper hU
  have hm'c : ContinuousOn m' (points V') := fun x hx =>
    (hU'.2.2.2.2 x hx).1.continuousAt.continuousWithinAt
  have hm' := N22_1Fin.locallyIntegrableOn_of_proper hU'
  have hQ : N22_1Fin.UniqueExit p V m W := fun J J' h1 h2 =>
    ((N22_1Fin.n22_1_of p V m hp hU).1 W hW).1.unique h1 h2
  have hJ' := N22_1Fin.exitJoint_spec ((N22_1Fin.n22_1_of p V' m' hp hU').1 W hW').1.exists
  set J' := exitJoint p m' W V'
  set R : Fld V' → Fld V := restrictField V with hR
  have hRm : Measurable R := N2_3R.measurable_restrictField h.le
  set Φ : ExitPair V' → ExitPair V := fun x => (x.1, R x.2) with hΦ
  have hΦm : Measurable Φ := measurable_fst.prodMk (hRm.comp measurable_snd)
  obtain ⟨hG, had, hst⟩ := hJ'
  have hprob : IsProbabilityMeasure J' := hG.1
  obtain ⟨G, hGm, hGR⟩ := exists_inverse h hU'.1.2 hm'c
  set Ψ : ExitPair V → ExitPair V' := fun y => (y.1, G y.2)
  have hΨm : Measurable Ψ := measurable_fst.prodMk (hGm.comp measurable_snd)
  have hlaw : J'.map Prod.snd = gffLaw V' m' := map_of_gff hU'.1.2 hm' hG
  rw [← hlaw] at hGR
  have hinv : ∀ᵐ x ∂J', Ψ (Φ x) = x :=
    (ae_of_ae_map measurable_snd.aemeasurable hGR).mono fun x hx => Prod.ext rfl hx
  have h1 : (J'.map Φ).map Ψ = J' := by
    rw [Measure.map_map hΨm hΦm, Measure.map_congr (show Ψ ∘ Φ =ᵐ[J'] id from hinv),
      Measure.map_id]
  have : StandardBorelSpace (Fld V) := standardBorelSpace_distOn V
  have h2 : ∀ᵐ y ∂J'.map Φ, Φ (Ψ y) = y := by
    have hS : MeasurableSet {y : ExitPair V | Φ (Ψ y) = y} := by
      have : {y : ExitPair V | Φ (Ψ y) = y} = {y | R (G y.2) = y.2} := by
        ext y; exact ⟨fun e => congrArg Prod.snd e, fun e => Prod.ext rfl e⟩
      rw [this]
      exact measurableSet_eq_fun (hRm.comp (hGm.comp measurable_snd)) measurable_snd
    exact (ae_map_iff hΦm.aemeasurable hS).2 (hinv.mono fun x hx => congrArg Φ hx)
  set J := J'.map Φ with hJ
  have hprobJ : IsProbabilityMeasure J :=
    ⟨by rw [Measure.map_apply hΦm MeasurableSet.univ, preimage_univ]; exact measure_univ⟩
  have hgood : ∀ᵐ x ∂J', x.1 ∈ N22_1Fin.Good :=
    (show ∀ᵐ x ∂J', N22_1Fin.Adm p W x.1 from had).mono fun _ h => h.good
  have hgoodJ : ∀ᵐ y ∂J, y.1 ∈ N22_1Fin.Good :=
    ae_push hΨm h1 h2 (q := fun y => y.1 ∈ N22_1Fin.Good) hgood
  refine N22_1Fin.eq_exitJoint hQ ⟨?_, ?_, fun τ hτ => ?_⟩
  · refine N22_1Fin.gff_map hm (gff_restrict h he hG) hprobJ measurable_snd ?_
    rw [Measure.map_map measurable_snd hΦm]; rfl
  · exact ae_push hΨm h1 h2 had
  · have hτ' : exitStop W J' τ := by
      refine ⟨?_, ae_of_ae_map hΦm.aemeasurable hτ.2⟩
      have e : J.map Prod.fst = J'.map Prod.fst := by
        rw [hJ, Measure.map_map measurable_fst hΦm]; rfl
      exact e ▸ hτ.1
    obtain ⟨M, hMg, hMG⟩ := hst τ hτ'
    have hGG : GreenGiven J' (readSigma J' fun x => (τ x.1, x.1.absolute (τ x.1)))
        (fun x => R x.2) (fun x => R (M x)) (fun x => points V \ x.1.trace (τ x.1)) := by
      refine ⟨hRm.comp_aemeasurable hMG.1, fun B hB => hMG.2.1 _ (hRm hB), fun φ => ?_⟩
      have hf : (N2_3R.incl V V' φ : ℂ → ℝ) = φ := funext (incl_apply h.le φ)
      have h3 := hMG.2.2 (N2_3R.incl V V' φ)
      have e1 : (fun x : ExitPair V' => cis (R x.2 φ)) =
          fun x => cis (x.2 (N2_3R.incl V V' φ)) := by
        funext x; rw [hR, restrict_incl h.le]
      rw [e1]
      refine h3.trans ?_
      have had' : ∀ᵐ x ∂J', N22_1Fin.Adm p W x.1 := had
      filter_upwards [had'] with x hx
      have hcl : IsClosed (x.1.trace (τ x.1)) := (compact_trace hx.continuous_η hx.tendsto _).isClosed
      change charGaussian _ (zeroGFFTestCov (points V' \ x.1.trace (τ x.1)) _ _) =
        charGaussian (R (M x) φ) (zeroGFFTestCov (points V \ x.1.trace (τ x.1)) φ φ)
      have hA : points V \ x.1.trace (τ x.1) = (points V' \ x.1.trace (τ x.1)) \ {b} := by
        rw [h.diff, diff_diff_comm]
      obtain ⟨ε, hε, h4⟩ := vanish_near h.not_mem φ
      rw [hf, hA, cov_punct (W := points V' \ x.1.trace (τ x.1)) (V'.isOpen.sdiff hcl) b hε h4 h4, hR, restrict_incl h.le]
    obtain ⟨g, hg, hgM, hgG⟩ := N22_1Fin.greenGiven_map hΦm (N22_1Fin.stdAe_pair hgood)
      (N22_1Fin.stdAe_pair hgoodJ) (N22_1Fin.aemeasurable_record hgoodJ hτ.1.1)
      (F := fun x => (τ x.1, x.1.absolute (τ x.1))) (Eventually.of_forall fun _ => rfl)
      (h' := Prod.snd) measurable_snd (fun _ => rfl)
      (A' := fun y => points V \ y.1.trace (τ y.1)) (Eventually.of_forall fun _ => rfl) hGG
    refine ⟨fun y => g (τ y.1, y.1.absolute (τ y.1)), ?_, hgG⟩
    refine ae_push hΨm h1 h2
      (q := fun y => y.1.grounded p m (τ y.1) (g (τ y.1, y.1.absolute (τ y.1)))) ?_
    filter_upwards [hMg, hgM, had] with x h3 h4 h5
    have h6 : N22_1Fin.Adm p W x.1 := h5
    change x.1.grounded p m (τ x.1) (g (τ x.1, x.1.absolute (τ x.1)))
    rw [← h4]
    exact grounded_punct h he (compact_trace h6.continuous_η h6.tendsto _).isClosed h3

/-! ### Rays and their paths -/

theorem cut_ray {e : PlaneRay} {W : Window} {T : ℝ} (hl : N22_1Fin.Leaves W e) (hT : e.exitTime W ≤ T) :
    (e.absolute T).exitRay W = e.exitRay W ∧ (e.absolute T).exitPath W = e.exitPath W := by
  have ht := N22_1Fin.exitTime_congr (N22_1Fin.SamePast.absolute e T) hl hT
  constructor
  · unfold PlaneRay.exitRay
    rw [ht]
    exact N22_1Fin.absolute_absolute e hT
  · unfold PlaneRay.exitPath
    rw [ht]
    exact N29_6Fin.prefixTo_congr (T := T)
      (fun u hu => by change e.η (min T u) = e.η u; rw [min_eq_right hu]) hT

theorem prefix_data {a : PlaneRay} (hc : Continuous a.η) (h0 : Tendsto a.η atBot (𝓝 0)) (s : ℝ) :
    (a.prefixTo s).finish = pt (a.η s) ∧ (a.prefixTo s).trace ⊆ pt '' a.trace s ∧
      pt '' a.trace s ⊆ (a.prefixTo s).trace := by
  set f : ℝ → Sph := fun t => if t ≤ 0 then pt 0 else pt (a.η (s + Real.log t)) with hf
  have hfc : ContinuousOn f unitInterval := by
    refine (OnePoint.continuous_coe.comp_continuousOn
      (N30_1PrefixParts.continuousOn_prefixParam hc.continuousOn h0 (z := 0) (T := s))).congr
      fun t _ => ?_
    change f t = pt (N30_1PrefixParts.prefixParam a.η 0 s t)
    simp only [hf, N30_1PrefixParts.prefixParam]
    split_ifs <;> rfl
  have htr : (a.prefixTo s).trace = f '' unitInterval := N30_2Trace.trace_ofFun hfc
  refine ⟨?_, ?_, ?_⟩
  · change (Curve.ofFun f).finish = _
    rw [N27_5.finish_ofFun' hfc]
    simp [hf, Real.log_one]
  · rw [htr]
    rintro _ ⟨t, ht, rfl⟩
    simp only [hf]
    split_ifs with h1
    · exact mem_image_of_mem _ (mem_insert _ _)
    · refine mem_image_of_mem _ (mem_insert_of_mem _ (mem_image_of_mem _ ?_))
      have := Real.log_nonpos ht.1 ht.2
      exact mem_Iic.2 (by linarith)
  · rw [htr]
    rintro _ ⟨y, hy, rfl⟩
    rcases hy with rfl | ⟨u, hu, rfl⟩
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [hf]⟩
    · refine ⟨Real.exp (u - s), ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (sub_nonpos.2 hu)⟩, ?_⟩
      simp [hf, not_le.2 (Real.exp_pos _), Real.log_exp]

theorem ae_ray_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {J : Measure α}
    {Λ : α → β} (hΛ : Measurable Λ) {F G : β → PlaneRay} (hF : Measurable F) (hG : Measurable G)
    (h : ∀ᵐ x ∂J, F (Λ x) = G (Λ x) ∧ F (Λ x) ∈ N22_1Fin.Good) : ∀ᵐ y ∂J.map Λ, F y = G y := by
  set S : Set β := {y | (F y ∈ N22_1Fin.Good ∧ G y ∈ N22_1Fin.Good) ∧
    ∀ q : ℚ, (F y).U q = (G y).U q ∧ (F y).X q = (G y).X q ∧ (F y).η q = (G y).η q} with hS
  have hSm : MeasurableSet S := by
    refine ((N22_1Fin.measurableSet_good.preimage hF).inter
      (N22_1Fin.measurableSet_good.preimage hG)).inter ?_
    refine measurableSet_setOfPred.2 (Measurable.forall fun q => measurableSet_setOfPred.1 ?_)
    exact
      (measurableSet_eq_fun ((N22_1Fin.measurable_rayU _).comp hF)
        ((N22_1Fin.measurable_rayU _).comp hG)).inter
      ((measurableSet_eq_fun ((N22_1Fin.measurable_rayX _).comp hF)
        ((N22_1Fin.measurable_rayX _).comp hG)).inter
      (measurableSet_eq_fun ((N22_1Fin.measurable_rayη _).comp hF)
        ((N22_1Fin.measurable_rayη _).comp hG)))
  have h1 : ∀ᵐ y ∂J.map Λ, y ∈ S := (ae_map_iff hΛ.aemeasurable hSm).2
    (h.mono fun x hx => ⟨⟨hx.2, hx.1 ▸ hx.2⟩, fun q => by rw [hx.1]; exact ⟨rfl, rfl, rfl⟩⟩)
  refine h1.mono fun y hy => ?_
  obtain ⟨⟨a1, b1⟩, hq⟩ := hy
  have hU : (F y).U = (G y).U := Rat.denseRange_cast.equalizer a1.1 b1.1 (funext fun q => (hq q).1)
  have hX : (F y).X = (G y).X :=
    Rat.denseRange_cast.equalizer a1.2.2 b1.2.2 (funext fun q => (hq q).2.1)
  have hη : (F y).η = (G y).η :=
    Rat.denseRange_cast.equalizer a1.2.1 b1.2.1 (funext fun q => (hq q).2.2)
  revert hU hX hη
  cases F y; cases G y
  rintro rfl rfl rfl
  rfl

/-- Choose the first index at which a measurable condition holds. -/
theorem measurable_select {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {C : ℕ → α → Prop}
    (hC : ∀ k, MeasurableSet {y | C k y}) {F : ℕ → α → β} (hF : ∀ k, Measurable (F k)) :
    ∃ Φ : α → β, Measurable Φ ∧ ∀ y, (∃ k, C k y) → ∃ k, C k y ∧ Φ y = F k y := by
  classical
  have hp : ∀ y, ∃ k, C k y ∨ ¬ ∃ j, C j y := fun y => by
    by_cases h : ∃ j, C j y
    · exact h.imp fun _ hj => Or.inl hj
    · exact ⟨0, Or.inr h⟩
  refine ⟨fun y => F (Nat.find (hp y)) y, Measurable.find hF (fun k => ?_) hp, fun y hy => ?_⟩
  · refine (hC k).union (?_ : MeasurableSet {y | ¬ ∃ j, C j y})
    have : {y | ¬ ∃ j, C j y} = (⋃ j, {y | C j y})ᶜ := by
      ext y; simp
    rw [this]
    exact (MeasurableSet.iUnion hC).compl
  · exact ⟨_, (Nat.find_spec (hp y)).resolve_right (not_not_intro hy), rfl⟩

/-! ### The lines -/

set_option maxHeartbeats 4000000 in
/-- **The rays and their paths on the larger domain are read from those on the smaller one.** -/
theorem lines (h : Punct V V' b) (hb : b ≠ 0) {p : Seed} (hp : p.good) (hq : p.q < 4)
    {m m' : ℂ → ℝ} (he : ∀ v ∈ points V, m' v = m v) (hU : properData V m)
    (hU' : properData V' m') :
    ∃ (Θ : Ray × Fld V → Ray) (G : Fld V → Fld V') (Φ : (ℕ → Curve) → ℕ → Curve),
      Measurable Θ ∧ Measurable G ∧ Measurable Φ ∧
      (∀ᵐ T ∂gffLaw V' m', G (restrictField V T) = T) ∧
      (maximal p V m).map (fun y => (Θ y, G y.2)) = maximal p V' m' ∧
      ∀ᵐ y ∂maximal p V m, Φ (Ray.code V y.1) = Ray.code V' (Θ y) := by
  have hm'c : ContinuousOn m' (points V') := fun x hx =>
    (hU'.2.2.2.2 x hx).1.continuousAt.continuousWithinAt
  obtain ⟨G, hGm, hGR⟩ := exists_inverse h hU'.1.2 hm'c
  have hW : Exhausts V (exhauster V) :=
    Classical.epsilon_spec (N22_1Fin.exists_exhausts_of_proper hU)
  have hW' : Exhausts V' (exhauster V') :=
    Classical.epsilon_spec (N22_1Fin.exists_exhausts_of_proper hU')
  set W := exhauster V with hWdef
  set W' := exhauster V' with hW'def
  have hmono : Monotone fun n => points (W n) := N22_1Fin.exhausts_mono hW
  have hmono' : Monotone fun n => points (W' n) := N22_1Fin.exhausts_mono hW'
  have h0W : ∀ k, (0:ℂ) ∈ points (W k) := fun k => (hW.1 k).1.1
  have h0' : ∀ n, (0:ℂ) ∈ points (W' n) := fun n => (hW'.1 n).1.1
  have hclos : ∀ n, closure (points (W' n)) ⊆ points (W' (n+1)) := fun n => (hW'.1 n).2.2
  have hN : ∀ k, ∃ N, closure (points (W k)) ⊆ points (W' N) := fun k =>
    (hW.1 k).1.2.2.1.elim_directed_cover (fun n => points (W' n)) (fun n => (W' n).isOpen)
      (((hW.1 k).1.2.2.2.trans (sub_points h.eq)).trans hW'.2.symm.subset) hmono'.directed_le
  choose N hN using hN
  set nn : ℕ → ℕ := fun k => max (N k) k
  have hWW' : ∀ k, points (W k) ⊆ points (W' (nn k)) := fun k =>
    subset_closure.trans ((hN k).trans (hmono' (le_max_left _ _)))
  have hWi' : ∀ k, exitWindow (W k) V' := fun k => ⟨(hW.1 k).1.1, (hW.1 k).1.2.1,
    (hW.1 k).1.2.2.1, (hW.1 k).1.2.2.2.trans (sub_points h.eq)⟩
  have hE : ∀ O, exitWindow O V → ∃ J : Measure (ExitPair V), ExitPrescription p m O J :=
    fun O hO => ((N22_1Fin.n22_1_of p V m hp hU).1 O hO).1.exists
  have hQ : ∀ O, exitWindow O V → N22_1Fin.UniqueExit p V m O :=
    fun O hO J J' h1 h2 => ((N22_1Fin.n22_1_of p V m hp hU).1 O hO).1.unique h1 h2
  have hE' : ∀ O, exitWindow O V' → ∃ J : Measure (ExitPair V'), ExitPrescription p m' O J :=
    fun O hO => ((N22_1Fin.n22_1_of p V' m' hp hU').1 O hO).1.exists
  have hQ' : ∀ O, exitWindow O V' → N22_1Fin.UniqueExit p V' m' O :=
    fun O hO J J' h1 h2 => ((N22_1Fin.n22_1_of p V' m' hp hU').1 O hO).1.unique h1 h2
  have hJs : Maximal p V m W (maximal p V m) :=
    Classical.epsilon_spec (N22_1Fin.maximal_spec hU hE hQ hW).exists
  have hJ' : Maximal p V' m' W' (maximal p V' m') :=
    Classical.epsilon_spec (N22_1Fin.maximal_spec hU' hE' hQ' hW').exists
  have hThin := N28_4Fin.ae_thin_maximal hp hq hU' hb
  set J' := maximal p V' m'
  have : IsProbabilityMeasure J' := hJ'.1
  have hA : ∀ᵐ x ∂J', ∀ n, N22_1Fin.Adm p (W' n) (x.1 n) := ae_all_iff.2 fun n => by
    have h1 := hJ'.2.2 n
    have h2 := N22_1Fin.ae_adm (N22_1Fin.exitJoint_spec (hE' _ (hW'.1 n).1))
    rw [← h1.2] at h2
    exact ae_of_ae_map h1.1 h2
  have hsnd : J'.map Prod.snd = gffLaw V' m' := by
    have h1 := hJ'.2.2 0
    have h2 := (N22_1Fin.exitJoint_spec (hE' _ (hW'.1 0).1)).1
    have h3 : J'.map Prod.snd = (exitJoint p m' (W' 0) V').map Prod.snd := by
      rw [← h1.2, AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable h1.1]
      rfl
    rw [h3]
    exact map_of_gff hU'.1.2 (N22_1Fin.locallyIntegrableOn_of_proper hU') h2
  have hGR' : ∀ᵐ x ∂J', G (restrictField V x.2) = x.2 := by
    rw [← hsnd] at hGR
    exact ae_of_ae_map measurable_snd.aemeasurable hGR
  set R : Fld V' → Fld V := restrictField V with hR
  have hRm : Measurable R := N2_3R.measurable_restrictField h.le
  set Λ : Ray × Fld V' → Ray × Fld V := fun x =>
    (fun k => N22_1Fin.onGood (fun e => e.exitRay (W k)) (x.1 (nn k)), R x.2) with hΛ
  have hΛm : Measurable Λ :=
    (Measurable.of_eval fun k => (N22_1Fin.measurable_onGood
      (N22_1Fin.measurable_exitRay (W k))).comp ((measurable_pi_apply _).comp measurable_fst)).prodMk
      (hRm.comp measurable_snd)
  -- the rays
  obtain ⟨Θ, hΘm, hΘ⟩ : ∃ Θ : Ray × Fld V → Ray, Measurable Θ ∧ ∀ y n,
      (∃ k, ∃ q : ℚ, (y.1 k).η q ∉ closure (points (W' n))) → ∃ k,
        (∃ q : ℚ, (y.1 k).η q ∉ closure (points (W' n))) ∧
        Θ y n = N22_1Fin.onGood (fun e => e.exitRay (W' n)) (y.1 k) := by
    have hsel : ∀ n, ∃ Φ : Ray × Fld V → PlaneRay, Measurable Φ ∧ ∀ y,
        (∃ k, ∃ q : ℚ, (y.1 k).η q ∉ closure (points (W' n))) → ∃ k,
          (∃ q : ℚ, (y.1 k).η q ∉ closure (points (W' n))) ∧
          Φ y = N22_1Fin.onGood (fun e => e.exitRay (W' n)) (y.1 k) := fun n => by
      refine measurable_select (fun k => ?_) fun k => (N22_1Fin.measurable_onGood
        (N22_1Fin.measurable_exitRay (W' n))).comp ((measurable_pi_apply k).comp measurable_fst)
      rw [setOf_exists]
      exact MeasurableSet.iUnion fun q => isClosed_closure.isOpen_compl.measurableSet.preimage
        ((N22_1Fin.measurable_rayη _).comp ((measurable_pi_apply k).comp measurable_fst))
    choose F hFm hF using hsel
    exact ⟨fun y n => F n y, Measurable.of_eval hFm, fun y n => hF n y⟩
  -- the paths
  set Z : ℕ → Set Sph := fun n => (pt '' points (W' n))ᶜ with hZ
  have hZc : ∀ n, IsClosed (Z n) := fun n =>
    (OnePoint.isOpenEmbedding_coe.isOpenMap _ (W' n).isOpen).isClosed_compl
  obtain ⟨Φ, hΦm, hΦ⟩ : ∃ Φ : (ℕ → Curve) → ℕ → Curve, Measurable Φ ∧ ∀ c n,
      (∃ k, ((c k).through (Z n)).finish ∈ Z n) → ∃ k,
        ((c k).through (Z n)).finish ∈ Z n ∧ Φ c n = (c k).through (Z n) := by
    have hsel : ∀ n, ∃ Φ : (ℕ → Curve) → Curve, Measurable Φ ∧ ∀ c,
        (∃ k, ((c k).through (Z n)).finish ∈ Z n) → ∃ k,
          ((c k).through (Z n)).finish ∈ Z n ∧ Φ c = (c k).through (Z n) := fun n =>
      measurable_select (C := fun k (c : ℕ → Curve) => ((c k).through (Z n)).finish ∈ Z n)
        (F := fun k c => (c k).through (Z n))
        (fun k => (N11_3Fin.meas_finish (hZc n)).preimage
          ((N11_4Gate.measurable_thr (hZc n)).comp (measurable_pi_apply k)))
        fun k => (N11_4Gate.measurable_thr (hZc n)).comp (measurable_pi_apply k)
    choose F hFm hF using hsel
    exact ⟨fun c n => F n c, Measurable.of_eval hFm, fun c n => hF n c⟩
  -- what holds for a sample on the larger domain
  have main : ∀ᵐ x ∂J', Θ (Λ x) = x.1 ∧ Φ (Ray.code V (Λ x).1) = Ray.code V' x.1 ∧
      (∀ i, ((Λ x).1 (i+1)).exitRay (W i) = (Λ x).1 i) ∧ ∀ i, (Λ x).1 i ∈ N22_1Fin.Good := by
    filter_upwards [hA, hJ'.2.1, hThin] with x hxA hxC hxT
    have exit_le : ∀ (a : PlaneRay) (A B : Window), (0:ℂ) ∈ points A → points A ⊆ points B →
        Tendsto a.η atBot (𝓝 0) → N22_1Fin.Leaves B a → a.exitTime A ≤ a.exitTime B :=
      fun a A B h0 hAB ht hl => N22_1Fin.exitTime_le h0 ht fun hh => hl.1 (hAB hh)
    have chain : ∀ j M, j ≤ M → (x.1 M).exitRay (W' j) = x.1 j := by
      intro j M hjM
      induction M, hjM using Nat.le_induction with
      | base => exact (hxA j).fixed
      | succ M hjM ih =>
        have h1 : (x.1 (M+1)).exitRay (W' M) = x.1 M := (hxC M).2
        have hl := (hxA (M+1)).leaves_sub (h0' M) (hmono' (Nat.le_succ M))
        have h2 := (cut_ray ((hxA (M+1)).leaves_sub (h0' j) (hmono' (by omega : j ≤ M+1)))
          (exit_le _ _ _ (h0' j) (hmono' hjM) (hxA (M+1)).tendsto hl)).1
        change ((x.1 (M+1)).exitRay (W' M)).exitRay (W' j) = _ at h2
        rw [h1, ih] at h2
        exact h2.symm
    set f : ℕ → PlaneRay := fun k => (x.1 (nn k)).exitRay (W k) with hf
    have hlk : ∀ k, N22_1Fin.Leaves (W k) (x.1 (nn k)) := fun k =>
      (hxA (nn k)).leaves_sub (h0W k) (hWW' k)
    have hΛf : ∀ k, (Λ x).1 k = f k := fun k => N22_1Fin.onGood_eq (f := fun e => e.exitRay (W k)) (hxA (nn k)).good
    have hfg : ∀ k, f k ∈ N22_1Fin.Good := fun k =>
      N22_1Fin.good_absolute (hxA (nn k)).good _
    have hfη : ∀ k s, (f k).η s = (x.1 (nn k)).η (min ((x.1 (nn k)).exitTime (W k)) s) :=
      fun _ _ => rfl
    have hf0 : ∀ k, Tendsto (f k).η atBot (𝓝 0) := fun k =>
      (hxA (nn k)).tendsto.congr' (by
        filter_upwards [eventually_le_atBot ((x.1 (nn k)).exitTime (W k))] with s hs
        rw [hfη, min_eq_right hs])
    have key : ∀ n k s, (f k).η s ∉ points (W' n) →
        (f k).exitTime (W' n) ≤ (x.1 (nn k)).exitTime (W k) ∧
        (f k).exitRay (W' n) = x.1 n ∧ (f k).exitPath (W' n) = (x.1 n).exitPath (W' n) := by
      intro n k s hs
      set a := x.1 (nn k) with ha
      set T := a.exitTime (W k) with hTdef
      set t := min T s with htdef
      have ht : a.η t ∉ points (W' n) := hs
      have htT : t ≤ T := min_le_left _ _
      have hn : n ≤ nn k := by
        by_contra hh
        have h1 : T ≤ a.exitTime (W' (nn k)) :=
          exit_le _ _ _ (h0W k) (hWW' k) (hxA (nn k)).tendsto (hxA (nn k)).leaves
        have h2 : Iic (a.exitTime (W' (nn k))) ⊆ a.η ⁻¹' closure (points (W' (nn k))) := by
          rw [← closure_Iio]
          exact closure_minimal (fun u hu => subset_closure ((hxA (nn k)).leaves.2 u hu))
            (isClosed_closure.preimage (hxA (nn k)).continuous_η)
        exact ht (hmono' (by omega : nn k + 1 ≤ n) (hclos _ (h2 (htT.trans h1))))
      have hln : N22_1Fin.Leaves (W' n) a := (hxA (nn k)).leaves_sub (h0' n) (hmono' hn)
      have hTn : a.exitTime (W' n) ≤ T :=
        (N22_1Fin.exitTime_le (h0' n) (hxA (nn k)).tendsto ht).trans htT
      have c1 := cut_ray hln hTn
      have c2 := (cut_ray hln le_rfl).2
      have c3 : a.absolute (a.exitTime (W' n)) = x.1 n := chain n (nn k) hn
      rw [c3] at c2
      refine ⟨?_, c1.1.trans (chain n (nn k) hn), c1.2.trans c2.symm⟩
      exact (N22_1Fin.exitTime_congr (N22_1Fin.SamePast.absolute a T) hln hTn).le.trans hTn
    have ex : ∀ n, ∃ k s, (f k).η s ∉ closure (points (W' n)) := by
      intro n
      set a := x.1 (n+1) with ha
      set S := a.exitTime (W' (n+1)) with hSdef
      have hac := (hxA (n+1)).continuous_η
      have hat := (hxA (n+1)).tendsto
      have hl : N22_1Fin.Leaves (W' (n+1)) a := (hxA (n+1)).leaves
      have hin : Iic S ⊆ a.η ⁻¹' closure (points (W' (n+1))) := by
        rw [← closure_Iio]
        exact closure_minimal (fun u hu => subset_closure (hl.2 u hu))
          (isClosed_closure.preimage hac)
      have hbK : b ∉ a.trace S := fun hbK => (hxT (n+1)).2
        ((prefix_data hac hat S).2.2 (mem_image_of_mem pt hbK))
      have hK : a.trace S ⊆ ⋃ k, points (W k) := by
        rw [hW.2]
        intro y hy
        refine mem_of_ne h.eq (hW'.2 ▸ mem_iUnion.2 ⟨n+2, hclos _ ?_⟩) fun hyb => hbK (hyb ▸ hy)
        rcases hy with rfl | ⟨u, hu, rfl⟩
        · exact subset_closure (h0' _)
        · exact hin hu
      obtain ⟨k0, hk0⟩ := (compact_trace hac hat S).elim_directed_cover (fun k => points (W k))
        (fun k => (W k).isOpen) hK hmono.directed_le
      set k := max k0 (n+1) with hk
      have hnk : n+1 ≤ nn k := (le_max_right k0 (n+1)).trans (le_max_right _ _)
      set e := x.1 (nn k) with hedef
      have hch : e.exitRay (W' (n+1)) = a := chain (n+1) (nn k) hnk
      have hSe : S = e.exitTime (W' (n+1)) := by
        rw [hSdef, ← hch]
        exact (hxA (nn k)).exitTime_restrict (h0' _) (hmono' hnk)
      have hae : ∀ u ≤ S, e.η u = a.η u := fun u hu => by
        rw [← hch]
        change e.η u = e.η (min (e.exitTime (W' (n+1))) u)
        rw [min_eq_right (hSe ▸ hu)]
      have hST : S < e.exitTime (W k) := by
        by_contra hh
        push Not at hh
        exact (hlk k).1 (hae _ hh ▸ hk0.trans (hmono (le_max_left _ _))
          (mem_insert_of_mem _ (mem_image_of_mem _ hh)))
      have hfa : (f k).η S = a.η S := by
        rw [hfη, min_eq_right hST.le, hae S le_rfl]
      exact ⟨k, S, fun hh => hl.1 (hfa ▸ hclos n hh)⟩
    have hΘx : Θ (Λ x) = x.1 := by
      funext n
      have h1 : ∃ k, ∃ q : ℚ, ((Λ x).1 k).η q ∉ closure (points (W' n)) := by
        obtain ⟨k, s, hs⟩ := ex n
        have hfc : Continuous (f k).η :=
          (hxA (nn k)).continuous_η.comp (continuous_const.min continuous_id)
        obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_mem_open
          (isClosed_closure.isOpen_compl.preimage hfc) ⟨s, hs⟩
        exact ⟨k, q, by rw [hΛf]; exact hq⟩
      obtain ⟨k, ⟨q, hq⟩, e1⟩ := hΘ (Λ x) n h1
      rw [hΛf] at hq e1
      rw [e1, N22_1Fin.onGood_eq (hfg k)]
      exact (key n k q fun hh => hq (subset_closure hh)).2.1
    have hcode : ∀ k, Ray.code V (Λ x).1 k = (f k).prefixTo ((x.1 (nn k)).exitTime (W k)) := by
      intro k
      change ((Λ x).1 k).exitPath (W k) = _
      rw [hΛf]
      change (f k).prefixTo ((f k).exitTime (W k)) = _
      rw [show (f k).exitTime (W k) = (x.1 (nn k)).exitTime (W k) from
        (hxA (nn k)).exitTime_restrict (h0W k) (hWW' k)]
    have hfc : ∀ k, Continuous (f k).η := fun k =>
      (hxA (nn k)).continuous_η.comp (continuous_const.min continuous_id)
    have hhit : ∀ n k s, (f k).η s ∉ points (W' n) →
        (Ray.code V (Λ x).1 k).through (Z n) = Ray.code V' x.1 n := by
      intro n k s hs
      have hk := key n k s hs
      rw [hcode, hZ]
      exact (N35_1.prefix_through (h0' n) (hfc k) (hf0 k) ⟨s, hs⟩ hk.1).trans hk.2.2
    have hfin : ∀ n, (Ray.code V' x.1 n).finish ∈ Z n := by
      intro n
      change ((x.1 n).prefixTo ((x.1 n).exitTime (W' n))).finish ∈ (pt '' points (W' n))ᶜ
      rw [(prefix_data (hxA n).continuous_η (hxA n).tendsto _).1]
      rintro ⟨w, hw, e1⟩
      exact (hxA n).leaves.1 (OnePoint.coe_injective e1 ▸ hw)
    have hΦx : Φ (Ray.code V (Λ x).1) = Ray.code V' x.1 := by
      funext n
      have h1 : ∃ k, ((Ray.code V (Λ x).1 k).through (Z n)).finish ∈ Z n := by
        obtain ⟨k, s, hs⟩ := ex n
        exact ⟨k, by rw [hhit n k s fun hh => hs (subset_closure hh)]; exact hfin n⟩
      obtain ⟨k, hk, e1⟩ := hΦ (Ray.code V (Λ x).1) n h1
      rw [e1]
      have h2 : ∃ s, (f k).η s ∉ points (W' n) := by
        by_contra hh
        push Not at hh
        set c := Ray.code V (Λ x).1 k with hc
        have h3 : (c.through (Z n)).finish = c.run (c.firstTime (Z n)) := N31_6.finish_part c _ _
        have h4 : c.run (c.firstTime (Z n)) ∈ c.trace :=
          ⟨_, N15_3G1Cut.firstTime_mem c (Z n), rfl⟩
        rw [hc, hcode] at h4
        obtain ⟨w, hw, e2⟩ := (prefix_data (hfc k) (hf0 k) _).2.1 h4
        rw [← hcode, ← hc, ← h3] at e2
        refine (e2 ▸ hk : pt w ∈ Z n) (mem_image_of_mem _ ?_)
        rcases hw with rfl | ⟨u, _, rfl⟩
        · exact h0' n
        · exact hh u
      obtain ⟨s, hs⟩ := h2
      exact hhit n k s hs
    refine ⟨hΘx, hΦx, fun i => ?_, fun i => hΛf i ▸ hfg i⟩
    set M := max (nn i) (nn (i+1))
    have hfM : ∀ k, nn k ≤ M → f k = (x.1 M).exitRay (W k) := by
      intro k hk
      have h1 := (cut_ray ((hxA M).leaves_sub (h0W k) ((hWW' k).trans (hmono' hk)))
        (exit_le _ _ _ (h0W k) (hWW' k) (hxA M).tendsto
          ((hxA M).leaves_sub (h0' _) (hmono' hk)))).1
      change ((x.1 M).exitRay (W' (nn k))).exitRay (W k) = _ at h1
      rwa [chain _ _ hk] at h1
    rw [hΛf, hΛf, hfM i (le_max_left _ _), hfM (i+1) (le_max_right _ _)]
    exact (cut_ray ((hxA M).leaves_sub (h0W i) ((hmono (Nat.le_succ i)).trans ((hWW' (i+1)).trans
      (hmono' (le_max_right _ _))))) (exit_le _ _ _ (h0W i) (hmono (Nat.le_succ i))
      (hxA M).tendsto ((hxA M).leaves_sub (h0W (i+1)) ((hWW' (i+1)).trans
      (hmono' (le_max_right _ _)))))).1
  -- the law on the smaller domain
  set J := J'.map Λ with hJ
  have hJprob : IsProbabilityMeasure J :=
    ⟨by rw [Measure.map_apply hΛm MeasurableSet.univ, preimage_univ]; exact measure_univ⟩
  have marg : ∀ i, J.map (fun y => (y.1 i, y.2)) = exitJoint p m (W i) V := by
    intro i
    set Φf : ExitPair V' → ExitPair V := fun x => (x.1, R x.2) with hΦf
    have hΦfm : Measurable Φf := measurable_fst.prodMk (hRm.comp measurable_snd)
    have hrm := N22_1Fin.measurable_restr (U := V') (W i)
    have hpr : Measurable fun y : Ray × Fld V => (y.1 i, y.2) :=
      ((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd
    have h1 := hJ'.2.2 (nn i)
    have hg := N22_1Fin.ae_good (N22_1Fin.exitJoint_spec (hE' _ (hW'.1 (nn i)).1))
    have h2 : J.map (fun y => (y.1 i, y.2)) =
        ((exitJoint p m' (W' (nn i)) V').map (N22_1Fin.restr (W i))).map Φf := by
      rw [← h1.2, Measure.map_map hΦfm hrm, hJ, Measure.map_map hpr hΛm,
        AEMeasurable.map_map_of_aemeasurable (hΦfm.comp hrm).aemeasurable h1.1]
      rfl
    rw [h2, ← N22_1Fin.map_exitRestrict hg, N22_1Fin.exitJoint_restrict hU' (hQ' _ (hWi' i))
      (hWi' i) (hE' _ (hW'.1 (nn i)).1) (hWW' i)]
    exact exit_law h hp he hU hU' (hW.1 i).1
  have hJA : ∀ᵐ y ∂J, ∀ i, N22_1Fin.Adm p (W i) (y.1 i) := ae_all_iff.2 fun i => by
    have h2 := N22_1Fin.ae_adm (N22_1Fin.exitJoint_spec (hE _ (hW.1 i).1))
    rw [← marg i] at h2
    exact ae_of_ae_map (((measurable_pi_apply i).comp measurable_fst).prodMk
      measurable_snd).aemeasurable h2
  have hcons : ∀ᵐ y ∂J, ∀ i,
      N22_1Fin.onGood (fun e => e.exitRay (W i)) (y.1 (i+1)) = y.1 i := ae_all_iff.2 fun i => by
    refine ae_ray_map hΛm (F := fun y : Ray × Fld V =>
      N22_1Fin.onGood (fun e => e.exitRay (W i)) (y.1 (i+1))) (G := fun y => y.1 i)
      ((N22_1Fin.measurable_onGood (N22_1Fin.measurable_exitRay (W i))).comp
        ((measurable_pi_apply _).comp measurable_fst))
      ((measurable_pi_apply i).comp measurable_fst) (main.mono fun x hx => ?_)
    have e1 := N22_1Fin.onGood_eq (f := fun e => e.exitRay (W i)) (hx.2.2.2 (i+1))
    exact ⟨e1.trans (hx.2.2.1 i), (e1.trans (hx.2.2.1 i)).symm ▸ hx.2.2.2 i⟩
  have hJmax : Maximal p V m W J := by
    refine ⟨hJprob, ?_, fun i => ⟨(((measurable_pi_apply i).comp measurable_fst).prodMk
      measurable_snd).aemeasurable, marg i⟩⟩
    filter_upwards [hJA, hcons] with y h1 h2 i
    refine ⟨(h1 i).1, ?_⟩
    rw [← h2 i, N22_1Fin.onGood_eq (h1 (i+1)).good]
  have hJeq : J = maximal p V m := (N22_1Fin.maximal_spec hU hE hQ hW).unique hJmax hJs
  set Ψ : Ray × Fld V → Ray × Fld V' := fun y => (Θ y, G y.2) with hΨ
  have hΨm : Measurable Ψ := hΘm.prodMk (hGm.comp measurable_snd)
  have hinv : ∀ᵐ x ∂J', Ψ (Λ x) = x := by
    filter_upwards [main, hGR'] with x h1 h2
    exact Prod.ext h1.1 h2
  have h1 : J.map Ψ = J' := by
    rw [hJ, Measure.map_map hΨm hΛm, Measure.map_congr (show Ψ ∘ Λ =ᵐ[J'] id from hinv),
      Measure.map_id]
  have h2 : ∀ᵐ y ∂J, Λ (Ψ y) = y := by
    have a1 : ∀ᵐ y ∂J, ∀ i, (Λ (Ψ y)).1 i = y.1 i := ae_all_iff.2 fun i => by
      refine ae_ray_map hΛm (F := fun y => (Λ (Ψ y)).1 i) (G := fun y => y.1 i)
        ((measurable_pi_apply i).comp (measurable_fst.comp (hΛm.comp hΨm)))
        ((measurable_pi_apply i).comp measurable_fst) ?_
      filter_upwards [hinv, main] with x e1 e2
      rw [e1]
      exact ⟨rfl, e2.2.2.2 i⟩
    have : StandardBorelSpace (Fld V) := standardBorelSpace_distOn V
    have a2 : ∀ᵐ y ∂J, R (G y.2) = y.2 := by
      refine (ae_map_iff hΛm.aemeasurable
        (measurableSet_eq_fun (hRm.comp (hGm.comp measurable_snd)) measurable_snd)).2 ?_
      filter_upwards [hGR'] with x e1
      change R (G (R x.2)) = R x.2
      rw [e1]
    filter_upwards [a1, a2] with y e1 e2
    exact Prod.ext (funext e1) e2
  refine ⟨Θ, G, Φ, hΘm, hGm, hΦm, hGR, hJeq ▸ h1, ?_⟩
  rw [← hJeq]
  refine ae_push (J := J') (Φ := Λ) hΨm h1 h2 (q := fun y => Φ (Ray.code V y.1) = Ray.code V' (Θ y)) ?_
  filter_upwards [main] with x hx
  rw [hx.1]
  exact hx.2.1

end Point

/-- **The puncture is put back**: the field, the samples and the lines of the larger domain `U'`
are read from those of `U`, and conversely the field. -/
theorem puncture_back {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (U U' : Window) (a : ℂ) (ha : a ∉ points U) (hU' : points U' = points U ∪ {a})
    (m : ℂ → ℝ) (θ : ℝ) (h : Ω → Fld U)
    (hbd : ∃ r C : ℝ, 0 < r ∧ ∀ v ∈ points U, ‖v - a‖ < r → |m v| ≤ C)
    (hK' : ∃ K : Set ℂ, K ⊆ (points U')ᶜ ∧ IsConnected K ∧ K.Nontrivial)
    (z : ℕ → ℂ) (γ : Ω → ℕ → Ray) (hd : denseRays P m 2 θ z h γ) :
    ∃ (m' : ℂ → ℝ) (h' : Ω → Fld U') (γ' : Ω → ℕ → Ray),
      (∀ v ∈ points U, m' v = m v) ∧ denseRays P m' 2 θ z h' γ' ∧
      Recovers P (fun x => geometries U z (γ x)) (fun x => geometries U' z (γ' x)) ∧
      Recovers P h' h := by
  obtain ⟨hpm, hz, hsf⟩ := hd
  have haem := N31_3Fin.aem_geometries hsf
  obtain ⟨hk, hfit, hP, hlaw, hray⟩ := hsf
  have hpu : Point.Punct U U' a := ⟨ha, hU'⟩
  obtain ⟨m', hpm', he⟩ := Point.proper_ext ha hU' m hpm hbd hK'
  have htop : U ≠ ⊤ := hpm.2.1
  have htop' : U' ≠ ⊤ := hpm'.2.1
  have hlawU : (Background.proper U m).law = gffLaw U m := if_neg htop
  have hlawU' : (Background.proper U' m').law = gffLaw U' m' := if_neg htop'
  rw [hlawU] at hlaw
  change HasLawOn P h (gffLaw U m) at hlaw
  have hfit' : (Background.proper U' m').fits (.flow 2 0 0) :=
    ⟨Or.inl ⟨hpm'.1, htop', hpm'.2.2.2, rfl⟩, hpm'.2.2.1, fun e => absurd e htop'⟩
  -- the field
  have hm'c : ContinuousOn m' (points U') := fun x hx =>
    (hpm'.2.2.2 x hx).1.continuousAt.continuousWithinAt
  obtain ⟨G₀, hG₀, hG₀R⟩ := Point.exists_inverse hpu hpm'.1.2 hm'c
  have hml : LocallyIntegrableOn m (points U) :=
    (show ContinuousOn m (points U) from fun x hx =>
      (hpm.2.2.2 x hx).1.continuousAt.continuousWithinAt).locallyIntegrableOn
      U.isOpen.measurableSet
  have hgff' := N25_2.gff_gffLaw hpm'.1.2
    (hm'c.locallyIntegrableOn (μ := volume) U'.isOpen.measurableSet)
  set R : Fld U' → Fld U := restrictField U with hR
  have hRm : Measurable R := N2_3R.measurable_restrictField hpu.le
  have hRlaw : (gffLaw U' m').map R = gffLaw U m :=
    Point.map_of_gff hpm.1.2 hml (Point.gff_restrict hpu he hgff')
  set h' : Ω → Fld U' := fun x => G₀ (h x) with hh'
  have hh'a : AEMeasurable h' P := hG₀.comp_aemeasurable hlaw.1
  have hlaw' : HasLawOn P h' (gffLaw U' m') := by
    refine ⟨hh'a, ?_⟩
    have e1 : P.map h' = (P.map h).map G₀ := by
      rw [AEMeasurable.map_map_of_aemeasurable hG₀.aemeasurable hlaw.1]
      rfl
    rw [e1, hlaw.2, ← hRlaw, Measure.map_map hG₀ hRm, Measure.map_congr (show G₀ ∘ R =ᵐ[gffLaw U' m'] id from hG₀R),
      Measure.map_id]
  have : StandardBorelSpace (Fld U) := standardBorelSpace_distOn U
  have hRh : ∀ᵐ x ∂P, R (h' x) = h x := by
    have h1 : ∀ᵐ S ∂gffLaw U m, R (G₀ S) = S := by
      rw [← hRlaw]
      refine (ae_map_iff hRm.aemeasurable
        (measurableSet_eq_fun (hRm.comp hG₀) measurable_id)).2 ?_
      filter_upwards [hG₀R] with T hT
      change R (G₀ (R T)) = R T
      rw [hT]
    rw [← hlaw.2] at h1
    exact ae_of_ae_map hlaw.1 h1
  -- the lines
  set p : Seed := Seed.flow 2 0 0 with hp
  have hpg : p.good := N26_1.flow_seed_good hk
  have hpq : p.q < 4 := by rw [hp]; norm_num [Seed.flow]
  have H : ∀ i, ∃ (Θ : Ω → Ray) (Φ : (ℕ → Curve) → ℕ → Curve), Measurable Φ ∧
      RaySample (.proper U' m') p P (z i) θ h' Θ ∧
      ∀ᵐ x ∂P, Φ (Ray.code (around U (z i)) (γ x i)) = Ray.code (around U' (z i)) (Θ x) := by
    intro i
    obtain ⟨hzU, hγ, hH⟩ := hray i
    change z i ∈ points U at hzU
    have hH' : HasLawOn P (fun x => (γ x i, moveField (around U (z i)) (z i) (θ * p.σ) (h x)))
        (maximal p (around U (z i)) (fun w => m (w + z i) + θ * p.σ)) := by
      have hH0 := hH
      dsimp only at hH0
      rwa [if_neg (show (Background.proper U m).U ≠ ⊤ from htop)] at hH0
    set c := θ * p.σ with hc
    set V := around U (z i) with hV
    set V' := around U' (z i) with hV'
    have hb : a - z i ≠ 0 := sub_ne_zero.2 fun e => ha (e ▸ hzU)
    have hpV : Point.Punct V V' (a - z i) := by
      refine ⟨fun hh => ha ?_, ?_⟩
      · have := N25_1Fin.mem_around.1 hh
        rwa [sub_add_cancel] at this
      · ext w
        rw [hV, hV', mem_union, mem_singleton_iff, N25_1Fin.mem_around, N25_1Fin.mem_around, hU',
          mem_union, mem_singleton_iff, eq_sub_iff_add_eq]
    have hzU' : z i ∈ points U' := Point.sub_points hU' hzU
    have hUd : properData V (fun w => m (w + z i) + c) :=
      N25_1.properData_around (b := .proper U m) hfit.1 hfit.2.1 htop hzU c
    have hUd' : properData V' (fun w => m' (w + z i) + c) :=
      N25_1.properData_around (b := .proper U' m') hfit'.1 hfit'.2.1 htop' hzU' c
    have hei : ∀ w ∈ points V, m' (w + z i) + c = m (w + z i) + c := fun w hw => by
      rw [he _ (N25_1Fin.mem_around.1 hw)]
    obtain ⟨Θ, G, Φ, hΘ, hG, hΦ, hGR, hmap, hcode⟩ :=
      Point.lines hpV hb hpg hpq hei hUd hUd'
    have hmaps : ∀ w ∈ points V', w + z i ∈ points U' := fun w hw => N25_1Fin.mem_around.1 hw
    have hmv : Measurable (moveField V' (z i) c : Fld U' → Fld V') :=
      N28_2Fin.measurable_moveField hmaps
    set Hs : Ω → Fld V := fun x => moveField V (z i) c (h x) with hHs
    set Hs' : Ω → Fld V' := fun x => moveField V' (z i) c (h' x) with hHs'
    have hHs'a : AEMeasurable Hs' P := hmv.comp_aemeasurable hh'a
    have hHs'law : P.map Hs' = gffLaw V' (fun w => m' (w + z i) + c) := by
      have e1 : P.map Hs' = (P.map h').map (moveField V' (z i) c) := by
        rw [AEMeasurable.map_map_of_aemeasurable hmv.aemeasurable hh'a]
        rfl
      rw [e1, hlaw'.2]
      exact N28_2Fin.moveField_law (z := z i) (c := c) hpm'.1 hm'c
    -- the moved field restricts to the moved field
    have hmove : ∀ T : Fld U', restrictField V (moveField V' (z i) c T) =
        moveField V (z i) c (R T) := by
      intro T
      refine DFunLike.ext _ _ fun φ => ?_
      have hs : tsupport (fun w => φ (w - z i)) ⊆ points U := by
        have hcl : IsClosed ((fun w : ℂ => w - z i) ⁻¹' tsupport (φ : ℂ → ℝ)) :=
          (isClosed_tsupport _).preimage (by fun_prop)
        refine (closure_minimal ?_ hcl).trans fun w hw => ?_
        · exact fun w hw => subset_closure hw
        · have := N25_1Fin.mem_around.1 (φ.tsupport_subset hw)
          rwa [sub_add_cancel] at this
      let χ : Test U := ⟨fun w => φ (w - z i), φ.contDiff.comp (contDiff_id.sub contDiff_const),
        φ.hasCompactSupport.comp_homeomorph (Homeomorph.addRight (-z i)), hs⟩
      have e1 : φ = N25_1Fin.mv (z i) χ := by
        ext w
        change φ w = φ (w + z i - z i)
        rw [add_sub_cancel_right]
      have e2 : N2_3R.incl V V' φ = N25_1Fin.mv (z i) (N2_3R.incl U U' χ) := by
        ext w
        rw [Point.incl_apply hpV.le]
        change φ w = N2_3R.incl U U' χ (w + z i)
        rw [Point.incl_apply hpu.le]
        change φ w = φ (w + z i - z i)
        rw [add_sub_cancel_right]
      have hm1 : mass (N2_3R.incl U U' χ) = mass χ := by
        unfold mass
        exact integral_congr_ae (Eventually.of_forall (Point.incl_apply hpu.le χ))
      rw [Point.restrict_incl hpV.le, e2, N25_1Fin.moveField_mv, hm1]
      conv_rhs => rw [e1]
      rw [N25_1Fin.moveField_mv, hR, Point.restrict_incl hpu.le]
    have hpair : AEMeasurable (fun x => (γ x i, Hs x)) P := hH'.1
    have hGH : ∀ᵐ x ∂P, G (Hs x) = Hs' x := by
      rw [← hHs'law] at hGR
      filter_upwards [ae_of_ae_map hHs'a hGR, hRh] with x h1 h2
      rw [show Hs x = restrictField V (Hs' x) by rw [hHs', hmove, h2]]
      exact h1
    set γ' : Ω → Ray := fun x => Θ (γ x i, Hs x) with hγ'
    have hγ'a : AEMeasurable γ' P := hΘ.comp_aemeasurable hpair
    have hΨ : Measurable fun y : Ray × Fld V => (Θ y, G y.2) :=
      hΘ.prodMk (hG.comp measurable_snd)
    have hjoint : HasLawOn P (fun x => (γ' x, Hs' x))
        (maximal p V' (fun w => m' (w + z i) + c)) := by
      refine ⟨hγ'a.prodMk hHs'a, ?_⟩
      have e1 : (fun x => (γ' x, Hs' x)) =ᵐ[P]
          (fun y : Ray × Fld V => (Θ y, G y.2)) ∘ fun x => (γ x i, Hs x) :=
        hGH.mono fun x hx => Prod.ext rfl hx.symm
      rw [Measure.map_congr e1, ← AEMeasurable.map_map_of_aemeasurable hΨ.aemeasurable hpair,
        hH'.2, hmap]
    refine ⟨γ', Φ, hΦ, ⟨hzU', hγ'a, ?_⟩, ?_⟩
    · dsimp only
      rw [if_neg (show (Background.proper U' m').U ≠ ⊤ from htop')]
      exact hjoint
    · have h1 := hcode
      rw [← hH'.2] at h1
      exact ae_of_ae_map hpair h1
  choose Θ Φ hΦ hS hc using H
  refine ⟨m', h', fun x i => Θ i x, he, ⟨hpm', Point.dense_ext hU' hz, hk, hfit', hP, ?_, hS⟩,
    ?_, hh'a, R, hRm, hRh⟩
  · rw [hlawU']; exact hlaw'
  refine ⟨haem, fun g i n => (Φ i (fun k => (g i k).map (translate (-z i))) n).map
    (translate (z i)), ?_, ?_⟩
  · refine Measurable.of_eval fun i => Measurable.of_eval fun n => ?_
    refine (N27_5FinLR.measurable_map_translate _).comp ((measurable_pi_apply n).comp
      ((hΦ i).comp (Measurable.of_eval fun k => ?_)))
    exact (N27_5FinLR.measurable_map_translate _).comp
      ((measurable_pi_apply k).comp (measurable_pi_apply i))
  · filter_upwards [ae_all_iff.2 hc] with x hx
    funext i n
    have e1 : (fun k => (geometries U z (γ x) i k).map (translate (-z i))) =
        Ray.code (around U (z i)) (γ x i) := by
      funext k
      change ((Ray.code (around U (z i)) (γ x i) k).map (translate (z i))).map
        (translate (-z i)) = _
      rw [N15_8Fin.map_comp (N5_2.continuous_translate _) (N5_2.continuous_translate _)]
      refine N15_8Fin.map_ident _ fun q => ?_
      induction q using OnePoint.rec with
      | infty => rfl
      | coe w =>
        change ((w + z i + -z i : ℂ) : Sph) = (w : Sph)
        rw [add_neg_cancel_right]
    change (Φ i (fun k => (geometries U z (γ x) i k).map (translate (-z i))) n).map
      (translate (z i)) = _
    rw [e1, hx i]
    rfl

/-- **Theorem 1.10 for an isolated puncture**: the lines determine the field on a domain with
bounded complement from which one point has been taken out, when the mean is bounded near it. -/
theorem p6b_point {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (U U' : Window) (a : ℂ) (ha : a ∉ points U) (hU' : points U' = points U ∪ {a})
    (m : ℂ → ℝ) (θ : ℝ) (h : Ω → Fld U)
    (hbd : ∃ r C : ℝ, 0 < r ∧ ∀ v ∈ points U, ‖v - a‖ < r → |m v| ≤ C)
    (hK : ∃ R : ℝ, ∀ v : ℂ, R < ‖v‖ → v ∈ points U)
    (hc : ∀ A, IsComp (onSphere U')ᶜ A → pole ∉ A → A.Nontrivial)
    (hm : ∃ R C : ℝ, ∀ v : ℂ, R < ‖v‖ → v ∈ points U → |m v| ≤ C) :
    ∀ z γ, denseRays P m 2 θ z h γ →
      Recovers P (fun x => geometries U z (γ x)) h := by
  intro z γ hd
  obtain ⟨m', h', γ', he, hd', hg, hh⟩ := puncture_back P U U' a ha hU' m θ h hbd
    (Point.continuum_of ha hU' hd.1.1 hK hc) z γ hd
  have hK' : ∃ R : ℝ, ∀ v : ℂ, R < ‖v‖ → v ∈ points U' := by
    obtain ⟨R, hR⟩ := hK
    exact ⟨R, fun v hv => hU' ▸ Or.inl (hR v hv)⟩
  have hm' : ∃ R C : ℝ, ∀ v : ℂ, R < ‖v‖ → v ∈ points U' → |m' v| ≤ C := by
    obtain ⟨R, C, hR⟩ := hm
    refine ⟨max R ‖a‖, C, fun v hv hvU => ?_⟩
    have hvU' : v ∈ points U := by
      rw [hU'] at hvU
      rcases hvU with h1 | h1
      · exact h1
      · rw [mem_singleton_iff] at h1
        subst h1
        exact absurd hv (not_lt.mpr (le_max_right _ _))
    rw [he v hvU']
    exact hR v (lt_of_le_of_lt (le_max_left _ _) hv) hvU'
  have hrec := p6b P U' m' θ h' hd'.1 hK' hc hm' z γ' hd'
  obtain ⟨hgm, f, hf, hfe⟩ := hg
  obtain ⟨_, g, hgg, hge⟩ := hrec
  obtain ⟨_, q, hq, hqe⟩ := hh
  refine ⟨hgm, q ∘ g ∘ f, hq.comp (hgg.comp hf), ?_⟩
  filter_upwards [hfe, hge, hqe] with x h1 h2 h3
  simp only [Function.comp_apply, h1, h2, h3]

end IGBlueprint.Lib.P6b
