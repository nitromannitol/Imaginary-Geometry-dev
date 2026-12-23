import IGBlueprint.Lib.N35_1Copies
import IGBlueprint.S31Samples
import IGBlueprint.Lib.N21_1PairCodeAtom

/-! 35.1, step 1: two copies of one augmented law, conditionally independent
given the dense geometries, and the recovery of the field. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N35_1

open IGBlueprint IGBlueprint.Lib LQGMetric

theorem hasLawOn_comp_mp {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] {P : Measure X} {Q : Measure Y} {F : X → Z} {M : Measure Z}
    (hF : HasLawOn P F M) {g : Y → X} (hg : MeasurePreserving g Q P) :
    HasLawOn Q (fun y => F (g y)) M := by
  have h1 : AEMeasurable F (Q.map g) := by rw [hg.map_eq]; exact hF.1
  refine ⟨h1.comp_measurable hg.measurable, ?_⟩
  change Q.map (F ∘ g) = M
  rw [← AEMeasurable.map_map_of_aemeasurable h1 hg.measurable.aemeasurable, hg.map_eq]
  exact hF.2

/-- The labels of the dyadic seeds of the exterior. -/
theorem exists_labels (a : ℂ) (R : ℝ) :
    ∃ w : ℕ → ℂ, range w = dyadicSeeds (ext351 a R) ∧ Function.Injective w := by
  set S := dyadicSeeds (ext351 a R) with hS
  have hc : S.Countable := by
    refine (Set.countable_range (fun p : ℕ × ℤ × ℤ =>
      ((p.2.1 : ℂ) + p.2.2 * Complex.I) / 2 ^ p.1)).mono ?_
    rintro z ⟨_, j, b, c, rfl⟩
    exact ⟨(j, b, c), rfl⟩
  have hi : S.Infinite := by
    set N := ⌈‖a‖ + R⌉₊ + 1 with hN
    refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ => ((N + k : ℕ) : ℂ))
      (fun i j h => by
        have h' : N + i = N + j := by
          simp only at h
          exact_mod_cast h
        omega) fun k => ?_
    refine ⟨?_, 0, (N + k : ℕ), 0, by simp⟩
    rw [points_ext]
    change R < ‖((N + k : ℕ) : ℂ) - a‖
    have h1 := norm_sub_norm_le ((N + k : ℕ) : ℂ) a
    rw [Complex.norm_natCast] at h1
    have h2 : ‖a‖ + R < ((N + k : ℕ) : ℝ) := by
      have h3 := Nat.le_ceil (‖a‖ + R)
      have h4 : ((⌈‖a‖ + R⌉₊ : ℕ) : ℝ) < ((N + k : ℕ) : ℝ) := by
        exact_mod_cast (show ⌈‖a‖ + R⌉₊ < N + k by omega)
      linarith
    linarith
  haveI := hc.to_subtype
  haveI := hi.to_subtype
  obtain ⟨e⟩ : Nonempty (ℕ ≃ S) := nonempty_equiv_of_countable
  refine ⟨fun i => (e i : ℂ), ?_, Subtype.val_injective.comp e.injective⟩
  change range (Subtype.val ∘ e) = S
  rw [e.surjective.range_comp, Subtype.range_coe]

set_option maxHeartbeats 1000000 in
-- the two copies are one long construction
theorem inversion351 {Ω : Type} [MeasurableSpace Ω] {a : ℂ} {R m θ : ℝ} {P : Measure Ω}
    {z : ℕ → ℂ} (hr : 0 < R) (h : Ω → Fld (ext351 a R))
    (γ : Ω → ℕ → Ray) (hd : denseRays P (fun _ => m) 2 θ z h γ)
    (hc : Diagonal351 a R m θ z) :
    Recovers P (fun x => geometries (ext351 a R) z (γ x)) h := by
  obtain ⟨hpm, hlist, hk, hfit, hP, hh, hray⟩ := hd
  obtain ⟨hG, hU, hcon, hharm⟩ := id hpm
  let U : Window := ext351 a R
  let ν : Measure (Fld U) := gffLaw U fun _ => m
  haveI : IsProbabilityMeasure ν :=
    N25_2.isProbabilityMeasure_gffLaw hG.2 (locallyIntegrableOn_const m)
  have hlaw : (Background.proper U fun _ => m).law = ν := by
    unfold Background.law
    exact if_neg hU
  have hhν : HasLawOn P h ν := by
    rw [hlaw] at hh
    exact hh
  obtain ⟨w, hwr, hwi⟩ := exists_labels a R
  have hzU : ∀ i, z i ∈ points U := fun i => hlist.1 ⟨i, rfl⟩
  have hwU : ∀ i, w i ∈ points U := fun i => by
    have h1 : w i ∈ dyadicSeeds U := hwr ▸ mem_range_self i
    exact h1.1
  -- point rays over the field
  choose γz Fz hγz hFz hlz hgz htz using fun i =>
    exists_point_rays U m θ hG hU hcon (z i) (hzU i)
  choose γw _Fw hγw _hFw hlw _hgw _htw using fun i =>
    exists_point_rays U m θ hG hU hcon (w i) (hwU i)
  obtain ⟨G, hGm, hGlaw, hGpull⟩ := exists_disk a hr hG m θ
  set F : Fld U → ℕ → OpenPath := fun T i => Fz i T with hF
  have hFm : Measurable F := measurable_pi_iff.2 fun i => hFz i
  set lam1 : Measure (ℕ → unitInterval) := Measure.infinitePi fun _ => volume with hlam1
  set lam : Measure ((ℕ → unitInterval) × (unitInterval × unitInterval)) :=
    lam1.prod (volume.prod volume) with hlam
  set ρ := ν.prod lam with hρ
  let view : ∀ {Λ : Type}, (Λ → Fld U × ((ℕ → unitInterval) × (unitInterval × unitInterval))) →
      View351 a R Λ := fun pj =>
    { sample :=
        { field := fun l => (pj l).1
          dense := fun l i => γz i ((pj l).1, (pj l).2.1 i)
          extra := fun l i => γw i ((pj l).1, (pj l).2.1 i) }
      growth := fun l => (G ((pj l).1, (pj l).2.2)).1
      disk := fun l => (G ((pj l).1, (pj l).2.2)).2 }
  -- the law of every copy
  have hcoord : ∀ i, MeasurePreserving
      (fun s : Fld U × ((ℕ → unitInterval) × (unitInterval × unitInterval)) => (s.1, s.2.1 i))
      ρ (ν.prod volume) := fun i =>
    (MeasurePreserving.id ν).prod
      ((measurePreserving_eval_infinitePi (fun _ : ℕ => (volume : Measure unitInterval)) i).comp
        measurePreserving_fst)
  have hfield : MeasurePreserving
      (fun s : Fld U × ((ℕ → unitInterval) × (unitInterval × unitInterval)) => s.1) ρ ν :=
    measurePreserving_fst
  have hlawview : ∀ {Λ : Type} [MeasurableSpace Λ] (Q : Measure Λ) [IsProbabilityMeasure Q]
      (pj : Λ → Fld U × ((ℕ → unitInterval) × (unitInterval × unitInterval)))
      (_hpj : MeasurePreserving pj Q ρ), Law351 Q m θ z w (view pj) := by
    intro Λ _ Q _ pj hpj
    have hf : HasLawOn Q (fun l => (pj l).1) (Background.proper U fun _ => m).law := by
      rw [hlaw]
      have h1 := hfield.comp hpj
      exact ⟨h1.measurable.aemeasurable, h1.map_eq⟩
    have hsame : ∀ (y : ℕ → ℂ) (γy : ℕ → Fld U × unitInterval → Ray),
        (∀ i, y i ∈ points U) → (∀ i, Measurable (γy i)) →
        (∀ i, HasLawOn (ν.prod volume) (fun q => (γy i q,
            moveField (around U (y i)) (y i) (θ * (Seed.flow 2 0 0).σ) q.1))
          (maximal (Seed.flow 2 0 0) (around U (y i))
            (fun _ => m + θ * (Seed.flow 2 0 0).σ))) →
        SameField (.proper U fun _ => m) 2 Q y (fun _ => θ) (fun l => (pj l).1)
          (fun l i => γy i ((pj l).1, (pj l).2.1 i)) := by
      intro y γy hy hγm hγl
      refine ⟨hk, hfit, inferInstance, hf, fun i => ⟨hy i, ?_, ?_⟩⟩
      · exact ((hγm i).comp ((hcoord i).comp hpj).measurable).aemeasurable
      · dsimp only [Background.proper]
        refine Eq.mpr (if_neg hU) ?_
        exact hasLawOn_comp_mp (hγl i) ((hcoord i).comp hpj)
    refine ⟨⟨hpm, hlist, hsame z γz hzU hγz hlz, hsame w γw hwU hγw hlw⟩, ?_, ?_⟩
    · have h2 : MeasurePreserving
          (fun s : Fld U × ((ℕ → unitInterval) × (unitInterval × unitInterval)) => (s.1, s.2.2))
          ρ (ν.prod (volume.prod volume)) :=
        (MeasurePreserving.id ν).prod measurePreserving_snd
      exact hasLawOn_comp_mp hGlaw (h2.comp hpj)
    · have h2 : MeasurePreserving
          (fun s : Fld U × ((ℕ → unitInterval) × (unitInterval × unitInterval)) => (s.1, s.2.2))
          ρ (ν.prod (volume.prod volume)) :=
        (MeasurePreserving.id ν).prod measurePreserving_snd
      exact (h2.comp hpj).quasiMeasurePreserving.ae hGpull
  -- the dense geometries of a copy are read from its field
  have hobs : ∀ {Λ : Type} [MeasurableSpace Λ] (Q : Measure Λ)
      (pj : Λ → Fld U × ((ℕ → unitInterval) × (unitInterval × unitInterval)))
      (_hpj : MeasurePreserving pj Q ρ),
      ∀ᵐ l ∂Q, (view pj).sample.observedAt z l = F (pj l).1 := by
    intro Λ _ Q pj hpj
    have h1 : ∀ i, ∀ᵐ l ∂Q,
        Ray.geometry U (z i) (γz i ((pj l).1, (pj l).2.1 i)) = Fz i (pj l).1 := fun i =>
      ((hcoord i).comp hpj).quasiMeasurePreserving.ae (hgz i)
    filter_upwards [ae_all_iff.2 h1] with l hl
    exact funext hl
  have hcan : MeasurePreserving
      (id : Fld U × ((ℕ → unitInterval) × (unitInterval × unitInterval)) → _) ρ ρ :=
    MeasurePreserving.id ρ
  obtain ⟨_, f, hfm, hfa⟩ := (IGBlueprint.n31_3 ρ (fun _ => m) 2 θ z w (view id).sample
    (hlawview ρ id hcan).1).1
  have hextra0 : ∀ᵐ s ∂ρ, (view id).sample.additional w s = f (F s.1) := by
    filter_upwards [hfa, hobs ρ id hcan] with s h1 h2
    rw [← h1, h2]
    rfl
  -- the two copies
  set μd := ν.map F with hμd
  haveI : IsProbabilityMeasure μd := (Measure.isProbabilityMeasure_map_iff hFm.aemeasurable).2 inferInstance
  set κ := condDistrib (id : Fld U → Fld U) F ν with hκ
  have hjoint : μd ⊗ₘ κ = ν.map (fun T => (F T, T)) :=
    compProd_map_condDistrib hFm.aemeasurable measurable_id.aemeasurable
  set Q0 := μd ⊗ₘ (κ ×ₖ κ) with hQ0
  set Q := Q0.prod lam with hQ
  have hpick : ∀ pick : Fld U × Fld U → Fld U, Measurable pick → (κ ×ₖ κ).map pick = κ →
      MeasurePreserving (fun p : (ℕ → OpenPath) × (Fld U × Fld U) => (p.1, pick p.2))
        Q0 (μd ⊗ₘ κ) := by
    intro pick hp hk'
    have hm : Measurable
        (fun p : (ℕ → OpenPath) × (Fld U × Fld U) => (p.1, pick p.2)) :=
      measurable_fst.prodMk (hp.comp measurable_snd)
    refine ⟨hm, ?_⟩
    have h1 := Measure.compProd_map (μ := μd) (κ := κ ×ₖ κ) hp
    rw [hk'] at h1
    exact h1.symm
  have hpick1 : (κ ×ₖ κ).map Prod.fst = κ := by
    rw [← Kernel.fst_eq, Kernel.fst_prod]
  have hpick2 : (κ ×ₖ κ).map Prod.snd = κ := by
    rw [← Kernel.snd_eq, Kernel.snd_prod]
  have hsnd : MeasurePreserving (Prod.snd : (ℕ → OpenPath) × Fld U → Fld U) (μd ⊗ₘ κ) ν := by
    refine ⟨measurable_snd, ?_⟩
    rw [hjoint]
    exact (Measure.map_map measurable_snd (hFm.prodMk measurable_id)).trans Measure.map_id
  have hFeq : ∀ᵐ p ∂μd ⊗ₘ κ, F p.2 = p.1 := by
    rw [hjoint]
    refine (ae_map_iff (hFm.prodMk measurable_id).aemeasurable
      (measurableSet_eq_fun (hFm.comp measurable_snd) measurable_fst)).2 ?_
    exact Eventually.of_forall fun _ => rfl
  have hcopy : ∀ pick : Fld U × Fld U → Fld U, Measurable pick → (κ ×ₖ κ).map pick = κ →
      MeasurePreserving (fun q : ((ℕ → OpenPath) × (Fld U × Fld U)) ×
          ((ℕ → unitInterval) × (unitInterval × unitInterval)) => (pick q.1.2, q.2)) Q ρ ∧
      ∀ᵐ q ∂Q, F (pick q.1.2) = q.1.1 := by
    intro pick hp hk'
    have h1 := hpick pick hp hk'
    refine ⟨(hsnd.comp h1).prod (MeasurePreserving.id lam), ?_⟩
    exact (h1.comp measurePreserving_fst).quasiMeasurePreserving.ae hFeq
  obtain ⟨hA, hAF⟩ := hcopy Prod.fst measurable_fst hpick1
  obtain ⟨hB, hBF⟩ := hcopy Prod.snd measurable_snd hpick2
  set pA := fun q : ((ℕ → OpenPath) × (Fld U × Fld U)) ×
      ((ℕ → unitInterval) × (unitInterval × unitInterval)) => (q.1.2.1, q.2) with hpA
  set pB := fun q : ((ℕ → OpenPath) × (Fld U × Fld U)) ×
      ((ℕ → unitInterval) × (unitInterval × unitInterval)) => (q.1.2.2, q.2) with hpB
  -- conditional independence of the extra rays of the first copy
  have hind : IndependentOver Q (view pA).sample.field (view pA).sample.extra := by
    set Γ : Fld U × (ℕ → unitInterval) → ℕ → Ray := fun p i => γw i (p.1, p.2 i) with hΓdef
    have hΓ : Measurable Γ := by
      refine measurable_pi_iff.2 fun i => ?_
      have h1 : Measurable (fun p : Fld U × (ℕ → unitInterval) => (p.1, p.2 i)) :=
        measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)
      exact (hγw i).comp h1
    set K : Fld U → Measure (ℕ → Ray) := fun T => lam1.map (fun u => Γ (T, u)) with hK
    have hKm : Measurable K := by
      have e : K = fun T => (lam1.map (Prod.mk T)).map Γ := funext fun T =>
        (Measure.map_map hΓ measurable_prodMk_left).symm
      rw [e]
      exact (Measure.measurable_map Γ hΓ).comp Measurable.map_prodMk_left
    have hfm' : Measurable (view pA).sample.field := hfield.measurable.comp hA.measurable
    have hem : Measurable (view pA).sample.extra :=
      hΓ.comp ((hfield.measurable.comp hA.measurable).prodMk
        ((measurable_fst.comp measurable_snd).comp hA.measurable))
    have hQf : Q.map (view pA).sample.field = ν := (hfield.comp hA).map_eq
    refine ⟨K, ⟨hfm'.aemeasurable, hem.aemeasurable, hKm.aemeasurable,
      Eventually.of_forall fun T =>
        (Measure.isProbabilityMeasure_map_iff (hΓ.comp measurable_prodMk_left).aemeasurable).2 inferInstance,
      fun S B hS hB' => ?_⟩, Eventually.of_forall fun T => ?_⟩
    · have hg : MeasurePreserving (fun s : Fld U ×
          ((ℕ → unitInterval) × (unitInterval × unitInterval)) => (s.1, s.2.1)) ρ
          (ν.prod lam1) := (MeasurePreserving.id ν).prod measurePreserving_fst
      have hE : MeasurableSet {p : Fld U × (ℕ → unitInterval) | p.1 ∈ S ∧ Γ p ∈ B} :=
        (measurable_fst hS).inter (hΓ hB')
      have h1 : Q {ω | (view pA).sample.field ω ∈ S ∧ (view pA).sample.extra ω ∈ B} =
          (ν.prod lam1) {p | p.1 ∈ S ∧ Γ p ∈ B} :=
        (hg.comp hA).measure_preimage hE.nullMeasurableSet
      have h2 : ∫⁻ ω in (view pA).sample.field ⁻¹' S, K ((view pA).sample.field ω) B ∂Q =
          ∫⁻ T in S, K T B ∂ν := by
        rw [← hQf, setLIntegral_map hS (f := fun T => K T B)
          ((Measure.measurable_coe hB').comp hKm) hfm']
      rw [h1, h2, Measure.prod_apply hE, ← lintegral_indicator hS]
      refine lintegral_congr fun T => ?_
      by_cases hT : T ∈ S
      · rw [indicator_of_mem hT]
        change _ = lam1.map (fun u => Γ (T, u)) B
        refine Eq.trans ?_ (Measure.map_apply (f := fun u => Γ (T, u))
          (hΓ.comp measurable_prodMk_left) hB').symm
        congr 1
        ext u
        simp [hT]
      · rw [indicator_of_notMem hT]
        have e : Prod.mk T ⁻¹' {p : Fld U × (ℕ → unitInterval) | p.1 ∈ S ∧ Γ p ∈ B} = ∅ := by
          ext u
          simp [hT]
        rw [e, measure_empty]
    · have hm1 : ∀ i, Measurable (fun u : unitInterval => γw i (T, u)) := fun i =>
        (hγw i).comp measurable_prodMk_left
      haveI : ∀ i, IsProbabilityMeasure
          ((volume : Measure unitInterval).map (fun u => γw i (T, u))) := fun i =>
        (Measure.isProbabilityMeasure_map_iff (hm1 i).aemeasurable).2 inferInstance
      have e : K T = Measure.infinitePi
          (fun i => (volume : Measure unitInterval).map (fun u => γw i (T, u))) :=
        Measure.infinitePi_map_pi (fun _ : ℕ => (volume : Measure unitInterval)) hm1
      rw [e]
      exact iIndepFun_infinitePi (X := fun _ (y : Ray) => y) fun _ => measurable_id
  have hpair : Pair351 Q m θ z w (view pA) (view pB) := by
    refine ⟨hr, hwr, hwi, hlawview Q pA hA, hlawview Q pB hB, hind, ?_, ?_, ?_⟩
    · have hem : Measurable (view id).sample.extra :=
        measurable_pi_iff.2 fun i => (hγw i).comp (hcoord i).measurable
      have h1 : ∀ pj : _ → Fld U × ((ℕ → unitInterval) × (unitInterval × unitInterval)),
          MeasurePreserving pj Q ρ → Q.map (view pj).sample.extra = ρ.map (view id).sample.extra := by
        intro pj hpj
        rw [← hpj.map_eq, Measure.map_map hem hpj.measurable]
        rfl
      rw [h1 pA hA, h1 pB hB]
    · filter_upwards [hobs Q pA hA, hobs Q pB hB, hAF, hBF] with q h1 h2 h3 h4
      rw [h1, h2]
      exact h3.trans h4.symm
    · filter_upwards [hA.quasiMeasurePreserving.ae hextra0,
        hB.quasiMeasurePreserving.ae hextra0, hAF, hBF] with q h1 h2 h3 h4
      refine h1.trans (Eq.trans ?_ h2.symm)
      exact congrArg f (h3.trans h4.symm)
  have heq : ∀ᵐ q ∂Q, q.1.2.1 = q.1.2.2 := hc Q w (view pA) (view pB) hpair
  have heq0 : ∀ᵐ p ∂Q0, p.2.1 = p.2.2 := by
    have hf1 : MeasurePreserving (Prod.fst : _ × ((ℕ → unitInterval) ×
        (unitInterval × unitInterval)) → (ℕ → OpenPath) × (Fld U × Fld U)) Q Q0 :=
      measurePreserving_fst
    rw [← hf1.map_eq]
    exact (ae_map_iff hf1.measurable.aemeasurable (measurableSet_eq_fun
      (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd))).2 heq
  have hdirac : ∀ᵐ d ∂μd, ∃ y, κ d = Measure.dirac y := by
    have h1 := (Measure.ae_compProd_iff (measurableSet_eq_fun
      (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd))).1 heq0
    filter_upwards [h1] with d hd'
    rw [Kernel.prod_apply] at hd'
    exact N21_1Pair.exists_dirac_of_independent_equal hd'
  obtain ⟨e, he⟩ := exists_measurableEmbedding_real (Fld U)
  let g : (ℕ → OpenPath) → Fld U := fun d => he.invFun (∫ T, e T ∂κ d)
  have hgm : Measurable g := he.measurable_invFun.comp
    (he.measurable.stronglyMeasurable.integral_kernel (κ := κ)).measurable
  have hg1 : ∀ᵐ d ∂μd, κ d = Measure.dirac (g d) := by
    filter_upwards [hdirac] with d ⟨y, hy⟩
    have : g d = y := by
      change he.invFun (∫ T, e T ∂κ d) = y
      rw [hy, integral_dirac]
      exact he.leftInverse_invFun y
    rw [this, hy]
  have hg2 : ∀ᵐ p ∂μd ⊗ₘ κ, p.2 = g p.1 := by
    refine (Measure.ae_compProd_iff (measurableSet_eq_fun measurable_snd
      (hgm.comp measurable_fst))).2 ?_
    filter_upwards [hg1] with d hd'
    rw [hd']
    exact (ae_dirac_iff (measurableSet_eq_fun measurable_id measurable_const)).2 rfl
  have hg3 : ∀ᵐ T ∂ν, g (F T) = T := by
    rw [hjoint] at hg2
    have h1 := ae_of_ae_map (hFm.prodMk measurable_id).aemeasurable hg2
    filter_upwards [h1] with T hT
    exact hT.symm
  -- back to the given sample
  have hPF : ∀ᵐ x ∂P, geometries U z (γ x) = F (h x) := by
    have h1 : ∀ i, ∀ᵐ x ∂P, Ray.geometry U (z i) (γ x i) = Fz i (h x) := by
      intro i
      have h2 := (hray i).2.2
      dsimp only [Background.proper] at h2
      exact htz i P h (fun x => γ x i) (Eq.mp (if_neg hU) h2)
    filter_upwards [ae_all_iff.2 h1] with x hx
    exact funext hx
  refine ⟨(hFm.comp_aemeasurable hhν.1).congr (hPF.mono fun x hx => hx.symm), g, hgm, ?_⟩
  have h1 : ∀ᵐ x ∂P, g (F (h x)) = h x := by
    have h2 : ∀ᵐ T ∂P.map h, g (F T) = T := by rw [hhν.2]; exact hg3
    exact ae_of_ae_map hhν.1 h2
  filter_upwards [h1, hPF] with x h2 h3
  rw [h3]
  exact h2

end IGBlueprint.Lib.N35_1
