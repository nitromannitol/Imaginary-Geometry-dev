import IGBlueprint.S24Order
import IGBlueprint.S21Entrance
import IGBlueprint.S21Entrance

/-! # Nodes 24.4 and 24.5 with their inputs 21.2 and 21.3 proved

The library's proofs of 24.4 and 24.5 call the frozen statements 21.2 and 21.3. The theorems between those
calls and the two nodes are repeated here word for word, with the sealed versions in their place. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N24_5.Closed

open IGBlueprint

theorem isEntrance {p : Seed} (hp : p.good) : IsEntrance p (entrance p) :=
  Classical.epsilon_spec (IGBlueprint.n21_2 p hp).2

theorem isProb_entrance {p : Seed} (hp : p.good) : IsProbabilityMeasure (entrance p) :=
  (isEntrance hp).2.1.1

theorem map_fst_entrance {p : Seed} (hp : p.good) : (entrance p).map Prod.fst = p.rayLaw :=
  (isEntrance hp).1.1

theorem map_snd_entrance {p : Seed} (hp : p.good) : (entrance p).map Prod.snd = wpField p.r :=
  (isEntrance hp).1.2

theorem exists_F {p : Seed} (hp : p.good) :
    ∃ F : ℕ → (ℝ → ℂ × ℂ) → (ℝ → ℂ × ℝ × ℂ), ∀ᵐ e ∂p.rayLaw, Pr F e := by
  have hrec := (IGBlueprint.n21_3 p hp (entrance p) (isEntrance hp).2.1).2.2
  choose _ F _ hF using fun n : ℕ => hrec n
  refine ⟨F, ?_⟩
  have hL := (planeLaw_rayLaw hp).2.1
  have hT := (n20_1 p.q p.ρ p.μ hp.1 hp.2).2
  have hFn : ∀ᵐ e ∂p.rayLaw, ∀ n : ℕ, F n (e.unmarked n) = e.past n := ae_all_iff.2 hF
  filter_upwards [hL, hT, hFn] with e he ht hf
  exact ⟨he.1, he.2.1, he.2.2, tendsto_cobounded_of_pt ht, hf⟩

theorem main (p : Seed) (hp : p.good) (hS : ShrinkProp) (hP : PathProp)
    {lt : WPField p.r → PlaneRay → PlaneRay → Prop}
    (hlt : MeasurableSet {z : WPField p.r × PlaneRay × PlaneRay | lt z.1 z.2.1 z.2.2})
    {Q : WPField p.r → Measure PlaneRay} (hQ : Given (entrance p) Prod.snd Prod.fst Q)
    (hcl : ∀ᵐ h ∂wpField p.r,
      (∀ᵐ x ∂(Q h).prod (Q h),
        ¬ (lt h x.1 x.2 ∧ lt h x.2 x.1) ∧
        (¬ lt h x.1 x.2 → ¬ lt h x.2 x.1 → STail x.1.path x.2.path) ∧
        (lt h x.1 x.2 ↔ lt (dField p h) (dRay x.1) (dRay x.2))) ∧
      (∀ᵐ x ∂(Q h).prod ((Q h).prod (Q h)),
        lt h x.1 x.2.1 → lt h x.2.1 x.2.2 → lt h x.1 x.2.2))
    (hmix : HasLawOn (entrance p) (fun x : PlanePair p => (dRay x.1, dField p x.2))
        (entrance p) ∧
      ∀ A B : Set (PlanePair p), MeasurableSet A → MeasurableSet B →
        Tendsto (fun n : ℕ => (entrance p).real
            (A ∩ ((fun x : PlanePair p => (dRay x.1, dField p x.2))^[n]) ⁻¹' B))
          atTop (𝓝 ((entrance p).real A * (entrance p).real B))) :
    PlaneGraph p ∧ Recovers (entrance p) Prod.snd Prod.fst := by
  haveI := isProb_entrance hp
  set J := entrance p with hJ
  have hr := N21_2.seed_r_pos hp
  have hD : Measurable (dField p) := measurable_inChart_scale hr two_ne_zero _
  have hρ : Measurable dRay := measurable_viewedAt _
  set E : WPField p.r → WPField p.r :=
    fun k => k.inChart ⊤ (fun z => (2 : ℂ)⁻¹ * z) (fun _ => -(-p.b * Real.log 2)) with hEdef
  have hE : Measurable E := measurable_inChart_scale hr (inv_ne_zero two_ne_zero) _
  have hED : ∀ h, E (dField p h) = h := fun h => inChart_scale_inv hr two_ne_zero _ h
  have hsnd := map_snd_entrance hp
  rw [← hsnd] at hcl
  -- steps 1-5: a common tail
  have htail := ae_rel_of_inverse hρ hD hE (.of_forall hED) hmix.1 hmix.2 hQ hlt
    (hcl.mono fun h hh => hh.1) (hcl.mono fun h hh => hh.2) (R := fun x y => STail x.path y.path)
  -- the measurable set of good rays
  obtain ⟨F, hF⟩ := exists_F hp
  obtain ⟨Sg, hSm, hSsub, hSnull⟩ : ∃ Sg : Set PlaneRay, MeasurableSet Sg ∧
      Sg ⊆ {e | Pr F e} ∧ p.rayLaw Sgᶜ = 0 := by
    refine ⟨(toMeasurable p.rayLaw {e | ¬ Pr F e})ᶜ, (measurableSet_toMeasurable _ _).compl,
      ?_, ?_⟩
    · intro e he
      by_contra hc
      exact he (subset_toMeasurable _ _ hc)
    · rw [compl_compl, measure_toMeasurable]
      exact ae_iff.1 hF
  have hJS : ∀ᵐ z ∂J, z.1 ∈ Sg := by
    have h1 : ∀ᵐ e ∂J.map Prod.fst, e ∈ Sg := by
      rw [map_fst_entrance hp]
      exact measure_eq_zero_iff_ae_notMem.1 hSnull |>.mono fun e he => by simpa using he
    exact ae_of_ae_map measurable_fst.aemeasurable h1
  -- the Markov version
  obtain ⟨κ, hκ, hκQ, hlaw⟩ := N1_1.map_pair_eq_compProd hQ
  haveI : IsProbabilityMeasure (J.map Prod.snd) :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance
  have hTm : Measurable fun z : PlanePair p => (dRay z.1, dField p z.2) :=
    (hρ.comp measurable_fst).prodMk (hD.comp measurable_snd)
  have hμD : (J.map Prod.snd).map (dField p) = J.map Prod.snd := by
    rw [Measure.map_map hD measurable_snd]
    have e : dField p ∘ Prod.snd =
        Prod.snd ∘ (fun z : PlanePair p => (dRay z.1, dField p z.2)) := rfl
    rw [e, ← Measure.map_map measurable_snd hTm, hmix.1.2]
  have hshift : ∀ C : Set PlaneRay, MeasurableSet C →
      ∀ᵐ h ∂J.map Prod.snd, κ (dField p h) C = κ h (dRay ⁻¹' C) := fun C hC =>
    kernel_shift_set hρ hD hE hmix.1.2 (.of_forall hED) hlaw hC
  -- the kernel charges only good rays
  have hκS : ∀ᵐ h ∂J.map Prod.snd, κ h Sgᶜ = 0 := by
    have hsw : Measurable fun ω : PlanePair p => (ω.2, ω.1) :=
      measurable_snd.prodMk measurable_fst
    have h0 : ∫⁻ h, κ h Sgᶜ ∂(J.map Prod.snd) = 0 := by
      have := Measure.compProd_apply_prod (μ := J.map Prod.snd) (κ := κ) MeasurableSet.univ
        hSm.compl
      rw [Measure.restrict_univ, ← hlaw, Measure.map_apply hsw (MeasurableSet.univ.prod
        hSm.compl)] at this
      rw [← this]
      have e : (fun ω : PlanePair p => (ω.2, ω.1)) ⁻¹' (univ ×ˢ Sgᶜ) = Prod.fst ⁻¹' Sgᶜ := by
        ext ω; simp
      rw [e, ← Measure.map_apply measurable_fst hSm.compl, map_fst_entrance hp, hSnull]
    exact (lintegral_eq_zero_iff (κ.measurable_coe hSm.compl)).1 h0
  have hgood : ∀ᵐ h ∂J.map Prod.snd, ∀ᵐ x ∂(κ h).prod (κ h), x.1 ∈ Sg ∧ x.2 ∈ Sg := by
    filter_upwards [hκS] with h hh
    have h1 : ∀ᵐ y ∂κ h, y ∈ Sg :=
      (measure_eq_zero_iff_ae_notMem.1 hh).mono fun y hy => by simpa using hy
    exact (ae_fst_of h1).and (ae_snd_of h1)
  have htailκ : ∀ᵐ h ∂J.map Prod.snd, ∀ᵐ x ∂(κ h).prod (κ h), STail x.1.path x.2.path := by
    filter_upwards [htail, hκQ] with h hh hq
    rw [hq]
    exact hh
  have heq := ae_eq_of_tail hp hS hP hSm hSsub hμD hshift hgood htailκ
  have heqQ : ∀ᵐ h ∂J.map Prod.snd, ∀ᵐ x ∂(Q h).prod (Q h), x.1 = x.2 := by
    filter_upwards [heq, hκQ] with h hh hq
    rw [← hq]
    exact hh
  have hrec := recovers_of_ae_eq hQ heqQ (hJS.mono fun z hz => good_of_pr (hSsub hz))
  refine ⟨?_, hrec⟩
  obtain ⟨hm, f, hf, hfe⟩ := hrec
  refine ⟨hm, pathM ∘ f, measurable_pathM.comp hf, ?_⟩
  filter_upwards [hfe, hJS] with z hz hzS
  simp only [Function.comp_apply, hz]
  exact (path_eq_pathM (regSet_of_pr (hSsub hzS))).symm

theorem stationary {p : Seed} (hp : p.good) (d : ℝ) :
    MeasurePreserving (N24_4.rescale p d) (entrance p) (entrance p) :=
  N24_4.stationary_of_unique hp (isEntrance hp)
    (fun K hK hc => (IGBlueprint.n21_3 p hp K hK).2.1 (Or.inr hc)) d

theorem n24_4 (p : Seed) (hp : p.good) :
    Mixing (entrance p) (dyadicJoint p) := by
  have he : Lib.N24_4.rescale p (Real.log 2) = dyadicJoint p := by
    funext x
    simp only [Lib.N24_4.rescale, Real.exp_log (by norm_num : (0 : ℝ) < 2), Complex.ofReal_ofNat]
    rfl
  rw [← he]
  exact Lib.N24_4.pair_mix hp (isEntrance hp) (Real.log_pos one_lt_two)
    (stationary hp _)

theorem n24_5 (p : Seed) (hp : p.good) (lt : TailOrder p) (hlt : Ranks p lt) :
    PlaneGraph p ∧ Recovers (entrance p) Prod.snd Prod.fst := by
  obtain ⟨hm, Q, hQ, hcl⟩ := hlt
  exact main p hp shrinkProp pathProp hm hQ hcl (n24_4 p hp)

end IGBlueprint.Lib.N24_5.Closed
