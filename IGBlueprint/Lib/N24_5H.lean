import IGBlueprint.Lib.N24_5G
import IGBlueprint.Lib.N24_5Scale
import IGBlueprint.S20
import IGBlueprint.S21Entrance
import IGBlueprint.S22Data

/-!
# Node 24.5: assembly

Steps 1-5 (`ae_rel_of_inverse`) give a common tail for two conditionally independent rays. Step 6
(IG.tex 10233-10241): the law `W` of a field and two such rays is invariant under the dyadic shift
(`pair_invariant_iter`); along the shift the distance of the paths of two rays with a common tail
tends to `0` (`ShrinkProp`), so it vanishes a.s. (`ae_zero_of_invariant`). Equal paths give equal
`U, η` (`PathProp`) and, through node 21.3, equal marks `X`. Step 7 is `recovers_of_ae_eq`.
The two geometric inputs `ShrinkProp` and `PathProp` are deterministic statements on rays.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N24_5

open IGBlueprint

/-! ### The dyadic maps and the two geometric inputs -/

/-- The body of `Curve.sameTail`. -/
def STail (c d : Curve) : Prop :=
  ∃ s ∈ Ioo (0 : ℝ) 1, ∃ t ∈ Ioo (0 : ℝ) 1, c.part s 1 = d.part t 1

/-- The body of `dyadicRay`. -/
def dRay (e : PlaneRay) : PlaneRay := e.viewedAt (Real.log 2)

/-- The body of `dyadicField`. -/
def dField (p : Seed) (h : WPField p.r) : WPField p.r :=
  h.inChart ⊤ (fun z => 2*z) (fun _ => -p.b * Real.log 2)

/-- Along the dyadic shift, the paths of two rays with a common tail come together. -/
def ShrinkProp : Prop :=
  ∀ e e' : PlaneRay, e.generated → e'.generated →
    Tendsto e.η atTop (Bornology.cobounded ℂ) → Tendsto e'.η atTop (Bornology.cobounded ℂ) →
    STail e.path e'.path →
    Tendsto (fun j : ℕ => Curve.fd (dRay^[j] e).path (dRay^[j] e').path) atTop (𝓝 0)

/-- The path of a normalized generated transient ray determines its driver and its trace. -/
def PathProp : Prop :=
  ∀ e e' : PlaneRay, e.generated → e'.generated →
    Tendsto e.η atTop (Bornology.cobounded ℂ) → Tendsto e'.η atTop (Bornology.cobounded ℂ) →
    e.normalized → e'.normalized → e.path = e'.path → e.U = e'.U ∧ e.η = e'.η

/-! ### Facts on the entrance law -/

theorem isEntrance {p : Seed} (hp : p.good) : IsEntrance p (entrance p) :=
  Classical.epsilon_spec (n21_2 p hp).2

theorem isProb_entrance {p : Seed} (hp : p.good) : IsProbabilityMeasure (entrance p) :=
  (isEntrance hp).2.1.1

theorem map_fst_entrance {p : Seed} (hp : p.good) : (entrance p).map Prod.fst = p.rayLaw :=
  (isEntrance hp).1.1

theorem map_snd_entrance {p : Seed} (hp : p.good) : (entrance p).map Prod.snd = wpField p.r :=
  (isEntrance hp).1.2

theorem planeLaw_rayLaw {p : Seed} (hp : p.good) : PlaneLaw p.q p.ρ p.μ p.rayLaw :=
  Classical.epsilon_spec (n20_0 p.q p.ρ p.μ hp.1 hp.2).2.2.2.2.1.exists

theorem tendsto_cobounded_of_pt {f : ℝ → ℂ} (h : Tendsto (pt ∘ f) atTop (𝓝 pole)) :
    Tendsto f atTop (Bornology.cobounded ℂ) := by
  rw [Metric.cobounded_eq_cocompact, ← coclosedCompact_eq_cocompact,
    ← OnePoint.comap_coe_nhds_infty]
  exact tendsto_comap_iff.2 h

/-- The almost sure properties of the ray used in step 6. -/
def Pr (F : ℕ → (ℝ → ℂ × ℂ) → (ℝ → ℂ × ℝ × ℂ)) (e : PlaneRay) : Prop :=
  e.generated ∧ Continuous e.X ∧ e.normalized ∧ Tendsto e.η atTop (Bornology.cobounded ℂ) ∧
    ∀ n : ℕ, F n (e.unmarked n) = e.past n

theorem exists_F {p : Seed} (hp : p.good) :
    ∃ F : ℕ → (ℝ → ℂ × ℂ) → (ℝ → ℂ × ℝ × ℂ), ∀ᵐ e ∂p.rayLaw, Pr F e := by
  have hrec := (n21_3 p hp (entrance p) (isEntrance hp).2.1).2.2
  choose _ F _ hF using fun n : ℕ => hrec n
  refine ⟨F, ?_⟩
  have hL := (planeLaw_rayLaw hp).2.1
  have hT := (n20_1 p.q p.ρ p.μ hp.1 hp.2).2
  have hFn : ∀ᵐ e ∂p.rayLaw, ∀ n : ℕ, F n (e.unmarked n) = e.past n := ae_all_iff.2 hF
  filter_upwards [hL, hT, hFn] with e he ht hf
  exact ⟨he.1, he.2.1, he.2.2, tendsto_cobounded_of_pt ht, hf⟩

theorem continuous_U_of_generated {e : PlaneRay} (hg : e.generated) : Continuous e.U := by
  rw [continuous_iff_continuousAt]
  intro x
  exact ((hg (x+1)).2.1).continuousAt (Iic_mem_nhds (by linarith))

theorem continuous_η_of_generated {e : PlaneRay} (hg : e.generated) : Continuous e.η := by
  rw [continuous_iff_continuousAt]
  intro x
  exact ((hg (x+1)).2.2.1).continuousAt (Iic_mem_nhds (by linarith))

theorem good_of_pr {F : ℕ → (ℝ → ℂ × ℂ) → (ℝ → ℂ × ℝ × ℂ)} {e : PlaneRay} (h : Pr F e) :
    e ∈ Good :=
  ⟨continuous_U_of_generated h.1, continuous_η_of_generated h.1, h.2.1⟩

theorem regSet_of_pr {F : ℕ → (ℝ → ℂ × ℂ) → (ℝ → ℂ × ℝ × ℂ)} {e : PlaneRay} (h : Pr F e) :
    e ∈ RegSet :=
  mem_regSet h.1 h.2.2.2.1

/-- Two rays with the properties `Pr` and equal `U, η` are equal (the mark through 21.3). -/
theorem eq_of_pr {F : ℕ → (ℝ → ℂ × ℂ) → (ℝ → ℂ × ℝ × ℂ)} {e e' : PlaneRay} (h : Pr F e)
    (h' : Pr F e') (hU : e.U = e'.U) (hη : e.η = e'.η) : e = e' := by
  have hX : e.X = e'.X := by
    funext s
    obtain ⟨n, hn⟩ := exists_nat_ge s
    have hu : e.unmarked n = e'.unmarked n := by
      funext u
      simp only [PlaneRay.unmarked, hU, hη]
    have hp : e.past n = e'.past n := by rw [← h.2.2.2.2 n, ← h'.2.2.2.2 n, hu]
    have := congrFun hp s
    simp only [PlaneRay.past, min_eq_left hn, Prod.mk.injEq] at this
    exact this.2.1
  cases e
  cases e'
  simp only at hU hη hX
  rw [hU, hη, hX]

/-! ### The iterates of the pair shift -/

theorem pairShift_iter {Hf S : Type} (D : Hf → Hf) (ρ : S → S) (j : ℕ) (w : Hf × (S × S)) :
    (pairShift D ρ)^[j] w = (D^[j] w.1, (ρ^[j] w.2.1, ρ^[j] w.2.2)) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply',
      Function.iterate_succ_apply', Function.iterate_succ_apply']
    rfl

theorem dRay_iter_generated {e : PlaneRay} (hg : e.generated) (j : ℕ) : (dRay^[j] e).generated := by
  induction j with
  | zero => exact hg
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact N24_5Scale.viewedAt_generated (t₀ := Real.log 2) (hg := ih)

theorem dRay_iter_transient {e : PlaneRay} (ht : Tendsto e.η atTop (Bornology.cobounded ℂ))
    (j : ℕ) : Tendsto (dRay^[j] e).η atTop (Bornology.cobounded ℂ) := by
  induction j with
  | zero => exact ht
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact N24_5Scale.transient_viewedAt ih _

/-! ### Step 6 -/

/-- The bounded distance of the measurable paths. -/
def gap {r : ℝ} (w : WPField r × (PlaneRay × PlaneRay)) : ℝ≥0∞ :=
  ENNReal.ofReal (min 1 (dist (pathM w.2.1) (pathM w.2.2)))

theorem measurable_gap (r : ℝ) : Measurable (gap (r := r)) := by
  unfold gap
  exact ENNReal.measurable_ofReal.comp (measurable_const.min
    ((measurable_pathM.comp (measurable_fst.comp measurable_snd)).dist
      (measurable_pathM.comp (measurable_snd.comp measurable_snd))))

theorem gap_le_one {r : ℝ} (w : WPField r × (PlaneRay × PlaneRay)) : gap w ≤ 1 := by
  unfold gap
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (min_le_left _ _)

theorem eq_of_gap {r : ℝ} {w : WPField r × (PlaneRay × PlaneRay)} (h : gap w = 0) :
    pathM w.2.1 = pathM w.2.2 := by
  unfold gap at h
  rw [ENNReal.ofReal_eq_zero] at h
  have h0 : dist (pathM w.2.1) (pathM w.2.2) ≤ 0 := by
    rcases min_le_iff.1 (le_of_eq_of_le rfl h) with h1 | h1
    · norm_num at h1
    · exact h1
  exact dist_le_zero.1 h0

/-- **Step 6 of 24.5.** -/
theorem ae_eq_of_tail {p : Seed} (hp : p.good) (hS : ShrinkProp) (hP : PathProp)
    {F : ℕ → (ℝ → ℂ × ℂ) → (ℝ → ℂ × ℝ × ℂ)} {Sg : Set PlaneRay} (hSm : MeasurableSet Sg)
    (hSsub : Sg ⊆ {e | Pr F e})
    {μ : Measure (WPField p.r)} [IsProbabilityMeasure μ] {κ : Kernel (WPField p.r) PlaneRay}
    [IsMarkovKernel κ]
    (hμD : μ.map (dField p) = μ)
    (hshift : ∀ C : Set PlaneRay, MeasurableSet C →
      ∀ᵐ h ∂μ, κ (dField p h) C = κ h (dRay ⁻¹' C))
    (hgood : ∀ᵐ h ∂μ, ∀ᵐ x ∂(κ h).prod (κ h), x.1 ∈ Sg ∧ x.2 ∈ Sg)
    (htail : ∀ᵐ h ∂μ, ∀ᵐ x ∂(κ h).prod (κ h), STail x.1.path x.2.path) :
    ∀ᵐ h ∂μ, ∀ᵐ x ∂(κ h).prod (κ h), x.1 = x.2 := by
  have hD : Measurable (dField p) :=
    measurable_inChart_scale (N21_2.seed_r_pos hp) two_ne_zero _
  have hρ : Measurable dRay := measurable_viewedAt _
  have hΦ := measurable_pairShift hD hρ
  have hW := pair_invariant_iter hD hρ hμD hshift
  set Φ := pairShift (dField p) dRay with hΦdef
  -- the limit along the shift
  have hlim : ∀ᵐ w ∂μ ⊗ₘ (κ ×ₖ κ), Tendsto (fun j : ℕ => gap (Φ^[j] w)) atTop (𝓝 0) := by
    refine Measure.ae_compProd_of_ae_ae (measurableSet_tendsto _ fun j =>
      (measurable_gap p.r).comp (hΦ.iterate j)) ?_
    filter_upwards [hgood, htail] with h hg ht
    rw [Kernel.prod_apply]
    filter_upwards [hg, ht] with x hx hxt
    have h1 := hSsub hx.1
    have h2 := hSsub hx.2
    have hlim := hS x.1 x.2 h1.1 h2.1 h1.2.2.2.1 h2.2.2.2.1 hxt
    have e : ∀ j : ℕ, gap (Φ^[j] (h, x)) =
        ENNReal.ofReal (min 1 (Curve.fd (dRay^[j] x.1).path (dRay^[j] x.2).path)) := by
      intro j
      rw [hΦdef, pairShift_iter]
      unfold gap
      simp only
      rw [← path_eq_pathM (mem_regSet (dRay_iter_generated h1.1 j)
          (dRay_iter_transient h1.2.2.2.1 j)),
        ← path_eq_pathM (mem_regSet (dRay_iter_generated h2.1 j)
          (dRay_iter_transient h2.2.2.2.1 j))]
      rfl
    simp only [e]
    have hm : Tendsto (fun j : ℕ => min 1 (Curve.fd (dRay^[j] x.1).path (dRay^[j] x.2).path))
        atTop (𝓝 (min 1 0)) := tendsto_const_nhds.min hlim
    rw [min_eq_right zero_le_one] at hm
    have := (ENNReal.tendsto_ofReal hm)
    rwa [ENNReal.ofReal_zero] at this
  have hzero := ae_zero_of_invariant hΦ hW (measurable_gap p.r) gap_le_one hlim
  have hz := Measure.ae_ae_of_ae_compProd hzero
  filter_upwards [hz, hgood] with h hzh hgh
  rw [Kernel.prod_apply] at hzh
  filter_upwards [hzh, hgh] with x hx hxg
  have h1 := hSsub hxg.1
  have h2 := hSsub hxg.2
  have hpath : x.1.path = x.2.path := by
    rw [path_eq_pathM (regSet_of_pr h1), path_eq_pathM (regSet_of_pr h2)]
    exact eq_of_gap (w := (h, x)) hx
  obtain ⟨hU, hη⟩ := hP x.1 x.2 h1.1 h2.1 h1.2.2.2.1 h2.2.2.2.1 h1.2.2.1 h2.2.2.1 hpath
  exact eq_of_pr h1 h2 hU hη

/-! ### The node -/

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

end IGBlueprint.Lib.N24_5
