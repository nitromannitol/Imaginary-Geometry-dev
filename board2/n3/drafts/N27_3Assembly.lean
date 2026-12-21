import IGBlueprint.Arrivals
import IGBlueprint.Capacity
import IGBlueprint.Lib.N27_3ShortHelpers
import IGBlueprint.Lib.N27_3PairRule
import IGBlueprint.Lib.N25_1Assembly
import IGBlueprint.Lib.N23_1ExitTransfer
import IGBlueprint.Lib.N29_1V

/-!
# Node 27.3 — Assembly (`N27_3Assembly`)

Strict standard-only end-to-end assembly module for Node 27.3 (`IGBlueprint.n27_3`),
taking the exact frozen statements of its open ancestors (`n22_1`, `n24_1`, `n25_1`,
`n27_1`, `n27_4`) as explicit `Prop` hypotheses:

1. `N24_1Hyp`, `N25_1Hyp`, `N27_1Hyp`, `N27_4Hyp`: exact frozen ancestor propositions.
2. `ae_rayLogRegular_of_raySample`: derives `RayLogRegular (around b.U z) (γ x)` a.s.
   for any `RaySample b (.flow k 0 0) P z θ h γ` (`hk : flowing k`), in both the plane
   (`b.U = ⊤`) and proper domains (`b.U ≠ ⊤`), using `N23_1ExitTransfer.ae_ordinary_stopped_entrance`,
   `N29_1.ae_continuous_tipLog`, `N29_1.ae_logProps`, and `h22 : N25_1.N22_1Hyp`.
3. `n27_3_of_pairRule`: combines `ae_rayLogRegular_of_raySample`, `N27_3ShortHelpers.shortHelpers_of_hyps`,
   and `PairFreshRule k` into the exact frozen statement of `IGBlueprint.n27_3`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3

open IGBlueprint IGBlueprint.Lib

/-- Exact frozen proposition of `IGBlueprint.n24_1`. -/
abbrev N24_1Hyp : Prop :=
  (∀ p : Seed, p.good → PlaneWindows p) ∧
  ∀ (q b C : ℝ) (o : Opening), 0 < q → o.valid →
    o.graph q b C (diskK q b C o.a) ∧
    ∀ J, DiskSurvival q b C o.a J → o.graph q b C J

/-- Exact frozen proposition of `IGBlueprint.n25_1`. -/
abbrev N25_1Hyp : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (b : Background) (k : ℝ) (P : Measure Ω) (n l : ℕ)
    (z : Fin n → ℂ) (θ : Fin n → ℝ) (h : Ω → Fld b.U)
    (γ : Ω → Fin n → Ray) (s : Ω → Schedule n l),
    OrdinaryFamily b k P z θ h γ → Schedule.adapted b.U z P γ s .all →
    ∀ d : Disclosure, SurveyKernel b P h z γ s d

/-- Exact frozen proposition of `IGBlueprint.n27_1` at parameter `k`. -/
abbrev N27_1Hyp (k : ℝ) : Prop :=
  (∀ (e : Side) (J : Set ℝ), IsOpen J → 0 ∈ J → WallTrial k e J) ∧
  ShrinkingTrials k

/-- Exact frozen proposition of `IGBlueprint.n27_4` at parameter `k`. -/
abbrev N27_4Hyp (k : ℝ) : Prop :=
  ∀ (e : Side) (g : GatePair), g.ordered k e →
    g.sideGraph k e ∧
    ∀ K : ℕ → Set ℂ, (∀ i, IsClosed (K i)) →
      ∀ᵐ h ∂g.steps.law, (g.first k h).gateOrder (g.second k h) k e (g.height k) K

/-! ## Section 1: Pathwise `RayLogRegular` for every ordinary `RaySample` -/

private theorem tipLog_addIndex (e : PlaneRay) (j : ℤ) (t : ℝ) :
    (e.addIndex j).tipLog t = e.tipLog t + (j : ℂ) * (fullTurn : ℂ) * Complex.I := by
  unfold PlaneRay.tipLog PlaneRay.addIndex
  have hcis : cis (-(e.U t + (j : ℝ) * fullTurn)) = cis (-e.U t) := by
    have hadd : cis (-e.U t + -((j : ℝ) * fullTurn)) = cis (-e.U t) * cis (-((j : ℝ) * fullTurn)) := by
      unfold cis; rw [Complex.ofReal_add, add_mul, Complex.exp_add]
    rw [neg_add, hadd]
    have h1 : cis (-((j : ℝ) * fullTurn)) = 1 := by
      unfold fullTurn
      have : -((j : ℝ) * (2 * π)) = ((-j : ℤ) : ℝ) * (2 * π) := by push_cast; ring
      rw [this]; exact N21_2.cis_int (-j)
    rw [h1, mul_one]
  have hinv : (PlaneRay.mk (fun s => e.U s + (j : ℝ) * fullTurn) e.X e.η).inv t = e.inv t := by
    rfl
  rw [hcis, hinv]
  push_cast; ring

private theorem geometricTo_exitRay_addIndex {e : PlaneRay} {T : ℝ}
    (hgeo : e.geometricTo T) (j : ℤ) (V : Window) (hTe : e.exitTime V ≤ T) :
    ((e.addIndex j).exitRay V).geometricTo (e.exitTime V) := by
  have h1 : (e.absolute (e.exitTime V)).geometricTo (e.exitTime V) :=
    N30_1PastGeometry.geometricTo_absolute hgeo hTe
  have hU_eq : ((e.addIndex j).exitRay V).U = fun s => (e.absolute (e.exitTime V)).U s + (j : ℝ) * fullTurn := by
    funext s; simp [PlaneRay.exitRay, PlaneRay.addIndex, PlaneRay.absolute, PlaneRay.exitTime]
  have hX_eq : ((e.addIndex j).exitRay V).X = (e.absolute (e.exitTime V)).X := by
    funext s; simp [PlaneRay.exitRay, PlaneRay.addIndex, PlaneRay.absolute, PlaneRay.exitTime]
  have hη_eq : ((e.addIndex j).exitRay V).η = (e.absolute (e.exitTime V)).η := by
    funext s; simp [PlaneRay.exitRay, PlaneRay.addIndex, PlaneRay.absolute, PlaneRay.exitTime]
  have hinw_eq : ∀ s, ((e.addIndex j).exitRay V).inward s = (e.absolute (e.exitTime V)).inward s := fun s => by
    unfold PlaneRay.inward PlaneRay.w
    have hw : fracTurn (((e.addIndex j).exitRay V).U s) = fracTurn ((e.absolute (e.exitTime V)).U s) := by
      rw [hU_eq]; unfold fracTurn
      have : Complex.exp (((((e.absolute (e.exitTime V)).U s + (j : ℝ) * fullTurn) : ℝ) : ℂ) * Complex.I) =
          Complex.exp (((e.absolute (e.exitTime V)).U s : ℂ) * Complex.I) := by
        rw [Complex.ofReal_add, add_mul, Complex.exp_add]
        have hc : Complex.exp (((j : ℝ) * fullTurn : ℂ) * Complex.I) = 1 := by
          unfold fullTurn; simpa [cis] using N21_2.cis_int j
        rw [hc, mul_one]
      rw [this]
    have hdiff : ∀ t : ℝ≥0, ((e.addIndex j).exitRay V).U (s + t) - ((e.addIndex j).exitRay V).U s =
        (e.absolute (e.exitTime V)).U (s + t) - (e.absolute (e.exitTime V)).U s := fun t => by
      rw [hU_eq]; ring
    simp [hw, hdiff, hX_eq]
  refine ⟨hη_eq ▸ h1.1, ?_, hη_eq ▸ h1.2.2.1, fun s hs => ?_⟩
  · rw [hU_eq]; exact h1.2.1.add continuousOn_const
  · have hstep := h1.2.2.2 s hs
    have hinv_eq : ((e.addIndex j).exitRay V).inv s = (e.absolute (e.exitTime V)).inv s := by
      unfold PlaneRay.inv PlaneRay.trace; rw [hη_eq]
    have hcis_w : cis (((e.addIndex j).exitRay V).w s) = cis ((e.absolute (e.exitTime V)).w s) := by
      unfold PlaneRay.w; rw [hU_eq]; unfold fracTurn
      have : Complex.exp (((((e.absolute (e.exitTime V)).U s + (j : ℝ) * fullTurn) : ℝ) : ℂ) * Complex.I) =
          Complex.exp (((e.absolute (e.exitTime V)).U s : ℂ) * Complex.I) := by
        rw [Complex.ofReal_add, add_mul, Complex.exp_add]
        have hc : Complex.exp (((j : ℝ) * fullTurn : ℂ) * Complex.I) = 1 := by
          unfold fullTurn; simpa [cis] using N21_2.cis_int j
        rw [hc, mul_one]
      rw [this]
    refine ⟨hX_eq ▸ hstep.1, ?_, by rw [hinw_eq s]; exact hstep.2.2.1, fun t ht => ?_⟩
    · refine ⟨by unfold PlaneRay.trace; rw [hη_eq, hinv_eq]; exact hstep.2.1.1, ?_⟩
      change ((e.addIndex j).exitRay V).inv s (pt (cis (((e.addIndex j).exitRay V).w s))) = _
      rw [hinv_eq, hcis_w, hη_eq]; exact hstep.2.1.2
    · unfold PlaneRay.step
      rw [hinw_eq s, hinv_eq, hη_eq]
      have hinv_st : ((e.addIndex j).exitRay V).inv (s + t) = (e.absolute (e.exitTime V)).inv (s + t) := by
        unfold PlaneRay.inv PlaneRay.trace; rw [hη_eq]
      rw [hinv_st]; exact hstep.2.2.2 t ht

private theorem tipLog_absolute_eq {e : PlaneRay} {T t : ℝ} (ht : t ≤ T) :
    (e.absolute T).tipLog t = e.tipLog t := by
  unfold PlaneRay.tipLog PlaneRay.absolute
  have hmin : min T t = t := min_eq_right ht
  have hinv : (PlaneRay.mk (fun s => e.U (min T s)) (fun s => e.X (min T s))
      (fun s => e.η (min T s))).inv t = e.inv t := by
    unfold PlaneRay.inv
    have htr : (PlaneRay.mk (fun s => e.U (min T s)) (fun s => e.X (min T s))
        (fun s => e.η (min T s))).trace t = e.trace t := by
      unfold PlaneRay.trace
      congr 1; ext w; simp only [mem_image, mem_Iic]
      constructor
      · rintro ⟨s, hs, rfl⟩; exact ⟨s, hs, by rw [min_eq_right (hs.trans ht)]⟩
      · rintro ⟨s, hs, rfl⟩; exact ⟨s, hs, by rw [min_eq_right (hs.trans ht)]⟩
    simp [htr]
  simp only [hmin, hinv]

private theorem rayLogRegular_of_planeRay {e : PlaneRay} {j : ℤ}
    (hcan : e.canonical) (hlog : N29_1.LogProps e) (htip : Continuous e.tipLog)
    (hord : ∀ m : ℕ, (e.exitRay (exhauster ⊤ m)).simpleLiftTo ((e.exitRay (exhauster ⊤ m)).exitTime (exhauster ⊤ m)) ∧
      ∀ t ≤ (e.exitRay (exhauster ⊤ m)).exitTime (exhauster ⊤ m), (e.exitRay (exhauster ⊤ m)).η t ≠ 0)
    (hExh : Exhausts ⊤ (exhauster ⊤)) :
    RayLogRegular ⊤ ((e.addIndex j).sequence) := by
  have hadm : e.admissible := ⟨hcan.1, fun T => ⟨(hcan.2 T).1, (hcan.2 T).2.1⟩⟩
  have hgen : e.generated := fun T => (hcan.2 T).1
  have hcont_e : e ∈ N20_0.planeCont := N21_3.admissible_cont hadm
  have hcont_j : e.addIndex j ∈ N20_0.planeCont :=
    ⟨⟨hcont_e.1.1.add continuous_const, hcont_e.1.2⟩, hcont_e.2⟩
  have hlim_j : Tendsto (e.addIndex j).η atBot (𝓝 0) := (hgen 0).1
  have hhit : ∀ m : ℕ, ∃ t, (e.addIndex j).η t ∉ points (exhauster ⊤ m) := fun m =>
    N22_1.generated_has_exit hgen (hExh.1 m).1.1 ((hExh.1 m).1.2.2.1.isBounded.subset subset_closure)
  have hTm_eq : ∀ m, ((e.addIndex j).exitRay (exhauster ⊤ m)).exitTime (exhauster ⊤ m) =
      e.exitTime (exhauster ⊤ m) := fun m => by
    obtain ⟨hTm, _⟩ := N22_1.exitRay_stopped_of_hit (hExh.1 m).1.1 hcont_j.1.2 hlim_j (hhit m)
    exact hTm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Consistency
    intro m
    obtain ⟨hTm, hst⟩ := N22_1.exitRay_stopped_of_hit (hExh.1 m).1.1 hcont_j.1.2 hlim_j (hhit m)
    obtain ⟨hTm1, hst1⟩ := N22_1.exitRay_stopped_of_hit (hExh.1 (m + 1)).1.1 hcont_j.1.2 hlim_j (hhit (m + 1))
    refine ⟨hst, ?_⟩
    set e₀ := e.addIndex j
    set tm := e₀.exitTime (exhauster ⊤ m)
    set tm1 := e₀.exitTime (exhauster ⊤ (m + 1))
    have hsub_m : points (exhauster ⊤ m) ⊆ points (exhauster ⊤ (m + 1)) :=
      subset_closure.trans (hExh.1 m).2.2
    have hhit_m : e₀.η tm ∉ points (exhauster ⊤ m) := by
      have := hst.1; rw [hTm] at this; simpa [PlaneRay.exitRay, PlaneRay.absolute] using this
    have hprev_m : ∀ u < tm, e₀.η u ∈ points (exhauster ⊤ m) := fun u hu => by
      have := hst.2.1 u (by rwa [hTm])
      simpa [PlaneRay.exitRay, PlaneRay.absolute, min_eq_right hu.le] using this
    have hhit_m1 : e₀.η tm1 ∉ points (exhauster ⊤ (m + 1)) := by
      have := hst1.1; rw [hTm1] at this; simpa [PlaneRay.exitRay, PlaneRay.absolute] using this
    have htm_le : tm ≤ tm1 := by
      by_contra hlt; push_neg at hlt; exact hhit_m1 (hsub_m (hprev_m tm1 hlt))
    have hT_abs : (e₀.exitRay (exhauster ⊤ (m + 1))).exitTime (exhauster ⊤ m) = tm :=
      N22_1.exitTime_absolute_of_first htm_le hhit_m hprev_m
    change (e₀.exitRay (exhauster ⊤ (m + 1))).absolute
        ((e₀.exitRay (exhauster ⊤ (m + 1))).exitTime (exhauster ⊤ m)) = e₀.absolute tm
    rw [hT_abs]
    change (e₀.absolute tm1).absolute tm = e₀.absolute tm
    rw [N22_1.absolute_absolute, min_eq_right htm_le]
  · -- Continuity and `Tendsto η atBot (𝓝 0)`
    intro m
    refine ⟨⟨⟨hcont_j.1.1.comp (continuous_const.min continuous_id),
      hcont_j.1.2.comp (continuous_const.min continuous_id)⟩,
      hcont_j.2.comp (continuous_const.min continuous_id)⟩, ?_⟩
    exact hlim_j.comp (Filter.tendsto_atBot.2 fun a =>
      Filter.eventually_atBot.2 ⟨min _ a, fun t ht => min_le_of_right_le (ht.trans (min_le_right _ _))⟩)
  · -- `geometricTo`
    intro m
    have hT := hTm_eq m
    change ((e.addIndex j).exitRay (exhauster ⊤ m)).geometricTo
      (((e.addIndex j).exitRay (exhauster ⊤ m)).exitTime (exhauster ⊤ m))
    rw [hT]
    have hgeo := (hcan.2 (e.exitTime (exhauster ⊤ m))).1
    exact geometricTo_exitRay_addIndex hgeo j (exhauster ⊤ m) le_rfl
  · -- `simpleLiftTo`
    intro m
    have hT := hTm_eq m
    change ((e.addIndex j).exitRay (exhauster ⊤ m)).simpleLiftTo
      (((e.addIndex j).exitRay (exhauster ⊤ m)).exitTime (exhauster ⊤ m))
    have hT0 : (e.exitRay (exhauster ⊤ m)).exitTime (exhauster ⊤ m) = e.exitTime (exhauster ⊤ m) := by
      obtain ⟨h1, _⟩ := N22_1.exitRay_stopped_of_hit (hExh.1 m).1.1 hcont_e.1.2 (hgen 0).1
        (N22_1.generated_has_exit hgen (hExh.1 m).1.1 ((hExh.1 m).1.2.2.1.isBounded.subset subset_closure))
      exact h1
    obtain ⟨l, hlc, hli, hlexp⟩ := (hord m).1
    rw [hT0] at hlc hli hlexp
    refine ⟨l, hT ▸ hlc, hT ▸ hli, fun t ht => ?_⟩
    rw [hT] at ht
    exact hlexp t ht
  · -- Nonzero tip up to `endTime`
    intro m t ht
    have hT := hTm_eq m
    have hT0 : (e.exitRay (exhauster ⊤ m)).exitTime (exhauster ⊤ m) = e.exitTime (exhauster ⊤ m) := by
      obtain ⟨h1, _⟩ := N22_1.exitRay_stopped_of_hit (hExh.1 m).1.1 hcont_e.1.2 (hgen 0).1
        (N22_1.generated_has_exit hgen (hExh.1 m).1.1 ((hExh.1 m).1.2.2.1.isBounded.subset subset_closure))
      exact h1
    change ((e.addIndex j).exitRay (exhauster ⊤ m)).η t ≠ 0
    have ht' : t ≤ e.exitTime (exhauster ⊤ m) := hT ▸ ht
    exact (hord m).2 t (hT0.symm ▸ ht')
  · -- Continuous `tipLog` on `Iic (endTime m)`
    intro m
    have hT := hTm_eq m
    change ContinuousOn (((e.addIndex j).exitRay (exhauster ⊤ m)).tipLog)
      (Iic (((e.addIndex j).exitRay (exhauster ⊤ m)).exitTime (exhauster ⊤ m)))
    rw [hT]
    have hcont_jtip : Continuous (e.addIndex j).tipLog := by
      have heq : (e.addIndex j).tipLog = fun t => e.tipLog t + (j : ℂ) * (fullTurn : ℂ) * Complex.I :=
        funext (tipLog_addIndex e j)
      rw [heq]; exact htip.add continuous_const
    refine hcont_jtip.continuousOn.congr fun t ht => ?_
    exact tipLog_absolute_eq ht

/-- **Pathwise `RayLogRegular` for every ordinary ray sample** (both plane and proper domains),
using `N23_1ExitTransfer.ae_ordinary_stopped_entrance`, `N29_1.ae_continuous_tipLog`, and
`h22 : N25_1.N22_1Hyp`. -/
theorem ae_rayLogRegular_of_raySample {Ω : Type} [MeasurableSpace Ω]
    {b : Background} {k : ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {z : ℂ} {θ : ℝ} {h : Ω → Fld b.U} {γ : Ω → Ray}
    (hk : flowing k) (hfits : b.fits (.flow k 0 0))
    (hSam : RaySample b (.flow k 0 0) P z θ h γ)
    (h22 : N25_1.N22_1Hyp) :
    Exhausts (around b.U z) (exhauster (around b.U z)) ∧
    ∀ᵐ x ∂P, RayLogRegular (around b.U z) (γ x) := by
  let p : Seed := .flow k 0 0
  have hp : p.good := ⟨hk.1, by simp [p, Seed.flow]; linarith [hk.2]⟩
  have hpq : p.q < 4 := hk.2
  by_cases htop : b.U = ⊤
  · have har : around b.U z = ⊤ := by simp [around, htop]
    have hExh : Exhausts ⊤ (exhauster ⊤) :=
      Classical.epsilon_spec (N22_1.exists_exhausts (U := ⊤) (by simp) isConnected_univ)
    rw [har]
    refine ⟨hExh, ?_⟩
    simp only [RaySample, htop, ↓reduceIte] at hSam
    obtain ⟨_, _, e, heLaw, hseq⟩ := hSam
    have hEnt_can : ∀ᵐ q ∂entrance p, q.1.canonical := (N24_5.isEntrance hp).2.2.1
    have hEnt_ray : (entrance p).map Prod.fst = p.rayLaw := (N24_5.isEntrance hp).1
    have hray_all : ∀ᵐ e₀ ∂p.rayLaw, N29_1.LogProps e₀ ∧ Continuous e₀.tipLog ∧
        ∀ m : ℕ, (e₀.exitRay (exhauster ⊤ m)).simpleLiftTo ((e₀.exitRay (exhauster ⊤ m)).exitTime (exhauster ⊤ m)) ∧
          ∀ t ≤ (e₀.exitRay (exhauster ⊤ m)).exitTime (exhauster ⊤ m), (e₀.exitRay (exhauster ⊤ m)).η t ≠ 0 := by
      have hord_m : ∀ m : ℕ, ∀ᵐ e₀ ∂p.rayLaw,
          (e₀.exitRay (exhauster ⊤ m)).simpleLiftTo ((e₀.exitRay (exhauster ⊤ m)).exitTime (exhauster ⊤ m)) ∧
          ∀ t ≤ (e₀.exitRay (exhauster ⊤ m)).exitTime (exhauster ⊤ m), (e₀.exitRay (exhauster ⊤ m)).η t ≠ 0 := fun m => by
        filter_upwards [N23_1.ae_ordinary_stopped_entrance hp hpq (hExh.1 m).1] with e₀ he₀
        exact ⟨he₀.2.1, fun t ht => (he₀.2.2 t ht).1⟩
      filter_upwards [N29_1.ae_logProps hp hpq, N29_1.ae_continuous_tipLog hp hpq, ae_all_iff.2 hord_m]
        with e₀ h1 h2 h3
      exact ⟨h1, h2, h3⟩
    have hEnt_reg : ∀ᵐ q ∂entrance p, q.1.canonical ∧ N29_1.LogProps q.1 ∧ Continuous q.1.tipLog ∧
        ∀ m : ℕ, (q.1.exitRay (exhauster ⊤ m)).simpleLiftTo ((q.1.exitRay (exhauster ⊤ m)).exitTime (exhauster ⊤ m)) ∧
          ∀ t ≤ (q.1.exitRay (exhauster ⊤ m)).exitTime (exhauster ⊤ m), (q.1.exitRay (exhauster ⊤ m)).η t ≠ 0 := by
      have hfst : ∀ᵐ q ∂entrance p, N29_1.LogProps q.1 ∧ Continuous q.1.tipLog ∧
          ∀ m : ℕ, (q.1.exitRay (exhauster ⊤ m)).simpleLiftTo ((q.1.exitRay (exhauster ⊤ m)).exitTime (exhauster ⊤ m)) ∧
            ∀ t ≤ (q.1.exitRay (exhauster ⊤ m)).exitTime (exhauster ⊤ m), (q.1.exitRay (exhauster ⊤ m)).η t ≠ 0 :=
        ae_of_ae_map measurable_fst.aemeasurable (hEnt_ray.symm ▸ hray_all)
      filter_upwards [hEnt_can, hfst] with q h1 h2; exact ⟨h1, h2⟩
    filter_upwards [ae_of_ae_map heLaw.1 (heLaw.2.symm ▸ hEnt_reg), hseq] with x hx ⟨j, _, hγx⟩
    rw [hγx]
    exact rayLogRegular_of_planeRay hx.1 hx.2.1 hx.2.2.1 hx.2.2.2 hExh
  · -- Proper domain `b.U ≠ ⊤`: transfer along `maximal → exitJoint ≪ (p.rayLaw).map exitRay` at each level `m`!
    have hprop := N25_1.properData_around hfits.1 hfits.2.1 htop hSam.1 (θ * p.σ)
    have h22_inst := h22 p (around b.U z) (fun w => b.m (w + z) + θ * p.σ) hp hprop
    have hExh : Exhausts (around b.U z) (exhauster (around b.U z)) :=
      Classical.epsilon_spec h22_inst.2.1
    refine ⟨hExh, ?_⟩
    simp only [RaySample, htop, ↓reduceIte] at hSam
    obtain ⟨_, hγm, hMaxLaw⟩ := hSam
    have hMax : Maximal p (around b.U z) (fun w => b.m (w + z) + θ * p.σ)
        (exhauster (around b.U z)) (maximal p (around b.U z) (fun w => b.m (w + z) + θ * p.σ)) :=
      Classical.epsilon_spec (h22_inst.2.2.1 (exhauster (around b.U z)) hExh).exists
    -- Consistency holds a.s. directly from `Maximal`!
    have hcons : ∀ᵐ x ∂P, Ray.consistent (exhauster (around b.U z)) (γ x) :=
      ae_of_ae_map hMaxLaw.1 (hMaxLaw.2.symm ▸ hMax.2.1)
    -- At each level `m`, `(γ · m, moveField ...)` has law `exitJoint`, whose `PlaneRay` marginal is `≪ p.rayLaw.map (·.exitRay V_m)`!
    have hlevel : ∀ m : ℕ, ∀ᵐ x ∂P,
        (γ x m ∈ N20_0.planeCont ∧ Tendsto (γ x m).η atBot (𝓝 0)) ∧
        (γ x m).geometricTo (Ray.endTime (around b.U z) (γ x) m) ∧
        (γ x m).simpleLiftTo (Ray.endTime (around b.U z) (γ x) m) ∧
        (∀ t ≤ Ray.endTime (around b.U z) (γ x) m, (γ x m).η t ≠ 0) ∧
        ContinuousOn (γ x m).tipLog (Iic (Ray.endTime (around b.U z) (γ x) m)) := fun m => by
      set Vm := exhauster (around b.U z) m
      have hVm : exitWindow Vm (around b.U z) := (hExh.1 m).1
      have hmarg : (maximal p (around b.U z) (fun w => b.m (w + z) + θ * p.σ)).map
          (fun q : Ray × Fld (around b.U z) => (q.1 m, q.2)) =
          exitJoint p (fun w => b.m (w + z) + θ * p.σ) Vm (around b.U z) :=
        hMax.2.2 m
      have hPres : ExitPrescription p (fun w => b.m (w + z) + θ * p.σ) Vm
          (exitJoint p (fun w => b.m (w + z) + θ * p.σ) Vm (around b.U z)) :=
        Classical.epsilon_spec (h22_inst.1 Vm hVm).1.exists
      have hAC : (exitJoint p (fun w => b.m (w + z) + θ * p.σ) Vm (around b.U z)).map Prod.fst ≪
          p.rayLaw.map (fun e => e.exitRay Vm) := hPres.1.1
      have hray_m : ∀ᵐ e₀ ∂p.rayLaw,
          let r := e₀.exitRay Vm
          (r ∈ N20_0.planeCont ∧ Tendsto r.η atBot (𝓝 0)) ∧
          r.geometricTo (r.exitTime Vm) ∧
          r.simpleLiftTo (r.exitTime Vm) ∧
          (∀ t ≤ r.exitTime Vm, r.η t ≠ 0) ∧
          ContinuousOn r.tipLog (Iic (r.exitTime Vm)) := by
        filter_upwards [(N24_5.planeLaw_rayLaw hp).2.1, N29_1.ae_continuous_tipLog hp hpq,
          N23_1.ae_ordinary_stopped_entrance hp hpq hVm] with e₀ he₀ htip hord
        have hgen : e₀.generated := he₀.1
        have hcont_e : e₀ ∈ N20_0.planeCont := N21_3.admissible_cont ⟨he₀.2.1, fun T => ⟨he₀.1 T, he₀.2.2 T⟩⟩
        have hlim_e : Tendsto e₀.η atBot (𝓝 0) := (hgen 0).1
        have hhit_e : ∃ t, e₀.η t ∉ points Vm :=
          N22_1.generated_has_exit hgen hVm.1 (hVm.2.2.1.isBounded.subset subset_closure)
        obtain ⟨hTm, _⟩ := N22_1.exitRay_stopped_of_hit hVm.1 hcont_e.1.2 hlim_e hhit_e
        refine ⟨⟨⟨⟨hcont_e.1.1.comp (continuous_const.min continuous_id),
            hcont_e.1.2.comp (continuous_const.min continuous_id)⟩,
            hcont_e.2.comp (continuous_const.min continuous_id)⟩,
          hlim_e.comp (Filter.tendsto_atBot.2 fun a =>
            Filter.eventually_atBot.2 ⟨min _ a, fun t ht => min_le_of_right_le (ht.trans (min_le_right _ _))⟩)⟩,
          ?_, hord.2.1, fun t ht => (hord.2.2 t ht).1, ?_⟩
        · rw [hTm]; exact geometricTo_exitRay_addIndex (he₀.1 (e₀.exitTime Vm)) 0 Vm le_rfl
        · rw [hTm]; exact htip.continuousOn.congr fun t ht => tipLog_absolute_eq ht
      -- Transfer along `hAC` via `N22_1.aemeasurable_exitRay`:
      have hAC_ae : ∀ᵐ r ∂((exitJoint p (fun w => b.m (w + z) + θ * p.σ) Vm (around b.U z)).map Prod.fst),
          (r ∈ N20_0.planeCont ∧ Tendsto r.η atBot (𝓝 0)) ∧
          r.geometricTo (r.exitTime Vm) ∧
          r.simpleLiftTo (r.exitTime Vm) ∧
          (∀ t ≤ r.exitTime Vm, r.η t ≠ 0) ∧
          ContinuousOn r.tipLog (Iic (r.exitTime Vm)) :=
        hAC.ae_le (ae_map_of_ae (N22_1.aemeasurable_exitRay Vm ((N24_5.planeLaw_rayLaw hp).2.1.mono fun _ h =>
          N21_3.admissible_cont ⟨h.2.1, fun T => ⟨h.1 T, h.2.2 T⟩⟩)) hray_m)
      have hP_map : P.map (fun x => γ x m) =
          (exitJoint p (fun w => b.m (w + z) + θ * p.σ) Vm (around b.U z)).map Prod.fst := by
        rw [← hmarg, ← hMaxLaw.2, AEMeasurable.map_map_of_aemeasurable
          (measurable_fst.comp ((measurable_pi_apply m).prodMap measurable_id)).aemeasurable hMaxLaw.1]
        rfl
      exact ae_of_ae_map ((measurable_pi_apply m).comp_aemeasurable hγm) (hP_map.symm ▸ hAC_ae)
    filter_upwards [hcons, ae_all_iff.2 hlevel] with x hco hlv
    exact ⟨hco, fun m => (hlv m).1, fun m => (hlv m).2.1, fun m => (hlv m).2.2.1,
      fun m => (hlv m).2.2.2.1, fun m => (hlv m).2.2.2.2⟩

/-! ## Section 2: End-to-end conditional assembly of Node 27.3 -/

/-- **Full Node 27.3 assembly from `PairFreshRule k`, `n27_1`, and `n22_1`**:
Produces the exact definitionally-equal frozen conclusion of `IGBlueprint.n27_3`
(`ShortHelpers k ∧ PairFreshRule k`), 100% strictly standard-only and acyclic below `S27Arrival`! -/
theorem n27_3_of_pairRule (k : ℝ) (hk : flowing k)
    (h22 : N25_1.N22_1Hyp)
    (h27_1 : N27_1Hyp k)
    (hpair : PairFreshRule k) :
    (∀ {Ω : Type} [MeasurableSpace Ω] (b : Background) (P : Measure Ω)
      (z : ℕ → ℂ) (θ : ℝ) (h : Ω → Fld b.U) (γ : Ω → ℕ → Ray),
      OrdinaryFamily b k P z (fun _ => θ) h γ → denseList b.U (fun i : ℕ => z (i+1)) →
      ∀ᵐ x ∂P, let a := fun i => Passage.ray b.U (z i) (γ x i) k θ;
        ∀ r u v, r < u → u < v → (r < v ∧ Icc r v ⊆ (a 0).I ∧ ∀ s ∈ Icc r v, (a 0).fresh s) →
          ∀ O ∈ 𝓝 ((a 0).pos r), ∃ i : ℕ, i ≠ 0 ∧
            ∃ s ∈ Ioo r u, ∃ t ∈ (a i).I, ∃ w ∈ (a i).I, t < w ∧ (a i).earlier t ⊆ O ∧
              (a 0).agreesOn (a i) k s v t w ∧ (t < w ∧ Icc t w ⊆ (a i).I ∧ ∀ s' ∈ Icc t w, (a i).fresh s') ∧
              Disjoint ((a i).pos '' ((a i).I ∩ Iio t)) ((a 0).earlier v)) ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (b : Background) (P : Measure Ω)
      (z : Fin 2 → ℂ) (θ : Fin 2 → ℝ) (h : Ω → Fld b.U) (γ : Ω → Fin 2 → Ray),
      OrdinaryFamily b k P z θ h γ →
      ∀ᵐ x ∂P, let a := fun i => Passage.ray b.U (z i) (γ x i) k (θ i);
        (∀ T s t, (a 0).firstAt (a 1) T s t → (a 0).rule (a 1) k s t) ∧
        ∀ s t, (a 0).freshAt (a 1) s t → (a 0).matchedIn (a 1) k s t →
          (a 0).matchedOut (a 1) k s t := by
  refine ⟨?_, hpair⟩
  intro Ω _ b P z θ h γ hfam hdense
  haveI : IsProbabilityMeasure P := hfam.2.2.1
  have hall : ∀ i : ℕ, Exhausts (around b.U (z i)) (exhauster (around b.U (z i))) ∧
      ∀ᵐ x ∂P, RayLogRegular (around b.U (z i)) (γ x i) := fun i =>
    ae_rayLogRegular_of_raySample hk hfam.2.1 (hfam.2.2.2.2.1 i) h22
  exact shortHelpers_of_hyps hfam hdense h27_1.2 hpair (fun i => (hall i).1) (ae_all_iff.2 fun i => (hall i).2)

end IGBlueprint.Lib.N27_3
