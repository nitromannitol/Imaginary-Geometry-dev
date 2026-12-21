import IGBlueprint.Lib.N4_1SlabCompact
import IGBlueprint.Lib.N4_1SlabForce
import IGBlueprint.Lib.N4_1SlabProtectedReads
import QuantumZipper.Proofs.ItoLite.OptionalStopping
import IGBlueprint.Lib.N4_1SlabLaw
import Mathlib.Probability.Process.Adapted
import Mathlib.Topology.Order.Compact
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import IGBlueprint.Lib.N4_1JointHolomorphic

/-! Uniform bounds on the regular chart observations and the remote
drift control all quantitative hypotheses of the stochastic slab
theorem. Singular shared forces are controlled by total variation. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal
namespace IGBlueprint.Lib.N4_1.SharedSlab
variable {ι : Type} [Fintype ι] {T : ℝ≥0} (p : SharedSlab ι T)

theorem variation_of_control {q M : ℝ} (hq : 0 < q) (b : ι → ℝ)
    {R : ℝ → ℝ} (hR : ContinuousOn R (Icc 0 (T : ℝ)))
    (hside : ∀ i, p.sided i)
    (hRb : ∀ u ∈ Icc 0 (T : ℝ), |R u| ≤ M)
    (hCb : ∀ u ∈ Icc 0 (T : ℝ), |p.correction q b R u| ≤ M) :
    (∫ u in (0 : ℝ)..T, 2+|p.drift q b R u|) ≤
      (2+M / Real.sqrt q+M)*(T : ℝ) + (∑ i, |-b i/2| *(p.right-p.left))/Real.sqrt q := by
  let f := fun u => ∑ i, b i/(p.w u-p.v u i)
  have hf : IntervalIntegrable f volume 0 T := by
    simpa only [f,Pi.zero_apply,add_zero] using p.original_integrable b
      (R := fun _ => 0) (intervalIntegrable_const : IntervalIntegrable (fun _ => (0 : ℝ)) volume 0 T)
  have hRi := hR.intervalIntegrable_of_Icc (μ := volume) T.coe_nonneg
  have hCi := (p.correction_cont q b hR).intervalIntegrable_of_Icc (μ := volume) T.coe_nonneg
  have hD : IntervalIntegrable (p.drift q b R) volume 0 T := ((hf.add hRi).div_const _).sub hCi
  let g := fun u => (2+M/Real.sqrt q+M)+|f u|/Real.sqrt q
  have hg : IntervalIntegrable g volume 0 T := intervalIntegrable_const.add (hf.abs.div_const _)
  have hle (u : ℝ) (hu : u ∈ Icc 0 (T : ℝ)) : 2+|p.drift q b R u| ≤ g u := by
    have hs : 0 < Real.sqrt q := Real.sqrt_pos.2 hq
    have h1 : |p.drift q b R u| ≤ |(f u+R u)/Real.sqrt q| + |p.correction q b R u| := abs_sub _ _
    have h2 : |(f u+R u)/Real.sqrt q| ≤ (|f u|+M)/Real.sqrt q := by
      rw [abs_div,abs_of_pos hs]
      exact div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add le_rfl (hRb u hu))) hs.le
    dsimp [g]
    linarith [h1,h2,hCb u hu,add_div (|f u|) M (Real.sqrt q)]
  have he := intervalIntegral.integral_mono_on T.coe_nonneg (intervalIntegrable_const.add hD.abs) hg hle
  have hI : (∫ u in (0 : ℝ)..T,g u) =
      (2+M/Real.sqrt q+M)*(T : ℝ)+(∫ u in (0 : ℝ)..T, |f u|)/Real.sqrt q := by
    rw [show g = fun u => (2+M/Real.sqrt q+M)+|f u|/Real.sqrt q from rfl,
      intervalIntegral.integral_add intervalIntegrable_const (hf.abs.div_const _),
      intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_div,sub_zero,mul_comm (T : ℝ)]
  rw [hI] at he
  exact he.trans (add_le_add le_rfl (div_le_div_of_nonneg_right (p.weighted_size b hside)
    (Real.sqrt_nonneg q)))

theorem exists_uniform_control_bounds {q M L D : ℝ} (hq : 0 < q) (hM : 1 ≤ M)
    (hL : 0 ≤ L) (hD : 0 ≤ D) (b : ι → ℝ) :
    ∃ K : ℝ, 1 ≤ K ∧ M+M*L ≤ K ∧
      ∀ (T : ℝ≥0) (p : SharedSlab ι T) (R : ℝ → ℝ),
        (T : ℝ) ≤ L → p.right-p.left ≤ D →
        ContinuousOn R (Icc 0 (T : ℝ)) → (∀ i, p.sided i) →
        (∀ u ∈ Icc 0 (T : ℝ), |p.w u/Real.sqrt q| ≤ M) →
        (∀ u ∈ Icc 0 (T : ℝ), ∀ v ∈ Icc 0 (T : ℝ), |p.sliceSpeed q u v| ≤ M) →
        (∀ u ∈ Icc 0 (T : ℝ), ∀ x ∈ Icc p.left p.right,
          |q * (deriv (deriv (deriv (p.f u))) (x : ℂ)).re / 2| ≤ M) →
        (∀ u ∈ Icc 0 (T : ℝ), 1/M ≤ p.a u^2 ∧ p.a u^2 ≤ M) →
        (∀ u ∈ Icc 0 (T : ℝ), |p.curvature q u| ≤ M) →
        (∀ t ≤ T, |p.innovation q b t| ≤ M) →
        p.s T ≤ M →
        (∀ u ∈ Icc 0 (T : ℝ), |R u| ≤ M) →
        (∀ u ∈ Icc 0 (T : ℝ), |p.correction q b R u| ≤ M) →
        p.Bounds q b R K M (1/M) := by
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  let A := (2+M/Real.sqrt q+M)*L
  let E := (∑ i, |-b i/2| *D)/Real.sqrt q
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  let K := 1+L+M+M*L+A+E
  have hK : 1 ≤ K := by dsimp [K]; linarith [mul_nonneg hM0 hL]
  have hMK : M ≤ K := by dsimp [K]; linarith [mul_nonneg hM0 hL]
  refine ⟨K,hK,by dsimp [K]; linarith,?_⟩
  intro T p R hT hwidth hR hside hw hv hthird hs hc hi hcap hRb hCb
  have hvar := p.variation_of_control hq b hR hside hRb hCb
  have hsum : (∑ i, |-b i/2| *(p.right-p.left))/Real.sqrt q ≤ E := by
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg q)
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left hwidth (abs_nonneg _)
  have hvar' := hvar.trans (add_le_add (mul_le_mul_of_nonneg_left hT (by positivity)) hsum)
  refine ⟨hT.trans (by dsimp [K]; linarith [mul_nonneg hM0 hL]),
    fun u hu => (hw u hu).trans hMK,fun u hu v hv' => (hv u hu v hv').trans hMK,hthird,
    hvar'.trans (by dsimp [K,A]; linarith [mul_nonneg hM0 hL]),
    fun u hu => ⟨(hs u hu).1,(hs u hu).2.trans hMK⟩,
    fun u hu => (hc u hu).trans hMK,fun t ht => (hi t ht).trans hMK,hcap.trans hMK⟩

end IGBlueprint.Lib.N4_1.SharedSlab


/-! The same compact chart and force system can be stopped earlier.
The restriction keeps the actual chart, force paths and clock. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal
namespace IGBlueprint.Lib.N4_1.SharedSlab

variable {ι : Type} {T : ℝ≥0} (p : SharedSlab ι T) {S : ℝ≥0}

def restrict (h : S ≤ T) : SharedSlab ι S where
  O := p.O
  left := p.left
  right := p.right
  s := p.s
  a := p.a
  f := p.f
  w := p.w
  W := p.W
  v := p.v
  V := p.V
  opened := p.opened
  convex := p.convex
  interior := p.interior
  driver := p.driver.mono_left (Icc_subset_Icc_right (NNReal.coe_le_coe.2 h))
  forces := fun i => (p.forces i).mono_left (Icc_subset_Icc_right (NNReal.coe_le_coe.2 h))
  clock := p.clock.mono (Icc_subset_Icc_right (NNReal.coe_le_coe.2 h))
  start := p.start
  speed := fun t ht => p.speed t ⟨ht.1,ht.2.trans_le (NNReal.coe_le_coe.2 h)⟩
  cont := p.cont.mono (Icc_subset_Icc_right (NNReal.coe_le_coe.2 h))
  hol := fun t ht => p.hol t ⟨ht.1,ht.2.trans (NNReal.coe_le_coe.2 h)⟩
  inj := fun t ht => p.inj t ⟨ht.1,ht.2.trans (NNReal.coe_le_coe.2 h)⟩
  first := p.first.mono (prod_mono (Icc_subset_Icc_right (NNReal.coe_le_coe.2 h)) subset_rfl)
  second := p.second.mono (prod_mono (Icc_subset_Icc_right (NNReal.coe_le_coe.2 h)) subset_rfl)
  slope := fun t ht => p.slope t ⟨ht.1,ht.2.trans (NNReal.coe_le_coe.2 h)⟩
  positive := fun t ht => p.positive t ⟨ht.1,ht.2.trans (NNReal.coe_le_coe.2 h)⟩
  mapped := fun t ht => p.mapped t ⟨ht.1,ht.2.trans (NNReal.coe_le_coe.2 h)⟩
  marks := fun t ht i => p.marks t ⟨ht.1,ht.2.trans (NNReal.coe_le_coe.2 h)⟩ i
  ac := fun i => (p.ac i).mono (by rw [uIcc_of_le S.coe_nonneg,uIcc_of_le T.coe_nonneg]; exact Icc_subset_Icc_right (NNReal.coe_le_coe.2 h))
  ode := fun i => (p.ode i).mono fun t ht hts => ht ⟨hts.1,hts.2.trans_le (NNReal.coe_le_coe.2 h)⟩
  flow := fun t ht => p.flow t ⟨ht.1,ht.2.trans (NNReal.coe_le_coe.2 h)⟩

section Random
variable [Fintype ι] {Ω : Type} {mΩ : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} {σ τ : Ω → ℝ≥0} {a : ∀ ω, SharedSlab ι (σ ω)}
    {R : Ω → ℝ → ℝ}

private theorem protected_restrict_read {E : Type} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {Y : ℝ → Ω → E} (hτ : IsStoppingTime 𝓕 fun ω => (τ ω : WithTop ℝ≥0))
    (hle : ∀ ω, τ ω ≤ σ ω)
    (hY : StronglyAdapted 𝓕 fun t ω => Y (cut (σ ω) t) ω) :
    ∀ t : ℝ≥0, Measurable[𝓕 t] ({ω | t ≤ τ ω}.indicator (Y t)) := by
  intro t
  have hG : MeasurableSet[𝓕 t] {ω | t ≤ τ ω} := by simpa only [WithTop.coe_le_coe] using hτ.measurableSet_ge t
  convert (hY t).measurable.indicator hG using 1
  funext ω
  by_cases hω : ω ∈ {ω | t ≤ τ ω}
  · rw [indicator_of_mem hω,indicator_of_mem hω]
    change Y t ω = Y (cut (σ ω) t) ω
    rw [cut_eq ((show t ≤ τ ω from hω).trans (hle ω))]
  · rw [indicator_of_notMem hω,indicator_of_notMem hω]

theorem Observed.restrict (h : Observed 𝓕 a R)
    (hτ : IsStoppingTime 𝓕 fun ω => (τ ω : WithTop ℝ≥0)) (hle : ∀ ω, τ ω ≤ σ ω)
    (hRc : ∀ ω, ContinuousOn (R ω) (Icc 0 (σ ω : ℝ))) :
    Observed 𝓕 (fun ω => (a ω).restrict (hle ω)) R := by
  apply Observed.of_protected_reads hτ
  · exact protected_restrict_read (Y := fun t ω => (a ω).w t) hτ hle h.w
  · intro i
    exact protected_restrict_read (Y := fun t ω => (a ω).v t i) hτ hle (h.v i)
  · exact protected_restrict_read (Y := fun t ω => (a ω).W ((a ω).s t)) hτ hle h.W
  · intro i
    exact protected_restrict_read (Y := fun t ω => (a ω).V ((a ω).s t) i) hτ hle (h.V i)
  · exact protected_restrict_read (Y := fun t ω => (a ω).a t) hτ hle h.slope
  · exact protected_restrict_read (Y := fun t ω => deriv (deriv ((a ω).f t)) ((a ω).w t)) hτ hle h.second
  · exact protected_restrict_read (Y := fun t ω => R ω t) hτ hle h.remote
  · intro ω
    exact (hRc ω).mono (Icc_subset_Icc_right (NNReal.coe_le_coe.2 (hle ω)))

end Random
end IGBlueprint.Lib.N4_1.SharedSlab


/-! A continuous adapted control process, constant after a finite
protected stop, admits increasing bounded threshold stops exhausting
the whole protected interval. Bounds hold at the stops themselves. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal
namespace IGBlueprint.Lib.N4_1

theorem exists_exhausting_threshold_stops {Ω : Type} {mΩ : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} {σ : Ω → ℝ≥0}
    (hσ : IsStoppingTime 𝓕 fun ω => (σ ω : WithTop ℝ≥0))
    {X : ℝ≥0 → Ω → ℝ} (hX : Adapted 𝓕 X) (hc : ∀ ω, Continuous (X · ω))
    (hconst : ∀ t ω, X t ω = X (min t (σ ω)) ω)
    {B : ℝ} (hB : ∀ ω, X 0 ω ≤ B) :
    ∃ τ : ℕ → Ω → ℝ≥0,
      (∀ n, IsStoppingTime 𝓕 fun ω => (τ n ω : WithTop ℝ≥0)) ∧
      Monotone τ ∧
      (∀ n ω, τ n ω ≤ σ ω ∧ τ n ω ≤ (n : ℝ≥0)+1) ∧
      (∀ n ω t, t ≤ τ n ω → X t ω ≤ B+(n : ℝ)+1) ∧
      ∀ ω, ∀ᶠ n in atTop, τ n ω = σ ω := by
  let N := fun n : ℕ => B+(n : ℝ)+1
  let L := fun n : ℕ => (n : ℝ≥0)+1
  let H := fun n => hittingBtwn X (Ici (N n)) 0 (L n)
  let τ := fun n ω => min (H n ω) (σ ω)
  have hH (n : ℕ) : IsStoppingTime 𝓕 fun ω => (H n ω : WithTop ℝ≥0) :=
    QuantumZipper.ItoLite.isStoppingTime_hittingBtwn_of_isClosed hX hc isClosed_Ici (L n)
  have hN : Monotone N := fun n m hnm => by
    dsimp [N]
    linarith [show (n : ℝ) ≤ m from Nat.cast_le.2 hnm]
  have hL : Monotone L := fun n m hnm => by dsimp [L]; gcongr
  refine ⟨τ,fun n => ?_,?_,fun n ω => ⟨min_le_right _ _,(min_le_left _ _).trans (hittingBtwn_le ω)⟩,?_,?_⟩
  · simpa only [τ,WithTop.coe_min] using (hH n).min hσ
  · intro n m hnm ω
    apply min_le_min_right
    exact (hittingBtwn_apply_mono_right X (Ici (N n)) 0 ω (hL hnm)).trans
      (hittingBtwn_apply_anti X 0 (L m) ω (Ici_subset_Ici.2 (hN hnm)))
  · intro n ω t ht
    by_contra! h
    obtain ⟨u,hu,he⟩ := intermediate_value_Ico (show (0:ℝ≥0) ≤ t from bot_le)
      (hc ω).continuousOn (show N n ∈ Ico (X 0 ω) (X t ω) from ⟨(hB ω).trans (by dsimp [N]; linarith [show (0:ℝ) ≤ n from Nat.cast_nonneg n]),h⟩)
    exact notMem_of_lt_hittingBtwn (hu.2.trans_le (ht.trans (min_le_left _ _))) hu.1 (show N n ≤ X u ω from he.ge)
  · intro ω
    obtain ⟨A,hA⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) (σ ω))).exists_bound_of_continuousOn (hc ω).continuousOn
    have hr (t : ℝ≥0) : X t ω ≤ A := by
      rw [hconst t ω]
      exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hA (min t (σ ω)) ⟨bot_le,min_le_right _ _⟩)
    obtain ⟨n,hn⟩ := exists_nat_gt (max (A-B) (σ ω : ℝ))
    filter_upwards [eventually_ge_atTop n] with m hm
    have hNm : A < N m := by
      dsimp [N]
      have h₁ := (le_max_left (A-B) (σ ω : ℝ)).trans_lt hn
      linarith [show (n : ℝ) ≤ m from Nat.cast_le.2 hm]
    have hLm : σ ω ≤ L m := by
      rw [← NNReal.coe_le_coe]
      change (σ ω : ℝ) ≤ (m : ℝ)+1
      have h₁ := (le_max_right (A-B) (σ ω : ℝ)).trans_lt hn
      linarith [show (n : ℝ) ≤ m from Nat.cast_le.2 hm]
    have hnone : ¬ ∃ j ∈ Icc (0 : ℝ≥0) (L m), X j ω ∈ Ici (N m) := fun ⟨j,_,hj⟩ =>
      (not_le_of_gt hNm) (hj.trans (hr j))
    have hH' : H m ω = L m := by simp only [H,hittingBtwn,if_neg hnone]
    rw [show τ m ω = min (H m ω) (σ ω) from rfl,hH',min_eq_right hLm]

end IGBlueprint.Lib.N4_1


/-! Increasing adapted threshold stops suffice for the quantitative
local comparison. Each stopped image evolution has Brownian driving
noise under an equivalent probability. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal
open InteractingSLE InteractingSLE.ZhanGT4
namespace IGBlueprint.Lib.N4_1.SharedSlab

variable {ι : Type} [Fintype ι] {T : ℝ≥0} (p : SharedSlab ι T)

structure ControlAt (q : ℝ) (b : ι → ℝ) (R : ℝ → ℝ) (β : ℝ≥0 → ℝ)
    (t : ℝ≥0) (M : ℝ) : Prop where
  driver : |p.w t / Real.sqrt q| ≤ M
  brownian : |β t| ≤ M
  velocity : ∀ x ∈ Icc p.left p.right,
    |(chartVelocity (p.f t) (p.w t) x).re / Real.sqrt q| ≤ M
  third : ∀ x ∈ Icc p.left p.right,
    |q * (deriv (deriv (deriv (p.f t))) (x : ℂ)).re / 2| ≤ M
  speed : p.a t^2 ≤ M
  invSpeed : (p.a t^2)⁻¹ ≤ M
  curvature : |p.curvature q t| ≤ M
  innovation : |p.innovation q b t| ≤ M
  capacity : p.s t ≤ M
  remote : |R t| ≤ M
  correction : |p.correction q b R t| ≤ M

variable {p}

theorem ControlAt.mono {q : ℝ} {b : ι → ℝ} {R : ℝ → ℝ} {β : ℝ≥0 → ℝ}
    {t : ℝ≥0} {M N : ℝ} (h : p.ControlAt q b R β t M) (hMN : M ≤ N) :
    p.ControlAt q b R β t N :=
  ⟨h.driver.trans hMN,h.brownian.trans hMN,fun x hx => (h.velocity x hx).trans hMN,
   fun x hx => (h.third x hx).trans hMN,h.speed.trans hMN,h.invSpeed.trans hMN,
   h.curvature.trans hMN,h.innovation.trans hMN,h.capacity.trans hMN,h.remote.trans hMN,h.correction.trans hMN⟩

section
variable {Ω : Type} {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {σ : Ω → ℝ≥0} {p : ∀ ω, SharedSlab ι (σ ω)} {R : Ω → ℝ → ℝ} {β : ℝ≥0 → Ω → ℝ}

set_option maxHeartbeats 500000 in
theorem local_system_exhaustion {q : ℝ} (hq : 0 < q) (b : ι → ℝ)
    (hβ : IsFilteredBrownianReal 𝓕 β P) (hβc : ∀ ω, Continuous (β · ω))
    (ha : Observed 𝓕 p R) (hR : ∀ ω, ContinuousOn (R ω) (Icc 0 (σ ω : ℝ)))
    {D : ℝ} (hD : 0 ≤ D) (hwidth : ∀ ω, (p ω).right-(p ω).left ≤ D)
    (hside : ∀ ω i, (p ω).sided i)
    (hw : ∀ᵐ ω ∂P, ∀ t ≤ σ ω, (p ω).w t = Real.sqrt q * β t ω +
      ∫ u in (0 : ℝ)..t, (∑ i, b i / ((p ω).w u - (p ω).v u i)) + R ω u)
    {X : ℝ≥0 → Ω → ℝ} (hX : Adapted 𝓕 X) (hXc : ∀ ω, Continuous (X · ω))
    (hXstop : ∀ t ω, X t ω = X (min t (σ ω)) ω)
    {B : ℝ} (hB : ∀ ω, X 0 ω ≤ B)
    (hctrl : ∀ ω t, t ≤ σ ω → (p ω).ControlAt q b (R ω) (β · ω) t (X t ω)) :
    ∃ τ : ℕ → Ω → ℝ≥0,
      (∀ n, IsStoppingTime 𝓕 fun ω => (τ n ω : WithTop ℝ≥0)) ∧ Monotone τ ∧
      (∀ n ω, τ n ω ≤ σ ω) ∧ (∀ ω, ∀ᶠ n in atTop, τ n ω = σ ω) ∧
      ∀ n, let J := fun ω (t : ℝ≥0) => (p ω).s (cut (τ n ω) t) + ((t : ℝ)-cut (τ n ω) t)
        ∃ Q : Measure Ω, MathFin.IsEquivProbMeasure P Q ∧
          ∃ (hτ : ∀ u, IsStoppingTime 𝓕 (invClock J u))
            (hmono : ∀ u v, u ≤ v → ∀ ω, invClock J u ω ≤ invClock J v ω)
            (B : ℝ≥0 → Ω → ℝ),
            IsFilteredBrownianReal (Zhan.Retarget.timeChangeFilt 𝓕 hτ hmono) B Q ∧
            (∀ ω, Continuous (B · ω)) ∧
            (∀ ω, ∀ u ∈ Icc 0 ((p ω).s (τ n ω)), (p ω).W u =
              (p ω).W 0 + Real.sqrt q * B u.toNNReal ω +
                ∫ v in (0 : ℝ)..u, ∑ i, b i / ((p ω).W v - (p ω).V v i)) ∧
            ∀ ω i, let s := (p ω).s (τ n ω)
                   let V := fun u => (p ω).V u i
                   let W := (p ω).W
                   IntervalIntegrable (fun u => 2/(V u-W u)) volume 0 s ∧
                   (∀ u ∈ Icc 0 s, V u = V 0 + ∫ y in (0 : ℝ)..u, 2/(V y-W y)) ∧
                   ∀ᵐ u : ℝ, u ∈ Icc 0 s → W u ≠ V u := by
  obtain ⟨τ,hτ,hτmono,hτle,hτX,hτend⟩ := exists_exhausting_threshold_stops ha.stop hX hXc hXstop hB
  have hle (n : ℕ) (ω : Ω) := (hτle n ω).1
  refine ⟨τ,hτ,hτmono,hle,hτend,?_⟩
  intro n J
  let M := max 1 (B+(n : ℝ)+1)
  let L := (n : ℝ)+1
  have hM : 1 ≤ M := le_max_left _ _
  have hM0 : 0 < M := zero_lt_one.trans_le hM
  have hL : 0 ≤ L := by dsimp [L]; positivity
  let a := fun ω => (p ω).restrict (hle n ω)
  have ha' : Observed 𝓕 a R := ha.restrict (hτ n) (hle n) hR
  have hR' (ω : Ω) : ContinuousOn (R ω) (Icc 0 (τ n ω : ℝ)) :=
    (hR ω).mono (Icc_subset_Icc_right (NNReal.coe_le_coe.2 (hle n ω)))
  have hctrlN (ω : Ω) (t : ℝ≥0) (ht : t ≤ τ n ω) :
      (p ω).ControlAt q b (R ω) (β · ω) t M :=
    (hctrl ω t (ht.trans (hle n ω))).mono ((hτX n ω t ht).trans (le_max_right _ _))
  have hctrlR (ω : Ω) (u : ℝ) (hu : u ∈ Icc 0 (τ n ω : ℝ)) :
      (p ω).ControlAt q b (R ω) (β · ω) u.toNNReal M :=
    hctrlN ω u.toNNReal (Real.toNNReal_le_iff_le_coe.2 hu.2)
  have hsub (ω : Ω) : Icc 0 (τ n ω : ℝ) ⊆ Icc 0 (σ ω : ℝ) := Icc_subset_Icc_right (NNReal.coe_le_coe.2 (hle n ω))
  obtain ⟨K,hK,hcap,hbounds⟩ := exists_uniform_control_bounds hq hM hL hD b
  have hbound (ω : Ω) : (a ω).Bounds q b (R ω) K M (1/M) := by
    apply hbounds (τ n ω) (a ω) (R ω)
    · dsimp [L]; exact_mod_cast (hτle n ω).2
    · exact hwidth ω
    · exact hR' ω
    · intro i
      rcases hside ω i with e|e
      · exact Or.inl fun u hu => e u (hsub ω hu)
      · exact Or.inr fun u hu => e u (hsub ω hu)
    · intro u hu
      have h := (hctrlR ω u hu).driver
      simpa only [a,restrict,sliceSpeed,curvature,correction,Real.coe_toNNReal _ hu.1] using h
    · intro u hu v hv
      have h := (hctrlR ω u hu).velocity ((p ω).w v) ((p ω).driver (hsub ω hv))
      simpa only [a,restrict,sliceSpeed,curvature,correction,Real.coe_toNNReal _ hu.1] using h
    · intro u hu x hx
      have h := (hctrlR ω u hu).third x hx
      simpa only [a,restrict,sliceSpeed,curvature,correction,Real.coe_toNNReal _ hu.1] using h
    · intro u hu
      have hc := hctrlR ω u hu
      have hp := (p ω).positive u (hsub ω hu)
      have hi : ((p ω).a u^2)⁻¹ ≤ M := by simpa only [a,restrict,sliceSpeed,curvature,correction,Real.coe_toNNReal _ hu.1] using hc.invSpeed
      have hl : 1/M ≤ (p ω).a u^2 := by
        rw [one_div,inv_le_comm₀ hM0 (sq_pos_of_pos hp)]
        exact hi
      exact ⟨hl,by simpa only [a,restrict,sliceSpeed,curvature,correction,Real.coe_toNNReal _ hu.1] using hc.speed⟩
    · intro u hu
      have h := (hctrlR ω u hu).curvature
      simpa only [a,restrict,sliceSpeed,curvature,correction,Real.coe_toNNReal _ hu.1] using h
    · intro t ht
      have h := (hctrlN ω t ht).innovation
      unfold innovation at h ⊢
      rw [cut_eq ht]
      rw [cut_eq (ht.trans (hle n ω))] at h
      simpa only [a,restrict,compensator] using h
    · exact (hctrlN ω (τ n ω) le_rfl).capacity
    · intro u hu
      have h := (hctrlR ω u hu).remote
      simpa only [a,restrict,sliceSpeed,curvature,correction,Real.coe_toNNReal _ hu.1] using h
    · intro u hu
      have h := (hctrlR ω u hu).correction
      simpa only [a,restrict,sliceSpeed,curvature,correction,Real.coe_toNNReal _ hu.1] using h
  have hc (ω : Ω) (u : ℝ) (hu : u ∈ Icc 0 (τ n ω : ℝ)) : |(a ω).correction q b (R ω) u| ≤ M := by
    have h := (hctrlR ω u hu).correction
    simpa only [a,restrict,sliceSpeed,curvature,correction,Real.coe_toNNReal _ hu.1] using h
  have hb (t : ℝ≥0) (ω : Ω) : |β (min t (τ n ω)) ω| ≤ M :=
    (hctrlN ω _ (min_le_right _ _)).brownian
  have hcap' (ω : Ω) : M + M*(τ n ω : ℝ) ≤ K := by
    have hT : (τ n ω : ℝ) ≤ L := by dsimp [L]; exact_mod_cast (hτle n ω).2
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hT hM0.le)).trans hcap
  have hw' : ∀ᵐ ω ∂P, ∀ t ≤ τ n ω, (a ω).w t = Real.sqrt q * β t ω +
      ∫ u in (0 : ℝ)..t, (∑ i, b i / ((a ω).w u - (a ω).v u i)) + R ω u :=
    hw.mono fun ω hω t ht => hω t (ht.trans (hle n ω))
  exact local_system hq hK hM0.le (one_div_pos.2 hM0)
    (by rw [div_le_iff₀ hM0,one_mul]; exact hM) hβ hβc ha' hbound hR'
    hM0.le hc hb hcap' hw'

end
end IGBlueprint.Lib.N4_1.SharedSlab


/-! Uniform bounds on a fixed compact spatial collar can be read from
a countable dense set and vary continuously with the capacity clock. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology TopologicalSpace MeasureTheory
open scoped NNReal
namespace IGBlueprint.Lib.N4_1

theorem adapted_compact_sup {Ω Z : Type} {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    [TopologicalSpace Z] [CompactSpace Z] [SeparableSpace Z] [Nonempty Z]
    {F : ℝ≥0 → Z → Ω → ℝ}
    (hF : ∀ z, Adapted 𝓕 (fun t ω => F t z ω))
    (hc : ∀ ω, Continuous fun p : ℝ≥0 × Z => F p.1 p.2 ω) :
    let X := fun t ω => sSup (range fun z => F t z ω)
    Adapted 𝓕 X ∧ (∀ ω, Continuous (X · ω)) ∧ ∀ t ω z, F t z ω ≤ X t ω := by
  intro X
  have hcont (t : ℝ≥0) (ω : Ω) : Continuous (fun z : Z => F t z ω) :=
    (hc ω).comp (continuous_const.prodMk continuous_id)
  have hb (t : ℝ≥0) (ω : Ω) : BddAbove (range fun z => F t z ω) :=
    (isCompact_range (hcont t ω)).bddAbove
  have he (t : ℝ≥0) (ω : Ω) : X t ω = ⨆ n : ℕ, F t (denseSeq Z n) ω := by
    let A := range fun n : ℕ => F t (denseSeq Z n) ω
    have hsub : A ⊆ range fun z => F t z ω := by rintro x ⟨n,rfl⟩; exact ⟨denseSeq Z n,rfl⟩
    have hA : BddAbove A := (hb t ω).mono hsub
    have hclosed : IsClosed ((fun z : Z => F t z ω) ⁻¹' Iic (sSup A)) :=
      isClosed_Iic.preimage (hcont t ω)
    have hd : range (denseSeq Z) ⊆ (fun z : Z => F t z ω) ⁻¹' Iic (sSup A) := by
      rintro z ⟨n,rfl⟩
      exact le_csSup hA ⟨n,rfl⟩
    have hfull : (univ : Set Z) ⊆ (fun z : Z => F t z ω) ⁻¹' Iic (sSup A) := by
      rw [← (denseRange_denseSeq Z).closure_range]
      exact closure_minimal hd hclosed
    change sSup (range fun z => F t z ω) = sSup A
    apply le_antisymm
    · exact csSup_le (range_nonempty _) (fun x ⟨z,hz⟩ => hz ▸ hfull (mem_univ z))
    · exact csSup_le_csSup (hb t ω) (range_nonempty _) hsub
  refine ⟨?_,?_,fun t ω z => le_csSup (hb t ω) ⟨z,rfl⟩⟩
  · intro t
    have h : Measurable[𝓕 t] (fun ω => ⨆ n : ℕ, F t (denseSeq Z n) ω) :=
      Measurable.iSup fun n => hF (denseSeq Z n) t
    convert h using 1
    funext ω
    exact he t ω
  · intro ω
    have h := (isCompact_univ : IsCompact (univ : Set Z)).continuous_sSup
      (f := fun t z => F t z ω) (hc ω)
    simpa only [image_univ] using h

end IGBlueprint.Lib.N4_1


/-! A single continuous adapted control bounds the actual compact
slab observations, including all real spatial points of a fixed
collar. The two spatial suprema are measurable by countable reads. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Complex
open scoped NNReal
namespace IGBlueprint.Lib.N4_1.SharedSlab
variable {ι : Type} [Fintype ι] {Ω : Type} {mΩ : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} {σ : Ω → ℝ≥0} {p : ∀ ω, SharedSlab ι (σ ω)}
    {R : Ω → ℝ → ℝ} {β : ℝ≥0 → Ω → ℝ}

set_option maxHeartbeats 500000 in
theorem exists_control_process (ha : Observed 𝓕 p R)
    (hβ : Adapted 𝓕 β) (hβc : ∀ ω, Continuous (β · ω))
    (hRc : ∀ ω, ContinuousOn (R ω) (Icc 0 (σ ω : ℝ)))
    (q : ℝ) (b : ι → ℝ) {l r : ℝ} (hlr : l ≤ r)
    (hl : ∀ ω, (p ω).left = l) (hr : ∀ ω, (p ω).right = r)
    (hvel : ∀ x ∈ Icc l r, Adapted 𝓕 fun t ω =>
      (chartVelocity ((p ω).f (cut (σ ω) t)) ((p ω).w (cut (σ ω) t)) x).re / Real.sqrt q)
    (hthird : ∀ x ∈ Icc l r, Adapted 𝓕 fun t ω =>
      q*(deriv (deriv (deriv ((p ω).f (cut (σ ω) t)))) (x : ℂ)).re/2) :
    ∃ X : ℝ≥0 → Ω → ℝ, Adapted 𝓕 X ∧ (∀ ω, Continuous (X · ω)) ∧
      (∀ t ω, X t ω = X (min t (σ ω)) ω) ∧
      (∀ ω t, t ≤ σ ω → (p ω).ControlAt q b (R ω) (β · ω) t (X t ω)) ∧
      ∀ ω, X 0 ω = 1 + |(p ω).w 0/Real.sqrt q| + |β 0 ω| +
        sSup (range fun x : Icc l r => |(chartVelocity ((p ω).f 0) ((p ω).w 0) (x : ℝ)).re / Real.sqrt q|) +
        sSup (range fun x : Icc l r => |q*(deriv (deriv (deriv ((p ω).f 0))) (x : ℝ)).re/2|) +
        (p ω).a 0^2 + ((p ω).a 0^2)⁻¹ + |(p ω).curvature q 0| + |(p ω).innovation q b 0| +
        |(p ω).s 0| + |R ω 0| + |(p ω).correction q b (R ω) 0| := by
  let Z := Icc l r
  letI : CompactSpace Z := isCompact_iff_compactSpace.1 isCompact_Icc
  letI : Nonempty Z := ⟨⟨l,le_rfl,hlr⟩⟩
  have hmem (ω : Ω) (x : Z) : (x : ℝ) ∈ Icc (p ω).left (p ω).right := by rw [hl,hr]; exact x.2
  let V := fun (t : ℝ≥0) (x : Z) ω =>
    |(chartVelocity ((p ω).f (cut (σ ω) t)) ((p ω).w (cut (σ ω) t)) (x : ℝ)).re / Real.sqrt q|
  let D := fun (t : ℝ≥0) (x : Z) ω =>
    |q*(deriv (deriv (deriv ((p ω).f (cut (σ ω) t)))) (x : ℝ)).re/2|
  have hVl (ω : Ω) : Continuous (fun u : ℝ≥0 × Z => V u.1 u.2 ω) := by
    have hc : Continuous (fun u : ℝ≥0 × Z => (cut (σ ω) u.1,((u.2 : ℝ) : ℂ))) :=
      ((cut_cont (σ ω)).comp continuous_fst).prodMk (continuous_ofReal.comp (continuous_subtype_val.comp continuous_snd))
    have hm : ∀ u : ℝ≥0 × Z, (cut (σ ω) u.1,((u.2 : ℝ) : ℂ)) ∈ Icc 0 (σ ω : ℝ) ×ˢ (p ω).O :=
      fun u => ⟨cut_mem _ _,(p ω).interior _ (hmem ω u.2)⟩
    exact ((continuous_re.comp ((p ω).velocity.comp_continuous hc hm)).div_const _).abs
  have hDl (ω : Ω) : Continuous (fun u : ℝ≥0 × Z => D u.1 u.2 ω) := by
    have hd := continuousOn_deriv_family (isCompact_Icc : IsCompact (Icc 0 (σ ω : ℝ))) (p ω).opened
      (f := fun t => deriv (deriv ((p ω).f t)))
      (fun t ht => (((p ω).hol t ht).deriv (p ω).opened).deriv (p ω).opened) (p ω).second
    have hc : Continuous (fun u : ℝ≥0 × Z => (cut (σ ω) u.1,((u.2 : ℝ) : ℂ))) :=
      ((cut_cont (σ ω)).comp continuous_fst).prodMk (continuous_ofReal.comp (continuous_subtype_val.comp continuous_snd))
    have hm : ∀ u : ℝ≥0 × Z, (cut (σ ω) u.1,((u.2 : ℝ) : ℂ)) ∈ Icc 0 (σ ω : ℝ) ×ˢ (p ω).O :=
      fun u => ⟨cut_mem _ _,(p ω).interior _ (hmem ω u.2)⟩
    exact ((continuous_const.mul (continuous_re.comp (hd.comp_continuous hc hm))).div_const _).abs
  let Vmax := fun t ω => sSup (range fun x : Z => V t x ω)
  let Dmax := fun t ω => sSup (range fun x : Z => D t x ω)
  have hVadapt (x : Z) : Adapted 𝓕 (fun t ω => V t x ω) := by
    intro t
    letI : MeasurableSpace Ω := 𝓕 t
    exact ((hvel x x.2) t).abs
  have hDadapt (x : Z) : Adapted 𝓕 (fun t ω => D t x ω) := by
    intro t
    letI : MeasurableSpace Ω := 𝓕 t
    exact ((hthird x x.2) t).abs
  obtain ⟨hVm,hVc,hVb⟩ := adapted_compact_sup (F := V) hVadapt hVl
  obtain ⟨hDm,hDc,hDb⟩ := adapted_compact_sup (F := D) hDadapt hDl
  let A := fun t ω => (p ω).a (cut (σ ω) t)
  let C := fun t ω => (p ω).curvature q (cut (σ ω) t)
  let I := fun t ω => (p ω).innovation q b t
  let S := fun t ω => (p ω).s (cut (σ ω) t)
  let X := fun t ω => 1 + |(p ω).w (cut (σ ω) t)/Real.sqrt q| + |β (min t (σ ω)) ω| +
    Vmax t ω + Dmax t ω + A t ω^2 + (A t ω^2)⁻¹ + |C t ω| + |I t ω| + |S t ω| +
    |R ω (cut (σ ω) t)| + |(p ω).correction q b (R ω) (cut (σ ω) t)|
  have hβ' : StronglyAdapted 𝓕 (fun t ω => β (min t (σ ω)) ω) := by
    have hp := hβ.stronglyAdapted.isStronglyProgressive_of_continuous hβc
    have h := hp.stronglyAdapted_stoppedProcess ha.stop
    intro t
    convert h t using 1
    funext ω
    rw [stoppedProcess,← WithTop.coe_min]
    rfl
  refine ⟨X,?_,?_,?_,?_,?_⟩
  · intro t
    letI : MeasurableSpace Ω := 𝓕 t
    have hA := (ha.slope t).measurable
    have hC := (ha.chart q b).curvature t |>.measurable
    have hI := (ha.chart q b).innovation t |>.measurable
    exact (((((((((((measurable_const.add (((ha.w t).measurable.div_const _).abs)).add
      ((hβ' t).measurable.abs)).add (hVm t)).add (hDm t)).add (hA.pow_const 2)).add
      (hA.pow_const 2).inv).add hC.abs).add hI.abs).add ((ha.clock t).measurable.abs)).add
      ((ha.remote t).measurable.abs)).add (ha.drift q b t).abs)
  · intro ω
    have ha0 := (p ω).cont_slope
    have hapos : ∀ t, 0 < A t ω := fun t => (p ω).positive _ (cut_mem _ _)
    exact (((((((((((continuous_const.add (((p ω).cont_driver.div_const _).abs)).add
      ((hβc ω).comp (continuous_id.min continuous_const)).abs).add (hVc ω)).add (hDc ω)).add
      (ha0.pow 2)).add ((ha0.pow 2).inv₀ (fun t => (sq_pos_of_pos (hapos t)).ne'))).add
      ((p ω).cont_curvature q).abs).add ((p ω).cont_innovation q b (p ω).image_cont).abs).add
      ((p ω).clock.comp_continuous (cut_cont _) (cut_mem _)).abs).add
      ((hRc ω).comp_continuous (cut_cont _) (cut_mem _)).abs).add
      (((p ω).correction_cont q b (hRc ω)).comp_continuous (cut_cont _) (cut_mem _)).abs)
  · intro t ω
    simp only [X,Vmax,Dmax,V,D,A,C,I,S,cut_cut,innovation,min_assoc,min_self]
  · intro ω t ht
    have hv0 : 0 ≤ Vmax t ω := (abs_nonneg (V t ⟨l,le_rfl,hlr⟩ ω)).trans (by
      simpa only [V,abs_abs] using hVb t ω ⟨l,le_rfl,hlr⟩)
    have hd0 : 0 ≤ Dmax t ω := (abs_nonneg (D t ⟨l,le_rfl,hlr⟩ ω)).trans (by
      simpa only [D,abs_abs] using hDb t ω ⟨l,le_rfl,hlr⟩)
    have hi0 : 0 ≤ (A t ω^2)⁻¹ := inv_nonneg.2 (sq_nonneg _)
    have hcut := cut_eq ht
    have hmin := min_eq_left ht
    have hs0 := le_abs_self (S t ω)
    have hV (x : ℝ) (hx : x ∈ Icc (p ω).left (p ω).right) :
        |(chartVelocity ((p ω).f t) ((p ω).w t) x).re / Real.sqrt q| ≤ Vmax t ω := by
      have hx' : x ∈ Z := by rwa [hl,hr] at hx
      have h := hVb t ω ⟨x,hx'⟩
      change V t ⟨x,hx'⟩ ω ≤ Vmax t ω at h
      dsimp only [V] at h
      rw [hcut] at h
      exact h
    have hD (x : ℝ) (hx : x ∈ Icc (p ω).left (p ω).right) :
        |q*(deriv (deriv (deriv ((p ω).f t))) (x : ℂ)).re/2| ≤ Dmax t ω := by
      have hx' : x ∈ Z := by rwa [hl,hr] at hx
      have h := hDb t ω ⟨x,hx'⟩
      change D t ⟨x,hx'⟩ ω ≤ Dmax t ω at h
      dsimp only [D] at h
      rw [hcut] at h
      exact h
    have hA : A t ω = (p ω).a t := by dsimp only [A]; rw [hcut]
    have hC : C t ω = (p ω).curvature q t := by dsimp only [C]; rw [hcut]
    have hS : S t ω = (p ω).s t := by dsimp only [S]; rw [hcut]
    rw [hA] at hi0
    rw [hS] at hs0
    refine ⟨?_,?_,fun x hx => (hV x hx).trans ?_,fun x hx => (hD x hx).trans ?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals
      simp only [X,hcut,hmin,hA,hC,hS,I]
      linarith [abs_nonneg ((p ω).w t/Real.sqrt q),abs_nonneg (β t ω),sq_nonneg ((p ω).a t),
        abs_nonneg ((p ω).curvature q t),abs_nonneg ((p ω).innovation q b t),abs_nonneg ((p ω).s t),
        abs_nonneg (R ω t),abs_nonneg ((p ω).correction q b (R ω) t)]
  · intro ω
    simp only [X,Vmax,Dmax,V,D,A,C,I,S,cut_eq (show (0 : ℝ≥0) ≤ σ ω from bot_le),NNReal.coe_zero,min_eq_left (show (0 : ℝ≥0) ≤ σ ω from bot_le)]
    rfl

end IGBlueprint.Lib.N4_1.SharedSlab

#print axioms IGBlueprint.Lib.N4_1.SharedSlab.exists_control_process
