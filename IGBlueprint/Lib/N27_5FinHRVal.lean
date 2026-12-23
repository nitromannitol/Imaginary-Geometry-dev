import IGBlueprint.Lib.N27_5FinHRTip
import IGBlueprint.Lib.N28_2FinJoint

/-!
# Node 27.5, the heights read from the field: reading a field on a sheet

`lv`: the boundary value as a measurable function of the field. `field_pull`: the field on a sheet, read in a chart,
is the field itself read with the insertion added. `turns`: the numbers of turns between the logarithms of a tip chart
and given ones. `val_shift`: the value after a change of these branches.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N27_5FinHR

open IGBlueprint IGBlueprint.Lib.N27_3Fin
open IGBlueprint.Lib.N27_1Fin (phiL aC Logs convex_H phys)
open IGBlueprint.Lib.N27_5Fin (tmG)

/-! ### The value as a function -/

/-- The boundary value of a field. -/
def lv (f : HField) : ℝ := limUnder atTop fun j => limUnder atTop fun n => f (tst j n)

theorem measurable_lv : Measurable lv :=
  (StronglyMeasurable.limUnder fun j => (StronglyMeasurable.limUnder fun n =>
    (LQGMetric.measurable_distOn_apply (tst j n)).stronglyMeasurable)).measurable

theorem Val.lv_eq {f : HField} {v : ℝ} (h : Val f v) : lv f = v := by
  refine Tendsto.limUnder_eq ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h] with j hj using hj.limUnder_eq.symm

/-- The fields with a value. -/
def hasV : Set HField := {f | Val f (lv f)}

theorem measurableSet_hasV : MeasurableSet hasV := by
  have he : hasV = ⋃ J : ℕ, ⋂ j ≥ J, {f : HField | Tendsto (fun n => f (tst j n)) atTop (𝓝 (lv f))} := by
    ext f
    simp only [hasV, Val, mem_ofPred_eq, eventually_atTop, mem_iUnion, mem_iInter]
  rw [he]
  refine .iUnion fun J => .iInter fun j => .iInter fun _ => ?_
  exact measurableSet_tendsto_fun (fun n => LQGMetric.measurable_distOn_apply (tst j n)) measurable_lv

/-! ### Charts of the half-plane -/

theorem dId (S : Set ℂ) : DifferentiableOn ℂ (fun z : ℂ => z) S := differentiableOn_id

/-- The field on a sheet is a read field. -/
theorem field_eq {l : Sheet} {O U : Window} (hO : O ≤ U) (hl : l.over O) (p : Seed) (h : Fld U) :
    l.field O p h = pullAdd O (fun z => z) (l.insertion p) h := by
  have hc := N28_2Fin.continuousOn_insertion hl p
  refine N25_2.fld_ext fun φ => ?_
  have hp : N21_2Fin.IsPush (fun z => z) O φ (asTest U φ) := by
    refine ⟨fun y hy => ?_, fun z _ => ?_⟩
    · rw [N4_7.asTest_apply hO]; exact φ.zero_on_compl fun h => hy ⟨y, h, rfl⟩
    · rw [N4_7.asTest_apply hO]; simp
  refine Eq.trans ?_ (hp.apply (dId _) (injOn_id _) (fun _ hz => hO hz) hc h).symm
  show restrictField O h φ + regular O (l.insertion p) φ = _
  rw [N2_3R.restrictField_apply hO, N25_2.regular_apply (hc.locallyIntegrableOn O.isOpen.measurableSet)]

/-- **The field on a sheet, read in a chart.** -/
theorem field_pull {l : Sheet} {O U V : Window} (hO : O ≤ U) (hl : l.over O) (p : Seed) {Φ : ℂ → ℂ} {b : ℂ → ℝ}
    (hd : DifferentiableOn ℂ Φ (points V)) (hi : InjOn Φ (points V)) (hm : MapsTo Φ (points V) (points O))
    (hb : ContinuousOn b (points V)) (h : Fld U) :
    pullAdd V Φ b (l.field O p h) = pullAdd V Φ (fun u => l.insertion p (Φ u) + b u) h := by
  rw [field_eq hO hl, N4_6FieldCompose.pullAdd_comp (f := fun z => z) differentiableOn_id (injOn_id _)
    (fun _ hz => hO hz) (N28_2Fin.continuousOn_insertion hl p) hd hi hm hb]
  rfl

/-- **The value after a change of the additive term by a constant.** -/
theorem val_shift {U : Window} {Φ Ψ : ℂ → ℂ} {b b' : ℂ → ℝ} {K v : ℝ} (hd : DifferentiableOn ℂ Φ H) (hi : InjOn Φ H)
    (hm : MapsTo Φ H (points U)) (hb : ContinuousOn b H) (he : EqOn Ψ Φ H) (hbb : ∀ u ∈ H, b' u = b u + K)
    {h : Fld U} (hv : Val (pullAdd hWin Φ b h) v) : Val (pullAdd hWin Ψ b' h) (v + K) := by
  refine hv.congr (c := K) one_pos fun φ _ => ?_
  have h1 : pullAdd hWin Ψ b' h = pullAdd hWin Φ (fun u => b u + K) h :=
    N4_6FieldRead.pullAdd_congr_on h he hbb
  have h2 := N4_6FieldCompose.pullAdd_comp (W := hWin) (g := fun z => z) (b := fun _ => K) hd hi hm hb
    differentiableOn_id (injOn_id _) (fun _ hz => hz) continuousOn_const h
  rw [h1]
  have h3 : pullAdd hWin Φ (fun u => b u + K) h = pullAdd hWin (fun z => z) (fun _ => K) (pullAdd hWin Φ b h) := by
    rw [h2]; rfl
  have hp : N21_2Fin.IsPush (fun z => z) hWin φ φ :=
    ⟨fun y hy => φ.zero_on_compl fun h => hy ⟨y, h, rfl⟩, fun z _ => by simp⟩
  rw [h3]
  refine (hp.apply (g := fun _ => K) (dId _) (injOn_id _) (fun _ hz => hz) continuousOn_const _).trans ?_
  rw [integral_const_mul]

/-! ### The numbers of turns -/

variable {K : Set ℂ} {o : Opening} {G k₀ : ℂ → ℂ} {δ : ℝ} {ℓ₁ ℓ₂ ℓ₃ : ℂ → ℂ}

theorem mem_I : Complex.I ∈ H := by show 0 < Complex.I.im; simp

/-- **The branches of a tip chart against given ones.** -/
theorem turns (C : Tip K o G k₀ δ) (L : Logs o G k₀ δ ℓ₁ ℓ₂ ℓ₃) {Φ : ℂ → ℂ}
    (he : EqOn (fun u => phys K o (G u)) Φ H) {A : ℂ → ℝ} (hA : Lift H Φ A) {Λ : ℂ → ℂ} (hΛ : ContinuousOn Λ H)
    (hΛe : ∀ u ∈ H, Complex.exp (Λ u) = Φ u) : ∃ n₁ n₂ : ℤ, (∀ u ∈ H, aC K ℓ₁ ℓ₂ ℓ₃ u = A u + n₁ * fullTurn) ∧
      ∀ u ∈ H, phiL K ℓ₁ u = Λ u + n₂ * (2 * π * Complex.I) := by
  have hc := convex_H.isPreconnected
  have h1 : ∀ u ∈ H, ∃ j : ℤ, aC K ℓ₁ ℓ₂ ℓ₃ u - A u = j * fullTurn := fun u hu => by
    have h2 := (C.aC_lift L).2 u hu
    rw [(eventuallyEq_of_mem (isOpen_H.mem_nhds hu) he).deriv_eq] at h2
    exact N27_1Fin.argOf_diff h2 (hA.2 u hu)
  obtain ⟨n₁, hn₁⟩ := h1 _ mem_I
  have h2 : ∀ u ∈ H, ∃ j : ℤ, phiL K ℓ₁ u - Λ u = j * (2 * π * Complex.I) := fun u hu => by
    refine Complex.exp_eq_one_iff.1 ?_
    rw [Complex.exp_sub, C.exp_phiL L hu, hΛe u hu, ← he hu]
    exact div_self (by rw [← C.exp_phiL L hu]; exact Complex.exp_ne_zero _)
  obtain ⟨n₂, hn₂⟩ := h2 _ mem_I
  have h3 : ∀ u ∈ H, ∃ j : ℤ, (phiL K ℓ₁ u - Λ u).im = j * fullTurn := fun u hu => by
    obtain ⟨j, hj⟩ := h2 u hu
    exact ⟨j, by rw [hj]; simp [fullTurn]⟩
  refine ⟨n₁, n₂, fun u hu => ?_, fun u hu => ?_⟩
  · have := N29_1.connected_turn_constant hc ((C.aC_lift L).1.sub hA.1) h1 hu mem_I
    have h4 : aC K ℓ₁ ℓ₂ ℓ₃ u - A u = n₁ * fullTurn := this.trans hn₁
    linarith
  · have h4 := N29_1.connected_turn_constant hc (Complex.continuous_im.comp_continuousOn
      ((C.phiL_diff L).continuousOn.sub hΛ)) h3 hu mem_I
    have h5 : phiL K ℓ₁ u - Λ u = n₂ * (2 * π * Complex.I) := by
      rw [← hn₂]
      obtain ⟨j, hj⟩ := h2 u hu
      refine Complex.ext ?_ h4
      rw [hj, hn₂]; simp
    linear_combination h5

/-- The additive term of a tip chart, in given branches. -/
theorem tmG_eq (p : Seed) {l : Sheet} {Φ : ℂ → ℂ} {A : ℂ → ℝ} {n₁ n₂ : ℤ} {u : ℂ}
    (h1 : aC K ℓ₁ ℓ₂ ℓ₃ u = A u + n₁ * fullTurn) (h2 : phiL K ℓ₁ u = l.log (Φ u) + n₂ * (2 * π * Complex.I)) :
    tmG p K ℓ₁ ℓ₂ ℓ₃ u =
      l.insertion p (Φ u) + -chi p.q * A u - (chi p.q * (n₁ * fullTurn) + p.A * (n₂ * fullTurn)) := by
  unfold tmG Sheet.insertion
  rw [h1, h2]
  have e1 : (l.log (Φ u) + n₂ * (2 * π * Complex.I)).im = (l.log (Φ u)).im + n₂ * fullTurn := by
    simp [fullTurn]
  have e2 : (l.log (Φ u) + n₂ * (2 * π * Complex.I)).re = (l.log (Φ u)).re := by simp
  rw [e1, e2]; ring

end IGBlueprint.Lib.N27_5FinHR
