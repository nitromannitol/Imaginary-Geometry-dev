import IGBlueprint.Lib.N66_3FinAev

/-!
# Node 66.3: a path read in the clock of its capacity

`Vp`: the path `Gv ∘ l` from the first visit of `e` to the time `s`, in the time `[0,1]`, and then a vertical ray. `Tcl`: the path `Gv ∘ l ∘ γ` has
the capacity `t` at the time `t`. `Tcl.val`: `Vp` is a valid path. `Tcl.time`, `Tcl.path`: the time of `s` and the path up to it are read from `Vp`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N66_3Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_4Fin
open IGBlueprint.Lib.N44_2Fin (cut cut_valid cut_track data_congr)

/-- The first visit of `e`. -/
def fst (l : ℝ≥0 → Sph) (e : Sph) : ℝ≥0 := sInf {t | l t = e}

/-- The path from the first visit of `e` to the time `s`. -/
def Vp (Gv : Sph → ℂ) (l : ℝ≥0 → Sph) (e : Sph) (s : ℝ≥0) : HalfPath :=
  ⟨fun v => if v ≤ 1 then Gv (l (fst l e + v * (s - fst l e))) else Gv (l s) + ((v : ℝ) - 1 : ℝ) * Complex.I⟩

/-- The first time at which the capacity is at least `c`. -/
def Qc (a : HalfPath) (c : ℝ≥0) : ℝ≥0 := sInf {v | c ≤ a.cap v}

/-- **The path `l` is traversed by `x` in the clock of its capacity.** -/
structure Tcl (Gv : Sph → ℂ) (l : ℝ≥0 → Sph) (e f : Sph) (x : HalfPath) (γ : ℝ≥0 → ℝ≥0) : Prop where
  mono : StrictMono γ
  cont : Continuous γ
  zero : γ 0 = fst l e
  run : ∀ t, x.η t = Gv (l (γ t))
  val : x.valid
  cap : ∀ t, x.cap t = t
  hit : ∀ s, (∃ t, 0 < t ∧ γ t = s) ↔ (∃ t < s, l t = e) ∧ ∀ t ≤ s, l t ≠ f

/-- A change of the clock keeps a path valid. -/
theorem valid_clock {a : HalfPath} (ha : a.valid) (θ : ℝ≥0 ≃o ℝ≥0) : (⟨fun v => a.η (θ v)⟩ : HalfPath).valid := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := ha
  refine ⟨h1.comp θ.continuous, ?_, fun t => h3 _, h4.comp θ.tendsto_atTop, h5.preimage θ.toHomeomorph.isOpenMap⟩
  show a.η (θ 0) = 0
  rw [show θ 0 = 0 from θ.map_bot]; exact h2

section
variable {Gv : Sph → ℂ} {l : ℝ≥0 → Sph} {e f : Sph} {x : HalfPath} {γ : ℝ≥0 → ℝ≥0} (h : Tcl Gv l e f x γ) {T s : ℝ≥0} (hT : 0 < T) (hs : γ T = s)
include h hT hs

theorem Tcl.lt : fst l e < s := by rw [← h.zero, ← hs]; exact h.mono hT

/-- The clock between the two paths. -/
theorem Tcl.clock : ∃ θ : ℝ≥0 ≃o ℝ≥0, θ 1 = 1 ∧ ∀ v ≤ 1, γ (θ v * T) = fst l e + v * (s - fst l e) := by
  have hlt := h.lt hT hs
  set σ := fst l e with hσ
  have hd : 0 < s - σ := tsub_pos_of_lt hlt
  -- the inverse clock
  let ψ : ℝ≥0 → ℝ≥0 := fun q => if q ≤ 1 then (γ (q * T) - σ) / (s - σ) else q
  have hγ : ∀ q, σ ≤ γ q := fun q => by rw [hσ, ← h.zero]; exact h.mono.monotone bot_le
  have h1 : ∀ q, q ≤ 1 → ψ q = (γ (q * T) - σ) / (s - σ) := fun q hq => ite_eq_left hq
  have h2 : ∀ q, 1 < q → ψ q = q := fun q hq => ite_eq_right (not_le.2 hq)
  have h11 : ψ 1 = 1 := by rw [h1 1 le_rfl, one_mul, hs, div_self hd.ne']
  have hle : ∀ q ≤ 1, ψ q ≤ 1 := fun q hq => by
    rw [h1 q hq, div_le_one hd]; exact tsub_le_tsub_right (by rw [← hs]; exact h.mono.monotone (mul_le_of_le_one_left bot_le hq)) _
  have hm : StrictMono ψ := fun p q hpq => by
    rcases le_or_gt q 1 with hq | hq
    · rw [h1 p (hpq.le.trans hq), h1 q hq]
      refine div_lt_div_of_pos_right (tsub_lt_tsub_right_of_le (hγ _) (h.mono ?_)) hd
      exact mul_lt_mul_of_pos_right hpq hT
    · rw [h2 q hq]
      rcases le_or_gt p 1 with hp | hp
      · exact (hle p hp).trans_lt hq
      · rw [h2 p hp]; exact hpq
  have hc : Continuous ψ := by
    refine Continuous.if_le ?_ continuous_id continuous_id continuous_const fun q hq => ?_
    · exact ((h.cont.comp (continuous_id.mul continuous_const)).sub continuous_const).div_const _
    · have hq' : q = 1 := hq
      rw [← h1 q hq'.le, hq', h11]
  have h0 : ψ 0 = 0 := by rw [h1 0 zero_le_one, zero_mul, h.zero, tsub_self, zero_div]
  have hsur : Function.Surjective ψ := fun y => by
    obtain ⟨q, -, hq⟩ := intermediate_value_Icc (bot_le : (0:ℝ≥0) ≤ max y 1 + 1) hc.continuousOn (show y ∈ Icc (ψ 0) (ψ (max y 1 + 1)) from
      ⟨by rw [h0]; exact bot_le, by
        rw [h2 _ (lt_of_le_of_lt (le_max_right y 1) (lt_add_one _))]; exact (le_max_left y 1).trans (le_add_of_nonneg_right zero_le_one)⟩)
    exact ⟨q, hq⟩
  let Ψ : ℝ≥0 ≃o ℝ≥0 := StrictMono.orderIsoOfSurjective ψ hm hsur
  have hΨ : ∀ q, Ψ q = ψ q := fun q => rfl
  have e1 : Ψ.symm 1 = 1 := by rw [Ψ.symm_apply_eq, hΨ, h11]
  refine ⟨Ψ.symm, e1, fun v hv => ?_⟩
  have h3 : Ψ.symm v ≤ 1 := by rw [← e1]; exact Ψ.symm.monotone hv
  have h4 : ψ (Ψ.symm v) = v := Ψ.apply_symm_apply v
  rw [h1 _ h3, div_eq_iff hd.ne'] at h4
  rw [← h4, add_tsub_cancel_of_le (hγ _)]

/-- **The path read from `l` is a valid path**, and it is `x` in another clock. -/
theorem Tcl.vp : (Vp Gv l e s).valid ∧ ∃ θ : ℝ≥0 ≃o ℝ≥0, θ 1 = 1 ∧ ∀ v ≤ 1, (Vp Gv l e s).η v = x.η (θ v * T) := by
  obtain ⟨θ, h1, h2⟩ := h.clock hT hs
  have hσ := (h.lt hT hs).le
  have key : ∀ v ≤ 1, (Vp Gv l e s).η v = x.η (θ v * T) := fun v hv => by
    rw [h.run, h2 v hv]; exact ite_eq_left hv
  refine ⟨?_, θ, h1, key⟩
  -- the clock which is the identity after the time `1`
  have hθ : ∃ Θ : ℝ≥0 ≃o ℝ≥0, (∀ v ≤ 1, Θ v = θ v) ∧ ∀ v, 1 ≤ v → Θ v = v := by
    let ψ : ℝ≥0 → ℝ≥0 := fun q => if q ≤ 1 then θ q else q
    have a1 : ∀ q ≤ 1, ψ q = θ q := fun q hq => ite_eq_left hq
    have a2 : ∀ q, 1 ≤ q → ψ q = q := fun q hq => by
      rcases hq.eq_or_lt with rfl | hq
      · rw [a1 1 le_rfl, h1]
      · exact ite_eq_right (not_le.2 hq)
    have hm : StrictMono ψ := fun p q hpq => by
      rcases le_or_gt q 1 with hq | hq
      · rw [a1 p (hpq.le.trans hq), a1 q hq]; exact θ.strictMono hpq
      · rw [a2 q hq.le]
        rcases le_or_gt p 1 with hp | hp
        · rw [a1 p hp]; exact (h1 ▸ θ.monotone hp).trans_lt hq
        · rw [a2 p hp.le]; exact hpq
    have hsur : Function.Surjective ψ := fun y => by
      rcases le_total y 1 with hy | hy
      · refine ⟨θ.symm y, ?_⟩
        rw [a1 _ (by rw [← θ.symm_apply_eq.2 h1.symm]; exact θ.symm.monotone hy), θ.apply_symm_apply]
      · exact ⟨y, a2 y hy⟩
    exact ⟨StrictMono.orderIsoOfSurjective ψ hm hsur, a1, a2⟩
  obtain ⟨Θ, b1, b2⟩ := hθ
  have e1 : Vp Gv l e s = ⟨fun v => (cut x T).η (Θ v)⟩ := by
    have : (Vp Gv l e s).η = fun v => (cut x T).η (Θ v) := by
      funext v
      rcases le_or_gt v 1 with hv | hv
      · rw [key v hv, b1 v hv]
        exact (ite_eq_left (h1 ▸ θ.monotone hv)).symm
      · rw [b2 v hv.le]
        have e2 : (cut x T).η v = x.η T + ((v : ℝ) - 1 : ℝ) * Complex.I := ite_eq_right (not_le.2 hv)
        rw [e2, h.run, hs]; exact ite_eq_right (not_le.2 hv)
    exact congrArg HalfPath.mk this
  rw [e1]; exact valid_clock (cut_valid h.val hT) Θ

/-- The capacity of the path read from `l`. -/
theorem Tcl.vcap {θ : ℝ≥0 ≃o ℝ≥0} (h2 : ∀ v ≤ 1, (Vp Gv l e s).η v = x.η (θ v * T)) {v : ℝ≥0} (hv : v ≤ 1) :
    (Vp Gv l e s).cap v = θ v * T := by
  have e1 : (Vp Gv l e s).track v = x.track (θ v * T) := by
    ext z; constructor
    · rintro ⟨q, ⟨-, hq⟩, rfl⟩
      exact ⟨θ q * T, ⟨bot_le, mul_le_mul_left (θ.monotone hq) T⟩, (h2 q (hq.trans hv)).symm⟩
    · rintro ⟨q, ⟨-, hq⟩, rfl⟩
      have h3 : q / T ≤ θ v := (div_le_iff₀ hT).2 hq
      have h4 : θ.symm (q / T) ≤ v := θ.symm_apply_le.2 h3
      refine ⟨θ.symm (q / T), ⟨bot_le, h4⟩, ?_⟩
      rw [h2 _ (h4.trans hv), θ.apply_symm_apply, div_mul_cancel₀ _ hT.ne']
  rw [(data_congr e1).2.1, h.cap]

/-- **The time of `s`.** -/
theorem Tcl.time : T = (Vp Gv l e s).cap 1 := by
  obtain ⟨-, θ, h1, h2⟩ := h.vp hT hs
  rw [h.vcap hT hs h2 le_rfl, h1, one_mul]

/-- **The path before the time of `s`.** -/
theorem Tcl.path {t : ℝ≥0} (ht : t ≤ T) : Qc (Vp Gv l e s) t ≤ 1 ∧ x.η t = (Vp Gv l e s).η (Qc (Vp Gv l e s) t) ∧
    ∀ y ≤ 1, Qc (Vp Gv l e s) t ≤ y ↔ t ≤ (Vp Gv l e s).cap y := by
  obtain ⟨hv, θ, h1, h2⟩ := h.vp hT hs
  set q := θ.symm (t / T) with hq
  have h3 : q ≤ 1 := by rw [← θ.symm_apply_eq.2 h1.symm]; exact θ.symm.monotone ((div_le_one hT).2 ht)
  have h4 : θ q * T = t := by rw [hq, θ.apply_symm_apply, div_mul_cancel₀ _ hT.ne']
  have h5 : ∀ y ≤ 1, q ≤ y ↔ t ≤ (Vp Gv l e s).cap y := fun y hy => by
    rw [h.vcap hT hs h2 hy]
    conv_rhs => rw [← h4]
    rw [mul_le_mul_iff_left₀ hT, θ.le_iff_le]
  have e1 : Qc (Vp Gv l e s) t = q := by
    refine le_antisymm (csInf_le (OrderBot.bddBelow _) ((h5 q h3).1 le_rfl)) (le_csInf ⟨q, (h5 q h3).1 le_rfl⟩ fun y hy => ?_)
    rcases le_total y 1 with hy1 | hy1
    · exact (h5 y hy1).2 hy
    · exact h3.trans hy1
  rw [e1]
  exact ⟨h3, by rw [h2 q h3, h4], h5⟩

end

end IGBlueprint.Lib.N66_3Fin
