import IGBlueprint.Lib.N43_1FinPce
import IGBlueprint.Lib.N43_4FinCrv

/-!
# Node 43.4: clocks

`exists_clock`: a curve given by a continuous function `γ` runs through the same points in the same order. `prefix_tail`: a curve with the
prefix `d.join (arc)` runs along the arc.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N43_4Fin

open IGBlueprint IGBlueprint.Lib.N43_1Fin IGBlueprint.Lib.CurveMeas IGBlueprint.Lib.StrongMarkov

local notation "𝕀" => unitInterval

theorem mem0 : (0 : ℝ) ∈ 𝕀 := ⟨le_rfl, zero_le_one⟩
theorem mem1 : (1 : ℝ) ∈ 𝕀 := ⟨zero_le_one, le_rfl⟩

/-- A clock `φ` for the curve `c` along the function `γ` on `[0, 1]`. -/
structure Clock (c : Curve) (γ : ℝ → Sph) (φ : ℝ → ℝ) : Prop where
  cont : Continuous φ
  mono : Monotone φ
  zero : φ 0 = 0
  one : φ 1 = 1
  run : ∀ x ∈ 𝕀, c.run (φ x) = γ x

namespace Clock

variable {c : Curve} {γ : ℝ → Sph} {φ : ℝ → ℝ}

theorem mem (h : Clock c γ φ) {x : ℝ} (hx : x ∈ 𝕀) : φ x ∈ 𝕀 := ⟨h.zero ▸ h.mono hx.1, h.one ▸ h.mono hx.2⟩

theorem image (h : Clock c γ φ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) : c.run '' Icc (φ a) (φ b) = γ '' Icc a b := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, rfl⟩ := intermediate_value_Icc hab h.cont.continuousOn hy
    exact ⟨x, hx, (h.run x ⟨ha.trans hx.1, hx.2.trans hb⟩).symm⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨φ x, ⟨h.mono hx.1, h.mono hx.2⟩, h.run x ⟨ha.trans hx.1, hx.2.trans hb⟩⟩

theorem surj (h : Clock c γ φ) {y : ℝ} (hy : y ∈ 𝕀) : ∃ x ∈ 𝕀, φ x = y :=
  intermediate_value_Icc zero_le_one h.cont.continuousOn (by rw [h.zero, h.one]; exact hy)

theorem strict (h : Clock c γ φ) (hi : InjOn γ 𝕀) : StrictMonoOn φ 𝕀 := fun x hx y hy hxy =>
  (h.mono hxy.le).lt_of_ne fun e => hxy.ne (hi hx hy (by rw [← h.run x hx, ← h.run y hy, e]))

theorem simple (h : Clock c γ φ) (hi : InjOn γ 𝕀) : c.Simple := fun x hx y hy he => by
  obtain ⟨u, hu, rfl⟩ := h.surj hx
  obtain ⟨v, hv, rfl⟩ := h.surj hy
  rw [h.run u hu, h.run v hv] at he
  rw [hi hu hv he]

theorem image_Ioc (h : Clock c γ φ) (hi : InjOn γ 𝕀) {a b : ℝ} (ha : a ∈ 𝕀) (hb : b ∈ 𝕀) :
    c.run '' Ioc (φ a) (φ b) = γ '' Ioc a b := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, rfl⟩ := h.surj ⟨(h.mem ha).1.trans hy.1.le, hy.2.trans (h.mem hb).2⟩
    exact ⟨x, ⟨not_le.1 fun e => hy.1.not_ge (h.mono e), ((h.strict hi).le_iff_le hx hb).1 hy.2⟩, (h.run x hx).symm⟩
  · rintro _ ⟨x, hx, rfl⟩
    have hx' : x ∈ 𝕀 := ⟨ha.1.trans hx.1.le, hx.2.trans hb.2⟩
    exact ⟨φ x, ⟨h.strict hi ha hx' hx.1, h.mono hx.2⟩, h.run x hx'⟩

theorem image_Ico (h : Clock c γ φ) (hi : InjOn γ 𝕀) {a b : ℝ} (ha : a ∈ 𝕀) (hb : b ∈ 𝕀) :
    c.run '' Ico (φ a) (φ b) = γ '' Ico a b := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, rfl⟩ := h.surj ⟨(h.mem ha).1.trans hy.1, hy.2.le.trans (h.mem hb).2⟩
    exact ⟨x, ⟨((h.strict hi).le_iff_le ha hx).1 hy.1, not_le.1 fun e => hy.2.not_ge (h.mono e)⟩, (h.run x hx).symm⟩
  · rintro _ ⟨x, hx, rfl⟩
    have hx' : x ∈ 𝕀 := ⟨ha.1.trans hx.1, hx.2.le.trans hb.2⟩
    exact ⟨φ x, ⟨h.mono hx.1, h.strict hi hx' hb hx.2⟩, h.run x hx'⟩

end Clock

/-- **A curve given by a function has a clock.** -/
theorem exists_clock {γ : ℝ → Sph} (hγ : ContinuousOn γ 𝕀) (hne : ∃ x ∈ 𝕀, ∃ y ∈ 𝕀, γ x ≠ γ y) : ∃ φ, Clock (Curve.ofFun γ) γ φ := by
  let p : RawCurve := ⟨fun u => γ u, hγ.domRestrict⟩
  have hp : Curve.ofFun γ = Curve.ofRaw p := N1_2.ofFun_eq_ofRaw fun _ => rfl
  have hx : ∀ x ∈ 𝕀, p (projIcc 0 1 zero_le_one x) = γ x := fun x hx => by
    rw [projIcc_of_mem _ hx]; rfl
  obtain ⟨x, h1, y, h2, h3⟩ := hne
  have hL : 0 < Curve.clock p 1 := clock_pos_of_ne (x := x) (y := y) (by unfold ex; rw [hx x h1, hx y h2]; exact h3)
  refine ⟨phr p, continuous_phr p, monotone_phr p, phr_zero hL, phr_one hL, fun u hu => ?_⟩
  rw [hp, run_phr hL, hx u hu]

theorem exists_clock_inj {γ : ℝ → Sph} (hγ : ContinuousOn γ 𝕀) (hi : InjOn γ 𝕀) : ∃ φ, Clock (Curve.ofFun γ) γ φ :=
  exists_clock hγ ⟨0, mem0, 1, mem1, fun e => zero_ne_one (hi mem0 mem1 e)⟩

/-- **A curve with a joined prefix runs along the second piece.** -/
theorem prefix_tail {R d X : Curve} (hp : (d.join X).Prefix R) (hd : d.finish = X.start) (hn : d.Nontrivial) :
    ∃ q q' : ℝ, 0 ≤ q ∧ q ≤ q' ∧ q' ≤ 1 ∧ R.run q = X.start ∧ R.run q' = X.finish ∧ R.run '' Icc q q' = X.trace := by
  obtain ⟨t, ht, he⟩ := hp
  have hJ : ∀ u ∈ 𝕀, N1_1J.joinF d X (u / 2) = d.run u := fun u hu => by
    unfold N1_1J.joinF; rw [ite_eq_left (by linarith [hu.2])]; congr 1; ring
  have hc := N1_1J.continuous_joinF hd
  obtain ⟨φ, h⟩ : ∃ φ, Clock (d.join X) (N1_1J.joinF d X) φ := by
    obtain ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, hxy⟩ := hn
    refine exists_clock hc.continuousOn ⟨x / 2, ⟨by linarith [hx.1], by linarith [hx.2]⟩, y / 2, ⟨by linarith [hy.1], by linarith [hy.2]⟩, ?_⟩
    exact fun e => hxy ((hJ x hx).symm.trans (e.trans (hJ y hy)))
  have hh : (1 / 2 : ℝ) ∈ 𝕀 := ⟨by norm_num, by norm_num⟩
  have h2 : ∀ u ∈ Icc (1 / 2 : ℝ) 1, N1_1J.joinF d X u = X.run (2 * u - 1) := fun u hu => by
    unfold N1_1J.joinF
    split_ifs with h3
    · have : u = 1 / 2 := le_antisymm h3 hu.1
      subst this; norm_num; exact hd
    · rfl
  have hrun : ∀ u ∈ 𝕀, R.run (t * u) = (d.join X).run u := fun u hu => by rw [← he, N17_1Fin.part_run R ht hu]
  have hφ := h.mem hh
  refine ⟨t * φ (1 / 2), t, mul_nonneg ht.1 hφ.1, mul_le_of_le_one_right ht.1 hφ.2, ht.2, ?_, ?_, ?_⟩
  · rw [hrun _ hφ, h.run _ hh, h2 _ ⟨le_rfl, by norm_num⟩]; norm_num; rfl
  · have h3 := hrun 1 mem1
    rw [mul_one] at h3
    rw [h3, ← h.one, h.run _ mem1, h2 _ ⟨by norm_num, le_rfl⟩]; norm_num; rfl
  · have e1 : R.run '' Icc (t * φ (1 / 2)) t = (d.join X).run '' Icc (φ (1 / 2)) (φ 1) := by
      rw [h.one]
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨y, hy, rfl⟩
        rcases ht.1.eq_or_lt with h0 | h0
        · rw [← h0, zero_mul] at hy
          have hy0 : y = 0 := le_antisymm hy.2 hy.1
          exact ⟨1, ⟨hφ.2, le_rfl⟩, by rw [← hrun 1 mem1, ← h0, zero_mul, hy0]⟩
        · have hu : y / t ∈ Icc (φ (1 / 2)) 1 := ⟨(le_div_iff₀ h0).2 (by linarith [hy.1]), (div_le_one h0).2 hy.2⟩
          exact ⟨y / t, hu, by rw [← hrun _ ⟨hφ.1.trans hu.1, hu.2⟩, mul_div_cancel₀ _ h0.ne']⟩
      · rintro _ ⟨u, hu, rfl⟩
        exact ⟨t * u, ⟨mul_le_mul_of_nonneg_left hu.1 ht.1, mul_le_of_le_one_right ht.1 hu.2⟩, hrun u ⟨hφ.1.trans hu.1, hu.2⟩⟩
    rw [e1, h.image hh.1 hh.2 le_rfl]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨u, hu, rfl⟩; exact ⟨2 * u - 1, ⟨by linarith [hu.1], by linarith [hu.2]⟩, (h2 u hu).symm⟩
    · rintro _ ⟨u, hu, rfl⟩
      have h3 : (u + 1) / 2 ∈ Icc (1 / 2 : ℝ) 1 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
      exact ⟨(u + 1) / 2, h3, by rw [h2 _ h3]; congr 1; ring⟩

end IGBlueprint.Lib.N43_4Fin
