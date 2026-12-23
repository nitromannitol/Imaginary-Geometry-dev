import IGBlueprint.Lib.N22_1CurveParts
import IGBlueprint.Lib.N5_2W
import IGBlueprint.Lib.N1_1Join
import IGBlueprint.Lib.N1_2Restart

/-! Parts of a simple curve: a part is the curve read through a strictly increasing clock of the unit
interval, and a part of a subarc of another curve is again a subarc of it. -/

set_option autoImplicit false

open Set

namespace IGBlueprint.Lib.N79_1PrefixLine

open IGBlueprint

/-- A part whose ends differ is the curve read through a monotone clock of the unit interval. -/
theorem part_clock (A : Curve) {u v : ℝ} (hu : u ∈ unitInterval) (hv : v ∈ unitInterval)
    (hne : A.run v ≠ A.run u) :
    ∃ φ : ℝ → ℝ, φ 0 = 0 ∧ φ 1 = 1 ∧ Monotone φ ∧ (∀ α, φ α ∈ unitInterval) ∧
      SurjOn φ unitInterval unitInterval ∧
      (∀ α ∈ unitInterval, (A.part u v).run (φ α) = A.run (u + (v - u) * α)) ∧
      ∀ α ∈ unitInterval, ∀ β ∈ unitInterval, α ≤ β →
        (A.part u v).part (φ α) (φ β) = A.part (u + (v - u) * α) (u + (v - u) * β) := by
  set G : ℝ → Sph := fun s => A.run (u + (v - u) * s) with hG
  have hGc : Continuous G := (N17_2Window.continuous_run A).comp (by fun_prop)
  set p : RawCurve := ⟨fun t : unitInterval => G t, hGc.comp continuous_subtype_val⟩ with hp
  have hraw : A.part u v = Curve.ofRaw p := N1_2.ofFun_eq_ofRaw fun _ => rfl
  have hne' : p 1 ≠ p 0 := by
    show A.run (u + (v - u) * 1) ≠ A.run (u + (v - u) * 0)
    rwa [mul_one, mul_zero, add_zero, add_sub_cancel]
  have hL : 0 < Curve.clock p 1 := N5_2.clock_pos_of_ne p hne'
  have hpart : ∀ α ∈ unitInterval, ∀ β ∈ unitInterval, α ≤ β →
      (A.part u v).part (StrongMarkov.phr p α) (StrongMarkov.phr p β) =
        A.part (u + (v - u) * α) (u + (v - u) * β) := by
    intro α hα β hβ hab
    rw [hraw, StrongMarkov.part_ofRaw hL hα hβ hab]
    refine N1_2.ofFun_congr fun s hs => ?_
    have hmem : α + (β - α) * s ∈ unitInterval := by
      constructor
      · nlinarith [hα.1, hs.1]
      · nlinarith [hβ.2, hs.2]
    rw [projIcc_of_mem zero_le_one hmem]
    show A.run (u + (v - u) * (α + (β - α) * s)) = _
    congr 1
    ring
  have hrun : ∀ α ∈ unitInterval, (A.part u v).run (StrongMarkov.phr p α) = A.run (u + (v - u) * α) := by
    intro α hα
    have := congrArg Curve.start (hpart α hα α hα le_rfl)
    rwa [N1_1J.part_start, N1_1J.part_start] at this
  refine ⟨StrongMarkov.phr p, StrongMarkov.phr_zero hL, StrongMarkov.phr_one hL,
    StrongMarkov.monotone_phr p, StrongMarkov.phr_mem p, fun y hy => ?_, hrun, hpart⟩
  refine intermediate_value_Icc zero_le_one (StrongMarkov.continuous_phr p).continuousOn ?_
  rw [StrongMarkov.phr_zero hL, StrongMarkov.phr_one hL]
  exact hy

/-- The clock of a part of a simple curve is strictly increasing. -/
theorem simple_clock {A : Curve} (hA : A.Simple) {u v : ℝ} (hu : u ∈ unitInterval) (hv : v ∈ unitInterval)
    (huv : u < v) :
    ∃ φ : ℝ → ℝ, φ 0 = 0 ∧ φ 1 = 1 ∧ StrictMonoOn φ unitInterval ∧ (∀ α, φ α ∈ unitInterval) ∧
      SurjOn φ unitInterval unitInterval ∧
      (∀ α ∈ unitInterval, (A.part u v).run (φ α) = A.run (u + (v - u) * α)) ∧
      ∀ α ∈ unitInterval, ∀ β ∈ unitInterval, α ≤ β →
        (A.part u v).part (φ α) (φ β) = A.part (u + (v - u) * α) (u + (v - u) * β) := by
  have hm : ∀ α ∈ unitInterval, u + (v - u) * α ∈ unitInterval := fun α hα => by
    constructor
    · nlinarith [hu.1, hα.1]
    · nlinarith [hv.2, hα.2]
  have hne : A.run v ≠ A.run u := fun h => huv.ne' (hA hv hu h)
  obtain ⟨φ, h0, h1, hmono, hmem, hsurj, hrun, hpart⟩ := part_clock A hu hv hne
  refine ⟨φ, h0, h1, fun α hα β hβ hab => ?_, hmem, hsurj, hrun, hpart⟩
  refine lt_of_le_of_ne (hmono hab.le) fun h => ?_
  have e1 := hrun α hα
  rw [h, hrun β hβ] at e1
  have := hA (hm β hβ) (hm α hα) e1
  exact hab.ne' (mul_left_cancel₀ (sub_ne_zero.2 huv.ne') (add_left_cancel this))

/-- A part of a simple curve from an earlier to a later time is simple. -/
theorem simple_part {A : Curve} (hA : A.Simple) {u v : ℝ} (hu : u ∈ unitInterval) (hv : v ∈ unitInterval)
    (huv : u < v) : (A.part u v).Simple := by
  obtain ⟨φ, -, -, -, -, hsurj, hrun, -⟩ := simple_clock hA hu hv huv
  intro s hs t ht h
  obtain ⟨α, hα, rfl⟩ := hsurj hs
  obtain ⟨β, hβ, rfl⟩ := hsurj ht
  rw [hrun α hα, hrun β hβ] at h
  have hm : ∀ γ ∈ unitInterval, u + (v - u) * γ ∈ unitInterval := fun γ hγ => by
    constructor
    · nlinarith [hu.1, hγ.1]
    · nlinarith [hv.2, hγ.2]
  have := hA (hm α hα) (hm β hβ) h
  rw [mul_left_cancel₀ (sub_ne_zero.2 huv.ne') (add_left_cancel this)]

/-- A part of a subarc is a subarc. The hypothesis and the conclusion are `Curve.subarc` written out. -/
theorem subarc_part {A R : Curve} (hA : A.Simple) {a b x y : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    (hax : a ≤ x) (hxy : x < y) (hyb : y ≤ b)
    (hR : ∃ p ∈ unitInterval, ∃ q ∈ Icc p 1, R.part p q = A.part a b) :
    ∃ p ∈ unitInterval, ∃ q ∈ Icc p 1, R.part p q = A.part x y := by
  obtain ⟨p, hp, q, hq, he⟩ := hR
  have hab : a < b := (hax.trans_lt hxy).trans_le hyb
  have haI : a ∈ unitInterval := ⟨ha, hab.le.trans hb⟩
  have hbI : b ∈ unitInterval := ⟨ha.trans hab.le, hb⟩
  have hqI : q ∈ unitInterval := ⟨hp.1.trans hq.1, hq.2⟩
  obtain ⟨φ, -, -, hstrict, hmem, -, -, hpart⟩ := simple_clock hA haI hbI hab
  have hba : 0 < b - a := sub_pos.2 hab
  have hα : (x - a) / (b - a) ∈ unitInterval :=
    ⟨div_nonneg (sub_nonneg.2 hax) hba.le, (div_le_one hba).2 (by linarith)⟩
  have hβ : (y - a) / (b - a) ∈ unitInterval :=
    ⟨div_nonneg (by linarith) hba.le, (div_le_one hba).2 (by linarith)⟩
  have hαβ : (x - a) / (b - a) < (y - a) / (b - a) := div_lt_div_of_pos_right (by linarith) hba
  have key := hpart _ hα _ hβ hαβ.le
  rw [mul_div_cancel₀ _ hba.ne', mul_div_cancel₀ _ hba.ne', add_sub_cancel, add_sub_cancel] at key
  -- the ends of the subarc of `R` differ
  have hne : R.run q ≠ R.run p := by
    intro h
    have h1 := congrArg Curve.start he
    have h2 := congrArg Curve.finish he
    rw [N1_1J.part_start, N1_1J.part_start] at h1
    rw [N1_1J.part_finish, N1_1J.part_finish, h, h1] at h2
    exact hab.ne (hA haI hbI h2)
  obtain ⟨χ, -, -, hmono, -, hsurj, -, hpart'⟩ := part_clock R hp hqI hne
  obtain ⟨α', hα', e1⟩ := hsurj (hmem ((x - a) / (b - a)))
  obtain ⟨β', hβ', e2⟩ := hsurj (hmem ((y - a) / (b - a)))
  have hlt : α' < β' := by
    by_contra h
    have := hmono (not_lt.1 h)
    rw [e1, e2] at this
    exact absurd (hstrict hα hβ hαβ) (not_lt.2 this)
  have key' := hpart' α' hα' β' hβ' hlt.le
  rw [e1, e2, he, key] at key'
  refine ⟨p + (q - p) * α', ⟨?_, ?_⟩, p + (q - p) * β', ⟨?_, ?_⟩, key'.symm⟩
  · nlinarith [hp.1, hq.1, hα'.1]
  · nlinarith [hq.1, hq.2, hα'.2]
  · nlinarith [hq.1, hlt.le]
  · nlinarith [hq.1, hq.2, hβ'.2]

end IGBlueprint.Lib.N79_1PrefixLine
