import IGBlueprint.Lib.N79_1RulPstValSid
import IGBlueprint.Lib.N48_3FinKrn
import IGBlueprint.Lib.N79_1PosLanRib

/-!
# `ValueStep`: the driving value is a function of the stop

`tip_unique`: two paths with the same piece have the same driving value at its end. `stopVal D C` is this value for the stop `C` in the disk `D`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N79_1RulPstVal

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_4Fin IGBlueprint.Lib.N29_8Fin IGBlueprint.Lib.N79_1Rul
open IGBlueprint.Lib.N79_1RulMov IGBlueprint.Lib.N79_1RulPst
open IGBlueprint.Lib.N79_1RulWst (runTo)

variable {X X' : HalfPath} {t t' : ℝ≥0} {d d' : ℝ≥0 → ℝ}

theorem runTo_trace (hX : X.valid) (t : ℝ≥0) : (runTo X t).trace = pt '' X.track t := by
  rw [runTo_coe, N5_2.trace_ofFun (runTo_cont hX t).continuousOn]
  ext z
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨_, ⟨(t * u).toNNReal, ⟨zero_le, ?_⟩, rfl⟩, rfl⟩
    rw [Real.toNNReal_le_iff_le_coe]
    exact mul_le_of_le_one_right t.2 hu.2
  · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    rcases eq_or_ne t 0 with h | h
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      have h1 : s = 0 := le_antisymm (h ▸ hs.2) zero_le
      show pt (X.η (t * 0 : ℝ).toNNReal) = _
      rw [mul_zero, Real.toNNReal_zero, h1]
    · have h1 : (0 : ℝ) < t := NNReal.coe_pos.2 (pos_iff_ne_zero.2 h)
      refine ⟨s / t, ⟨by positivity, (div_le_one h1).2 hs.2⟩, ?_⟩
      show pt (X.η (t * (s / t) : ℝ).toNNReal) = _
      rw [mul_div_cancel₀ _ h1.ne', Real.toNNReal_coe]

theorem runTo_finish (hX : X.valid) (t : ℝ≥0) : (runTo X t).finish = pt (X.η t) := by
  rw [runTo_coe, (N79_1PosLan.run_of (runTo_cont hX t).continuousOn).2.1]
  simp

theorem edge_congr (h : X.track t = X'.track t') (e : Side) : X.edge e t = X'.edge e t' :=
  (N44_2Fin.data_congr h).2.2.2.2.1 e

/-- **The end of the piece fixes the driving value.** -/
theorem tip_unique (hO : PathOrder) (ha : X.valid) (hi : Function.Injective X.η) (hd : X.driven d) (ht : 0 < t) (ha' : X'.valid)
    (hi' : Function.Injective X'.η) (hd' : X'.driven d') (ht' : 0 < t') (e : runTo X t = runTo X' t') : d t = d' t' := by
  have htr : X.track t = X'.track t' := OnePoint.coe_injective.image_injective (by
    show pt '' _ = pt '' _
    rw [← runTo_trace ha, ← runTo_trace ha', e])
  have hη : X.η t = X'.η t' := OnePoint.coe_injective (by
    show pt _ = pt _
    rw [← runTo_finish ha, ← runTo_finish ha', e])
  have hF : Fi X t = Fi X' t' := by unfold Fi; rw [(N48_3Fin.data_congr' htr).1]
  have m := driven_mem ha hi hd t
  have m' := driven_mem ha' hi' hd' t'
  have w1 := tip_eq ha hi hd t
  have w2 : Fi X t (d' t') = X.η t := by rw [hF, tip_eq ha' hi' hd' t', hη]
  rw [← edge_congr htr, ← edge_congr htr] at m'
  -- both are edges, or they agree
  have k1 : d' t' ∈ Ioo (X.edge .left t) (X.edge .right t) → d t = d' t' := fun h => by
    by_contra hne
    obtain ⟨s, hs, h1⟩ := (hO X d t ha hi hd ht).1 _ h (Ne.symm hne)
    rw [w2] at h1
    exact hs.2.ne (hi h1).symm
  have k2 : d t ∈ Ioo (X.edge .left t) (X.edge .right t) → d t = d' t' := fun h => by
    by_contra hne
    rw [edge_congr htr, edge_congr htr] at h
    obtain ⟨s, hs, h1⟩ := (hO X' d' t' ha' hi' hd' ht').1 _ h hne
    rw [← hF, w1, hη] at h1
    exact hs.2.ne (hi' h1).symm
  have hE : ∀ e : Side, Fi X t (X.edge e t) = ((e.sign * X.extent e t : ℝ) : ℂ) := fun e => Fi_edge ha
  have key : Fi X t (X.edge .left t) = X.η t → Fi X t (X.edge .right t) = X.η t → False := fun h1 h2 => by
    rw [hE] at h1 h2
    have h3 := Complex.ofReal_injective (h1.trans h2.symm)
    simp only [Side.sign] at h3
    have h4 := extent_nonneg ha .left t
    have h5 := extent_nonneg ha .right t
    have h6 : X.extent .right t = 0 := by linarith
    simp only [h6, Side.sign, mul_zero, Complex.ofReal_zero] at h2
    exact ht.ne (hi (ha.2.1.trans h2))
  by_cases hm : d t ∈ Ioo (X.edge .left t) (X.edge .right t)
  · exact k2 hm
  by_cases hm' : d' t' ∈ Ioo (X.edge .left t) (X.edge .right t)
  · exact k1 hm'
  have ends : ∀ v : ℝ, v ∈ Icc (X.edge .left t) (X.edge .right t) → v ∉ Ioo (X.edge .left t) (X.edge .right t) → v = X.edge .left t ∨ v = X.edge .right t :=
    fun v h1 h2 => by
      rcases h1.1.eq_or_lt with h3 | h3
      · exact Or.inl h3.symm
      · exact Or.inr (le_antisymm h1.2 (not_lt.1 fun h4 => h2 ⟨h3, h4⟩))
  rcases ends _ m hm with a | a <;> rcases ends _ m' hm' with b | b
  · rw [a, b]
  · exact (key (by rw [← a]; exact w1) (by rw [← b]; exact w2)).elim
  · exact (key (by rw [← b]; exact w2) (by rw [← a]; exact w1)).elim
  · rw [a, b]

/-- `v` is the driving value of the stop `C` in the disk `D`. -/
def IsVal (D : Chamber) (C : Curve) (v : ℝ) : Prop :=
  ∃ (X : HalfPath) (t : ℝ≥0) (d : ℝ≥0 → ℝ), X.valid ∧ Function.Injective X.η ∧ X.driven d ∧ onward D C = (runTo X t).map D.chart ∧ v = d t

/-- The driving value of a stop. -/
def stopVal (D : Chamber) (C : Curve) : ℝ := if H : ∃ v, IsVal D C v then H.choose else 0

theorem stopVal_eq (hO : PathOrder) {D : Chamber} (hD : D.marked) {C : Curve}
    (h0 : ∀ (X : HalfPath) (t : ℝ≥0), X.valid → Function.Injective X.η → onward D C = (runTo X t).map D.chart → 0 < t)
    (ha : X.valid) (hi : Function.Injective X.η) (hd : X.driven d) (e : onward D C = (runTo X t).map D.chart) : stopVal D C = d t := by
  have H : ∃ v, IsVal D C v := ⟨_, X, t, d, ha, hi, hd, e, rfl⟩
  unfold stopVal
  rw [dite_eq_left H]
  obtain ⟨X', t', d', ha', hi', hd', e', h1⟩ := H.choose_spec
  rw [h1]
  refine tip_unique hO ha' hi' hd' (h0 X' t' ha' hi' e') ha hi hd (h0 X t ha hi e) ?_
  rw [← back_eq hD ha' e', ← back_eq hD ha e]

end IGBlueprint.Lib.N79_1RulPstVal
