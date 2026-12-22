import IGBlueprint.Lib.N17_3FinClock
import IGBlueprint.Lib.N17_1FinProd

/-!
# Node 17.3: positions on the floor of the strip

`pos` orders the floor `[-1,∞]` of the strip. The positive ray visits it in this order (`ray_order`), the chart of
the future keeps the order (`undo_order`) and the reflection of the strip reverses it (`pos_sm`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N17_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N15_8Fin

local notation "I" => unitInterval

/-- The position on the floor. -/
def pos (z : Sph) : ℝ := z.elim 0 fun w : ℂ => -(w.re + 2)⁻¹

theorem pos_pole : pos pole = 0 := rfl

theorem pos_real (x : ℝ) : pos (realPt x) = -(x + 2)⁻¹ := by
  show -((x : ℂ).re + 2)⁻¹ = _
  rw [Complex.ofReal_re]

theorem pos_zero : pos (pt 0) = -(1/2) := by
  rw [N15_8Fin.pt_zero', pos_real]; norm_num

theorem pos_neg {x : ℝ} (hx : -1 ≤ x) : pos (realPt x) < 0 := by
  rw [pos_real]; exact neg_lt_zero.2 (inv_pos.2 (by linarith))

theorem pos_le_iff {x y : ℝ} (hx : -1 ≤ x) (hy : -1 ≤ y) : pos (realPt x) ≤ pos (realPt y) ↔ x ≤ y := by
  rw [pos_real, pos_real, neg_le_neg_iff, inv_le_inv₀ (by linarith) (by linarith)]
  exact add_le_add_iff_right 2

/-- The floor of the strip. -/
def Floor : Set Sph := insert pole (realPt '' Ici (-1))

theorem sm_floor {z : Sph} (hz : z ∈ Floor) : stripMirror z ∈ Floor := by
  rcases hz with rfl | ⟨x, hx, rfl⟩
  · rw [sm_pole]; exact Or.inr ⟨-1, mem_Ici.2 le_rfl, rfl⟩
  · rcases (show -1 ≤ x from hx).eq_or_lt with h | h
    · rw [← h, sm_mark]; exact Or.inl rfl
    · rw [sm_real h.ne']
      have : 0 < (x + 1)⁻¹ := inv_pos.2 (by linarith)
      exact Or.inr ⟨_, mem_Ici.2 (by linarith), rfl⟩

/-- **The reflection reverses the floor.** -/
theorem pos_sm {z : Sph} (hz : z ∈ Floor) : pos (stripMirror z) = -1 - pos z := by
  rcases hz with rfl | ⟨x, hx, rfl⟩
  · rw [sm_pole, pos_real, pos_pole]; norm_num
  · rcases (show -1 ≤ x from hx).eq_or_lt with h | h
    · rw [← h, sm_mark, pos_real, pos_pole]; norm_num
    · rw [sm_real h.ne', pos_real, pos_real]
      have h1 : x + 1 ≠ 0 := by linarith
      have h2 : x + 2 ≠ 0 := by linarith
      have h3 : (x + 1)⁻¹ - 1 + 2 = (x + 2) / (x + 1) := by field_simp; ring
      rw [h3, inv_div]
      field_simp
      ring

/-! ### The positive ray -/

/-- The parametrization of the ray. -/
def rayq (t : ℝ) : Sph := if t < 1 then realPt (Side.right.sign * t / (1 - t)) else pole

theorem rayq_pos {t : ℝ} (ht : t ∈ I) : pos (rayq t) = -(1 - t) / (2 - t) := by
  unfold rayq
  split_ifs with h
  · rw [pos_real]
    have h1 : 1 - t ≠ 0 := by linarith
    have h2 : 2 - t ≠ 0 := by linarith
    have h3 : Side.right.sign * t / (1 - t) + 2 = (2 - t) / (1 - t) := by
      show 1 * t / (1 - t) + 2 = _
      field_simp; ring
    rw [h3, inv_div, neg_div]
  · have : t = 1 := le_antisymm ht.2 (not_lt.1 h)
    rw [this, pos_pole]; norm_num

theorem rayq_le {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) : pos (rayq s) ≤ pos (rayq t) ↔ s ≤ t := by
  have h1 : 0 < 2 - s := by linarith [hs.2]
  have h2 : 0 < 2 - t := by linarith [ht.2]
  rw [rayq_pos hs, rayq_pos ht, div_le_div_iff₀ h1 h2]
  constructor <;> intro h <;> nlinarith

theorem rayq_cont : ContinuousOn rayq I := N14_1.continuousOn_rayFun .right

/-- **The ray visits its points in the order of their positions.** -/
theorem ray_order {x y : Sph} (hx : x ∈ (alongRay .right).trace) (hy : y ∈ (alongRay .right).trace) :
    (alongRay .right).precedes x y ↔ pos x ≤ pos y := by
  obtain ⟨φ, hφ⟩ := clocked_fun rayq_cont
  change Clocked (alongRay .right) rayq φ at hφ
  have key : ∀ z ∈ (alongRay .right).trace, ∃ s ∈ I, rayq s = z ∧ (alongRay .right).firstTime {z} = φ s := by
    rintro z ⟨r, hr, rfl⟩
    obtain ⟨s, hs, rfl⟩ := hφ.surj hr
    refine ⟨s, hs, (hφ.run s hs).symm, hφ.first hs (hφ.run s hs).symm fun u hu he => ?_⟩
    rw [hφ.run s hs] at he
    exact (rayq_le hs hu).1 (by rw [he])
  obtain ⟨s, hs, rfl, e1⟩ := key x hx
  obtain ⟨t, ht, rfl, e2⟩ := key y hy
  rw [rayq_le hs ht, Curve.precedes, e1, e2]
  refine ⟨fun h => ?_, fun h => ⟨hx, hy, hφ.mono hs ht h⟩⟩
  by_contra hn
  refine absurd h.2.2 (not_le.2 (hφ.lt_of ht hs (not_le.1 hn) fun he => hn ?_))
  exact (rayq_le hs ht).1 (by rw [he])

theorem ray_floor {x : Sph} (hx : x ∈ (alongRay .right).trace) : x ∈ Floor ∧ pos (pt 0) ≤ pos x := by
  rw [N7_3Fin.alongRay_trace] at hx
  rcases hx with rfl | ⟨s, hs, rfl⟩
  · exact ⟨Or.inl rfl, by rw [pos_zero, pos_pole]; norm_num⟩
  · have h1 : (0 : ℝ) ≤ s := by have : (0 : ℝ) ≤ 1 * s := hs; linarith
    refine ⟨Or.inr ⟨s, mem_Ici.2 (by linarith), rfl⟩, ?_⟩
    rw [N15_8Fin.pt_zero', pos_le_iff (by norm_num) (by linarith)]; exact h1

/-! ### The chart of the future -/

/-- **The chart of the future is increasing on the ray.** -/
theorem undo_order {a : Arms} (h : landed a.1) {x y : Sph} (hx : x ∈ (alongRay .right).trace)
    (hy : y ∈ (alongRay .right).trace) :
    (pos (undo a x) ≤ pos (undo a y) ↔ pos x ≤ pos y) ∧ undo a x ∈ Floor ∧ pos (undo a x) ≤ pos (pt 0) := by
  obtain ⟨T, hT, hmono, h1⟩ := (exists_inc h).climb
  have hp : undo a pole = pt 0 := (undo_facts h).2.2.2.2
  have hr : ∀ s : ℝ, 0 ≤ s → undo a (realPt s) = realPt (T (s + 1)) ∧ -1 ≤ T (s + 1) ∧ T (s + 1) < 0 := by
    intro s hs
    have h2 : (0 : ℝ) < s + 1 := by linarith
    refine ⟨?_, ?_, (hT _ h2).2⟩
    · show incomingChart a.1 (up (realPt s)) = _
      rw [up_real, (hT _ h2).1]
    · rw [← h1]; exact hmono.monotoneOn (mem_Ioi.2 one_pos) h2 (by linarith)
  have hz : pt 0 = realPt 0 := N15_8Fin.pt_zero'
  rw [N7_3Fin.alongRay_trace] at hx hy
  have hs0 : ∀ {s : ℝ}, s ∈ {x | 0 ≤ Side.right.sign * x} → 0 ≤ s := fun {s} hs => by
    have : (0 : ℝ) ≤ 1 * s := hs
    linarith
  have hfl : undo a x ∈ Floor ∧ pos (undo a x) ≤ pos (pt 0) := by
    rcases hx with rfl | ⟨s, hs, rfl⟩
    · rw [hp, hz]; exact ⟨Or.inr ⟨0, mem_Ici.2 (by norm_num), rfl⟩, le_rfl⟩
    · obtain ⟨e, h2, h3⟩ := hr s (hs0 hs)
      rw [e, hz, pos_le_iff h2 (by norm_num)]
      exact ⟨Or.inr ⟨_, mem_Ici.2 h2, rfl⟩, h3.le⟩
  refine ⟨?_, hfl⟩
  rcases hx with rfl | ⟨s, hs, rfl⟩ <;> rcases hy with rfl | ⟨t, ht, rfl⟩
  · simp
  · obtain ⟨e, h2, h3⟩ := hr t (hs0 ht)
    rw [hp, e, hz, pos_le_iff (by norm_num) h2, pos_pole]
    exact ⟨fun h => absurd h (not_le.2 h3), fun h => absurd h (not_le.2 (pos_neg (by linarith [hs0 ht])))⟩
  · obtain ⟨e, h2, h3⟩ := hr s (hs0 hs)
    rw [hp, e, hz, pos_le_iff h2 (by norm_num), pos_pole]
    exact ⟨fun _ => (pos_neg (by linarith [hs0 hs])).le, fun _ => h3.le⟩
  · obtain ⟨e, h2, h3⟩ := hr s (hs0 hs)
    obtain ⟨e', h2', h3'⟩ := hr t (hs0 ht)
    rw [e, e', pos_le_iff h2 h2', pos_le_iff (by linarith [hs0 hs]) (by linarith [hs0 ht]),
      hmono.le_iff_le (show 0 < s + 1 by linarith [hs0 hs]) (show 0 < t + 1 by linarith [hs0 ht])]
    exact add_le_add_iff_right 1

end IGBlueprint.Lib.N17_3Fin
