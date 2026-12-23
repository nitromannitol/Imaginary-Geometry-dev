import IGBlueprint.Lib.N63_9FinDefs
import IGBlueprint.Lib.N62_7FinFac
import IGBlueprint.Lib.N7_3FinJoin
import IGBlueprint.Lib.N62_5FinEnd

/-!
# Node 63.9: the visits of the landing point

`join_clock`, `tail_clock`: the runs of a joined curve. `only_zero`: a good chord comes to the landing point at its start only.
`onceStep`, `twiceStep`, `apartStep`: the three deterministic steps on the completed curves.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N63_9Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (Slit Good Clk exists_clocked map_clock place_facts width_pos turn_entry entry_real nearLen)
open IGBlueprint.Lib.N59_2Fin (hf)

/-- The runs of a joined curve. -/
theorem join_clock {a b : Curve} (h : a.finish = b.start) :
    ∃ φ, Clk φ ∧ ∀ u ∈ Icc (0:ℝ) 1, (a.join b).run (φ u) = if u ≤ 1/2 then a.run (2*u) else b.run (2*u-1) := by
  have hc : Continuous fun u : ℝ => if u ≤ 1/2 then a.run (2*u) else b.run (2*u-1) := by
    refine Continuous.if_le ((N17_2Window.continuous_run a).comp (by fun_prop)) ((N17_2Window.continuous_run b).comp (by fun_prop))
      continuous_id continuous_const fun u hu => ?_
    rw [show u = 1/2 from hu, show (2:ℝ) * (1/2) = 1 by norm_num, sub_self]; exact h
  obtain ⟨φ, hφ⟩ := exists_clocked hc.continuousOn
  exact ⟨φ, hφ.toClk, hφ.run⟩

/-- The visits of the joint, when each part is there only at the joint. -/
structure Tail (A : Curve) (x : Sph) (T : ℝ) (R : ℝ → Sph) : Prop where
  mem : T ∈ Icc (0:ℝ) 1
  only : ∀ t ∈ Icc (0:ℝ) 1, A.run t = x ↔ t = T
  lt : T < 1
  near : ∀ s₀ ∈ Ioc (0:ℝ) 1, ∃ t₀ ∈ Ioc T 1, ∀ t ∈ Ioo T t₀, ∃ s ∈ Ioo 0 s₀, A.run t = R s

/-- **The end of a joined curve**: right after the joint it runs along the start of the image of `c`. -/
theorem tail_clock {a c : Curve} {P : SphereMap} {x : Sph} (hc : c.Simple) (hP : ContinuousOn P c.trace) (hx : a.finish = x)
    (h0 : P (c.run 0) = x) (ha : ∀ t ∈ Icc (0:ℝ) 1, a.run t = x → t = 1) (hb : ∀ s ∈ Icc (0:ℝ) 1, P (c.run s) = x → s = 0) :
    ∃ T, Tail (a.join (c.map P)) x T fun s => P (c.run s) := by
  obtain ⟨ψ, hψ, hrun⟩ := map_clock hc hP
  have i0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hs : (c.map P).start = x := by
    have := hrun 0 i0; rw [hψ.zero, h0] at this; exact this
  obtain ⟨φ, hφ, hj⟩ := join_clock (hx.trans hs.symm)
  have im : (1/2:ℝ) ∈ Icc (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩
  -- the visits before the change of clock
  have key : ∀ u ∈ Icc (0:ℝ) 1, (a.join (c.map P)).run (φ u) = x → u = 1/2 ∨ ∃ s, ψ s = 2*u-1 ∧ s = 0 := by
    intro u hu h
    rw [hj u hu] at h
    split_ifs at h with h1
    · have := ha (2*u) ⟨by linarith [hu.1], by linarith⟩ h
      exact .inl (by linarith)
    · obtain ⟨s, hs1, hs2⟩ := hψ.surj (show 2*u-1 ∈ Icc (0:ℝ) 1 from ⟨by linarith, by linarith [hu.2]⟩)
      rw [← hs2, hrun s hs1] at h
      exact .inr ⟨s, hs2, hb s hs1 h⟩
  have key' : ∀ u ∈ Icc (0:ℝ) 1, (a.join (c.map P)).run (φ u) = x → u = 1/2 := fun u hu h => by
    rcases key u hu h with h1 | ⟨s, h1, h2⟩
    · exact h1
    · rw [h2, hψ.zero] at h1; linarith
  have hT : (a.join (c.map P)).run (φ (1/2)) = x := by
    rw [hj _ im, ite_eq_left le_rfl, show (2:ℝ) * (1/2) = 1 by norm_num]; exact hx
  have only : ∀ t ∈ Icc (0:ℝ) 1, (a.join (c.map P)).run t = x ↔ t = φ (1/2) := fun t ht => by
    constructor
    · intro h
      obtain ⟨u, hu, rfl⟩ := hφ.surj ht
      rw [key' u hu h]
    · rintro rfl; exact hT
  have hlt : ∀ u ∈ Ioc (1/2:ℝ) 1, φ (1/2) < φ u := fun u hu => by
    have hu' : u ∈ Icc (0:ℝ) 1 := ⟨by linarith [hu.1], hu.2⟩
    refine lt_of_le_of_ne (hφ.mono im hu' hu.1.le) fun he => ?_
    have := key' u hu' ((only _ (hφ.maps hu')).2 he.symm)
    linarith [hu.1]
  refine ⟨φ (1/2), hφ.maps im, only, ?_, fun s₀ hs₀ => ?_⟩
  · have := hlt 1 ⟨by norm_num, le_rfl⟩; rwa [hφ.one] at this
  have hs' : s₀ ∈ Icc (0:ℝ) 1 := ⟨hs₀.1.le, hs₀.2⟩
  have hψ0 : 0 < ψ s₀ := by
    refine lt_of_le_of_ne (hψ.maps hs').1 fun h => ?_
    have h1 := hrun s₀ hs'
    rw [← h, ← hψ.zero, hrun 0 i0, h0] at h1
    exact hs₀.1.ne' (hb s₀ hs' h1.symm)
  have hu₀ : (1 + ψ s₀)/2 ∈ Ioc (1/2:ℝ) 1 := ⟨by linarith, by linarith [(hψ.maps hs').2]⟩
  have hu₀' : (1 + ψ s₀)/2 ∈ Icc (0:ℝ) 1 := ⟨by linarith [hu₀.1], hu₀.2⟩
  refine ⟨φ ((1 + ψ s₀)/2), ⟨hlt _ hu₀, (hφ.maps hu₀').2⟩, fun t ht => ?_⟩
  obtain ⟨u, hu, rfl⟩ := hφ.surj (show t ∈ Icc (0:ℝ) 1 from ⟨(hφ.maps im).1.trans ht.1.le, ht.2.le.trans (hφ.maps hu₀').2⟩)
  have h1 : 1/2 < u := by
    by_contra hn; exact absurd (hφ.mono hu im (not_lt.1 hn)) (not_le.2 ht.1)
  have h2 : u < (1 + ψ s₀)/2 := by
    by_contra hn; exact absurd (hφ.mono hu₀' hu (not_lt.1 hn)) (not_le.2 ht.2)
  obtain ⟨s, hs1, hs2⟩ := hψ.surj (show 2*u-1 ∈ Icc (0:ℝ) 1 from ⟨by linarith, by linarith [hu.2]⟩)
  refine ⟨s, ⟨lt_of_le_of_ne hs1.1 fun h => ?_, ?_⟩, ?_⟩
  · rw [← h, hψ.zero] at hs2; linarith
  · by_contra hn
    have := hψ.mono hs' hs1 (not_lt.1 hn)
    rw [hs2] at this; linarith
  · rw [hj u hu, ite_eq_right (not_le.2 h1), ← hs2, hrun s hs1]

/-- One visit. -/
theorem Tail.one {A : Curve} {x : Sph} {T : ℝ} {R : ℝ → Sph} (h : Tail A x T R) : A.visits x = 1 := by
  have : A.times x = {T} := by
    ext t
    exact ⟨fun ht => (h.only t ht.1).1 ht.2, fun ht => by rw [mem_singleton_iff.1 ht]; exact ⟨h.mem, (h.only T h.mem).2 rfl⟩⟩
  unfold Curve.visits; rw [this, encard_singleton]

/-- Two visits with another point in between. -/
def Two (c : Curve) (x : Sph) : Prop := ∃ s ∈ Icc (0:ℝ) 1, ∃ r ∈ Icc (0:ℝ) 1, ∃ t ∈ Icc (0:ℝ) 1, s < r ∧ r < t ∧
  c.run s = x ∧ c.run r ≠ x ∧ c.run t = x

theorem Two.visits {c : Curve} {x : Sph} (h : Two c x) : 2 ≤ c.visits x := by
  obtain ⟨s, hs, r, -, t, ht, h1, h2, h3, -, h4⟩ := h
  have hne : s ≠ t := (h1.trans h2).ne
  rw [show (2 : ℕ∞) = ({s, t} : Set ℝ).encard from (encard_pair hne).symm]
  refine encard_le_encard ?_
  rintro y (rfl | hy)
  · exact ⟨hs, h3⟩
  · rw [mem_singleton_iff.1 hy]; exact ⟨ht, h4⟩

/-- Three times before a change of clock. -/
theorem two_clock {c : Curve} {x : Sph} {φ : ℝ → ℝ} (h : Clk φ) {s r t : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (hr : r ∈ Icc (0:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) 1) (h1 : s ≤ r) (h2 : r ≤ t) (a1 : c.run (φ s) = x) (a2 : c.run (φ r) ≠ x) (a3 : c.run (φ t) = x) : Two c x :=
  ⟨φ s, h.maps hs, φ r, h.maps hr, φ t, h.maps ht, lt_of_le_of_ne (h.mono hs hr h1) fun e => a2 (e ▸ a1),
    lt_of_le_of_ne (h.mono hr ht h2) fun e => a2 (e ▸ a3), a1, a2, a3⟩

/-- A loop after a first part. -/
theorem two_loop {a b : Curve} {x : Sph} (ha : a.finish = x) (hb : b.start = x) (hb' : b.finish = x) {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1)
    (h : b.run r ≠ x) : Two (a.join b) x := by
  obtain ⟨φ, hφ, hj⟩ := join_clock (ha.trans hb.symm)
  have hr0 : 0 < r := lt_of_le_of_ne hr.1 fun e => h (e ▸ hb)
  have im : (1/2:ℝ) ∈ Icc (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have ir : (1+r)/2 ∈ Icc (0:ℝ) 1 := ⟨by linarith, by linarith [hr.2]⟩
  have i1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine two_clock hφ im ir i1 (by linarith) ir.2 ?_ ?_ ?_
  · rw [hj _ im, ite_eq_left le_rfl, show (2:ℝ) * (1/2) = 1 by norm_num]; exact ha
  · rw [hj _ ir, ite_eq_right (by linarith), show 2 * ((1+r)/2) - 1 = r by ring]; exact h
  · rw [hj _ i1, ite_eq_right (by norm_num), show (2:ℝ) * 1 - 1 = 1 by norm_num]; exact hb'

/-- The visits of the first part stay. -/
theorem Two.join {a b : Curve} {x : Sph} (h : Two a x) (hab : a.finish = b.start) : Two (a.join b) x := by
  obtain ⟨φ, hφ, hj⟩ := join_clock hab
  obtain ⟨s, hs, r, hr, t, ht, h1, h2, h3, h4, h5⟩ := h
  have hh : ∀ y ∈ Icc (0:ℝ) 1, y/2 ∈ Icc (0:ℝ) 1 ∧ (a.join b).run (φ (y/2)) = a.run y := fun y hy => by
    have h : y/2 ∈ Icc (0:ℝ) 1 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
    refine ⟨h, ?_⟩
    rw [hj _ h, ite_eq_left (by linarith [hy.2]), show 2 * (y/2) = y by ring]
  refine two_clock hφ (hh s hs).1 (hh r hr).1 (hh t ht).1 (by linarith) (by linarith) ?_ ?_ ?_
  · rw [(hh s hs).2]; exact h3
  · rw [(hh r hr).2]; exact h4
  · rw [(hh t ht).2]; exact h5

end IGBlueprint.Lib.N63_9Fin
