import IGBlueprint.Lib.N72_3FinGlu
import IGBlueprint.Lib.N64_8FinBnd

/-!
# Node 72.3: the clock of the whole path

`whole X Y E`: the old path and then the image of the path from the root. `Two`: it runs through the old path up to `θ` and through the image from `θ` on.
`Pair.bkA`: the joined walks run backwards on it.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal

namespace IGBlueprint.Lib.N72_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (Seen exists_seen mem0 mem1 run_mem first_run disk_closed edge_times prec_iff)
open IGBlueprint.Lib.N57_2Fin (Rest rim_of of_rim band_closed)
open IGBlueprint.Lib.N60_4Fin (ft Bk ft_inj ft_mem)
open IGBlueprint.Lib.N64_6Fin (Dn dn_of_back join_rest)
open IGBlueprint.Lib.N64_5Fin

local notation "I" => unitInterval

/-- The whole path. -/
def whole (X Y : Curve) (E : SphereMap) : Curve := X.join (Y.map E)

/-- The clock of the whole path. -/
structure Two (A X Y : Curve) (E : SphereMap) (θ : ℝ) : Prop where
  mem : θ ∈ Ioo (0 : ℝ) 1
  old : ∃ τ, Rest A X 0 θ τ
  new : ∃ τ σ, Rest A (Y.map E) θ 1 τ ∧ Seen Y (Y.map E) E σ

theorem ft_le {A : Curve} {s : ℝ} (hs : s ∈ I) : ft A (A.run s) ≤ s := N4_1.firstTime_le hs rfl

namespace Two

variable {A X Y : Curve} {E : SphereMap} {θ s : ℝ} {z w : Sph} (h : Two A X Y E θ)
include h

theorem subX (hz : z ∈ X.trace) : z ∈ A.trace := by obtain ⟨τ, r⟩ := h.old; exact r.trace_sub hz
theorem subY (hw : w ∈ Y.trace) : E w ∈ A.trace := by
  obtain ⟨τ, σ, r, hσ⟩ := h.new; exact r.trace_sub (hσ.trace ▸ mem_image_of_mem _ hw)

theorem ft_old (hz : z ∈ X.trace) : ft A z ∈ Icc 0 θ := by
  obtain ⟨τ, r⟩ := h.old
  rw [r.trace] at hz
  obtain ⟨t, ht, he⟩ := hz
  exact ⟨(ft_mem _ _).1, (N4_1.firstTime_le (r.sub ht) he).trans ht.2⟩

theorem ft_new (hz : z ∈ A.trace) (hn : z ∉ X.trace) : θ < ft A z := by
  obtain ⟨τ, r⟩ := h.old
  by_contra h1
  exact hn (r.mem_trace hz ⟨(ft_mem _ _).1, not_lt.1 h1⟩)

theorem old_time (hs : s ∈ Icc 0 θ) : ∃ v ∈ I, A.run s = X.run v ∧ ∀ w ∈ X.trace, (ft A w ≤ s ↔ ft X w ≤ v) ∧ (s ≤ ft A w ↔ v ≤ ft X w) := by
  obtain ⟨τ, r⟩ := id h.old
  refine ⟨τ s, r.mem hs, (r.run s hs).symm, fun w hw => ?_⟩
  have h1 := h.ft_old hw
  rw [show ft X w = _ from r.first (h.subX hw) h1, r.le_iff h1 hs, r.le_iff hs h1]
  exact ⟨Iff.rfl, Iff.rfl⟩

theorem new_time (hs : s ∈ Icc θ 1) : ∃ v ∈ I, A.run s = E (Y.run v) ∧
    ∀ w ∈ Y.trace, E w ∉ X.trace → (ft A (E w) ≤ s ↔ ft Y w ≤ v) ∧ (s ≤ ft A (E w) ↔ v ≤ ft Y w) := by
  obtain ⟨τ, σ, r, hσ⟩ := id h.new
  obtain ⟨v, hv, e⟩ := hσ.surj (r.mem hs)
  refine ⟨v, hv, by rw [← r.run s hs, ← e, hσ.run v hv], fun w hw ho => ?_⟩
  have h2 : ft A (E w) ∈ Icc θ 1 := ⟨(h.ft_new (h.subY hw) ho).le, (ft_mem _ _).2⟩
  have h3 : τ (ft A (E w)) = σ (ft Y w) := (r.first (h.subY hw) h2).symm.trans (hσ.first hw)
  rw [← r.le_iff h2 hs, ← r.le_iff hs h2, h3, ← e, hσ.mono.le_iff_le (ft_mem _ _) hv, hσ.mono.le_iff_le hv (ft_mem _ _)]
  exact ⟨Iff.rfl, Iff.rfl⟩

theorem lt_old (hz : z ∈ X.trace) (hw : w ∈ X.trace) : ft A z < ft A w ↔ ft X z < ft X w := by
  have h1 := h.ft_old hz; have h2 := h.ft_old hw
  obtain ⟨τ, r⟩ := id h.old
  rw [show ft X z = _ from r.first (h.subX hz) h1, show ft X w = _ from r.first (h.subX hw) h2, r.lt_iff h1 h2]

theorem le_old (hz : z ∈ X.trace) (hw : w ∈ X.trace) : ft A z ≤ ft A w ↔ ft X z ≤ ft X w := by
  rw [← not_lt, ← not_lt, h.lt_old hw hz]

theorem lt_new (hz : z ∈ Y.trace) (hw : w ∈ Y.trace) (hz' : E z ∉ X.trace) (hw' : E w ∉ X.trace) : ft A (E z) < ft A (E w) ↔ ft Y z < ft Y w := by
  have b1 := h.ft_new (h.subY hz) hz'; have b2 := h.ft_new (h.subY hw) hw'
  obtain ⟨τ, σ, r, hσ⟩ := id h.new
  have e1 : ft A (E z) ∈ Icc θ 1 := ⟨b1.le, (ft_mem _ _).2⟩
  have e2 : ft A (E w) ∈ Icc θ 1 := ⟨b2.le, (ft_mem _ _).2⟩
  rw [← r.lt_iff e1 e2, ← r.first (h.subY hz) e1, ← r.first (h.subY hw) e2, hσ.first hz, hσ.first hw, hσ.mono.lt_iff_lt (ft_mem _ _) (ft_mem _ _)]

theorem trace : A.trace ⊆ X.trace ∪ E '' Y.trace := by
  rintro _ ⟨s, hs, rfl⟩
  rcases le_total s θ with h1 | h1
  · obtain ⟨v, hv, e, -⟩ := h.old_time ⟨hs.1, h1⟩; rw [e]; exact Or.inl (run_mem _ hv)
  · obtain ⟨v, hv, e, -⟩ := h.new_time ⟨h1, hs.2⟩; rw [e]; exact Or.inr ⟨_, run_mem _ hv, rfl⟩

end Two

namespace Pair

variable {K : ℝ} {e : Prop} {r r' : Radial} {t : ℝ≥0} {E : SphereMap} {W : BankPair} {X R Y : Curve} {Z : BankPair} {q n : ℝ} {V : Chamber}
  (h : Pair K e r r' t E W X R Y Z q V)

section
include h

theorem Y_ends : (Y.map E).start = E (realPt 0) ∧ (Y.map E).finish = pt 0 := by
  obtain ⟨a, b, -⟩ := N7_4Fin.map_facts' (h.Ec.mono h.root.sub)
  exact ⟨a.trans (congrArg E h.root.start), (b.trans (congrArg E h.root.finish)).trans h.old.pole⟩

theorem ne_zero (y : ℝ) : E (realPt y) ≠ pt 0 := fun e1 =>
  real_ne y (h.old.inj (real_cl y) N17_2Chart.pole_mem (e1.trans h.old.pole.symm))

theorem exists_two : ∃ θ, Two (whole X Y E) X Y E θ := by
  obtain ⟨a1, a2⟩ := h.Y_ends
  have h1 : X.start ≠ X.finish := by
    have := h.hW.1 .left
    rw [← this.2.2, ← this.2.1]
    exact fun e1 => zero_ne_one (this.1 mem0 mem1 e1.symm)
  obtain ⟨κ, hκ, τ, τ', r1, r2⟩ := join_rest (U := X) (V := Y.map E) (h.old.finish.trans a1.symm) h1 (by rw [a1, a2]; exact h.ne_zero 0)
  obtain ⟨σ, hσ⟩ := exists_seen (h.Ec.mono h.root.sub) (h.old.inj.mono h.root.sub)
  exact ⟨κ, hκ, ⟨τ, r1⟩, τ', σ, r2, hσ⟩

theorem X_closed : X.trace ⊆ W.closed := N47_2Fin.trace_closed (N47_2Fin.pre_of_ordered h.hW)
theorem bank_X (s : Side) : (W s).trace ⊆ X.trace := (h.hW.2.2.2.2.2.2.1 s).1
theorem wall_Y (s : Side) : (Z s).trace ⊆ Y.trace := (h.root.walls s).2.2.1
theorem bkZ : Bk Y Z := ⟨fun s => (h.root.walls s).2.1, fun s => (h.root.walls s).2.2⟩
theorem bkW : Bk X W := ⟨fun s => (h.hW.1 s).1, h.hW.2.2.2.2.2.2.1⟩

/-- A point of a wall whose image is on the old path is the end of the wall. -/
theorem wall_off {s : Side} {z : Sph} (hz : z ∈ (Z s).trace) (hX : E z ∈ W.closed) : z = (Z s).finish := by
  obtain ⟨y, hy, rfl⟩ := h.common (h.wall_cl _ hz) hX
  exact h.wall_real hy hz

theorem end_bank (s : Side) : E (Z s).finish ∈ (W s).trace := by
  cases s
  · rw [h.root.endL, ← h.W0 .left]; exact run_mem _ mem0
  · rw [h.root.endR]; exact h.lap_right ⟨_, ⟨q, ⟨h.q1.le, h.q0.le⟩, rfl⟩, rfl⟩

end

section
variable {θ : ℝ} (hk : Two (whole X Y E) X Y E θ)
include h hk

theorem dnW (s : Side) : Dn (ft (whole X Y E)) (W s) := by
  have h1 := dn_of_back (h.hW.1 s).1 (h.hW.2.2.2.2.2.2.1 s)
  intro a ha b hb hab
  exact (hk.lt_old (h.bank_X s (run_mem _ hb)) (h.bank_X s (run_mem _ ha))).2 (h1 ha hb hab)

theorem dnZ (s : Side) : Dn (ft (whole X Y E)) ((Z s).map E) := by
  obtain ⟨σ, hσ⟩ := exists_seen (h.Ec.mono (h.wall_cl s)) (h.old.inj.mono (h.wall_cl s))
  refine Dn.map hσ fun a ha b hb hab => ?_
  have h1 := dn_of_back (h.root.walls s).2.1 (h.root.walls s).2.2
  have n1 : E ((Z s).run a) ∉ X.trace := fun e1 => by
    have := h.wall_off (run_mem _ ha) (h.X_closed e1)
    exact (hab.trans_le hb.2).ne ((h.root.walls s).2.1 ha mem1 this)
  have y1 := h.wall_Y s (run_mem _ ha); have y2 := h.wall_Y s (run_mem _ hb)
  show ft _ (E _) < ft _ (E _)
  by_cases n2 : E ((Z s).run b) ∈ X.trace
  · exact (hk.ft_old n2).2.trans_lt (hk.ft_new (hk.subY y1) n1)
  · exact (hk.lt_new y2 y1 n2 n1).2 (h1 ha hb hab)

variable (hn : AtFoot E W q n)
include hn

theorem dnJ (s : Side) : Dn (ft (whole X Y E)) (join E Z W n s) := by
  obtain ⟨a1, a2, -, -⟩ := h.mapF .left
  obtain ⟨b1, b2, -, -⟩ := h.mapF .right
  obtain ⟨t1, t2⟩ := h.tail_ends hn
  cases s
  · rw [join_left]
    refine Dn.join (by rw [a2, h.root.endL]; exact (h.W0 .left).symm) ?_ ?_ (h.dnZ hk _) (h.dnW hk _)
    · rw [a1, a2, h.root.endL, h.old.pole]; exact (h.ne_zero 0).symm
    · exact fun e1 => zero_ne_one ((h.hW.1 .left).1 mem0 mem1 e1)
  · rw [join_right]
    refine Dn.join (by rw [b2, h.root.endR, t1]) ?_ ?_ (h.dnZ hk _) ?_
    · rw [b1, b2, h.root.endR, h.old.pole]; exact (h.ne_zero q).symm
    · rw [t1, t2, ← hn.run, ← h.W1 .right]; exact fun e1 => hn.mem.2.ne ((h.hW.1 .right).1 (nI hn) mem1 e1)
    · obtain ⟨τ, hτ⟩ := N57_2Fin.exists_rest (N57_2Fin.simple_move (h.hW.1 .right).1) (nI hn) mem1 hn.mem.2
      exact Dn.part hτ ((h.dnW hk .right).mono (Icc_subset_Icc hn.mem.1.le le_rfl))

theorem J_sub (s : Side) : (join E Z W n s).trace ⊆ (whole X Y E).trace := by
  obtain ⟨-, tL, tR⟩ := h.J_facts hn
  cases s
  · rw [tL]; rintro _ (⟨w, hw, rfl⟩ | hz)
    exacts [hk.subY (h.wall_Y _ hw), hk.subX (h.bank_X _ hz)]
  · rw [tR]; rintro _ (⟨w, hw, rfl⟩ | hz)
    exacts [hk.subY (h.wall_Y _ hw), hk.subX (h.bank_X _ (tail_sub hn hz))]

theorem bkA : Bk (whole X Y E) (join E Z W n) :=
  ⟨fun s => ((h.J_facts hn).1 s).1, fun s => (h.dnJ hk hn s).back (h.J_sub hk hn s)⟩

end

end Pair

end IGBlueprint.Lib.N72_3Fin
