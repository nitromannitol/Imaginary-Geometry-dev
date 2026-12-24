import IGBlueprint.Lib.N66_3FinUsdOrd
import IGBlueprint.Lib.N64_6FinKnd

/-!
# Node 66.3, used part: the joined pair encloses the whole path

`joined_once`: the joined pair of 64.5 and the path satisfy `Once`: a contact of the upper arms is off the old path and is visited once by the intrinsic path; a
contact of the retained old arcs is off the image of the intrinsic path and is visited once by the old path. `joined_encloses`: the joined pair encloses the path.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N66_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (Seen mem0 mem1 run_mem first_run contact_on contact_of walk_closed trace_closed pre_of_ordered)
open IGBlueprint.Lib.N57_2Fin (Rest open_half disk_open band_closed)
open IGBlueprint.Lib.N60_4Fin (Bk ft ft_mem)
open IGBlueprint.Fusion (oldBanks rPlus)
open IGBlueprint.Lib.N64_5Fin (Weak)
open IGBlueprint.Lib.N64_6Fin

local notation "I" => unitInterval

variable {d : Fusion} {θ m r : ℝ} {z : Sph}

/-- The path visits the point at most once. -/
def One (c : Curve) (z : Sph) : Prop := ∀ t ∈ I, ∀ t' ∈ I, c.run t = z → c.run t' = z → t = t'

theorem one_of_visits {c : Curve} (h : c.visits z = 1) : One c z := fun t ht t' ht' e e' => by
  obtain ⟨x, hx⟩ := encard_eq_one.1 h
  have h1 : t ∈ c.times z := ⟨ht, e⟩
  have h2 : t' ∈ c.times z := ⟨ht', e'⟩
  rw [hx] at h1 h2
  exact h1.trans h2.symm

theorem one_rest {c e : Curve} {a b : ℝ} {τ : ℝ → ℝ} (h : Rest c e a b τ) (h1 : One e z) {t t' : ℝ} (ht : t ∈ Icc a b) (ht' : t' ∈ Icc a b)
    (e1 : c.run t = z) (e2 : c.run t' = z) : t = t' := by
  have k : ∀ t ∈ Icc a b, τ t ∈ I := fun t ht => by
    have ha : a ∈ Icc a b := ⟨le_rfl, h.lt.le⟩
    have hb : b ∈ Icc a b := ⟨h.lt.le, le_rfl⟩
    exact ⟨h.zero ▸ h.mono.monotoneOn ha ht ht.1, h.one ▸ h.mono.monotoneOn ht hb ht.2⟩
  exact h.mono.injOn ht ht' (h1 _ (k t ht) _ (k t' ht') ((h.run t ht).trans e1) ((h.run t' ht').trans e2))

theorem one_seen {c e : Curve} {F : SphereMap} {σ : ℝ → ℝ} (h : Seen c e F σ) (hz : z ∈ c.trace) (h1 : One c z) : One e (F z) := by
  have hs : SurjOn σ I I := by
    have := intermediate_value_Icc (zero_le_one' ℝ) h.cont.continuousOn
    rw [h.zero, h.one] at this; exact this
  intro t ht t' ht' e1 e2
  obtain ⟨r, hr, rfl⟩ := hs ht
  obtain ⟨r', hr', rfl⟩ := hs ht'
  rw [h.run r hr] at e1
  rw [h.run r' hr'] at e2
  rw [h1 r hr r' hr' (h.inj (run_mem _ hr) hz e1) (h.inj (run_mem _ hr') hz e2)]

theorem fill_sup (A : Region) : A ⊆ coverFill A := fun _ hz h => connectedComponentIn_subset _ _ h hz

section
variable (h : Base d) (hp : Pts d m r) (hk : Clk d θ)
include h hp hk

omit hk in
/-- A new contact is off the old path. -/
theorem con_off (hz : z ∈ (newPart d .right).trace ∩ (newPart d .left).trace) : z ∉ (old d).trace := fun ho => by
  have e1 := Pts.arm_off h hp hz.1 ho
  have e2 := Pts.opp_off h hp hz.2 ho
  exact Pts.plus_ret h hp (e2 ▸ e1 ▸ Pts.q_ret h hp)

omit hp hk in
/-- An old contact is off the image of the intrinsic path. -/
theorem old_off (hz : z ∈ (retained d).trace ∩ (Z d).trace) : z ∉ ((Y d).map (inclusion d)).trace := fun hy => by
  obtain ⟨σ, hσ⟩ := h.seen
  rw [hσ.trace] at hy
  obtain ⟨w, hw, e⟩ := hy
  have h1 : z ∈ (changed d).closed := h.glue.2.2.2.2.2.2.2.2.2.2.2 ⟨w, trace_closed (pre_of_ordered h.inn.1) hw, e⟩
  have h2 : z ∈ (back d).trace := by
    rw [← h.glue.2.2.2.2.2.2.2.2.2.1]; exact ⟨h1, h.old_closed (h.Z_old hz.2)⟩
  exact h.foot (back_ret h h2 hz.1 ▸ hz.2)

/-- **The path visits each contact once.** -/
theorem con_once (hz : z ∈ (joined d).contacts) {t : ℝ} (ht : t ∈ I) (e : (X d).run t = z) : t = ft (X d) z := by
  have hzX : z ∈ (X d).trace := e ▸ run_mem _ ht
  have h0 : ft (X d) z ∈ I := ft_mem _ _
  have h1 : (X d).run (ft (X d) z) = z := first_run hzX
  rcases (con_iff h hp).1 hz with hc | hc
  · have ho := con_off h hp hc
    obtain ⟨w, hw, rfl, -⟩ := con_new h hp hz ho
    obtain ⟨σ, hσ⟩ := h.seen
    have hwY := (h.inn.1.2.2.2.2.2.2.1 .left).1 hw.1
    have h2 : One ((Y d).map (inclusion d)) (inclusion d w) := one_seen hσ hwY (one_of_visits (h.inn.1.2.2.2.2.2.2.2.2.1 w hw))
    obtain ⟨-, τ, τ', r1, r2⟩ := hk
    have k : ∀ t ∈ I, (X d).run t = inclusion d w → t ∈ Icc θ 1 := fun t ht e => ⟨by
      by_contra hn
      exact ho (r1.mem_trace hzX ⟨(ft_mem _ _).1, (N4_1.firstTime_le ht e).trans (not_le.1 hn).le⟩), ht.2⟩
    exact one_rest r2 h2 (k t ht e) (k _ h0 h1) e h1
  · have ho := old_off h hc
    have hzB : z ∈ (oldBanks d).contacts := contact_of (Pts.ret_old h hp hc.1) hc.2 (side_ne d)
    have h2 : One (old d) z := one_of_visits (h.oldShape.2.1.1.2.2.2.2.2.2.2.2.1 z hzB)
    obtain ⟨-, τ, τ', r1, r2⟩ := hk
    have k : ∀ t ∈ I, (X d).run t = z → t ∈ Icc 0 θ := fun t ht e => ⟨ht.1, by
      by_contra hn
      exact ho (by rw [r2.trace]; exact ⟨t, ⟨(not_le.1 hn).le, ht.2⟩, e⟩)⟩
    exact one_rest r1 h2 (k t ht e) (k _ h0 h1) e h1

end

theorem joined_half (h : Base d) {C : Chamber} (hC : C ∈ (joined d).disks) : C.U ⊆ half :=
  open_half (disk_open hC) ((subset_closure.trans (N47_2Fin.disk_closed hC)).trans h.glue.2.2.2.2.2.2.2.2.1)

theorem X_ends (h : Base d) : (X d).start = pole ∧ (X d).finish = pt 0 := by
  obtain ⟨θ, hθ, τ, τ', -, r2⟩ := exists_clk h
  refine ⟨h.glue.2.2.2.2.2.1.2.1, ?_⟩
  have h1 := r2.run 1 ⟨hθ.2.le, le_rfl⟩
  rw [r2.one] at h1
  exact h1.symm.trans h.Y_ends.2

/-- **The joined pair and the whole path.** -/
theorem joined_once (h : Base d) : Once (joined d) (X d) := by
  obtain ⟨m, r, hp⟩ := exists_pts h
  obtain ⟨θ, hk⟩ := exists_clk h
  obtain ⟨b1, -, b3, -, b5, -, b7, b8, b9, -⟩ := h.glue.2.2.2.2.2.2.2.1
  obtain ⟨e0, e1⟩ := X_ends h
  have hw : Weak (joined d) := by
    refine ⟨fun s => (b1 s).1, fun s => (b1 s).2.1.trans (b1 .left).2.1.symm, fun s => (b1 s).2.2.trans (b1 .left).2.2.symm, b7,
      fun s l hl e he hle => N47_2Fin.free_point (b1 s).1 b8 hl he hle, fun s t ht hn => ?_, fun C hC => ?_⟩
    · obtain ⟨C, hC, -⟩ := b9 s _ ⟨run_mem _ ht, hn⟩
      exact ⟨C, hC⟩
    · have hh := joined_half h hC
      rw [(b1 .left).2.1, (b1 .left).2.2, e0, e1]
      exact ⟨fun h0 => N57_2Fin.half_ne (hh h0) rfl, fun h0 => N17_2Comp.pole_not_mem_half (hh h0)⟩
  exact ⟨hw, joined_bk h hp hk, fun s => (b1 s).2.1, fun s => (b1 s).2.2, by rw [b3]; exact fill_sup _, fun z hz t ht e => con_once h hp hk hz ht e, b5⟩

/-- **The joined pair encloses the path.** -/
theorem joined_encloses (h : Base d) : (joined d).encloses (X d) :=
  ⟨(joined_once h).ordered, h.glue.2.2.2.2.2.2.2.1.2.2.1, h.glue.2.2.2.2.2.2.2.2.1, fun _ hC => joined_half h hC⟩

end IGBlueprint.Lib.N66_3Fin
