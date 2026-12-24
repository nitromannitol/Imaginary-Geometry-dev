import IGBlueprint.Lib.N11_4ScwRai
import IGBlueprint.Lib.N11_4SsnPth
import IGBlueprint.Lib.N14_1Avoid
import IGBlueprint.Lib.N7_3FinJoin

/-! # Node 11.4, the middle of a walk, `CapWish`: `ReadStep`

`readStep`: the readings on the rails of the three gates are a function of the point. The banks say which side of the chart a rail is on (for the rail on the
path: the side of the other rail, `LiftOf.one_side`); there are no marks on a rail, so where a stroke runs beside a box the reading is `0` (`Ready.thin`). -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Scw
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Geo IGBlueprint.Lib.N11_4Rdd2 IGBlueprint.Lib.N11_4Rdm2
open IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sdm
open Strand (Based)
open IGBlueprint.Lib.N11_3Fin (run_cont I0 I1)

variable {A : Scheme} {Φ : Strand A} {z : Pt} {N₀ : ℕ} {B₀ : ℝ}

/-! ### The path -/

theorem cut_mem (c : Curve) (S : Set Sph) : c.firstTime S ∈ unitInterval := by
  unfold Curve.firstTime
  have h : ∀ x ∈ insert 1 {t ∈ unitInterval | c.run t ∈ S}, (0 : ℝ) ≤ x := by
    rintro x (rfl | h); exacts [zero_le_one, h.1.1]
  exact ⟨le_csInf ⟨1, Or.inl rfl⟩ h, csInf_le ⟨0, h⟩ (Or.inl rfl)⟩

theorem pre_sub {a c : Curve} (h : a.Prefix c) : a.trace ⊆ c.trace := by
  obtain ⟨t, ht, rfl⟩ := h
  rw [N11_4Ssn.part_run, N11_3Fin.seg_trace (run_cont c) I0 ht, uIcc_of_le ht.1]
  exact image_mono fun s hs => ⟨hs.1, hs.2.trans ht.2⟩

theorem cut_prefix (c : Curve) (S : Set Sph) : (c.through S).Prefix c := ⟨_, cut_mem c S, rfl⟩

theorem trace_rev (c : Curve) : c.rev.trace = c.trace := by
  show (c.part 1 0).trace = _
  rw [N11_4Ssn.part_run, N11_3Fin.seg_trace (run_cont c) I1 I0, uIcc_comm, uIcc_of_le zero_le_one]; rfl

theorem ends_rev (c : Curve) : c.rev.start = c.finish ∧ c.rev.finish = c.start := N11_3Fin.seg_ends (run_cont c) I1 I0

theorem start_after {a b : Curve} (h : a.Prefix b) : (b.after a).start = a.finish := by
  obtain ⟨t, ht, e, e'⟩ := (Classical.epsilon_spec (p := fun c => ∃ t ∈ unitInterval, b.part 0 t = a ∧ b.part t 1 = c)
    (let ⟨t, ht, e⟩ := h; ⟨b.part t 1, t, ht, e, rfl⟩) : ∃ t ∈ unitInterval, b.part 0 t = a ∧ b.part t 1 = b.after a)
  have e'' : b.after a = b.part t 1 := e'.symm
  rw [e'', ← e, N11_4Ssn.part_run, N11_4Ssn.part_run, (N11_3Fin.seg_ends (run_cont b) ht I1).1, (N11_3Fin.seg_ends (run_cont b) I0 ht).2]

theorem linked_u (h : Ready Φ N₀ B₀ z) : z.u.2.finish = z.u.1.start := by
  have e := h.way.front
  have e1 : z.u.1 = ((Φ.path (N11_4Sda.way z.u z.m)).rev.through (Φ.V Φ.a)).rev := congrArg Prod.fst e.symm
  have e2 : z.u.2 = ((Φ.path (N11_4Sda.way z.u z.m)).rev.after ((Φ.path (N11_4Sda.way z.u z.m)).rev.through (Φ.V Φ.a))).rev := congrArg Prod.snd e.symm
  rw [e1, e2, (ends_rev _).2, (ends_rev _).1, start_after (cut_prefix _ _)]

theorem P_sub : z.P.trace ⊆ (N11_4Sda.way z.u z.m).trace := pre_sub (cut_prefix _ _)

/-- The crossing is a part of the path so far. -/
theorem cross_sub (h : Ready Φ N₀ B₀ z) (hi : z.μ ≠ .idle) : z.u.1.trace ⊆ z.P.trace := by
  have h1 := linked_u h
  have h2 : (z.u.2.join z.u.1).finish = z.m.start := (N1_1.join_finish _ _ h1).trans h.link.symm
  have hl : z.m.finish = z.d.launch := by
    cases hz : z.μ with
    | fresh => obtain ⟨-, e1, e2⟩ := h.fresh hz; rw [e2, e1]; exact (N8_4Fin.const_ends _).2
    | launch => exact (h.launch hz).1.symm
    | idle => exact absurd hz hi
  have hP : z.P = N11_4Sda.way z.u z.m := by
    have e : (N11_4Sda.way z.u z.m).finish = z.m.finish := N1_1.join_finish _ _ h2
    have : z.P = (N11_4Sda.way z.u z.m).through {(N11_4Sda.way z.u z.m).finish} := by rw [e, hl]; rfl
    rw [this, N11_4Ssn.thr_finish h.way.simple]
  rw [hP, N11_4Sda.way, N7_3Fin.trace_join h2, N7_3Fin.trace_join h1]
  exact fun p hp => Or.inl (Or.inr hp)

/-! ### The sides -/

/-- The side of the chart on which the flank of the walk lies. -/
def sideW (Φ : Strand A) : Side := departSide Φ.a Φ.s

theorem dep_eq {e : End} {t s : Side} : departSide e t = s ↔ t = departSide e s := by
  cases e <;> cases t <;> cases s <;> simp [departSide, Side.opp]

theorem wal_flk (x y : Curve) : (flk Φ x y Φ.s).trace = wal Φ y := by simp [wal, flk]

/-- Flank and middle have no common point beside the ends. -/
theorem wal_mid (h : Ready Φ N₀ B₀ z) : Disjoint (wal Φ z.y) z.x.openTrace := by
  obtain ⟨φ, V, L, -⟩ := h.lane
  rw [← wal_flk z.x]; exact L.apart

theorem mid_way (h : Ready Φ N₀ B₀ z) : Disjoint z.P.trace z.x.openTrace := h.way.off.mono_left P_sub

/-- A point of the middle is on the other side. -/
theorem side_mid (h : Ready Φ N₀ B₀ z) {t : Side} {v : ℝ} (hv : v ∈ t.ray) (hx : z.d.f (realPt v) ∈ z.x.openTrace) : t ≠ sideW Φ := by
  intro e
  rcases h.banks t ⟨_, ⟨v, hv, rfl⟩, rfl⟩ with k | k
  · rw [dep_eq.2 e, wal_flk] at k
    exact disjoint_left.1 (wal_mid h) k hx
  · exact disjoint_left.1 (mid_way h) k hx

/-- The end points of the middle. -/
theorem mid_ends (h : Ready Φ N₀ B₀ z) {p : Sph} (hp : p ∈ z.x.trace) (hn : p ∉ z.x.openTrace) : p = Φ.a.turn (pt 0) ∨ p = Φ.b.turn (pt 0) := by
  obtain ⟨φ, V, L, -⟩ := h.lane
  have hc := L.mid.1
  obtain ⟨t, ht, rfl⟩ := hp
  have h01 : t = 0 ∨ t = 1 := by
    by_contra k
    push Not at k
    exact hn ⟨t, ⟨lt_of_le_of_ne ht.1 k.1.symm, lt_of_le_of_ne ht.2 k.2⟩, rfl⟩
  have e : z.x.run t = pt 0 ∨ z.x.run t = pole := h01.imp (fun k => by rw [k]; exact hc.1) fun k => by rw [k]; exact hc.2.1
  have e0 : exchange (pt 0) = pole := N15_7.stripChart_exchange.1.2.1
  rcases e with e | e <;> rw [e] <;> show _ = (endA Φ.i).turn _ ∨ _ = (endB Φ.i).turn _ <;> cases Φ.i <;>
    simp [endA, endB, End.turn, e0]

/-- A point of the flank off the path is on the side of the flank. -/
theorem side_wal (h : Ready Φ N₀ B₀ z) {t : Side} {v : ℝ} (hv : v ∈ t.ray) (hx : z.d.f (realPt v) ∈ wal Φ z.y) (hn : z.d.f (realPt v) ∉ z.P.trace)
    (hg : z.d.f (realPt v) ≠ z.d.goal) : t = sideW Φ := by
  by_contra e
  have e' : departSide Φ.a t ≠ Φ.s := fun k => e (dep_eq.1 k)
  rcases h.banks t ⟨_, ⟨v, hv, rfl⟩, rfl⟩ with k | k
  · rw [show flk Φ z.x z.y (departSide Φ.a t) = z.x from ite_eq_right e'] at k
    rcases mid_ends h k (fun k' => disjoint_left.1 (wal_mid h) hx k') with k | k
    · refine hn ?_
      rw [k, ← h.way.start, ← N11_4Ssn.prefix_start (cut_prefix (N11_4Sda.way z.u z.m) {z.d.launch})]
      exact ⟨0, I0, rfl⟩
    · exact hg (k.trans h.goal.symm)
  · exact hn k

theorem opp_of {t s : Side} (h : t ≠ s) : t = s.opp := by cases s <;> cases t <;> first | rfl | exact absurd rfl h

theorem ray_or {v : ℝ} (h : v ≠ 0) : ∃ t : Side, v ∈ t.ray := by
  rcases lt_or_gt_of_ne h with h | h
  · exact ⟨.left, by simpa [Side.ray, Side.sign] using h⟩
  · exact ⟨.right, by simpa [Side.ray, Side.sign] using h⟩

theorem ray_same {t : Side} {v w : ℝ} (hv : v ∈ t.ray) (h : 0 < v * w) : w ∈ t.ray := by
  have h1 : 0 < t.sign * v := hv
  have h2 : t.sign * t.sign = 1 := by cases t <;> simp [Side.sign]
  show 0 < t.sign * w
  by_contra k
  nlinarith [mul_nonneg h1.le (neg_nonneg.2 (not_lt.1 k)), mul_pos h1 h1]

/-! ### The readings on the rails -/

/-- The reading `ρ` at the point `v` of the line on the side `t`. -/
def At (d : ChordData) (t : Side) (ρ : ℝ) (u : Sph) : Prop := ∃ v ∈ t.ray, u = realPt v ∧ d.w.cum t |v| = ρ

theorem At.same {d d' : ChordData} {t : Side} {ρ : ℝ} {u u' : Sph} (h : At d t ρ u) (h' : At d' t ρ u') : d.sameReading d' u u' := by
  obtain ⟨v, hv, e, r⟩ := h
  obtain ⟨v', hv', e', r'⟩ := h'
  exact Or.inr (Or.inr ⟨t, v, hv, v', hv', e, e', r.trans r'.symm⟩)

/-- Where readings are given. -/
def Zr (Φ : Strand A) (z : Pt) : Set Sph := if z.μ = .idle then Φ.a.near (Φ.D / 2) ∪ Φ.b.near (Φ.D / 2) else univ

theorem wnd_Zr (hw : ∀ e, wnd Φ e ⊆ e.near (Φ.D / 2)) (j : Fin 3) : wnd Φ (gEnd Φ j) ⊆ Zr Φ z := by
  unfold Zr gEnd
  split_ifs
  all_goals first
    | exact subset_univ _
    | exact (hw _).trans subset_union_right
    | exact (hw _).trans subset_union_left

/-- What is read on the bank `bk₁`. -/
def ρ₁ (Φ : Strand A) (j : Fin 3) (p : Sph) : ℝ := if j = 0 then rdg Φ p else avoid Φ.k
/-- What is read on the bank `bk₂`. -/
def ρ₂ (Φ : Strand A) (j : Fin 3) (p : Sph) : ℝ := if j = 2 then rdg Φ p else if Boxed Φ.i Φ.a Φ.u then 0 else -2 - rdg Φ p
/-- The sides of the banks. -/
def τ₁ (Φ : Strand A) (j : Fin 3) : Side := if j = 0 then sideW Φ else (sideW Φ).opp
def τ₂ (Φ : Strand A) (j : Fin 3) : Side := if j = 1 then (sideW Φ).opp else sideW Φ

variable {j : Fin 3} {δ H : ℝ} {γ : ℂ → Sph} {G : Gate}

theorem read₁ (h : Ready Φ N₀ B₀ z) (hF : Fit Φ δ H z j γ) (hG : LiftOf z.d γ G) (hw : ∀ e, wnd Φ e ⊆ e.near (Φ.D / 2)) {q : ℂ} (hq : q ∈ withRails)
    (hi : q.im = 0 ∨ q.im = 1) (hb : γ q ∈ bk₁ Φ j z) : At z.d (τ₁ Φ j) (ρ₁ Φ j (γ q)) (G q) := by
  obtain ⟨v, e, h0, hm, hv⟩ := hG.real hF.cuts hq hi
  obtain ⟨t, ht⟩ := ray_or h0
  have hZ : z.d.f (realPt v) ∈ Zr Φ z := hv ▸ wnd_Zr hw j (hF.win ⟨q, withRails_sub_long hq, rfl⟩)
  rw [← hv] at hb ⊢
  unfold bk₁ at hb; unfold τ₁ ρ₁
  by_cases hj : j = 0
  · rw [ite_eq_left hj] at hb
    rw [ite_eq_left hj, ite_eq_left hj]
    have hs : t = sideW Φ := side_wal h ht hb.1 hb.2 fun k => hF.cuts.goal ⟨q, withRails_sub_long hq, by rw [← hv, k]⟩
    exact ⟨v, hs ▸ ht, e, by rw [← hs]; exact h.readings.flank t v ht hm hZ hb.1 hb.2⟩
  · rw [ite_eq_right hj] at hb
    rw [ite_eq_right hj, ite_eq_right hj]
    have hs := opp_of (side_mid h ht hb)
    exact ⟨v, hs ▸ ht, e, by rw [← hs]; exact h.readings.mid t v ht hZ hb⟩

theorem read₂ (h : Ready Φ N₀ B₀ z) (ha : Act j z) (hF : Fit Φ δ H z j γ) (hG : LiftOf z.d γ G) (hw : ∀ e, wnd Φ e ⊆ e.near (Φ.D / 2)) {c c' : ℝ}
    (hc : c = 0 ∨ c = 1) (hc' : c' = 0 ∨ c' = 1) (hb₁ : ∀ p ∈ long, p.im = c' → γ p ∈ bk₁ Φ j z) (hb₂ : ∀ p ∈ long, p.im = c → γ p ∈ bk₂ Φ j z)
    {q : ℂ} (hq : q ∈ withRails) (hi : q.im = c) : At z.d (τ₂ Φ j) (ρ₂ Φ j (γ q)) (G q) := by
  have hi' : q.im = 0 ∨ q.im = 1 := hi ▸ hc
  have hx : q.re ∈ Ioo (-4 : ℝ) 4 := abs_lt.1 hq.1
  have eq : q = ⟨q.re, c⟩ := Complex.ext rfl hi
  obtain ⟨v, e, h0, hm, hv⟩ := hG.real hF.cuts hq hi'
  have hl := withRails_sub_long hq
  have hwn : ∀ p ∈ long, γ p ∈ wnd Φ (gEnd Φ j) := fun p hp => hF.win ⟨p, hp, rfl⟩
  have hb := hb₂ q hl hi
  by_cases hj : j = 2
  · -- the flank at the other end
    obtain ⟨t, ht⟩ := ray_or h0
    rw [← hv] at hb ⊢
    unfold bk₂ at hb; unfold τ₂ ρ₂
    rw [ite_eq_left hj] at hb
    rw [ite_eq_left hj, ite_eq_right (by rw [hj]; decide)]
    have hs : t = sideW Φ := side_wal h ht hb.1 hb.2 fun k => hF.cuts.goal ⟨q, hl, by rw [← hv, k]⟩
    exact ⟨v, hs ▸ ht, e, by rw [← hs]; exact h.readings.flank t v ht hm (hv ▸ wnd_Zr hw j (hwn q hl)) hb.1 hb.2⟩
  -- the side is that of the other rail
  have far : farOf j = false := by simp [farOf, hj]
  have hC : Cuts false δ z.d γ := far ▸ hF.cuts
  have esp : v = spot G c q.re := by
    have := hG.spot_eq hC hc hx
    rw [← eq, e] at this
    exact Complex.ofReal_injective (OnePoint.coe_injective this)
  have z0 : (0 : ℝ) ∈ Ioo (-4 : ℝ) 4 := by norm_num
  obtain ⟨v', hv', e', -⟩ := read₁ h hF hG hw (rail_mem hc' z0) hc' (hb₁ _ (withRails_sub_long (rail_mem hc' z0)) rfl)
  have esp' : v' = spot G c' 0 := by
    have := hG.spot_eq hC hc' z0
    rw [e'] at this
    exact Complex.ofReal_injective (OnePoint.coe_injective this)
  have ts : τ₁ Φ j = τ₂ Φ j := by
    unfold τ₁ τ₂
    fin_cases j
    · rfl
    · rfl
    · exact absurd rfl hj
  have ht : v ∈ (τ₂ Φ j).ray := by
    rw [← ts]
    refine ray_same hv' ?_
    rw [esp, esp']; exact hG.one_side h.good hC hc' hc z0 hx
  refine ⟨v, ht, e, ?_⟩
  obtain ⟨a, b, hav, hvb, hab⟩ := hG.cover hC hc hx
  rw [← esp] at hav hvb
  have hend : gEnd Φ j = Φ.a := ite_eq_right hj
  unfold ρ₂
  rw [ite_eq_right hj]
  by_cases hB : Boxed Φ.i Φ.a Φ.u
  · -- the crossing: the path, and somewhere near not the flank
    rw [ite_eq_left hB]
    have hcr : ∀ p ∈ long, p.im = c → γ p ∈ z.P.trace := fun p hp hpi => by
      have k := hb₂ p hp hpi
      unfold bk₂ at k
      rw [ite_eq_right hj, ite_eq_left hB] at k
      refine cross_sub h (fun hid => ?_) k
      exact (h.idle hid).1 hB
    have hev := N14_1.eventually_cum_abs h.good.1.1 (τ₂ Φ j) ht hm
    obtain ⟨ε, hε, hb'⟩ := Metric.eventually_nhds_iff.1 (hev.and ((N14_1.isOpen_ray _).mem_nhds ht))
    obtain ⟨r, hr, hn⟩ := h.thin hB (max a (v - ε)) (min b (v + ε)) (by
      rw [max_lt_iff, lt_min_iff, lt_min_iff]; exact ⟨⟨hav.trans hvb, by linarith⟩, by linarith, by linarith⟩) fun r hr => by
        obtain ⟨p, hp, -, ep⟩ := hab r ⟨(le_max_left _ _).trans_lt hr.1, hr.2.trans_le (min_le_left _ _)⟩
        rw [ep, ← hend]; exact hwn p hp
    obtain ⟨p, hp, hpi, ep⟩ := hab r ⟨(le_max_left _ _).trans_lt hr.1, hr.2.trans_le (min_le_left _ _)⟩
    have hrv : dist r v < ε := by
      rw [Real.dist_eq, abs_lt]
      constructor
      · linarith [(le_max_right a (v - ε)).trans_lt hr.1]
      · linarith [hr.2.trans_le (min_le_right b (v + ε))]
    obtain ⟨k1, k2⟩ := hb' hrv
    have hP : z.d.f (realPt r) ∈ z.P.trace := ep ▸ hcr p hp hpi
    rw [← k1]
    exact h.readings.path _ r k2 (ep ▸ wnd_Zr hw j (hwn p hp)) hP fun k => hn ⟨hP, k⟩
  · -- a run along the flank
    rw [ite_eq_right hB]
    obtain ⟨ε, hε, hb'⟩ := Metric.eventually_nhds_iff.1 ((N14_1.isOpen_ray _).mem_nhds ht)
    have hin : ∀ r ∈ Ioo (max a (v - ε)) (min b (v + ε)), r ∈ (τ₂ Φ j).ray ∧ z.d.f (realPt r) ∈ Zr Φ z ∩ z.P.trace ∩ wal Φ z.y := fun r hr => by
      refine ⟨hb' ?_, ?_⟩
      · rw [Real.dist_eq, abs_lt]
        constructor
        · linarith [(le_max_right a (v - ε)).trans_lt hr.1]
        · linarith [hr.2.trans_le (min_le_right b (v + ε))]
      · obtain ⟨p, hp, hpi, ep⟩ := hab r ⟨(le_max_left _ _).trans_lt hr.1, hr.2.trans_le (min_le_left _ _)⟩
        have k := hb₂ p hp hpi
        unfold bk₂ at k
        rw [ite_eq_right hj, ite_eq_right hB] at k
        rw [ep]; exact ⟨⟨wnd_Zr hw j (hwn p hp), k.1⟩, k.2⟩
    rw [← hv]
    exact h.readings.both _ _ _ (fun r hr => (hin r hr).1) (fun r hr => (hin r hr).2) v
      ⟨max_lt hav (by linarith), lt_min hvb (by linarith)⟩ hm

/-- **W2 at one copy.** -/
theorem readAt {N : ℕ} {B : ℝ} (hw : ∀ e, wnd Φ e ⊆ e.near (Φ.D / 2)) : ReadAt Φ N₀ B₀ N B δ H := by
  intro g hg z z' hz hz' hk j ha ha' G G' hG hG' q hq
  obtain ⟨o, ho⟩ := hg.way
  obtain ⟨b1, b2⟩ := ho z hz j ha
  obtain ⟨b1', b2'⟩ := ho z' hz' j ha'
  have F := hg.fit z hz j ha
  have F' := hg.fit z' hz' j ha'
  rw [← hk] at b1' b2' F'
  have hi := not_rect hq
  have c1 : (if o j then (0 : ℝ) else 1) = 0 ∨ (if o j then (0 : ℝ) else 1) = 1 := by split_ifs <;> simp
  have c2 : (if o j then (1 : ℝ) else 0) = 0 ∨ (if o j then (1 : ℝ) else 0) = 1 := by split_ifs <;> simp
  have hor : q.im = (if o j then 0 else 1) ∨ q.im = (if o j then 1 else 0) := by split_ifs <;> tauto
  rcases hor with e | e
  · exact (read₁ hz.1 F hG hw hq.1 hi (b1 q (withRails_sub_long hq.1) e)).same (read₁ hz'.1 F' hG' hw hq.1 hi (b1' q (withRails_sub_long hq.1) e))
  · exact (read₂ hz.1 ha F hG hw c2 c1 b1 b2 hq.1 e).same (read₂ hz'.1 ha' F' hG' hw c2 c1 b1' b2' hq.1 e)

/-- **W2.** -/
theorem readStep (Adm : Profile → ℝ → Scheme → Prop) (i : Bool) (k : ℝ) (p : Profile) : ReadStep Adm i k p := by
  filter_upwards [eventually_gt_atTop 0] with L hL A hA J₀ J₁ b₀ b₁ s N₀ B₀ N B δ H hB hδ
  refine ⟨80 * L, fun C D D₀ D₁ ok => readAt fun e => ?_⟩
  have h1 : D ≤ C.shieldHeight L D e := by
    refine le_trans ?_ (le_max_left _ _)
    show D ≤ D + (C.x e : ℝ) * L
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (C.x e)) hL.le]
  have h2 : 80 * L ≤ D := ok.deep
  exact R11w.Crl.near_mono' e (show D / 2 ≤ C.shieldHeight L D e - 40 * L by linarith)

end IGBlueprint.Lib.N11_4Scw
