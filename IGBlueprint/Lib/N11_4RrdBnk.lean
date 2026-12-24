import IGBlueprint.Lib.N11_4RrdOrd
import IGBlueprint.Lib.N11_4RomCht

/-!
# Node 11.4, `ReadStep`: the parameters at which a bank reaches its flank

`Bank`: one side of the line of a chord, the flank `F` on it, and the path so far `P`.
`hit`: for a time `c` of the flank up to which it is off `P` there is a parameter `y > 0` before which the side is in `P` or on the flank
beyond `c`, and after which it is on the flank up to `c`.
`Shore`, `reads_of_shores`: two such times on each flank and closed sets give the readings `Reads` of the room lemma.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex

namespace IGBlueprint.R11w.Rrd

open IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4F IGBlueprint.R11w.Rom
open IGBlueprint.Lib.N11_4FrC (line_cl)

local notation "I" => unitInterval

/-- One side of the line, its flank `F` from the end, and the path so far. -/
structure Bank (e : End) (d : ChordData) (P : Set Sph) (s : Side) (F : ℝ → Sph) : Prop where
  good : d.good
  goal : d.f pole = e.turn (pt 0)
  cont : ContinuousOn F I
  inj : InjOn F I
  half : ∀ u ∈ I, F u ∈ closure half
  start : F 0 = e.turn (pt 0)
  fin : F 1 = e.turn pole
  off : ∀ u ∈ I, F u ∉ d.region
  root : Rooted P
  closed : IsClosed P
  past : Disjoint P d.region
  tip : d.f (pt 0) ∈ P
  bank : ∀ x, 0 < x → d.f (realPt (s.sign * x)) ∈ F '' I ∪ P

variable {e : End} {d : ChordData} {P : Set Sph} {s : Side} {F : ℝ → Sph}

theorem Bank.ofs (B : Bank e d P s F) {x : ℝ} (h0 : 0 < x) {c : ℝ} (hn : d.f (realPt (s.sign * x)) ∉ F '' Icc 0 c) :
    d.f (realPt (s.sign * x)) ∈ P ∪ F '' Ioc c 1 := by
  rcases B.bank x h0 with ⟨u, hu, h⟩ | h
  · refine Or.inr ⟨u, ⟨not_le.1 fun k => hn ⟨u, ⟨hu.1, k⟩, h⟩, hu.2⟩, h⟩
  · exact Or.inl h

theorem line_cts (hd : d.good) (s : Side) : Continuous fun x : ℝ => d.f (realPt (s.sign * x)) := by
  have h : Continuous fun x : ℝ => realPt (s.sign * x) :=
    OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (by fun_prop))
  exact continuousOn_univ.1 (hd.2.1.2.comp h.continuousOn fun x _ => line_cl _)

theorem line_lim (hd : d.good) (s : Side) : Tendsto (fun x : ℝ => d.f (realPt (s.sign * x))) atTop (𝓝 (d.f pole)) := by
  have h1 : Tendsto (fun x : ℝ => realPt (s.sign * x)) atTop (𝓝 pole) := by
    have h2 : Tendsto (fun x : ℝ => ((s.sign * x : ℝ) : ℂ)) atTop (Filter.coclosedCompact ℂ) := by
      rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
      refine tendsto_atTop_mono (fun x => ?_) tendsto_id
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, show |s.sign| = 1 by cases s <;> simp [Side.sign], one_mul]
      exact le_abs_self x
    exact OnePoint.tendsto_coe_infty.comp h2
  exact (hd.2.1.2 pole N4_5.pole_mem_closure_half).tendsto.comp
    (tendsto_nhdsWithin_iff.2 ⟨h1, Eventually.of_forall fun x => line_cl _⟩)

section
variable (B : Bank e d P s F) {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (hoff : ∀ u ∈ Icc 0 c, F u ∉ P)
include B hc hoff

/-- The far part of the bank is closed and does not hold the end. -/
theorem far_closed : IsClosed (P ∪ F '' Icc c 1) ∧ e.turn (pt 0) ∉ P ∪ F '' Icc c 1 := by
  refine ⟨B.closed.union (isCompact_Icc.image_of_continuousOn (B.cont.mono (Icc_subset_Icc_left hc.le))).isClosed, ?_⟩
  rintro (h | ⟨u, hu, h⟩)
  · exact hoff 0 ⟨le_rfl, hc.le⟩ (B.start ▸ h)
  · have := B.inj ⟨hc.le.trans hu.1, hu.2⟩ ⟨le_rfl, zero_le_one⟩ (h.trans B.start.symm)
    linarith [hu.1]

include hc1

/-- Once on the near part of the flank, the bank stays there. -/
theorem stays {x x' : ℝ} (h0 : 0 < x) (h1 : x < x') (hx : d.f (realPt (s.sign * x)) ∈ F '' Icc 0 c) :
    d.f (realPt (s.sign * x')) ∈ F '' Icc 0 c := by
  by_contra hn
  have hx' := B.ofs (h0.trans h1) hn
  have key : ∀ y, 0 < y → y < x' → ∀ u ∈ Ioc 0 c, d.f (realPt (s.sign * y)) = F u → False := fun y hy hyx u hu h =>
    after B.good.2.1 B.good.2.2 B.goal B.cont B.inj B.half B.start B.fin B.off B.root B.past B.tip s hy hyx hu.1
      (hu.2.trans_lt hc1) (fun v hv => hoff v ⟨hv.1, hv.2.trans hu.2⟩) h
      (hx'.imp_right fun ⟨v, hv, e⟩ => ⟨v, ⟨hu.2.trans_lt hv.1, hv.2⟩, e⟩)
  obtain ⟨u, hu, hxu⟩ := hx
  rcases hu.1.eq_or_lt with h | h
  swap
  · exact key x h0 h1 u ⟨h, hu.2⟩ hxu.symm
  -- the bank is at the end: a little before it is close to it
  obtain ⟨hcl, hE⟩ := far_closed B hc hoff
  have hxE : d.f (realPt (s.sign * x)) = e.turn (pt 0) := by rw [← hxu, ← h, B.start]
  have hop : IsOpen ((fun x : ℝ => d.f (realPt (s.sign * x))) ⁻¹' (P ∪ F '' Icc c 1)ᶜ) :=
    hcl.isOpen_compl.preimage (line_cts B.good s)
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hop x (by show d.f (realPt (s.sign * x)) ∉ _; rw [hxE]; exact hE)
  set y₀ := max (x / 2) (x - ε / 2) with hy₀
  have hy1 : y₀ < x := max_lt (by linarith) (by linarith)
  have hy2 : 0 < y₀ := (half_pos h0).trans_le (le_max_left _ _)
  have hin : ∀ y ∈ Icc y₀ x, d.f (realPt (s.sign * y)) = e.turn (pt 0) := fun y hy => by
    by_contra hne
    have hyb : y ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hy.1, hy.2, le_max_right (x / 2) (x - ε / 2)]
    have hyn : d.f (realPt (s.sign * y)) ∉ P ∪ F '' Icc c 1 := hb hyb
    rcases B.bank y (hy2.trans_le hy.1) with ⟨v, hv, h2⟩ | h2
    · rcases hv.1.eq_or_lt with h3 | h3
      · exact hne (by rw [← h2, ← h3, B.start])
      · refine key y (hy2.trans_le hy.1) (hy.2.trans_lt h1) v ⟨h3, le_of_not_ge fun h4 => hyn (Or.inr ⟨v, ⟨h4, hv.2⟩, h2⟩)⟩ h2.symm
    · exact hyn (Or.inl h2)
  have hσ : s.sign ≠ 0 := by cases s <;> simp [Side.sign]
  have h2 := N11_4Rga.fib_fin B.good (C := (fun y : ℝ => ((s.sign * y : ℝ) : ℂ)) '' Icc y₀ x)
    (isPreconnected_Icc.image _ (by fun_prop)) (by rintro _ ⟨y, -, rfl⟩; show 0 ≤ ((s.sign * y : ℝ) : ℂ).im; rw [ofReal_im])
    (y := e.turn (pt 0)) (by rintro _ ⟨y, hy, rfl⟩; exact hin y hy)
  have h3 := h2 ⟨y₀, ⟨le_rfl, hy1.le⟩, rfl⟩ ⟨x, ⟨hy1.le, le_rfl⟩, rfl⟩
  exact hy1.ne (mul_left_cancel₀ hσ (Complex.ofReal_injective h3))

/-- **The parameter at which the bank reaches the near part of its flank.** -/
theorem hit : ∃ y, 0 < y ∧ (∀ x, 0 < x → x < y → d.f (realPt (s.sign * x)) ∈ P ∪ F '' Ioc c 1) ∧
    ∀ x, y < x → d.f (realPt (s.sign * x)) ∈ F '' Icc 0 c := by
  obtain ⟨hcl, hE⟩ := far_closed B hc hoff
  set A : Set ℝ := {x | 0 < x ∧ d.f (realPt (s.sign * x)) ∈ F '' Icc 0 c} with hA
  have hbd : BddBelow A := ⟨0, fun x hx => hx.1.le⟩
  have hne : A.Nonempty := by
    have h1 := (line_lim B.good s).eventually (hcl.isOpen_compl.mem_nhds (B.goal ▸ hE : d.f pole ∈ (P ∪ F '' Icc c 1)ᶜ))
    obtain ⟨x, hx, h0⟩ := (h1.and (eventually_gt_atTop 0)).exists
    refine ⟨x, h0, ?_⟩
    by_contra hn
    exact hx ((B.ofs h0 hn).imp_right fun ⟨v, hv, h⟩ => ⟨v, ⟨hv.1.le, hv.2⟩, h⟩)
  have hN : IsClosed (F '' Icc 0 c) :=
    (isCompact_Icc.image_of_continuousOn (B.cont.mono (Icc_subset_Icc_right hc1.le))).isClosed
  have h0 : (0 : ℝ) ∈ (fun x : ℝ => d.f (realPt (s.sign * x))) ⁻¹' (F '' Icc 0 c)ᶜ := by
    show d.f (realPt (s.sign * 0)) ∉ _
    rw [mul_zero, N7_3Fin.realPt_zero]
    rintro ⟨u, hu, h⟩
    exact hoff u hu (h ▸ B.tip)
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 (hN.isOpen_compl.preimage (line_cts B.good s)) 0 h0
  refine ⟨sInf A, hε.trans_le (le_csInf hne fun x hx => not_lt.1 fun h => ?_), fun x hx hlt => ?_, fun x hx => ?_⟩
  · refine hb (?_ : x ∈ Metric.ball (0 : ℝ) ε) hx.2
    rwa [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx.1]
  · exact B.ofs hx fun h => notMem_of_lt_csInf hlt hbd ⟨hx, h⟩
  · obtain ⟨a, ha, hax⟩ := exists_lt_of_csInf_lt hne hx
    exact stays B hc hc1 hoff ha.1 hax ha.2

end

/-- Two times on a flank, with what is known of the levels before and after them. -/
structure Shore (e : End) (L n : ℝ) (P : Set Sph) (F : ℝ → Sph) (Hi Lo : Set Sph) (c₁ c₂ : ℝ) : Prop where
  pos : 0 < c₂
  le : c₂ ≤ c₁
  lt : c₁ < 1
  near : ∀ u ∈ Icc 0 c₁, F u ∈ e.near ((n + 5 / 8) * L)
  high : ∀ u ∈ Icc 0 c₂, F u ∈ Hi
  low : ∀ u ∈ Ioc c₁ 1, F u ∈ Lo
  below : ∀ u ∈ Ioc c₂ 1, F u ∉ e.near ((n + 11 / 8) * L)
  path : ∀ p ∈ P, p ∈ Lo ∧ p ∉ e.near ((n + 5 / 8) * L)

/-- Not near a level, so below any higher one. -/
theorem high_of {e : End} {a b : ℝ} (h : a < b) {q : Sph} (hq : q ∉ e.near a) : high (-b) (e.turn q) := by
  have h1 : ¬ low (-a) (e.turn q) := hq
  exact N10_8Fin.not_low_high (by linarith) h1

/-- **The readings from two shores.** -/
theorem reads_of_shores {L n : ℝ} (hL : 0 < L) {Hi Lo : Side → Set Sph} {P : Side → Set Sph} {G : Side → ℝ → Sph} {c₁ c₂ : Side → ℝ} {r : Side → ℝ}
    (B : ∀ s, Bank e d (P s) s (G s)) (S : ∀ s, Shore e L n (P s) (G s) (Hi s) (Lo s) (c₁ s) (c₂ s))
    (hr : ∀ s x, 0 < x → d.f (realPt (s.sign * x)) ∈ e.near ((n + 5 / 8) * L) → d.f (realPt (s.sign * x)) ∉ P s → d.w.cum s x = r s) :
    ∃ y z : Side → ℝ, Reads e L n Hi Lo d r y z := by
  have hoff : ∀ s, ∀ u ∈ Icc 0 (c₁ s), G s u ∉ P s := fun s u hu h => ((S s).path _ h).2 ((S s).near u hu)
  choose y y0 y1 y2 using fun s => hit (B s) ((S s).pos.trans_le (S s).le) (S s).lt (hoff s)
  choose z z0 z1 z2 using fun s => hit (B s) (S s).pos ((S s).le.trans_lt (S s).lt)
    fun u hu => hoff s u ⟨hu.1, hu.2.trans (S s).le⟩
  have e0 : ∀ s : Side, d.f (realPt (s.sign * 0)) = d.f (pt 0) := fun s => by rw [mul_zero, N7_3Fin.realPt_zero]
  refine ⟨y, z, ⟨fun s => ⟨y0 s, ?_⟩, fun s x hx hxz => ?_, fun s x hx => ?_, fun s x hx hxy => ?_, fun s x hx => ?_, fun s x hx => ?_⟩⟩
  · by_contra h
    obtain ⟨x, h1, h2⟩ := exists_between (not_le.1 h)
    obtain ⟨u, hu, hu'⟩ := z2 s x h1
    have huc : u ∈ Icc 0 (c₁ s) := ⟨hu.1, hu.2.trans (S s).le⟩
    rcases y1 s x ((z0 s).trans h1) h2 with h3 | ⟨v, hv, h3⟩
    · exact hoff s u huc (hu' ▸ h3)
    · have := (B s).inj ⟨((S s).pos.trans_le (S s).le).le.trans hv.1.le, hv.2⟩ ⟨hu.1, huc.2.trans (S s).lt.le⟩ (h3.trans hu'.symm)
      linarith [hv.1, huc.2]
  · have hP : ∀ p ∈ P s, high (-((n + 3 / 2) * L)) (e.turn p) := fun p hp => high_of (by nlinarith) ((S s).path p hp).2
    rcases hx.eq_or_lt with h | h
    · rw [← h, e0]; exact hP _ (B s).tip
    · rcases z1 s x h hxz with h3 | ⟨v, hv, h3⟩
      · exact hP _ h3
      · rw [← h3]; exact high_of (by nlinarith) ((S s).below v hv)
  · obtain ⟨u, hu, h⟩ := y2 s x hx
    rw [← h]; exact (S s).near u hu
  · rcases hx.eq_or_lt with h | h
    · rw [← h, e0]; exact ((S s).path _ (B s).tip).1
    · rcases y1 s x h hxy with h3 | ⟨v, hv, h3⟩
      · exact ((S s).path _ h3).1
      · rw [← h3]; exact (S s).low v hv
  · obtain ⟨u, hu, h⟩ := z2 s x hx
    rw [← h]; exact (S s).high u hu
  · obtain ⟨u, hu, h⟩ := y2 s x hx
    refine hr s x ((y0 s).trans hx) ?_ ?_
    · rw [← h]; exact (S s).near u hu
    · rw [← h]; exact hoff s u hu

end IGBlueprint.R11w.Rrd
