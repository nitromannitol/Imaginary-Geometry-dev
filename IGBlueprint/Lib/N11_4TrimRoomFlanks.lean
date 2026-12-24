import IGBlueprint.Lib.N11_4TrimChoiceSel
import IGBlueprint.Lib.N11_4TrimRegionFar

/-! # Node 11.4: the clauses of `Room` on the crossing and the trimmed flanks

`across`, `flankSimple`, `flankOff` and `flankWall` of `Choice.Room` at the trimmed record of a chord, in the
form which `Choice.roomFactsStep_of` takes. -/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.style.longLine false

noncomputable section

open MeasureTheory Set Filter Topology Complex Metric

namespace IGBlueprint.Lib.N11_4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg

namespace RoomPf

theorem rev_ends (c : Curve) : c.rev.start = c.finish ∧ c.rev.finish = c.start := by
  have hg : ContinuousOn (fun s => c.run (1 + (0 - 1) * s)) unitInterval :=
    (N11_3Fin.run_cont c).comp (by fun_prop) fun s hs => by
      constructor <;> linarith [hs.1, hs.2]
  obtain ⟨a, b⟩ := FarPf.run_ofFun_ends hg
  simp only [mul_zero, add_zero] at a
  rw [show (1 : ℝ) + (0 - 1) * 1 = 0 by ring] at b
  exact ⟨a, b⟩

/-- A curve stopped at a set meets it only at the end, and stays in the trace. -/
theorem through_facts (c : Curve) (A : Set Sph) :
    (∀ q ∈ (c.through A).trace, q ∈ A → q = (c.through A).finish) ∧ (c.through A).trace ⊆ c.trace ∧
      (c.through A).start = c.start := by
  have hτ : c.firstTime A ∈ unitInterval := N15_3G1Cut.firstTime_mem c _
  set τ := c.firstTime A with hτd
  have e : c.through A = N11_3Fin.seg c.run 0 τ := rfl
  have hF : ContinuousOn (fun x => c.run (0 + (τ - 0) * x)) unitInterval :=
    N11_3Fin.seg_cont (N11_3Fin.run_cont c) N11_3Fin.I0 hτ
  obtain ⟨h0, h1⟩ := FarPf.run_ofFun_ends hF
  have es : (c.through A).start = c.start := by
    simp only [mul_zero, add_zero] at h0
    exact h0
  have ef : (c.through A).finish = c.run τ := by
    rw [show (0 : ℝ) + (τ - 0) * 1 = τ by ring] at h1
    exact h1
  have et : (c.through A).trace = c.run '' Icc 0 τ := by
    rw [e, N11_3Fin.seg_trace (N11_3Fin.run_cont c) N11_3Fin.I0 hτ, uIcc_of_le hτ.1]
  refine ⟨fun q hq hqA => ?_, ?_, es⟩
  · rw [et] at hq
    obtain ⟨u, hu, rfl⟩ := hq
    have hle : τ ≤ u := by
      rw [hτd]
      exact csInf_le ⟨0, fun s hs => by
        rcases hs with rfl | hs
        exacts [zero_le_one, hs.1.1]⟩ (mem_insert_of_mem _ ⟨⟨hu.1, hu.2.trans hτ.2⟩, hqA⟩)
    rw [ef, le_antisymm hu.2 hle]
  · rw [et]
    rintro q ⟨u, hu, rfl⟩
    exact ⟨u, ⟨hu.1, hu.2.trans hτ.2⟩, rfl⟩

variable {J₀ J₁ : Junction} {κ : Shape} {r₀ r₁ : Side → ℝ} {ρ : Side → Sph → ℝ} {N₀ : ℕ} {B₀ : ℝ} {x : MidChord}

/-- The crossing of the box by the path's chord is a crossing in the frozen sense: its open trace misses the two
transverse sides. -/
theorem cross_across (hJ : J₀.OK) (hκ : J₀.allows κ) (hx : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀) :
    (J₀.box κ).F.box.across (x.cross J₀ κ) := by
  obtain ⟨hs, hv, hw, ht⟩ := cross_crosses hJ hκ hx
  set B := (J₀.box κ).F.box with hB
  set P := x.past J₀ κ with hP
  have hPw : P = B.toW P := hx.front.1
  set u := P.rev.through B.v with hu
  have e : x.cross J₀ κ = u.rev := by
    show ((B.toW P).rev.through B.v).rev = u.rev
    rw [← hPw]
  have fv := through_facts P.rev B.v
  have fw := through_facts P B.w
  have utr : u.rev.trace = u.trace := N14_1.trace_rev_eq u
  have atv : ∀ q ∈ (x.cross J₀ κ).trace, q ∈ B.v → q = (x.cross J₀ κ).start := by
    intro q hq hqv
    rw [e, utr] at hq
    rw [e, (rev_ends u).1]
    exact fv.1 q hq hqv
  have atw : ∀ q ∈ (x.cross J₀ κ).trace, q ∈ B.w → q = (x.cross J₀ κ).finish := by
    intro q hq hqw
    rw [e, utr] at hq
    rw [e, (rev_ends u).2, hu, fv.2.2, (rev_ends P).1]
    have h1 : q ∈ P.trace := N14_1.trace_rev_eq P ▸ fv.2.1 hq
    have e1 : P = P.through B.w := hPw
    have h2 := fw.1 q (e1 ▸ h1) hqw
    rwa [← e1] at h2
  refine ⟨hs, hv, hw, ht, ?_⟩
  rw [disjoint_left]
  rintro q ⟨s, hs01, rfl⟩ (h | h)
  · have hsI : s ∈ unitInterval := Ioo_subset_Icc_self hs01
    have := atv _ ⟨s, hsI, rfl⟩ h
    exact hs01.1.ne' (hs hsI N11_3Fin.I0 this)
  · have hsI : s ∈ unitInterval := Ioo_subset_Icc_self hs01
    have := atw _ ⟨s, hsI, rfl⟩ h
    exact hs01.2.ne (hs hsI N11_3Fin.I1 this)

theorem cut_depth {J : Junction} (hJ : J.OK) {t : Side} {D : ℝ} {p : Sph} (h : p ∈ cutOf J κ t D) :
    D - J.L / 2 ≤ J.e.sign * level p := by
  have hL := hJ.pos
  have hends := FarPf.cut_off_ends hJ h
  unfold cutOf at h
  cases e : J.flank κ t with
  | none =>
    rw [e] at h
    change p ∈ atLevel (J.e.sign * J.deep D) at h
    have hlv : level p = J.e.sign * J.deep D := by
      have a : ¬ J.e.sign * J.deep D < level p := fun k => h.1 (Or.inr ⟨hends.1, k⟩)
      have b : ¬ level p < J.e.sign * J.deep D := fun k => h.2 (Or.inr ⟨hends.2, k⟩)
      exact le_antisymm (not_lt.1 a) (not_lt.1 b)
    have hd : J.e.sign * level p = J.deep D := by
      rw [hlv]
      cases J.e <;> simp [End.sign]
    have : D ≤ J.deep D := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hL.le)
    linarith
  | some P =>
    rw [e] at h
    obtain ⟨hB, hA, -, -, h0, -⟩ := flank_facts hJ e
    obtain ⟨q, ⟨w, hw, ew⟩, eq⟩ := h
    have hqa : q ∈ P.X.B.area := ⟨w, hw.1, ew⟩
    have hqh : q ∈ half := hB.2.2 hqa
    have h1 := depth_dil J.e (D + P.off) hqh
    rw [eq] at h1
    have h2 := (depth_box J.e hB hA hqa).1
    linarith

theorem firstTime_hit (c : Curve) {p : Sph} (h : p ∈ c.trace) :
    c.firstTime {p} ∈ unitInterval ∧ c.run (c.firstTime {p}) = p := by
  refine ⟨N15_3G1Cut.firstTime_mem c _, ?_⟩
  obtain ⟨u, hu, eu⟩ := h
  have hne : {s ∈ unitInterval | c.run s ∈ ({p} : Set Sph)}.Nonempty := ⟨u, hu, eu⟩
  have hcl : IsClosed {s ∈ unitInterval | c.run s ∈ ({p} : Set Sph)} :=
    (N11_3Fin.run_cont c).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hbd : BddBelow {s ∈ unitInterval | c.run s ∈ ({p} : Set Sph)} := ⟨0, fun s hs => hs.1.1⟩
  have hm := hcl.csInf_mem hne hbd
  have e1 : c.firstTime {p} = sInf {s ∈ unitInterval | c.run s ∈ ({p} : Set Sph)} := by
    unfold Curve.firstTime
    rw [csInf_insert hbd hne]
    exact min_eq_right hm.1.2
  rw [e1]
  exact hm.2

theorem seg_simple {c : Curve} (hc : c.Simple) {a b : ℝ} (ha : a ∈ unitInterval) (hb : b ∈ unitInterval)
    (hab : a ≠ b) : (N11_3Fin.seg c.run a b).Simple := by
  have hF : ContinuousOn (fun x => c.run (a + (b - a) * x)) unitInterval :=
    N11_3Fin.seg_cont (N11_3Fin.run_cont c) ha hb
  obtain ⟨φ, -, -, -, -, -, surj, run⟩ := N11_1FinFin.clock_exists hF
  have mt : ∀ s ∈ unitInterval, a + (b - a) * s ∈ unitInterval := by
    intro s hs
    constructor <;> nlinarith [ha.1, ha.2, hb.1, hb.2, hs.1, hs.2]
  intro r₁ h₁ r₂ h₂ e
  obtain ⟨s₁, hs₁, rfl⟩ := surj r₁ h₁
  obtain ⟨s₂, hs₂, rfl⟩ := surj r₂ h₂
  have e' : c.run (a + (b - a) * s₁) = c.run (a + (b - a) * s₂) :=
    (run s₁ hs₁).symm.trans (e.trans (run s₂ hs₂))
  have h := hc (mt s₁ hs₁) (mt s₂ hs₂) e'
  have : s₁ = s₂ := mul_left_cancel₀ (sub_ne_zero.2 hab.symm) (add_left_cancel h)
  rw [this]

/-- The cuts of one trimmed flank. -/
def cuts (J₀ J₁ : Junction) (κ : Shape) (x : MidChord) (t : Side) : PairOfCuts :=
  fun e => if e = J₀.e then cutOf J₀ κ t x.D₀ else cutOf J₁ κ t x.D₁

/-- The two cut points of a flank are on it, on their cuts, away from the two ends and distinct. -/
theorem cut_points (E : MidChord.Ends J₀ J₁) (hx : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀) (hs : HalfFlanks x) (t : Side) :
    ∃ p₀ p₁ : Sph, (p₀ ∈ (x.c t).trace ∧ p₀ ∈ cutOf J₀ κ t x.D₀) ∧ (p₁ ∈ (x.c t).trace ∧ p₁ ∈ cutOf J₁ κ t x.D₁) ∧
      p₀ ≠ p₁ ∧ ((x.c t).cutTo J₀.e (cuts J₀ J₁ κ x t J₀.e)).finish = p₀ ∧
      ((x.c t).cutTo J₁.e (cuts J₀ J₁ κ x t J₁.e)).finish = p₁ := by
  have g₀ : cuts J₀ J₁ κ x t J₀.e = cutOf J₀ κ t x.D₀ := if_pos rfl
  have g₁ : cuts J₀ J₁ κ x t J₁.e = cutOf J₁ κ t x.D₁ := if_neg fun h => E.other h.symm
  have h0 := finish_cutTo J₀.e (isClosed_cutOf (flankBoxes E.ok₀ κ) t x.D₀) (meets_cutOf (hs t).1 (hx.flanks₀ t))
  have h1 := finish_cutTo J₁.e (isClosed_cutOf (flankBoxes E.ok₁ κ) t x.D₁) (meets_cutOf (hs t).1 (hx.flanks₁ t))
  refine ⟨_, _, ⟨h0.2, h0.1⟩, ⟨h1.2, h1.1⟩, fun e => ?_, by rw [g₀], by rw [g₁]⟩
  have d0 := cut_depth E.ok₀ h0.1
  have d1 := cut_depth E.ok₁ h1.1
  rw [← e] at d1
  have hsign : J₁.e.sign = -J₀.e.sign := by
    have ho := E.other
    cases a : J₀.e <;> cases b : J₁.e <;> rw [a, b] at ho <;> first | exact absurd rfl ho | simp [End.sign]
  rw [hsign, neg_mul, ← E.scale] at d1
  have hsum : 38 * J₀.L ≤ x.D₀ + x.D₁ := by
    have k := hx.apart
    unfold MidChord.height₀ MidChord.height₁ at k
    have o0 := (FarPf.box_off (κ := κ) E.ok₀).2
    have o1 := (FarPf.box_off (κ := κ) E.ok₁).2
    rw [← E.scale] at o1
    linarith
  linarith [E.ok₀.pos]

/-- The trimmed flank is the piece of the flank between two distinct times at which it is at the two cut points. -/
theorem trim_flank (E : MidChord.Ends J₀ J₁) (hx : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀) (hs : HalfFlanks x) (t : Side) :
    ∃ a ∈ unitInterval, ∃ b ∈ unitInterval, a ≠ b ∧ (trim J₀ J₁ κ x).2.1 t = N11_3Fin.seg (x.c t).run a b ∧
      (x.c t).run a ∈ ((trim J₀ J₁ κ x).2.1 t).trace ∧ (x.c t).run b ∈ ((trim J₀ J₁ κ x).2.1 t).trace ∧
      (((x.c t).run a ∈ cutOf J₀ κ t x.D₀ ∨ (x.c t).run b ∈ cutOf J₀ κ t x.D₀) ∧
        ((x.c t).run a ∈ cutOf J₁ κ t x.D₁ ∨ (x.c t).run b ∈ cutOf J₁ κ t x.D₁)) := by
  obtain ⟨p₀, p₁, ⟨t₀, c₀⟩, ⟨t₁, c₁⟩, ne, f₀, f₁⟩ := cut_points E hx hs t
  set g := cuts J₀ J₁ κ x t with hg
  set qb := ((x.c t).cutTo .bottom (g .bottom)).finish with hqb
  set qt := ((x.c t).cutTo .top (g .top)).finish with hqt
  have pick : (qb = p₀ ∧ qt = p₁) ∨ (qb = p₁ ∧ qt = p₀) := by
    have ho := E.other
    cases a : J₀.e <;> cases b : J₁.e <;> rw [a, b] at ho
    · exact absurd rfl ho
    · rw [a] at f₀; rw [b] at f₁; exact Or.inl ⟨f₀, f₁⟩
    · rw [a] at f₀; rw [b] at f₁; exact Or.inr ⟨f₁, f₀⟩
    · exact absurd rfl ho
  have mb : qb ∈ (x.c t).trace := by
    rcases pick with ⟨u, -⟩ | ⟨u, -⟩ <;> rw [u] <;> assumption
  have mt : qt ∈ (x.c t).trace := by
    rcases pick with ⟨-, u⟩ | ⟨-, u⟩ <;> rw [u] <;> assumption
  have nebt : qb ≠ qt := by
    rcases pick with ⟨u, v⟩ | ⟨u, v⟩ <;> rw [u, v]
    exacts [ne, ne.symm]
  obtain ⟨aI, ra⟩ := firstTime_hit (x.c t) mb
  obtain ⟨bI, rb⟩ := firstTime_hit (x.c t) mt
  set a := (x.c t).firstTime {qb} with ha
  set b := (x.c t).firstTime {qt} with hb
  have hab : a ≠ b := fun e => nebt (ra.symm.trans (e ▸ rb))
  have eq : (trim J₀ J₁ κ x).2.1 t = N11_3Fin.seg (x.c t).run a b := rfl
  have tr : ((trim J₀ J₁ κ x).2.1 t).trace = (x.c t).run '' uIcc a b := by
    rw [eq, N11_3Fin.seg_trace (N11_3Fin.run_cont _) aI bI]
  refine ⟨a, aI, b, bI, hab, eq, tr ▸ mem_image_of_mem _ left_mem_uIcc, tr ▸ mem_image_of_mem _ right_mem_uIcc, ?_⟩
  rw [ra, rb]
  rcases pick with ⟨u, v⟩ | ⟨u, v⟩ <;> rw [u, v]
  · exact ⟨Or.inl c₀, Or.inr c₁⟩
  · exact ⟨Or.inr c₀, Or.inl c₁⟩

theorem flank_simple (E : MidChord.Ends J₀ J₁) (hx : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀) (hs : HalfFlanks x) (t : Side) :
    ((trim J₀ J₁ κ x).2.1 t).Simple := by
  obtain ⟨a, ha, b, hb, hab, e, -⟩ := trim_flank E hx hs t
  rw [e]
  exact seg_simple (hs t).2 ha hb hab

theorem flank_off (E : MidChord.Ends J₀ J₁) (hx : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀) (hs : HalfFlanks x) (t : Side) :
    pt 0 ∉ ((trim J₀ J₁ κ x).2.1 t).trace ∧ pole ∉ ((trim J₀ J₁ κ x).2.1 t).trace := by
  have key : ∀ q : Sph, q = pt 0 ∨ q = pole → q ∉ ((x.c t).betweenCuts (cuts J₀ J₁ κ x t)).trace := by
    intro q hq
    refine FarPf.between_off_ends (hs t).2 (hs t).1 (cuts J₀ J₁ κ x t) (fun e => ?_) hq
    by_cases he : e = J₀.e
    · have g : cuts J₀ J₁ κ x t e = cutOf J₀ κ t x.D₀ := if_pos he
      rw [g]
      have h := finish_cutTo e (isClosed_cutOf (flankBoxes E.ok₀ κ) t x.D₀) (meets_cutOf (hs t).1 (hx.flanks₀ t))
      exact ⟨h.2, FarPf.cut_off_ends E.ok₀ h.1⟩
    · have g : cuts J₀ J₁ κ x t e = cutOf J₁ κ t x.D₁ := if_neg he
      rw [g]
      have h := finish_cutTo e (isClosed_cutOf (flankBoxes E.ok₁ κ) t x.D₁) (meets_cutOf (hs t).1 (hx.flanks₁ t))
      exact ⟨h.2, FarPf.cut_off_ends E.ok₁ h.1⟩
  exact ⟨key _ (Or.inl rfl), key _ (Or.inr rfl)⟩

/-- At an end where the flank has no label its cut point is on the boundary. -/
theorem cut_wall {J : Junction} (hJ : J.OK) {t : Side} {D H : ℝ} {c : Curve} (hH : H ≤ D + J.L)
    (hfk : J.flank κ t = none) (f : J.flankOK (J.flank κ t) t D H c) {p : Sph} (hp : p ∈ c.trace)
    (hc : p ∈ cutOf J κ t D) : p ∉ half := by
  intro hph
  have hL := hJ.pos
  have hends := FarPf.cut_off_ends hJ hc
  unfold cutOf at hc
  rw [hfk] at hc f
  change p ∈ atLevel (J.e.sign * J.deep D) at hc
  have hlv : level p = J.e.sign * J.deep D := by
    have a : ¬ J.e.sign * J.deep D < level p := fun k => hc.1 (Or.inr ⟨hends.1, k⟩)
    have b : ¬ level p < J.e.sign * J.deep D := fun k => hc.2 (Or.inr ⟨hends.2, k⟩)
    exact le_antisymm (not_lt.1 a) (not_lt.1 b)
  have hd : J.e.sign * level p = J.deep D := by
    rw [hlv]
    cases J.e <;> simp [End.sign]
  have : D ≤ J.deep D := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hL.le)
  have hnear : p ∈ J.e.near (H - 20 * J.L) := (mem_near_iff _ _ hph).2 (by linarith)
  exact N10_9Fin.ray_not_half (f ⟨hp, hnear⟩) hph

theorem flank_wall (E : MidChord.Ends J₀ J₁) (hx : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀) (hs : HalfFlanks x) (t : Side)
    (hn : J₀.flank κ t = none ∨ J₁.flank κ t = none) : (((trim J₀ J₁ κ x).2.1 t).trace ∩ halfᶜ).Nonempty := by
  obtain ⟨a, ha, b, hb, -, -, ma, mb, h0, h1⟩ := trim_flank E hx hs t
  have ta : (x.c t).run a ∈ (x.c t).trace := ⟨a, ha, rfl⟩
  have tb : (x.c t).run b ∈ (x.c t).trace := ⟨b, hb, rfl⟩
  have o0 : x.height₀ J₀ κ ≤ x.D₀ + J₀.L := by
    unfold MidChord.height₀
    linarith [(FarPf.box_off (κ := κ) E.ok₀).2]
  have o1 : x.height₁ J₁ κ ≤ x.D₁ + J₁.L := by
    unfold MidChord.height₁
    linarith [(FarPf.box_off (κ := κ) E.ok₁).2]
  rcases hn with hn | hn
  · have w : ∀ p, p ∈ (x.c t).trace → p ∈ cutOf J₀ κ t x.D₀ → p ∈ halfᶜ := fun p hp hc =>
      cut_wall E.ok₀ o0 hn (hx.flanks₀ t) hp hc
    rcases h0 with h | h
    exacts [⟨_, ma, w _ ta h⟩, ⟨_, mb, w _ tb h⟩]
  · have w : ∀ p, p ∈ (x.c t).trace → p ∈ cutOf J₁ κ t x.D₁ → p ∈ halfᶜ := fun p hp hc =>
      cut_wall E.ok₁ o1 hn (hx.flanks₁ t) hp hc
    rcases h1 with h | h
    exacts [⟨_, ma, w _ ta h⟩, ⟨_, mb, w _ tb h⟩]

end RoomPf

open RoomPf

namespace Choice

/-- **`Room.across` on the trimmed records.** -/
theorem roomAcross : Every .redraw fun J₀ J₁ r₀ r₁ ρ N₀ B₀ _ _ _ _ =>
    ∀ x : MidChord, x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀ → HalfFlanks x →
      (J₀.box .redraw).F.box.across (trim J₀ J₁ .redraw x).2.2 := by
  intro J₀ J₁ r₀ r₁ ρ N₀ B₀ phys W S x₀ st _ _ _ x hx _
  exact cross_across st.ends.ok₀ st.allows₀ hx

/-- **`Room.flankSimple` on the trimmed records.** -/
theorem roomFlankSimple : Every .redraw fun J₀ J₁ r₀ r₁ ρ N₀ B₀ _ _ _ _ =>
    ∀ x : MidChord, x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀ → HalfFlanks x →
      ∀ t, ((trim J₀ J₁ .redraw x).2.1 t).Simple := by
  intro J₀ J₁ r₀ r₁ ρ N₀ B₀ phys W S x₀ st _ _ _ x hx hs t
  exact flank_simple st.ends hx hs t

/-- **`Room.flankOff` on the trimmed records.** -/
theorem roomFlankOff : Every .redraw fun J₀ J₁ r₀ r₁ ρ N₀ B₀ _ _ _ _ =>
    ∀ x : MidChord, x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀ → HalfFlanks x →
      ∀ t, pt 0 ∉ ((trim J₀ J₁ .redraw x).2.1 t).trace ∧ pole ∉ ((trim J₀ J₁ .redraw x).2.1 t).trace := by
  intro J₀ J₁ r₀ r₁ ρ N₀ B₀ phys W S x₀ st _ _ _ x hx hs t
  exact flank_off st.ends hx hs t

/-- **`Room.flankWall` on the trimmed records.** -/
theorem roomFlankWall : Every .redraw fun J₀ J₁ r₀ r₁ ρ N₀ B₀ _ _ _ _ =>
    ∀ x : MidChord, x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀ → HalfFlanks x →
      ∀ t, J₀.flank .redraw t = none ∨ J₁.flank .redraw t = none →
        (((trim J₀ J₁ .redraw x).2.1 t).trace ∩ halfᶜ).Nonempty := by
  intro J₀ J₁ r₀ r₁ ρ N₀ B₀ phys W S x₀ st _ _ _ x hx hs t hn
  exact flank_wall st.ends hx hs t hn

end Choice
end IGBlueprint.Lib.N11_4
