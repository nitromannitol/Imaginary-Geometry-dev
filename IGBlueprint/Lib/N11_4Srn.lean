import IGBlueprint.Lib.N11_4SrnCom
import IGBlueprint.Lib.N11_4SqmPth
import IGBlueprint.Lib.N14_1FinTrcTrfRst

/-! # Node 11.4, the middle of a walk: `LineStep` (B4 of `SetStepB`)

`far_bank`: a flank `ζ` of the lane which runs from the far end `b` and does not meet the path before the time `τ` is run on its side of the line of the chart,
from the pole on. First the same is said for the chart of the lane, where nothing is between `ζ` and the end; so near these points the lane belongs to the domain.
`lineStep`: **`LineStep`**. -/

set_option autoImplicit false
open Set Filter Topology
open scoped Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Srn
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdn IGBlueprint.Lib.N11_4Ssn IGBlueprint.Lib.N11_4Ssa
open IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sdj IGBlueprint.Lib.N11_4Sdm IGBlueprint.Lib.N11_4Sqm
open IGBlueprint.Lib.N11_4Scw (Rdy)
open IGBlueprint.Lib.N11_4Sqg (Pair up sideOf Order)
open IGBlueprint.Lib.N12_2Fin (tip)
open IGBlueprint.Lib.N11_3Fin (I0 I1)

local notation "I" => unitInterval

variable {A : Scheme} {Φ : Strand A} {N₀ : ℕ} {B₀ : ℝ} {z : Pt} {ζ : Curve}

/-- The flank `ζ`, from the far end on, in the picture. -/
def run (Φ : Strand A) (ζ : Curve) (r : ℝ) : Sph := up Φ Φ.b ((hat Φ ζ).run r)

theorem up_cont (Φ : Strand A) (e : End) : Continuous (up Φ e) := N17_2Rev.continuous_dilation (Real.exp_pos _)
theorem up_inj (Φ : Strand A) (e : End) : Function.Injective (up Φ e) := N6_5.dilation_inj (Real.exp_pos _).ne'

theorem up_zm (e : End) (p : Sph) : up Φ e (zm e (Φ.h e) p) = p := zm_inj e (Φ.h e) (zm_dil e _ _)

theorem run_cont (Φ : Strand A) (ζ : Curve) : ContinuousOn (run Φ ζ) I := (up_cont Φ _).comp_continuousOn (N11_3Fin.run_cont _)

theorem run_inj (hs : ζ.Simple) (hh : ζ.trace ⊆ closure half) : InjOn (run Φ ζ) I := fun _ ha _ hb e => hat_simple Φ hs hh ha hb (up_inj Φ _ e)

theorem run_mem {r : ℝ} (hr : r ∈ I) : run Φ ζ r ∈ ζ.trace := by
  have : (hat Φ ζ).run r ∈ (hat Φ ζ).trace := ⟨r, hr, rfl⟩
  rw [hat_trace] at this
  obtain ⟨q, hq, e⟩ := this
  unfold run; rw [← e, up_zm]; exact hq

theorem run_onto {p : Sph} (hp : p ∈ ζ.trace) : ∃ r ∈ I, run Φ ζ r = p := by
  have : zm Φ.b (Φ.h Φ.b) p ∈ (hat Φ ζ).trace := by rw [hat_trace]; exact mem_image_of_mem _ hp
  obtain ⟨r, hr, e⟩ := this
  exact ⟨r, hr, by unfold run; rw [e, up_zm]⟩

theorem run_zero (hc : halfChord ζ) : run Φ ζ 0 = tip Φ.b := by
  have h3 : (hat Φ ζ).start = zm Φ.b (Φ.h Φ.b) (Φ.b.outward ζ).start := N62_6Fin.start_map' (zm_cont _ _).continuousOn
  show up Φ Φ.b (hat Φ ζ).start = _
  rw [h3, up_zm, N12_2Fin.out_start hc]

theorem run_one (hc : halfChord ζ) : run Φ ζ 1 = tip Φ.a := by
  have h3 : (hat Φ ζ).finish = zm Φ.b (Φ.h Φ.b) (Φ.b.outward ζ).finish := N62_6Fin.finish_map' (zm_cont _ _).continuousOn
  show up Φ Φ.b (hat Φ ζ).finish = _
  rw [h3, up_zm, N12_2Fin.out_finish hc]
  exact congrArg tip (oth_B Φ.i)

theorem end_or (Φ : Strand A) (e : End) : e = Φ.a ∨ e = Φ.b := by
  show e = endA Φ.i ∨ e = endB Φ.i
  cases Φ.i <;> cases e <;> simp [endA, endB]

theorem open_of (hc : halfChord ζ) {p : Sph} (hp : p ∈ ζ.trace) (h : ∀ e : End, p ≠ tip e) : p ∈ ζ.openTrace := by
  obtain ⟨t, ht, e⟩ := hp
  refine ⟨t, ⟨lt_of_le_of_ne ht.1 fun k => h .bottom ?_, lt_of_le_of_ne ht.2 fun k => h .top ?_⟩, e⟩
  · rw [← e, ← k]; exact hc.1
  · rw [← e, k]; exact hc.2.1

theorem open_tip (hs : ζ.Simple) (hc : halfChord ζ) {p : Sph} (hp : p ∈ ζ.openTrace) (e : End) : p ≠ tip e := by
  obtain ⟨t, ht, rfl⟩ := hp
  intro k
  cases e
  · exact ht.1.ne' (hs ⟨ht.1.le, ht.2.le⟩ I0 (k.trans hc.1.symm))
  · exact ht.2.ne (hs ⟨ht.1.le, ht.2.le⟩ I1 (k.trans hc.2.1.symm))

theorem run_open (hs : ζ.Simple) (hc : halfChord ζ) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) : run Φ ζ r ∈ ζ.openTrace := by
  have hi := run_inj (Φ := Φ) hs hc.2.2
  refine open_of hc (run_mem ⟨hr.1.le, hr.2.le⟩) fun e h => ?_
  rcases end_or Φ e with rfl | rfl
  · exact hr.2.ne (hi ⟨hr.1.le, hr.2.le⟩ I1 (h.trans (run_one hc).symm))
  · exact hr.1.ne' (hi ⟨hr.1.le, hr.2.le⟩ I0 (h.trans (run_zero hc).symm))

/-- **A flank from the far end on, on the line of the chart.** `s` is its side in the chart of the lane, `t` that in the chart of the domain. -/
theorem far_bank (h : Ready Φ N₀ B₀ z) {φ : SphereMap} {V : Region} {s₀ : Side}
    (L : N11_4Sdp.Lane Φ.a Φ.s (flk Φ z.x z.y Φ.s) z.x s₀ φ V) (hRV : z.d.region ⊆ V) (hs : ζ.Simple) (hc : halfChord ζ) (s t : Side)
    (hb : bank φ s = ζ.openTrace) {G : Set Sph} (hG : bank z.d.f t.opp ⊆ G ∪ z.P.trace) (hd : Disjoint ζ.openTrace G) (hl : z.d.launch ∈ z.P.trace)
    {τ : ℝ} (h0 : 0 < τ) (h1 : τ ≤ 1) (off : ∀ r ∈ Ico 0 τ, run Φ ζ r ∉ z.P.trace) :
    (∃ g : ℝ → ℝ, ContinuousOn g (Ioc 0 τ) ∧ StrictAntiOn g (Ioc 0 τ) ∧ 0 ≤ g τ ∧ (∀ r ∈ Ioo 0 τ, 0 < g r) ∧
      (∀ r ∈ Ioc 0 τ, z.d.f (realPt (t.sign * g r)) = run Φ ζ r) ∧ ∀ r ∈ Ioc 0 τ, ∀ m, g r ≤ m → ∃ r' ∈ Ioc 0 r, g r' = m) ∧
    ∀ r ∈ Ico 0 τ, ∀ v ∈ closure half, ∀ v' ∈ closure half, z.d.f v = run Φ ζ r → z.d.f v' = run Φ ζ r → v = v' := by
  have hp : (pole : Sph) ∈ closure half := N4_5.pole_mem_closure_half
  have pn : (pole : Sph) ∉ half := by rintro ⟨w, -, e⟩; exact OnePoint.coe_ne_infty w e
  have rn : ∀ x : ℝ, realPt x ∉ half := by
    rintro x ⟨w, hw, e⟩
    have : (0 : ℝ) < w.im := hw
    rw [OnePoint.coe_injective e] at this
    exact absurd this (lt_irrefl _)
  have cl : ∀ x : ℝ, realPt x ∈ closure half := N11_4Rtw.real_cl
  have hf : Extended z.d.f half z.d.region := h.good.2.1
  have ss : ∀ s : Side, s.sign * s.sign = 1 := fun s => by cases s <;> norm_num [Side.sign]
  have hI : ∀ {r}, r ∈ Ico 0 τ → r ∈ I := fun hr => ⟨hr.1, hr.2.le.trans h1⟩
  have ri := run_inj (Φ := Φ) hs hc.2.2
  have ic : InjOn (run Φ ζ) (Ico 0 τ) := ri.mono fun r hr => hI hr
  have cc : ContinuousOn (run Φ ζ) (Icc 0 τ) := (run_cont Φ ζ).mono (Icc_subset_Icc le_rfl h1)
  have gp : φ pole = run Φ ζ 0 := by rw [run_zero hc, L.goal, ends_turn, N11_4Sdj.turn_zero]
  have fp : z.d.f pole = run Φ ζ 0 := by rw [run_zero hc]; exact h.goal.trans (N11_4Sdj.turn_zero _)
  have hV : V ⊆ half \ ⋃ t, (flk Φ z.x z.y t).trace := fun p hp => by
    have h3 := comp_sub L.comp hp
    refine ⟨h3.1, fun h4 => h3.2 ?_⟩
    obtain ⟨t, ht⟩ := mem_iUnion.1 h4
    by_cases k : t = Φ.s
    · rw [k] at ht; exact Or.inl ht
    · rw [show flk Φ z.x z.y t = z.x from ite_eq_right k] at ht; exact Or.inr ht
  have hK : IsClosed z.P.trace := N9_8.isClosed_trace _
  -- in the chart of the lane
  obtain ⟨g, -, -, -, -, g1, g2⟩ := bank_line L.chart.2 h0 cc s gp (fun r hr => by
      obtain ⟨_, ⟨x, hx, rfl⟩, e⟩ := (hb ▸ run_open hs hc ⟨hr.1, hr.2.trans_le h1⟩ : run Φ ζ r ∈ bank φ s)
      exact ⟨s.sign * x, hx, by rw [← mul_assoc, ss, one_mul]; exact e⟩)
    (fun r _ v hv v' hv' e e' => L.inj hv hv' (e.trans e'.symm)) ic
  have b0 : Beside φ z.d.region pole := beside_of L.chart L.inj hf hRV hK h.region hV hp (gp ▸ off 0 ⟨le_rfl, h0⟩) hp (fp.trans gp.symm)
  have bs : ∀ r ∈ Ico 0 τ, ∃ u ∈ closure half, u ∉ half ∧ φ u = run Φ ζ r ∧ Beside φ z.d.region u := by
    intro r hr
    rcases hr.1.eq_or_lt with rfl | r0
    · exact ⟨pole, hp, pn, gp, b0⟩
    have hr' : r ∈ Ioc 0 τ := ⟨r0, hr.2.le⟩
    refine ⟨_, cl _, rn _, g1 r hr', ?_⟩
    set R : Set Sph := (fun x : ℝ => realPt (s.sign * x)) '' Ici (g r) with hR
    have rc : Continuous fun x : ℝ => realPt (s.sign * x) := (OnePoint.continuous_coe.comp Complex.continuous_ofReal).comp (continuous_const.mul continuous_id)
    have Rc : IsPreconnected R := isPreconnected_Ici.image _ rc.continuousOn
    have hpR : pole ∈ closure R := mem_closure_of_tendsto (N11_4Rtw.line_pole s) ((eventually_ge_atTop (g r)).mono fun x hx => ⟨x, hx, rfl⟩)
    refine beside_spread L.chart hK h.region hV (Rc.subset_closure (subset_insert pole R) (insert_subset hpR subset_closure))
      (insert_subset hp (by rintro _ ⟨x, -, rfl⟩; exact cl _)) ?_ (mem_insert _ _) b0 (mem_insert_of_mem _ ⟨g r, self_mem_Ici, rfl⟩)
    rintro _ (rfl | ⟨x, hx, rfl⟩)
    · rw [gp]; exact off 0 ⟨le_rfl, h0⟩
    · obtain ⟨r', h2, rfl⟩ := g2 r hr' x hx
      show φ (realPt (s.sign * g r')) ∉ _
      rw [g1 r' ⟨h2.1, h2.2.trans hr'.2⟩]; exact off r' ⟨h2.1.le, h2.2.trans_lt hr.2⟩
  have un : ∀ r ∈ Ico 0 τ, ∀ v ∈ closure half, ∀ v' ∈ closure half, z.d.f v = run Φ ζ r → z.d.f v' = run Φ ζ r → v = v' := by
    intro r hr v hv v' hv' e e'
    obtain ⟨u, hu, -, hu1, hu2⟩ := bs r hr
    exact hu2.uniq L.chart L.inj hf hRV L.sub hu hv hv' (e.trans hu1.symm) (e'.trans hu1.symm)
  refine ⟨bank_line hf.2 h0 cc t fp (fun r hr => ?_) un ic, un⟩
  have hr' : r ∈ Ico 0 τ := ⟨hr.1.le, hr.2⟩
  obtain ⟨u, hu, hn, hu1, hu2⟩ := bs r hr'
  obtain ⟨v, hv, e⟩ := hu2.exists L.chart hf hu
  have e1 := e.trans hu1
  rcases line_or hv (off_half L.chart L.inj hf hRV hu hn e) with rfl | ⟨x, rfl⟩
  · exact absurd (ic hr' ⟨le_rfl, h0⟩ (e1.symm.trans fp)) hr.1.ne'
  have x0 : x ≠ 0 := by
    rintro rfl
    exact off r hr' (e1 ▸ (by rw [N7_3Fin.realPt_zero]; exact hl))
  have key : 0 < t.sign * x := by
    by_contra k
    have h3 : x ∈ t.opp.ray := by
      have h4 : t.sign * x ≠ 0 := mul_ne_zero (fun h => by have := ss t; rw [h] at this; norm_num at this) x0
      show 0 < t.opp.sign * x
      have h5 : t.opp.sign = -t.sign := by cases t <;> norm_num [Side.sign, Side.opp]
      rw [h5, neg_mul]; exact neg_pos.2 (lt_of_le_of_ne (not_lt.1 k) h4)
    have h4 : run Φ ζ r ∈ bank z.d.f t.opp := e1 ▸ mem_image_of_mem _ (mem_image_of_mem realPt h3)
    exact (hG h4).elim (disjoint_left.1 hd (run_open hs hc ⟨hr.1, hr.2.trans_le h1⟩)) (off r hr')
  exact ⟨t.sign * x, key, by rw [← mul_assoc, ss, one_mul]; exact e1⟩

/-- **One bank**: its piece seen on the line, what lies beyond it (in `N`) and what lies before it (in `C`). -/
theorem one_side (h : Ready Φ N₀ B₀ z) {φ : SphereMap} {V : Region} {s₀ : Side}
    (L : N11_4Sdp.Lane Φ.a Φ.s (flk Φ z.x z.y Φ.s) z.x s₀ φ V) (hRV : z.d.region ⊆ V) (hs : ζ.Simple) (hc : halfChord ζ) (s t : Side)
    (hb : bank φ s = ζ.openTrace) {G : Set Sph} (hG : bank z.d.f t.opp ⊆ G ∪ z.P.trace) (hd : Disjoint ζ.openTrace G)
    (hG' : bank z.d.f t ⊆ ζ.trace ∪ z.P.trace) (hl : z.d.launch ∈ z.P.trace) {N C : Set Sph} {a : Curve} {σ τ : ℝ} (S : Slab N C (hat Φ ζ) a σ τ)
    (PC : z.P.trace ⊆ up Φ Φ.b '' C) (off : ∀ r ∈ Ico 0 τ, run Φ ζ r ∉ z.P.trace) :
    ∃ ρ : ℝ → ℝ, N11_4Sqg.Lift Φ z Φ.b a t false 0 ρ ∧ a.run 0 ∈ N ∧ (∀ r : ℝ, t.sign * ρ 0 ≤ t.sign * r → z.d.f (realPt r) ∈ up Φ Φ.b '' N) ∧
      ∀ r : ℝ, 0 ≤ r → r ≤ t.sign * ρ 1 → z.d.f (realPt (t.sign * r)) ∈ up Φ Φ.b '' C := by
  have h0 := S.pos.trans S.lt
  obtain ⟨⟨g, g1, g2, g3, -, g4, g5⟩, un⟩ := far_bank h L hRV hs hc s t hb hG hd hl h0 S.hi.le off
  have ss : t.sign * t.sign = 1 := by cases t <;> norm_num [Side.sign]
  have sc : ∀ x : ℝ, t.sign * (t.sign * x) = x := fun x => by rw [← mul_assoc, ss, one_mul]
  obtain ⟨α, Al, α0, α1⟩ := along_part (hat_simple Φ hs hc.2.2) ⟨S.pos.le, S.lt.le.trans S.hi.le⟩ ⟨h0.le, S.hi.le⟩ S.lt
  rw [← S.eq] at Al
  have αI : ∀ r ∈ I, α r ∈ Ioc 0 τ := fun r hr =>
    ⟨S.pos.trans_le (α0 ▸ Al.mono.monotoneOn I0 hr hr.1), α1 ▸ Al.mono.monotoneOn hr I1 hr.2⟩
  refine ⟨fun r => t.sign * g (α r), ⟨⟨le_rfl, one_pos⟩, continuousOn_const.mul (g1.comp Al.cont αI), fun r hr => ?_, ?_, fun r hr => ?_⟩, ?_, fun r hr => ?_, fun r hr hr' => ?_⟩
  · show 0 ≤ t.sign * (t.sign * _)
    rw [sc]; exact g3.trans (g2.antitoneOn (αI r hr) ⟨h0, le_rfl⟩ (αI r hr).2)
  · show StrictAntiOn _ _
    intro r hr r' hr' k
    show t.sign * (t.sign * _) < t.sign * (t.sign * _)
    rw [sc, sc]; exact g2 (αI r hr) (αI r' hr') (Al.mono hr hr' k)
  · show z.d.f (realPt (t.sign * g (α r))) = up Φ Φ.b (a.run r)
    rw [g4 _ (αI r hr), Al.run r hr]; rfl
  · rw [Al.run 0 I0, α0]; exact S.inN σ ⟨S.pos.le, le_rfl⟩
  · replace hr : t.sign * (t.sign * g (α 0)) ≤ t.sign * r := hr
    rw [sc, α0] at hr
    obtain ⟨r', h1, h2⟩ := g5 σ ⟨S.pos, S.lt.le⟩ _ hr
    have h3 := g4 r' ⟨h1.1, h1.2.trans S.lt.le⟩
    rw [h2, sc] at h3
    rw [h3]; exact mem_image_of_mem _ (S.inN r' ⟨h1.1.le, h1.2⟩)
  · replace hr' : r ≤ t.sign * (t.sign * g (α 1)) := hr'
    rw [sc, α1] at hr'
    rcases hr.eq_or_lt with rfl | r0
    · rw [mul_zero, N7_3Fin.realPt_zero]; exact PC hl
    have h1 : z.d.f (realPt (t.sign * r)) ∈ bank z.d.f t :=
      mem_image_of_mem _ (mem_image_of_mem realPt (show 0 < t.sign * (t.sign * r) by rw [sc]; exact r0))
    rcases hG' h1 with h2 | h2
    · obtain ⟨r', hI, e⟩ := run_onto (Φ := Φ) h2
      by_cases k : τ ≤ r'
      · rw [← e]; exact mem_image_of_mem _ (S.inC r' ⟨k, hI.2⟩)
      · exfalso
        have k := not_le.1 k
        rcases hI.1.eq_or_lt with rfl | h3
        · have fp : z.d.f pole = run Φ ζ 0 := by rw [run_zero hc]; exact h.goal.trans (N11_4Sdj.turn_zero _)
          exact OnePoint.coe_ne_infty _ (un 0 ⟨le_rfl, h0⟩ _ (N11_4Rtw.real_cl _) _ N4_5.pole_mem_closure_half e.symm fp)
        · have h4 := un r' ⟨h3.le, k⟩ _ (N11_4Rtw.real_cl _) _ (N11_4Rtw.real_cl _) e.symm (g4 r' ⟨h3, k.le⟩)
          have h5 : t.sign * r = t.sign * g r' := Complex.ofReal_injective (OnePoint.coe_injective h4)
          have h6 : r = g r' := by rw [← sc r, h5, sc]
          exact absurd (g2 ⟨h3, k.le⟩ ⟨h0, le_rfl⟩ k) (not_lt.2 (h6 ▸ hr'))
    · exact PC h2

/-- **B4 of `SetStepB`.** -/
theorem lineStep : LineStep := by
  intro A Φ N₀ B₀ z N C a b σ τ σ' τ' hz _ S S' PC hoff
  have h := hz.1
  obtain ⟨φ, V, L, -, hRV⟩ := h.lane
  set η := flk Φ z.x z.y Φ.s with hη
  have hl : z.d.launch ∈ z.P.trace := by
    have h1 := N14_1FinTrc.through_finish (isClosed_singleton (x := z.d.launch)) (way_trace h (launch_mem h)) rfl
    exact mem_singleton_iff.1 h1 ▸ (⟨1, I1, rfl⟩ : z.P.finish ∈ z.P.trace)
  have xs := L.mid.2.1
  have xc := L.mid.1
  set t := sideOf Φ 2 with ht
  have t1 : t = departSide Φ.a Φ.s.opp := rfl
  have fs : flk Φ z.x z.y Φ.s.opp = z.x := ite_eq_right (by cases Φ.s <;> decide)
  have dd : ∀ (e : End) (s : Side), departSide e (departSide e s) = s ∧ departSide e (departSide e s).opp = s.opp := fun e s => by
    cases e <;> cases s <;> exact ⟨rfl, rfl⟩
  have oo : ∀ s : Side, s.opp.opp = s := fun s => by cases s <;> rfl
  have bη : bank z.d.f t.opp ⊆ η.trace ∪ z.P.trace := by
    have := h.banks t.opp
    rwa [t1, (dd Φ.a Φ.s.opp).2, oo] at this
  have bx : bank z.d.f t ⊆ z.x.trace ∪ z.P.trace := by
    have := h.banks t
    rwa [t1, (dd Φ.a Φ.s.opp).1, fs] at this
  have dη : Disjoint η.openTrace z.x.trace := disjoint_left.2 fun p h1 h2 =>
    disjoint_left.1 L.apart (image_mono Ioo_subset_Icc_self h1) (open_of xc h2 (open_tip L.simple L.chord h1))
  have xoff : ∀ r ∈ Ico 0 τ, run Φ z.x r ∉ z.P.trace := by
    intro r hr k
    rcases hr.1.eq_or_lt with rfl | r0
    · refine hoff 0 ⟨le_rfl, S'.pos.trans S'.lt⟩ ?_
      show run Φ η 0 ∈ _
      rw [run_zero L.chord, ← run_zero (Φ := Φ) xc]; exact k
    · exact disjoint_left.1 h.way.off (prefix_sub (thr_prefix _ _) k) (run_open xs xc ⟨r0, hr.2.trans S.hi⟩)
  obtain ⟨ρ₁, l₁, n₁, o₁, i₁⟩ := one_side h L hRV xs xc _ t L.bank_mid bη L.apart.symm bx hl S PC xoff
  obtain ⟨ρ₂, l₂, n₂, o₂, i₂⟩ := one_side h L hRV L.simple L.chord _ t.opp L.bank_wall ((oo t).symm ▸ bx) dη bη hl S' PC hoff
  have r₁ := l₁.ray 1 ⟨zero_le_one, le_rfl⟩
  have r₂ := l₂.ray 1 ⟨zero_le_one, le_rfl⟩
  have ss : t.sign * t.sign = 1 := by cases t <;> norm_num [Side.sign]
  have so : t.opp.sign = -t.sign := by cases t <;> norm_num [Side.sign, Side.opp]
  have rc : Continuous fun x : ℝ => realPt (t.sign * x) := (OnePoint.continuous_coe.comp Complex.continuous_ofReal).comp (continuous_const.mul continuous_id)
  refine ⟨0, 0, ρ₁, ρ₂, n₁, n₂, ?_, (fun x : ℝ => realPt (t.sign * x)) '' Icc (-(t.opp.sign * ρ₂ 1)) (t.sign * ρ₁ 1), isPreconnected_Icc.image _ rc.continuousOn,
    ?_, ?_, ⟨0, ⟨neg_nonpos.2 r₂, r₁⟩, ?_⟩, ⟨t.sign * ρ₁ 1, ⟨(neg_nonpos.2 r₂).trans r₁, le_rfl⟩, ?_⟩, ⟨-(t.opp.sign * ρ₂ 1), ⟨le_rfl, (neg_nonpos.2 r₂).trans r₁⟩, ?_⟩,
    fun k => absurd rfl k⟩
  · rw [ite_eq_left rfl]; exact ⟨l₁, l₂, o₁, o₂⟩
  · rintro _ ⟨x, -, rfl⟩; exact N11_4Rtw.real_cl _
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    show z.d.f (realPt (t.sign * x)) ∈ up Φ Φ.b '' C
    rcases le_total 0 x with h1 | h1
    · exact i₁ x h1 hx.2
    · have := i₂ (-x) (neg_nonneg.2 h1) (neg_le.1 hx.1)
      rwa [so, neg_mul_neg] at this
  · show realPt (t.sign * 0) = _
    rw [mul_zero, N7_3Fin.realPt_zero]
  · show realPt (t.sign * (t.sign * _)) = _
    rw [← mul_assoc, ss, one_mul]
  · show realPt (t.sign * -(t.opp.sign * _)) = _
    rw [so, neg_mul, neg_neg, ← mul_assoc, ss, one_mul]

end IGBlueprint.Lib.N11_4Srn
