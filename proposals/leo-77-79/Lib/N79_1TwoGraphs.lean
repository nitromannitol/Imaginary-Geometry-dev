import IGBlueprint.S60ShoreData
import IGBlueprint.Lib.N15_1Simple
import IGBlueprint.Lib.N4_5B
import IGBlueprint.Lib.N27_1CurveSplit
import IGBlueprint.Lib.N1_1Pass
import IGBlueprint.Lib.N1_1Prefix
import IGBlueprint.Lib.N1_1LiftMeas
import IGBlueprint.Lib.N1_1RestartJoin
import IGBlueprint.Lib.N30_1Subparts
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.CurveMeasCore
import IGBlueprint.Lib.N36_3Order
import IGBlueprint.Lib.N2_9Base
import IGBlueprint.Lib.N15_6R
import IGBlueprint.Lib.N47_3FinCrv

/-!
# Node 79.1: a member of `twoGraphs` with `lineOrConst`

The lines stopped at the levels `x n` are measurable. Where their limit as curves is a graph with those stopped lines,
it is taken; elsewhere the constant curve. Only two properties of the clause `follows` are used (it passes to prefixes,
and it holds for a curve if it holds for prefixes of it that exhaust it), and nestedness of two lines before the outer edge.
Nothing is assumed on the landing of the lines.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped Real ENNReal Classical

attribute [-instance] IGBlueprint.curveTopology

namespace IGBlueprint.Lib.N79_1Graphs

local instance : BorelSpace Sph := ⟨rfl⟩

open IGBlueprint

/-! ### The clause `follows` -/

/-- The interior clause and the edge clause: `U` is the open strip, `B` its left edge, `R` the rays from points of the
strip, `Q` the lines on the left edge, `P0` and `P1` the conditions on an edge line at time 0 and after. -/
def Follows (U B : Set Sph) {D E : Type*} (R : D → Curve) (Q : E → Curve) (P0 P1 : E → Prop) (A : Curve) : Prop :=
  (∀ t ∈ Ioo (0 : ℝ) 1, A.run t ∈ U →
      ∃ (d : D) (a b : ℝ), 0 < a ∧ a < t ∧ t < b ∧ b < 1 ∧ (A.part a b).subarc (R d)) ∧
    ∀ t ∈ Ico (0 : ℝ) 1, A.run t ∈ B →
      ∃ (d : E) (a b : ℝ), ((t = 0 ∧ a = 0 ∧ P0 d) ∨ (0 < a ∧ a < t ∧ P1 d)) ∧
        t < b ∧ b < 1 ∧ (A.part a b).subarc (Q d)

theorem part_of_prefix (c : Curve) {τ a b : ℝ} (hτ : τ ∈ unitInterval) (ha : 0 ≤ a) (hab : a ≤ b)
    (hb0 : 0 < b) (hb : b ≤ 1) : (c.part 0 τ).part a b = c.part (τ * a) (τ * b) := by
  have hbI : b ∈ unitInterval := ⟨hb0.le, hb⟩
  have hv : a / b ∈ unitInterval := ⟨div_nonneg ha hb0.le, (div_le_one hb0).2 hab⟩
  have h1 := N27_1.CurveSplit.part_suffix_prefix (c.part 0 τ) hbI hv
  rw [mul_div_cancel₀ a hb0.ne'] at h1
  rw [← h1, N1_1.part_part c hτ hbI,
    N27_1.CurveSplit.part_suffix_prefix c (unitInterval.mul_mem hτ hbI) hv]
  congr 1
  field_simp

/-- A shorter piece from the same start of a simple subarc is a subarc. -/
theorem subarc_shorten {c R : Curve} (hc : c.Simple) {a m b : ℝ} (ha : 0 ≤ a) (ham : a < m) (hmb : m ≤ b)
    (hb : b ≤ 1) (h : (c.part a b).subarc R) : (c.part a m).subarc R := by
  obtain ⟨p, hp, q, hq, he⟩ := h
  have hab : a < b := ham.trans_le hmb
  have hsimp : (c.part a b).Simple := N4_5B.simple_part hc ha hab hb
  have hpq : p < q := by
    rcases hq.1.lt_or_eq with h | h
    · exact h
    exfalso
    have h1 : (c.part a b).start = (c.part a b).finish := by
      rw [← he, N47_3Fin.run_part_zero, N47_3Fin.run_part_one, h]
    rw [N47_3Fin.run_part_zero, N47_3Fin.run_part_one] at h1
    exact hab.ne (hc ⟨ha, hab.le.trans hb⟩ ⟨ha.trans hab.le, hb⟩ h1)
  have hmem : c.run m ∈ (c.part a b).trace := by
    rw [N15_1.trace_part c ha hab.le hb]
    exact ⟨m, ⟨ham.le, hmb⟩, rfl⟩
  obtain ⟨r, hr, hrm⟩ := hmem
  have hr0 : 0 < r := by
    rcases hr.1.lt_or_eq with h | h
    · exact h
    exfalso
    have h1 : (c.part a b).start = c.run m := by
      show (c.part a b).run 0 = c.run m
      rw [h]; exact hrm
    rw [N47_3Fin.run_part_zero] at h1
    exact ham.ne (hc ⟨ha, hab.le.trans hb⟩ ⟨ha.trans ham.le, hmb.trans hb⟩ h1)
  have he' : R.part p q = c.part a b := he
  obtain ⟨u, v, hu, huv, hv, e⟩ := N30_1Subparts.part_of_simple_part (c := R) hpq (he' ▸ hsimp)
    le_rfl hr0 hr.2
  rw [he'] at e
  refine ⟨u, ⟨hp.1.trans hu, ?_⟩, v, ⟨huv.le, hv.trans hq.2⟩, ?_⟩
  · exact (huv.le.trans hv).trans hq.2
  have hs : R.run u = c.run a := by
    have := congrArg Curve.start e
    rw [N47_3Fin.run_part_zero, N47_3Fin.run_part_zero] at this
    rw [show (c.part a b).run 0 = c.run a from N47_3Fin.run_part_zero c a b] at this
    exact this.symm
  have hf : R.run v = c.run m := by
    have := congrArg Curve.finish e
    rw [N47_3Fin.run_part_one, N47_3Fin.run_part_one] at this
    rw [← this]; exact hrm
  -- the piece of `c.part a b` up to `r` is `c.part a m`
  have hsimp2 := hsimp
  obtain ⟨u', v', hu', huv', hv', e'⟩ := N30_1Subparts.part_of_simple_part (c := c) hab hsimp2
    le_rfl hr0 hr.2
  have hs' : u' = a := by
    have := congrArg Curve.start e'
    rw [N47_3Fin.run_part_zero, N47_3Fin.run_part_zero] at this
    rw [show (c.part a b).run 0 = c.run a from N47_3Fin.run_part_zero c a b] at this
    exact hc ⟨ha.trans hu', (huv'.le.trans hv').trans hb⟩ ⟨ha, hab.le.trans hb⟩ this.symm
  have hf' : v' = m := by
    have := congrArg Curve.finish e'
    rw [N47_3Fin.run_part_one, N47_3Fin.run_part_one] at this
    refine hc ⟨(ha.trans hu').trans huv'.le, hv'.trans hb⟩ ⟨ha.trans ham.le, hmb.trans hb⟩ ?_
    rw [← this]; exact hrm
  rw [← e, e', hs', hf']

theorem follows_prefix {U B : Set Sph} {D E : Type*} {R : D → Curve} {Q : E → Curve} {P0 P1 : E → Prop} {A : Curve}
    (hA : A.Simple) (h : Follows U B R Q P0 P1 A) {τ : ℝ} (h0 : 0 < τ) (h1 : τ ≤ 1) :
    Follows U B R Q P0 P1 (A.part 0 τ) := by
  have hτ : τ ∈ unitInterval := ⟨h0.le, h1⟩
  have hrun : ∀ t ∈ Ico (0 : ℝ) 1, (A.part 0 τ).run t = A.run (τ * t) := fun t ht =>
    N27_1.CurveSplit.run_part0 A hτ ⟨ht.1, ht.2.le⟩
  have key : ∀ (R' : Curve) (t a b : ℝ), 0 ≤ t → t < 1 → 0 ≤ a → a ≤ τ * t → τ * t < b → b < 1 →
      (A.part a b).subarc R' → ∃ b2, t < b2 ∧ b2 < 1 ∧ ((A.part 0 τ).part (a / τ) b2).subarc R' := by
    intro R' t a b ht0 ht1 ha hat htb hb hsub
    have htτ : τ * t < τ := by nlinarith
    set m := min b ((τ * t + τ) / 2) with hm
    have htm : τ * t < m := lt_min htb (by linarith)
    have hmτ : m < τ := (min_le_right _ _).trans_lt (by linarith)
    have hm0 : 0 < m := lt_of_le_of_lt (ha.trans hat) htm
    have htb2 : t < m / τ := by rw [lt_div_iff₀ h0, mul_comm]; exact htm
    have hb2 : m / τ < 1 := (div_lt_one h0).2 hmτ
    refine ⟨m / τ, htb2, hb2, ?_⟩
    have ham : a < m := hat.trans_lt htm
    rw [part_of_prefix A hτ (div_nonneg ha h0.le) (div_le_div_of_nonneg_right ham.le h0.le)
      (div_pos hm0 h0) hb2.le, mul_div_cancel₀ a h0.ne', mul_div_cancel₀ m h0.ne']
    exact subarc_shorten hA ha ham (min_le_left _ _) hb.le hsub
  constructor
  · intro t ht hU
    rw [hrun t ⟨ht.1.le, ht.2⟩] at hU
    have hτt : τ * t ∈ Ioo (0 : ℝ) 1 := ⟨mul_pos h0 ht.1, by nlinarith [ht.2, ht.1]⟩
    obtain ⟨d, a, b, ha, hat, htb, hb, hsub⟩ := h.1 _ hτt hU
    obtain ⟨b2, hb2, hb21, hs⟩ := key (R d) t a b ht.1.le ht.2 ha.le hat.le htb hb hsub
    refine ⟨d, a / τ, b2, div_pos ha h0, ?_, hb2, hb21, hs⟩
    rw [div_lt_iff₀ h0, mul_comm]; exact hat
  · intro t ht hB
    rw [hrun t ht] at hB
    have hτt : τ * t ∈ Ico (0 : ℝ) 1 := ⟨mul_nonneg h0.le ht.1, by nlinarith [ht.2, ht.1]⟩
    obtain ⟨d, a, b, hc, htb, hb, hsub⟩ := h.2 _ hτt hB
    have ha : 0 ≤ a := by rcases hc with hc | hc; exacts [hc.2.1.ge, hc.1.le]
    have hat : a ≤ τ * t := by
      rcases hc with hc | hc
      · rw [hc.2.1]; exact hτt.1
      · exact hc.2.1.le
    obtain ⟨b2, hb2, hb21, hs⟩ := key (Q d) t a b ht.1 ht.2 ha hat htb hb hsub
    refine ⟨d, a / τ, b2, ?_, hb2, hb21, hs⟩
    rcases hc with ⟨h2, h3, h4⟩ | ⟨h2, h3, h4⟩
    · refine Or.inl ⟨?_, by rw [h3, zero_div], h4⟩
      exact (mul_eq_zero.1 h2).resolve_left h0.ne'
    · refine Or.inr ⟨div_pos h2 h0, ?_, h4⟩
      rw [div_lt_iff₀ h0, mul_comm]; exact h3

theorem follows_exhaust {U B : Set Sph} {D E : Type*} {R : D → Curve} {Q : E → Curve} {P0 P1 : E → Prop} {A : Curve}
    (h : ∀ s < (1 : ℝ), ∃ τ, s < τ ∧ 0 < τ ∧ τ ≤ 1 ∧ Follows U B R Q P0 P1 (A.part 0 τ)) :
    Follows U B R Q P0 P1 A := by
  have key : ∀ t : ℝ, 0 ≤ t → t < 1 → ∃ τ, 0 < τ ∧ τ ≤ 1 ∧ Follows U B R Q P0 P1 (A.part 0 τ) ∧
      t / τ ∈ Ico (0 : ℝ) 1 ∧ (A.part 0 τ).run (t / τ) = A.run t := by
    intro t ht0 ht1
    obtain ⟨τ, htτ, h0, h1, hF⟩ := h t ht1
    have hd : t / τ ∈ Ico (0 : ℝ) 1 := ⟨div_nonneg ht0 h0.le, (div_lt_one h0).2 htτ⟩
    refine ⟨τ, h0, h1, hF, hd, ?_⟩
    rw [N27_1.CurveSplit.run_part0 A ⟨h0.le, h1⟩ ⟨hd.1, hd.2.le⟩, mul_div_cancel₀ t h0.ne']
  constructor
  · intro t ht hU
    obtain ⟨τ, h0, h1, hF, hd, hr⟩ := key t ht.1.le ht.2
    obtain ⟨d, a, b, ha, hat, htb, hb, hsub⟩ := hF.1 _ ⟨div_pos ht.1 h0, hd.2⟩ (by rw [hr]; exact hU)
    have hb0 : 0 < b := (ha.trans hat).trans htb
    rw [part_of_prefix A ⟨h0.le, h1⟩ ha.le (hat.trans htb).le hb0 hb.le] at hsub
    refine ⟨d, τ * a, τ * b, mul_pos h0 ha, ?_, ?_, ?_, hsub⟩
    · rwa [lt_div_iff₀ h0, mul_comm] at hat
    · rwa [div_lt_iff₀ h0, mul_comm] at htb
    · nlinarith
  · intro t ht hB
    obtain ⟨τ, h0, h1, hF, hd, hr⟩ := key t ht.1 ht.2
    obtain ⟨d, a, b, hc, htb, hb, hsub⟩ := hF.2 _ hd (by rw [hr]; exact hB)
    have ha : 0 ≤ a := by rcases hc with hc | hc; exacts [hc.2.1.ge, hc.1.le]
    have hat : a ≤ t / τ := by
      rcases hc with hc | hc
      · rw [hc.2.1]; exact hd.1
      · exact hc.2.1.le
    have hb0 : 0 < b := hd.1.trans_lt htb
    rw [part_of_prefix A ⟨h0.le, h1⟩ ha (hat.trans htb.le) hb0 hb.le] at hsub
    refine ⟨d, τ * a, τ * b, ?_, ?_, by nlinarith, hsub⟩
    · rcases hc with ⟨h2, h3, h4⟩ | ⟨h2, h3, h4⟩
      · refine Or.inl ⟨?_, by rw [h3, mul_zero], h4⟩
        exact (div_eq_zero_iff.1 h2).resolve_right h0.ne'
      · refine Or.inr ⟨mul_pos h0 h2, ?_, h4⟩
        rwa [lt_div_iff₀ h0, mul_comm] at h3
    · rwa [div_lt_iff₀ h0, mul_comm] at htb

/-! ### Graphs, lines before the outer edge, the stopped lines -/

def openStrip (s : ℝ) : Set Sph := pt '' {z : ℂ | z.re ∈ Ioo 0 s}
def leftEdge : Set Sph := pt '' {z : ℂ | z.re = 0}
def level (x : ℝ) : Set Sph := pt '' {z : ℂ | z.re = x}

/-- `graphAt` without the clause `follows`. -/
def Geom (s : ℝ) (z0 : ℂ) (A : Curve) : Prop :=
  A.Simple ∧ A.start = pt z0 ∧ A.finish ∈ level s ∧ A.firstTime (level s) = 1 ∧
    A.trace ⊆ openStrip s ∪ leftEdge ∪ level s

/-- `lineBefore` without the clause `follows`. -/
def Before (s : ℝ) (z0 : ℂ) (A : Curve) : Prop :=
  A.Simple ∧ A.start = pt z0 ∧ A.finish ∈ openStrip s ∧ A.trace ⊆ openStrip s ∪ leftEdge

theorem of_mem_band {s : ℝ} (hs : 0 < s) {p : Sph} (h : p ∈ openStrip s ∪ leftEdge ∪ level s) :
    ∃ z : ℂ, p = pt z ∧ z.re ∈ Icc 0 s := by
  rcases h with (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩) | ⟨z, hz, rfl⟩
  · exact ⟨z, rfl, Ioo_subset_Icc_self hz⟩
  · exact ⟨z, rfl, by rw [show z.re = 0 from hz]; exact ⟨le_rfl, hs.le⟩⟩
  · exact ⟨z, rfl, by rw [show z.re = s from hz]; exact ⟨hs.le, le_rfl⟩⟩

theorem mem_band {s : ℝ} {z : ℂ} (h : z.re ∈ Icc 0 s) : pt z ∈ openStrip s ∪ leftEdge ∪ level s := by
  rcases h.1.lt_or_eq with h0 | h0
  · rcases h.2.lt_or_eq with h1 | h1
    · exact Or.inl (Or.inl ⟨z, ⟨h0, h1⟩, rfl⟩)
    · exact Or.inr ⟨z, h1, rfl⟩
  · exact Or.inl (Or.inr ⟨z, h0.symm, rfl⟩)

theorem pole_notMem {s : ℝ} (hs : 0 < s) {A : Curve} (h : A.trace ⊆ openStrip s ∪ leftEdge ∪ level s) :
    pole ∉ A.trace := fun hp => by
  obtain ⟨z, hz, -⟩ := of_mem_band hs (h hp)
  exact OnePoint.infty_ne_coe z hz

/-- The level line with the point at infinity, a closed set. -/
def cl (x : ℝ) : Set Sph := (pt '' {z : ℂ | z.re ≠ x})ᶜ

theorem isClosed_cl (x : ℝ) : IsClosed (cl x) :=
  (OnePoint.isOpenMap_coe _ (isClosed_eq Complex.continuous_re continuous_const).isOpen_compl).isClosed_compl

theorem pt_mem_cl {x : ℝ} {z : ℂ} : pt z ∈ cl x ↔ z.re = x := by
  refine ⟨fun h => by_contra fun hn => h ⟨z, hn, rfl⟩, ?_⟩
  rintro h ⟨w, hw, he⟩
  exact hw ((OnePoint.coe_injective he).symm ▸ h)

theorem pt_mem_level {x : ℝ} {z : ℂ} : pt z ∈ level x ↔ z.re = x := by
  refine ⟨?_, fun h => ⟨z, h, rfl⟩⟩
  rintro ⟨w, hw, he⟩
  exact (OnePoint.coe_injective he) ▸ hw

theorem pt_value {p : Sph} (h : p ≠ pole) : pt (value p) = p := by
  obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 h
  rfl

theorem firstTime_mem {c : Curve} {U : Set Sph} (hU : IsClosed U) (h : ∃ t ∈ unitInterval, c.run t ∈ U) :
    c.firstTime U ∈ unitInterval ∧ c.run (c.firstTime U) ∈ U ∧
      ∀ t ∈ unitInterval, c.run t ∈ U → c.firstTime U ≤ t := by
  set T := {t ∈ unitInterval | c.run t ∈ U} with hT
  have hTc : IsCompact T :=
    isCompact_Icc.inter_right (hU.preimage (N17_2Window.continuous_run c))
  have hne : T.Nonempty := h
  have hbdd : BddBelow T := ⟨0, fun t ht => ht.1.1⟩
  have hmem : sInf T ∈ T := hTc.sInf_mem hne
  have he : c.firstTime U = sInf T := by
    show sInf (insert 1 T) = sInf T
    rw [csInf_insert hbdd hne]
    exact inf_eq_right.2 hmem.1.2
  rw [he]
  exact ⟨hmem.1, hmem.2, fun t ht hr => csInf_le hbdd ⟨ht, hr⟩⟩

/-- Where the stopped pieces of a graph end. -/
theorem stop_of_geom {s : ℝ} (hs : 0 < s) {z0 : ℂ} (hz : z0.re = 0) {A : Curve} (hA : Geom s z0 A)
    {x : ℝ} (hx : x ∈ Ioo 0 s) :
    A.firstTime (cl x) ∈ Ioo (0 : ℝ) 1 ∧ A.run (A.firstTime (cl x)) ∈ level x ∧
      (∀ t ∈ unitInterval, A.run t ∈ cl x → A.firstTime (cl x) ≤ t) ∧
      Before s z0 (A.part 0 (A.firstTime (cl x))) := by
  obtain ⟨hsimp, hst, hfin, hft, htr⟩ := hA
  have hp := pole_notMem hs htr
  have hne : ∀ t ∈ unitInterval, A.run t ≠ pole := fun t ht h => hp ⟨t, ht, h⟩
  set g : ℝ → ℝ := fun t => (value (A.run t)).re with hg
  have hrun : ∀ t ∈ unitInterval, A.run t = pt (value (A.run t)) := fun t ht => (pt_value (hne t ht)).symm
  have hgc : ContinuousOn g unitInterval := by
    intro t ht
    have h1 : ContinuousAt value (A.run t) := by
      rw [hrun t ht]
      exact OnePoint.continuousAt_coe.2 continuousAt_id
    exact (Complex.continuous_re.continuousAt.comp
      (h1.comp (N17_2Window.continuous_run A).continuousAt)).continuousWithinAt
  have hg0 : g 0 = 0 := by
    have : A.run 0 = pt z0 := hst
    show (value (A.run 0)).re = 0
    rw [this]; exact hz
  have hg1 : g 1 = s := by
    have h1 : A.run 1 ∈ level s := hfin
    rw [hrun 1 unitInterval.one_mem] at h1
    exact pt_mem_level.1 h1
  have hcl : ∀ t ∈ unitInterval, (A.run t ∈ cl x ↔ g t = x) := fun t ht => by
    conv_lhs => rw [hrun t ht]
    exact pt_mem_cl
  have hex : ∃ t ∈ unitInterval, A.run t ∈ cl x := by
    have : x ∈ g '' Icc 0 1 :=
      intermediate_value_Icc zero_le_one hgc (by rw [hg0, hg1]; exact ⟨hx.1.le, hx.2.le⟩)
    obtain ⟨t, ht, e⟩ := this
    exact ⟨t, ht, (hcl t ht).2 e⟩
  obtain ⟨hm, hmc, hmin⟩ := firstTime_mem (isClosed_cl x) hex
  set τ := A.firstTime (cl x) with hτ
  have hgτ : g τ = x := (hcl τ hm).1 hmc
  have hτ0 : 0 < τ := by
    rcases hm.1.lt_or_eq with h | h
    · exact h
    rw [← h, hg0] at hgτ
    exact absurd hgτ hx.1.ne
  have hτ1 : τ < 1 := by
    rcases hm.2.lt_or_eq with h | h
    · exact h
    rw [h, hg1] at hgτ
    exact absurd hgτ hx.2.ne'
  have hlev : A.run τ ∈ level x := by
    rw [hrun τ hm]; exact pt_mem_level.2 hgτ
  have hfin' : (A.part 0 τ).finish = A.run τ := N47_3Fin.run_part_one A 0 τ
  have hxs : A.run τ ∈ openStrip s := by
    rw [hrun τ hm]
    exact ⟨_, show g τ ∈ Ioo 0 s by rw [hgτ]; exact hx, rfl⟩
  refine ⟨⟨hτ0, hτ1⟩, hlev, hmin, N4_5B.simple_part hsimp le_rfl hτ0 hτ1.le, ?_, hfin' ▸ hxs, ?_⟩
  · rw [N47_3Fin.run_part_zero]; exact hst
  rw [N15_1.trace_part A le_rfl hτ0.le hτ1.le]
  rintro _ ⟨u, hu, rfl⟩
  have huI : u ∈ unitInterval := ⟨hu.1, hu.2.trans hτ1.le⟩
  have h2 : g u ∈ Icc 0 s := by
    obtain ⟨z, e, hzz⟩ := of_mem_band hs (htr ⟨u, huI, rfl⟩)
    have : g u = z.re := by show (value (A.run u)).re = z.re; rw [e]; rfl
    rw [this]; exact hzz
  have h3 : g u ≠ s := by
    intro h
    have h4 : A.run u ∈ level s := by rw [hrun u huI]; exact pt_mem_level.2 h
    have h5 : A.firstTime (level s) ≤ u :=
      csInf_le ⟨0, by rintro _ (rfl | ⟨h, -⟩); exacts [zero_le_one, h.1]⟩ (Or.inr ⟨huI, h4⟩)
    rw [hft] at h5
    exact absurd (h5.trans hu.2) (not_le.2 hτ1)
  rcases h2.1.lt_or_eq with h | h
  · refine Or.inl ?_
    rw [hrun u huI]
    exact ⟨_, show g u ∈ Ioo 0 s from ⟨h, h2.2.lt_of_ne h3⟩, rfl⟩
  · refine Or.inr ?_
    rw [hrun u huI]
    exact ⟨_, h.symm, rfl⟩

theorem stop_tendsto {s : ℝ} (hs : 0 < s) {z0 : ℂ} (hz : z0.re = 0) {A : Curve} (hA : Geom s z0 A)
    {x : ℕ → ℝ} (hx : ∀ n, x n ∈ Ioo 0 s) (hlim : Tendsto x atTop (𝓝 s)) :
    Tendsto (fun n => A.firstTime (cl (x n))) atTop (𝓝 1) := by
  have hp := pole_notMem hs hA.2.2.2.2
  have hne : ∀ t ∈ unitInterval, A.run t ≠ pole := fun t ht h => hp ⟨t, ht, h⟩
  have hstop := fun n => stop_of_geom hs hz hA (hx n)
  refine tendsto_order.2 ⟨fun t ht => ?_, fun t ht => Eventually.of_forall fun n => (hstop n).1.2.trans ht⟩
  rcases lt_or_ge t 0 with ht0 | ht0
  · exact Eventually.of_forall fun n => ht0.trans (hstop n).1.1
  set g : ℝ → ℝ := fun t => (value (A.run t)).re with hg
  have hrun : ∀ t ∈ unitInterval, A.run t = pt (value (A.run t)) := fun t ht => (pt_value (hne t ht)).symm
  have hsub : Icc 0 t ⊆ unitInterval := fun u hu => ⟨hu.1, hu.2.trans ht.le⟩
  have hgc : ContinuousOn g (Icc 0 t) := by
    intro u hu
    have h1 : ContinuousAt value (A.run u) := by
      rw [hrun u (hsub hu)]
      exact OnePoint.continuousAt_coe.2 continuousAt_id
    exact (Complex.continuous_re.continuousAt.comp
      (h1.comp (N17_2Window.continuous_run A).continuousAt)).continuousWithinAt
  obtain ⟨u, hu, humax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 ht0) hgc
  have hgu : g u < s := by
    have huI := hsub hu
    have hu1 : u < 1 := hu.2.trans_lt ht
    have h2 : g u ≤ s := by
      obtain ⟨z, e, hzz⟩ := of_mem_band hs (hA.2.2.2.2 ⟨u, huI, rfl⟩)
      have : g u = z.re := by show (value (A.run u)).re = z.re; rw [e]; rfl
      rw [this]; exact hzz.2
    refine h2.lt_of_ne fun h => ?_
    have h4 : A.run u ∈ level s := by rw [hrun u huI]; exact pt_mem_level.2 h
    have h5 : A.firstTime (level s) ≤ u :=
      csInf_le ⟨0, by rintro _ (rfl | ⟨h, -⟩); exacts [zero_le_one, h.1]⟩ (Or.inr ⟨huI, h4⟩)
    rw [hA.2.2.2.1] at h5
    exact absurd h5 (not_le.2 hu1)
  filter_upwards [hlim.eventually (lt_mem_nhds hgu)] with n hn
  by_contra h
  have hτ := (hstop n).1
  have hmem : A.firstTime (cl (x n)) ∈ Icc 0 t := ⟨hτ.1.le, not_lt.1 h⟩
  have h1 : g (A.firstTime (cl (x n))) = x n := by
    have h2 := (hstop n).2.1
    rw [hrun _ (hsub hmem)] at h2
    exact pt_mem_level.1 h2
  have h3 := humax hmem
  simp only [mem_setOf_eq, h1] at h3
  exact absurd hn (not_lt.2 h3)

/-! ### Measurability -/

/-- A measurable form of `Geom`. -/
def GeomF (s : ℝ) (z0 : ℂ) : Set Curve :=
  {A | A.Simple ∧ A.start = pt z0 ∧ A.finish ∈ cl s ∧ A.firstTime (cl s) = 1 ∧
    ∃ k : ℕ, A.trace ⊆ pt '' ({z : ℂ | z.re ∈ Icc 0 s} ∩ closedBall 0 k)}

theorem measurableSet_trace_subset {C : Set Sph} (hC : IsClosed C) : MeasurableSet {A : Curve | A.trace ⊆ C} := by
  have e : {A : Curve | A.trace ⊆ C} =
      ⋂ n : ℕ, {A : Curve | A.run (TopologicalSpace.denseSeq unitInterval n) ∈ C} := by
    ext A
    simp only [mem_setOf_eq, mem_iInter]
    refine ⟨fun h n => h ⟨_, (TopologicalSpace.denseSeq unitInterval n).2, rfl⟩, fun h => ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    have hc : IsClosed {t : unitInterval | A.run t ∈ C} :=
      hC.preimage ((N17_2Window.continuous_run A).comp continuous_subtype_val)
    have : closure (range (TopologicalSpace.denseSeq unitInterval)) ⊆ {t : unitInterval | A.run t ∈ C} :=
      closure_minimal (range_subset_iff.2 h) hc
    exact this (TopologicalSpace.denseRange_denseSeq unitInterval ⟨u, hu⟩)
  rw [e]
  exact MeasurableSet.iInter fun n => (N1_1.measurable_run _) hC.measurableSet

theorem measurableSet_geomF (s : ℝ) (z0 : ℂ) : MeasurableSet (GeomF s z0) := by
  refine N15_6P.measurableSet_simple.inter ((?_ : MeasurableSet {A : Curve | A.start = pt z0}).inter
    ((?_ : MeasurableSet {A : Curve | A.finish ∈ cl s}).inter
      ((?_ : MeasurableSet {A : Curve | A.firstTime (cl s) = 1}).inter ?_)))
  · exact N1_1.measurable_start (measurableSet_singleton (pt z0))
  · exact N1_1.measurable_finish (isClosed_cl s).measurableSet
  · exact N2_9.measurable_firstTime (isClosed_cl s) (measurableSet_singleton 1)
  have e : {A : Curve | ∃ k : ℕ, A.trace ⊆ pt '' ({z : ℂ | z.re ∈ Icc 0 s} ∩ closedBall 0 k)} =
      ⋃ k : ℕ, {A : Curve | A.trace ⊆ pt '' ({z : ℂ | z.re ∈ Icc 0 s} ∩ closedBall 0 k)} := by
    ext A; simp
  show MeasurableSet {A : Curve | ∃ k : ℕ, A.trace ⊆ pt '' ({z : ℂ | z.re ∈ Icc 0 s} ∩ closedBall 0 k)}
  rw [e]
  refine MeasurableSet.iUnion fun k => measurableSet_trace_subset ?_
  exact (((isCompact_closedBall (0 : ℂ) k).inter_left
    (isClosed_Icc.preimage Complex.continuous_re)).image OnePoint.continuous_coe).isClosed

theorem geomF_iff {s : ℝ} (hs : 0 < s) {z0 : ℂ} {A : Curve} : A ∈ GeomF s z0 ↔ Geom s z0 A := by
  have hft : pole ∉ A.trace → A.firstTime (cl s) = A.firstTime (level s) := by
    intro hB
    have : {t ∈ unitInterval | A.run t ∈ cl s} = {t ∈ unitInterval | A.run t ∈ level s} := by
      ext t
      refine and_congr_right fun ht => ?_
      have e := (pt_value (p := A.run t) fun h => hB ⟨t, ht, h⟩).symm
      rw [e]
      exact pt_mem_cl.trans pt_mem_level.symm
    show sInf (insert 1 _) = sInf (insert 1 _)
    rw [this]
  have hfin : pole ∉ A.trace → (A.finish ∈ cl s ↔ A.finish ∈ level s) := by
    intro hB
    have e := (pt_value (p := A.finish) fun h => hB ⟨1, unitInterval.one_mem, h⟩).symm
    rw [e]
    exact pt_mem_cl.trans pt_mem_level.symm
  constructor
  · rintro ⟨h1, h2, h3, h4, k, h5⟩
    have hp : pole ∉ A.trace := by
      intro h
      obtain ⟨w, -, he⟩ := h5 h
      exact OnePoint.coe_ne_infty w he
    refine ⟨h1, h2, (hfin hp).1 h3, (hft hp) ▸ h4, fun p hp' => ?_⟩
    obtain ⟨w, hw, rfl⟩ := h5 hp'
    exact mem_band hw.1
  · rintro ⟨h1, h2, h3, h4, h5⟩
    have hp := pole_notMem hs h5
    refine ⟨h1, h2, (hfin hp).2 h3, (hft hp).trans h4, ?_⟩
    have htr : ∀ p ∈ A.trace, p = pt (value p) ∧ (value p).re ∈ Icc 0 s := by
      intro p hp'
      obtain ⟨z, rfl, hz⟩ := of_mem_band hs (h5 hp')
      exact ⟨rfl, hz⟩
    have hcomp : IsCompact (pt ⁻¹' A.trace) := by
      have hc : IsCompact A.trace := isCompact_Icc.image (N17_2Window.continuous_run A)
      refine (OnePoint.isOpenEmbedding_coe.isInducing.isCompact_preimage' hc ?_)
      intro p hp'
      exact ⟨value p, (htr p hp').1.symm⟩
    obtain ⟨k, hk⟩ := (hcomp.isBounded.subset_closedBall 0)
    obtain ⟨n, hn⟩ := exists_nat_ge k
    refine ⟨n, fun p hp' => ⟨value p, ⟨(htr p hp').2, ?_⟩, (htr p hp').1.symm⟩⟩
    refine closedBall_subset_closedBall hn (hk ?_)
    show pt (value p) ∈ A.trace
    rw [← (htr p hp').1]; exact hp'

/-! ### The member -/

/-- **A member of `twoGraphs` for one path.** `F ω` is the clause `follows` for the field `ω`, `L n ω` the line stopped
at the level `x n`. -/
theorem graph_member {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {s : ℝ} (hs : 0 < s) {z0 : ℂ} (hz : z0.re = 0)
    (F : Ω → Curve → Prop)
    (hres : ∀ ω (A : Curve), A.Simple → F ω A → ∀ τ : ℝ, 0 < τ → τ ≤ 1 → F ω (A.part 0 τ))
    (hexh : ∀ ω (A : Curve), (∀ t < (1 : ℝ), ∃ τ, t < τ ∧ 0 < τ ∧ τ ≤ 1 ∧ F ω (A.part 0 τ)) → F ω A)
    (x : ℕ → ℝ) (hx : ∀ n, x n ∈ Ioo 0 s) (hxlim : Tendsto x atTop (𝓝 s))
    (L : ℕ → Ω → Curve) (hL : ∀ n, AEMeasurable (L n) μ)
    (hline : ∀ᵐ ω ∂μ, ∀ n, Before s z0 (L n ω) ∧ F ω (L n ω) ∧ (L n ω).finish ∈ level (x n) ∧
      (L n ω).firstTime (level (x n)) = 1)
    (hnest : ∀ᵐ ω ∂μ, ∀ A B : Curve, Before s z0 A → F ω A → Before s z0 B → F ω B → A.Prefix B ∨ B.Prefix A) :
    ∃ G : Ω → Curve, AEMeasurable G μ ∧
      ∀ᵐ ω ∂μ, (Geom s z0 (G ω) ∧ F ω (G ω)) ∨
        (G ω = Curve.const (pt z0) ∧ ∀ C, ¬ (Geom s z0 C ∧ F ω C)) := by
  set M : ℕ → Ω → Curve := fun n => (hL n).mk (L n) with hMdef
  have hMm : ∀ n, Measurable (M n) := fun n => (hL n).measurable_mk
  have hML : ∀ᵐ ω ∂μ, ∀ n, L n ω = M n ω := ae_all_iff.2 fun n => (hL n).ae_eq_mk
  set lim : Ω → Curve := fun ω => limUnder atTop (fun n => M n ω) with hlimdef
  have hlimm : Measurable lim :=
    (StronglyMeasurable.limUnder (l := atTop) fun n => (hMm n).stronglyMeasurable).measurable
  set P : Ω → Curve → Prop := fun ω A => A ∈ GeomF s z0 ∧ ∀ n, A.part 0 (A.firstTime (cl (x n))) = M n ω with hPdef
  have hPm : MeasurableSet {ω | P ω (lim ω)} := by
    have h1 : MeasurableSet {ω | lim ω ∈ GeomF s z0} := hlimm (measurableSet_geomF s z0)
    have h2 : ∀ n, MeasurableSet {ω | (lim ω).part 0 ((lim ω).firstTime (cl (x n))) = M n ω} := by
      intro n
      have hf : Measurable fun ω => (lim ω).part 0 ((lim ω).firstTime (cl (x n))) :=
        CurveMeas.measurable_part.comp (hlimm.prodMk (measurable_const.prodMk
          ((N2_9.measurable_firstTime (isClosed_cl (x n))).comp hlimm)))
      exact (hf.prodMk (hMm n)) (isClosed_diagonal (X := Curve)).measurableSet
    have e : {ω | P ω (lim ω)} = {ω | lim ω ∈ GeomF s z0} ∩
        ⋂ n, {ω | (lim ω).part 0 ((lim ω).firstTime (cl (x n))) = M n ω} := by
      ext ω; simp [hPdef]
    rw [e]
    exact h1.inter (MeasurableSet.iInter h2)
  refine ⟨fun ω => if P ω (lim ω) then lim ω else Curve.const (pt z0),
    (Measurable.ite hPm hlimm measurable_const).aemeasurable, ?_⟩
  filter_upwards [hML, hline, hnest] with ω hM hl hn
  by_cases hP : P ω (lim ω)
  · left
    rw [if_pos hP]
    have hg := (geomF_iff hs).1 hP.1
    refine ⟨hg, hexh ω _ fun t ht => ?_⟩
    obtain ⟨n, hnt⟩ := ((stop_tendsto hs hz hg hx hxlim).eventually (lt_mem_nhds ht)).exists
    have hτ := (stop_of_geom hs hz hg (hx n)).1
    refine ⟨_, hnt, hτ.1, hτ.2.le, ?_⟩
    rw [hP.2 n, ← hM n]
    exact (hl n).2.1
  · right
    rw [if_neg hP]
    refine ⟨rfl, fun C hC => hP ?_⟩
    have heq : ∀ n, C.part 0 (C.firstTime (cl (x n))) = M n ω := by
      intro n
      rw [← hM n]
      obtain ⟨hτ, hlev, hmin, hbef⟩ := stop_of_geom hs hz hC.1 (hx n)
      set τ := C.firstTime (cl (x n)) with hτdef
      have hτI : τ ∈ unitInterval := ⟨hτ.1.le, hτ.2.le⟩
      have hFC := hres ω C hC.1.1 hC.2 τ hτ.1 hτ.2.le
      have hstop : ∀ u ∈ unitInterval, (L n ω).run u ∈ level (x n) → u = 1 := by
        intro u hu hr
        have h5 : (L n ω).firstTime (level (x n)) ≤ u :=
          csInf_le ⟨0, by rintro _ (rfl | ⟨h, -⟩); exacts [zero_le_one, h.1]⟩ (Or.inr ⟨hu, hr⟩)
        rw [(hl n).2.2.2] at h5
        exact le_antisymm hu.2 h5
      rcases hn _ _ hbef hFC (hl n).1 (hl n).2.1 with ⟨y, hy, e⟩ | ⟨y, hy, e⟩
      · have h1 : (L n ω).run y = C.run τ := by
          have := congrArg Curve.finish e
          rwa [N47_3Fin.run_part_one, N47_3Fin.run_part_one] at this
        have hy1 := hstop y hy (h1 ▸ hlev)
        rw [hy1, N1_1.part_zero_one] at e
        exact e.symm
      · rw [N1_1.part_part C hτI hy] at e
        have h1 : C.run (τ * y) = (L n ω).finish := by
          have := congrArg Curve.finish e
          rwa [N47_3Fin.run_part_one] at this
        have hτy := unitInterval.mul_mem hτI hy
        have h2 : C.run (τ * y) ∈ cl (x n) := by
          rw [h1]
          obtain ⟨z, hz', he⟩ := (hl n).2.2.1
          rw [← he]; exact pt_mem_cl.2 hz'
        have h3 := hmin _ hτy h2
        have hy1 : y = 1 := le_antisymm hy.2 (by
          have := hτ.1
          nlinarith [h3])
        rw [hy1, mul_one] at e
        exact e
    have hCx : lim ω = C := by
      have ht : Tendsto (fun n => M n ω) atTop (𝓝 C) := by
        have h1 := ((N36_3.continuous_part0 C).tendsto 1).comp (stop_tendsto hs hz hC.1 hx hxlim)
        rw [N1_1.part_zero_one] at h1
        exact h1.congr heq
      exact ht.limUnder_eq
    show P ω (lim ω)
    rw [hCx]
    exact ⟨(geomF_iff hs).2 hC.1, heq⟩

end IGBlueprint.Lib.N79_1Graphs
