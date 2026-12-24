import IGBlueprint.Lib.N11_4SgcDed
import IGBlueprint.Lib.N11_4SdgSt
import IGBlueprint.Lib.N7_3FinNst
import IGBlueprint.Lib.N78_KmeCod

/-! # Node 11.4, `CodeStep`: the states which a pass can reach

The state of a cursor is its path, its word and its chart (`N8_1Fin.st`). One whole stroke or connector is the Borel map `N7_3Fin.nst` on states (`nst_act`, `nst_conn`),
under a Borel condition on state and stage (`Stp`). So the states of the cursors of `Runs` are `it n (w, c)`: `n` steps from the start along the wall `w` with the
stages of the codes `c` (`runs_iff`), and the pairs (wall, state) are an analytic set (`ana_reach`). -/

set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Sgc
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4Sdg IGBlueprint.Lib.N7_3Fin IGBlueprint.Lib.N11_4Rdd2
open IGBlueprint.Lib.N3_2 (BankMap fillChart)
open IGBlueprint.Lib.N8_1Fin (bk bk_congr fill_bk Reg reg_facts st imgB)
open IGBlueprint.Lib.N78_Kme (Cod dcd cod dcd_cod meas_dcd standard_cod)

attribute [-instance] curveTopology
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

variable {k : ℝ} {t : Side} {u : Wall} {h : HField} {c : Cursor} {a : Stage}

/-! ### One step -/

/-- The conditions of one step of `Runs`, on state and stage. -/
def Stp (t : Side) : Set (Cst × Stage) := {x |
  (x.1.2.1.ready ∧ (x.1.2.1, x.2) ∈ fitSet t ∧ x.2.life < ⊤ ∧ (pth x.2).finish ∈ dead t x.1.2.1 ∧
    (pth x.2).trace ∩ dead t x.1.2.1 ⊆ {(pth x.2).finish}) ∨
  (¬x.1.2.1.ready ∧ ¬x.1.2.1.sites t ∩ t.ray = ∅)}

theorem meas_stp (t : Side) : MeasurableSet (Stp t) := by
  have h1 : MeasurableSet {x : Cst × Stage | x.1.2.1.ready} := measurable_wd measurableSet_rdy
  have m : Measurable fun x : Cst × Stage => (pth x.2, x.1.2.1) := (measurable_pth.comp measurable_snd).prodMk measurable_wd
  refine (h1.inter (((measurable_wd.prodMk measurable_snd) (measurableSet_fitSet t)).inter ?_)).union
    (h1.compl.inter (measurable_wd (measurableSet_noSites t)).compl)
  exact (measurableSet_lt (PathMeasurable.measurable_life.comp measurable_snd) measurable_const).inter ((m (meas_end t)).inter (m (meas_first t)))

/-- One whole stroke is `nst` on states. -/
theorem nst_act (hS : St k t u h c) (hr : c.w.ready) (hR : a ∈ Reg) (hlt : a.life < ⊤) :
    st (nextC k c a) = nst k t (st c, a) := by
  have hwd : (st c).2.1 = c.w := rfl
  have hc := hS.trav.emb.cont
  obtain ⟨h4, h5⟩ := reg_facts hR
  obtain ⟨h6, h7⟩ := h5 hlt.ne
  have hz : zet t (st c, a) = bk (a.zipChart a.life.toNNReal) := by
    unfold zet; rw [hwd, ite_eq_left hr, zipB_eq hR hlt.ne]
  unfold nst narc nwd pce
  rw [hwd, ite_eq_left hr, ite_eq_left hr, pth_eq hR, cv_eq hR, imgB_eq h4, hz]
  refine Prod.ext ?_ (Prod.ext rfl ?_)
  · show c.past.join (a.path.map c.chart) = c.past.join (a.path.map (fillChart (bk c.chart)))
    rw [N17_2Chart.map_congr h4 (fill_bk hc)]
  · refine bk_congr fun z hz' => ?_
    show c.chart (a.zipChart a.life.toNNReal z) = fillChart (bk c.chart) (fillChart (bk _) z)
    rw [fill_bk h6 hz', fill_bk hc (h7 hz')]

/-- One connector is `nst` on states, with any stage. -/
theorem nst_conn (hk : ordinary k) (hS : St k t u h c) (hr : ¬c.w.ready) (hE : c.w.sites t ∩ t.ray ≠ ∅) (a : Stage) :
    st (c.connect k t) = nst k t (st c, a) := by
  have hwd : (st c).2.1 = c.w := rfl
  have e : c.step k t = c.connect k t := by
    unfold Cursor.step; rw [hS.run]; simp only [Bool.false_eq_true, ite_false, hr]
  have h1 := (step_eq hk hS (fun h => absurd h hr) (by rintro (h | h); exacts [hr h.1, hE h.2])).1
  rw [e] at h1
  rw [h1]
  unfold nst narc nwd zet pce
  simp only [hwd, ite_eq_right hr]

/-! ### All steps -/

/-- The state at the start of a pass. -/
def start (k : ℝ) (t : Side) (w : Wall) : Cst := (.const (pt 0), passWord k t w, bk id)

/-- The state after `n` steps from the wall `x.1`, with the stages of the codes `x.2`. -/
def it (k : ℝ) (t : Side) : ℕ → Wall × (ℕ → Cod) → Cst
  | 0, x => start k t x.1
  | n + 1, x => nst k t (it k t n x, dcd (x.2 n))

theorem meas_it (k : ℝ) (t : Side) : ∀ n, Measurable (it k t n)
  | 0 => (measurable_const.prodMk ((N7_3Base.measurable_passWord k t).prodMk measurable_const)).comp measurable_fst
  | n + 1 => (measurable_nst k t).comp ((meas_it k t n).prodMk (meas_dcd.comp ((measurable_pi_apply n).comp measurable_snd)))

theorem it_congr {w : Wall} {c c' : ℕ → Cod} : ∀ n, (∀ i < n, c i = c' i) → it k t n (w, c) = it k t n (w, c')
  | 0, _ => rfl
  | n + 1, h => by
    show nst k t (it k t n (w, c), dcd (c n)) = nst k t (it k t n (w, c'), dcd (c' n))
    rw [it_congr n fun i hi => h i (hi.trans n.lt_succ_self), h n n.lt_succ_self]

theorem dcd_reg (hR : a ∈ Reg) : dcd (cod a) = a := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := (reg_more hR).1
  exact dcd_cod h1 h2 h3

/-- The pairs (wall, state) which a pass reaches. -/
def Reach (k : ℝ) (t : Side) : Set (Wall × Cst) := {x | ∃ (n : ℕ) (c : ℕ → Cod), (∀ i < n, (it k t i (x.1, c), dcd (c i)) ∈ Stp t) ∧ x.2 = it k t n (x.1, c)}

/-- One step more. -/
theorem reach_next {w : Wall} {s s' : Cst} (hs : (w, s) ∈ Reach k t) (b : Cod) (h : (s, dcd b) ∈ Stp t) (e : s' = nst k t (s, dcd b)) :
    (w, s') ∈ Reach k t := by
  obtain ⟨n, c, hc, es⟩ := hs
  change s = it k t n (w, c) at es
  subst es
  have e1 : ∀ i ≤ n, it k t i (w, Function.update c n b) = it k t i (w, c) := fun i hi =>
    it_congr i fun j hj => Function.update_of_ne (hj.trans_le hi).ne _ _
  refine ⟨n + 1, Function.update c n b, fun i hi => ?_, ?_⟩
  · show (it k t i (w, _), _) ∈ Stp t
    rw [e1 i (Nat.lt_succ_iff.1 hi)]
    rcases (Nat.lt_succ_iff.1 hi).lt_or_eq with h1 | rfl
    · rw [Function.update_of_ne h1.ne]; exact hc i h1
    · rw [Function.update_self]; exact h
  · show s' = nst k t (it k t n (w, Function.update c n b), dcd (Function.update c n b n))
    rw [e1 n le_rfl, Function.update_self]; exact e

/-- **The states of the cursors of `Runs`.** -/
theorem runs_iff (hk : ordinary k) (hu : u.valid) (s : Cst) : (∃ c, N11_4Sdg.Runs k t u c ∧ st c = s) ↔ (u, s) ∈ Reach k t := by
  constructor
  · rintro ⟨c, hc, rfl⟩
    induction hc with
    | zero h => exact ⟨0, fun _ => cod default, fun i hi => absurd hi (Nat.not_lt_zero i), rfl⟩
    | act c a H hr hR hF hl h1 h2 ih =>
      obtain ⟨h, hS⟩ := runs_st hk hu H
      have ea := dcd_reg hR
      refine reach_next ih (cod a) ?_ ?_
      · rw [ea]; exact Or.inl ⟨hr, ⟨hR, hF⟩, hl, by rw [pth_eq hR]; exact h1, by rw [pth_eq hR]; exact h2⟩
      · rw [ea]; exact nst_act hS hr hR hl
    | conn c H hr hE ih =>
      obtain ⟨h, hS⟩ := runs_st hk hu H
      exact reach_next ih (cod default) (Or.inr ⟨hr, hE⟩) (nst_conn hk hS hr hE _)
  · rintro ⟨n, c, hc, e⟩
    change s = it k t n (u, c) at e
    subst e
    induction n with
    | zero => exact ⟨_, N11_4Sdg.Runs.zero 0, rfl⟩
    | succ n ih =>
      obtain ⟨c', H, e⟩ := ih fun i hi => hc i (hi.trans n.lt_succ_self)
      obtain ⟨h, hS⟩ := runs_st hk hu H
      have h1 : (st c', dcd (c n)) ∈ Stp t := by rw [e]; exact hc n n.lt_succ_self
      show ∃ c₁, N11_4Sdg.Runs k t u c₁ ∧ st c₁ = nst k t (it k t n (u, c), dcd (c n))
      rw [← e]
      rcases h1 with ⟨hr, ⟨hR, hF⟩, hl, h2, h3⟩ | ⟨hr, hE⟩
      · rw [pth_eq hR] at h2 h3
        exact ⟨_, N11_4Sdg.Runs.act c' _ H hr hR hF hl h2 h3, nst_act hS hr hR hl⟩
      · exact ⟨_, N11_4Sdg.Runs.conn c' H hr hE, nst_conn hk hS hr hE _⟩

/-- **The states which a pass reaches are an analytic set.** -/
theorem ana_reach (k : ℝ) (t : Side) : Ana (Reach k t) := by
  have := standard_cod
  let P := (Wall × Cst) × (ℕ × (ℕ → Cod))
  have m : ∀ i, Measurable fun x : P => it k t i (x.1.1, x.2.2) := fun i => (meas_it k t i).comp (measurable_fst.fst.prodMk measurable_snd.snd)
  have h1 : MeasurableSet {x : P | ∀ i, i < x.2.1 → (it k t i (x.1.1, x.2.2), dcd (x.2.2 i)) ∈ Stp t} := by
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.imp (measurableSet_lt measurable_const measurable_snd.fst)
      (((m i).prodMk (meas_dcd.comp ((measurable_pi_apply i).comp measurable_snd.snd))) (meas_stp t))
  have h2 : MeasurableSet {x : P | x.1.2 = it k t x.2.1 (x.1.1, x.2.2)} := by
    refine measurableSet_eq_fun measurable_fst.snd ?_
    have h3 : Measurable fun y : ℕ × (Wall × (ℕ → Cod)) => it k t y.1 y.2 := measurable_from_prod_countable_right fun n => meas_it k t n
    exact h3.comp (measurable_snd.fst.prodMk (measurable_fst.fst.prodMk measurable_snd.snd))
  convert (h1.inter h2).ana.proj using 1
  ext x
  exact ⟨fun ⟨n, c, a, b⟩ => ⟨(n, c), a, b⟩, fun ⟨⟨n, c⟩, a, b⟩ => ⟨n, c, a, b⟩⟩

end IGBlueprint.Lib.N11_4Sgc
