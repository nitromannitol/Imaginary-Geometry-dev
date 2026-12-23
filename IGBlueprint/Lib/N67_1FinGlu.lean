import IGBlueprint.Lib.N67_1FinRex
import IGBlueprint.Lib.N67_1FinSpg
import IGBlueprint.Lib.N59_1FinTop
import IGBlueprint.Lib.N62_6FinLnk

/-!
# Node 67.1: common arcs of lifts, of their images and of the walks behind them

`meet_trans`, `ahead_trans`: common arcs are transitive. `meetX_walk`, `aheadX_walk`: common arcs up to the exchange, for curves which run along walks. `meet_img`,
`ahead_lift`: common arcs of two lifts and of their images.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N67_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N59_1Fin (Meet Ahead arc_simple Meet.symm)

variable {A B D X Y E F : Curve} {t v x w : ℝ} {u : ℂ}

theorem Ahead.symm (h : Ahead A B t v) : Ahead B A v t := by
  obtain ⟨p, hp, q, hq, e⟩ := h; exact ⟨q, hq, p, hp, e.symm⟩

/-- **A curve of positive length is constant on no interval.** -/
theorem not_flat {X : Curve} (hX : 0 < N1_1.Lc X) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) : (X.part a b).Nontrivial := by
  unfold Curve.Nontrivial
  rw [N47_3Fin.trace_part X ha hab.le hb]
  by_contra hn
  rw [Set.not_nontrivial_iff] at hn
  have h1 : Curve.clock X.rep ⟨a, ha, hab.le.trans hb⟩ = Curve.clock X.rep ⟨b, ha.trans hab.le, hb⟩ := by
    refine N1_1.clock_eq_of_const _ (show a ≤ b from hab.le) fun r hr hr' => ?_
    have e : ∀ t : unitInterval, X.rep t = X.run t := fun t => by
      exact (N17_2Chart.run_coe X t).symm
    rw [e, e]
    exact hn (mem_image_of_mem _ ⟨hr, hr'⟩) (mem_image_of_mem _ ⟨le_rfl, hab.le⟩)
  have hcs := CurveRepMeasurable.cs_iff.1 (CurveRepMeasurable.rep_mem X)
  have h2 : a * N1_1.Lc X = b * N1_1.Lc X := (hcs ⟨a, ha, hab.le.trans hb⟩).symm.trans (h1.trans (hcs ⟨b, ha.trans hab.le, hb⟩))
  exact hab.ne (mul_right_cancel₀ hX.ne' h2)

theorem len_simple {X : Curve} (hX : X.Simple) : 0 < N1_1.Lc X :=
  N1_1.Lc_pos_of_ne fun e => zero_ne_one (hX ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ e)

/-- A common piece is cut at a time of the second curve, which need not be simple. -/
theorem arc_cut' (hB : 0 < N1_1.Lc B) {a b : ℝ} (hat : a < t) (hb : 0 ≤ b) (hbv : b < v) (hv : v ≤ 1)
    (h : A.part a t = B.part b v) {c : ℝ} (hc : c ∈ Ico b v) :
    ∃ c' ∈ Ico a t, A.run c' = B.run c ∧ A.part c' t = B.part c v ∧ (b < c → a < c' ∧ A.part a c' = B.part b c) := by
  obtain ⟨c', hc', h1, h2, h3⟩ := N47_3Fin.cut_common hbv.le hat.le h (not_flat hB hb hbv hv) ⟨hc.1, hc.2.le⟩
  have triv : ∀ r : ℝ, ¬ (A.part r r).Nontrivial := fun r hn => by
    obtain ⟨p, hp, q, hq, hpq⟩ := hn
    have h4 : (fun s : ℝ => A.run (r + (r - r) * s)) = fun _ => A.run r := by funext s; rw [sub_self, zero_mul, add_zero]
    have h5 : (A.part r r).trace = (fun _ : ℝ => A.run r) '' Icc 0 1 := by
      show (Curve.ofFun fun s : ℝ => A.run (r + (r - r) * s)).trace = _
      rw [h4]; exact N5_2.trace_ofFun continuousOn_const
    rw [h5] at hp hq
    obtain ⟨_, -, rfl⟩ := hp; obtain ⟨_, -, rfl⟩ := hq; exact hpq rfl
  refine ⟨c', ⟨hc'.1, lt_of_le_of_ne hc'.2 fun e => ?_⟩, h3, h2, fun hbc => ⟨lt_of_le_of_ne hc'.1 fun e => ?_, h1⟩⟩
  · exact triv t (by have := not_flat hB (hb.trans hc.1) hc.2 hv; rwa [← h2, e] at this)
  · exact triv a (by have := not_flat hB hb hbc (hc.2.le.trans hv); rwa [← h1, ← e] at this)

theorem meet_trans (hB : 0 < N1_1.Lc B) (hv : v ≤ 1) (h : Meet A B t v) (h' : Meet B D v w) : Meet A D t w := by
  obtain ⟨a, ha, b, hb, e⟩ := h
  obtain ⟨b', hb', d, hd, e'⟩ := h'
  obtain ⟨c, hc, -, h1, -⟩ := arc_cut' hB ha.2 hb.1 hb.2 hv e (c := max b b') ⟨le_max_left _ _, max_lt hb.2 hb'.2⟩
  obtain ⟨c', hc', -, h2, -⟩ := arc_cut' hB hd.2 hb'.1 hb'.2 hv e'.symm (c := max b b') ⟨le_max_right _ _, max_lt hb.2 hb'.2⟩
  exact ⟨c, ⟨ha.1.trans hc.1, hc.2⟩, c', ⟨hd.1.trans hc'.1, hc'.2⟩, h1.trans h2.symm⟩

/-- A shorter common arc. -/
theorem fwd_cut (hB : 0 < N1_1.Lc B) (hv : 0 ≤ v) {p q c : ℝ} (hp : p ∈ Ioc t 1) (hq : q ∈ Ioc v 1)
    (e : A.part t p = B.part v q) (hc : c ∈ Ioc v q) : ∃ c' ∈ Ioc t p, A.part t c' = B.part v c := by
  rcases hc.2.lt_or_eq with h | rfl
  · obtain ⟨c', hc', -, -, h1⟩ := arc_cut' hB hp.1 hv hq.1 hq.2 e (c := c) ⟨hc.1.le, h⟩
    exact ⟨c', ⟨(h1 hc.1).1, hc'.2.le⟩, (h1 hc.1).2⟩
  · exact ⟨p, ⟨hp.1, le_rfl⟩, e⟩

theorem ahead_trans (hB : 0 < N1_1.Lc B) (hv : 0 ≤ v) (h : Ahead A B t v) (h' : Ahead B D v w) : Ahead A D t w := by
  obtain ⟨p, hp, q, hq, e⟩ := h
  obtain ⟨q', hq', r, hr, e'⟩ := h'
  have hc : v < min q q' := lt_min hq.1 hq'.1
  obtain ⟨c, hc1, h1⟩ := fwd_cut hB hv hp hq e (c := min q q') ⟨hc, min_le_left _ _⟩
  obtain ⟨c', hc2, h2⟩ := fwd_cut hB hv hr hq' e'.symm (c := min q q') ⟨hc, min_le_right _ _⟩
  exact ⟨c, ⟨hc1.1, hc1.2.trans hp.2⟩, c', ⟨hc2.1, hc2.2.trans hr.2⟩, h1.trans h2.symm⟩

/-! ### The exchange -/

variable {κ η φ ψ : ℝ → ℝ} {G : SphereMap}

/-- The clock of the exchanged curve. -/
theorem pic_ex {Y : Curve} (hY : 0 < N1_1.Lc Y) : ∃ κ, Pic exchange Y κ ∧ StrictMonoOn κ (Icc 0 1) := by
  have h1 := not_flat hY le_rfl zero_lt_one le_rfl
  unfold Curve.Nontrivial at h1
  rw [N47_3Fin.trace_part Y le_rfl zero_le_one le_rfl] at h1
  obtain ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, hab⟩ := h1
  obtain ⟨κ, hκ⟩ := exists_pic (c := Y) (F := exchange) ex_cont.continuousOn ha hb fun e => hab (ex_inj e)
  refine ⟨κ, hκ, fun s hs t ht hst => lt_of_le_of_ne (hκ.mono hs ht hst.le) fun e => ?_⟩
  obtain ⟨_, h2, _, h3, h4⟩ := not_flat hY hs.1 hst ht.2
  rw [N47_3Fin.trace_part Y hs.1 hst.le ht.2] at h2 h3
  obtain ⟨p, hp, rfl⟩ := h2; obtain ⟨q, hq, rfl⟩ := h3
  have key : ∀ r ∈ Icc s t, exchange (Y.run r) = (Y.map exchange).run (κ s) := fun r hr => by
    have hr1 : r ∈ Icc (0:ℝ) 1 := ⟨hs.1.trans hr.1, hr.2.trans ht.2⟩
    rw [← hκ.run r hr1]
    congr 1
    exact le_antisymm (e ▸ hκ.mono hr1 ht hr.2) (hκ.mono hs hr1 hr.1)
  exact h4 (ex_inj ((key p hp).trans (key q hq).symm))

theorem meet_img (pE : Pic G E φ) (sE : StrictMonoOn φ (Icc 0 1)) (pF : Pic G F ψ) (sF : StrictMonoOn ψ (Icc 0 1)) (ht : t ≤ 1) (hv : v ≤ 1)
    (h : Meet E F t v) : Meet (E.map G) (F.map G) (φ t) (ψ v) := by
  obtain ⟨a, ha, b, hb, e⟩ := h
  have ha1 : a ∈ Icc (0 : ℝ) 1 := ⟨ha.1, ha.2.le.trans ht⟩
  have hb1 : b ∈ Icc (0 : ℝ) 1 := ⟨hb.1, hb.2.le.trans hv⟩
  refine ⟨φ a, ⟨(pE.mem ha1).1, sE ha1 ⟨ha.1.trans ha.2.le, ht⟩ ha.2⟩, ψ b, ⟨(pF.mem hb1).1, sF hb1 ⟨hb.1.trans hb.2.le, hv⟩ hb.2⟩, ?_⟩
  rw [pE.part a t ha.1 ha.2.le ht, pF.part b v hb.1 hb.2.le hv, e]

theorem ahead_img (pE : Pic G E φ) (sE : StrictMonoOn φ (Icc 0 1)) (pF : Pic G F ψ) (sF : StrictMonoOn ψ (Icc 0 1)) (ht : 0 ≤ t) (hv : 0 ≤ v)
    (h : Ahead E F t v) : Ahead (E.map G) (F.map G) (φ t) (ψ v) := by
  obtain ⟨p, hp, q, hq, e⟩ := h
  have hp1 : p ∈ Icc (0 : ℝ) 1 := ⟨ht.trans hp.1.le, hp.2⟩
  have hq1 : q ∈ Icc (0 : ℝ) 1 := ⟨hv.trans hq.1.le, hq.2⟩
  refine ⟨φ p, ⟨sE ⟨ht, hp.1.le.trans hp.2⟩ hp1 hp.1, (pE.mem hp1).2⟩, ψ q, ⟨sF ⟨hv, hq.1.le.trans hq.2⟩ hq1 hq.1, (pF.mem hq1).2⟩, ?_⟩
  rw [pE.part t p ht hp.1.le hp.2, pF.part v q hv hq.1.le hq.2, e]

/-- Back from the first plane. -/
theorem meetX_of (hκ : Pic exchange B κ) (hv : v ∈ Icc (0 : ℝ) 1) (h : Meet A (B.map exchange) t (κ v)) : MeetX A B t v := by
  obtain ⟨b, hb, a, ha, e⟩ := hκ.meet hv (Meet.symm h)
  exact ⟨a, ha, b, hb, e.symm⟩

theorem meetX_meet (hκ : Pic exchange B κ) (sκ : StrictMonoOn κ (Icc 0 1)) (hv : v ≤ 1) (h : MeetX A B t v) : Meet A (B.map exchange) t (κ v) := by
  obtain ⟨a, ha, b, hb, e⟩ := h
  have hb1 : b ∈ Icc (0 : ℝ) 1 := ⟨hb.1, hb.2.le.trans hv⟩
  exact ⟨a, ha, κ b, ⟨(hκ.mem hb1).1, sκ hb1 ⟨hb.1.trans hb.2.le, hv⟩ hb.2⟩, e.trans (hκ.part b v hb.1 hb.2.le hv).symm⟩

theorem aheadX_ahead (hκ : Pic exchange B κ) (sκ : StrictMonoOn κ (Icc 0 1)) (hv : 0 ≤ v) (h : AheadX A B t v) : Ahead A (B.map exchange) t (κ v) := by
  obtain ⟨p, hp, q, hq, e⟩ := h
  have hq1 : q ∈ Icc (0 : ℝ) 1 := ⟨hv.trans hq.1.le, hq.2⟩
  exact ⟨p, hp, κ q, ⟨sκ ⟨hv, hq.1.le.trans hq.2⟩ hq1 hq.1, (hκ.mem hq1).2⟩, e.trans (hκ.part v q hv hq.1.le hq.2).symm⟩

theorem aheadX_of (hκ : Pic exchange B κ) (hv : v ∈ Icc (0 : ℝ) 1) (h : Ahead A (B.map exchange) t (κ v)) : AheadX A B t v := by
  obtain ⟨q, hq, p, hp, e⟩ := hκ.ahead hv (Ahead.symm h)
  exact ⟨p, hp, q, hq, e.symm⟩

/-- **Common arcs of the walks behind two curves.** The curves `X`, `Y` need not be simple. -/
theorem meetX_walk (hX : 0 < N1_1.Lc X) (hY : 0 < N1_1.Lc Y) (hB : 0 < N1_1.Lc B) (hx : x ≤ 1) (hv : v ∈ Icc (0 : ℝ) 1) (hw : w ∈ Icc (0 : ℝ) 1)
    (h1 : Meet X A x t) (h2 : MeetX X Y x v) (h3 : Meet Y B v w) : MeetX A B t w := by
  obtain ⟨κ, hκ, sκ⟩ := pic_ex hY
  obtain ⟨η, hη, sη⟩ := pic_ex hB
  exact meetX_of hη hw (meet_trans hX hx (Meet.symm h1) (meet_trans hκ.len (hκ.mem hv).2 (meetX_meet hκ sκ hv.2 h2) (meet_img hκ sκ hη sη hv.2 hw.2 h3)))

theorem aheadX_walk (hY : 0 < N1_1.Lc Y) (hA : 0 < N1_1.Lc A) (hB : 0 < N1_1.Lc B) (ht : 0 ≤ t) (hv : v ∈ Icc (0 : ℝ) 1) (hw : w ∈ Icc (0 : ℝ) 1)
    (h1 : Ahead X A x t) (h2 : AheadX A B t w) (h3 : Ahead Y B v w) : AheadX X Y x v := by
  obtain ⟨κ, hκ, sκ⟩ := pic_ex hY
  obtain ⟨η, hη, sη⟩ := pic_ex hB
  exact aheadX_of hκ hv (ahead_trans hA ht h1 (ahead_trans hη.len (hη.mem hw).1 (aheadX_ahead hη sη hw.1 h2)
    (Ahead.symm (ahead_img hκ sκ hη sη hv.1 hw.1 h3))))

/-! ### The images of two lifts -/

/-- **Common arcs lift.** -/
theorem ahead_lift (hu : u ∈ H) (hE : E.Simple) (hF : F.Simple) (nE : ∀ r ∈ Ioc (0 : ℝ) 1, E.run r ≠ pt 0) (nF : ∀ r ∈ Ioc (0 : ℝ) 1, F.run r ≠ pt 0)
    (pE : Pic (coverOut u) E φ) (pF : Pic (coverOut u) F ψ) (ht : t ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1)
    (h0 : E.run t = F.run v) (h : Ahead (E.map (coverOut u)) (F.map (coverOut u)) (φ t) (ψ v)) : Ahead E F t v := by
  obtain ⟨β, hβ, q, hq, e⟩ := pE.ahead ⟨ht.1.le, ht.2.le⟩ h
  obtain ⟨q₀, hq₀, rfl⟩ := pF.surj hv.1.le hv.2.le le_rfl (x := q) ⟨hq.1.le, hq.2.trans pF.one.ge⟩
  have hlt : v < q₀ := lt_of_le_of_ne hq₀.1 fun e0 => by rw [← e0] at hq; exact lt_irrefl _ hq.1
  rw [pF.part v q₀ hv.1.le hq₀.1 hq₀.2] at e
  have pr : ∀ {c : Curve} {a b : ℝ}, a ≤ b → ∀ r ∈ Icc (0 : ℝ) 1, ∃ r' ∈ Icc a b, (c.part a b).run r = c.run r' := fun {c a b} hab r hr => by
    obtain ⟨r', h2, h3, -⟩ := N62_6Fin.part_run c a b hab hr
    exact ⟨r', h2, h3⟩
  refine ⟨β, hβ, q₀, ⟨hlt, hq₀.2⟩, lift_eq hu (arc_simple hE ht.1.le hβ.1 hβ.2) (arc_simple hF hv.1.le hlt hq₀.2) (fun r hr => ?_) (fun r hr => ?_)
    (pE.cont.mono (part_sub ht.1.le hβ.1.le hβ.2)) (pF.cont.mono (part_sub hv.1.le hq₀.1 hq₀.2)) e ?_⟩
  · obtain ⟨r', h1, h2⟩ := pr (c := E) hβ.1.le r hr
    rw [h2]; exact nE r' ⟨ht.1.trans_le h1.1, h1.2.trans hβ.2⟩
  · obtain ⟨r', h1, h2⟩ := pr (c := F) hq₀.1 r hr
    rw [h2]; exact nF r' ⟨hv.1.trans_le h1.1, h1.2.trans hq₀.2⟩
  · exact (N47_3Fin.run_part_zero E t β).trans (h0.trans (N47_3Fin.run_part_zero F v q₀).symm)

end IGBlueprint.Lib.N67_1Fin
