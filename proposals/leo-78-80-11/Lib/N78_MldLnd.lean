import IGBlueprint.Lib.N78_MldArc
import IGBlueprint.Lib.N78_MldTrn
import IGBlueprint.Lib.N79_1FedFilIdx
import IGBlueprint.Lib.N62_5FinCor

/-!
# Node 78.1: `LandStep`

`landStep`: a seed line which has merged with the boundary line and does not end at the pole lands with the terminal index `0` on the right of the origin and `1` on the
left. The boundary line, read from its start, arrives with a turn in `(-π,0)` on the right and in `(π,2π)` on the left (`turn_at`), the seed line has the same
absolute heights, and `N79_1FedWgt.Good.land` reads the index.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N78_Mld

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N78_Moc IGBlueprint.Lib.N78_Mom
open IGBlueprint.Lib.N79_1FedMrg (Turns ae_turns linePass)

variable {q : ℝ} {z : ℂ} {h : HField}

/-- Near a point off the origin the heights of an adjacent word are constant, and on one side they are between the critical heights. -/
theorem data_near (hq : 0 < q) {l r : ℝ} (hl : -2 < l) (hr : -2 < r) {x : ℝ} (hx : x ≠ 0) : ∃ c : ℝ,
    (∀ᶠ y in 𝓝 x, y ∉ (N7_1H.stepsOf q (.adjacent l r)).changes → (N7_1H.stepsOf q (.adjacent l r)).value y = c) ∧ (0 < x → -lam q < c) ∧ (x < 0 → c < lam q) := by
  have hlam : 0 < lam q := div_pos Real.pi_pos (Real.sqrt_pos.2 hq)
  rcases lt_or_gt_of_ne hx with h | h
  · refine ⟨-(lam q * (1 + l)), ?_, fun h' => absurd h (not_lt.2 h'.le), fun _ => by nlinarith⟩
    filter_upwards [Iio_mem_nhds h] with y hy _
    exact (N6_3Nest.adj_heights q l r y).trans ((ite_eq_left hy).trans (neg_mul _ _))
  · refine ⟨lam q * (1 + r), ?_, fun _ => by nlinarith, fun h' => absurd h (not_lt.2 h'.le)⟩
    filter_upwards [Ioi_mem_nhds h] with y hy _
    exact (N6_3Nest.adj_heights q l r y).trans (ite_eq_right (not_lt.2 (le_of_lt hy)))

/-- What is used at the landing. -/
structure Arrive (q : ℝ) (w : Word) (z : ℂ) (h : HField) (x t u : ℝ) (S : ℝ → ℝ → ℝ) (e : Side) (c : ℝ) : Prop where
  side : 0 < -e.sign * x
  lands : N79_1Fed.Lands q (N7_1H.stepsOf q w) h z (linePass (graphPath q w h) S) u t x c e

/-- **The landing of the last arc.** -/
theorem arrive {l m : ℝ} (hq : flowing q) (hl : -2 < l) (hm : -2 < m) (hz : z ∈ H) {x t u : ℝ} {f : ℝ → ℝ} {S : ℝ → ℝ → ℝ}
    (hA : Arc q (.adjacent l m) z h x t u f) (hg : N79_1FedWgt.Good q (N7_1H.stepsOf q (.adjacent l m)) z h)
    (hS : Turns q h (graphPath q (.adjacent l m) h) 0 S) : ∃ e c, Arrive q (.adjacent l m) z h x t u S e c := by
  set X := graphPath q (.adjacent l m) h with hXd
  have ht : t ∈ Ioo (0:ℝ) 1 := ⟨hA.start.1.trans hA.start.2, hA.time⟩
  have hP := N43_2Fin.path_of_fine hg.fine
  have hx : x ≠ 0 := fun h0 => ht.1.ne' (hS.simple ⟨ht.1.le, ht.2.le⟩ ⟨le_rfl, zero_le_one⟩ (by rw [hA.last, hS.start, h0]; rfl))
  have hvt : value (X.run t) = x := by rw [hA.last]; exact N79_1Cross.value_pt _
  have hIc : Icc 0 t ⊆ Ico (0:ℝ) 1 := fun s hs => ⟨hs.1, hs.2.trans_lt ht.2⟩
  obtain ⟨e, he, hturn⟩ := turn_at (v := fun s => value (X.run s)) hS.secants hIc ht.1 hvt
    (by rw [hS.norm t ht, hvt, Complex.ofReal_zero, sub_zero]) hx fun s hs => hS.upper s (hIc hs)
  have hpos : ∀ r ∈ Ico u t, value (X.run r) = ry q (.adjacent l m) z h (f r) := fun r hr => by rw [(hA.clock r hr).2, N79_1Cross.value_pt]
  have him : ∀ r ∈ Ico u t, 0 < (value (X.run r)).im := fun r hr => by
    rw [(hA.clock r hr).2, N79_1Cross.value_pt]; exact hP.maps (hA.clock r hr).1
  obtain ⟨c, hc, hc1, hc2⟩ := data_near hq.1 hl hm hx
  have hut : Icc u t ⊆ Ioo (0:ℝ) 1 := fun s hs => ⟨hA.start.1.trans_le hs.1, hs.2.trans_lt ht.2⟩
  have hal : N79_1Fed.Along q (N7_1H.stepsOf q (.adjacent l m)) h z (linePass X S) u t :=
    ⟨⟨f, hA.mono, hA.cont, fun r hr => ⟨(hA.clock r hr).1, by
        show value (X.run r) = _
        rw [(hA.clock r hr).2, N79_1Cross.value_pt]
        exact ((hg.fine.atPoint_eq (p := .flow q 0 0) (θ := 0) (j := 0) (hA.clock r hr).1).trans (hg.fine.pos_eq (hA.clock r hr).1)).symm⟩⟩,
      fun r hr => hS.banked r (hut (Ioo_subset_Icc_self hr)) (him r (Ioo_subset_Ico_self hr))⟩
  have hsec : liftedSecants (Icc u t) (linePass X S).pos (linePass X S).arg := N27_5.liftedSecants_mono (hut.trans Ioo_subset_Ico_self) hS.secants
  have hcont : ContinuousOn (linePass X S).pos (Icc u t) := hS.cont.mono (hut.trans Ioo_subset_Ico_self)
  have hturn' : ∀ r ∈ Ico u t, S r t ∈ e.select (Ioo (-π) 0) (Ioo π (2 * π)) := fun r hr => hturn r ⟨hA.start.1.le.trans hr.1, hr.2⟩ (him r hr)
  have hrule := hg.rule hq hz (linePass X S) u t x c hA.start.2 hut hcont hvt hsec rfl hal hc
  refine ⟨e, c, he, hA.start.2, hut, hcont, hvt, hsec, rfl, hal, hturn', hc, abs_lt.2 ?_⟩
  cases e
  · exact ⟨hc1 (by simpa [Side.sign] using he), hrule.1 hturn'⟩
  · exact ⟨hrule.2 hturn', hc2 (by simpa [Side.sign] using he)⟩

/-- The word of the moving path. -/
theorem moving_adjacent {p : PairParameters} (hp : p.good) (j : Bool) : ∃ l r : ℝ, -2 < l ∧ -2 < r ∧ movingWord p j = .adjacent l r := by
  have hlam : 0 < lam p.q := div_pos Real.pi_pos (Real.sqrt_pos.2 hp.1.1)
  have h1 := div_pos hp.2.1 hlam
  have h2 := div_pos (sub_pos.2 hp.2.2) hlam
  cases j
  · exact ⟨p.left, p.right, by unfold PairParameters.left; linarith, by unfold PairParameters.right; linarith, rfl⟩
  · refine ⟨p.swap.left, p.swap.right, ?_, ?_, rfl⟩
    · have : 0 < (p.r - (p.r - p.d)) / lam p.q := by rw [sub_sub_cancel]; exact h1
      show -2 < (p.r - (p.r - p.d)) / lam p.q - 2; linarith
    · show -2 < (p.r - p.d) / lam p.q - 2; linarith

/-- **`LandStep`.** -/
theorem landStep : LandStep := by
  intro p hp j z hz
  obtain ⟨l, r, hl, hr, hw'⟩ := moving_adjacent hp j
  have hq := hp.1
  have hw := moving_legal hp j
  rw [hw'] at hw ⊢
  set w : Word := .adjacent l r with hwd
  have hb : (N7_1H.stepsOf p.q w).valid := N7_1H.stepsOf_valid _ _
  have g1 := ae_turns hq hb (ready_steps hq hw)
  have g2 := N79_1FedWgt.ae_good hq hb hz
  have g3 := N62_2Fin.ae_wlk (θ := 0) hq hb hz
  have g4 := N62_5Fin.ae_term (θ := 0) hq hb hz
  rw [law_eq] at g1 g2 g3 g4
  filter_upwards [ae_arc hq hw hz, ae_stem (w := w) hq hz, g1, g2, g3, g4] with h hA hst ⟨S, hS⟩ hg ⟨y, hW⟩ ht hM hf
  rw [N65_1Fin.ArmS.line_zero hq.1 hw.1 h] at hS
  obtain ⟨x, t, u, f, hA⟩ := hA hM hf
  obtain ⟨e, c, hE⟩ := arrive hq hl hr hz hA hg hS
  have hL := hg.land hq hz hE.lands
  set a := arr p.q w z h with ha
  have hfin : a.stem.finish = realPt x := by rw [hst]; exact hA.finish
  have hax : a.x = x := by
    show (value a.stem.finish).re = x
    rw [hfin]; exact congrArg Complex.re (N79_1Cross.value_pt (x:ℂ))
  have hland : a.landed := ⟨hW.clo, hW.open_sub, by rw [hax]; exact hfin⟩
  have hreg : a.regularHit := ⟨hland, by rw [hax]; exact hL.ordinary⟩
  have hidx : a.index = e.select 0 1 := hL.index _ (by
    have h5 : (N62_2Fin.pas a).terminalIndex a.x a.index := ht hreg
    rw [hax] at h5; exact h5)
  refine ⟨hreg, ?_, ?_⟩
  · unfold Arrival.turns; rw [hidx]; cases e <;> rfl
  · have hs := hE.side
    unfold Arrival.chosen
    rw [hidx, hax]
    cases e
    · simpa [Side.sign, Side.select] using hs
    · simpa [Side.sign, Side.select] using hs

end IGBlueprint.Lib.N78_Mld
