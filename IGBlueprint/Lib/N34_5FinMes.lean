import IGBlueprint.Lib.N34_5FinDsk
import IGBlueprint.Lib.N34_5FinMesDom

/-!
# Node 34.5, `measStep`: the chain and the integers are measurable

The marked point, the turn and the derivative of the lens of each mark are read from the walls (`exists_marks`). They give the level, the
two lifts on the circle and the integer of each mark before the target. So the chain is a measurable function of the field (`Rd.mble`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_5FinMes
open IGBlueprint IGBlueprint.Lib.N34_5Fin IGBlueprint.Lib.N34_5FinDsk
open IGBlueprint.Lib.N32_3Fin (ctr)
open IGBlueprint.Lib.N28_4Fin (plaw sd)

variable {k : ℝ} {u : ℂ} {q : ℕ → ℂ}

/-- The values off the interval do not matter. -/
theorem fine_nrm {Ls Rs : ℕ → Ray} {c : Contour} {e : Inward} (hF : Fine k u q Ls Rs c e) : Fine k u q Ls Rs c (nrm e) := by
  obtain ⟨⟨hI, hη, ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, hs, hv, hn, hc⟩⟩, hb, hst, hid⟩ := hF
  have e1 : EqOn (nrm e).η e.η e.I := fun t ht => ite_eq_left ht
  have e2 : EqOn (nrm e).A e.A e.I := fun t ht => ite_eq_left ht
  have hne : e.I.Nonempty := by
    obtain ⟨t, ht, -⟩ : (0 : ℝ) ∈ e.A '' e.I := by rw [h7]; trivial
    exact ⟨t, ht⟩
  have h7' : (nrm e).A '' e.I = univ := by rw [e2.image_eq]; exact h7
  refine ⟨⟨hI, fun t ht => (e1 ht).trans (hη t ht), ⟨⟨h1, h2, h3.congr e1, ?_, h5.congr e2, h6.congr e2.symm, h7', fun t ht => ?_⟩,
    hs, hv, hn, hc⟩⟩, hb, fun h => (hst h).congr e2.symm, fun i hi => ?_⟩
  · refine h4.congr' ?_
    obtain ⟨t, ht⟩ := hne
    filter_upwards [Iic_mem_atBot t] with r hr
    exact congrArg pt (e1 (h2 t ht hr)).symm
  · obtain ⟨h9, h10⟩ := h8 t ht
    refine ⟨by rw [e1 ht]; exact h9, ?_⟩
    have h11 : (nrm e).survivor t = e.survivor t := congrArg (fun s => points (e.U s)) (e2 ht)
    rw [h11, h10, (e1.mono (h2 t ht)).image_eq]
  · obtain ⟨h9, h10, h11⟩ := hid i hi
    refine ⟨h9, h10, ?_⟩
    rw [e2 (show c.through (q i) ∈ e.I by rw [hI]; exact hi)]
    exact h11

/-- What a mark says about the chain, in terms of the point, the turn and the derivative. -/
structure Mk (e : Inward) (l : Lens) (z u : ℂ) (s : ℝ) (m : ℂ × ℝ × ℝ) : Prop where
  lev : -Real.log (m.2.2 * (2 * m.1.im)) = s
  cisw : cis (e.w s) = cis (m.2.1 + 2 * m.1.arg)
  gap : e.w s - e.v s = 2 * m.1.arg
  turn : ∃ n : ℤ, m.2.1 - e.v s = n * fullTurn
  pnt : m.1 ∈ H ∧ l.chartAt z (pt m.1) = pt u ∧ m.2.1 = (l.liftMap m.1).im + l.argument m.1 + π / 2

theorem mk_of {l : Lens} {e : Inward} {s : ℝ} {z u : ℂ} {m : ℂ × ℝ × ℝ} (hv : l.valid) (hN : normalizedDisk (e.U s) s (e.f s))
    (hi : e.identifies s z u l) (ha : ∃ a ∈ H, l.chartAt z (pt a) = pt u)
    (hm : ∀ a ∈ H, l.valid → InjOn l.project H → l.project a = u - z → m = (a, (l.liftMap a).im + l.argument a + π / 2, ‖deriv l.project a‖)) :
    Mk e l z u s m := by
  obtain ⟨a, ha, hu⟩ := ha
  obtain ⟨h1, h2, h3, h4⟩ := det_facts hv hN hi ha hu rfl
  obtain ⟨-, -, h5, -⟩ := ident_coord hv hN hi ha hu rfl
  rw [hm a ha hv h1 h2]
  refine ⟨?_, ?_, ?_, ?_, ha, hu, rfl⟩
  · simp only
    rw [h4, Real.log_exp, neg_neg]
  · simp only
    have h6 : ∀ x y : ℝ, cis (x + y) = cis x * cis y := fun x y => by
      unfold cis; rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [h3, h6, h6, h5]
  · simp only; rw [h3]; ring
  · exact N27_3Fin.argOf_diff (argOf_cis _) (h5 ▸ argOf_cis _)

variable {L R : ℕ → PlaneField → Ray}

/-- A field at which all marks are read. -/
structure Ok (k : ℝ) (u : ℂ) (q : ℕ → ℂ) (L R : ℕ → PlaneField → Ray) (m : ℕ → PlaneField → ℂ × ℝ × ℝ) (W : ℕ → PlaneField → Window)
    (h : PlaneField) : Prop where
  gd : ctr k h ∈ N32_3Fin.Gd
  geo : Geo k q (L · h) (R · h) (ctr k h)
  ex : ∃ e, Fine k u q (L · h) (R · h) (ctr k h) e
  mark : ∀ i, h ∈ act k u q i → ∀ a ∈ H, (len k u q L R i h).valid → InjOn (len k u q L R i h).project H →
    (len k u q L R i h).project a = u - q i → m i h = (a, ((len k u q L R i h).liftMap a).im + (len k u q L R i h).argument a + π / 2,
      ‖deriv (len k u q L R i h).project a‖)
  win : ∀ i, h ∈ act k u q i → W i h = N34_5FinPrj.dsk k u q L R i h

theorem exists_ok (B : Base k u q L R) (hE : ∀ᵐ h ∂plaw (sd k), ∃ e, Fine k u q (L · h) (R · h) (ctr k h) e) :
    ∃ (m : ℕ → PlaneField → ℂ × ℝ × ℝ) (W : ℕ → PlaneField → Window), (∀ i, Measurable (m i)) ∧ (∀ i, Measurable (W i)) ∧
      ∀ᵐ h ∂plaw (sd k), Ok k u q L R m W h := by
  have hw : ∀ i, AEMeasurable (wal L R i) (plaw (sd k)) := fun i => ((B.walls i).1 .right).1
  choose c hc hce using fun i => exists_marks B i
  have hd : ∀ i, ∃ β : Walls → Window, Measurable β ∧ ∀ᵐ h ∂plaw (sd k), h ∈ act k u q i → β (wal L R i h) = N34_5FinPrj.dsk k u q L R i h := fun i => by
    obtain ⟨α, β, M, O, -, hβ, -, hv⟩ := N34_5FinPrj.prep B hE i
    exact ⟨β, hβ, hv.mono fun h h1 h2 => (h1 h2).1⟩
  choose β hβ hβe using hd
  have h1 := fun i => (hc i).comp_aemeasurable (hw i)
  have h2 := fun i => (hβ i).comp_aemeasurable (hw i)
  refine ⟨fun i => (h1 i).mk _, fun i => (h2 i).mk _, fun i => (h1 i).measurable_mk, fun i => (h2 i).measurable_mk, ?_⟩
  filter_upwards [gd_ae B, B.geo, hE, ae_all_iff.2 fun i => (h1 i).ae_eq_mk, ae_all_iff.2 fun i => (h2 i).ae_eq_mk,
    ae_all_iff.2 fun i => (ae_act B i).1 (hce i), ae_all_iff.2 hβe] with h g1 g2 g3 g4 g5 g6 g7
  refine ⟨g1, g2, g3, fun i hi a ha hv hj hp => ?_, fun i hi => ?_⟩
  · rw [← g4 i]; exact g6 i hi a ha hv hj hp
  · rw [← g5 i]; exact g7 i hi

variable {m : ℕ → PlaneField → ℂ × ℝ × ℝ} {W : ℕ → PlaneField → Window}

/-- The time of a point. -/
def tim (k : ℝ) (z : ℂ) (h : PlaneField) : ℝ := N32_3Fin.fst z (ctr k h)

theorem Ok.tim_eq {h : PlaneField} (O : Ok k u q L R m W h) (z : ℂ) : tim k z h = (ctr k h).through z := ite_eq_left O.gd

theorem Ok.at_mark {h : PlaneField} (O : Ok k u q L R m W h) {e : Inward} (hF : Fine k u q (L · h) (R · h) (ctr k h) e) (i : ℕ)
    (hi : h ∈ act k u q i) : Mk e (len k u q L R i h) (q i) u (e.A ((ctr k h).through (q i))) (m i h) := by
  obtain ⟨h1, h2, h3, h4⟩ := det_mark hF i hi
  exact mk_of h1 h2 h3 h4 (O.mark i hi)

/-- The chosen chain. -/
def chs (k : ℝ) (u : ℂ) (q : ℕ → ℂ) (L R : ℕ → PlaneField → Ray) (h : PlaneField) : Inward :=
  Classical.epsilon fun e => Fine k u q (L · h) (R · h) (ctr k h) e

theorem exists_rd (hk : flowing k) {G : Set PlaneField} (hG : MeasurableSet G) (hm : ∀ i, Measurable (m i)) (hW : ∀ i, Measurable (W i))
    (O : ∀ h ∈ G, Ok k u q L R m W h) :
    Rd G u (tim k u) (fun i => tim k (q i)) (fun i h => -Real.log ((m i h).2.2 * (2 * (m i h).1.im))) W
      (fun i h => cis ((m i h).2.1 + 2 * (m i h).1.arg)) (fun i h => 2 * (m i h).1.arg)
      (fun h t => N32_3Fin.cur t (ctr k h) - u) (chs k u q L R) := by
  have hF : ∀ h ∈ G, Fine k u q (L · h) (R · h) (ctr k h) (chs k u q L R h) := fun h hh => Classical.epsilon_spec (O h hh).ex
  have hc := N32_3Fin.measurable_ctr hk
  have hac : ∀ h ∈ G, ∀ i, tim k (q i) h < tim k u h → h ∈ act k u q i := fun h hh i hi => by
    rw [(O h hh).tim_eq, (O h hh).tim_eq] at hi; exact hi
  have hM : ∀ h ∈ G, ∀ i, tim k (q i) h < tim k u h → Mk (chs k u q L R h) (len k u q L R i h) (q i) u
      ((chs k u q L R h).A (tim k (q i) h)) (m i h) := fun h hh i hi => by
    rw [(O h hh).tim_eq]; exact (O h hh).at_mark (hF h hh) i (hac h hh i hi)
  have ha (i : ℕ) : Measurable fun h => 2 * (m i h).1.arg := (Complex.measurable_arg.comp (hm i).fst).const_mul 2
  refine ⟨hG, (N32_3Fin.meas_fst u).comp hc, fun i => (N32_3Fin.meas_fst _).comp hc, fun i => ?_, hW, fun i => ?_, ha, ?_,
    fun h hh => ?_, fun h hh t ht => ?_, fun h hh => (hF h hh).contour.2.2.1, fun h hh => ?_, fun h hh i hi => (hM h hh i hi).lev.symm,
    fun h hh i hi => ?_, fun h hh => ?_, fun h hh => ?_, fun h hh => (hF h hh).base, fun h hh i hi => ?_, fun h hh i hi => ?_⟩
  · exact (Real.measurable_log.comp ((hm i).snd.snd.mul ((Complex.measurable_im.comp (hm i).fst).const_mul 2))).neg
  · exact measurable_cis.comp ((hm i).snd.fst.add (ha i))
  · exact (N32_3Fin.meas_cur.comp (measurable_snd.prodMk (hc.comp measurable_fst))).sub_const u
  · rw [(hF h hh).contour.1, (O h hh).tim_eq]
  · rw [(O h hh).tim_eq] at ht
    rw [(hF h hh).contour.2.1 t (by rw [(hF h hh).contour.1]; exact ht)]
    show _ = N32_3Fin.cur t (ctr k h) - u
    unfold N32_3Fin.cur
    rw [ite_eq_left (O h hh).gd]
  · obtain ⟨_, _, _, F, _, _⟩ := (O h hh).geo.world
    have h1 := F.thru.dense
    rw [← range_comp] at h1
    have h2 : (fun i => tim k (q i) h) = (ctr k h).through ∘ q := funext fun i => (O h hh).tim_eq (q i)
    rw [h2]; exact h1
  · have h1 := N34_5Fin.Fine.prj_surv (hF h hh) i (hac h hh i hi)
    rw [(hM h hh i hi).lev, (O h hh).win i (hac h hh i hi), (O h hh).tim_eq]
    exact h1
  · exact continuousOn_univ.1 (hF h hh).contour.2.2.2.1.1
  · exact continuousOn_univ.1 (hF h hh).contour.2.2.2.1.2.1
  · rw [(hM h hh i hi).lev]; exact (hM h hh i hi).cisw
  · rw [(hM h hh i hi).lev]; exact (hM h hh i hi).gap

theorem _root_.IGBlueprint.Lib.N34_5Fin.measStep : MeasStep := by
  intro k u q L R B hE
  obtain ⟨m, W, hm, hW, hO⟩ := exists_ok B hE
  obtain ⟨G, hGP, hG, O⟩ := hO.exists_measurable_mem
  have D := exists_rd B.flow hG hm hW O
  let e := sel G (chs k u q L R)
  have he : Mble e := D.mble
  have hF : ∀ h ∈ G, Fine k u q (L · h) (R · h) (ctr k h) (e h) := fun h hh => by
    have h1 : e h = nrm (chs k u q L R h) := ite_eq_left hh
    rw [h1]; exact fine_nrm (Classical.epsilon_spec (O h hh).ex)
  refine ⟨e, fun j h => ⌊((m j h).2.1 - (e h).v ((e h).A (tim k (q j) h))) / fullTurn + 1 / 2⌋, B, he, fun j => ?_, ?_, ?_⟩
  · have ht : Measurable (tim k (q j)) := D.mT j
    have h1 : Measurable fun h => (e h).A (tim k (q j) h) := he.A.comp (measurable_id.prodMk ht)
    have h2 : Measurable fun h => (e h).v ((e h).A (tim k (q j) h)) := he.v.comp (measurable_id.prodMk h1)
    exact Int.measurable_floor.comp ((((hm j).snd.fst.sub h2).div_const _).add_const _)
  · filter_upwards [hGP] with h hh using hF h hh
  · filter_upwards [hGP] with h hh j hj
    have M := (O h hh).at_mark (hF h hh) j hj
    obtain ⟨n, hn⟩ := M.turn
    have h1 : tim k (q j) h = tm k q j h := (O h hh).tim_eq (q j)
    have h2 : ⌊((m j h).2.1 - (e h).v ((e h).A (tim k (q j) h))) / fullTurn + 1 / 2⌋ = n := by
      rw [h1]
      show ⌊((m j h).2.1 - (e h).v ((e h).A ((ctr k h).through (q j)))) / fullTurn + 1 / 2⌋ = n
      have hp : fullTurn ≠ 0 := by unfold fullTurn; positivity
      rw [hn, mul_div_cancel_right₀ _ hp, Int.floor_eq_iff]
      constructor <;> linarith
    refine ⟨(m j h).1, M.pnt.1, M.pnt.2.1, ?_⟩
    rw [← M.pnt.2.2]
    rw [h2, ← hn]
    show (e h).v ((e h).A ((ctr k h).through (q j))) + _ = _
    ring

end IGBlueprint.Lib.N34_5FinMes
