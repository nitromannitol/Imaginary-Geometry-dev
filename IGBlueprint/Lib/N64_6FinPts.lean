import IGBlueprint.Lib.N64_6FinDefs
import IGBlueprint.Lib.N60_4FinAsm
import IGBlueprint.Lib.N60_4FinSuf
import IGBlueprint.Lib.N63_6FinWin
import IGBlueprint.Lib.N57_2FinTai
import IGBlueprint.Lib.N57_2FinGen

/-!
# Node 64.6: the points of the upper arms and of the old sides

`Pts d m r`: the matching bank goes to the foot at its time `m`; the upper arms are its part up to `m` and the whole other bank; they meet the old path only in
their last points; the retained arc is the matching old side from its time `r`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N64_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (Seen exists_seen pre_of_ordered trace_closed walk_closed rim_trace run_mem mem0 mem1 first_run)
open IGBlueprint.Lib.N63_6Fin (cont_toRight toRight_half toRight_cl)
open IGBlueprint.Lib.N60_4Fin (join_split join_suffix part_start part_finish part_tr part_all)
open IGBlueprint.Lib.N62_7Fin (exists_clocked)

local notation "I" => unitInterval

variable {d : Fusion} {s : Side}

/-- The bank of the side `s` of the fusion. -/
abbrev Mb (d : Fusion) : Curve := intrinsic d (Fusion.side d)
/-- The other bank. -/
abbrev Nb (d : Fusion) : Curve := intrinsic d (Fusion.side d).opp

structure Pts (d : Fusion) (m r : ℝ) : Prop where
  hm : m ∈ Ioo (0 : ℝ) 1
  hr : r ∈ Ioo (0 : ℝ) 1
  arm : newPart d .right = ((Mb d).part 0 m).map (inclusion d)
  opp : newPart d .left = (Nb d).map (inclusion d)
  foot : q d = inclusion d ((Mb d).run m)
  armOff : ∀ t ∈ Icc 0 m, inclusion d ((Mb d).run t) ∈ (old d).trace → t = m
  oppOff : ∀ t ∈ Icc (0 : ℝ) 1, inclusion d ((Nb d).run t) ∈ (old d).trace → t = 1
  ret : (oldBanks d (Fusion.side d)).part r 1 = retained d
  retRun : (oldBanks d (Fusion.side d)).run r = q d

/-! ### The boundary parameter -/

theorem lapAt_cont : Continuous lapAt :=
  N17_2Rev.continuous_exchange.comp ((OnePoint.continuous_coe.comp Complex.continuous_ofReal).comp (by fun_prop))

theorem lapAt_zero : lapAt 0 = pole := by
  show exchange (pt ((fullTurn * 0 : ℝ) : ℂ)) = pole
  rw [mul_zero, Complex.ofReal_zero]; exact N17_2Ends.exchange_pt_zero

theorem lapAt_ne {w : ℝ} (hw : w ≠ 0) : lapAt w = realPt (-(fullTurn * w)⁻¹) := by
  have h : fullTurn * w ≠ 0 := mul_ne_zero (by unfold fullTurn; positivity) hw
  exact N47_2Fin.exch_real h

theorem lapOf_lapAt (w : ℝ) : lapOf (lapAt w) = w := by
  by_cases hw : w = 0
  · rw [hw, lapAt_zero]
    show coverLap (value pole).re = 0
    show coverLap (0 : ℂ).re = 0
    simp [coverLap]
  · rw [lapAt_ne hw]
    show coverLap (((-(fullTurn * w)⁻¹ : ℝ) : ℂ)).re = w
    rw [Complex.ofReal_re]
    have h : fullTurn ≠ 0 := by unfold fullTurn; positivity
    unfold coverLap; field_simp

theorem lapAt_front (w : ℝ) : lapAt w ∈ frontier half := by
  by_cases hw : w = 0
  · rw [hw, lapAt_zero]; exact N17_2Far.pole_mem_frontier
  · rw [lapAt_ne hw]; exact N47_2Fin.realPt_front _

theorem front_cl {x : Sph} (h : x ∈ frontier half) : x ∈ closure half := frontier_subset_closure h

theorem lapArc_trace (a b : ℝ) : (lapArc a b).trace = lapAt '' uIcc a b ∧ (lapArc a b).start = lapAt a ∧ (lapArc a b).finish = lapAt b := by
  have hc : ContinuousOn (fun t : ℝ => lapAt (a+(b-a)*t)) (Icc 0 1) := (lapAt_cont.comp (by fun_prop)).continuousOn
  obtain ⟨κ, hκ⟩ := exists_clocked hc
  refine ⟨?_, hκ.start.trans (by simp), hκ.finish.trans (by simp)⟩
  have h : (lapArc a b).trace = (fun t : ℝ => lapAt (a+(b-a)*t)) '' Icc 0 1 := hκ.trace
  rw [h, show (fun t : ℝ => lapAt (a+(b-a)*t)) = lapAt ∘ fun t => a+(b-a)*t from rfl, image_comp]
  congr 1
  have := segment_eq_image' ℝ a b
  rw [segment_eq_uIcc] at this
  rw [this]
  exact image_congr fun t _ => by simp [mul_comm]

/-! ### The inclusion -/

section
variable (h : Base d)
include h

theorem Base.emb : embeds d (inclusion d) := h.glue.2.1

theorem Base.incl_cont : ContinuousOn (inclusion d) (closure half) := h.emb.2.2.2.1
theorem Base.incl_inj : InjOn (inclusion d) (closure half) := h.emb.2.2.2.2.1

theorem Base.up_cont : ContinuousOn (up d) (closure half) :=
  h.incl_cont.comp (cont_toRight _).continuousOn fun _ hx => toRight_cl _ hx

theorem Base.up_inj : InjOn (up d) (closure half) := fun x hx y hy e => by
  have h1 := h.incl_inj (toRight_cl _ hx) (toRight_cl _ hy) e
  rw [← N1_1.toRight_invol (Fusion.side d) x, h1, N1_1.toRight_invol]

theorem Base.bank_cl (s : Side) : (intrinsic d s).trace ⊆ closure half := (walk_closed s).trans h.inn.2.2.1

theorem Base.walk (s : Side) : (intrinsic d s).Simple ∧ (intrinsic d s).start = pt 0 ∧ (intrinsic d s).finish = pole := by
  obtain ⟨h1, h2, h3⟩ := h.inn.1.1 s
  exact ⟨h1, h2.trans h.finish, h3.trans h.start⟩

theorem Base.oldShape : oldShape d (oldBanks d) := h.glue.2.2.1.1
theorem Base.oldWalk (s : Side) : (oldBanks d s).Simple ∧ (oldBanks d s).start = rPlus d ∧ (oldBanks d s).finish = pole :=
  ⟨(h.oldShape.2.1.1.1 s).1, h.oldShape.2.2.1 s⟩

theorem Base.old_sub (s : Side) : (oldBanks d s).trace ⊆ (old d).trace := (h.oldShape.2.1.1.2.2.2.2.2.2.1 s).1

theorem Base.old_closed : (old d).trace ⊆ (oldBanks d).closed := trace_closed (pre_of_ordered h.oldShape.2.1.1)

end

/-- An arm seen before the reflection. -/
theorem arm_part (d : Fusion) (e : Side) : ∃ ρ, Seen (intrinsic d (orient (Fusion.side d) e)) (rootedArm d e) (Fusion.side d).toRight ρ :=
  exists_seen (cont_toRight _).continuousOn fun x _ y _ e' => by
    rw [← N1_1.toRight_invol (Fusion.side d) x, e', N1_1.toRight_invol]

theorem orient_right (s : Side) : orient s .right = s := by cases s <;> rfl
theorem orient_left (s : Side) : orient s .left = s.opp := by cases s <;> rfl

theorem suffix_all {A B : Curve} (h : A.finish = B.start) {t : ℝ} (ht : t ∈ I) : ((A.part t 1).join B).suffixOf (A.join B) := by
  have := join_suffix h ht.1 ht.2
  rwa [part_all] at this

theorem join_start (a b : Curve) (h : a.finish = b.start) : (a.join b).start = a.start := by
  obtain ⟨κ, hκ⟩ := exists_clocked (N1_1J.continuous_joinF h).continuousOn
  refine hκ.start.trans ?_
  show (if (0:ℝ) ≤ 1/2 then a.run (2*0) else _) = a.run 0
  rw [ite_eq_left (by norm_num), mul_zero]

theorem map_part_up (h : Base d) {c : Curve} (hc : c.trace ⊆ closure half) :
    (c.map (Fusion.side d).toRight).map (up d) = c.map (inclusion d) := by
  rw [N60_4Fin.map_comp (cont_toRight _).continuousOn (h.up_cont.mono (by
    rintro _ ⟨x, hx, rfl⟩; exact toRight_cl _ (hc hx)))]
  refine N60_4Fin.map_congr fun x _ => ?_
  show inclusion d ((Fusion.side d).toRight ((Fusion.side d).toRight x)) = _
  rw [N1_1.toRight_invol]

/-- **The places of the arms.** -/
theorem exists_pts (h : Base d) : ∃ m r, Pts d m r := by
  obtain ⟨hrec, hemb, hlap, -, hlp, -, -, -, -, hmeet, -, -⟩ := h.glue
  obtain ⟨q1, q2, q3, -, -, -, -, q8, -⟩ := hrec
  obtain ⟨ρ, hρ⟩ := arm_part d .right
  obtain ⟨ρ', hρ'⟩ := arm_part d .left
  rw [orient_right] at hρ
  rw [orient_left] at hρ'
  obtain ⟨m, hm, hmρ⟩ := hρ.surj (Ioo_subset_Icc_self q1.1)
  have hm0 : 0 < m := (hm.1).lt_of_ne fun e => by
    rw [← e, hρ.zero] at hmρ; exact lt_irrefl _ (hmρ.symm ▸ q1.1.1)
  have hm1 : m < 1 := (hm.2).lt_of_ne fun e => by
    rw [e, hρ.one] at hmρ; exact lt_irrefl _ (hmρ.symm ▸ q1.1.2)
  have hfoot : foot d = (Fusion.side d).toRight ((Mb d).run m) := by
    show (rootedArm d .right).run (matchTime d) = _
    rw [← hmρ]; exact hρ.run m hm
  have hq : q d = inclusion d ((Mb d).run m) := by
    show inclusion d ((Fusion.side d).toRight (foot d)) = _
    rw [hfoot, N1_1.toRight_invol]
  have hMc := h.bank_cl (Fusion.side d)
  have hNc := h.bank_cl (Fusion.side d).opp
  have hsub : ((Mb d).part 0 m).trace ⊆ (Mb d).trace := by rw [part_tr _ le_rfl hm.1 hm.2]; exact image_mono (Icc_subset_Icc_right hm.2)
  have harm : newPart d .right = ((Mb d).part 0 m).map (inclusion d) := by
    show ((rootedArm d .right).part 0 (matchTime d)).map (up d) = _
    have e := hρ.part mem0 hm hm.1
    rw [hρ.zero, hmρ] at e
    rw [e]
    exact map_part_up h (hsub.trans hMc)
  have hopp : newPart d .left = (Nb d).map (inclusion d) := by
    show ((rootedArm d .left).part 0 1).map (up d) = _
    rw [part_all]
    show ((intrinsic d (orient (Fusion.side d) .left)).map _).map (up d) = _
    rw [orient_left]
    exact map_part_up h hNc
  have hw : lapOf (foot d) ∈ Ioo (-1 : ℝ) 0 := q2
  have hlapq : lapAt (lapOf (foot d)) = foot d := by
    have h3 : lapOf (foot d) ≠ 0 := hw.2.ne
    have h4 : foot d ≠ pole := fun e => h3 (by rw [e, ← lapAt_zero, lapOf_lapAt])
    obtain ⟨x, hx⟩ := N57_2Fin.front_half q1.2 h4
    have hx : foot d = realPt x := hx
    rw [hx] at h3 ⊢
    rw [lapAt_ne h3]
    show realPt (-(fullTurn * coverLap ((x:ℝ):ℂ).re)⁻¹) = realPt x
    rw [Complex.ofReal_re]
    have h : fullTurn ≠ 0 := by unfold fullTurn; positivity
    congr 1; unfold coverLap; field_simp
  have hbt : (back d).trace = up d '' (lapAt '' Icc (lapOf (foot d)) 0) := by
    have h1 := lapArc_trace (lapOf (foot d)) 0
    rw [uIcc_of_le hw.2.le] at h1
    show ((lapArc _ 0).map (up d)).trace = _
    rw [(N7_4Fin.map_facts' (h.up_cont.mono ?_)).2.2, h1.1]
    rw [h1.1]; rintro _ ⟨x, -, rfl⟩; exact front_cl (lapAt_front x)
  have hback : ∀ x ∈ closure half, inclusion d x ∈ (back d).trace → (Fusion.side d).toRight x ∈ lapAt '' Icc (lapOf (foot d)) 0 := fun x hx hx' => by
    rw [hbt] at hx'
    obtain ⟨_, ⟨w, hw', rfl⟩, e⟩ := hx'
    have := h.incl_inj (toRight_cl _ (front_cl (lapAt_front w))) hx e
    exact ⟨w, hw', by rw [← this, N1_1.toRight_invol]⟩
  have hin : ∀ {x : Sph}, inclusion d x ∈ (changed d).closed → inclusion d x ∈ (old d).trace → inclusion d x ∈ (back d).trace := fun h1 h2 => by
    rw [← hmeet]; exact ⟨h1, h.old_closed h2⟩
  have hchR : (newPart d .right).trace ⊆ (changed d).closed := by
    refine Subset.trans ?_ (walk_closed (Z := changed d) (Fusion.side d))
    show _ ⊆ (let e := orient (Fusion.side d) (Fusion.side d); if e = .left then newPart d e else (newPart d e).join (back d)).trace
    have e1 : orient (Fusion.side d) (Fusion.side d) = .right := by cases Fusion.side d <;> rfl
    have e2 : (newPart d .right).finish = (back d).start := by
      show _ = ((lapArc (lapOf (foot d)) 0).map (up d)).run 0
      have h1 := lapArc_trace (lapOf (foot d)) 0
      rw [(N7_4Fin.map_facts' (h.up_cont.mono ?_)).1, show (lapArc (lapOf (foot d)) 0).run 0 = _ from h1.2.1, harm]
      · show (((Mb d).part 0 m).map (inclusion d)).run 1 = _
        rw [(N7_4Fin.map_facts' (h.incl_cont.mono (hsub.trans hMc))).2.1, show ((Mb d).part 0 m).run 1 = _ from part_finish _ _ _, ← hq]
        show up d (foot d) = _
        rw [hlapq]
      · rw [h1.1]; rintro _ ⟨x, -, rfl⟩; exact front_cl (lapAt_front x)
    dsimp only
    rw [e1, ite_eq_right (by decide), N7_3Fin.trace_join e2]
    exact subset_union_left
  have hchO : (newPart d .left).trace ⊆ (changed d).closed := by
    refine Subset.trans ?_ (walk_closed (Z := changed d) (Fusion.side d).opp)
    show _ ⊆ (let e := orient (Fusion.side d) (Fusion.side d).opp; if e = .left then newPart d e else (newPart d e).join (back d)).trace
    have e1 : orient (Fusion.side d) (Fusion.side d).opp = .left := by cases Fusion.side d <;> rfl
    dsimp only
    rw [e1, ite_eq_left rfl]
  have hz : ∀ {x : Sph}, x ∈ closure half → inclusion d x ∈ (back d).trace → ∃ w ∈ Icc (lapOf (foot d)) 0, (Fusion.side d).toRight x = lapAt w :=
    fun h1 h2 => by obtain ⟨w, hw, e⟩ := hback _ h1 h2; exact ⟨w, hw, e.symm⟩
  have hAtr : (newPart d .right).trace = inclusion d '' ((Mb d).run '' Icc 0 m) := by
    rw [harm, (N7_4Fin.map_facts' (h.incl_cont.mono (hsub.trans hMc))).2.2, part_tr _ le_rfl hm.1 hm.2]
  have hOtr : (newPart d .left).trace = inclusion d '' (Nb d).trace := by
    rw [hopp, (N7_4Fin.map_facts' (h.incl_cont.mono hNc)).2.2]
  have harmOff : ∀ t ∈ Icc 0 m, inclusion d ((Mb d).run t) ∈ (old d).trace → t = m := fun t ht ho => by
    have htI : t ∈ I := ⟨ht.1, ht.2.trans hm.2⟩
    have h1 := hin (hchR (hAtr ▸ mem_image_of_mem _ (mem_image_of_mem _ ht))) ho
    obtain ⟨w, hw', e⟩ := hz (hMc (run_mem _ htI)) h1
    refine le_antisymm ht.2 ?_
    have h2 : matchTime d ≤ ρ t := N4_1.firstTime_le (hρ.mem htI) (by
      rw [hρ.run t htI, e]; exact ⟨w, ⟨hw.1.le.trans hw'.1, hw'.2⟩, rfl⟩)
    rw [← hmρ] at h2
    exact (hρ.mono.le_iff_le hm htI).1 h2
  have hoppOff : ∀ t ∈ Icc (0 : ℝ) 1, inclusion d ((Nb d).run t) ∈ (old d).trace → t = 1 := fun t ht ho => by
    have h1 := hin (hchO (hOtr ▸ mem_image_of_mem _ (run_mem _ ht))) ho
    obtain ⟨w, hw', e⟩ := hz (hNc (run_mem _ ht)) h1
    obtain ⟨n1, n2, n3⟩ := h.walk (Fusion.side d).opp
    by_contra hne
    have ht1 : t < 1 := lt_of_le_of_ne ht.2 hne
    have hrun : (rootedArm d .left).run (ρ' t) = lapAt w := by rw [hρ'.run t ht, e]
    have ht0 : 0 < t := ht.1.lt_of_ne fun e0 => by
      rw [← e0, show (Nb d).run 0 = pt 0 from n2] at e
      have e3 : pt 0 = (Fusion.side d).toRight (lapAt w) := by rw [← e, N1_1.toRight_invol]
      by_cases hw0 : w = 0
      · rw [hw0, lapAt_zero, N1_3.toRight_pole] at e3; exact OnePoint.coe_ne_infty _ e3
      · rw [lapAt_ne hw0] at e3
        have h5 : -(fullTurn * w)⁻¹ ≠ 0 := neg_ne_zero.2 (inv_ne_zero (mul_ne_zero (by unfold fullTurn; positivity) hw0))
        cases hs : Fusion.side d with
        | right => rw [hs] at e3; exact h5 (by have := OnePoint.coe_injective e3; exact_mod_cast this.symm)
        | left =>
          rw [hs] at e3
          have e4 := OnePoint.coe_injective (e3.trans (N1_1.mirror_pt _))
          exact h5 (by simpa using e4)
    have hmem : ρ' t ∈ lapContacts (rootedArm d .left) := by
      refine ⟨⟨by rw [← hρ'.zero]; exact hρ'.mono mem0 ht ht0, by rw [← hρ'.one]; exact hρ'.mono ht mem1 ht1⟩, ?_⟩
      rw [hrun]; exact lapAt_front w
    have h3 := ((q8 .left).2 (ρ' t) ⟨hmem, (hmem.1).2⟩).1
    have h4 : number (rootedArm d .left) (ρ' t) = w := by show lapOf ((rootedArm d .left).run _) = w; rw [hrun, lapOf_lapAt]
    rw [h4] at h3
    exact absurd hw'.2 (not_le.2 h3)
  obtain ⟨W1, W2, W3⟩ := h.oldWalk (Fusion.side d)
  obtain ⟨-, -, l3, l4, l5, l6, -, l8, l9, -⟩ := hlap
  have haT : (ahead d).start = q d ∧ (back d).rev.finish = q d := by
    have e1 : ∀ b : ℝ, ((lapArc (lapOf (foot d)) b).map (up d)).start = q d := fun b => by
      have h1 := lapArc_trace (lapOf (foot d)) b
      refine (N7_4Fin.map_facts' (h.up_cont.mono ?_)).1.trans ?_
      · rw [h1.1]; rintro _ ⟨x, -, rfl⟩; exact front_cl (lapAt_front x)
      · rw [show (lapArc (lapOf (foot d)) b).run 0 = _ from h1.2.1, hlapq]; rfl
    exact ⟨e1 _, (part_finish _ _ _).trans (e1 0)⟩
  obtain ⟨θ, hθ, j1, j2⟩ := join_split (haT.2.trans haT.1.symm)
  rw [← hlp] at j1 j2
  obtain ⟨r, hr, hrr⟩ := suffix_all (l4.trans l5.symm) hθ
  rw [← l8, j2] at hrr
  have hrr' : (oldBanks d (Fusion.side d)).part r 1 = retained d := hrr
  have hqr : (oldBanks d (Fusion.side d)).run r = q d := by
    rw [← part_start _ r 1, hrr']
    refine (join_start _ _ ?_).trans haT.1
    rw [← j2, part_finish]; exact l4.trans l5.symm
  have hqp : q d ≠ rPlus d := fun e => by
    have h1 : inclusion d ((Mb d).run m) = inclusion d pole := by rw [← hq, e]; exact h.emb.2.1.symm
    have h2 := h.incl_inj (hMc (run_mem _ hm)) N17_2Chart.pole_mem h1
    obtain ⟨n1, -, n3⟩ := h.walk (Fusion.side d)
    exact hm1.ne (n1 hm mem1 (h2.trans n3.symm))
  have hqe : q d ≠ pole := fun e => h.foot (by
    rw [e]; exact (h.oldWalk (Fusion.side d).opp).2.2 ▸ run_mem _ mem1)
  refine ⟨m, r, ⟨hm0, hm1⟩, ⟨hr.1.lt_of_ne fun e => ?_, hr.2.lt_of_ne fun e => ?_⟩, harm, hopp, hq, harmOff, hoppOff, hrr', hqr⟩
  · rw [← e] at hqr; exact hqp (hqr.symm.trans W2)
  · rw [e] at hqr; exact hqe (hqr.symm.trans W3)

end IGBlueprint.Lib.N64_6Fin
