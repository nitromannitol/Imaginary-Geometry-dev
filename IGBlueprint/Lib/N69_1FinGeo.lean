import IGBlueprint.Lib.N69_1FinGap
import IGBlueprint.Lib.N57_2FinOcc

/-!
# Node 69.1: facts on the lift near its ends and before a common interior contact

`near_time`: a point visited once is visited only near this time by near points; `after_contact`; `Site.late_half`: after a common interior contact the lift
meets the banks only inside the half-plane; `Site.fresh_off`: before the end of a gap (seen from the target) the new path avoids the image of the gap;
`Site.small`: there are contacts arbitrarily near the target.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N69_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N60_4Fin (Bk ft ft_mem ft_inj run_cont)
open IGBlueprint.Lib.N47_2Fin (run_mem first_run disk_ne contact_on)

local notation "I" => unitInterval

theorem near_time {X : Curve} {p : Sph} {s : ℝ} (h : ∀ t ∈ I, X.run t = p → t = s) {ε : ℝ} (hε : 0 < ε) :
    ∃ U ∈ 𝓝 p, ∀ t ∈ I, X.run t ∈ U → |t - s| < ε := by
  have hK : IsCompact (I ∩ {t : ℝ | ε ≤ |t - s|}) := isCompact_Icc.inter_right (isClosed_le continuous_const (by fun_prop))
  have hc := (hK.image (run_cont X)).isClosed
  refine ⟨_, hc.isOpen_compl.mem_nhds fun ⟨t, ht, e⟩ => ?_, fun t ht hU => not_le.1 fun h1 => hU ⟨t, ⟨ht, h1⟩, rfl⟩⟩
  have h2 : ε ≤ |t - s| := ht.2
  rw [h t ht.1 e, sub_self, abs_zero] at h2
  exact absurd h2 (not_le.2 hε)

section Pair

variable {Z : BankPair} {X : Curve} {C : Chamber} {x z : Sph} {t r : ℝ}

theorem after_contact (h : Z.ordered X) (hx : x ∈ Z.contacts) : (X.after (X.through {x})).trace = X.run '' Icc (ft X x) 1 := by
  have hxt := (ord_bk h).sub hx.1
  have h1 : ∃ d, ∃ t ∈ I, X.part 0 t = X.through {x} ∧ X.part t 1 = d := ⟨_, ft X x, ft_mem X x, rfl, rfl⟩
  obtain ⟨t, ht, e, h2⟩ := Classical.epsilon_spec h1
  have h3 := congrArg Curve.finish e
  have h3' : (X.part 0 t).finish = (X.part 0 (ft X x)).finish := h3
  rw [N60_4Fin.part_finish, N60_4Fin.part_finish, first_run hxt] at h3'
  have h4 := ord_once h hx ht h3'
  show (Classical.epsilon fun d => ∃ t ∈ I, X.part 0 t = X.through {x} ∧ X.part t 1 = d).trace = _
  rw [← h2, h4]
  exact N60_4Fin.part_tr X (ft_mem X x).1 (ft_mem X x).2 le_rfl

/-- After the time of a contact there are only points with a later first time. -/
theorem late_ft (h : Z.ordered X) (hx : x ∈ Z.contacts) (hr : r ∈ I) (hxr : ft X x ≤ r) : ft X x ≤ ft X (X.run r) := by
  by_cases hn : X.run r ∈ Z.contacts
  · rw [← ord_once h hn hr rfl]; exact hxr
  · obtain ⟨C, hC, h1⟩ := ord_gap h hr hn
    have h2 := h1 r hr rfl
    have h3 := h1 _ (ft_mem X _) (first_run (run_mem X hr))
    have h4 : ft X x ≤ ft X C.enter := not_lt.1 fun h5 => by
      have := (ord_bk h).free hC hx h5
      linarith [h2.2]
    exact h4.trans h3.1.le

/-- Points of a bank before a common interior contact, except the start, are inside. -/
theorem bank_half (h : Z.encloses X) (hx : x ∈ commonInterior Z) {s : Side} (hz : z ∈ (Z s).trace) (hzx : ft X x ≤ ft X z) (h0 : z ≠ (Z s).start) :
    z ∈ half := by
  by_cases hE : z = x
  · rw [hE]; exact hx.1.2
  have hb := ord_bk h.1
  have hS := hb.simple s
  have hxs := (hx.2 s).1
  have hp : (Z s).precedes z x := (hb.prec hz hxs).2 hzx
  have hzf := (N17_2Step.firstTime_spec hz)
  have hxf := (N17_2Step.firstTime_spec hxs)
  have h1 : 0 < (Z s).firstTime {z} := hzf.1.1.lt_of_ne fun e => h0 (by rw [← hzf.2, ← e]; rfl)
  have h2 : (Z s).firstTime {z} < (Z s).firstTime {x} := hp.2.2.lt_of_ne fun e => hE (by rw [← hzf.2, e, hxf.2])
  have h3 : z ∈ ((Z s).through {x}).openTrace := by
    unfold Curve.through
    rw [N15_1.openTrace_part' hS le_rfl (h1.trans h2) hxf.1.2]
    exact ⟨_, ⟨h1, h2⟩, hzf.2⟩
  have h4 := disjoint_left.1 (hx.2 s).2 h3
  have h5 : z ∈ closure half := h.2.2.1 (Or.inr (by cases s; exacts [Or.inl hz, Or.inr hz]))
  by_contra h6
  exact h4 (by rw [N1_1.isOpen_half.frontier_eq]; exact ⟨h5, h6⟩)

/-- After a common interior contact the lift is inside, except the target. -/
theorem late_half (h : Z.encloses X) (hcl : X.trace ⊆ Z.closed) (hx : x ∈ commonInterior Z) (hr : r ∈ I) (hxr : ft X x ≤ r) (h0 : X.run r ≠ X.finish) :
    X.run r ∈ half := by
  rcases hcl (run_mem X hr) with h1 | h1
  · obtain ⟨C, hC, h2⟩ := mem_iUnion₂.1 h1; exact h.2.2.2 C hC h2
  · obtain ⟨s, h2⟩ := N57_2Fin.of_rim h1
    exact bank_half h hx h2 (late_ft h.1 hx.1.1 hr hxr) (by rw [(h.1.1 s).2.1]; exact h0)

/-- From the exit of a gap on, the lift does not visit the gap. -/
theorem off_gap (h : Z.ordered X) (hC : C ∈ Z.disks) (hr : r ∈ I) (hlr : ft X C.leave ≤ r) : X.run r ∉ C.U := fun hU => by
  have hrim : Disjoint C.U Z.rim := by
    have h1 : C.U ⊆ interior Z.closed := interior_maximal (fun w hw => Or.inl (mem_iUnion₂.2 ⟨C, hC, hw⟩)) (N57_2Fin.disk_open hC)
    rw [← h.2.2.2.2.2.2.2.2.2.2.2.2]; exact disjoint_left.2 fun w hw hw' => hw'.2 (h1 hw)
  have hn : X.run r ∉ Z.contacts := fun h1 => disjoint_left.1 hrim hU (Or.inl h1.1)
  obtain ⟨B, ⟨hB, hB1, hB2⟩, -⟩ := h.2.2.2.2.2.2.2.2.2.1 _ ⟨run_mem X hr, hn⟩
  have hE : C = B := by
    by_contra hne
    obtain ⟨w, w1, w2⟩ := mem_closure_iff.1 hB1 _ (N57_2Fin.disk_open hC) hU
    exact disjoint_left.1 (h.2.2.2.2.1 C hC B hB hne) w1 w2
  subst hE
  have h3 : r ≤ ft X C.leave := (hB2 ⟨hr, rfl⟩).2
  have h4 : X.run r = C.leave := by rw [le_antisymm h3 hlr]; exact first_run ((ord_bk h).sub hC.2.1.1)
  exact hn (h4 ▸ hC.2.1)

end Pair

namespace Site

variable {D : HitBook} {K : ℝ} {w : Word} {u : ℂ} {Q : HField → Prop} {g : HField} {d : Chamber → RoundCell} (H : Site D K w u Q g d)
  {C : Chamber} {p : HitProgram} {x : Sph} {a : Chamber → HitProgram}
include H

/-- The path with the assignment `a`. -/
abbrev pth (_ : Site D K w u Q g d) (a : Chamber → HitProgram) : ℝ → Sph :=
  om (back (fullLift K w u g)) (Gaps (geometricBanks K w u g)) (gLo (fullLift K w u g)) (gHi (fullLift K w u g)) (gam D K u g d) a

theorem finish0 : (fullLift K w u g).finish = pt 0 := H.shape.2.1

theorem pth_zero : H.pth a 0 = pt 0 := by
  show om _ _ _ _ _ _ _ = _
  rw [om_free H.free0]; unfold back; rw [sub_zero]; exact H.finish0

theorem pth_contact {z : Sph} (hz : z ∈ (geometricBanks K w u g).contacts) : H.pth a (1 - ft (fullLift K w u g) z) = z := by
  show om _ _ _ _ _ _ _ = _
  rw [om_free (free_contact H.ord hz)]; exact back_ft ((ord_bk H.ord).sub hz.1)

/-- **Before the start of a gap the path avoids its image in the disk.** -/
theorem fresh_off (ha : ∀ C ∈ Gaps (geometricBanks K w u g), a C ∈ Pool) (hC : C ∈ Gaps (geometricBanks K w u g)) {t : ℝ}
    (ht : t ∈ Icc 0 (gLo (fullLift K w u g) C)) : coverDisk u (H.pth a t) ∉ (coverDisk u ∘ (d C).f) '' half := by
  have hD := gaps_disk hC
  obtain ⟨r, hr, e⟩ := H.on_lift ha H.free0 (H.spl.free_l hC) ht
  have hr1 : ft (fullLift K w u g) C.leave ≤ r := by have := hr.1; unfold gLo at this; linarith
  have hrI : r ∈ I := ⟨(ft_mem _ _).1.trans hr1, by linarith [hr.2]⟩
  have hU := off_gap H.ord hD hrI hr1
  have hU' : (d C).f '' half = C.U := (H.strip hC).1.1.1.2.2.1.image_eq
  rw [image_comp, hU']
  show coverDisk u (om _ _ _ _ _ _ _) ∉ _
  rw [← e]
  rintro ⟨y, hy, he⟩
  obtain ⟨-, -, h3, h4, -⟩ := H.shape.2.2.2.2
  have hyo : y ∈ (geometricBanks K w u g).occupied := mem_iUnion₂.2 ⟨C, hD, hy⟩
  rcases H.lift_closed (run_mem _ hrI) with h1 | h1
  · exact hU (h3 hyo h1 he ▸ hy)
  · obtain ⟨z, -, hz⟩ := h4 C hD
    have h5 : coverDisk u y ∈ coverDisk u '' C.U := mem_image_of_mem _ hy
    rw [hz] at h5
    exact (connectedComponentIn_subset _ _ h5).2 ⟨_, h1, he.symm⟩

/-- **There are contacts arbitrarily near the target.** -/
theorem small {δ : ℝ} (hδ : 0 < δ) : ∃ z ∈ (geometricBanks K w u g).contacts, 0 < 1 - ft (fullLift K w u g) z ∧ 1 - ft (fullLift K w u g) z < δ := by
  have hb := ord_bk H.ord
  have h1 : ∀ t ∈ I, (fullLift K w u g).run t = pt 0 → t = 1 := fun t ht e => by
    have : t ∈ (fullLift K w u g).times (pt 0) := ⟨ht, e⟩
    rwa [H.shape.2.2.1] at this
  obtain ⟨U, hU, h2⟩ := near_time h1 hδ
  have h0 : (geometricBanks K w u g .left).run 0 = pt 0 := (H.ord.1 .left).2.1.trans H.finish0
  have h3 : ∀ᶠ t in 𝓝 (0 : ℝ), (geometricBanks K w u g .left).run t ∈ U := (run_cont _).continuousAt (by rw [h0]; exact hU)
  obtain ⟨η, hη, h4⟩ := Metric.eventually_nhds_iff.1 h3
  obtain ⟨z, ⟨v, hv, rfl⟩, hz⟩ := H.shape.2.2.2.2.2.2.2.2.2.2 (min (η / 2) (1 / 2)) ⟨by positivity, (min_le_right _ _).trans_lt (by norm_num)⟩
  have hv1 : v < η / 2 := hv.2.trans_le (min_le_left _ _)
  have hv2 : v < 1 / 2 := hv.2.trans_le (min_le_right _ _)
  have h5 := h4 (y := v) (by rw [Real.dist_eq, sub_zero, abs_of_pos hv.1]; linarith)
  have hzt := hb.sub hz.1
  have h6 := h2 _ (ft_mem _ _) (by rw [first_run hzt]; exact h5)
  have h7 : ft (fullLift K w u g) ((geometricBanks K w u g .left).run v) < 1 := (ft_mem _ _).2.lt_of_ne fun e => by
    have h8 := first_run hzt
    rw [show (fullLift K w u g).firstTime {(geometricBanks K w u g .left).run v} = 1 from e] at h8
    have h9 : (geometricBanks K w u g .left).run v = (geometricBanks K w u g .left).run 0 := by rw [h0, ← h8]; exact H.finish0
    exact hv.1.ne' (hb.simple .left ⟨hv.1.le, by linarith⟩ ⟨le_rfl, zero_le_one⟩ h9)
  refine ⟨_, hz, by linarith, ?_⟩
  rw [abs_sub_comm] at h6
  exact (le_abs_self _).trans_lt h6

end Site

end IGBlueprint.Lib.N69_1Fin
