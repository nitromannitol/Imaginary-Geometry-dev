import IGBlueprint.Lib.N69_1FinRea

/-!
# Node 69.1 from its steps

`Site.all`: the statement at one field. `statement_of`: 69.1 from 66.3, 42.2 and the steps `GapStep`, `CellStep`, `GermStep`, `OpenStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N69_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N60_4Fin (Bk ft ft_mem ft_inj run_cont)
open IGBlueprint.Lib.N47_2Fin (run_mem first_run disk_ne contact_on)

local notation "I" => unitInterval

theorem rat_three : (3 : ℝ) ∈ rationalAngles :=
  ⟨⟨by linarith [Real.pi_lt_four], by linarith [Real.pi_gt_three]⟩, 3, by norm_num⟩

theorem held_dict (D : HitBook) : held 3 ∈ HitProgram.dictionary D :=
  ⟨⟨by simp [held, HitProgram.letters], fun θ' h' => by
    simp only [held, HitProgram.letters, List.map_nil, Option.toList_some, List.nil_append, List.mem_singleton] at h'
    exact h' ▸ rat_three⟩, rfl, fun _ _ h => by cases h⟩

namespace Site

variable {D : HitBook} {K : ℝ} {w : Word} {u : ℂ} {Q : HField → Prop} {g : HField} {d : Chamber → RoundCell} (H : Site D K w u Q g d)
  {C : Chamber} {p : HitProgram} {x : Sph} {a : Chamber → HitProgram}
include H

/-- A program whose first test is inside the image of a gap is still whole when it comes to this gap. -/
theorem fresh_eq (hs : H.Sol p a) (hC : C ∈ Gaps (geometricBanks K w u g)) (hp : p ∈ Fresh D (coverDisk u ∘ (d C).f)) : a C = p := by
  rw [hs.eqn C hC]
  rcases hp.2 with h | ⟨i, l, h, h1⟩
  · rw [h]; rfl
  · rw [h, pendF_no (G := coverDisk u ∘ H.pth a) fun t ht h2 => H.fresh_off hs.pool hC ht (h1 h2), ← h]

/-- **The paths of all programs before a common interior contact fill the lift after it.** -/
theorem dense (W : HitProgram → Curve) (hW : ∀ p ∈ HitProgram.dictionary D, ∃ a, H.Sol p a ∧ W p = Curve.ofFun (H.pth a))
    (hx : x ∈ commonInterior (geometricBanks K w u g)) :
    closure (⋃ p ∈ HitProgram.dictionary D, ((W p).through {x}).trace) = (fullLift K w u g).run '' Icc (ft (fullLift K w u g) x) 1 := by
  have hT := H.time_pos hx
  have hb := ord_bk H.ord
  have htr : ∀ p ∈ HitProgram.dictionary D, ∃ a, H.Sol p a ∧ ((W p).through {x}).trace = H.pth a '' Icc 0 (1 - ft (fullLift K w u g) x) := fun p hp => by
    obtain ⟨a, hs, e⟩ := hW p hp
    exact ⟨a, hs, by rw [e, H.through_x hs.pool hx, arcF_trace hT.le (H.pth_cont hs.pool).continuousOn]⟩
  refine Subset.antisymm (closure_minimal (iUnion₂_subset fun p hp => ?_) (isCompact_Icc.image (run_cont _)).isClosed) ?_
  · obtain ⟨a, hs, e⟩ := htr p hp
    rw [e]
    rintro _ ⟨t, ht, rfl⟩
    have := H.on_lift hs.pool H.free0 (free_contact H.ord hx.1.1) ht
    rwa [sub_sub_cancel, sub_zero] at this
  · rintro _ ⟨r, hr, rfl⟩
    have hrI : r ∈ I := ⟨(ft_mem _ _).1.trans hr.1, hr.2⟩
    have ht : 1 - r ∈ Icc 0 (1 - ft (fullLift K w u g) x) := ⟨by linarith [hr.2], by linarith [hr.1]⟩
    have hbr : back (fullLift K w u g) (1 - r) = (fullLift K w u g).run r := by unfold back; rw [sub_sub_cancel]
    by_cases hf : 1 - r ∈ Fr (Gaps (geometricBanks K w u g)) (gLo (fullLift K w u g)) (gHi (fullLift K w u g))
    · obtain ⟨a, hs, e⟩ := htr _ (held_dict D)
      refine subset_closure (mem_iUnion₂.2 ⟨_, held_dict D, ?_⟩)
      rw [e]
      exact ⟨1 - r, ht, (om_free hf).trans hbr⟩
    · unfold Fr at hf; simp only [mem_ofPred_eq, not_forall, not_not] at hf
      obtain ⟨C, hC, h1⟩ := hf
      have hr' := ioo_iff.1 h1
      rw [sub_sub_cancel] at hr'
      have hCx : Before (geometricBanks K w u g) C x := (before_iff H.ord hx.1.1).2 ⟨gaps_disk hC, not_lt.1 fun h3 =>
          absurd (hb.free (gaps_disk hC) hx.1.1 h3) (not_le.2 (by linarith [hr.1, hr'.2]))⟩
      have h2 : (fullLift K w u g).run r ∈ (d C).f '' (chordG K ((d C).coverField K u g)).trace := by
        rw [H.chord_piece hC]; exact ⟨r, ⟨hr'.1.le, hr'.2.le⟩, rfl⟩
      obtain ⟨y, hy, ey⟩ := h2
      have h3 := (H.cell C hC).good.dense hy
      set V := ⋃ q ∈ Fresh D (coverDisk u ∘ (d C).f), (wayG D K (coverDisk u ∘ (d C).f) q ((d C).coverField K u g)).trace with eV
      have hVh : V ⊆ closure half := iUnion₂_subset fun q hq => H.way_half hC (dict_pool hq.1)
      have h4 : (d C).f y ∈ closure ((d C).f '' V) :=
        ((H.strip hC).1.1.2 y ((H.cell C hC).good.half hy)).mono hVh |>.mem_closure_image h3
      rw [← ey]
      refine closure_mono ?_ h4
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨q, hq, hz⟩ := mem_iUnion₂.1 hz
      obtain ⟨a, hs, e⟩ := htr q hq.1
      refine mem_iUnion₂.2 ⟨q, hq.1, ?_⟩
      have h5 := H.pth_gap hs.pool hC
      rw [H.fresh_eq hs hC hq] at h5
      have h6 : (d C).f z ∈ ((wayG D K (coverDisk u ∘ (d C).f) q ((d C).coverField K u g)).map (d C).f).trace := by
        rw [tr_map ((H.strip hC).1.1.2.mono (H.way_half hC (dict_pool hq.1)))]; exact mem_image_of_mem _ hz
      rw [← h5, arcF_trace (H.spl.lt C hC).le (H.pth_cont hs.pool).continuousOn] at h6
      rw [e]
      exact image_mono (Icc_subset_Icc (H.spl.lo C hC) (H.gap_le hx.1.1 hCx).2) h6

/-- Contacts of open banks. -/
theorem common_of {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (hz : (geometricBanks K w u g .left).run r ∈ (geometricBanks K w u g).contacts)
    (hd : ∀ s, Disjoint (geometricBanks K w u g s).openTrace (frontier half)) :
    (geometricBanks K w u g .left).run r ∈ commonInterior (geometricBanks K w u g) := by
  have hb := ord_bk H.ord
  have h1 : (geometricBanks K w u g .left).run r ∉ frontier half := disjoint_left.1 (hd .left) ⟨r, hr, rfl⟩
  have h2 : (geometricBanks K w u g .left).run r ∈ closure half := H.encl.2.2.1 (Or.inr (Or.inl hz.1))
  have h3 : (geometricBanks K w u g .left).run r ∈ half := by
    by_contra h; exact h1 (by rw [N1_1.isOpen_half.frontier_eq]; exact ⟨h2, h⟩)
  refine ⟨⟨hz, h3⟩, fun s => ⟨contact_on s hz, (hd s).mono_left ?_⟩⟩
  have hf := N17_2Step.firstTime_spec (contact_on s hz)
  unfold Curve.through
  rcases hf.1.1.eq_or_lt with h | h
  · exfalso
    have h4 := hf.2
    rw [← h] at h4
    refine x_ne h3 (h4.symm.trans ?_)
    exact (H.ord.1 s).2.1.trans H.finish0
  · rw [N15_1.openTrace_part' (hb.simple s) le_rfl h hf.1.2]
    exact image_mono (Ioo_subset_Ioo_right hf.1.2)

/-- **The lift is filled** if no bank visits the boundary. -/
theorem fills (ho : ∀ t < (1 : ℝ), ∃ r ∈ Ioo t 1, (geometricBanks K w u g .left).run r ∈ (geometricBanks K w u g).contacts)
    (hd : ∀ s, Disjoint (geometricBanks K w u g s).openTrace (frontier half)) :
    closure (⋃ x ∈ commonInterior (geometricBanks K w u g), (fullLift K w u g).run '' Icc (ft (fullLift K w u g) x) 1) = (fullLift K w u g).trace := by
  have hb := ord_bk H.ord
  refine Subset.antisymm (closure_minimal (iUnion₂_subset fun x _ => ?_) (N4_1.isCompact_trace _).isClosed) ?_
  · exact image_mono (Icc_subset_Icc_left (ft_mem _ _).1)
  have hfin : ∀ s, (geometricBanks K w u g s).run 1 = (fullLift K w u g).run 0 := fun s => (H.ord.1 s).2.2
  have hc0 : (fullLift K w u g).run 0 ∈ (geometricBanks K w u g).contacts :=
    ⟨by rw [← hfin .left]; exact run_mem _ ⟨zero_le_one, le_rfl⟩, by rw [← hfin .right]; exact run_mem _ ⟨zero_le_one, le_rfl⟩⟩
  have hon : ∀ t ∈ I, (fullLift K w u g).run t = (fullLift K w u g).run 0 → t = 0 := fun t ht e =>
    (ord_once H.ord hc0 ht e).trans (ord_once H.ord hc0 ⟨le_rfl, zero_le_one⟩ rfl).symm
  have key : ∀ t ∈ Ioc (0 : ℝ) 1, (fullLift K w u g).run t ∈
      ⋃ x ∈ commonInterior (geometricBanks K w u g), (fullLift K w u g).run '' Icc (ft (fullLift K w u g) x) 1 := fun t ht => by
    obtain ⟨U, hU, h2⟩ := near_time hon ht.1
    have h3 : ∀ᶠ r in 𝓝 (1 : ℝ), (geometricBanks K w u g .left).run r ∈ U := (run_cont _).continuousAt (by rw [hfin]; exact hU)
    obtain ⟨η, hη, h4⟩ := Metric.eventually_nhds_iff.1 h3
    obtain ⟨r, hr, hz⟩ := ho (max (1 - η) 0) (max_lt (by linarith) zero_lt_one)
    have hr0 : 0 < r := (le_max_right _ _).trans_lt hr.1
    have hr1 : 1 - η < r := (le_max_left _ _).trans_lt hr.1
    have h5 := h4 (y := r) (by rw [Real.dist_eq, abs_of_neg (by linarith [hr.2])]; linarith)
    have h6 := h2 _ (ft_mem _ _) (by rw [first_run (hb.sub hz.1)]; exact h5)
    rw [sub_zero] at h6
    exact mem_iUnion₂.2 ⟨_, H.common_of ⟨hr0, hr.2⟩ hz hd, ⟨t, ⟨((le_abs_self _).trans h6.le), ht.2⟩, rfl⟩⟩
  rintro _ ⟨t, ht, rfl⟩
  have hc : ContinuousOn (fullLift K w u g).run (closure (Ioc 0 1)) := (run_cont _).continuousOn
  have h1 := hc.image_closure ⟨t, by rw [closure_Ioc zero_ne_one]; exact ht, rfl⟩
  refine closure_mono ?_ h1
  rintro _ ⟨s, hs, rfl⟩
  exact key s hs

/-- **69.1 at one field.** -/
theorem all (hth : ∀ θ ∈ rationalAngles, ∃ x ∈ commonInterior (geometricBanks K w u g), ∃ B, Threads D K w u Q θ g x B ∧
      ∃ t ∈ Ioo (0 : ℝ) 1, B.map (coverDisk u) = (rayD K w u θ g).part 0 t)
    (ho : (∀ s, Disjoint (geometricBanks K w u g s).openTrace (frontier half)) →
      ∀ t < (1 : ℝ), ∃ r ∈ Ioo t 1, (geometricBanks K w u g .left).run r ∈ (geometricBanks K w u g).contacts) :
    ∃ W, reachCommon D K w u g W ∧ ∀ x ∈ commonInterior (geometricBanks K w u g), precedingRead D K w u g W x := by
  have h0 : ∀ p : HitProgram, ∃ c : Curve, p ∈ HitProgram.dictionary D → ∃ a, H.Sol p a ∧ c = Curve.ofFun (H.pth a) := fun p => by
    by_cases hp : p ∈ HitProgram.dictionary D
    · obtain ⟨a, ha⟩ := H.exists_sol (dict_pool hp); exact ⟨_, fun _ => ⟨a, ha, rfl⟩⟩
    · exact ⟨default, fun h => absurd h hp⟩
  choose W hW using h0
  refine ⟨W, ⟨fun x hx => ⟨fun p hp => ?_, ?_⟩, fun hd => ?_⟩, fun x hx => ⟨fun p hp => ?_, fun C hC hCx => ?_⟩⟩
  · obtain ⟨a, hs, e⟩ := hW p hp
    rw [e]; exact (H.reads hx hs).1.1
  · exact (H.dense W hW hx).trans (after_contact H.ord hx.1.1).symm
  · exact (congrArg closure (iUnion₂_congr fun x hx => after_contact H.ord hx.1.1)).trans (H.fills (ho hd) hd)
  · obtain ⟨a, hs, e⟩ := hW p hp
    rw [e]
    obtain ⟨⟨h1, h2, h3, h4, h5, h6⟩, -⟩ := H.reads hx hs
    exact ⟨h1, h2, h3, fun _ => ⟨h4, h5, h6, H.initial hx hp hs hth⟩⟩
  · have hB : Before (geometricBanks K w u g) C x := (before_iff H.ord hx.1.1).2 ⟨hC, hCx⟩
    have hG : C ∈ Gaps (geometricBanks K w u g) := ⟨x, hx, hB⟩
    refine ⟨d C, (H.cell C hG).valid, (H.cell C hG).draws, fun p hp => ?_⟩
    obtain ⟨a, hs, e⟩ := hW p hp
    rw [e]
    exact (H.reads hx hs).2 C hB

end Site

/-- **69.1 from its steps.** -/
theorem statement_of (h66 : Open66_3) (h42 : Open42_2) (hG : GapStep) (hC : CellStep) (hT : GermStep) (hO : OpenStep) : Statement := by
  intro D K w u hK hw hu hD
  obtain ⟨Q, hQ, hθ⟩ := hT K hK
  have h1 := hC h66 (hG h42) D K w u Q hD.1 hK hw hu hQ
  have h2 : ∀ᵐ g ∂w.field K, ∀ θ ∈ rationalAngles, ∃ x ∈ commonInterior (geometricBanks K w u g), ∃ B, Threads D K w u Q θ g x B ∧
      ∃ t ∈ Ioo (0 : ℝ) 1, B.map (coverDisk u) = (rayD K w u θ g).part 0 t :=
    (ae_ball_iff ((countable_range _).mono inter_subset_right)).2 fun θ h => hθ D w u hD.1 hw hu θ h
  filter_upwards [h1, h2, hO K w u hK hw hu, (h66 K w u hK hw hu).1.2.2] with g g1 g2 g3 g4
  have h3 : ∀ C, ∃ d, C ∈ Gaps (geometricBanks K w u g) → Cell D K w u Q g C d := fun C => by
    by_cases h : C ∈ Gaps (geometricBanks K w u g)
    · obtain ⟨x, hx, hB⟩ := id h
      obtain ⟨d, hd⟩ := g1 x hx C hB
      exact ⟨d, fun _ => hd⟩
    · exact ⟨⟨id, fun _ _ => 0, wallB K⟩, fun h' => absurd h' h⟩
  choose d hd using h3
  exact (⟨g4.1, hd⟩ : Site D K w u Q g d).all g2 g3

end IGBlueprint.Lib.N69_1Fin
