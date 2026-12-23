import IGBlueprint.Lib.N67_2FinPst
import IGBlueprint.Lib.N67_2FinWnd
import IGBlueprint.Lib.N7_3FinJoin

/-!
# Node 67.2: the conclusion at one field

`Sit.loop`: the stopped loop winds once about the points of `F '' Z.occupied` and not about the other points off the rim. `Sit.main`: a point off the loop is a
limit of seeds visited at times near its own time, so the count of the seeds (`Sit.pastSeed`) passes to it.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N67_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N57_2Fin (liftC lc wp rim_of of_rim)
open IGBlueprint.Lib.N64_5Fin (Base)
open IGBlueprint.Lib.N49_3Fin (toH continuous_toH)
open IGBlueprint.Lib.N47_2Fin (mem0 mem1 run_mem)

local notation "I" => unitInterval

/-- The lifted path does not come over the pole. -/
theorem Core.pole_off {u : ℂ} {r : Radial} {T : ℝ≥0} {c : Curve} {t : ℝ} {Z : BankPair} (h : Core u r T c t Z) :
    pole ∉ coverIn u '' (liftC r).trace := by
  rintro ⟨x, hx, e⟩
  have hC := h.cho
  rcases lift_points hC.whole hC.gen hx with rfl | ⟨s, rfl⟩
  · rw [N56_9Fin.coverIn_zero] at e; exact OnePoint.coe_ne_infty _ e
  have e1 : coverIn u (wp (lc r s)) = toH u (r.tip s) := by
    show diskToHalf u (coverDisk u _) = _
    rw [cover_prj u (N57_2Fin.wp_ne _), prj_lift hC.gen hC.start]; rfl
  rw [e1] at e
  rcases le_total s T with hs | hs
  · refine hC.chd.pole_off hC.tI.2 ?_
    rw [← N51_1Fin.Tre.trace_past c hC.tI', hC.trace_eq]
    exact ⟨r.tip s, ⟨s, ⟨zero_le, hs⟩, rfl⟩, e⟩
  · refine hC.chd.pole_cut hC.tI hC.cut ?_
    rw [← hC.dom_cell, ← e]
    exact image_closure_subset_closure_image (continuous_toH hC.mem) ⟨_, tip_cl hC.whole hC.gen hs, rfl⟩

variable {R : Rooting} {K : ℝ} {w : Word} {u : ℂ} {g : HField} {z : SeedList} {A : Curve}

/-- The points over the rim: finite, and off the arms real. -/
theorem Sit.pole_rim (h : Sit R K w u g z A) : pole ∉ coverIn u '' (geometricBanks K w u g).rim := by
  obtain ⟨t, -, -, hC⟩ := h.core
  exact fun ⟨x, hx, e⟩ => hC.pole_off ⟨x, hC.rim_trace hx, e⟩

theorem ray_low {s : Side} {x : Sph} (hx : x ∈ closure s.physicalRay) : (value x).im = 0 := by
  rcases cl_ray hx with rfl | ⟨r, -, rfl⟩
  · rfl
  · exact Complex.ofReal_im r

theorem ray_out {s : Side} {x : Sph} (hx : x ∈ closure s.physicalRay) : x ∉ half := by
  rcases cl_ray hx with rfl | ⟨r, -, rfl⟩
  · exact N17_2Comp.pole_not_mem_half
  · rintro ⟨y, hy, e⟩
    have h1 : y = (r : ℂ) := OnePoint.coe_injective e
    have h2 : 0 < y.im := hy
    rw [h1, Complex.ofReal_im] at h2; exact lt_irrefl _ h2

/-- The ends of the image of a part of a bank, and its trace. -/
theorem part_facts {F : SphereMap} {c : Curve} (hF : ContinuousOn F c.trace) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ((c.part a b).map F).start = F (c.run a) ∧ ((c.part a b).map F).finish = F (c.run b) ∧ ((c.part a b).map F).trace = F '' (c.run '' Icc a b) := by
  have hlin : ∀ t ∈ I, a + (b - a) * t ∈ Icc a b := fun t ht => N47_2Fin.aff_mem hab ht
  have hG : ContinuousOn (fun t => F (c.run (a + (b - a) * t))) I :=
    hF.comp (((N17_2Window.continuous_run c).comp (by fun_prop)).continuousOn) fun t ht => ⟨_, ⟨ha.trans (hlin t ht).1, (hlin t ht).2.trans hb⟩, rfl⟩
  have e3 : (c.part a b).trace = c.run '' Icc a b := N60_4Fin.part_tr c ha hab hb
  have hsub : (c.part a b).trace ⊆ c.trace := by rw [e3]; exact image_mono (Icc_subset_Icc ha hb)
  refine ⟨?_, ?_, ?_⟩
  · rw [N60_4Fin.part_map ha hab hb hF]
    refine (N4_3Rep.start_ofFun hG).trans ?_
    show F (c.run (a + (b - a) * 0)) = _
    rw [mul_zero, add_zero]
  · rw [N60_4Fin.part_map ha hab hb hF]
    refine (finish_ofFun hG).trans ?_
    show F (c.run (a + (b - a) * 1)) = _
    rw [mul_one, add_sub_cancel]
  · rw [← e3]; exact N4_1.trace_map_compact (N4_1.isCompact_trace c) hsub hF

/-- **The arms and the rim.** -/
theorem Sit.arms (h : Sit R K w u g z A) : ∃ τ : Side → ℝ, (∀ s, τ s ∈ Ioo (0 : ℝ) 1) ∧
    (∀ s, stoppedArm K w u g s = ((geometricBanks K w u g s).part 0 (τ s)).map (coverIn u)) ∧
    (∀ s, (stoppedBank K w u g s).after (stoppedArm K w u g s) = ((geometricBanks K w u g s).part (τ s) 1).map (coverIn u)) ∧
    (∀ s, coverIn u '' ((geometricBanks K w u g s).run '' Icc (τ s) 1) ⊆ closure s.opp.physicalRay) ∧
    ∀ s, ∀ y ∈ (targetBranch K w (pt u) g).trace ∩ s.opp.physicalRay, y ∈ coverIn u '' ((geometricBanks K w u g s).run '' Icc (τ s) 1) := by
  choose τ h1 h2 h3 h4 h5 using fun s => tailStep R K w u g z A h s
  exact ⟨τ, h1, h2, h3, fun s => (h4 s).trans sdiff_subset, h5⟩

variable {E : Curve}

/-- The trace of the stopped loop contains the arms. -/
theorem loop_trace (hE : exteriorClose K w u g E) : (stoppedLoop K w u g E).trace =
    ((stoppedArm K w u g .right).trace ∪ E.trace) ∪ (stoppedArm K w u g .left).trace := by
  have j1 : (stoppedArm K w u g .right).finish = E.start := hE.1.symm
  have j2 : ((stoppedArm K w u g .right).join E).finish = (stoppedArm K w u g .left).rev.start := by
    rw [N31_6.finish_join j1, N31_6.start_rev, hE.2.1]
  unfold stoppedLoop
  rw [N7_3Fin.trace_join j2, N7_3Fin.trace_join j1, N14_1.trace_rev_eq]

/-- A point of the half-plane off the loop is off the image of the rim. -/
theorem Sit.off_rim (h : Sit R K w u g z A) (hE : exteriorClose K w u g E) {q : ℂ} (hq : q ∈ H) (hY : pt q ∉ (stoppedLoop K w u g E).trace) :
    pt q ∉ coverIn u '' (geometricBanks K w u g).rim := by
  obtain ⟨t, -, -, hC⟩ := h.core
  obtain ⟨τ, h1, h2, -, h4, -⟩ := h.arms
  rintro ⟨x, hx, e⟩
  obtain ⟨s, r, hr, rfl⟩ := of_rim hx
  rcases le_total r (τ s) with hrs | hrs
  · refine hY ?_
    have h3 : pt q ∈ (stoppedArm K w u g s).trace := by
      rw [h2 s, (part_facts (hC.F_cont.mono ((Core.bank_rim s).trans subset_union_right)) le_rfl (h1 s).1.le (h1 s).2.le).2.2]
      exact ⟨_, ⟨r, ⟨hr.1, hrs⟩, rfl⟩, e⟩
    rw [loop_trace hE]
    cases s
    · exact Or.inr h3
    · exact Or.inl (Or.inl h3)
  · exact ray_out (h4 s ⟨_, ⟨r, ⟨hrs, hr.2⟩, rfl⟩, e⟩) ⟨q, hq, rfl⟩

/-- **The index of the stopped loop.** -/
theorem Sit.loop (h : Sit R K w u g z A) (hE : exteriorClose K w u g E) {q : ℂ} (hq : q ∈ H) (hY : pt q ∉ (stoppedLoop K w u g E).trace) :
    (stoppedLoop K w u g E).winds q (if pt q ∈ coverIn u '' (geometricBanks K w u g).occupied then 1 else 0) := by
  obtain ⟨t, -, -, hC⟩ := h.core
  obtain ⟨τ, h1, h2, -, h4, -⟩ := h.arms
  have hr := h.off_rim hE hq hY
  have hp := h.pole_rim
  have hFs := fun s => hC.F_cont.mono ((Core.bank_rim (Z := geometricBanks K w u g) s).trans subset_union_right)
  have hfin : ∀ s, (stoppedArm K w u g s).finish = coverIn u ((geometricBanks K w u g s).run (τ s)) := fun s => by
    rw [h2 s]; exact (part_facts (hFs s) le_rfl (h1 s).1.le (h1 s).2.le).2.1
  obtain ⟨e1, e2, e3, -, e5⟩ := hE
  have hEh : E.trace ⊆ halfᶜ := by
    have hend : ∀ s, coverIn u ((geometricBanks K w u g s).run (τ s)) ∈ halfᶜ := fun s =>
      ray_out (h4 s ⟨_, ⟨τ s, ⟨le_rfl, (h1 s).2.le⟩, rfl⟩, rfl⟩)
    rintro _ ⟨r, hr, rfl⟩
    rcases eq_or_lt_of_le hr.1 with h0 | h0
    · rw [← h0, show E.run 0 = _ from e1, hfin]; exact hend _
    rcases eq_or_lt_of_le hr.2 with h0' | h0'
    · rw [h0', show E.run 1 = _ from e2, hfin]; exact hend _
    · exact e3 ⟨r, ⟨h0, h0'⟩, rfl⟩
  have hw := loop_winds (Z := geometricBanks K w u g) (F := coverIn u) (z := q) (hC.F_cont.mono subset_union_right) hq hp hr
    (by rw [show (geometricBanks K w u g .right).start = _ from hC.mem0' .right, show (geometricBanks K w u g .left).start = _ from hC.mem0' .left])
    (by rw [show (geometricBanks K w u g .right).finish = _ from hC.mem1' .right, show (geometricBanks K w u g .left).finish = _ from hC.mem1' .left])
    h1 (fun s r hr' => (ray_low (h4 s ⟨_, ⟨r, hr', rfl⟩, rfl⟩)).le) (E := E) (e1.trans (hfin _)) (e2.trans (hfin _)) hEh e5
    (m := if pt q ∈ coverIn u '' (geometricBanks K w u g).occupied then 1 else 0) fun a ha => by
      rw [bandStep _ _ u q h.pos hC.occ hp hr a ha]
      split_ifs <;> simp
  rw [← h2, ← h2] at hw
  exact hw

/-- **The conclusion of 67.2 at one field.** -/
theorem Sit.main (h : Sit R K w u g z A) (hB : Base (fusedAt K w g u)) :
    (∀ s : Side,
        let B := (stoppedBank K w u g s).after (stoppedArm K w u g s)
        B.start = (stoppedArm K w u g s).finish ∧
        B.finish = pt 0 ∧ B.trace ⊆ closure s.opp.physicalRay ∧
        ∀ y ∈ (targetBranch K w (pt u) g).trace ∩ s.opp.physicalRay, y ∈ B.trace) ∧
      ∀ E, exteriorClose K w u g E → ∀ q ∈ H,
        let Y := stoppedLoop K w u g E
        pt q ∉ Y.trace → ∀ v ∈ A.times (pt q),
          Y.winds q (if v < A.firstTime {pt u} then 1 else 0) := by
  obtain ⟨t, -, -, hC⟩ := h.core
  constructor
  · intro s
    obtain ⟨τ, h1, h2, h3, h4, h5⟩ := h.arms
    have hFs := hC.F_cont.mono ((Core.bank_rim (Z := geometricBanks K w u g) s).trans subset_union_right)
    obtain ⟨a1, a2, a3⟩ := part_facts hFs (h1 s).1.le (h1 s).2.le le_rfl
    obtain ⟨-, b2, -⟩ := part_facts hFs le_rfl (h1 s).1.le (h1 s).2.le
    simp only [h3 s]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [a1, h2 s, b2]
    · rw [a2, hC.mem1' s]; exact N56_9Fin.coverIn_pole h.pos
    · rw [a3]; exact h4 s
    · rw [a3]; exact h5 s
  · intro E hE q hq Y hY v hv
    have hw := h.loop hE hq hY
    set m : ℤ := if pt q ∈ coverIn u '' (geometricBanks K w u g).occupied then 1 else 0
    set τ := A.firstTime {pt u} with hτ
    obtain ⟨j, hj⟩ := h.mem
    have hrτ : A.run τ = pt u := by rw [hτ, ← hj]; exact N44_1Fin.Cod.visit_run h.dense j
    have hvτ : v ≠ τ := fun e => hY (by
      rw [← hv.2, e, hrτ]
      show pt u ∈ (stoppedLoop K w u g E).trace
      rw [loop_trace hE]
      obtain ⟨τ', h1, h2, -⟩ := h.arms
      refine Or.inr ?_
      rw [h2 .left, (part_facts (hC.F_cont.mono ((Core.bank_rim .left).trans subset_union_right)) le_rfl (h1 .left).1.le (h1 .left).2.le).2.2]
      exact ⟨_, ⟨0, ⟨le_rfl, (h1 .left).1.le⟩, rfl⟩, by rw [hC.mem0' .left]; exact N56_9Fin.coverIn_zero u⟩)
    have hcA := N17_2Window.continuous_run A
    -- near `q` the winding is the same and the loop is away
    have hnear : ∀ᶠ y in 𝓝 q, WindSwap.WindsP Y y m ∧ pt y ∉ Y.trace :=
      (N31_7Fin.winds_near hw).and (((N9_8.isClosed_trace Y).isOpen_compl.preimage OnePoint.continuous_coe).mem_nhds hY)
    have hnear' : ∀ᶠ x in 𝓝 (pt q), ∀ y : ℂ, x = pt y → WindSwap.WindsP Y y m ∧ pt y ∉ Y.trace := by
      rw [show pt q = ((q : ℂ) : OnePoint ℂ) from rfl, OnePoint.nhds_coe_eq, eventually_map]
      filter_upwards [hnear] with y hy y' e
      rwa [← OnePoint.coe_injective e]
    have hnv : ∀ᶠ s in 𝓝 v, ∀ y : ℂ, A.run s = pt y → WindSwap.WindsP Y y m ∧ pt y ∉ Y.trace :=
      hcA.continuousAt.eventually (by rw [hv.2]; exact hnear')
    have hside : ∀ᶠ s in 𝓝 v, (s < τ ↔ v < τ) := by
      rcases lt_or_gt_of_ne hvτ with h1 | h1
      · filter_upwards [Iio_mem_nhds h1] with s hs using iff_of_true hs h1
      · filter_upwards [Ioi_mem_nhds h1] with s hs using iff_of_false (not_lt.2 (le_of_lt hs)) (not_lt.2 h1.le)
    obtain ⟨_, ⟨hs1, hs2⟩, i, rfl⟩ := mem_closure_iff_nhds.1 (h.dense.2 hv.1) _ (hnv.and hside)
    have hi : A.run (A.firstTime {pt (z i)}) = pt (z i) := N44_1Fin.Cod.visit_run h.dense i
    obtain ⟨hw1, hoff⟩ := hs1 _ hi
    have hzi : z i ∈ H := by
      have h1 := h.list.1.1 ⟨i, rfl⟩
      exact h1
    have hw2 := h.loop hE hzi hoff
    have hm := N31_7Fin.winds_unique hw1 hw2
    have hsd := h.pastSeed hB i (h.off_rim hE hzi hoff) (v := A.firstTime {pt (z i)}) ⟨N37_3.firstTime_mem A _, hi⟩
    have e : (if v < τ then (1 : ℤ) else 0) = m := by
      rw [hm]
      by_cases h1 : v < τ
      · rw [ite_eq_left h1, ite_eq_left (hsd.1 (hs2.2 h1))]
      · rw [ite_eq_right h1, ite_eq_right fun h2 => h1 (hs2.1 (hsd.2 h2))]
    show Y.winds q _
    rw [e]; exact hw

end IGBlueprint.Lib.N67_2Fin
