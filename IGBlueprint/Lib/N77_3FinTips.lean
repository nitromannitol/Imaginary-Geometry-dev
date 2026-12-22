import IGBlueprint.Lib.N77_3FinCusp
import IGBlueprint.Lib.N6_5FinSame
import IGBlueprint.Lib.N10_7FinVis

/-!
# Node 77.3: the two tips of a cut chord

Let `c` be a simple chord which meets the real line only at `0`. After the cut at a time `s` and the cut of the
reversed rest `d` at a time `θ`, the domain between them has a chart with `0`, `∞` at the two tips (`tips_chart`).
`setStop` at two circles gives such times (`cut_times`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N77_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.SphereRiemann (LocConn)
open IGBlueprint.Lib.N15_4Fin (setStop rep_ft ft_mem setStop_valid)

/-- A simple chord which meets the real line only at its start. -/
structure Chd (c : Curve) : Prop where
  simple : c.Simple
  start : c.start = pt 0
  finish : c.finish = pole
  sub : c.trace ⊆ closure half
  real : c.realTrace ⊆ {0}

variable {c : Curve} {s θ u v : ℝ}

theorem Chd.inside (h : Chd c) (hv : v ∈ Ioo (0 : ℝ) 1) : c.run v ∈ half := by
  have hI : v ∈ unitInterval := ⟨hv.1.le, hv.2.le⟩
  have h0 : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  have hm : c.run v ∈ c.trace := ⟨v, hI, rfl⟩
  have hr : ∀ x : ℝ, c.run v ≠ realPt x := fun x e => by
    have hx : x ∈ c.realTrace := show realPt x ∈ c.trace from e ▸ hm
    rw [show x = 0 from h.real hx] at e
    refine hv.1.ne' (h.simple hI h0 (e.trans ?_))
    rw [show c.run 0 = pt 0 from h.start]; simp [realPt]
  rcases N13_1Fin.shut_cases (h.sub hm) with k | k | k | ⟨s, x, -, k⟩
  · exact absurd (h.simple hI h1 (k.trans h.finish.symm)) hv.2.ne
  · exact k
  · exact absurd (by rw [k]; simp [realPt]) (hr 0)
  · exact absurd k (hr _)

/-- The reversed rest after time `s`. -/
def back (c : Curve) (s : ℝ) : Curve := (c.part s 1).rev

theorem back_simple (h : c.Simple) (hs : s ∈ Ioo (0 : ℝ) 1) : (back c s).Simple :=
  N14_1.simple_rev (N4_5B.simple_part h hs.1.le hs.2 le_rfl)

theorem back_trace (hs : s ∈ Ioo (0 : ℝ) 1) : (back c s).trace = c.run '' Icc s 1 := by
  rw [back, N10_7Fin.rev_trace, N15_1.trace_part c hs.1.le hs.2.le le_rfl]

theorem back_zero : (back c s).run 0 = c.run 1 :=
  (N31_6.start_rev _).trans (N31_6.finish_part c s 1)

theorem back_one : (back c s).run 1 = c.run s :=
  (N31_6.finish_rev _).trans (N31_6.start_part c s 1)

/-- Points of the rest strictly between its ends. -/
theorem back_mid (h : c.Simple) (hs : s ∈ Ioo (0 : ℝ) 1) (hu : u ∈ Ioo (0 : ℝ) 1) :
    ∃ v ∈ Ioo s 1, (back c s).run u = c.run v := by
  have hI : u ∈ unitInterval := ⟨hu.1.le, hu.2.le⟩
  have hb := back_simple h hs
  have hm : (back c s).run u ∈ (back c s).trace := ⟨u, hI, rfl⟩
  rw [back_trace hs] at hm
  obtain ⟨v, hv, e⟩ := hm
  refine ⟨v, ⟨lt_of_le_of_ne hv.1 fun k => ?_, lt_of_le_of_ne hv.2 fun k => ?_⟩, e.symm⟩
  · rw [← k, ← back_one (c := c) (s := s)] at e
    exact hu.2.ne (hb ⟨zero_le_one, le_rfl⟩ hI e).symm
  · rw [k, ← back_zero (c := c) (s := s)] at e
    exact hu.1.ne (hb ⟨le_rfl, zero_le_one⟩ hI e)

/-- **The domain between the two cuts has a chart with the two tips as ends.** -/
theorem tips_chart (h : Chd c) (hs : s ∈ Ioo (0 : ℝ) 1) (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    ∃ f U, Two f U (c.run s) ((back c s).run θ) ∧
      U ⊆ half \ ((c.part 0 s).trace ∪ ((back c s).part 0 θ).trace) := by
  set d := back c s with hd
  have hb : d.Simple := back_simple h.simple hs
  have t1 : (c.part 0 s).trace = c.run '' Icc 0 s := N15_1.trace_part c le_rfl hs.1.le hs.2.le
  have t2 : (d.part 0 θ).trace = d.run '' Icc 0 θ := N15_1.trace_part d le_rfl hθ.1.le hθ.2.le
  set F : Region := halfᶜ ∪ ((c.part 0 s).trace ∪ (d.part 0 θ).trace) with hF
  have k1 := N74_1Full.isCompact_trace (A := c.part 0 s)
  have k2 := N74_1Full.isCompact_trace (A := d.part 0 θ)
  have hcl : IsClosed (halfᶜ : Region) := HydroBdry.isRegion_half'.1.isClosed_compl
  have hFc : IsClosed F := hcl.union (k1.isClosed.union k2.isClosed)
  have p0 : pt 0 ∈ (halfᶜ : Region) := by
    rintro ⟨w, hw, e⟩
    have hw' : 0 < w.im := hw
    rw [N1_2.pt_inj e] at hw'
    exact lt_irrefl _ hw'
  have p1 : pole ∈ (halfᶜ : Region) := N17_2Comp.pole_not_mem_half
  have q0 : pt 0 ∈ (c.part 0 s).trace := t1 ▸ ⟨0, ⟨le_rfl, hs.1.le⟩, h.start⟩
  have q1 : pole ∈ (d.part 0 θ).trace := t2 ▸ ⟨0, ⟨le_rfl, hθ.1.le⟩, back_zero.trans h.finish⟩
  have hcon : IsConnected F := by
    have e : F = (halfᶜ ∪ (c.part 0 s).trace) ∪ (d.part 0 θ).trace := by rw [hF, union_assoc]
    rw [e]
    exact (N15_3Acc.isConnected_compl_half.union ⟨_, p0, q0⟩ N74_1Full.isConnected_trace).union
      ⟨_, .inl p1, q1⟩ N74_1Full.isConnected_trace
  have hloc : LocConn F := HydroTrack.locConn_union hcl (k1.isClosed.union k2.isClosed) N15_3Acc.locConn_compl_half
    (HydroTrack.locConn_union k1.isClosed k2.isClosed (locConn_trace _) (locConn_trace _))
  have hM : d.run '' Ioo θ 1 ⊆ Fᶜ := by
    rintro _ ⟨u, hu, rfl⟩
    have hu0 : u ∈ Ioo (0 : ℝ) 1 := ⟨hθ.1.trans hu.1, hu.2⟩
    obtain ⟨v, hv, e⟩ := back_mid h.simple hs hu0
    have hv0 : v ∈ Ioo (0 : ℝ) 1 := ⟨hs.1.trans hv.1, hv.2⟩
    rintro (k | k | k)
    · exact k (by rw [hd, e]; exact h.inside hv0)
    · rw [t1, hd, e] at k
      obtain ⟨w, hw, e'⟩ := k
      have := h.simple ⟨hw.1, hw.2.trans hs.2.le⟩ ⟨hv0.1.le, hv0.2.le⟩ e'
      linarith [hw.2, hv.1]
    · rw [t2] at k
      obtain ⟨w, hw, e'⟩ := k
      have := hb ⟨hw.1, hw.2.trans hθ.2.le⟩ ⟨hu0.1.le, hu0.2.le⟩ e'
      linarith [hw.2, hu.1]
  have hmid : (θ + 1) / 2 ∈ Ioo θ 1 := ⟨by linarith [hθ.2], by linarith [hθ.2]⟩
  set U := connectedComponentIn Fᶜ (d.run ((θ + 1) / 2)) with hU
  have hdc := N17_2Window.continuous_run d
  have hMU : d.run '' Ioo θ 1 ⊆ U :=
    ((isPreconnected_Ioo).image _ hdc.continuousOn).subset_connectedComponentIn ⟨_, hmid, rfl⟩ hM
  have hUF : U ⊆ Fᶜ := connectedComponentIn_subset _ _
  have hcU : ∀ u ∈ Icc θ 1, d.run u ∈ closure U := fun u hu => by
    rw [← closure_Ioo hθ.2.ne] at hu
    exact closure_mono hMU (image_closure_subset_closure_image hdc ⟨u, hu, rfl⟩)
  have a1 : c.run s ∈ closure U \ U := by
    refine ⟨?_, fun k => hUF k (.inr (.inl (t1 ▸ ⟨s, ⟨hs.1.le, le_rfl⟩, rfl⟩)))⟩
    rw [← back_one (c := c) (s := s)]
    exact hcU 1 ⟨hθ.2.le, le_rfl⟩
  have a2 : d.run θ ∈ closure U \ U :=
    ⟨hcU θ ⟨le_rfl, hθ.2.le⟩, fun k => hUF k (.inr (.inr (t2 ▸ ⟨θ, ⟨hθ.1.le, le_rfl⟩, rfl⟩)))⟩
  have hne : c.run s ≠ d.run θ := by
    rw [← back_one (c := c) (s := s)]
    exact fun e => hθ.2.ne (hb ⟨zero_le_one, le_rfl⟩ ⟨hθ.1.le, hθ.2.le⟩ e).symm
  obtain ⟨f, hf⟩ := exists_chordChart hFc.isCompact hcon ⟨pt 0, .inl p0, pole, .inl p1, OnePoint.coe_ne_infty _⟩
    hloc ⟨_, hM ⟨_, hmid, rfl⟩, rfl⟩ a1 a2 hne
  refine ⟨f, U, ⟨hf, fun k => hUF k (.inl p1), a1.2, a2.2, hne⟩, fun p hp => ⟨?_, fun k => hUF hp (.inr k)⟩⟩
  exact not_not.1 fun k => hUF hp (.inl k)

/-- A path which starts off `K` and ends inside it visits `K` strictly between. -/
theorem hit_time {K O : Set Sph} (hK : IsClosed K) (hO : IsOpen O) (hOK : O ⊆ K) (h0 : c.run 0 ∉ K)
    (h1 : c.run 1 ∈ O) : c ∈ (setStop K).hits ∧ c.firstTime K ∈ Ioo (0 : ℝ) 1 := by
  have hh : c ∈ (setStop K).hits := ⟨1, by rw [← N17_2Chart.run_coe]; exact hOK h1⟩
  have hm := ft_mem K c
  have hr : c.run (c.firstTime K) ∈ K := by
    have := rep_ft hK hh
    rwa [← N17_2Chart.run_coe] at this
  refine ⟨hh, lt_of_le_of_ne hm.1 fun e => h0 (e ▸ hr), ?_⟩
  have hn : c.run ⁻¹' O ∈ 𝓝 (1 : ℝ) :=
    (N17_2Window.continuous_run c).continuousAt.preimage_mem_nhds (hO.mem_nhds h1)
  obtain ⟨u, hu, hu1⟩ := (Filter.inter_mem (mem_nhdsWithin_of_mem_nhds hn)
    (Ioo_mem_nhdsLT (one_pos (α := ℝ))) |> Filter.nonempty_of_mem)
  exact (N6_5Fin.first_le ⟨hu1.1.le, hu1.2.le⟩ (hOK hu)).trans_lt hu1.2

/-- Off the open unit disk. -/
def far1 : Set Sph := (pt '' ball 0 1)ᶜ

/-- The closed disk of radius two. -/
def near2 : Set Sph := pt '' closedBall 0 2

theorem far1_closed : IsClosed far1 := (OnePoint.isOpenMap_coe _ isOpen_ball).isClosed_compl

theorem near2_closed : IsClosed near2 := ((isCompact_closedBall _ _).image N1_2.continuous_pt).isClosed

theorem cut_times (h : Chd c) : c ∈ (setStop far1).hits ∧ c.firstTime far1 ∈ Ioo (0 : ℝ) 1 ∧
    back c (c.firstTime far1) ∈ (setStop near2).hits ∧
      (back c (c.firstTime far1)).firstTime near2 ∈ Ioo (0 : ℝ) 1 := by
  have h1 := hit_time (c := c) (O := (pt '' closedBall 0 1)ᶜ) far1_closed
    (((isCompact_closedBall _ _).image N1_2.continuous_pt).isClosed.isOpen_compl)
    (compl_subset_compl.2 (image_mono ball_subset_closedBall))
    (by rw [show c.run 0 = pt 0 from h.start]; exact fun k => k ⟨0, mem_ball_self one_pos, rfl⟩)
    (by rw [show c.run 1 = pole from h.finish]; rintro ⟨w, -, e⟩; exact OnePoint.coe_ne_infty _ e)
  set s := c.firstTime far1
  have hs : c.run s ∈ pt '' closedBall 0 1 := by
    have h2 : s ∈ closure (Ico 0 s) := by rw [closure_Ico h1.2.1.ne]; exact ⟨h1.2.1.le, le_rfl⟩
    have h3 := image_closure_subset_closure_image (N17_2Window.continuous_run c) ⟨s, h2, rfl⟩
    refine closure_minimal ?_ ((isCompact_closedBall _ _).image N1_2.continuous_pt).isClosed h3
    rintro _ ⟨u, hu, rfl⟩
    have := N6_5Fin.first_min (K := far1) (c := c) hu.1 hu.2
    exact image_mono ball_subset_closedBall (not_not.1 this)
  have h4 := hit_time (c := back c s) (O := pt '' ball 0 2) near2_closed
    (OnePoint.isOpenMap_coe _ isOpen_ball) (image_mono ball_subset_closedBall)
    (by rw [back_zero, show c.run 1 = pole from h.finish]; rintro ⟨w, -, e⟩; exact OnePoint.coe_ne_infty _ e)
    (by rw [back_one]; exact image_mono (closedBall_subset_ball (by norm_num)) hs)
  exact ⟨h1.1, h1.2, h4.1, h4.2⟩

end IGBlueprint.Lib.N77_3Fin
