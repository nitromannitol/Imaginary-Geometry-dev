import IGBlueprint.Lib.N78_MsmMea
import IGBlueprint.Lib.N78_MpkAsm
import IGBlueprint.Lib.N78_MvaTxt
import IGBlueprint.Lib.N27_6FinJnt

/-!
# Node 78.1, `WorldStepC joinedH`: a landing with gap zero of a seed line is null measurable

`gapLands_null`: for a field of the half plane and any seed `z` (of any height) the fields whose ray from `z` lands on the wall with gap zero form a null measurable set.
`N78_GpzIdx` does this for seeds of height one; the reading of the index here is the same, with `z` as an argument.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal Real

namespace IGBlueprint.Lib.N78_Mzi
open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib
open IGBlueprint.Lib.N27_1Fin (Nice Fam exists_fam tm measurable_tm tm_eq late_tm late_iff lim_meas)
open IGBlueprint.Lib.N28_2Fin (low_alive)
open IGBlueprint.Lib.N25_6Fin (Alive posAt)


attribute [-instance] curveTopology
attribute [local instance] CurveMeas.sph_borel

/-- The ray seen from the seed `z`. -/
def psz (z : ℂ) (γ : Ray) : Passage := Passage.ray hWin z γ 1 0

/-- Borel readings of its live times, positions and secants. -/
def zL (z : ℂ) : Set (Ray × ℝ) := (exists_fam hWin z 1 0).choose
def zP (z : ℂ) : Ray × ℝ → ℂ := (exists_fam hWin z 1 0).choose_spec.choose
def zA (z : ℂ) : Ray × ℝ × ℝ → ℝ := (exists_fam hWin z 1 0).choose_spec.choose_spec.choose

variable {z : ℂ}

theorem zfam (z : ℂ) : Fam {γ | Nice (around hWin z) γ} (psz z) (zL z) (zP z) (zA z) := (exists_fam hWin z 1 0).choose_spec.choose_spec.choose_spec

/-- The landing point. -/
def zland (z : ℂ) (γ : Ray) : ℝ := (limUnder atTop fun n => zP z (γ, tm (around hWin z) n γ)).re

theorem measurable_zland (z : ℂ) : Measurable (zland z) := Complex.measurable_re.comp
  (lim_meas fun n => (zfam z).mp.comp (measurable_id.prodMk (measurable_tm (around hWin z) n)))

/-- The terminal index is `j`, read at rational times. -/
def zIdx (z : ℂ) (j : ℤ) (γ : Ray) : Prop :=
  ∃ c : ℚ, (γ, (c : ℝ)) ∈ zL z ∧ ∀ u : ℚ, (γ, (u : ℝ)) ∈ zL z → c < u → ∀ n : ℕ, ∃ d : ℚ, (γ, (d : ℝ)) ∈ zL z ∧ u ≤ d ∧
    ∀ t : ℚ, (γ, (t : ℝ)) ∈ zL z → d < t → |zA z (γ, (u : ℝ), (t : ℝ)) - (((zland z γ : ℂ) - zP z (γ, (u : ℝ))).arg + j * fullTurn)| ≤ 1 / ((n : ℝ) + 1)

theorem measurableSet_zidx (z : ℂ) (j : ℤ) : MeasurableSet {γ | zIdx z j γ} := by
  have hL : ∀ t : ℝ, MeasurableSet {γ : Ray | (γ, t) ∈ zL z} := fun t => (measurable_id.prodMk measurable_const) (zfam z).mL
  have hP : ∀ t : ℝ, Measurable fun γ : Ray => zP z (γ, t) := fun t => (zfam z).mp.comp (measurable_id.prodMk measurable_const)
  have hA : ∀ u t : ℝ, Measurable fun γ : Ray => zA z (γ, u, t) := fun u t => (zfam z).mA.comp (measurable_id.prodMk measurable_const)
  have hr : ∀ u : ℝ, Measurable fun γ : Ray => ((zland z γ : ℂ) - zP z (γ, u)).arg + j * fullTurn := fun u =>
    (Complex.measurable_arg.comp ((Complex.measurable_ofReal.comp (measurable_zland z)).sub (hP u))).add_const _
  exact N78_Bon.meas_ex fun c => N78_Bon.meas_and (hL _) (N78_Bon.meas_all fun u => N78_Bon.meas_imp (hL _) (N78_Bon.meas_imp (MeasurableSet.const _)
    (N78_Bon.meas_all fun n => N78_Bon.meas_ex fun d => N78_Bon.meas_and (hL _) (N78_Bon.meas_and (MeasurableSet.const _)
      (N78_Bon.meas_all fun t => N78_Bon.meas_imp (hL _) (N78_Bon.meas_imp (MeasurableSet.const _)
        (measurableSet_le ((hA u t).sub (hr u)).abs measurable_const)))))))

variable {γ : Ray} {x : ℝ}

theorem zland_eq (h : Nice (around hWin z) γ) (hx : Tendsto (psz z γ).pos (late (psz z γ).I) (𝓝 (x : ℂ))) : zland z γ = x := by
  have h6 : Tendsto (fun n => zP z (γ, tm (around hWin z) n γ)) atTop (𝓝 (x : ℂ)) := by
    refine (hx.comp (late_tm h)).congr fun n => ?_
    show (psz z γ).pos (Ray.endTime (around hWin z) γ n) = zP z (γ, tm (around hWin z) n γ)
    rw [tm_eq h, (zfam z).ep γ h _ (N25_6Fin.endTime_alive n)]
  show (limUnder atTop fun n => zP z (γ, tm (around hWin z) n γ)).re = x
  rw [h6.limUnder_eq, Complex.ofReal_re]

/-- A landing ray has a terminal index. -/
theorem zexists (hz : z ∈ H) (h : Nice (around hWin z) γ) (hx : Tendsto (psz z γ).pos (late (psz z γ).I) (𝓝 (x : ℂ))) : ∃ j : ℤ, (psz z γ).terminalIndex x j := by
  have hL := h.logArc 0
  have hne : (psz z γ).I.Nonempty := ⟨_, N25_6Fin.endTime_alive 0⟩
  refine N27_1.LiveSecants.exists_terminalIndex_project (b := Passage.logLine (around hWin z) γ (.flow 1 0 0) 0 0) (z := z) hL.op hne hL.low hL.cont hL.inj hL.far rfl
    (mem_of_superset (N25_6Fin.late_mem hne.some_mem) fun t ht => ?_) (fun h0 => ?_) hx
  · have e : (psz z γ).pos t = _ := h.fine.pos_eq ht.1
    show (psz z γ).pos t ∈ H
    rw [e]; exact (N43_2Fin.path_of_fine h.fine).maps ht.1
  · have := congrArg Complex.im h0
    rw [Complex.ofReal_im] at this
    exact (ne_of_gt (show 0 < z.im from hz)) this.symm

/-- **The index of a landing ray is a Borel condition.** -/
theorem zidx_iff (hz : z ∈ H) (h : Nice (around hWin z) γ) (hx : Tendsto (psz z γ).pos (late (psz z γ).I) (𝓝 (x : ℂ))) (j : ℤ) :
    (psz z γ).terminalIndex x j ↔ zIdx z j γ := by
  have hw := h.fine.walks
  have hI : ∀ t, (γ, t) ∈ zL z ↔ t ∈ (psz z γ).I := (zfam z).eL γ h
  have ho : IsOpen (psz z γ).I := N28_2Fin.isOpen_alive hw
  have hl : ∀ t ∈ (psz z γ).I, Iic t ⊆ (psz z γ).I := fun t ht => low_alive ht
  have hne : (psz z γ).I.Nonempty := ⟨_, N25_6Fin.endTime_alive 0⟩
  have hlate : ∀ {q : ℝ → Prop}, (∀ᶠ t in late (psz z γ).I, q t) ↔ ∃ c : ℚ, (c : ℝ) ∈ (psz z γ).I ∧ ∀ t ∈ (psz z γ).I, (c : ℝ) < t → q t := late_iff ho hl hne
  have hup : ∀ c : ℝ, c ∈ (psz z γ).I → ∃ u : ℚ, (u : ℝ) ∈ (psz z γ).I ∧ c < u := fun c hc => by
    obtain ⟨u, hu, h3⟩ := exists_Ico_subset_of_mem_nhds (ho.mem_nhds hc) ⟨c + 1, by linarith⟩
    obtain ⟨r, h1, h2⟩ := exists_rat_btwn hu
    exact ⟨r, h3 ⟨h1.le, h2⟩, h1⟩
  have fwd : ∀ i : ℤ, (psz z γ).terminalIndex x i → zIdx z i γ := fun i hi => by
    obtain ⟨c, hc, h6⟩ := hlate.1 hi.2
    refine ⟨c, (hI _).2 hc, fun u hu hcu n => ?_⟩
    have hu := (hI _).1 hu
    obtain ⟨-, h8⟩ := h6 u hu (by exact_mod_cast hcu)
    obtain ⟨d, hd, h9⟩ := hlate.1 (h8.eventually (closedBall_mem_nhds _ (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))))
    refine ⟨max u d, (hI _).2 ?_, le_max_left _ _, fun t ht hdt => ?_⟩
    · rcases max_choice u d with h1 | h1 <;> rw [h1] <;> assumption
    · have ht := (hI _).1 ht
      have h1 : (u : ℝ) < t := by exact_mod_cast (le_max_left u d).trans_lt hdt
      have h2 : (d : ℝ) < t := by exact_mod_cast (le_max_right u d).trans_lt hdt
      rw [(zfam z).eA γ h _ ht _ h1, zland_eq h hx, (zfam z).ep γ h _ hu, ← Real.dist_eq]
      exact h9 t ht h2
  refine ⟨fwd j, fun hj => ?_⟩
  obtain ⟨i, hi⟩ := zexists hz h hx
  obtain ⟨c, hc, h1⟩ := hj
  obtain ⟨c', hc', h2⟩ := fwd i hi
  obtain ⟨u, hu, hu'⟩ := hup (max (c : ℝ) c') (by rcases max_choice (c : ℝ) c' with h1 | h1 <;> rw [h1] <;> [exact (hI _).1 hc; exact (hI _).1 hc'])
  obtain ⟨d, hd, -, h3⟩ := h1 u ((hI _).2 hu) (by exact_mod_cast (le_max_left _ _).trans_lt hu') 0
  obtain ⟨d', hd', -, h4⟩ := h2 u ((hI _).2 hu) (by exact_mod_cast (le_max_right _ _).trans_lt hu') 0
  obtain ⟨t, ht, ht'⟩ := hup (max (d : ℝ) d') (by rcases max_choice (d : ℝ) d' with h1 | h1 <;> rw [h1] <;> [exact (hI _).1 hd; exact (hI _).1 hd'])
  have h5 := abs_le.1 (h3 t ((hI _).2 ht) (by exact_mod_cast (le_max_left _ _).trans_lt ht'))
  have h6 := abs_le.1 (h4 t ((hI _).2 ht) (by exact_mod_cast (le_max_right _ _).trans_lt ht'))
  have hpi := Real.pi_gt_three
  have hij : i = j := by
    norm_num at h5 h6
    unfold fullTurn at h5 h6
    have h7 : ((i : ℝ) - j) * π < 1 * π := by nlinarith [h5.1, h5.2, h6.1, h6.2]
    have h8 : (-1 : ℝ) * π < ((i : ℝ) - j) * π := by nlinarith [h5.1, h5.2, h6.1, h6.2]
    have h9 := lt_of_mul_lt_mul_right h7 Real.pi_pos.le
    have h10 := lt_of_mul_lt_mul_right h8 Real.pi_pos.le
    have h11 : i - j < 1 := by exact_mod_cast h9
    have h12 : -1 < i - j := by exact_mod_cast h10
    omega
  rwa [← hij]

theorem lands_pos (h : Nice (around hWin z) γ) {y : ℝ} (hy : Ray.lands hWin z γ (realPt y)) : Tendsto (psz z γ).pos (late (psz z γ).I) (𝓝 (y : ℂ)) := by
  have h1 : Tendsto (fun t => pt (posAt (around hWin z) γ t + z)) (late (Alive (around hWin z) γ)) (𝓝 (realPt y)) := N25_6Fin.tendsto_of_lands hy
  have h2 : Tendsto (fun t => posAt (around hWin z) γ t + z) (late (Alive (around hWin z) γ)) (𝓝 (y : ℂ)) :=
    (N4_5.continuousAt_value (p := realPt y) (OnePoint.coe_ne_infty _)).tendsto.comp h1
  refine h2.congr' (mem_of_superset (N25_6Fin.late_mem (N25_6Fin.endTime_alive 0)) fun t ht => ?_)
  exact (h.fine.pos_eq ht.1).symm

/-- The rays of a field of the half plane are regular. -/
theorem half_nice {k : ℝ} (hk : flowing k) {b : Steps} (hb : b.valid) (hz : z ∈ H) (θ : ℝ) :
    ∀ᵐ γ ∂b.law.map (halfRay k θ b z), Nice (around hWin z) γ ∧ ∀ i, γ i ∈ N22_1.PrefixRegular := by
  have hv := N43_2Fin.version (θ := θ) hk hb hz
  refine Eventually.and ?_ ((ae_map_iff hv.1.aemeasurable RayW.measurableSet_regular).2 (N78_Mpk.ae_regular (θ := θ) hk hb hz))
  have hl := N78_Mpk.half_law hv
  have h1 : b.law.map (halfRay k θ b z) = (maximal (Seed.flow k 0 0) (around hWin z) fun v => b.mean (v + z) + θ * (Seed.flow k 0 0).σ).map Prod.fst := by
    rw [← hl.2, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hl.1]; rfl
  rw [h1]
  have hH : Harmonic H fun v => b.mean v + θ * (Seed.flow k 0 0).σ := fun w hw =>
    ((N25_6Fin.mean_spec hb).1 w hw).add (InnerProductSpace.harmonicAt_const _)
  exact (N27_6Fin.max_std (N25_6Fin.good_flow hk) (show k < 4 from hk.2) (N25_6Fin.proper_around hH hz)).2.2

/-- **The landings with gap zero are null measurable.** -/
theorem gapLands_null {k : ℝ} (hk : flowing k) (w : Word) (hz : z ∈ H) (θ : ℝ) :
    NullMeasurableSet {h | ∃ y, GapLands z (seedLine k w z θ h) y} (w.field k) := by
  have hb := N7_1H.stepsOf_valid k w
  have e : seedLine k w z θ = halfRay k θ (N7_1H.stepsOf k w) z := by
    unfold seedLine halfRay
    exact congrArg Classical.epsilon (funext fun F => propext (N78_Mpk.seedLine_iff hz F))
  have hv := N43_2Fin.version (θ := θ) hk hb hz
  rw [e, ← N43_2Fin.law_stepsOf]
  refine NullMeasurableSet.preimage (s := {γ : Ray | ∃ y, GapLands z γ y}) (μb := (N7_1H.stepsOf k w).law.map (halfRay k θ (N7_1H.stepsOf k w) z)) ?_
    ⟨hv.1, Measure.AbsolutelyContinuous.rfl⟩
  have hY := measurable_zland z
  have hZ : Measurable fun γ : Ray => (γ, z, realPt (zland z γ)) :=
    measurable_id.prodMk (measurable_const.prodMk (OnePoint.continuous_coe.measurable.comp (Complex.measurable_ofReal.comp hY)))
  have hL := hZ (measurableSet_landsQ fun i => exhauster (around hWin z) i)
  have h1 : MeasurableSet {γ : Ray | LandsQ (fun i => exhauster (around hWin z) i) γ z (realPt (zland z γ)) ∧
      ((0 < zland z γ ∧ zIdx z 0 γ) ∨ (zland z γ < 0 ∧ zIdx z 1 γ))} :=
    N78_Bon.meas_and hL (((measurableSet_lt measurable_const hY).inter (measurableSet_zidx z 0)).union ((measurableSet_lt hY measurable_const).inter (measurableSet_zidx z 1)))
  refine h1.nullMeasurableSet.congr ?_
  filter_upwards [half_nice hk hb hz θ] with γ ⟨hn, hr⟩
  have hl := fun w => lands_iff (V := fun i => exhauster (around hWin z) i) (u := z) (fun _ => rfl) (fun i => (hr i).1) w
  refine propext ⟨fun ⟨a1, a2⟩ => ?_, fun ⟨y, a1, a2, a3⟩ => ?_⟩
  · have a4 := (hl _).2 a1
    have a5 := zidx_iff hz hn (lands_pos hn a4)
    rcases a2 with ⟨b1, b2⟩ | ⟨b1, b2⟩
    · exact ⟨_, b1.ne', a4, by rw [ite_eq_left b1]; exact (a5 _).2 b2⟩
    · exact ⟨_, b1.ne, a4, by rw [ite_eq_right (not_lt.2 b1.le)]; exact (a5 _).2 b2⟩
  · have a4 := lands_pos hn a2
    have a5 := zland_eq hn a4
    show LandsQ _ γ z (realPt (zland z γ)) ∧ ((0 < zland z γ ∧ _) ∨ (zland z γ < 0 ∧ _))
    rw [a5]
    refine ⟨(hl _).1 a2, ?_⟩
    have a6 := (zidx_iff hz hn a4 _).1 a3
    rcases lt_or_gt_of_ne a1 with b1 | b1
    · rw [ite_eq_right (not_lt.2 b1.le)] at a6; exact .inr ⟨b1, a6⟩
    · rw [ite_eq_left b1] at a6; exact .inl ⟨b1, a6⟩

end IGBlueprint.Lib.N78_Mzi
