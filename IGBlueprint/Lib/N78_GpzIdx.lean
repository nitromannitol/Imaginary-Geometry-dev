import IGBlueprint.Lib.N78_GpzRay
import IGBlueprint.Lib.N44_2FinBnk

/-!
# 78.1, `GapZero`: the terminal index read at rational times

A nice ray which lands on the real line has exactly one terminal index. So the index is `j` if the arguments of the secants tend to the value for `j` along the
rational times (`idx_iff`), and this is a Borel condition on the ray (`measurableSet_idx`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N78_Gpz
open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib
open IGBlueprint.Lib.N27_1Fin (Nice Fam exists_fam tm measurable_tm tm_eq late_tm late_iff lim_meas)
open IGBlueprint.Lib.N28_2Fin (low_alive)
open IGBlueprint.Lib.N25_6Fin (Alive posAt)

local notation "Vw" => IGBlueprint.around IGBlueprint.hWin Complex.I

/-- The ray seen from the seed `i`. -/
def psg (γ : Ray) : Passage := Passage.ray hWin Complex.I γ 1 0

/-- Borel readings of its live times, positions and secants. -/
def rL : Set (Ray × ℝ) := (exists_fam hWin Complex.I 1 0).choose
def rP : Ray × ℝ → ℂ := (exists_fam hWin Complex.I 1 0).choose_spec.choose
def rA : Ray × ℝ × ℝ → ℝ := (exists_fam hWin Complex.I 1 0).choose_spec.choose_spec.choose

theorem fam : Fam {γ | Nice Vw γ} psg rL rP rA := (exists_fam hWin Complex.I 1 0).choose_spec.choose_spec.choose_spec

/-- The landing point. -/
def land (γ : Ray) : ℝ := (limUnder atTop fun n => rP (γ, tm Vw n γ)).re

theorem measurable_land : Measurable land := Complex.measurable_re.comp
  (lim_meas fun n => fam.mp.comp (measurable_id.prodMk (measurable_tm Vw n)))

/-- The terminal index is `j`, read at rational times. -/
def Idx (j : ℤ) (γ : Ray) : Prop :=
  ∃ c : ℚ, (γ, (c : ℝ)) ∈ rL ∧ ∀ u : ℚ, (γ, (u : ℝ)) ∈ rL → c < u → ∀ n : ℕ, ∃ d : ℚ, (γ, (d : ℝ)) ∈ rL ∧ u ≤ d ∧
    ∀ t : ℚ, (γ, (t : ℝ)) ∈ rL → d < t → |rA (γ, (u : ℝ), (t : ℝ)) - (((land γ : ℂ) - rP (γ, (u : ℝ))).arg + j * fullTurn)| ≤ 1 / ((n : ℝ) + 1)

theorem measurableSet_idx (j : ℤ) : MeasurableSet {γ | Idx j γ} := by
  have hL : ∀ t : ℝ, MeasurableSet {γ : Ray | (γ, t) ∈ rL} := fun t => (measurable_id.prodMk measurable_const) fam.mL
  have hP : ∀ t : ℝ, Measurable fun γ : Ray => rP (γ, t) := fun t => fam.mp.comp (measurable_id.prodMk measurable_const)
  have hA : ∀ u t : ℝ, Measurable fun γ : Ray => rA (γ, u, t) := fun u t => fam.mA.comp (measurable_id.prodMk measurable_const)
  have hr : ∀ u : ℝ, Measurable fun γ : Ray => ((land γ : ℂ) - rP (γ, u)).arg + j * fullTurn := fun u =>
    (Complex.measurable_arg.comp ((Complex.measurable_ofReal.comp measurable_land).sub (hP u))).add_const _
  exact N78_Bon.meas_ex fun c => N78_Bon.meas_and (hL _) (N78_Bon.meas_all fun u => N78_Bon.meas_imp (hL _) (N78_Bon.meas_imp (MeasurableSet.const _)
    (N78_Bon.meas_all fun n => N78_Bon.meas_ex fun d => N78_Bon.meas_and (hL _) (N78_Bon.meas_and (MeasurableSet.const _)
      (N78_Bon.meas_all fun t => N78_Bon.meas_imp (hL _) (N78_Bon.meas_imp (MeasurableSet.const _)
        (measurableSet_le ((hA u t).sub (hr u)).abs measurable_const)))))))

variable {γ : Ray} {x : ℝ}

theorem pos_H (h : Nice Vw γ) {t : ℝ} (ht : t ∈ (psg γ).I) : (psg γ).pos t ∈ H := by
  have hw := h.fine.walks
  obtain ⟨n, hn⟩ := hw.level ht
  have h1 : (psg γ).pos t = posAt Vw γ t + Complex.I := h.fine.pos_eq ht
  rw [h1, (hw.read hn.le).2]
  exact N25_6Fin.mem_around_hWin.1 (hw.inside n t hn.le)

theorem land_eq (h : Nice Vw γ) (hx : Tendsto (psg γ).pos (late (psg γ).I) (𝓝 (x : ℂ))) : land γ = x := by
  have h6 : Tendsto (fun n => rP (γ, tm Vw n γ)) atTop (𝓝 (x : ℂ)) := by
    refine (hx.comp (late_tm h)).congr fun n => ?_
    show (psg γ).pos (Ray.endTime Vw γ n) = rP (γ, tm Vw n γ)
    rw [tm_eq h, fam.ep γ h _ (N25_6Fin.endTime_alive n)]
  show (limUnder atTop fun n => rP (γ, tm Vw n γ)).re = x
  rw [h6.limUnder_eq, Complex.ofReal_re]

/-- A landing ray has a terminal index. -/
theorem exists_index (h : Nice Vw γ) (hx : Tendsto (psg γ).pos (late (psg γ).I) (𝓝 (x : ℂ))) : ∃ j : ℤ, (psg γ).terminalIndex x j := by
  have hL := h.logArc 0
  have hne : (psg γ).I.Nonempty := ⟨_, N25_6Fin.endTime_alive 0⟩
  refine N27_1.LiveSecants.exists_terminalIndex_project (b := Passage.logLine Vw γ (.flow 1 0 0) 0 0) (z := Complex.I) hL.op hne hL.low hL.cont hL.inj hL.far rfl
    (mem_of_superset (N25_6Fin.late_mem hne.some_mem) fun t ht => pos_H h ht.1) (fun h0 => ?_) hx
  have := congrArg Complex.im h0
  simp at this

/-- **The index of a landing ray is a Borel condition.** -/
theorem idx_iff (h : Nice Vw γ) (hx : Tendsto (psg γ).pos (late (psg γ).I) (𝓝 (x : ℂ))) (j : ℤ) : (psg γ).terminalIndex x j ↔ Idx j γ := by
  have hw := h.fine.walks
  have hI : ∀ t, (γ, t) ∈ rL ↔ t ∈ (psg γ).I := fam.eL γ h
  have ho : IsOpen (psg γ).I := N28_2Fin.isOpen_alive hw
  have hl : ∀ t ∈ (psg γ).I, Iic t ⊆ (psg γ).I := fun t ht => low_alive ht
  have hne : (psg γ).I.Nonempty := ⟨_, N25_6Fin.endTime_alive 0⟩
  have hlate : ∀ {q : ℝ → Prop}, (∀ᶠ t in late (psg γ).I, q t) ↔ ∃ c : ℚ, (c : ℝ) ∈ (psg γ).I ∧ ∀ t ∈ (psg γ).I, (c : ℝ) < t → q t := late_iff ho hl hne
  have hup : ∀ c : ℝ, c ∈ (psg γ).I → ∃ u : ℚ, (u : ℝ) ∈ (psg γ).I ∧ c < u := fun c hc => by
    obtain ⟨u, hu, h3⟩ := exists_Ico_subset_of_mem_nhds (ho.mem_nhds hc) ⟨c + 1, by linarith⟩
    obtain ⟨r, h1, h2⟩ := exists_rat_btwn hu
    exact ⟨r, h3 ⟨h1.le, h2⟩, h1⟩
  have fwd : ∀ i : ℤ, (psg γ).terminalIndex x i → Idx i γ := fun i hi => by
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
      rw [fam.eA γ h _ ht _ h1, land_eq h hx, fam.ep γ h _ hu, ← Real.dist_eq]
      exact h9 t ht h2
  refine ⟨fwd j, fun hj => ?_⟩
  obtain ⟨i, hi⟩ := exists_index h hx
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

/-- **The same for a ray from any seed of height one.** -/
theorem idx_seed {z : ℂ} (hz : z.im = 1) (h : Nice Vw γ) {y : ℝ} (hy : Ray.lands hWin z γ (realPt y)) (j : ℤ) :
    (Passage.ray hWin z γ 1 0).terminalIndex y j ↔ Idx j γ := by
  have hV : around hWin z = Vw := around_height hz
  have hzI : z = Complex.I + ((z.re : ℝ) : ℂ) := by apply Complex.ext <;> simp [hz]
  have hzI' : Complex.I = z + ((-z.re : ℝ) : ℂ) := by apply Complex.ext <;> simp [hz]
  have h1 : Tendsto (fun t => pt (posAt (around hWin z) γ t + z)) (late (Alive (around hWin z) γ)) (𝓝 (realPt y)) := N25_6Fin.tendsto_of_lands hy
  have h2 : Tendsto (fun t => posAt (around hWin z) γ t + z) (late (Alive (around hWin z) γ)) (𝓝 (y : ℂ)) :=
    (N4_5.continuousAt_value (p := realPt y) (OnePoint.coe_ne_infty _)).tendsto.comp h1
  rw [hV] at h2
  have h3 : Tendsto (psg γ).pos (late (psg γ).I) (𝓝 ((y - z.re : ℝ) : ℂ)) := by
    have h4 := h2.sub_const ((z.re : ℝ) : ℂ)
    rw [← Complex.ofReal_sub] at h4
    refine h4.congr' (mem_of_superset (N25_6Fin.late_mem (N25_6Fin.endTime_alive 0)) fun t ht => ?_)
    show posAt Vw γ t + z - _ = (psg γ).pos t
    rw [show (psg γ).pos t = posAt Vw γ t + Complex.I from h.fine.pos_eq ht.1]
    conv_lhs => rw [hzI]
    simp
    ring
  rw [← idx_iff h h3 j]
  constructor
  · intro h4
    have h5 := N44_2Fin.index_shift h4 (-z.re)
    rwa [← hzI', ← sub_eq_add_neg] at h5
  · intro h4
    have h5 := N44_2Fin.index_shift h4 z.re
    rwa [← hzI, sub_add_cancel] at h5

end IGBlueprint.Lib.N78_Gpz
