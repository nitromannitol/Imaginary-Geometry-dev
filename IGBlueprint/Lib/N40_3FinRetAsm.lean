import IGBlueprint.Lib.N40_3FinRetDefs

/-!
# Node 40.3 from the dimensions of contact sets

`n40_3_of_dim`: the shared statement of node 40.3 from `RecruitPart`, `PersistPart`, `WallPart`, `MeetOld` and `MeetNew`.

`soon_old`, `soon_new`: a switch is confined if the angle changes by less than the distance of the old angle from the angles
of the walls. `soon_all`: a chain of such angles from the old angle to the new one.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real ENNReal

namespace IGBlueprint.Lib.N40_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N29_12Fin
open IGBlueprint.Lib.N40_2Rep (run step change sector_q_lt Repaired40_2 n40_2_rep)
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)

variable {p : Seed} {K : ℝ}

/-- The last angle of a plan. -/
def lastA (θ₀ : ℝ) (v : List (PlaneStop × ℝ)) : ℝ := (v.getLast?.map Prod.snd).getD θ₀

theorem angle_last {θ₀ : ℝ} {v : List (PlaneStop × ℝ)} {h : PlaneField} (hd : (run ⟨θ₀, v⟩ p h).done = false) :
    (run ⟨θ₀, v⟩ p h).angle = lastA θ₀ v := by
  induction v using List.reverseRecOn with
  | nil => rfl
  | append_singleton v j ih =>
    obtain ⟨T, θ⟩ := j
    have e : run ⟨θ₀, v ++ [(T, θ)]⟩ p h = step p h (run ⟨θ₀, v⟩ p h) (T, θ) := run_snoc
    rw [e] at hd ⊢
    rcases hc : (run ⟨θ₀, v⟩ p h).done with _ | _
    · rcases hT : T (run ⟨θ₀, v⟩ p h).stages (run ⟨θ₀, v⟩ p h).e with _ | s
      · rw [step_none hc hT] at hd; simp at hd
      · rw [step_some hc hT, change_angle]; simp [lastA]
    · rw [step_done hc, hc] at hd; simp at hd

theorem last_strict {θ₀ : ℝ} {v : List (PlaneStop × ℝ)} (hv : (⟨θ₀, v⟩ : StrictPlan).valid) : lastA θ₀ v ∈ strictAngles := by
  rcases List.eq_nil_or_concat v with rfl | ⟨w, j, rfl⟩
  · exact hv.1
  · have := (hv.2 j (by simp)).2
    simpa [lastA] using this

/-- **One step, deterministic.** `x` is confined and has the angle `ψ` after the time `s`; `y` has the angle `θ` after `s`. -/
theorem band_step (hp : p.sector K) {h : PlaneField} {x y : ℝ → ℂ} {ψ θ s : ℝ}
    (hθ : θ ∈ strictAngles) (hL : ProperLine (wl p (π/2) h)) (hR : ProperLine (wl p (3*π/2) h)) (hx : Continuous x)
    (hy : ProperLine y) (hr : ∀ t, s < t → Rules p h θ y t) (h0 : x s = y s) (hb : ∀ t, Band p h (x t))
    (hw : ∀ α ∈ ({π/2, 3*π/2} : Set ℝ), dimH (Complex.exp '' (x '' Ioi s ∩ range (wl p α h))) ≤
      ENNReal.ofReal (gd p.q (|α - ψ| * p.σ))) {m : ℝ} (hm : 0 ≤ m) (hm1 : m ≤ ψ - π/2) (hm2 : m ≤ 3*π/2 - ψ)
    (hd : Rich (gd p.q (m * p.σ)) x y s) : ∀ t, s < t → Band p h (y t) := by
  have hk : flowing p.q := flowing_of hp.2.2.1 (sector_q_lt hp)
  have hσ := (sigma_facts hp).1
  obtain ⟨⟨d1, d2⟩, d3, d4⟩ := diff_facts hp hθ
  have key : ∀ α ∈ ({π/2, 3*π/2} : Set ℝ), m ≤ |α - ψ| →
      dimH (Complex.exp '' (x '' Ioi s ∩ range (wl p α h))) ≤ ENNReal.ofReal (gd p.q (m * p.σ)) := fun α hα h1 =>
    (hw α hα).trans (ENNReal.ofReal_le_ofReal (gd_le hk (by positivity) (mul_le_mul_of_nonneg_right h1 hσ.le)))
  intro t ht
  constructor
  · exact soon_step (e := .left) hL hx hy (fun r q hq he => (hr q hq).1 r he) (not_dir_left d1 d2) h0
      (fun t => (hb t).1) (key _ (by simp) (by rw [abs_sub_comm, abs_of_nonneg (by linarith)]; exact hm1)) hd ht
  · exact soon_step (e := .right) hR hx hy (fun r q hq he => (hr q hq).2 r he) (not_dir_right d3 d4) h0
      (fun t => (hb t).2) (key _ (by simp) (by rw [abs_of_nonneg (by linarith)]; exact hm2)) hd ht

section Prob

variable {θ₀ : ℝ} {v : List (PlaneStop × ℝ)} {T : PlaneStop}

/-- The first step: from the old ray to a switched ray of a close angle. -/
theorem soon_old (h1 : StrandPart) (hW : WallPart) (hM : MeetOld) (hp : p.sector K) {θ m : ℝ}
    (hu : (snoc θ₀ v T θ).valid) (hv : Conf p ⟨θ₀, v⟩) (hm1 : m ≤ lastA θ₀ v - π/2) (hm2 : m ≤ 3*π/2 - lastA θ₀ v)
    (hd0 : 0 ≤ gd p.q (m * p.σ)) (hne : lastA θ₀ v ≠ θ) (hc : |lastA θ₀ v - θ| < m) : Soon p θ₀ v T θ := by
  obtain ⟨hv0, hT, hθ⟩ := snoc_valid.1 hu
  have hk : flowing p.q := flowing_of hp.2.2.1 (sector_q_lt hp)
  have hσ := (sigma_facts hp).1
  have a7 := (ae_ball_iff (countable_insert.2 (countable_singleton _))).2 fun α hα => hW K p ⟨θ₀, v⟩ hp hv0 α hα
  filter_upwards [hv, ae_ln n40_2_rep hp hv0, ae_ln n40_2_rep hp hu, ae_after h1 hp hu, ae_lines hp, a7,
    hM K p θ₀ v T θ (gd p.q (m * p.σ)) hp hu] with h a1 a3 a4 a5 a6 a7 a8
  intro c hd s hs
  have ha := angle_last hd
  have hst : ∀ i ∈ c.stages, i.2 ≤ s := fun i hi => (hT.2.1 _ _ _ hs i hi).le
  have h2 := a8 hd s hs (by rw [ha]; exact hne) hd0 (by
    rw [ha]; exact gd_lt hk (by positivity) (mul_lt_mul_of_pos_right hc hσ))
  rw [run_snoc, step_some hd hs] at a4 a5 h2 ⊢
  refine ⟨s + 1, by linarith, fun t ht => band_step hp hθ a6.1 a6.2 a3.line.cont a4.line
    (fun r hr => a5 (by rw [change_stages]; simp) r fun i hi => ?_) (tipLog_change_le a3 a4 le_rfl).symm a1
    (fun α hα => ?_) ((abs_nonneg _).trans hc.le) hm1 hm2 h2 t ht.1⟩
  · rw [change_stages] at hi
    rcases List.mem_append.1 hi with hi | hi
    · exact (hst i hi).trans_lt hr
    · rw [List.mem_singleton.1 hi]; exact hr
  · have h3 := a7 α hα a1 s hst
    rwa [ha] at h3

/-- A further step: between two switched rays of close angles. -/
theorem soon_new (h1 : StrandPart) (hW : WallPart) (hM : MeetNew) (hp : p.sector K) {ψ θ m : ℝ}
    (hu' : (snoc θ₀ v T ψ).valid) (hu : (snoc θ₀ v T θ).valid) (hv : Conf p (snoc θ₀ v T ψ)) (hm1 : m ≤ ψ - π/2)
    (hm2 : m ≤ 3*π/2 - ψ) (hd0 : 0 ≤ gd p.q (m * p.σ)) (hne : ψ ≠ θ) (hc : |ψ - θ| < m) : Soon p θ₀ v T θ := by
  obtain ⟨hv0, hT, hθ⟩ := snoc_valid.1 hu
  have hk : flowing p.q := flowing_of hp.2.2.1 (sector_q_lt hp)
  have hσ := (sigma_facts hp).1
  have a7 := (ae_ball_iff (countable_insert.2 (countable_singleton _))).2 fun α hα => hW K p (snoc θ₀ v T ψ) hp hu' α hα
  filter_upwards [hv, ae_ln n40_2_rep hp hv0, ae_ln n40_2_rep hp hu', ae_ln n40_2_rep hp hu, ae_after h1 hp hu,
    ae_lines hp, a7, hM K p θ₀ v T ψ θ (gd p.q (m * p.σ)) hp hu' hu hne hd0
      (gd_lt hk (by positivity) (mul_lt_mul_of_pos_right hc hσ))] with h a1 a2 a3 a4 a5 a6 a7 a8
  intro c hd s hs
  have hst : ∀ i ∈ c.stages, i.2 ≤ s := fun i hi => (hT.2.1 _ _ _ hs i hi).le
  have h2 := a8 hd s hs
  have mem : ∀ {φ : ℝ} {i}, i ∈ (change c p h.rep s φ).stages → i.2 ≤ s := fun hi => by
    rw [change_stages] at hi
    rcases List.mem_append.1 hi with hi | hi
    · exact hst _ hi
    · rw [List.mem_singleton.1 hi]
  rw [run_snoc, step_some hd hs] at a4 a5 h2 ⊢
  rw [run_snoc, step_some hd hs] at a1 a3 a7 h2
  refine ⟨s + 1, by linarith, fun t ht => band_step hp hθ a6.1 a6.2 a3.line.cont a4.line
    (fun r hr => a5 (by rw [change_stages]; simp) r fun i hi => (mem hi).trans_lt hr)
    ((tipLog_change_le a2 a3 le_rfl).trans (tipLog_change_le a2 a4 le_rfl).symm) a1
    (fun α hα => a7 α hα a1 s fun i hi => mem hi) ((abs_nonneg _).trans hc.le) hm1 hm2 h2 t ht.1⟩

/-- **Every switch**, by a chain of angles. -/
theorem soon_all (h1 : StrandPart) (hW : WallPart) (hO : MeetOld) (hM : MeetNew) (hp : p.sector K) {θ : ℝ}
    (hu : (snoc θ₀ v T θ).valid) (hv : Conf p ⟨θ₀, v⟩) : Soon p θ₀ v T θ := by
  obtain ⟨hv0, hT, hθ⟩ := snoc_valid.1 hu
  obtain ⟨b1, b2⟩ := last_strict hv0
  obtain ⟨b3, b4⟩ := hθ
  set ψ := lastA θ₀ v with hψ
  have hk : flowing p.q := flowing_of hp.2.2.1 (sector_q_lt hp)
  have hσ := (sigma_facts hp).1
  obtain ⟨m, hm, hg, c1, c2, c3, c4⟩ : ∃ m > 0, 0 ≤ gd p.q (m * p.σ) ∧
      2 * m ≤ ψ - π/2 ∧ 2 * m ≤ 3*π/2 - ψ ∧ 2 * m ≤ θ - π/2 ∧ 2 * m ≤ 3*π/2 - θ := by
    suffices h : ∃ m > 0, 2 * m ≤ ψ - π/2 ∧ 2 * m ≤ 3*π/2 - ψ ∧ 2 * m ≤ θ - π/2 ∧ 2 * m ≤ 3*π/2 - θ by
      obtain ⟨m, hm, c1, c2, c3, c4⟩ := h
      have hl : 0 < lam p.q := div_pos Real.pi_pos (Real.sqrt_pos.2 hk.1)
      have h1 : 0 < lam p.q * (p.q / 2) / p.σ := div_pos (mul_pos hl (by linarith [hk.1])) hσ
      have h2 := min_le_left m (lam p.q * (p.q / 2) / p.σ)
      refine ⟨min m (lam p.q * (p.q / 2) / p.σ), lt_min hm h1, ?_, by linarith, by linarith, by linarith, by linarith⟩
      have h3 : min m (lam p.q * (p.q / 2) / p.σ) * p.σ ≤ lam p.q * (p.q / 2) :=
        (le_div_iff₀ hσ).1 (min_le_right _ _)
      have h4 := gd_le hk (mul_nonneg (lt_min hm h1).le hσ.le) h3
      rwa [gd_crit hk] at h4
    refine ⟨min (min (ψ - π/2) (3*π/2 - ψ)) (min (θ - π/2) (3*π/2 - θ)) / 2, ?_, ?_, ?_, ?_, ?_⟩
    · exact half_pos (lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith)))
    · linarith [(min_le_left (min (ψ - π/2) (3*π/2 - ψ)) (min (θ - π/2) (3*π/2 - θ))).trans (min_le_left _ _)]
    · linarith [(min_le_left (min (ψ - π/2) (3*π/2 - ψ)) (min (θ - π/2) (3*π/2 - θ))).trans (min_le_right _ _)]
    · linarith [(min_le_right (min (ψ - π/2) (3*π/2 - ψ)) (min (θ - π/2) (3*π/2 - θ))).trans (min_le_left _ _)]
    · linarith [(min_le_right (min (ψ - π/2) (3*π/2 - ψ)) (min (θ - π/2) (3*π/2 - θ))).trans (min_le_right _ _)]
  have val : ∀ φ, m ≤ φ - π/2 → m ≤ 3*π/2 - φ → (snoc θ₀ v T φ).valid := fun φ e1 e2 =>
    snoc_valid.2 ⟨hv0, hT, by linarith, by linarith⟩
  have go : ∀ (n : ℕ) (φ : ℝ), m ≤ φ - π/2 → m ≤ 3*π/2 - φ → ψ ≠ φ → |ψ - φ| < (n + 1) * m → Soon p θ₀ v T φ := by
    intro n
    induction n with
    | zero =>
      intro φ e1 e2 e3 e4
      exact soon_old (m := m) h1 hW hO hp (val φ e1 e2) hv (by linarith) (by linarith) hg e3 (by simpa using e4)
    | succ n ih =>
      intro φ e1 e2 e3 e4
      have hn : (0 : ℝ) < n + 2 := by positivity
      push_cast at e4
      set φ' := ψ + (φ - ψ) * ((n + 1) / (n + 2)) with hφ'
      have t0 : (0 : ℝ) < (n + 1) / (n + 2) := by positivity
      have t1 : ((n : ℝ) + 1) / (n + 2) < 1 := by rw [div_lt_one hn]; linarith
      have hne : φ - ψ ≠ 0 := sub_ne_zero.2 e3.symm
      have f1 : |ψ - φ'| < (n + 1) * m := by
        have : ψ - φ' = (ψ - φ) * ((n + 1) / (n + 2)) := by rw [hφ']; ring
        rw [this, abs_mul, abs_of_pos t0, mul_div_assoc', div_lt_iff₀ hn]
        nlinarith [abs_nonneg (ψ - φ)]
      have f2 : φ' - φ = (ψ - φ) / (n + 2) := by rw [hφ']; field_simp; ring
      have f3 : |φ' - φ| < m := by
        rw [f2, abs_div, abs_of_pos hn, div_lt_iff₀ hn]; linarith
      have f4 : φ' ≠ φ := fun h => by
        rw [h, sub_self] at f2
        exact e3 (sub_eq_zero.1 ((div_eq_zero_iff.1 f2.symm).resolve_right hn.ne'))
      have g1 : m ≤ φ' - π/2 := by
        rcases le_total ψ φ with h | h
        · have : 0 ≤ (φ - ψ) * ((n + 1) / (n + 2)) := mul_nonneg (by linarith) t0.le
          linarith
        · have : (φ - ψ) * 1 ≤ (φ - ψ) * ((n + 1) / (n + 2)) := mul_le_mul_of_nonpos_left t1.le (by linarith)
          linarith
      have g2 : m ≤ 3*π/2 - φ' := by
        rcases le_total φ ψ with h | h
        · have : (φ - ψ) * ((n + 1) / (n + 2)) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) t0.le
          linarith
        · have : (φ - ψ) * ((n + 1) / (n + 2)) ≤ (φ - ψ) * 1 := mul_le_mul_of_nonneg_left t1.le (by linarith)
          linarith
      have hS := ih φ' g1 g2 (fun h => by
        rw [← h] at f1 f2
        have h5 : ψ - φ = (ψ - φ) / (n + 2) := f2
        rw [eq_div_iff hn.ne'] at h5
        have : (ψ - φ) * (n + 1) = 0 := by linear_combination h5
        rcases mul_eq_zero.1 this with h6 | h6
        · exact e3 (sub_eq_zero.1 h6)
        · linarith) f1
      exact soon_new h1 hW hM hp (val φ' g1 g2) (val φ e1 e2) (conf_of_soon n40_2_rep h1 hp (val φ' g1 g2) hv hS)
        g1 g2 hg f4 f3
  by_cases hψθ : ψ = θ
  · have hS := go 0 (ψ + m / 2) (by linarith) (by linarith) (by linarith) (by
      rw [show ψ - (ψ + m/2) = -(m/2) by ring, abs_neg, abs_of_pos (by linarith)]; push_cast; linarith)
    have hv' := val (ψ + m/2) (by linarith) (by linarith)
    exact soon_new h1 hW hM hp hv' hu (conf_of_soon n40_2_rep h1 hp hv' hv hS) (m := m)
      (by linarith) (by linarith) hg (by linarith) (by
        rw [← hψθ, show ψ + m/2 - ψ = m/2 by ring, abs_of_pos (by linarith)]; linarith)
  · obtain ⟨n, hn⟩ := exists_nat_gt (|ψ - θ| / m)
    refine go n θ (by linarith) (by linarith) hψθ ?_
    rw [div_lt_iff₀ hm] at hn
    linarith

end Prob

/-- **Node 40.3** in the shared wording, from helpers after a switch, persistence, and the dimensions of contact sets. -/
theorem n40_3_of_dim (h1 : RecruitPart) (h2 : PersistPart) (h3 : StrandPart → WallPart) (h4 : MeetOld) (h5 : MeetNew) :
    Repaired40_3 :=
  have h := strand_of n40_2_rep h1 h2
  n40_3_of_soon h fun hp _ _ _ _ hu hv => soon_all h (h3 h) h4 h5 hp hu hv

end IGBlueprint.Lib.N40_3Fin
