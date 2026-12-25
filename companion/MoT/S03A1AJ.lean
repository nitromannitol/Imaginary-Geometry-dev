import MoT.S03A1AI

/-!
# A1a, part J: the smooth averages form a `ThickPair` on a small disk

`l = 1`, `L = s`; the coarse average is `holeBump` at the scale `2 e^{-s}`; `δ = 1` for `|t-u| < 4 e^{-s}`, else `0`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open MoT.S03F1 (kerC Ker pair IsGauss)
open scoped NNReal ENNReal Real

namespace MoT.S03A1A

variable {U : Window} {K g : ℂ → ℂ → ℝ} {a : ℂ → ℝ} {φ φ' : ℂ → ℝ} {P : Measure (Fld U)} {z₀ : ℂ} {r q B : ℝ}

/-- The three averages. -/
def pf (φ φ' : ℂ → ℝ) : Fin 3 → ℂ → ℝ := ![holeBump, φ, φ']

/-- Their scales. -/
def ps (s s' : ℝ) : Fin 3 → ℝ := ![s - Real.log 2, s, s']

/-- `h(φ_{ε,t}) - h(ρ)` for the three averages. -/
def wf (φ φ' : ℂ → ℝ) (R : Test U) (s s' : ℝ) (i : Fin 3) (t : ℂ) (h : Fld U) : ℝ :=
  ev U (pf φ φ' i) ((ps s s' i, t), h) - h R

open Classical in
/-- The indicator of `|t-u| < 4 e^{-s}`. -/
def dlt (s : ℝ) (t u : ℂ) : ℝ := if ‖t - u‖ < 4 * Real.exp (-s) then 1 else 0

/-- `ρ` as a test. -/
def rh (U : Window) (z₀ : ℂ) (r q : ℝ) : Test U := mt U bulkBump q (ctr z₀ r)

theorem moll_pf (Hφ : IsMoll φ) (Hφ' : IsMoll φ') : ∀ i, IsMoll (pf φ φ' i) := by
  intro i; fin_cases i
  · exact isMoll_holeBump
  · exact Hφ
  · exact Hφ'

theorem ps_ge {s s' : ℝ} (hs : s ≤ s') (i : Fin 3) : s - Real.log 2 ≤ ps s s' i := by
  have := Real.log_pos one_lt_two
  fin_cases i
  · exact le_rfl
  · change _ ≤ s; linarith
  · change _ ≤ s'; linarith

theorem exp_ps {s s' : ℝ} (hs : s ≤ s') (i : Fin 3) : Real.exp (-(ps s s' i)) ≤ 2 * Real.exp (-s) := by
  have : 2 * Real.exp (-s) = Real.exp (-(s - Real.log 2)) := by
    rw [neg_sub, sub_eq_add_neg, Real.exp_add, Real.exp_log two_pos]
  rw [this]; exact Real.exp_le_exp.2 (neg_le_neg (ps_ge hs i))

theorem wf_eq (H : Loc U K g a z₀ r q B) {s s' : ℝ} (h1 : 2 * Real.exp (-s) ≤ r / 2) (h2 : s ≤ s') (i : Fin 3) {t : ℂ}
    (ht : t ∈ Metric.closedBall z₀ r) (R : Test U) :
    wf φ φ' R s s' i t = fun h => h (mt U (pf φ φ' i) (ps s s' i) t - R) := by
  funext h
  unfold wf ev
  rw [ite_eq_left (show (ps s s' i, t) ∈ good U from (H.test_ball ((exp_ps h2 i).trans h1) ht).trans H.ball), map_sub]

/-- The covariances. -/
theorem wf_cov (H : Loc U K g a z₀ r q B) (hP : IsGauss U K P id) (Hφ : IsMoll φ) (Hφ' : IsMoll φ') {s s' : ℝ}
    (h1 : 2 * Real.exp (-s) ≤ r / 2) (h2 : s ≤ s') (i j : Fin 3) {t u : ℂ}
    (ht : t ∈ Metric.closedBall z₀ r) (hu : u ∈ Metric.closedBall z₀ r) :
    cov[wf φ φ' (rh U z₀ r q) s s' i t, wf φ φ' (rh U z₀ r q) s s' j u; P] =
      dl (pf φ φ' i) (ps s s' i) t (atScale (pf φ φ' j) u (ps s s' j)) + g t u - kap g (ctr z₀ r) t -
        kap g (ctr z₀ r) u + (q + logEnergy bulkBump + g (ctr z₀ r) (ctr z₀ r)) := by
  rw [wf_eq H h1 h2 i ht, wf_eq H h1 h2 j hu]
  have hi := (exp_ps h2 i).trans h1
  have hj := (exp_ps h2 j).trans h1
  exact cov_neutral H.split hP (moll_pf Hφ Hφ' i) (moll_pf Hφ Hφ' j) isMoll_bulkBump (H.ctr_ball.trans H.ball)
    ((H.test_ball hi ht).trans H.ball) (H.away hi ht) ((H.test_ball hj hu).trans H.ball) (H.away hj hu)

theorem measurable_wf (Hφ : IsMoll φ) (Hφ' : IsMoll φ') (R : Test U) (s s' : ℝ) (i : Fin 3) :
    Measurable fun p : ℂ × Fld U => wf φ φ' R s s' i p.1 p.2 :=
  ((measurable_ev (moll_pf Hφ Hφ' i) U).comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)).sub
    ((S03F1.measurable_eval R).comp measurable_snd)

theorem loc_thick (H : Loc U K g a z₀ r q B) (hP : IsGauss U K P id) (Hφ : IsMoll φ) (Hφ' : IsMoll φ') :
    ∃ C s₀ : ℝ, 0 ≤ C ∧ 0 ≤ s₀ ∧ 2 * Real.exp (-s₀) ≤ r / 2 ∧ ∀ s, s₀ ≤ s → ∀ s' ∈ Icc s (s + 1),
      ThickPair P (Metric.closedBall z₀ r) 1 C s (dlt s) (wf φ φ' (rh U z₀ r q) s s') ∧
      IsGaussianProcess (fun (p : Option (Fin 3 × Metric.closedBall z₀ r)) (h : Fld U) =>
        p.elim (h (rh U z₀ r q)) fun p => wf φ φ' (rh U z₀ r q) s s' p.1 p.2 h) P ∧
      cov[fun h : Fld U => h (rh U z₀ r q), fun h => h (rh U z₀ r q); P] ≤ C ∧
      ∀ t ∈ Metric.closedBall z₀ r, ∀ i : Fin 2,
        cov[fun h : Fld U => h (rh U z₀ r q), wf φ φ' (rh U z₀ r q) s s' i.succ t; P] ≤ C := by
  obtain ⟨C₁, hC₁, d₁⟩ := dl_cmp Hφ
  obtain ⟨C₂, hC₂, d₂⟩ := dl_cmp Hφ'
  have hB := H.B_nonneg
  have hr := H.r_pos
  have hl2 := Real.log_two_lt_d9
  have hl0 := Real.log_pos one_lt_two
  set I := logEnergy holeBump with hI
  set J := logEnergy bulkBump with hJ
  set c := ctr z₀ r with hc
  set C := C₁ + C₂ + |I| + |q| + |J| + 8 * B + 2 with hC
  have hC0 : 0 ≤ C := by positivity
  have hG := S03F1.isGauss_iff_gau.1 hP
  have hr4 : Real.exp (Real.log (r / 4)) = r / 4 := Real.exp_log (by linarith)
  refine ⟨C, max (-Real.log (r / 4)) (C + 2), hC0, le_max_of_le_right (by linarith), ?_, fun s hs s' hs' => ?_⟩
  · have : Real.exp (-(max (-Real.log (r / 4)) (C + 2))) ≤ Real.exp (Real.log (r / 4)) :=
      Real.exp_le_exp.2 (by linarith [le_max_left (-Real.log (r / 4)) (C + 2)])
    linarith
  have hs1 : C + 2 ≤ s := (le_max_right _ _).trans hs
  have h1 : 2 * Real.exp (-s) ≤ r / 2 := by
    have : Real.exp (-s) ≤ Real.exp (Real.log (r / 4)) :=
      Real.exp_le_exp.2 (by linarith [(le_max_left (-Real.log (r / 4)) (C + 2)).trans hs])
    linarith
  have h2 : s ≤ s' := hs'.1
  have hS : ∀ {t}, t ∈ Metric.closedBall z₀ r → t ∈ Metric.closedBall z₀ (3 * r) := fun h =>
    Metric.closedBall_subset_closedBall (by linarith) h
  have hcB : c ∈ Metric.closedBall z₀ (3 * r) := H.ctr_ball (Metric.mem_closedBall_self (Real.exp_pos _).le)
  have gcc := abs_le.1 (H.hg c hcB c hcB)
  have cv := fun i j {t u} ht hu => wf_cov (φ := φ) (φ' := φ') H hP Hφ Hφ' h1 h2 i j (t := t) (u := u) ht hu
  have aI := abs_le.1 (le_refl |I|)
  have aJ := abs_le.1 (le_refl |J|)
  have aq := abs_le.1 (le_refl |q|)
  have M := moll_pf Hφ Hφ'
  have self : ∀ t, dl holeBump (s - Real.log 2) t (atScale holeBump t (s - Real.log 2)) = s - Real.log 2 + I :=
    fun t => dl_self isMoll_holeBump _ t
  have hole : ∀ i : Fin 2, ∀ t, dl (pf φ φ' i.succ) (ps s s' i.succ) t (atScale holeBump t (s - Real.log 2)) =
        ∫ w, -Real.log ‖t - w‖ * atScale holeBump t (s - Real.log 2) w ∧
      s - Real.log 2 ≤ dl (pf φ φ' i.succ) (ps s s' i.succ) t (atScale holeBump t (s - Real.log 2)) ∧
      dl (pf φ φ' i.succ) (ps s s' i.succ) t (atScale holeBump t (s - Real.log 2)) ≤ s := by
    intro i t
    have h3 : s - Real.log 2 + Real.log 2 ≤ ps s s' i.succ := by
      rw [sub_add_cancel]; fin_cases i
      · exact le_rfl
      · exact h2
    have h4 := dl_hole (M i.succ) isMoll_holeBump hole_holeBump h3 t
    exact ⟨h4.1, h4.2.1, h4.2.2.trans (by linarith)⟩
  have gauss : IsGaussianProcess (fun (p : Option (Fin 3 × Metric.closedBall z₀ r)) (h : Fld U) =>
        p.elim (h (rh U z₀ r q)) fun p => wf φ φ' (rh U z₀ r q) s s' p.1 p.2 h) P := by
    have h3 := (hG.gaussian H.split.ker).comp_right (fun p : Option (Fin 3 × Metric.closedBall z₀ r) =>
      (⟨p.elim (rh U z₀ r q) fun p => mt U (pf φ φ' p.1) (ps s s' p.1) p.2 - rh U z₀ r q, trivial⟩ :
        (⊤ : Submodule ℝ (Test U))))
    refine (congrArg (IsGaussianProcess · P) (funext fun p => ?_)).mpr h3
    rcases p with _ | p
    · rfl
    · exact wf_eq H h1 h2 p.1 p.2.2 _
  refine ⟨?_, gauss, ?_, fun t ht i => ?_⟩
  · refine
    { meas := measurable_wf Hφ Hφ' _ s s'
      gauss := gauss.comp_right some
      mean := fun i t ht => ?_
      var_ge := fun t ht => ?_
      var_le := fun t ht => ?_
      coarse_ge := fun t ht i => ?_
      coarse_le := fun t ht i => ?_
      coarse_eq := fun t ht => ?_
      cmp := fun i j t ht u hu => ?_
      δ_meas := ?_
      δ_nonneg := fun t u => ?_
      δ_le := fun t u => ?_
      far := fun t ht u hu => ?_ }
    · rw [wf_eq H h1 h2 i ht]
      exact hG.mean H.split.ker trivial
    · rw [cv 0 0 ht ht]
      have := abs_le.1 (H.hg t (hS ht) t (hS ht))
      have := abs_le.1 (H.kap_le ht)
      change 1 ≤ dl holeBump (s - Real.log 2) t (atScale holeBump t (s - Real.log 2)) + _ - _ - _ + _
      rw [self]
      linarith
    · rw [cv 0 0 ht ht]
      have := abs_le.1 (H.hg t (hS ht) t (hS ht))
      have := abs_le.1 (H.kap_le ht)
      change dl holeBump (s - Real.log 2) t (atScale holeBump t (s - Real.log 2)) + _ - _ - _ + _ ≤ _
      rw [self]
      linarith
    · rw [covariance_comm, cv i.succ 0 ht ht]
      have := abs_le.1 (H.hg t (hS ht) t (hS ht))
      have := abs_le.1 (H.kap_le ht)
      have h5 : s - Real.log 2 ≤ dl (pf φ φ' i.succ) (ps s s' i.succ) t (atScale (pf φ φ' 0) t (ps s s' 0)) := (hole i t).2.1
      linarith
    · rw [covariance_comm, cv i.succ 0 ht ht]
      have := abs_le.1 (H.hg t (hS ht) t (hS ht))
      have := abs_le.1 (H.kap_le ht)
      have h5 : dl (pf φ φ' i.succ) (ps s s' i.succ) t (atScale (pf φ φ' 0) t (ps s s' 0)) ≤ s := (hole i t).2.2
      linarith
    · rw [covariance_comm, cv 1 0 ht ht, covariance_comm, cv 2 0 ht ht]
      have h5 : dl (pf φ φ' 1) (ps s s' 1) t (atScale (pf φ φ' 0) t (ps s s' 0)) =
          dl (pf φ φ' 2) (ps s s' 2) t (atScale (pf φ φ' 0) t (ps s s' 0)) := (hole 0 t).1.trans (hole 1 t).1.symm
      rw [h5]
    · rw [cv i.succ j.succ ht hu, cv 0 j.succ ht hu]
      have h5 : dl (pf φ φ' i.succ) (ps s s' i.succ) t (atScale (pf φ φ' j.succ) u (ps s s' j.succ)) ≤
          dl (pf φ φ' 0) (ps s s' 0) t (atScale (pf φ φ' j.succ) u (ps s s' j.succ)) + (C₁ + C₂) := by
        have a1 := (atScale_smooth (M j.succ) u (ps s s' j.succ)).continuous
        have a2 := atScale_compact (M j.succ) u (ps s s' j.succ)
        have a3 := atScale_nonneg (M j.succ) u (ps s s' j.succ)
        have a4 := integral_atScale_one (M j.succ) u (ps s s' j.succ)
        fin_cases i
        · exact (d₁ holeBump isMoll_holeBump (s - Real.log 2) s (by linarith) (by linarith) t _ a1 a2 a3 a4).trans
            (add_le_add le_rfl (by linarith))
        · exact (d₂ holeBump isMoll_holeBump (s - Real.log 2) s' (by linarith) (by linarith [hs'.2]) t _ a1 a2 a3 a4).trans
            (add_le_add le_rfl (by linarith))
      have := abs_nonneg I; have := abs_nonneg J; have := abs_nonneg q
      linarith
    · unfold dlt
      exact Measurable.ite (measurableSet_lt (measurable_fst.sub measurable_snd).norm measurable_const)
        measurable_const measurable_const
    · unfold dlt; split_ifs <;> norm_num
    · unfold dlt; split_ifs <;> norm_num
    · by_cases htu : ‖t - u‖ < 4 * Real.exp (-s)
      · exact Or.inl (ite_eq_left htu)
      · refine Or.inr fun j => ?_
        have hp := Real.exp_pos (-s)
        have far : ∀ i : Fin 2, dl (pf φ φ' i.succ) (ps s s' i.succ) t (atScale (pf φ φ' j) u (ps s s' j)) = -Real.log ‖t - u‖ := by
          intro i
          refine dl_far (M _) (M _) ?_
          have h5 : Real.exp (-(ps s s' i.succ)) ≤ Real.exp (-s) := by
            refine Real.exp_le_exp.2 (neg_le_neg ?_)
            fin_cases i
            · exact le_rfl
            · exact h2
          linarith [exp_ps h2 j, not_lt.1 htu]
        rw [cv 1 j ht hu, cv 2 j ht hu]
        have f1 := far 0
        have f2 := far 1
        change dl (pf φ φ' 1) (ps s s' 1) t _ = _ at f1
        change dl (pf φ φ' 2) (ps s s' 2) t _ = _ at f2
        rw [f1, f2, sub_self, abs_zero]
        refine mul_nonneg hC0 ?_
        unfold dlt; split_ifs <;> norm_num
  · rw [cov_test H.split hP]
    unfold rh
    rw [H.split.pair_mt isMoll_bulkBump isMoll_bulkBump (H.ctr_ball.trans H.ball) (H.ctr_ball.trans H.ball), dl_self isMoll_bulkBump]
    have := abs_le.1 (al_le (a := a) isMoll_bulkBump (H.ctr_ball.trans H.ball) fun z hz => H.ha z (H.ctr_ball hz))
    have := abs_nonneg I
    linarith
  · rw [wf_eq H h1 h2 _ ht]
    have hi := (exp_ps h2 i.succ).trans h1
    unfold rh
    rw [cov_pin H.split hP (M i.succ) isMoll_bulkBump (H.ctr_ball.trans H.ball) ((H.test_ball hi ht).trans H.ball) (H.away hi ht)]
    have := abs_le.1 (al_le (a := a) isMoll_bulkBump (H.ctr_ball.trans H.ball) fun z hz => H.ha z (H.ctr_ball hz))
    have := abs_le.1 (al_le (a := a) (M i.succ) ((H.test_ball hi ht).trans H.ball) fun z hz => H.ha z (H.test_ball hi ht hz))
    have := abs_le.1 (H.kap_le ht)
    have := abs_nonneg I
    linarith

end MoT.S03A1A
