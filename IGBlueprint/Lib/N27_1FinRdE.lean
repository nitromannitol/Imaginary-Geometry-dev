import IGBlueprint.Lib.N27_1FinRdD
import IGBlueprint.Lib.N27_1FinIdxB

/-!
# Node 27.1: the landing event is measurable for the completed law

`lands_null`: the landing event is null-measurable for every finite almost standard law which charges
only fine rays. All real times are either rational (by continuity) or appear in one universal
quantifier, which is handled by projection.
-/

set_option autoImplicit false
noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped Real

namespace IGBlueprint.Lib.N27_1Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin
open IGBlueprint.Lib.N25_6Fin (Alive posAt)
open IGBlueprint.Lib.N22_1Fin (StdAe Good onGood onGood_eq measurable_onGood)

/-- measurable versions of the end times -/
def tm (V : Window) (n : ℕ) (γ : Ray) : ℝ := onGood (fun e => e.exitTime (exhauster V n)) (γ n)

theorem measurable_tm (V : Window) (n : ℕ) : Measurable (tm V n) :=
  (measurable_onGood (N22_1Fin.measurable_exitTime (exhauster V n))).comp (measurable_pi_apply n)

theorem tm_eq {V : Window} {γ : Ray} (h : Nice V γ) (n : ℕ) : tm V n γ = Ray.endTime V γ n :=
  onGood_eq (f := fun e => e.exitTime (exhauster V n)) (h.good n)

theorem Nice.logArc {V : Window} {γ : Ray} (h : Nice V γ) (j : ℤ) :
    LogArc (Alive V γ) (deck j ∘ Ray.logPath V γ) := h.fine.logArc j

theorem late_tm {V : Window} {γ : Ray} (h : Nice V γ) :
    Tendsto (fun n => Ray.endTime V γ n) atTop (late (Alive V γ)) := by
  refine tendsto_iInf.2 fun s => tendsto_iInf.2 fun hs => tendsto_principal.2 ?_
  obtain ⟨n, hn⟩ := h.fine.walks.level hs
  filter_upwards [eventually_ge_atTop n] with m hm
  exact ⟨N25_6Fin.endTime_alive m, hn.trans_le (h.fine.walks.past hm).1⟩

/-- The arguments of the secants from one time are continuous in the second time, near by. -/
theorem ray_arg_cont {ε : ℝ} (hε : ∀ a b : ℂ, ‖b - a‖ < ε → 0 < (N4_2.dd Complex.exp (b - a) 0).re)
    {U : Window} {z : ℂ} {γ : Ray} {k θ : ℝ} (h : Nice (around U z) γ) {u : ℝ}
    (hu : u ∈ Alive (around U z) γ) {W : Set ℝ} (hW : W ⊆ Alive (around U z) γ ∩ Ioi u)
    (hs : ∀ t ∈ W, ‖(deck 0 ∘ Ray.logPath (around U z) γ) t - (deck 0 ∘ Ray.logPath (around U z) γ) u‖ < ε) :
    ContinuousOn ((Passage.ray U z γ k θ).arg u) W := by
  have hL := h.logArc 0
  set v := deck 0 ∘ Ray.logPath (around U z) γ with hv
  refine ContinuousOn.add (hL.spec.1.1.comp (by fun_prop : ContinuousOn (fun t : ℝ => (u, t)) _)
    fun t ht => ⟨hu, (hW ht).1, (hW ht).2⟩) ?_
  show ContinuousOn (fun t => expTurn (v u) (v t)) W
  have hvc : ContinuousOn v W := hL.cont.mono fun t ht => (hW ht).1
  have hd : ContinuousOn (fun t => v t - v u) W := hvc.sub continuousOn_const
  have hne : ∀ t ∈ W, v t - v u ≠ 0 := fun t ht he =>
    (ne_of_gt (hW ht).2) (hL.inj (hW ht).1 hu (sub_eq_zero.1 he))
  simp only [expTurn_eq]
  refine continuousOn_const.add (Complex.continuousOn_arg.comp ?_ fun t ht =>
    Complex.mem_slitPlane_iff.2 (Or.inl (hε _ _ (hs t ht))))
  refine (((Complex.continuous_exp.comp_continuousOn hd).sub (continuousOn_const (c := (1 : ℂ)))).div hd hne).congr
    fun t ht => ?_
  show N4_2.dd Complex.exp (v t - v u) 0 = (Complex.exp (v t - v u) - 1) / (v t - v u)
  unfold N4_2.dd
  rw [ite_eq_right (hne t ht)]; simp

/-- If the position converges to a point different from the seed, the logarithmic path is Cauchy. -/
theorem log_cauchy {V : Window} {γ : Ray} (h : Nice V γ) {w : ℂ} (hw : w ≠ 0)
    (hl : Tendsto (posAt V γ) (late (Alive V γ)) (𝓝 w)) {ε : ℝ} (hε : 0 < ε) :
    ∃ c ∈ Alive V γ, ∀ t ∈ Alive V γ, ∀ u ∈ Alive V γ, c < t → c < u →
      ‖(deck 0 ∘ Ray.logPath V γ) t - (deck 0 ∘ Ray.logPath V γ) u‖ < ε := by
  have hL := h.logArc 0
  have hw' := h.fine.walks
  have hne : (Alive V γ).Nonempty := ⟨_, N25_6Fin.endTime_alive 0⟩
  have h1 : Tendsto (fun t => posAt V γ t / w) (late (Alive V γ)) (𝓝 1) := by
    have := hl.div_const w; rwa [div_self hw] at this
  have h2 : Tendsto (fun t => Complex.log (posAt V γ t / w)) (late (Alive V γ)) (𝓝 0) := by
    have := (continuousAt_clog Complex.one_mem_slitPlane).tendsto.comp h1
    rwa [Complex.log_one] at this
  have h3 := (h1.eventually (Complex.isOpen_slitPlane.mem_nhds Complex.one_mem_slitPlane)).and
    (h2.eventually (ball_mem_nhds 0 (half_pos hε)))
  obtain ⟨c, hc, h4⟩ := (late_iff (N28_2Fin.isOpen_alive hw') (fun t ht => low_alive ht) hne).1 h3
  refine ⟨c, hc, ?_⟩
  set v := deck 0 ∘ Ray.logPath V γ with hv
  have hexp : ∀ t ∈ Alive V γ, Complex.exp (v t) = posAt V γ t := fun t ht => by
    have hv0 : v t = Ray.logPath V γ t := by simp [hv, deck]
    rw [hv0]; exact hw'.exp_logPath ht (h.fine.ne_zero ht)
  let g : ℝ → ℂ := fun t => v t - Complex.log (posAt V γ t / w) - Complex.log w
  have hS : IsPreconnected (Alive V γ ∩ Ioi (c : ℝ)) :=
    (N25_6Fin.ordConnected_alive.inter ordConnected_Ioi).isPreconnected
  have hgc : ContinuousOn g (Alive V γ ∩ Ioi (c : ℝ)) := by
    refine ((hL.cont.mono inter_subset_left).sub (ContinuousOn.clog ?_ fun t ht => (h4 t ht.1 ht.2).1)).sub
      continuousOn_const
    have hp : ContinuousOn (posAt V γ) (Alive V γ ∩ Ioi (c : ℝ)) := fun t ht =>
      (hw'.continuousAt_pos ht.1).continuousWithinAt
    exact hp.div_const w
  have hge : ∀ t ∈ Alive V γ ∩ Ioi (c : ℝ), Complex.exp (g t) = 1 := fun t ht => by
    have h5 := h.fine.ne_zero ht.1
    show Complex.exp (v t - Complex.log (posAt V γ t / w) - Complex.log w) = 1
    rw [Complex.exp_sub, Complex.exp_sub, hexp t ht.1, Complex.exp_log (div_ne_zero h5 hw), Complex.exp_log hw]
    field_simp
  have hgk : ∀ t ∈ Alive V γ ∩ Ioi (c : ℝ), ∃ n : ℤ, g t = n * (2 * π * Complex.I) := fun t ht =>
    Complex.exp_eq_one_iff.1 (hge t ht)
  have hconst : ∀ t ∈ Alive V γ ∩ Ioi (c : ℝ), ∀ u ∈ Alive V γ ∩ Ioi (c : ℝ), g t = g u := by
    intro t ht u hu
    have h6 := N29_1.connected_turn_constant hS (Complex.continuous_im.comp_continuousOn hgc) (fun r hr => by
      obtain ⟨n, hn⟩ := hgk r hr
      exact ⟨n, by show (g r).im = _; rw [hn]; simp [fullTurn]⟩) ht hu
    obtain ⟨n, hn⟩ := hgk t ht
    obtain ⟨m, hm⟩ := hgk u hu
    exact Complex.ext (by rw [hn, hm]; simp) h6
  intro t ht u hu hct hcu
  have h7 := hconst t ⟨ht, hct⟩ u ⟨hu, hcu⟩
  have h8 : v t - v u = Complex.log (posAt V γ t / w) - Complex.log (posAt V γ u / w) := by
    have : v t - Complex.log (posAt V γ t / w) - Complex.log w =
      v u - Complex.log (posAt V γ u / w) - Complex.log w := h7
    linear_combination this
  rw [h8]
  have h9 := mem_ball_zero_iff.1 (h4 t ht hct).2
  have h10 := mem_ball_zero_iff.1 (h4 u hu hcu).2
  calc _ ≤ _ := norm_sub_le _ _
    _ < ε := by linarith

end IGBlueprint.Lib.N27_1Fin
