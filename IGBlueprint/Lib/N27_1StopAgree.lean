import IGBlueprint.Lib.N27_1CapChain
import IGBlueprint.Lib.N27_1CurveSplit
import IGBlueprint.Lib.N27_1TipRead
import IGBlueprint.Lib.N21_2LaterPast

/-! Node 27.1 (board draft, igc-c2): **a ray and its stop at `T` agree on everything the cap chain
reads before `T`.**

Exit rays are `e.absolute T` (stopped, not generated). With `CandidateAE` the generated ray `e`
behind them is available, and the cap chain lemmas (`CapChain`, `MapBack`, `CapExit`) are proved for
generated rays. This file transports them:

* `absolute_eta_of_le`, `absolute_U_of_le`, `eqOn_eta`: the stopped ray agrees with `e` on `Iic T`;
* `prefixTo_absolute`, `portion_absolute`, `chainState_absolute`: prefix curves, portions and the
  chain state agree for stops `≤ T`;
* `inv_absolute`, `w_absolute`, `chartTerm_absolute`: exterior maps, tip angles and chart terms at
  `s ≤ T` (they read only `trace s`);
* `inward_W_absolute`, `inward_tip_absolute`: the inward radial drivers and tips agree while
  `s + t ≤ T` (Lib `N21_2.radialTip_congr_prefix`);
* `exitClock_absolute`, `toEdge_absolute`, `fromExit_absolute`: when the cap exit of `e` from `s` is
  attained before `T`, the stopped ray has the same exit clock, edge curve and `fromExit` read;
* `chainState_succ_absolute`: the cap-chain step (`CapChain.chainState_succ_of_stop`) for the stopped
  ray `e.absolute T`, as long as the next stop is `≤ T`. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

namespace StopAgree

variable {e : PlaneRay} {T : ℝ}

theorem absolute_eta_of_le {u : ℝ} (hu : u ≤ T) : (e.absolute T).η u = e.η u := by
  show e.η (min T u) = e.η u
  rw [min_eq_right hu]

theorem absolute_U_of_le {u : ℝ} (hu : u ≤ T) : (e.absolute T).U u = e.U u := by
  show e.U (min T u) = e.U u
  rw [min_eq_right hu]

theorem absolute_X_of_le {u : ℝ} (hu : u ≤ T) : (e.absolute T).X u = e.X u := by
  show e.X (min T u) = e.X u
  rw [min_eq_right hu]

theorem eqOn_eta (e : PlaneRay) (T : ℝ) : EqOn (e.absolute T).η e.η (Iic T) :=
  fun _ hu => absolute_eta_of_le hu

theorem prefixTo_absolute {s : ℝ} (hs : s ≤ T) : (e.absolute T).prefixTo s = e.prefixTo s := by
  unfold PlaneRay.prefixTo
  apply CurveSplit.ofFun_congr_I
  intro u
  by_cases h : (u : ℝ) ≤ 0
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h, absolute_eta_of_le]
    have hpos : 0 < (u : ℝ) := lt_of_not_ge h
    have hlog : Real.log u ≤ 0 := Real.log_nonpos hpos.le u.2.2
    linarith

theorem portion_absolute {s t : ℝ} (hst : s ≤ t) (ht : t ≤ T) :
    (e.absolute T).portion s t = e.portion s t := by
  unfold PlaneRay.portion
  apply CurveSplit.ofFun_congr_I
  intro u
  rw [absolute_eta_of_le]
  have h1 : (t - s) * (u : ℝ) ≤ (t - s) * 1 :=
    mul_le_mul_of_nonneg_left u.2.2 (by linarith)
  linarith

theorem chainState_absolute {τ : ℕ → ℝ} (hτ : ∀ n, τ n ≤ τ (n + 1)) {n : ℕ} (hn : τ n ≤ T) :
    CapStepState.chainState (e.absolute T) τ n = CapStepState.chainState e τ n := by
  induction n with
  | zero => exact prefixTo_absolute hn
  | succ k ih =>
    have hk : τ k ≤ T := (hτ k).trans hn
    simp only [CapStepState.chainState]
    rw [ih hk, portion_absolute (hτ k) hn]

theorem inv_absolute {s : ℝ} (hs : s ≤ T) : (e.absolute T).inv s = e.inv s :=
  TipRead.inv_congr ((eqOn_eta e T).mono (Iic_subset_Iic.2 hs))

theorem trace_absolute {s : ℝ} (hs : s ≤ T) : (e.absolute T).trace s = e.trace s :=
  TipRead.trace_congr ((eqOn_eta e T).mono (Iic_subset_Iic.2 hs))

theorem w_absolute {s : ℝ} (hs : s ≤ T) : (e.absolute T).w s = e.w s := by
  unfold PlaneRay.w
  rw [absolute_U_of_le hs]

/-- The chart term at `s` reads only `trace s`. -/
theorem chartTerm_congr {e e' : PlaneRay} (p : Seed) {s : ℝ} (htr : e.trace s = e'.trace s) :
    e.chartTerm p s = e'.chartTerm p s := by
  have hext : e.exterior s = e'.exterior s := by
    unfold PlaneRay.exterior PlaneRay.domain
    rw [htr]
  have hj : e.jCoord s = e'.jCoord s := by
    unfold PlaneRay.jCoord PlaneRay.j PlaneRay.inv
    rw [htr]
  have hlog : ∀ f : ℂ → ℂ, e.extLog s f = e'.extLog s f := by
    intro f
    unfold PlaneRay.extLog
    rw [hext]
  unfold PlaneRay.chartTerm
  simp only [hj, hlog]

theorem chartTerm_absolute (p : Seed) {s : ℝ} (hs : s ≤ T) :
    (e.absolute T).chartTerm p s = e.chartTerm p s :=
  chartTerm_congr p (trace_absolute hs)

theorem inward_W_absolute {s : ℝ} {t : ℝ≥0} (hst : s + t ≤ T) :
    ((e.absolute T).inward s).W t = (e.inward s).W t := by
  have hs : s ≤ T := le_trans (le_add_of_nonneg_right t.2) hst
  show (e.absolute T).w s - ((e.absolute T).U (s + t) - (e.absolute T).U s) =
    e.w s - (e.U (s + t) - e.U s)
  rw [w_absolute hs, absolute_U_of_le hst, absolute_U_of_le hs]

theorem inward_tip_absolute {s : ℝ} {t : ℝ≥0} (hst : s + t ≤ T) :
    ((e.absolute T).inward s).tip t = (e.inward s).tip t :=
  N21_2.radialTip_congr_prefix fun t' ht' => by
    have h' : (t' : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.2 ht'
    exact inward_W_absolute (by linarith)

/-- **The cap exit clock of the stopped ray**, when the exit of `e` is attained before `T`. -/
theorem exitClock_absolute (o : Opening) (N : Nest) {s : ℝ}
    (hmem : pt (o.inv ((e.inward s).tip (o.exitClock N (e.inward s)))) ∈ N.inner.edge.trace)
    (hc : s + (o.exitClock N (e.inward s) : ℝ) ≤ T) :
    o.exitClock N ((e.absolute T).inward s) = o.exitClock N (e.inward s) := by
  set c := o.exitClock N (e.inward s) with hcdef
  have hcA : c ∈ {t : ℝ≥0 | pt (o.inv (((e.absolute T).inward s).tip t)) ∈ N.inner.edge.trace} := by
    show pt (o.inv (((e.absolute T).inward s).tip c)) ∈ N.inner.edge.trace
    rw [inward_tip_absolute hc]
    exact hmem
  have hlow : ∀ t ∈ {t : ℝ≥0 | pt (o.inv (((e.absolute T).inward s).tip t)) ∈ N.inner.edge.trace},
      c ≤ t := by
    intro t ht
    by_contra hlt
    push_neg at hlt
    have htT : s + (t : ℝ) ≤ T := by
      have : (t : ℝ) ≤ (c : ℝ) := NNReal.coe_le_coe.2 hlt.le
      linarith
    have htB : t ∈ {t : ℝ≥0 | pt (o.inv ((e.inward s).tip t)) ∈ N.inner.edge.trace} := by
      show pt (o.inv ((e.inward s).tip t)) ∈ N.inner.edge.trace
      rw [← inward_tip_absolute htT]
      exact ht
    have : c ≤ t := csInf_le (OrderBot.bddBelow _) htB
    exact absurd hlt (not_lt.2 this)
  show sInf {t : ℝ≥0 | pt (o.inv (((e.absolute T).inward s).tip t)) ∈ N.inner.edge.trace} = c
  exact le_antisymm (csInf_le (OrderBot.bddBelow _) hcA) (le_csInf ⟨c, hcA⟩ hlow)

theorem toEdge_absolute (o : Opening) (N : Nest) {s : ℝ}
    (hmem : pt (o.inv ((e.inward s).tip (o.exitClock N (e.inward s)))) ∈ N.inner.edge.trace)
    (hc : s + (o.exitClock N (e.inward s) : ℝ) ≤ T) :
    o.toEdge N ((e.absolute T).inward s) = o.toEdge N (e.inward s) := by
  have hclk := exitClock_absolute o N hmem hc
  unfold Opening.toEdge
  rw [hclk]
  apply CurveSplit.ofFun_congr_I
  intro u
  rw [inward_tip_absolute]
  have hc0 : (0 : ℝ) ≤ (o.exitClock N (e.inward s) : ℝ) := NNReal.coe_nonneg _
  have hu : ((o.exitClock N (e.inward s) : ℝ) * (u : ℝ)) ≤ (o.exitClock N (e.inward s) : ℝ) := by
    have := mul_le_mul_of_nonneg_left u.2.2 hc0
    linarith
  rw [Real.coe_toNNReal _ (mul_nonneg hc0 u.2.1)]
  linarith

/-- **The cap read of the stopped ray** equals that of `e`, when the exit is attained before `T`. -/
theorem fromExit_absolute {U : Window} (o : Opening) (N : Nest) (p : Seed) {s : ℝ} (hs : s ≤ T)
    (hmem : pt (o.inv ((e.inward s).tip (o.exitClock N (e.inward s)))) ∈ N.inner.edge.trace)
    (hc : s + (o.exitClock N (e.inward s) : ℝ) ≤ T) (h : Fld U) :
    o.fromExit N p s ((e.absolute T, h) : ExitPair U) = o.fromExit N p s ((e, h) : ExitPair U) := by
  have h1 := toEdge_absolute (e := e) o N hmem hc
  have h2 := inv_absolute (e := e) hs
  have h3 := chartTerm_absolute (e := e) p hs
  show (o.toEdge N ((e.absolute T).inward s), pullAdd N.middle.inside
      (localCoord ((e.absolute T).inv s) ∘ o.f) (fun z => o.windowTerm N p.q p.b z -
        (e.absolute T).chartTerm p s ((localCoord ((e.absolute T).inv s) ∘ o.f) z)) h) =
    (o.toEdge N (e.inward s), pullAdd N.middle.inside (localCoord (e.inv s) ∘ o.f)
      (fun z => o.windowTerm N p.q p.b z - e.chartTerm p s ((localCoord (e.inv s) ∘ o.f) z)) h)
  rw [h1, h2, h3]

/-- **The cap-chain step for the stopped ray.** Same data as `CapChain.chainState_succ_of_stop` for
the generated ray `e`; the decode identity is asked for the stopped ray `e.absolute T`, and the next
stop must be `≤ T`. -/
theorem chainState_succ_absolute {U W : Window} (E : Curve → ℂ → ℂ) (g : Curve → ℂ → ℝ)
    (D : Fld W → Curve) {R : ℝ} {F : Curve → C(pt '' {w : ℂ | 0 ≤ w.im ∧ ‖w‖ ≤ R}, Sph)}
    (o : Opening) (hz : 0 < o.z.im) (N : Nest) (hN : N.inner.valid)
    (hR : ∀ x ∈ closure (points N.inner.inside), ‖x‖ ≤ R)
    (hzN : o.z ∉ closure (points N.inner.inside))
    (hFe : ∀ (e : PlaneRay), e.generated → ∀ (s : ℝ) (c : Curve), c.trace = pt '' e.trace s →
        c.run 0 = pt 0 → ∀ x : pt '' {w : ℂ | 0 ≤ w.im ∧ ‖w‖ ≤ R},
          F c x = e.inv s (pt (o.f (value (x : Sph)))))
    (hg : e.generated) {τ : ℕ → ℝ} (hτ : ∀ n, τ n ≤ τ (n + 1)) (n : ℕ) (ρ : ℝ)
    (ho : o.a = e.lifted ρ (τ n))
    (hnext : τ (n + 1) = τ n + (o.exitClock N (e.inward (τ n)) : ℝ))
    (hT : τ (n + 1) ≤ T) (h : Fld U)
    (hD : D (pullAdd W (E (CapStepState.chainState (e.absolute T) τ n))
        (g (CapStepState.chainState (e.absolute T) τ n)) h) =
      o.toEdge N ((e.absolute T).inward (τ n))) :
    CapStepState.chainState (e.absolute T) τ (n + 1) =
      capStepDecoder (U := U) E g D F (h, CapStepState.chainState (e.absolute T) τ n) := by
  have hs : τ n ≤ T := (hτ n).trans hT
  obtain ⟨hW, hv, hl⟩ := MapBack.inward_good_at hg (τ n)
  have h0 : (e.inward (τ n)).tip 0 = cis o.a.w := by
    rw [ho]
    exact CapExit.inward_tip_zero hg (τ n) ρ
  have hmem := CapExit.exit_mem o hz N hN hv hl hW h0 hzN
  have hc : τ n + (o.exitClock N (e.inward (τ n)) : ℝ) ≤ T := hnext ▸ hT
  have hS := chainState_absolute (e := e) hτ hs
  have hS' := chainState_absolute (e := e) hτ hT
  rw [hS, toEdge_absolute o N hmem hc] at hD
  rw [hS', hS]
  exact CapChain.chainState_succ_of_stop E g D o hz N hN hR hzN hFe hg hτ n ρ ho hnext h hD

end StopAgree

end IGBlueprint.Lib.N27_1
