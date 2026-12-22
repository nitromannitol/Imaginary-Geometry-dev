import IGBlueprint.Lib.N27_1StopAgree
import IGBlueprint.Lib.N27_1CapInside

/-! Node 27.1 (board draft, igc-c2): **the cap-chain step for the exit ray.**

The exit ray `a = e.exitRay V` of a generated ray `e` is stopped, so the cap-chain identity
`CapChain.chainState_succ_of_stop` (stated for generated rays) does not apply to it directly. Here it
is transported through `e`:

* `lifted_absolute`: the lifted opening word at `s ≤ T` agrees for `e.absolute T` and `e`;
* `eta_mem_of_lt_exitTime`: a generated ray is in an open window `V ∋ 0` before its exit time;
* `cap_exit_le_exitTime_of_le`: for a stop `s ≤ exitTime V` whose cap chart maps the closed inner cap
  into `V`, the cap exit is attained by `exitTime V` (`CapInside`);
* `exitRay_chain_step`: the cap-chain step for `a = e.exitRay V`, with everything (lifted opening,
  cap chart, exit clock, decode identity) stated for the observed ray `a`. The only side condition is
  `τ n ≤ e.exitTime V`, which an `exitStop` gives.

Under the exit law, CandidateRep makes the exit coordinate a.s. such an `e.exitRay V`
(`CandidateAE.ae_exitJoint_of_rayLaw` with `ae_lift_canonical`). -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

namespace ExitChainStep

theorem lifted_absolute {e : PlaneRay} {T ρ s : ℝ} (hs : s ≤ T) :
    (e.absolute T).lifted ρ s = e.lifted ρ s := by
  unfold PlaneRay.lifted PlaneRay.V
  rw [StopAgree.absolute_U_of_le hs, StopAgree.absolute_X_of_le hs]

/-- A generated ray is in an open window containing `0` before its exit time. -/
theorem eta_mem_of_lt_exitTime {e : PlaneRay} (hg : e.generated) {V : Window} (hV0 : 0 ∈ points V)
    {u : ℝ} (hu : u < e.exitTime V) : e.η u ∈ points V := by
  have hbd : BddBelow {t | e.η t ∉ points V} := by
    obtain ⟨a, ha⟩ := eventually_atBot.1 ((hg 0).1.eventually (V.isOpen.mem_nhds hV0))
    exact ⟨a, fun t ht => le_of_not_ge fun h => ht (ha t h)⟩
  by_contra hn
  exact hu.not_ge (csInf_le hbd hn)

/-- **The cap exit is attained by the window exit**, for a stop `s ≤ exitTime V`. -/
theorem cap_exit_le_exitTime_of_le {e : PlaneRay} (hg : e.generated) (o : Opening)
    (hz : 0 < o.z.im) (N : Nest) (hN : N.inner.valid) {V : Window} (hV0 : 0 ∈ points V)
    (hb : Bornology.IsBounded (points V)) {s : ℝ} (h0 : (e.inward s).tip 0 = cis o.a.w)
    (hmaps : MapsTo (localCoord (e.inv s) ∘ o.f) (closure (points N.inner.inside)) (points V))
    (hs : s ≤ e.exitTime V) :
    s + (o.exitClock N (e.inward s) : ℝ) ≤ e.exitTime V := by
  refine CapInside.cap_exit_le_exitTime hg o hz N hN hV0 hb h0 hmaps fun u hu => ?_
  rcases lt_or_eq_of_le hu with hlt | heq
  · exact eta_mem_of_lt_exitTime hg hV0 (lt_of_lt_of_le hlt hs)
  · have h1 := CapInside.eta_mem_of_cap hg o hz N hN h0 hmaps (t := 0) (zero_le)
    rw [heq]
    simpa using h1

/-- **The cap-chain step for the exit ray** `e.exitRay V` of a generated ray `e`. All the data are
read from the observed ray `e.exitRay V`; the stop need only satisfy `τ n ≤ e.exitTime V`. -/
theorem exitRay_chain_step {U W : Window} (E : Curve → ℂ → ℂ) (g : Curve → ℂ → ℝ)
    (D : Fld W → Curve) {R : ℝ} {F : Curve → C(pt '' {w : ℂ | 0 ≤ w.im ∧ ‖w‖ ≤ R}, Sph)}
    (o : Opening) (hz : 0 < o.z.im) (N : Nest) (hN : N.inner.valid)
    (hR : ∀ x ∈ closure (points N.inner.inside), ‖x‖ ≤ R)
    (hzN : o.z ∉ closure (points N.inner.inside))
    (hFe : ∀ (e : PlaneRay), e.generated → ∀ (s : ℝ) (c : Curve), c.trace = pt '' e.trace s →
        c.run 0 = pt 0 → ∀ x : pt '' {w : ℂ | 0 ≤ w.im ∧ ‖w‖ ≤ R},
          F c x = e.inv s (pt (o.f (value (x : Sph)))))
    {e : PlaneRay} (hg : e.generated) {V : Window} (hV0 : 0 ∈ points V)
    (hb : Bornology.IsBounded (points V)) {τ : ℕ → ℝ} (hτ : ∀ n, τ n ≤ τ (n + 1)) (n : ℕ) (ρ : ℝ)
    (ho : o.a = (e.exitRay V).lifted ρ (τ n))
    (hmaps : MapsTo (localCoord ((e.exitRay V).inv (τ n)) ∘ o.f) (closure (points N.inner.inside))
      (points V))
    (hsT : τ n ≤ e.exitTime V)
    (hnext : τ (n + 1) = τ n + (o.exitClock N ((e.exitRay V).inward (τ n)) : ℝ)) (h : Fld U)
    (hD : D (pullAdd W (E (CapStepState.chainState (e.exitRay V) τ n))
        (g (CapStepState.chainState (e.exitRay V) τ n)) h) =
      o.toEdge N ((e.exitRay V).inward (τ n))) :
    CapStepState.chainState (e.exitRay V) τ (n + 1) =
      capStepDecoder (U := U) E g D F (h, CapStepState.chainState (e.exitRay V) τ n) := by
  have ho' : o.a = e.lifted ρ (τ n) := by
    rw [ho]
    exact lifted_absolute hsT
  have hmaps' : MapsTo (localCoord (e.inv (τ n)) ∘ o.f) (closure (points N.inner.inside))
      (points V) := by
    rw [← StopAgree.inv_absolute (T := e.exitTime V) hsT]
    exact hmaps
  have h0 : (e.inward (τ n)).tip 0 = cis o.a.w := by
    rw [ho']
    exact CapExit.inward_tip_zero hg (τ n) ρ
  obtain ⟨hW, hv, hl⟩ := MapBack.inward_good_at hg (τ n)
  have hmem := CapExit.exit_mem o hz N hN hv hl hW h0 hzN
  have hc := cap_exit_le_exitTime_of_le hg o hz N hN hV0 hb h0 hmaps' hsT
  have hclk := StopAgree.exitClock_absolute (T := e.exitTime V) o N hmem hc
  have hnext' : τ (n + 1) = τ n + (o.exitClock N (e.inward (τ n)) : ℝ) := by
    rw [hnext]
    exact congrArg (fun c : ℝ≥0 => τ n + (c : ℝ)) hclk
  have hT : τ (n + 1) ≤ e.exitTime V := by
    rw [hnext']
    exact hc
  exact StopAgree.chainState_succ_absolute (T := e.exitTime V) E g D o hz N hN hR hzN hFe hg hτ n ρ
    ho' hnext' hT h hD

end ExitChainStep

end IGBlueprint.Lib.N27_1
