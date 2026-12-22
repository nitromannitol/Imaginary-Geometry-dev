import IGBlueprint.Lib.N27_1CapStep
import IGBlueprint.Lib.N27_1MapBackCode
import IGBlueprint.Lib.N27_1PrefixState

/-! # 27.1 board draft (igc-c2): the cap step on a valid prefix

On a valid prefix `c` at stop `s`, suppose the cap decoder reads the true opening-coordinate edge
curve `o.toEdge N (e.inward s)` (the a.s. decode of `OpeningWord.ae_decode_ray_select`). Then the
generic cap step of `CapStep.capStepDecoder` with the measurable map-back code of
`MapBack.exists_mapBack_code` appends exactly the ray portion from `s` to the exit `s + T`, and the
result is a valid prefix at `s + T` (`PrefixState.state_step`). This is the deterministic half of
the chain hypothesis `h1s` of `Route.positive_of_corridor_coupled_state`. Board only, not compiled
before the ticket after b65. -/

set_option autoImplicit false
noncomputable section

open Set

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

namespace CapStepState

/-- **The cap step on a valid prefix.** -/
theorem capStep_valid {U W : Window} {K : Set Sph} (E : Curve → ℂ → ℂ) (g : Curve → ℂ → ℝ)
    (D : Fld W → Curve) {F : Curve → C(K, Sph)} (o : Opening) (hz : 0 < o.z.im) (N : Nest)
    (hFe : ∀ (e : PlaneRay), e.generated → ∀ (s : ℝ) (c : Curve), c.trace = pt '' e.trace s →
        c.run 0 = pt 0 → ∀ x : K, F c x = e.inv s (pt (o.f (value (x : Sph)))))
    {e : PlaneRay} (hg : e.generated) (s : ℝ) {c : Curve} (hc : PrefixState.Inv e s c)
    (hne : ∀ t ≤ o.exitClock N (e.inward s), (e.inward s).tip t ≠ o.poleImage)
    (hK : ∀ u, MapBack.edgeRaw o N (e.inward s) (MapBack.continuous_inward_tip hg s) hne u ∈ K)
    (hL : 0 < Curve.clock (MapBack.edgeRaw o N (e.inward s) (MapBack.continuous_inward_tip hg s) hne) 1)
    (h : Fld U) (hD : D (pullAdd W (E c) (g c) h) = o.toEdge N (e.inward s)) :
    capStepDecoder (U := U) E g D F (h, c) =
        N1_1J.joinC (c, e.portion s (s + (o.exitClock N (e.inward s) : ℝ))) ∧
      PrefixState.Inv e (s + (o.exitClock N (e.inward s) : ℝ))
        (capStepDecoder (U := U) E g D F (h, c)) := by
  have hseg : Curve.ofRaw (N4_6RandomMap.rawImage (F c) (D (pullAdd W (E c) (g c) h))) =
      e.portion s (s + (o.exitClock N (e.inward s) : ℝ)) := by
    rw [hD]
    exact MapBack.mapBack_code_portion o hz N hFe hg s hc.1 hc.2.1 hne hK hL
  have heq : capStepDecoder (U := U) E g D F (h, c) =
      N1_1J.joinC (c, e.portion s (s + (o.exitClock N (e.inward s) : ℝ))) := by
    show N1_1J.joinC (c, Curve.ofRaw (N4_6RandomMap.rawImage (F c) (D (pullAdd W (E c) (g c) h)))) = _
    rw [hseg]
  refine ⟨heq, ?_⟩
  rw [heq]
  exact PrefixState.state_step hg (le_add_of_nonneg_right NNReal.zero_le_coe) hc

/-- **The actual chain state**: the ray prefix at the first stop, then the ray portions between
consecutive stops appended one by one. -/
def chainState (e : PlaneRay) (τ : ℕ → ℝ) : ℕ → Curve
  | 0 => e.prefixTo (τ 0)
  | n + 1 => N1_1J.joinC (chainState e τ n, e.portion (τ n) (τ (n + 1)))

/-- The actual chain state is a valid prefix at every stop. -/
theorem inv_chainState {e : PlaneRay} (hg : e.generated) {τ : ℕ → ℝ} (hτ : ∀ n, τ n ≤ τ (n + 1)) :
    ∀ n, PrefixState.Inv e (τ n) (chainState e τ n)
  | 0 => PrefixState.inv_prefixTo hg (τ 0)
  | n + 1 => PrefixState.state_step hg (hτ n) (inv_chainState hg hτ n)

/-- **The chain identity at one cap** (the pointwise content of `h1s`). If the next stop is the
exit of the cap and the cap decoder reads the true edge curve at the current state, the next
actual state is the cap step of the current one. -/
theorem chainState_succ {U W : Window} {K : Set Sph} (E : Curve → ℂ → ℂ) (g : Curve → ℂ → ℝ)
    (D : Fld W → Curve) {F : Curve → C(K, Sph)} (o : Opening) (hz : 0 < o.z.im) (N : Nest)
    (hFe : ∀ (e : PlaneRay), e.generated → ∀ (s : ℝ) (c : Curve), c.trace = pt '' e.trace s →
        c.run 0 = pt 0 → ∀ x : K, F c x = e.inv s (pt (o.f (value (x : Sph)))))
    {e : PlaneRay} (hg : e.generated) {τ : ℕ → ℝ} (hτ : ∀ n, τ n ≤ τ (n + 1)) (n : ℕ)
    (hnext : τ (n + 1) = τ n + (o.exitClock N (e.inward (τ n)) : ℝ))
    (hne : ∀ t ≤ o.exitClock N (e.inward (τ n)), (e.inward (τ n)).tip t ≠ o.poleImage)
    (hK : ∀ u, MapBack.edgeRaw o N (e.inward (τ n)) (MapBack.continuous_inward_tip hg (τ n)) hne u ∈ K)
    (hL : 0 < Curve.clock
      (MapBack.edgeRaw o N (e.inward (τ n)) (MapBack.continuous_inward_tip hg (τ n)) hne) 1)
    (h : Fld U) (hD : D (pullAdd W (E (chainState e τ n)) (g (chainState e τ n)) h) =
      o.toEdge N (e.inward (τ n))) :
    chainState e τ (n + 1) = capStepDecoder (U := U) E g D F (h, chainState e τ n) := by
  have hv := capStep_valid E g D o hz N hFe hg (τ n) (inv_chainState hg hτ n) hne hK hL h hD
  rw [hv.1]
  show N1_1J.joinC (chainState e τ n, e.portion (τ n) (τ (n + 1))) = _
  rw [hnext]

end CapStepState

end IGBlueprint.Lib.N27_1
