import IGBlueprint.Lib.N15_5FinRigid

/-!
# Node 15.5: reflection and exchange in the half-plane

**`n15_5_of`**: the exact statement of node 15.5, from the exact statement of node 3.2 (reversal of the
adjacent-force chord) and the exact statement of Yu's Proposition 2.1 (the literature input of node
5.3). Nodes 2.1, 2.5, 4.1, 5.1, 5.2 and 15.4 enter through their finished proofs.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace IGBlueprint.Lib.N15_5Fin

open IGBlueprint IGBlueprint.Lib.N3_2 IGBlueprint.Lib.N5_3Fin

section Plane

variable {k r : ℝ} {μ : Measure Arms}

/-- The pocket of the right arm at `-1` has the whole left axis as its base. -/
theorem plane_pocket (hk : flowing k) (hr : r ∈ Ioc (-2) (-k / 2)) (h : PlaneArms k r μ) :
    ∀ᵐ a ∂μ, (incident a.2 (-1)).ofChord a.2 ∧
      (incident a.2 (-1)).base = Side.left.physicalRay := by
  have h1 := open_ae hk hr
  rw [← h.2.1.2] at h1
  filter_upwards [ae_of_ae_map measurable_snd.aemeasurable h1] with a ha
  have hp : N9_8.ispec a.2 (Side.left).sign (incident a.2 (-1)) := ha.spec
  have hs := spec_side hp
  refine ⟨hp.1, Subset.antisymm ?_ ?_⟩
  · have := hp.1.2.2.2.2.2.1
    rwa [hs] at this
  · rintro _ ⟨x, hx, rfl⟩
    exact whole_base hp.1 (by rw [hs]; exact ha.2.2) x (by rw [hs]; exact hx)

/-- **Existence and uniqueness of the pair.** -/
theorem plane_unique (hk : flowing k) (hk2 : 2 < k)
    (h32 : backwards (adjLaw k (k - 4) r) = inChart exchange (adjLaw k r (k - 4)))
    (hr : r ∈ Ioc (-2) (-k / 2)) : ∃! μ, PlaneArms k r μ := by
  have hsw : ∀ ν : Measure (Curve × Curve), (ν.map Prod.swap).map Prod.swap = ν := fun ν => by
    rw [Measure.map_map measurable_swap measurable_swap]
    simp
  refine ⟨(glued .left (adjLaw k (-2 - r) r) (adjLaw k r (k - 4))).map Prod.swap,
    (plane_iff hk hk2 h32 hr).2 (hsw _), fun ν hν => ?_⟩
  rw [← (plane_iff hk hk2 h32 hr).1 hν, hsw]

/-- **The pair is symmetric at the weight `-k/2`.** -/
theorem plane_symmetric (hYu : YuStatement) (hk : flowing k) (hk2 : 2 < k)
    (h32 : backwards (adjLaw k (k - 4) r) = inChart exchange (adjLaw k r (k - 4)))
    (hr : r = -k / 2) (h : PlaneArms k r μ) : μ.map exchangeArms = μ := by
  have hk4 := hk.2
  have hr0 : -2 < r := by linarith
  have hI : r ∈ Ioc (-2) (-k / 2) := ⟨hr0, hr.le⟩
  have hm : -2 < k - 4 := by linarith
  have e : r + (k - 4) + 2 = -2 - r := by linarith
  have ha : avoid k ≤ -2 - r := by
    show k / 2 - 2 ≤ -2 - r
    linarith
  obtain ⟨J, -, j2, j3⟩ := exists_glued hYu (a := r) (b := r) (m := k - 4) hk hr0 hr0 hm
    (by rw [e]; exact ha)
  rw [e] at j2 j3
  have hJ : PlaneArms k r J := (plane_iff hk hk2 h32 hI).2 j2
  have hμ : μ = J := (plane_unique hk hk2 h32 hI).unique h hJ
  have hJ' : PlaneArms k r (J.map exchangeArms) := by
    refine (plane_iff hk hk2 h32 hI).2 ?_
    rw [Measure.map_map measurable_swap measurable_exchangeArms]
    have hg := glued_mirror (k := k) (a := r) (b := -2 - r) (a' := k - 4) (b' := r) hk hr0
      (by linarith) ha hm hr0
    rw [← j3 ha] at hg
    exact hg
  rw [hμ]
  exact (plane_unique hk hk2 h32 hI).unique hJ' hJ

end Plane

/-- **Node 15.5, from the exact statements of node 3.2 and of Yu's Proposition 2.1.** -/
theorem n15_5_of
    (h32 : ∀ (k a b : ℝ) (_ : flowing k) (_ : -2 < a) (_ : -2 < b), AdjacentReversal k a b)
    (hYu : ∀ (k ρ : ℝ) (_ : flowing k) (w : Word) (_ : w.ordered)
      (_ : w.left.Pairwise (fun a b => b.1 < a.1)) (_ : w.right.Pairwise (fun a b => a.1 < b.1))
      (αL αR : ℝ → ℝ) (_ : -2 < ρ)
      (_ : ∀ s r, 0 ≤ r → -2 < w.cum s r)
      (_ : ∀ s r, 0 ≤ r → -2 < (YuWays.tildeWord w ρ).cum s r)
      (A B : Set Curve) (_ : MeasurableSet A) (_ : MeasurableSet B),
      YuWays.firstWay k ρ w αL αR A B = YuWays.thirdWay k ρ w αL αR A B ∧
        YuWays.secondWay k ρ w αL αR A B = YuWays.thirdWay k ρ w αL αR A B)
    (K : ℝ) (hK : narrow K) (r : ℝ) (hr : r ∈ Ioc (-2) (-dual K/2)) :
    let k := dual K
    (∃! μ, PlaneArms k r μ) ∧
    ∀ μ, PlaneArms k r μ →
      (∀ᵐ a ∂μ, let D₀ := incident a.2 (-1)
        D₀.ofChord a.2 ∧ D₀.base = Side.left.physicalRay) ∧
      (r = -k/2 → μ.map exchangeArms = μ) ∧
      ∀ r' ∈ Ioc (-2) (-k/2), PlaneArms k r' (μ.map exchangeArms) ↔ r = -k/2 ∧ r' = r := by
  intro k
  have hK0 : 0 < K := by linarith [hK.1]
  have hk2 : 2 < k := (lt_div_iff₀ hK0).2 (by linarith [hK.2])
  have hk4 : k < 4 := (div_lt_iff₀ hK0).2 (by linarith [hK.1])
  have hk : flowing k := ⟨by linarith, hk4⟩
  have hrev : ∀ r : ℝ, -2 < r →
      backwards (adjLaw k (k - 4) r) = inChart exchange (adjLaw k r (k - 4)) :=
    fun r hr => (h32 k (k - 4) r hk (by linarith) hr).1
  refine ⟨plane_unique hk hk2 (hrev r hr.1) hr, fun μ h => ⟨plane_pocket hk hr h, fun e =>
    plane_symmetric hYu hk hk2 (hrev r hr.1) e h, fun r' hr' => ⟨fun h' => ?_, ?_⟩⟩⟩
  · have e1 := rigid hYu hk hk2 (hrev r hr.1) hr hr' h h'
    have e2 : (μ.map exchangeArms).map exchangeArms = μ := by
      rw [Measure.map_map measurable_exchangeArms measurable_exchangeArms,
        exchange_involutive.comp_self, Measure.map_id]
    have e3 := rigid hYu hk hk2 (hrev r' hr'.1) hr' hr h' (by rw [e2]; exact h)
    exact ⟨e1, e3.trans e1.symm⟩
  · rintro ⟨e1, e2⟩
    rw [plane_symmetric hYu hk hk2 (hrev r hr.1) e1 h, e2]
    exact h

end IGBlueprint.Lib.N15_5Fin
