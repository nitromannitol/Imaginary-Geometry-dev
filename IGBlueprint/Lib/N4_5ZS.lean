import IGBlueprint.Lib.N4_5ZR
import InteractingSLE.GFF.LocalSets.SubdomainCov

/-! Split a test supported in a finite rational-ball cover into tests in the eligible pockets.
Each summand is indexed by a finite set of rational balls, independently of the chord. -/

set_option autoImplicit false

noncomputable section

open Set
open scoped BigOperators Classical

namespace IGBlueprint.Lib.N4_5ZS

open IGBlueprint IGBlueprint.Lib.N4_5ZR

local notation "BallCode" => ℚ × ℚ × ℚ

/-- The indicator cut by a finite rational-ball union, when it is still a test. -/
def cut (Φ : HTest) (s : Finset BallCode) : HTest := by
  classical
  exact if h : ∃ ψ : HTest, (ψ : ℂ → ℝ) = (ob s).indicator Φ then h.choose else 0

theorem cut_eq_indicator (Φ : HTest) {s : Finset BallCode} {V : Set ℂ}
    (hV : IsOpen (V \ ob s)) (hΦ : tsupport Φ ⊆ V) :
    (cut Φ s : ℂ → ℝ) = (ob s).indicator Φ := by
  have hc := InteractingSLE.LocalSets.indicator_mem_zeroSpace (isOpen_ob s) hV
    ⟨Φ.contDiff, Φ.hasCompactSupport, hΦ⟩
  have hsub : tsupport ((ob s).indicator (Φ : ℂ → ℝ)) ⊆ hWin :=
    (closure_mono InteractingSLE.LocalSets.support_indicator_subset').trans Φ.tsupport_subset
  have h : ∃ ψ : HTest, (ψ : ℂ → ℝ) = (ob s).indicator Φ :=
    ⟨⟨_, hc.1, hc.2.1, hsub⟩, rfl⟩
  rw [cut, dite_eq_left h]
  exact h.choose_spec

/-- The union of balls whose centers lie in a fixed component cuts out that component from the
original union. Positive-radius balls suffice since the other balls are empty. -/
private theorem cluster_eq {A : Set ℂ} {s : Finset BallCode} (hs : ob s ⊆ A) (x : ℂ) :
    ob (s.filter fun q => 0 < (q.2.2 : ℝ) ∧
      connectedComponentIn A (ctr q) = connectedComponentIn A x) =
      ob s ∩ connectedComponentIn A x := by
  classical
  ext z
  constructor
  · intro hz
    obtain ⟨q, hq, hzq⟩ := mem_iUnion₂.1 hz
    obtain ⟨hqs, hqr, hqx⟩ := Finset.mem_filter.1 hq
    have hb : Metric.ball (ctr q) (q.2.2 : ℝ) ⊆ ob s :=
      fun _ hy => mem_iUnion₂.2 ⟨q, hqs, hy⟩
    have hcomp := Metric.isPreconnected_ball.subset_connectedComponentIn
      (Metric.mem_ball_self hqr) (hb.trans hs)
    exact ⟨hb hzq, hqx ▸ hcomp hzq⟩
  · rintro ⟨hz, hzx⟩
    obtain ⟨q, hq, hzq⟩ := mem_iUnion₂.1 hz
    have hqr := dist_nonneg.trans_lt (Metric.mem_ball.1 hzq)
    have hb : Metric.ball (ctr q) (q.2.2 : ℝ) ⊆ ob s :=
      fun _ hy => mem_iUnion₂.2 ⟨q, hq, hy⟩
    have hzq' := Metric.isPreconnected_ball.subset_connectedComponentIn
      (Metric.mem_ball_self hqr) (hb.trans hs) hzq
    have hqx : connectedComponentIn A (ctr q) = connectedComponentIn A x :=
      (connectedComponentIn_eq hzq').trans (connectedComponentIn_eq hzx).symm
    exact mem_iUnion₂.2 ⟨q, Finset.mem_filter.2 ⟨hq, hqr, hqx⟩, hzq⟩

/-- A test on a finite ball cover inside the eligible union is a finite sum of fixed cuts, each
supported in a single eligible pocket. -/
theorem exists_sum_cut {w : Word} {c : Curve} {s : Finset BallCode} (Φ : HTest)
    (hΦ : tsupport Φ ⊆ ob s) (hs : ob s ⊆ Vs w c) :
    ∃ d : Finset (Finset BallCode),
      (∀ U ∈ d, ∃ p : Pocket, p.eligible w c ∧ tsupport (cut Φ U) ⊆ points p.dom) ∧
      Φ = ∑ U ∈ d, cut Φ U := by
  classical
  let A := H \ c.finiteTrace
  let D := connectedComponentIn A
  let d := (s.filter fun q => 0 < (q.2.2 : ℝ)).image (D ∘ ctr)
  let t := fun U => s.filter fun q => 0 < (q.2.2 : ℝ) ∧ D (ctr q) = U
  have hsA : ob s ⊆ A := hs.trans (Vs_sub w c)
  have hctr : ∀ q ∈ s, 0 < (q.2.2 : ℝ) → ctr q ∈ ob s :=
    fun q hq hr => mem_iUnion₂.2 ⟨q, hq, Metric.mem_ball_self hr⟩
  have hpocket : ∀ U ∈ d, ∃ p : Pocket, p.eligible w c ∧ points p.dom = U := by
    intro U hU
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hU
    obtain ⟨hqs, hqr⟩ := Finset.mem_filter.1 hq
    obtain ⟨p, hp, hqp⟩ := mem_iUnion₂.1 (hs (hctr q hqs hqr))
    obtain ⟨x, -, hx⟩ := hp.1.2.2.2.1
    have hqx : ctr q ∈ D x := by
      rw [hx] at hqp
      exact hqp
    exact ⟨p, hp, hx.trans (connectedComponentIn_eq hqx)⟩
  have he : ∀ U ∈ d, ob (t U) = ob s ∩ U := by
    intro U hU
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hU
    exact cluster_eq hsA (ctr q)
  have hopen : ∀ U ∈ d, IsOpen (ob s \ ob (t U)) := by
    intro U hU
    obtain ⟨p, hp, rfl⟩ := hpocket U hU
    rw [he _ hU]
    have hdiff : ob s \ (ob s ∩ points p.dom) = ob s ∩ (Vs w c \ points p.dom) := by
      ext z
      constructor
      · rintro ⟨hz, hn⟩
        exact ⟨hz, hs hz, fun hpz => hn ⟨hz, hpz⟩⟩
      · exact fun hz => ⟨hz.1, fun hpz => hz.2.2 hpz.2⟩
    rw [hdiff]
    exact (isOpen_ob s).inter (isOpen_Vs_diff hp)
  have hcut : ∀ U ∈ d, (cut Φ (t U) : ℂ → ℝ) = (ob (t U)).indicator Φ :=
    fun U hU => cut_eq_indicator Φ (hopen U hU) hΦ
  have ht_inj : InjOn t (↑d : Set (Set ℂ)) := by
    intro U hU V _ hUV
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hU
    obtain ⟨hqs, hqr⟩ := Finset.mem_filter.1 hq
    have hqt : q ∈ t (D (ctr q)) := Finset.mem_filter.2 ⟨hqs, hqr, rfl⟩
    change t (D (ctr q)) = t V at hUV
    rw [hUV] at hqt
    exact (Finset.mem_filter.1 hqt).2.2
  refine ⟨d.image t, ?_, ?_⟩
  · intro T hT
    obtain ⟨U, hU, rfl⟩ := Finset.mem_image.1 hT
    obtain ⟨p, hp, e⟩ := hpocket U hU
    refine ⟨p, hp, ?_⟩
    rw [hcut U hU]
    refine (InteractingSLE.LocalSets.tsupport_indicator_subset
      (isOpen_ob (t U)) (hopen U hU) hΦ).trans ?_
    rw [he U hU, ← e]
    exact inter_subset_right
  · rw [Finset.sum_image ht_inj]
    ext z
    have ev : (∑ U ∈ d, cut Φ (t U)) z = ∑ U ∈ d, (cut Φ (t U)) z := by
      refine Finset.induction_on d (by simp) ?_
      intro U e hU ih
      simp [Finset.sum_insert hU, ih]
    rw [ev]
    by_cases hz : z ∈ ob s
    · obtain ⟨q, hq, hzq⟩ := mem_iUnion₂.1 hz
      have hqr := dist_nonneg.trans_lt (Metric.mem_ball.1 hzq)
      have hU : D (ctr q) ∈ d := Finset.mem_image.2
        ⟨q, Finset.mem_filter.2 ⟨hq, hqr⟩, rfl⟩
      have hzU : z ∈ ob (t (D (ctr q))) :=
        mem_iUnion₂.2 ⟨q, Finset.mem_filter.2 ⟨hq, hqr, rfl⟩, hzq⟩
      rw [Finset.sum_eq_single_of_mem _ hU, hcut _ hU, indicator_of_mem hzU]
      intro U hU' hne
      rw [hcut U hU']
      apply indicator_of_notMem
      intro hzU'
      obtain ⟨r, hr, e⟩ := Finset.mem_image.1 hU'
      subst U
      exact hne ((connectedComponentIn_eq ((he _ hU') ▸ hzU').2).trans
        (connectedComponentIn_eq ((he _ hU) ▸ hzU).2).symm)
    · rw [image_eq_zero_of_notMem_tsupport (fun h => hz (hΦ h))]
      symm
      refine Finset.sum_eq_zero fun U hU => ?_
      rw [hcut U hU, indicator_of_notMem fun hzU => hz ((he U hU ▸ hzU).1)]

end IGBlueprint.Lib.N4_5ZS
