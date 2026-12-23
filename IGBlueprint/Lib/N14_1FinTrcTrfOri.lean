import IGBlueprint.Lib.N14_1FinTrcTrfDefs

/-!
# The force at the origin

`cum_zero`: if two pairs of words have the same readings on a ray and the first words have the same force at the origin, then the
second words have.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N14_1FinTrc
open IGBlueprint IGBlueprint.Lib.N14_1FinTst

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

/-- Near the origin the readings are the force at the origin. -/
theorem cum_near (w : Word) (s : Side) : ∀ᶠ r in 𝓝 (0 : ℝ), 0 ≤ r → w.cum s r = w.cum s 0 := by
  have h : ∀ i : Fin (w.atSide s).length, ∀ᶠ r in 𝓝 (0 : ℝ), 0 ≤ r → (|((w.atSide s).get i).1| ≤ r ↔ |((w.atSide s).get i).1| ≤ 0) := by
    intro i
    by_cases h0 : ((w.atSide s).get i).1 = 0
    · exact .of_forall fun r hr => by rw [h0, abs_zero]; exact ⟨fun _ => le_rfl, fun _ => hr⟩
    · have h1 := abs_pos.2 h0
      filter_upwards [Iio_mem_nhds h1] with r hr _
      exact ⟨fun h => absurd h (not_le.2 hr), fun h => absurd h (not_le.2 h1)⟩
  filter_upwards [eventually_all.2 h] with r hr h0
  unfold Word.cum
  exact Finset.sum_congr rfl fun i _ => by simp only [hr i h0]

theorem cum_zero {s : Side} {X Z : Curve} {d d' b b' : ChordData} (h1 : OutS s X d) (h2 : OutS s Z d') (hf : d.f = b.f)
    (hf' : d'.f = b'.f) (e1 : SameS s d d') (e2 : SameS s b b') (h0 : d.w.cum s 0 = b.w.cum s 0) : d'.w.cum s 0 = b'.w.cum s 0 := by
  obtain ⟨U, hU, -⟩ := h1.strip
  obtain ⟨V, hV, hi⟩ := h2.strip
  have hc : ContinuousOn d.f (closure half) := hU.1.2
  have hc' : ContinuousOn d'.f (closure half) := hV.1.2
  have r0 : ∀ x : ℝ, realPt x ∈ closure half := fun x => N6_1.pt_mem_closure_half' (by simp)
  set t : ℕ → ℝ := fun n => s.sign * (1 / ((n : ℝ) + 1)) with ht
  have t1 : ∀ n, t n ∈ s.ray := fun n => by
    show 0 < s.sign * (s.sign * (1 / ((n : ℝ) + 1)))
    have : 0 < 1 / ((n : ℝ) + 1) := by positivity
    cases s <;> simp [Side.sign] <;> positivity
  have t2 : Tendsto t atTop (𝓝 0) := by
    have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ).const_mul s.sign
    rwa [mul_zero] at h
  have p1 : ∀ n, d.f (realPt (t n)) ∈ s.physicalRay := fun n => by
    rw [← h1.ray]; exact ⟨realPt (t n), ⟨t n, t1 n, rfl⟩, rfl⟩
  have key : ∀ n, ∃ x : ℝ, x ∈ s.ray ∧ d'.f (realPt x) = d.f (realPt (t n)) := fun n => by
    have := p1 n
    rw [← h2.ray] at this
    obtain ⟨_, ⟨x, hx, rfl⟩, e⟩ := this
    exact ⟨x, hx, e⟩
  choose x hx ex using key
  have l1 : Tendsto (fun n => d.f (realPt (t n))) atTop (𝓝 (pt 0)) := by
    have h3 : Tendsto (fun n => realPt (t n)) atTop (𝓝[closure half] (pt 0)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun n => r0 _⟩
      have : Continuous realPt := OnePoint.continuous_coe.comp Complex.continuous_ofReal
      have h := (this.tendsto 0).comp t2
      rwa [show realPt 0 = pt 0 by simp [realPt]] at h
    have h4 := (hc (pt 0) (by simpa [realPt] using r0 0)).tendsto.comp h3
    have h5 : d.f (pt 0) = pt 0 := hU.2.1
    rwa [h5] at h4
  have l2 : Tendsto (fun n => realPt (x n)) atTop (𝓝 (pt 0)) := by
    refine (isClosed_closure (s := (half : Set Sph))).isCompact.tendsto_nhds_of_unique_mapClusterPt
      (.of_forall fun n => r0 _) fun y hy hcl => ?_
    have h6 : MapClusterPt (d'.f y) atTop (fun n => d'.f (realPt (x n))) := by
      rw [mapClusterPt_iff_frequently] at hcl ⊢
      intro O hO
      have h8 := hc' y hy hO
      obtain ⟨W, hW, hWO⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 h8
      exact (hcl W hW).mono fun n hn => hWO ⟨hn, r0 _⟩
    simp only [ex] at h6
    have h9 : d'.f y = pt 0 := eq_of_nhds_neBot (NeBot.mono h6 (inf_le_inf_left _ l1))
    exact hi hy (by simpa [realPt] using r0 0) (h9.trans hV.2.1.symm)
  have l3 : Tendsto x atTop (𝓝 0) := by
    have h3 : Tendsto (fun n => ((x n : ℝ) : ℂ)) atTop (𝓝 0) := OnePoint.isOpenEmbedding_coe.tendsto_nhds_iff.2 l2
    have h := (Complex.continuous_re.tendsto 0).comp h3
    rwa [Complex.zero_re] at h
  have a1 : Tendsto (fun n => |t n|) atTop (𝓝 0) := by simpa using t2.abs
  have a2 : Tendsto (fun n => |x n|) atTop (𝓝 0) := by simpa using l3.abs
  obtain ⟨n, q1, q2, q3, q4⟩ := ((a1.eventually (cum_near d.w s)).and ((a1.eventually (cum_near b.w s)).and
    ((a2.eventually (cum_near d'.w s)).and (a2.eventually (cum_near b'.w s))))).exists
  have g1 := e1 s (t n) (x n) (t1 n) (hx n) (ex n).symm (p1 n)
  have g2 := e2 s (t n) (x n) (t1 n) (hx n) (by rw [← hf, ← hf']; exact (ex n).symm) (by rw [← hf]; exact p1 n)
  rw [q1 (abs_nonneg _), q3 (abs_nonneg _)] at g1
  rw [q2 (abs_nonneg _), q4 (abs_nonneg _)] at g2
  rw [← g1, ← g2, h0]

end IGBlueprint.Lib.N14_1FinTrc
