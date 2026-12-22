import IGBlueprint.Lib.N11_2FinDefs
import IGBlueprint.Lib.StageLaw
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.N9_8

/-!
# Node 11.2: the assembly

`unif`: for one tube with an interior trail the completion probability is bounded below on the class `Cls`.
`goal_of`: finitely many tubes, made of the balls of a finite net of the sphere, serve all trails.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N11_2FinDefs

open IGBlueprint

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable

/-- A closed subset of the sphere that misses compactly many real points misses small disks around them. -/
theorem exists_caps {X : Set Sph} (hX : IsClosed X) {a b : ℝ}
    (h : ∀ s x, a ≤ x → x ≤ b → pt (ctr s x) ∉ X) :
    ∃ n : ℕ, ∀ s x, a ≤ x → x ≤ b → Disjoint X (cap s x (1 / ((n : ℝ) + 1))) := by
  set K : Set ℂ := ⋃ s : Side, ctr s '' Icc a b with hK
  have hc : ∀ s, Continuous (ctr s) := fun s => by unfold ctr; fun_prop
  have hKc : IsCompact K := by
    have : K = ctr .left '' Icc a b ∪ ctr .right '' Icc a b := by
      ext z; constructor
      · intro hz
        obtain ⟨s, hs⟩ := mem_iUnion.1 hz
        cases s
        · exact Or.inl hs
        · exact Or.inr hs
      · rintro (hz | hz)
        · exact mem_iUnion.2 ⟨.left, hz⟩
        · exact mem_iUnion.2 ⟨.right, hz⟩
    rw [this]
    exact (isCompact_Icc.image (hc _)).union (isCompact_Icc.image (hc _))
  have hd : Disjoint K (pt ⁻¹' X) := by
    rw [Set.disjoint_left]
    intro z hz hzX
    obtain ⟨s, x, hx, rfl⟩ := mem_iUnion.1 hz
    exact h s x hx.1 hx.2 hzX
  obtain ⟨η, hη, hη'⟩ := hd.exists_cthickenings hKc (hX.preimage OnePoint.continuous_coe)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hη
  refine ⟨n, fun s x h1 h2 => ?_⟩
  rw [Set.disjoint_right]
  rintro _ ⟨z, hz, rfl⟩ hzX
  refine Set.disjoint_left.1 hη' ?_ (self_subset_cthickening _ hzX)
  refine closedBall_subset_cthickening (E := K) (mem_iUnion.2 ⟨s, x, ⟨h1, h2⟩, rfl⟩) _ ?_
  exact closedBall_subset_closedBall hn.le hz

theorem unif (H1 : Sweep) (H2 : Pos) (H3 : Off) {k δ B : ℝ} (hk : ordinary k) (hδ : 0 < δ) (hB : 0 < B)
    (N : ℕ) {r : Side → ℝ} (hr : ∀ s, -2 < r s) {T : Tube} (hT : T.valid) {c : Curve} (hc : Middle c)
    (hcT : T.follows c) :
    ∃ p : ℝ, 0 < p ∧ ∀ w, Cls r δ B N w → ENNReal.ofReal p ≤ chordal k w (done T) := by
  obtain ⟨t₀, ht₀⟩ := H2 k r T c hk hr hT hc hcT
  set t := max t₀ (1 / δ + 1) with ht
  have ht1 : 1 / δ < t := (lt_add_one _).trans_le (le_max_right _ _)
  have htp : 0 < t := (by positivity : 0 < 1 / δ).trans ht1
  have ht2 : 1 < δ * t := by rwa [div_lt_iff₀ hδ, mul_comm] at ht1
  have hpos := ht₀ t (le_max_left _ _)
  set A : ℕ → Set Curve := fun n => {X | X ∈ done T ∧
    ∀ s x, δ ≤ x → x ≤ t → Disjoint X.trace (cap s x (1 / ((n : ℝ) + 1)))} with hA
  have hex : ∃ n, 0 < chordal k (two r t) (A n) := by
    by_contra hcon
    push Not at hcon
    have h0 : ∀ n, chordal k (two r t) (A n) = 0 := fun n => nonpos_iff_eq_zero.1 (hcon n)
    refine hpos.ne' (measure_mono_null (fun X hX => ?_)
      (measure_union_null (measure_iUnion_null h0) (ae_iff.1 (H3 k t r hk hr htp))))
    by_cases hm : ∀ s x, 0 < x → x ≤ t → pt (ctr s x) ∉ X.trace
    · obtain ⟨n, hn⟩ := exists_caps (N9_8.isClosed_trace X) (a := δ) (b := t)
        fun s x h1 h2 => hm s x (hδ.trans_le h1) h2
      exact Or.inl (mem_iUnion.2 ⟨n, hX, hn⟩)
    · exact Or.inr hm
  obtain ⟨n, hn⟩ := hex
  obtain ⟨M, hM, h⟩ := H1 k B δ t (1 / ((n : ℝ) + 1)) N r hk hB hδ ht2 (by positivity)
  set q := min (chordal k (two r t) (A n)) 1 with hq
  have hq0 : 0 < q := lt_min hn one_pos
  have hqt : q ≠ ⊤ := ((min_le_right _ _).trans_lt ENNReal.one_lt_top).ne
  refine ⟨q.toReal / M, div_pos (ENNReal.toReal_pos hq0.ne' hqt) hM, fun w hw => ?_⟩
  rw [ENNReal.ofReal_div_of_pos hM, ENNReal.ofReal_toReal hqt]
  refine ENNReal.div_le_of_le_mul ?_
  rw [mul_comm]
  refine (min_le_left _ _).trans ((h w hw (A n) fun c hc => hc.2).trans ?_)
  exact mul_le_mul_right (measure_mono fun X hX => hX.1) _

theorem goal_of (H0 : Scale) (H1 : Sweep) (H2 : Pos) (H3 : Off) : Goal := by
  intro k δ B hk hδ hB N r hr
  have hπ := Real.pi_pos
  set ε := δ / π with hε
  have hε0 : 0 < ε := div_pos hδ hπ
  obtain ⟨F, -, hF⟩ := (isCompact_univ (X := Sph)).elim_finite_subcover_image (b := univ) (c := fun q => ball q ε)
    (fun _ _ => isOpen_ball) (fun q _ => mem_iUnion₂.2 ⟨q, mem_univ _, mem_ball_self hε0⟩)
  obtain ⟨hFf, hFc⟩ := hF
  have : Finite F := hFf
  have : Finite (Set F) := inferInstance
  -- the tubes
  let ι := Σ n : Fin (N + 1), (Fin n → Set F)
  let U : (n : ℕ) → (Fin n → Set F) → ℕ → Region := fun n J i =>
    if h : i < n then ⋃ f ∈ J ⟨i, h⟩, ball (f : Sph) ε else univ
  have hUo : ∀ n J i, IsOpen (U n J i) := fun n J i => by
    show IsOpen (if h : i < n then _ else _)
    split_ifs
    · exact isOpen_biUnion fun f _ => isOpen_ball
    · exact isOpen_univ
  have hj : ∀ j : ι, ∃ p : ℝ, 0 < p ∧ (0 < (j.1 : ℕ) → (∃ c, Middle c ∧ (⟨j.1, U j.1 j.2⟩ : Tube).follows c) →
      ∀ w, Cls r δ B N w → ENNReal.ofReal p ≤ chordal k w (done ⟨j.1, U j.1 j.2⟩)) := by
    intro j
    by_cases hh : 0 < (j.1 : ℕ) ∧ ∃ c, Middle c ∧ (⟨j.1, U j.1 j.2⟩ : Tube).follows c
    · obtain ⟨h1, c, h2, h3⟩ := hh
      obtain ⟨p, hp, h4⟩ := unif H1 H2 H3 hk hδ hB N hr (T := ⟨j.1, U j.1 j.2⟩)
        ⟨h1, fun i _ => hUo _ _ i⟩ h2 h3
      exact ⟨p, hp, fun _ _ => h4⟩
    · exact ⟨1, one_pos, fun h1 h2 => absurd ⟨h1, h2⟩ hh⟩
  choose p hp0 hp using hj
  have : Finite ι := inferInstance
  obtain ⟨M, hM⟩ := Finite.exists_le fun j => (p j)⁻¹
  refine ⟨(max M 1)⁻¹, by positivity, fun d T hd hb hT hTN hroom => ?_⟩
  obtain ⟨w, c, a, hw, hc, ha, h⟩ := H0 k δ B N r d T hk.1 hδ hd hb hT hroom
  let J : Fin T.n → Set F := fun i => {f | ∃ z ∈ (c.part (a i) (a (i+1))).trace, dist z (f : Sph) < ε}
  set j : ι := ⟨⟨T.n, by omega⟩, J⟩ with hjd
  have hin : ∀ i (hi : i < T.n), U T.n J i = ⋃ f ∈ J ⟨i, hi⟩, ball (f : Sph) ε := fun i hi => dite_eq_left hi
  have h1 := hp j hT.1 ⟨c, hc, a, ha, fun i hi => by
    show _ ⊆ U T.n J i
    rw [hin i hi]
    intro z hz
    obtain ⟨f, hf, hzf⟩ := mem_iUnion₂.1 (hFc (mem_univ z))
    exact mem_iUnion₂.2 ⟨⟨f, hf⟩, ⟨z, hz, hzf⟩, hzf⟩⟩ w hw
  have h2 : ENNReal.ofReal (p j) ≤ T.complete d k univ := h1.trans (h (U T.n J) fun i hi q hq => by
    have hq1 := hq.1
    rw [hin i hi] at hq1
    obtain ⟨f, ⟨z, hz, hzf⟩, hqf⟩ := mem_iUnion₂.1 hq1
    refine ⟨z, hz, (CurveBorel.sdist_le_dist z q).trans_lt ?_⟩
    have h3 : dist z q < 2 * ε := (dist_triangle_right z q f).trans_lt (by
      have : dist q (f : Sph) < ε := hqf
      linarith)
    calc π / 2 * dist z q < π / 2 * (2 * ε) := mul_lt_mul_of_pos_left h3 (by positivity)
      _ = δ := by rw [hε]; field_simp)
  have := StageLaw.isProbabilityMeasure_chordal hk.1 hd.1.1
  have hfin : T.complete d k univ ≠ ⊤ := by
    show Measure.map _ _ _ ≠ ⊤
    exact measure_ne_top _ _
  have h4 : p j ≤ (T.complete d k).real univ := (ENNReal.ofReal_le_iff_le_toReal hfin).1 h2
  refine le_trans ?_ h4
  rw [inv_le_comm₀ (by positivity) (hp0 j)]
  exact (hM j).trans (le_max_left _ _)

end IGBlueprint.Lib.N11_2FinDefs
