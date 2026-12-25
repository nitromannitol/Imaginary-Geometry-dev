import MoT.S16C7

/-!
# 15.B52, part B: the outer bank of a piece does not meet the chord

The outer bank is an open real interval on the boundary of the component, so by 12.G it lies in the union of the chord and the closed real
interval of the component. The chord has null trace on the line, so the open interval lies in the closed one, hence in its interior,
where there is no contact.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint

namespace MoT.S15B52

/-- A component in the sphere is the domain of a pocket. -/
theorem exists_pocket {k : ℝ} {ws : Side → ℝ} {c : Curve} (hg : S12G.ChordGeom k ws c) {U : Region} (hU : IsComp (half \ c.trace) U) :
    ∃ p : Pocket, p.ofChord c ∧ U = onSphere p.dom := by
  have e : half \ c.trace = pt '' (H \ c.finiteTrace) := by
    ext z
    constructor
    · rintro ⟨⟨w, hw, rfl⟩, h⟩; exact ⟨w, ⟨hw, h⟩, rfl⟩
    · rintro ⟨w, hw, rfl⟩; exact ⟨⟨w, hw.1, rfl⟩, hw.2⟩
  obtain ⟨x, hx, hUx⟩ := id hU
  obtain ⟨z, hz, rfl⟩ : x ∈ pt '' (H \ c.finiteTrace) := e ▸ hx
  have h1 : IsComp (H \ c.finiteTrace) (connectedComponentIn (H \ c.finiteTrace) z) := ⟨z, hz, rfl⟩
  obtain ⟨p, hp, hA⟩ := hg.pocket _ h1
  refine ⟨p, hp, ?_⟩
  have h2 := Lib.N43_5Fin.isComp_pt h1
  rw [← e] at h2
  rw [S16C7.comp_eq hU h2 (hUx ▸ mem_connectedComponentIn hx) (mem_image_of_mem _ (mem_connectedComponentIn hz)), hA]
  rfl

theorem cont_realPt : Continuous realPt := OnePoint.continuous_coe.comp Complex.continuous_ofReal

theorem realPt_inj : Function.Injective realPt := fun _ _ h => Complex.ofReal_injective (OnePoint.coe_injective h)

/-- A real point with a neighbourhood in the closed interval of a pocket lies in the open interval. -/
theorem base_inner {c : Curve} {p : Pocket} (h : S12G.PocketShape c p) {y : ℝ} (hy : ∀ᶠ z in 𝓝 y, realPt z ∈ closure p.base) :
    realPt y ∈ p.base := by
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 hy
  have hd : ∀ t : ℝ, |t| < ε → realPt (y + t) ∈ closure p.base := fun t ht => hb (by simpa [Real.dist_eq] using ht)
  have hs : p.side.sign * p.side.sign = 1 := by cases p.side <;> simp [Side.sign]
  have ha : |p.side.sign| = 1 := by cases p.side <;> simp [Side.sign]
  have h1 := hd (-(p.side.sign * (ε / 2))) (by rw [abs_neg, abs_mul, ha, one_mul, abs_of_pos (half_pos hε)]; linarith)
  have h2 := hd (p.side.sign * (ε / 2)) (by rw [abs_mul, ha, one_mul, abs_of_pos (half_pos hε)]; linarith)
  have e1 : p.side.sign * (y + -(p.side.sign * (ε / 2))) = p.side.sign * y - ε / 2 := by linear_combination (-(ε / 2)) * hs
  have e2 : p.side.sign * (y + p.side.sign * (ε / 2)) = p.side.sign * y + ε / 2 := by linear_combination (ε / 2) * hs
  obtain ⟨x, -, -, ⟨-, hB, hC⟩ | ⟨-, w, -, -, hB, hC⟩⟩ := h.interval
  · rw [hC] at h1
    rcases h1 with h1 | ⟨z, hz, h1⟩
    · exact absurd h1 (OnePoint.coe_ne_infty _)
    · rw [realPt_inj h1] at hz
      have hz' : p.side.sign * x ≤ p.side.sign * (y + -(p.side.sign * (ε / 2))) := hz
      rw [hB]
      refine ⟨y, ?_, rfl⟩
      show p.side.sign * x < p.side.sign * y
      linarith
  · rw [hC] at h1 h2
    obtain ⟨z, hz, h1⟩ := h1
    obtain ⟨z', hz', h2⟩ := h2
    rw [realPt_inj h1] at hz
    rw [realPt_inj h2] at hz'
    have i1 : p.side.sign * x ≤ p.side.sign * (y + -(p.side.sign * (ε / 2))) := hz.1
    have i2 : p.side.sign * (y + p.side.sign * (ε / 2)) ≤ p.side.sign * w := hz'.2
    rw [hB]
    refine ⟨y, ⟨?_, ?_⟩, rfl⟩
    · show p.side.sign * x < p.side.sign * y
      linarith
    · show p.side.sign * y < p.side.sign * w
      linarith

/-- **The outer bank does not meet the chord.** `f` is the position on the line of the bank points. -/
theorem outer_free {k : ℝ} {ws : Side → ℝ} {c : Curve} (hg : S12G.ChordGeom k ws c) {F : SphereMap} {U : Region}
    (hU : IsComp (half \ c.trace) U) (hF : Extended F half U) {s : Side} {f : ℝ → ℝ} (hf : StrictMonoOn f (Ioi 0))
    (hfF : ∀ x > 0, F (realPt (s.sign * x)) = realPt (s.sign * f x)) {x : ℝ} (hx : 0 < x) : realPt (s.sign * f x) ∉ c.trace := by
  obtain ⟨p, hp, rfl⟩ := exists_pocket hg hU
  have hsh := hg.shape p hp
  have hs : s.sign * s.sign = 1 := by cases s <;> simp [Side.sign]
  have hin : ∀ x : ℝ, realPt x ∈ closure half ∧ realPt x ∉ half := fun x => Lib.N4_5B.realPt_mem_frontier x
  -- `f` is continuous
  have h1 : ContinuousOn (fun y : ℝ => F (realPt (s.sign * y))) (Ioi 0) :=
    hF.2.comp (cont_realPt.comp (continuous_const.mul continuous_id)).continuousOn fun y _ => (hin _).1
  have h2 : ContinuousOn (fun y => s.sign * f y) (Ioi 0) := fun y hy => by
    have he : IsEmbedding realPt := OnePoint.isOpenEmbedding_coe.isEmbedding.comp Complex.isometry_ofReal.isEmbedding
    refine he.tendsto_nhds_iff.2 ?_
    have h3 : Tendsto (fun y : ℝ => F (realPt (s.sign * y))) (𝓝[Ioi 0] y) (𝓝 (F (realPt (s.sign * y)))) := h1 y hy
    rw [hfF y hy] at h3
    exact h3.congr' (eventually_nhdsWithin_of_forall fun z hz => hfF z hz)
  have h3 : ContinuousOn f (Ioi 0) := (continuousOn_const (c := s.sign)).mul h2 |>.congr fun y _ => by
    show f y = s.sign * (s.sign * f y)
    rw [← mul_assoc, hs, one_mul]
  -- the points near `f x` are bank points, so they lie on the boundary
  have hx1 : 0 < x / 2 := half_pos hx
  have hx2 : x < 2 * x := by linarith
  let N : Set ℝ := {y : ℝ | s.sign * y ∈ Ioo (f (x / 2)) (f (2 * x))}
  have hNo : IsOpen N := isOpen_Ioo.preimage (continuous_const.mul continuous_id)
  have hNx : s.sign * f x ∈ N := by
    show s.sign * (s.sign * f x) ∈ Ioo (f (x / 2)) (f (2 * x))
    rw [← mul_assoc, hs, one_mul]
    exact ⟨hf hx1 hx (by linarith), hf hx (hx.trans hx2) hx2⟩
  have hNf : N ⊆ realPt ⁻¹' closure p.base ∪ c.realTrace := fun y hy => by
    have hsub : Icc (x / 2) (2 * x) ⊆ Ioi (0 : ℝ) := fun z hz => lt_of_lt_of_le hx1 (mem_Icc.1 hz).1
    have hy' : s.sign * y ∈ Ioo (f (x / 2)) (f (2 * x)) := hy
    obtain ⟨z, hz, hzy⟩ := intermediate_value_Ioo (by linarith : x / 2 ≤ 2 * x) (h3.mono hsub) hy'
    have hz0 : 0 < z := hx1.trans hz.1
    have h4 := Lib.N77_3Fin.Sup.ext_front hF (hin (s.sign * z)).1 (hin (s.sign * z)).2
    rw [hfF z hz0, hzy, ← mul_assoc, hs, one_mul, hsh.front] at h4
    rcases h4 with ⟨t, ht, h4⟩ | h4
    · exact .inr ⟨t, ⟨hp.1.trans ht.1, ht.2.trans hp.2.2.1⟩, h4⟩
    · exact .inl h4
  have hE : IsClosed (realPt ⁻¹' closure p.base) := isClosed_closure.preimage cont_realPt
  have hnull : N \ realPt ⁻¹' closure p.base = ∅ := by
    refine (hNo.sdiff hE).eq_empty_of_measure_zero (μ := volume) (measure_mono_null ?_ hg.null)
    exact fun y hy => (hNf hy.1).resolve_left hy.2
  have hNE : N ⊆ realPt ⁻¹' closure p.base := sdiff_eq_empty.1 hnull
  have h5 := base_inner hsh (y := s.sign * f x) (by filter_upwards [hNo.mem_nhds hNx] with y hy using hNE hy)
  exact fun h => disjoint_left.1 hp.2.2.2.2.2.2.1 h5 h

/-- The contacts with the line have no interior: every point of the boundary is a limit of real points off the chord. -/
theorem free_dense {k : ℝ} {ws : Side → ℝ} {c : Curve} (hg : S12G.ChordGeom k ws c) {z : Sph} (hz : z ∈ frontier half) :
    z ∈ closure (frontier half \ c.trace) := by
  have hd : Dense c.realTraceᶜ := by
    rw [← interior_eq_empty_iff_dense_compl]
    exact isOpen_interior.eq_empty_of_measure_zero (μ := volume) (measure_mono_null interior_subset hg.null)
  have ho : IsOpen half := Lib.N1_2.isRegion_half.1
  have hf : ∀ x : ℝ, realPt x ∈ frontier half := fun x => by rw [ho.frontier_eq]; exact Lib.N4_5B.realPt_mem_frontier _
  have h1 : ∀ x : ℝ, realPt x ∈ closure (frontier half \ c.trace) := fun x =>
    map_mem_closure cont_realPt (hd x) fun y hy => ⟨hf y, hy⟩
  rw [ho.frontier_eq] at hz
  rcases Lib.N11_4F.boundary_cases hz.1 hz.2 with rfl | rfl | ⟨s, y, -, rfl⟩
  · simpa [realPt] using h1 0
  · exact isClosed_closure.mem_of_tendsto (tendsto_nhds_of_tendsto_nhdsWithin (S16C5.bank_top .right)) (.of_forall fun _ => h1 _)
  · exact h1 y

end MoT.S15B52
