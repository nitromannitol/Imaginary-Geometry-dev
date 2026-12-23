import IGBlueprint.Lib.N80_5FinClkMod
import IGBlueprint.Lib.N80_5FinStbRay
import IGBlueprint.Lib.N29_6FinStop

/-!
# Node 80.5, `Clock`: the times of the level cuts at one point

`cut_lt`, `cut_eq`: two marked cuts on one ray, compared by time and by modulus.
`level_order`, `level_first`, `level_low`, `level_dense`: the four pointwise clauses of `Clock`, from `StubsAt`.
`time_det`: the time of a level is determined by a cut of smaller modulus.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N80_5FinClk

open IGBlueprint IGBlueprint.Lib IGBlueprint.Root80_5
open IGBlueprint.Lib.N80_5FinStb (marked_ray stub_on geo_eq)
open IGBlueprint.Lib.N80_3Fin.Grw (fall ray_eq)
open IGBlueprint.Lib.N78_CutMap (stubFill)

/-! ### Cuts on one ray -/

theorem cut_fill {I : AnnularCut} (hI : I.marked) {M : OuterObservation} (ho : I.outer = M) {e : PlaneRay}
    (hs : I.stub = e.prefixTo I.time) : stubFill (e.prefixTo I.time) ⊆ M.region := by
  rw [← hs, ← ho]; exact hI.2.1

theorem cut_lt {I J : AnnularCut} (hI : I.marked) (hJ : J.marked) {M : OuterObservation} (ho : I.outer = M) (ho' : J.outer = M)
    {e : PlaneRay} (he : e.generated) (h1 : I.stub = e.prefixTo I.time) (h2 : J.stub = e.prefixTo J.time)
    (h : I.time < J.time) : J.modulus < I.modulus :=
  mod_lt (ho ▸ hI.1) he h (cut_fill hJ ho' h2) (cut_mod hI ho h1) (cut_mod hJ ho' h2)

theorem cut_eq {I J : AnnularCut} (hI : I.marked) (hJ : J.marked) (ho : I.outer = J.outer)
    {e : PlaneRay} (he : e.generated) (h1 : I.stub = e.prefixTo I.time) (h2 : J.stub = e.prefixTo J.time)
    (h : I.time = J.time) : I.modulus = J.modulus :=
  le_antisymm (fall hJ hI ho.symm he h2 h1 h.ge) (fall hI hJ ho he h1 h2 h.le)

theorem exists_ne {e : PlaneRay} (he : e.generated) {a b : ℝ} (h : a < b) : ∃ u ∈ Ioo a b, e.η u ≠ 0 := by
  by_contra hn
  push Not at hn
  have h1 : (2 * a + b) / 3 < (a + 2 * b) / 3 := by linarith
  have hz : ∀ x ∈ Icc ((2 * a + b) / 3) ((a + 2 * b) / 3), e.η x = 0 := fun x hx =>
    hn x ⟨by linarith [hx.1], by linarith [hx.2]⟩
  exact N74_1Ray.not_const_eta he h1 fun x hx => (hz x hx).trans (hz _ ⟨le_rfl, h1.le⟩).symm

/-! ### The levels at one point -/

variable {M : OuterObservation} {s : ℕ → ℝ} {K : LevelIndex s → markedHistory M → AnnularCut} {x : markedHistory M}

theorem first_on (h0 : (x.1 0).marked) {e : PlaneRay}
    (h : ∀ t ≤ (x.1 0).time, e.η t = ((x.1 0).geometricRay).η t) : (x.1 0).stub = e.prefixTo (x.1 0).time := by
  obtain ⟨g, hg, hs⟩ := marked_ray h0
  rw [hs]
  exact N29_6Fin.prefixTo_congr (T := (x.1 0).time) (fun u hu => (geo_eq hg hs u hu).trans (h u hu).symm) le_rfl

theorem level_order (hx : StubsAt M s K x) {i j : LevelIndex s} (h : i.1.2 ≤ j.1.2) : (K j x).time ≤ (K i x).time := by
  obtain ⟨e, he, -, h2⟩ := hx.2 i
  by_contra hn
  have h3 := cut_lt (hx.1 i).1 (hx.1 j).1 (hx.1 i).2.1 (hx.1 j).2.1 he (h2 i le_rfl) (h2 j h) (not_le.1 hn)
  rw [(hx.1 i).2.2, (hx.1 j).2.2] at h3
  exact absurd h (not_le.2 (by exact_mod_cast h3))

theorem level_first (hx : StubsAt M s K x) (h0 : (x.1 0).marked ∧ (x.1 0).outer = M ∧ (x.1 0).modulus = s 0)
    {i : LevelIndex s} (h : (i.1.2 : ℝ) < s 0) : (x.1 0).time < (K i x).time := by
  obtain ⟨e, he, h1, h2⟩ := hx.2 i
  have h3 := first_on h0.1 h1
  by_contra hn
  rcases (not_lt.1 hn).lt_or_eq with h4 | h4
  · have h5 := cut_lt (hx.1 i).1 h0.1 (hx.1 i).2.1 h0.2.1 he (h2 i le_rfl) h3 h4
    rw [(hx.1 i).2.2, h0.2.2] at h5
    exact absurd h (not_lt.2 h5.le)
  · have h5 := cut_eq (hx.1 i).1 h0.1 ((hx.1 i).2.1.trans h0.2.1.symm) he (h2 i le_rfl) h3 h4
    rw [(hx.1 i).2.2, h0.2.2] at h5
    exact h.ne h5

/-- A level below the first listed modulus. -/
theorem exists_low (h0 : 0 < s 0) : ∃ i : LevelIndex s, (i.1.2 : ℝ) < s 0 := by
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn h0
  exact ⟨⟨(0, q), hq, hq'⟩, hq'⟩

/-- A level at each positive rational number. -/
theorem exists_level (hT : Tendsto s atTop atTop) {q : ℚ} (hq : 0 < (q : ℝ)) : ∃ i : LevelIndex s, i.1.2 = q := by
  obtain ⟨k, hk⟩ := (hT.eventually_gt_atTop (q : ℝ)).exists
  exact ⟨⟨(k, q), hq, hk⟩, rfl⟩

/-- **No gap of times** from the first listed time backwards. -/
theorem level_dense (hT : Tendsto s atTop atTop) (hx : StubsAt M s K x)
    (h0 : (x.1 0).marked ∧ (x.1 0).outer = M ∧ (x.1 0).modulus = s 0) {t u : ℝ} (ht : t ≤ (x.1 0).time) (htu : t < u) :
    ∃ i, t < (K i x).time ∧ (K i x).time < u := by
  have hs0 : 0 < s 0 := h0.2.2 ▸ h0.1.2.2.2.1
  obtain ⟨i, hi⟩ := exists_low hs0
  have h1 := level_first hx h0 hi
  obtain ⟨e, he, -, h2⟩ := hx.2 i
  have hM : M.good := h0.2.1 ▸ h0.1.1
  have hv : t < min u (K i x).time := lt_min htu (ht.trans_lt h1)
  obtain ⟨t₂, ht₂, hn₂⟩ := exists_ne he hv
  obtain ⟨t₁, ht₁, hn₁⟩ := exists_ne he ht₂.1
  have hiF := cut_fill (hx.1 i).1 (hx.1 i).2.1 (h2 i le_rfl)
  have hF₂ := (fill_le he (ht₂.2.le.trans (min_le_right _ _))).trans hiF
  have hF₁ := (fill_le he ht₁.2.le).trans hF₂
  obtain ⟨a, ha⟩ := exists_mod hM he hF₁ hn₁
  obtain ⟨b, hb⟩ := exists_mod hM he hF₂ hn₂
  obtain ⟨q, hbq, hqa⟩ := exists_rat_btwn (mod_lt hM he ht₁.2 hF₂ ha hb)
  obtain ⟨j, hj⟩ := exists_level hT (hb.pos.trans hbq)
  have h3 : (K i x).modulus < b := mod_lt hM he (ht₂.2.trans_le (min_le_right _ _)) hiF hb (cut_mod (hx.1 i).1 (hx.1 i).2.1 (h2 i le_rfl))
  rw [(hx.1 i).2.2] at h3
  have hij : i.1.2 ≤ j.1.2 := by rw [hj]; exact_mod_cast (h3.trans hbq).le
  have hJ := h2 j hij
  have hJm := cut_mod (hx.1 j).1 (hx.1 j).2.1 hJ
  have hJF := cut_fill (hx.1 j).1 (hx.1 j).2.1 hJ
  rw [(hx.1 j).2.2, hj] at hJm
  refine ⟨j, ?_, ?_⟩
  · by_contra hn
    exact absurd (mod_lt hM he ((not_lt.1 hn).trans_lt ht₁.1) hF₁ hJm ha) (not_lt.2 hqa.le)
  · by_contra hn
    exact absurd (mod_lt hM he (ht₂.2.trans_le ((min_le_left _ _).trans (not_lt.1 hn))) hJF hb hJm) (not_lt.2 hbq.le)

/-- **The times are unbounded below**: the regions of the listed cuts exhaust the outer region off `0`. -/
theorem level_low (hm : StrictMono s) (hT : Tendsto s atTop atTop) (hx : StubsAt M s K x)
    (h0 : ∀ n, (x.1 n).marked ∧ (x.1 n).outer = M ∧ (x.1 n).modulus = s n)
    (hp : ∀ n, 0 < n → (x.1 n).stub.Prefix (x.1 0).stub) (hU : M.region \ {pt 0} ⊆ ⋃ n, (x.1 n).region) (t : ℝ) :
    ∃ i, (K i x).time ≤ t := by
  have hs0 : 0 < s 0 := (h0 0).2.2 ▸ (h0 0).1.2.2.2.1
  obtain ⟨i, hi⟩ := exists_low hs0
  obtain ⟨e, he, h1, h2⟩ := hx.2 i
  have hf := first_on (h0 0).1 h1
  have hon : ∀ n, (x.1 n).stub = e.prefixTo (x.1 n).time := fun n => by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact hf
    · exact (stub_on (h0 n).1 he (hf ▸ hp n hn)).2
  by_contra hno
  push Not at hno
  have hlow : ∀ n, t < (x.1 n).time := fun n => by
    obtain ⟨q, hq, -⟩ := exists_rat_btwn (lt_add_one (s n))
    have hsn : s 0 ≤ s n := hm.monotone (Nat.zero_le n)
    obtain ⟨j, hj⟩ := exists_level hT (hs0.trans_le (hsn.trans hq.le))
    have hij : i.1.2 ≤ j.1.2 := by rw [hj]; exact_mod_cast (hi.trans_le (hsn.trans hq.le)).le
    refine (hno j).trans_le ?_
    by_contra hn
    have h3 := cut_lt (h0 n).1 (hx.1 j).1 (h0 n).2.1 (hx.1 j).2.1 he (hon n) (h2 j hij) (not_le.1 hn)
    rw [(h0 n).2.2, (hx.1 j).2.2, hj] at h3
    exact absurd hq (not_lt.2 h3.le)
  obtain ⟨u, hu, hne⟩ := exists_ne he (sub_one_lt t)
  have hmem : ∀ n, pt (e.η u) ∈ stubFill (e.prefixTo (x.1 n).time) := fun n => by
    refine fill_le he (hu.2.le.trans (hlow n).le) ?_
    rw [fill_at he]
    exact fun h => connectedComponentIn_subset _ _ h ⟨_, Or.inr ⟨u, mem_Iic.2 le_rfl, rfl⟩, rfl⟩
  have hr : pt (e.η u) ∈ M.region := cut_fill (h0 0).1 (h0 0).2.1 hf (hmem 0)
  obtain ⟨n, hn⟩ := mem_iUnion.1 (hU ⟨hr, fun h => hne (OnePoint.coe_injective h)⟩)
  refine hn.2 ?_
  show _ ∈ stubFill (x.1 n).stub
  rw [hon n]; exact hmem n

/-- **The time of a level is determined by a cut of smaller modulus.** -/
theorem time_det {y : markedHistory M} (hx : StubsAt M s K x) (hy : StubsAt M s K y) {i j : LevelIndex s}
    (h : i.1.2 ≤ j.1.2) (hxy : K i x = K i y) : (K j x).time = (K j y).time := by
  obtain ⟨e, he, -, h2⟩ := hx.2 i
  obtain ⟨f, hf, -, h3⟩ := hy.2 i
  have h4 : e.prefixTo (K i x).time = f.prefixTo (K i x).time := by
    rw [← h2 i le_rfl, hxy, ← h3 i le_rfl]
  have h5 := (ray_eq he hf h4).2.1
  have h6 : (K j y).stub = e.prefixTo (K j y).time := by
    rw [h3 j h]
    exact N29_6Fin.prefixTo_congr (T := (K i x).time) (fun u hu => (h5 hu).symm) (hxy ▸ level_order hy h)
  have hm : (K j x).modulus = (K j y).modulus := (hx.1 j).2.2.trans (hy.1 j).2.2.symm
  rcases lt_trichotomy (K j x).time (K j y).time with h7 | h7 | h7
  · exact absurd (cut_lt (hx.1 j).1 (hy.1 j).1 (hx.1 j).2.1 (hy.1 j).2.1 he (h2 j h) h6 h7) (by rw [hm]; exact lt_irrefl _)
  · exact h7
  · exact absurd (cut_lt (hy.1 j).1 (hx.1 j).1 (hy.1 j).2.1 (hx.1 j).2.1 he h6 (h2 j h) h7) (by rw [hm]; exact lt_irrefl _)

end IGBlueprint.Lib.N80_5FinClk
