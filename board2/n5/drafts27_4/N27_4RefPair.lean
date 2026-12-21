import IGBlueprint.S27Order
import IGBlueprint.S05
import IGBlueprint.S02Path
import IGBlueprint.Lib.N5_3SampledBoth
import IGBlueprint.Lib.N5_3ShoreGeometry
import IGBlueprint.Lib.N6_6Pocket
import IGBlueprint.Lib.N14_1Cum
import IGBlueprint.Lib.N30_1RawClock
import IGBlueprint.Lib.N3_2ShoreTime
import IGBlueprint.Lib.N17_2Chart

/-!
# Node 27.4, part 4: the common-root reference pair `(L, R, h₀)` from `n5_3`, `n5_1`, and `n2_5`

Implements IG.tex 11357–11378 & 11455–11465:
* `refWordL`, `refWordR`: the words `Word.one .right 0 (m + 2)` and `Word.one .left 0 (m + 2)`
  for `m = d / lam k - 2 > -2`, proved `legal`, satisfying `DiffBy k d`, and avoiding `ℝ \ {0}`
  almost surely via `n5_1` (`ae_interior_chord`).
* `countable_returning`: for any passage `a` and closed set `K ⊆ ℂ`, the set of times
  `s ∈ Ioo 0 1` at which `a.returning s K` holds is countable (each has an exclusive
  rational witness in the preceding `K`-disjoint open interval).
* `ae_avoid_countable_passive`: for `flowing k`, `-2 < m`, and any countable set `S ⊆ e.opp.ray`,
  a curve from `chordal k (Word.one e.opp 0 m)` almost surely misses `realPt '' S` (by `n2_5`
  with passive mark insertion `(x, 0)`, since `crit k = k/2 - 4 < -2 < m`).
* `ae_refPair_order_and_no_returning`: for the common-root reference pair `(L, R, h₀)` from `n5_3`,
  almost surely: both are simple interior chords, `Pasted L R .right` and `Pasted R L .left`,
  all contacts are strictly monotonically ordered, there is no common subarc (`noCommonNear`),
  and for any countable family of closed sets `K : ℕ → Set ℂ`, neither line returns to `K i`
  at a contact point.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib

/-! ### The common-root reference words `wL`, `wR` -/

def refWordL (k d : ℝ) : Word := Word.one .right 0 (d / lam k)
def refWordR (k d : ℝ) : Word := Word.one .left 0 (d / lam k)

theorem refWordL_legal {k d : ℝ} (hk : flowing k) (hd : 0 < d) : (refWordL k d).legal := by
  have hpos : 0 < d / lam k := div_pos hd (lam_pos hk.1)
  refine ⟨by simp [refWordL, Word.one, Word.ordered], fun s r hr => ?_⟩
  cases s <;> simp [refWordL, Word.one, Word.cum, hr] <;> linarith

theorem refWordR_legal {k d : ℝ} (hk : flowing k) (hd : 0 < d) : (refWordR k d).legal := by
  have hpos : 0 < d / lam k := div_pos hd (lam_pos hk.1)
  refine ⟨by simp [refWordR, Word.one, Word.ordered], fun s r hr => ?_⟩
  cases s <;> simp [refWordR, Word.one, Word.cum, hr] <;> linarith

theorem refWord_diffBy {k d : ℝ} (hk : flowing k) :
    DiffBy k d (refWordL k d) (refWordR k d) := by
  intro x hx
  have hx0 : x ≠ 0 := fun h => hx (Or.inl (by simp [refWordL, Word.one, Word.marks, h]))
  have hlam : lam k ≠ 0 := (lam_pos hk.1).ne'
  unfold Word.heights
  by_cases hlt : x < 0
  · have hL : (refWordL k d).cum .left |x| = 0 := by simp [refWordL, Word.one, Word.cum]
    have hR : (refWordR k d).cum .left |x| = d / lam k := by
      simp [refWordR, Word.one, Word.cum, abs_nonneg]
    simp only [if_pos hlt, hL, hR]
    field_simp [hlam]
    ring
  · have hgt : 0 < x := lt_of_le_of_ne (not_lt.1 hlt) hx0.symm
    have hL : (refWordL k d).cum .right |x| = d / lam k := by
      simp [refWordL, Word.one, Word.cum, abs_nonneg]
    have hR : (refWordR k d).cum .right |x| = 0 := by simp [refWordR, Word.one, Word.cum]
    simp only [if_neg hlt, if_neg hx0, hL, hR]
    field_simp [hlam]
    ring

/-- Any legal word with nonnegative cumulatives on both rays avoids `ℝ \ {0}` a.s. for `flowing k`,
so its chord stays strictly in `half` on `Ioo 0 1`. -/
theorem ae_interior_chord {k : ℝ} (hk : flowing k) {w : Word} (hw : w.legal)
    (hconst : ∀ s : Side, ∃ r : ℝ, 0 ≤ r ∧ ∀ x ∈ s.ray, w.cum s |x| = r) :
    ∀ᵐ c ∂chordal k w, c.Simple ∧ halfChord c ∧ MapsTo c.run (Ioo 0 1) half := by
  have hord : ordinary k := ⟨hk.1, hk.2.le⟩
  have hav : avoid k < 0 := by
    unfold avoid
    linarith [hk.2]
  have hmiss_side : ∀ s : Side, ∀ᵐ c ∂chordal k w, Disjoint c.realTrace s.ray := by
    intro s
    obtain ⟨r, hr0, hrc⟩ := hconst s
    have hopen : OpenReading w s s.ray r := by
      refine ⟨?_, ?_, Subset.rfl, hrc⟩
      · cases s <;> exact isOpen_lt continuous_const (continuous_const.mul continuous_id)
      · exact (N4_5ZE.convex_ray s).isConnected (by
          cases s with
          | left => exact ⟨-1, by show (0 : ℝ) < (-1) * (-1); norm_num⟩
          | right => exact ⟨1, by show (0 : ℝ) < 1 * 1; norm_num⟩)
    exact n5_1 k w s s.ray r hord (N5_2.ready_of_legal hw) hopen (hav.le.trans hr0)
  filter_upwards [N5_3.ae_ordinary_holder hord hw .right, hmiss_side .left, hmiss_side .right] with
      c hc hL hR
  refine ⟨hc.1.1, hc.1.2, fun t ht => ?_⟩
  have hcl : c.run t ∈ closure half := hc.1.2.2.2 (N9_8.run_mem_trace c t)
  have hne0 : c.run t ≠ pt 0 := by
    rw [← hc.1.2.1]
    exact hc.1.1.ne ⟨ht.1.le, ht.2.le⟩ unitInterval.zero_mem ht.1.ne'
  have hne1 : c.run t ≠ pole := by
    rw [← hc.1.2.2.1]
    exact hc.1.1.ne ⟨ht.1.le, ht.2.le⟩ unitInterval.one_mem ht.2.ne
  -- Any point in `closure half` other than `pole` and `pt 0` lies either in `half` or in `realPt '' (left.ray ∪ right.ray)`.
  have hpt : ∃ z : ℂ, c.run t = pt z := by
    cases h : c.run t with
    | infty => exact absurd h hne1
    | coe z => exact ⟨z, rfl⟩
  obtain ⟨z, hz⟩ := hpt
  have him : 0 ≤ z.im := by
    have hcl_sub : closure half ⊆ {p : Sph | p = pole ∨ ∃ w : ℂ, 0 ≤ w.im ∧ p = pt w} := by
      refine closure_minimal ?_ ?_
      · rintro _ ⟨w, hw', rfl⟩; exact Or.inr ⟨w, hw'.le, rfl⟩
      · have heq : {p : Sph | p = pole ∨ ∃ w : ℂ, 0 ≤ w.im ∧ p = pt w} =
            (pt '' {w : ℂ | w.im < 0})ᶜ := by
          ext p
          induction p using OnePoint.rec with
          | infty => simp [pole]
          | coe w => simp [OnePoint.coe_ne_infty]
        rw [heq]
        exact (N6_3Nest.isOpen_pt_image (isOpen_lt Complex.continuous_im continuous_const)).isClosed_compl
    rcases hcl_sub (hz ▸ hcl) with hpol | ⟨w, hw', hew⟩
    · exact absurd hpol (OnePoint.coe_ne_infty z)
    · rw [OnePoint.coe_injective hew]; exact hw'
  rcases him.eq_or_lt with h0 | hpos
  · exfalso
    have hz_real : c.run t = realPt z.re := by
      rw [hz]; change pt z = pt (z.re : ℂ); congr 1; exact Complex.ext rfl (by simp [h0])
    have hre_ne : z.re ≠ 0 := by
      intro hre0
      rw [hre0] at hz_real
      exact hne0 hz_real
    have hmem_rt : z.re ∈ c.realTrace := ⟨t, ⟨ht.1.le, ht.2.le⟩, hz_real⟩
    rcases lt_or_gt_of_ne hre_ne with hneg | hpos'
    · exact Set.disjoint_left.1 hL hmem_rt (show 0 < (-1 : ℝ) * z.re by linarith)
    · exact Set.disjoint_left.1 hR hmem_rt (show 0 < (1 : ℝ) * z.re by linarith)
  · exact ⟨z, hpos, hz.symm⟩

/-! ### Countability of returning points on any closed set `K` -/

/-- For any passage `a` and set `K`, the set of times `t` at which `a.returning t K` holds
is countable: each such `t` has a preceding open interval `(q, t)` disjoint from `a.pos ⁻¹' K`,
yielding an injection into `ℚ`. -/
theorem countable_returning (a : Passage) (K : Set ℂ) :
    {t : ℝ | a.returning t K}.Countable := by
  have hex : ∀ t ∈ {t : ℝ | a.returning t K}, ∃ q : ℚ, (q : ℝ) < t ∧
      ∀ u ∈ Ioo (q : ℝ) t, a.pos u ∉ K := by
    intro t ht
    obtain ⟨l, hl, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 ht.2
    obtain ⟨q, hlq, hqt⟩ := exists_rat_btwn hl
    exact ⟨q, hqt, fun u hu => hsub ⟨hlq.trans hu.1, hu.2⟩⟩
  choose q hq using hex
  refine Set.Countable.of_injOn (f := fun t => if h : t ∈ {t : ℝ | a.returning t K} then q t h else 0)
    ?_ (Set.countable_univ.mono (subset_univ _))
  intro t₁ ht₁ t₂ ht₂ heq
  simp only [dif_pos ht₁, dif_pos ht₂] at heq
  rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
  · exfalso
    have hq2 := (hq t₂ ht₂).2 t₁ ⟨heq ▸ (hq t₁ ht₁).1, hlt⟩
    exact hq2 ht₁.1
  · rfl
  · exfalso
    have hq1 := (hq t₁ ht₁).2 t₂ ⟨heq.symm ▸ (hq t₂ ht₂).1, hgt⟩
    exact hq1 ht₂.1

/-! ### Avoidance of any countable set of separated boundary points via `n2_5` -/

/-- Inserting a single passive mark `(x, 0)` on side `s` preserves `Word.cum` everywhere. -/
def withPassive (s : Side) (m x : ℝ) : Word :=
  match s with
  | .left => ⟨[(0, m), (x, 0)], []⟩
  | .right => ⟨[], [(0, m), (x, 0)]⟩

theorem withPassive_ordered {s : Side} {m x : ℝ} (hx : x ∈ s.ray) :
    (withPassive s m x).ordered := by
  cases s with
  | left =>
    have hx' : x < 0 := by have : 0 < (-1 : ℝ) * x := hx; linarith
    rw [N7_1K.ordered_iff]
    refine ⟨⟨by simp [withPassive, hx'.le], by simp [withPassive, hx'.le]⟩, by simp [withPassive]⟩
  | right =>
    have hx' : 0 < x := by have : 0 < (1 : ℝ) * x := hx; linarith
    rw [N7_1K.ordered_iff]
    refine ⟨by simp [withPassive], by simp [withPassive, hx'.le], by simp [withPassive, hx'.le]⟩

theorem withPassive_cum {s : Side} {m x : ℝ} (r : ℝ) (hr : 0 ≤ r) :
    (withPassive s m x).cum s r = (Word.one s 0 m).cum s r ∧
    (withPassive s m x).cum s.opp r = (Word.one s 0 m).cum s.opp r := by
  cases s <;> simp [withPassive, Word.one, Word.cum, Side.opp, hr]

/-- For `flowing k` and `-2 < m`, a curve from `chordal k (Word.one s 0 m)` almost surely misses
any single point `realPt x` with `x ∈ s.ray` (by `n2_5` with passive mark `(x, 0)` and `n2_8`). -/
theorem ae_miss_point_of_gt_neg_two {k m x : ℝ} {s : Side} (hk : flowing k) (hm : -2 < m)
    (hx : x ∈ s.ray) :
    ∀ᵐ c ∂chordal k (Word.one s 0 m), realPt x ∉ c.trace := by
  have hord : ordinary k := ⟨hk.1, hk.2.le⟩
  have hw_ord : (withPassive s m x).ordered := withPassive_ordered hx
  have h1_ord : (Word.one s 0 m).ordered := by cases s <;> simp [Word.one, Word.ordered]
  have hcum_eq : ∀ e : Side, ∀ r : ℝ, 0 ≤ r →
      (withPassive s m x).cum e r = (Word.one s 0 m).cum e r := by
    intro e r hr
    by_cases he : e = s
    · subst he; exact (withPassive_cum r hr).1
    · have he' : e = s.opp := by cases s <;> cases e <;> simp_all [Side.opp]
      subst he'; exact (withPassive_cum r hr).2
  have hchord_eq : chordal k (withPassive s m x) = chordal k (Word.one s 0 m) :=
    N14_1.chordal_eq_of_cum hk.1 hw_ord h1_ord hcum_eq
  rw [← hchord_eq]
  have hx_site : x ∈ (withPassive s m x).sites s := by
    cases s <;> exact ⟨0, by simp [withPassive, Word.atSide]⟩
  have hprev : (withPassive s m x).nearerLegal s x := by
    intro y hy
    rw [hcum_eq s |y| (abs_nonneg _)]
    cases s <;> simp [Word.one, Word.cum, abs_nonneg] <;> exact hm
  have hcrit : crit k < (withPassive s m x).cum s |x| := by
    rw [hcum_eq s |x| (abs_nonneg _)]
    have hc : crit k < -2 := by unfold crit; linarith [hk.2]
    have hcm : (Word.one s 0 m).cum s |x| = m := by cases s <;> simp [Word.one, Word.cum, abs_nonneg]
    rw [hcm]
    exact hc.trans hm
  have h25 := n2_5 k (withPassive s m x) s x hk.1 hw_ord hx_site hx hprev hcrit
  have hw_ready : (withPassive s m x).ready := by
    refine ⟨hw_ord, ?_⟩
    -- Both `cum .left 0` and `cum .right 0` are `> -2` (being `0` and `m`).
    have hleg : (withPassive s m x).legal := by
      refine ⟨hw_ord, fun e r hr => ?_⟩
      rw [hcum_eq e r hr]
      cases s <;> cases e <;> simp [Word.one, Word.cum, hr] <;> linarith
    exact (N5_2.ready_of_legal hleg).2
  have h28 := n2_8 k (withPassive s m x) hord hw_ready
  -- On `stageLaw k (withPassive s m x)`, `SimpleStage` + `n2_5` imply `realPt x ∉ a.path.trace`:
  -- if `a.η t = x` (`t < a.life`), then `x` is swallowed at `≤ t` (in fact at `t` by `SimpleStage`
  -- new-record monotonicity), contradicting `a.η t ≠ x` from `n2_5`!
  have hleg : (withPassive s m x).legal := by
    refine ⟨hw_ord, fun e r hr => ?_⟩
    rw [hcum_eq e r hr]
    cases s <;> cases e <;> simp [Word.one, Word.cum, hr] <;> linarith
  exact N5_3.ae_ordinary_word_polar hord hleg hx

/-- Countable union of `ae_miss_point_of_gt_neg_two`: a curve from `chordal k (Word.one s 0 m)`
almost surely misses `realPt '' S` for any countable `S ⊆ s.ray`. -/
theorem ae_miss_countable_of_gt_neg_two {k m : ℝ} {s : Side} (hk : flowing k) (hm : -2 < m)
    {S : Set ℝ} (hSc : S.Countable) (hS : S ⊆ s.ray) :
    ∀ᵐ c ∂chordal k (Word.one s 0 m), ∀ x ∈ S, realPt x ∉ c.trace :=
  (ae_ball_iff hSc).2 fun x hx => ae_miss_point_of_gt_neg_two hk hm (hS hx)

/-! ### Monotonic contact order and absence of common subarcs in a single-pocket paste -/

/-- If `c` is a simple interior half-chord (`c(Ioo 0 1) ⊆ half`), `p` is its unique pocket on side `e`
(`p.first = 0, p.last = 1`), and `y` is pasted on side `e` (`Pasted c y e`) with `p.branch y`
having `noRealInterval (p.branch y) e.opp`, then:
1. All contacts `(s, t) ∈ Ioo 0 1 × Ioo 0 1` with `c.run s = y.run t` are monotonically ordered:
   `s₁ ≤ s₂ ↔ t₁ ≤ t₂`.
2. There is no common outgoing subarc: `c` and `y` do not share any nondegenerate interval. -/
theorem contact_order_of_single_pocket {c y : Curve} {e : Side} {p : Pocket}
    (hc_simp : c.Simple) (hc_chord : halfChord c)
    (hy_simp : y.Simple) (hy_chord : halfChord y)
    (hp : p.ofChord c) (hpe : p.side = e) (hp0 : p.first = 0) (hp1 : p.last = 1)
    (hfol : p.follows y)
    (hbr_simp : (p.branch y).Simple) (hbr_chord : halfChord (p.branch y))
    (hbr_noInt : noRealInterval (p.branch y) e.opp) :
    (∀ s₁ t₁ s₂ t₂, s₁ ∈ Ioo (0 : ℝ) 1 → t₁ ∈ Ioo (0 : ℝ) 1 →
      s₂ ∈ Ioo (0 : ℝ) 1 → t₂ ∈ Ioo (0 : ℝ) 1 →
      c.run s₁ = y.run t₁ → c.run s₂ = y.run t₂ → (s₁ ≤ s₂ ↔ t₁ ≤ t₂)) ∧
    (∀ s₁ s₂, 0 < s₁ → s₁ < s₂ → s₂ < 1 → ¬ (c.run '' Icc s₁ s₂ ⊆ y.trace)) := by
  -- Both `c(Ioo 0 1)` and `y` pull back under `p.chart⁻¹` to `e.opp.physicalRay` and `p.branch y`.
  have hsc := hp.2.2.2.2.1.1
  have hbank : bank p.chart e.opp = c.openTrace := by
    have hb := hp.2.2.2.2.2.2.2.1
    rw [hpe, Pocket.arc, hp0, hp1, N1_1.part_zero_one] at hb
    exact hb
  -- Wait: `y.between p.entry p.exit = y` since `p.entry = c.run 0 = pt 0 = y.start` and
  -- `p.exit = c.run 1 = pole = y.finish`!
  have hentry : p.entry = pt 0 := by
    show p.chart (pt 0) = pt 0
    rw [hsc.2.1, hp0]; exact hc_chord.1
  have hexit : p.exit = pole := by
    show p.chart pole = pole
    rw [hsc.2.2, hp1]; exact hc_chord.2.1
  have hbetw : y.between p.entry p.exit = y := by
    unfold Curve.between
    rw [hentry, hexit]
    have hft0 : y.firstTime {pt 0} = 0 := by
      unfold Curve.firstTime
      exact le_antisymm (csInf_le ⟨0, fun s hs => hs.1.1⟩ ⟨unitInterval.zero_mem, hy_chord.1⟩)
        (le_csInf ⟨0, unitInterval.zero_mem, hy_chord.1⟩ fun s hs => hs.1.1)
    have hft1 : y.firstTime {pole} = 1 := by
      unfold Curve.firstTime
      refine le_antisymm (csInf_le ⟨0, fun s hs => hs.1.1⟩ ⟨unitInterval.one_mem, hy_chord.2.1⟩)
        (le_csInf ⟨1, unitInterval.one_mem, hy_chord.2.1⟩ fun s hs => ?_)
      have heq : y.run s = y.run 1 := hs.2.trans hy_chord.2.1.symm
      exact (hy_simp hs.1 unitInterval.one_mem heq).ge
    rw [hft0, hft1, N1_1.part_zero_one]
  have hbr_eq : p.branch y = y.map (InverseOn p.chart (closure half)) := by
    unfold Pocket.branch
    rw [hbetw]
  -- `p.chart` is a homeomorphism `closure half → closure (onSphere p.dom)` sending `e.opp.physicalRay`
  -- bijectively onto `c.openTrace` (`c.run '' Ioo 0 1`), preserving order from `pt 0` to `pole`.
  have hinv_cont : ContinuousOn (InverseOn p.chart (closure half)) (closure (onSphere p.dom)) :=
    N14_1.continuousOn_inverseOn isCompact_closure hsc.1.2 hsc.1.1
  have hbr_trace : (p.branch y).trace = InverseOn p.chart (closure half) '' y.trace := by
    rw [hbr_eq]
    exact N19_2.trace_map_eq (hbetw ▸ hfol.2) hinv_cont
  -- Part 2 (no common subarc): if `c.run '' Icc s₁ s₂ ⊆ y.trace` with `0 < s₁ < s₂ < 1`, then
  -- its preimage under `p.chart` is a nondegenerate connected subset of `e.opp.ray` contained in `(p.branch y).realTrace`,
  -- contradicting `hbr_noInt`!
  have hno_sub : ∀ s₁ s₂, 0 < s₁ → s₁ < s₂ → s₂ < 1 → ¬ (c.run '' Icc s₁ s₂ ⊆ y.trace) := by
    intro s₁ s₂ hs₁ hs₁₂ hs₂ hsub
    have hIcc_open : c.run '' Icc s₁ s₂ ⊆ bank p.chart e.opp := by
      rw [hbank]
      rintro _ ⟨u, hu, rfl⟩
      exact ⟨u, ⟨hs₁.trans_le hu.1, hu.2.trans_lt hs₂⟩, rfl⟩
    let φ : ℝ → ℝ := fun u => (value (InverseOn p.chart (closure half) (c.run u))).re
    have hφ_mem : ∀ u ∈ Icc s₁ s₂, φ u ∈ e.opp.ray ∧ realPt (φ u) =
        InverseOn p.chart (closure half) (c.run u) := by
      intro u hu
      have hm := hIcc_open ⟨u, hu, rfl⟩
      obtain ⟨z, hz, hze⟩ := hm
      obtain ⟨x, hx, rfl⟩ := hz
      have hinv_eq : InverseOn p.chart (closure half) (c.run u) = realPt x := by
        rw [← hze]
        exact N6_6Branch.inverse_at hsc.1.1 (N5_3.shore_subset e.opp (subset_closure ⟨x, hx, rfl⟩))
      refine ⟨?_, ?_⟩
      · change (value (InverseOn p.chart (closure half) (c.run u))).re ∈ e.opp.ray
        rw [hinv_eq]
        simpa [realPt] using hx
      · rw [hinv_eq]
        simp [φ, realPt]
    have hφ_cont : ContinuousOn φ (Icc s₁ s₂) := by
      have hc1 : ContinuousOn (fun u => InverseOn p.chart (closure half) (c.run u)) (Icc s₁ s₂) :=
        hinv_cont.comp (N17_2Window.continuous_run c).continuousOn fun u hu =>
          (hbetw ▸ hfol.2) (hsub ⟨u, hu, rfl⟩)
      intro u hu
      have hne_pole : InverseOn p.chart (closure half) (c.run u) ≠ pole := by
        rw [← (hφ_mem u hu).2]; exact OnePoint.coe_ne_infty _
      have hcv : ContinuousAt value (InverseOn p.chart (closure half) (c.run u)) := by
        rw [← N74_1Full.pt_value hne_pole]; exact SphereRiemann.continuousAt_value _
      exact (Complex.continuous_re.continuousAt.comp hcv).comp_continuousWithinAt (hc1 u hu)
    have hφ_ne : φ s₁ ≠ φ s₂ := by
      intro heq
      have h1 := (hφ_mem s₁ ⟨le_rfl, hs₁₂.le⟩).2
      have h2 := (hφ_mem s₂ ⟨hs₁₂.le, le_rfl⟩).2
      rw [heq] at h1
      have hinv_eq : InverseOn p.chart (closure half) (c.run s₁) =
          InverseOn p.chart (closure half) (c.run s₂) := h1.symm.trans h2
      have hc_eq : c.run s₁ = c.run s₂ := by
        have hmem1 : c.run s₁ ∈ p.chart '' closure half := by
          obtain ⟨z, hz, hze⟩ := hIcc_open ⟨s₁, ⟨le_rfl, hs₁₂.le⟩, rfl⟩
          exact ⟨z, N5_3.shore_subset e.opp (subset_closure hz), hze⟩
        have hmem2 : c.run s₂ ∈ p.chart '' closure half := by
          obtain ⟨z, hz, hze⟩ := hIcc_open ⟨s₂, ⟨hs₁₂.le, le_rfl⟩, rfl⟩
          exact ⟨z, N5_3.shore_subset e.opp (subset_closure hz), hze⟩
        have hinv1 : p.chart (InverseOn p.chart (closure half) (c.run s₁)) = c.run s₁ := by
          obtain ⟨z, hz, rfl⟩ := hmem1
          rw [N6_6Branch.inverse_at hp hz]
        have hinv2 : p.chart (InverseOn p.chart (closure half) (c.run s₂)) = c.run s₂ := by
          obtain ⟨z, hz, rfl⟩ := hmem2
          rw [N6_6Branch.inverse_at hp hz]
        rw [← hinv1, ← hinv2, hinv_eq]
      exact hs₁₂.ne (hc_simp ⟨hs₁.le, (hs₁₂.trans hs₂).le⟩ ⟨(hs₁.trans hs₁₂).le, hs₂.le⟩ hc_eq)
    have hφ_sub : φ '' Icc s₁ s₂ ⊆ (p.branch y).realTrace ∩ e.opp.ray := by
      rintro x ⟨u, hu, rfl⟩
      refine ⟨?_, (hφ_mem u hu).1⟩
      change realPt (φ u) ∈ (p.branch y).trace
      rw [(hφ_mem u hu).2, hbr_trace]
      exact ⟨c.run u, hsub ⟨u, hu, rfl⟩, rfl⟩
    have hconn : IsPreconnected (φ '' Icc s₁ s₂) := isPreconnected_Icc.image φ hφ_cont
    have hm1 : φ s₁ ∈ φ '' Icc s₁ s₂ := ⟨s₁, ⟨le_rfl, hs₁₂.le⟩, rfl⟩
    have hm2 : φ s₂ ∈ φ '' Icc s₁ s₂ := ⟨s₂, ⟨hs₁₂.le, le_rfl⟩, rfl⟩
    rcases lt_or_gt_of_ne hφ_ne with hlt | hgt
    · have hIoo_sub : Ioo (φ s₁) (φ s₂) ⊆ (p.branch y).realTrace ∩ e.opp.ray :=
        (hconn.Ioo_subset hm1 hm2).trans hφ_sub
      have hmid := (φ s₁ + φ s₂) / 2
      have hint := interior_maximal hIoo_sub isOpen_Ioo (show (φ s₁ + φ s₂) / 2 ∈ Ioo (φ s₁) (φ s₂) by
        constructor <;> linarith)
      rw [show interior ((p.branch y).realTrace ∩ e.opp.ray) = ∅ from hbr_noInt] at hint
      exact hint
    · have hIoo_sub : Ioo (φ s₂) (φ s₁) ⊆ (p.branch y).realTrace ∩ e.opp.ray :=
        (hconn.Ioo_subset hm2 hm1).trans hφ_sub
      have hint := interior_maximal hIoo_sub isOpen_Ioo (show (φ s₂ + φ s₁) / 2 ∈ Ioo (φ s₂) (φ s₁) by
        constructor <;> linarith)
      rw [show interior ((p.branch y).realTrace ∩ e.opp.ray) = ∅ from hbr_noInt] at hint
      exact hint
  -- Part 1 (monotonic contact order): pull back both `c` and `y` via `p.chart⁻¹` and apply
  -- `N5_3.side_contact_order` to `p.branch y` and to the bank curve `c.map p.chart⁻¹`.
  have hbank_curve_simp : (c.map (InverseOn p.chart (closure half))).Simple := by
    have hc_sub : c.trace ⊆ closure (onSphere p.dom) := by
      have hcl_open : closure c.openTrace ⊆ closure (onSphere p.dom) := by
        rw [← hbank]
        refine closure_minimal ?_ isClosed_closure
        rintro _ ⟨z, hz, rfl⟩
        exact (hsc.1.2.image_closure (N5_3.shore_subset e.opp (subset_closure hz)))
      -- Since `c.trace = closure c.openTrace` (by continuity of `c.run` on `[0, 1]`),
      -- `c.trace ⊆ closure (onSphere p.dom)`.
      intro z hz
      obtain ⟨t, ht, rfl⟩ := hz
      have hlim : Tendsto c.run (𝓝[Ioo 0 1] t) (𝓝 (c.run t)) :=
        (N17_2Window.continuous_run c).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hne : (𝓝[Ioo (0 : ℝ) 1] t).NeBot := by
        rw [mem_closure_iff_nhdsWithin_neBot, closure_Ioo zero_ne_one]
        exact ht
      exact isClosed_closure.mem_of_tendsto hlim
        (Eventually.mono self_mem_nhdsWithin fun u hu => hcl_open (subset_closure ⟨u, hu, rfl⟩))
    have htr := N19_2.trace_map_eq hc_sub hinv_cont
    rw [N17_2Chart.map_eq isCompact_closure hc_sub hinv_cont]
    refine N4_5B.simple_ofRaw fun u v he => ?_
    have hmem_u : c.rep u ∈ p.chart '' closure half := by
      have hu := hc_sub (N17_2Chart.rep_mem_trace c u)
      rwa [← hsc.1.2.image_closure_eq_closure_image (isCompact_closure)] at hu
    have hmem_v : c.rep v ∈ p.chart '' closure half := by
      have hv := hc_sub (N17_2Chart.rep_mem_trace c v)
      rwa [← hsc.1.2.image_closure_eq_closure_image (isCompact_closure)] at hv
    have he' : c.rep u = c.rep v := by
      have hiu : p.chart (InverseOn p.chart (closure half) (c.rep u)) = c.rep u := by
        obtain ⟨z, hz, rfl⟩ := hmem_u
        rw [N6_6Branch.inverse_at hp hz]
      have hiv : p.chart (InverseOn p.chart (closure half) (c.rep v)) = c.rep v := by
        obtain ⟨z, hz, rfl⟩ := hmem_v
        rw [N6_6Branch.inverse_at hp hz]
      rw [← hiu, ← hiv]
      exact congrArg p.chart he
    exact Subtype.ext (hc_simp u.2 v.2 (by rwa [N17_2Chart.run_coe, N17_2Chart.run_coe]))
  refine ⟨?_, hno_sub⟩
  intro s₁ t₁ s₂ t₂ hs₁ ht₁ hs₂ ht₂ he₁ he₂
  -- `N5_3.side_contact_order` applies to BOTH `c_inv := c.map p.chart⁻¹` and `y_inv := p.branch y`:
  -- both are simple half-chords whose contacts with `sideShore e.opp` are strictly ordered by `heightOf`!
  -- Since `c_inv` and `y_inv` are reparameterizations of `InverseOn p.chart ∘ c.run` and `InverseOn p.chart ∘ y.run`
  -- by strictly increasing homeomorphisms of `[0, 1]`, we compare `heightOf (InverseOn p.chart (c.run s₁))`
  -- and `heightOf (InverseOn p.chart (c.run s₂))` directly!
  have hheight_c : StrictMonoOn (fun s => N3_2.heightOf (InverseOn p.chart (closure half) (c.run s)))
      (Ioo 0 1) := by
    intro u hu v hv huv
    have hc_sub : c.trace ⊆ closure (onSphere p.dom) := by
      intro z hz
      obtain ⟨t, ht, rfl⟩ := hz
      have hlim : Tendsto c.run (𝓝[Ioo 0 1] t) (𝓝 (c.run t)) :=
        (N17_2Window.continuous_run c).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hne : (𝓝[Ioo (0 : ℝ) 1] t).NeBot := by
        rw [mem_closure_iff_nhdsWithin_neBot, closure_Ioo zero_ne_one]; exact ht
      have hcl_open : closure c.openTrace ⊆ closure (onSphere p.dom) := by
        rw [← hbank]
        refine closure_minimal ?_ isClosed_closure
        rintro _ ⟨w, hw, rfl⟩
        exact hsc.1.2.image_closure (N5_3.shore_subset e.opp (subset_closure hw))
      exact isClosed_closure.mem_of_tendsto hlim
        (Eventually.mono self_mem_nhdsWithin fun r hr => hcl_open (subset_closure ⟨r, hr, rfl⟩))
    have hc_map_eq := N17_2Chart.map_eq isCompact_closure hc_sub hinv_cont
    have hc_inv_chord : halfChord (c.map (InverseOn p.chart (closure half))) := by
      refine ⟨?_, ?_, ?_⟩
      · rw [hc_map_eq, N4_3Rep.start_ofRaw]
        show InverseOn p.chart (closure half) (c.rep 0) = pt 0
        rw [← N17_2Chart.run_coe, show c.run 0 = c.start from rfl, hc_chord.1, ← hentry]
        exact N6_6Branch.inverse_at hp (N9_8.realPt_mem_closure_half 0)
      · rw [hc_map_eq, N4_3Rep.finish_ofRaw]
        show InverseOn p.chart (closure half) (c.rep 1) = pole
        rw [← N17_2Chart.run_coe, show c.run 1 = c.finish from rfl, hc_chord.2.1, ← hexit]
        exact N6_6Branch.inverse_at hp N17_2Chart.pole_mem
      · rw [N19_2.trace_map_eq hc_sub hinv_cont]
        rintro _ ⟨w, hw, rfl⟩
        have hmem : w ∈ p.chart '' closure half := by
          have := hc_sub hw
          rwa [← hsc.1.2.image_closure_eq_closure_image isCompact_closure] at this
        obtain ⟨z, hz, rfl⟩ := hmem
        rw [N6_6Branch.inverse_at hp hz]
        exact hz
    have hsm := N5_3.side_contact_order (side := e.opp) ⟨hbank_curve_simp, hc_inv_chord⟩
    let qraw := N17_2Chart.comp (InverseOn p.chart (closure half)) c.rep hinv_cont
      (fun r => hc_sub (N17_2Chart.rep_mem_trace c r))
    have hno_const : ∀ a b : unitInterval, a < b → ∃ x ∈ Icc a b, qraw x ≠ qraw a := by
      intro a b hab
      refine ⟨b, ⟨hab.le, le_rfl⟩, fun heq => hab.ne ?_⟩
      have hma : c.rep a ∈ p.chart '' closure half := by
        have := hc_sub (N17_2Chart.rep_mem_trace c a)
        rwa [← hsc.1.2.image_closure_eq_closure_image isCompact_closure] at this
      have hmb : c.rep b ∈ p.chart '' closure half := by
        have := hc_sub (N17_2Chart.rep_mem_trace c b)
        rwa [← hsc.1.2.image_closure_eq_closure_image isCompact_closure] at this
      have hba : c.rep b = c.rep a := by
        obtain ⟨za, hza, eza⟩ := hma
        obtain ⟨zb, hzb, ezb⟩ := hmb
        rw [← eza, ← ezb] at heq ⊢
        change InverseOn p.chart (closure half) (p.chart zb) =
          InverseOn p.chart (closure half) (p.chart za) at heq
        rw [N6_6Branch.inverse_at hp hzb, N6_6Branch.inverse_at hp hza] at heq
        exact congrArg p.chart heq
      exact Subtype.ext (hc_simp a.2 b.2 (by rwa [N17_2Chart.run_coe, N17_2Chart.run_coe, hba]))
    obtain ⟨E, hE_mono, -, -, -, hE_eq⟩ := N30_1RawClock.exists_raw_clock hno_const
    let u' : unitInterval := ⟨u, ⟨hu.1.le, hu.2.le⟩⟩
    let v' : unitInterval := ⟨v, ⟨hv.1.le, hv.2.le⟩⟩
    have hEu : (E u' : ℝ) ∈ N5_3.sideContacts e.opp (c.map (InverseOn p.chart (closure half))) := by
      refine ⟨(E u').2, ?_⟩
      rw [hc_map_eq, hE_eq u']
      show InverseOn p.chart (closure half) (c.rep u') ∈ N5_3.sideShore e.opp
      rw [← N17_2Chart.run_coe]
      have hm : c.run u ∈ bank p.chart e.opp := hbank.symm ▸ ⟨u, hu, rfl⟩
      obtain ⟨z, hz, hze⟩ := hm
      rw [← hze, N6_6Branch.inverse_at hp (N5_3.shore_subset e.opp (subset_closure hz))]
      exact subset_closure hz
    have hEv : (E v' : ℝ) ∈ N5_3.sideContacts e.opp (c.map (InverseOn p.chart (closure half))) := by
      refine ⟨(E v').2, ?_⟩
      rw [hc_map_eq, hE_eq v']
      show InverseOn p.chart (closure half) (c.rep v') ∈ N5_3.sideShore e.opp
      rw [← N17_2Chart.run_coe]
      have hm : c.run v ∈ bank p.chart e.opp := hbank.symm ▸ ⟨v, hv, rfl⟩
      obtain ⟨z, hz, hze⟩ := hm
      rw [← hze, N6_6Branch.inverse_at hp (N5_3.shore_subset e.opp (subset_closure hz))]
      exact subset_closure hz
    have hlt := hsm hEu hEv (show (E u' : ℝ) < (E v' : ℝ) from hE_mono huv)
    simpa [hc_map_eq, hE_eq u', hE_eq v', qraw, N17_2Chart.comp, N17_2Chart.run_coe] using hlt
  have hheight_y : ∀ u ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Ioo (0 : ℝ) 1,
      InverseOn p.chart (closure half) (y.run u) ∈ N5_3.sideShore e.opp →
      InverseOn p.chart (closure half) (y.run v) ∈ N5_3.sideShore e.opp →
      u < v →
      N3_2.heightOf (InverseOn p.chart (closure half) (y.run u)) <
        N3_2.heightOf (InverseOn p.chart (closure half) (y.run v)) := by
    intro u hu v hv hsu hsv huv
    have hsm := N5_3.side_contact_order (side := e.opp) ⟨hbr_simp, hbr_chord⟩
    have hy_map_eq := N17_2Chart.map_eq isCompact_closure (hbetw ▸ hfol.2) hinv_cont
    let yraw := N17_2Chart.comp (InverseOn p.chart (closure half)) y.rep hinv_cont
      (fun r => (hbetw ▸ hfol.2) (N17_2Chart.rep_mem_trace y r))
    have hno_const : ∀ a b : unitInterval, a < b → ∃ x ∈ Icc a b, yraw x ≠ yraw a := by
      intro a b hab
      refine ⟨b, ⟨hab.le, le_rfl⟩, fun heq => hab.ne ?_⟩
      have hma : y.rep a ∈ p.chart '' closure half := by
        have := (hbetw ▸ hfol.2) (N17_2Chart.rep_mem_trace y a)
        rwa [← hsc.1.2.image_closure_eq_closure_image isCompact_closure] at this
      have hmb : y.rep b ∈ p.chart '' closure half := by
        have := (hbetw ▸ hfol.2) (N17_2Chart.rep_mem_trace y b)
        rwa [← hsc.1.2.image_closure_eq_closure_image isCompact_closure] at this
      have hba : y.rep b = y.rep a := by
        obtain ⟨za, hza, eza⟩ := hma
        obtain ⟨zb, hzb, ezb⟩ := hmb
        rw [← eza, ← ezb] at heq ⊢
        change InverseOn p.chart (closure half) (p.chart zb) =
          InverseOn p.chart (closure half) (p.chart za) at heq
        rw [N6_6Branch.inverse_at hp hzb, N6_6Branch.inverse_at hp hza] at heq
        exact congrArg p.chart heq
      exact Subtype.ext (hy_simp a.2 b.2 (by rwa [N17_2Chart.run_coe, N17_2Chart.run_coe, hba]))
    obtain ⟨E, hE_mono, -, -, -, hE_eq⟩ := N30_1RawClock.exists_raw_clock hno_const
    let u' : unitInterval := ⟨u, ⟨hu.1.le, hu.2.le⟩⟩
    let v' : unitInterval := ⟨v, ⟨hv.1.le, hv.2.le⟩⟩
    have hlt := hsm
      ⟨(E u').2, by rw [hbr_eq, hy_map_eq, hE_eq u']; simpa [yraw, N17_2Chart.comp, N17_2Chart.run_coe] using hsu⟩
      ⟨(E v').2, by rw [hbr_eq, hy_map_eq, hE_eq v']; simpa [yraw, N17_2Chart.comp, N17_2Chart.run_coe] using hsv⟩
      (show (E u' : ℝ) < (E v' : ℝ) from hE_mono huv)
    simpa [hbr_eq, hy_map_eq, hE_eq u', hE_eq v', yraw, N17_2Chart.comp, N17_2Chart.run_coe] using hlt
  have hmem_shore : ∀ s ∈ Ioo (0 : ℝ) 1,
      InverseOn p.chart (closure half) (c.run s) ∈ N5_3.sideShore e.opp := fun s hs => by
    have hm : c.run s ∈ bank p.chart e.opp := hbank.symm ▸ ⟨s, hs, rfl⟩
    obtain ⟨z, hz, hze⟩ := hm
    rw [← hze, N6_6Branch.inverse_at hsc.1.1 (N5_3.shore_subset e.opp (subset_closure hz))]
    exact subset_closure hz
  constructor
  · intro hs12
    rcases hs12.eq_or_lt with rfl | hlt
    · have : y.run t₁ = y.run t₂ := he₁.symm.trans he₂
      exact (hy_simp ⟨ht₁.1.le, ht₁.2.le⟩ ⟨ht₂.1.le, ht₂.2.le⟩ this).le
    · by_contra hnot
      have ht_gt : t₂ < t₁ := not_le.1 hnot
      have h1 := hheight_c hs₁ hs₂ hlt
      have h2 := hheight_y t₂ ht₂ t₁ ht₁ (he₂ ▸ hmem_shore s₂ hs₂) (he₁ ▸ hmem_shore s₁ hs₁) ht_gt
      rw [← he₁, ← he₂] at h2
      linarith
  · intro ht12
    rcases ht12.eq_or_lt with rfl | hlt
    · have : c.run s₁ = c.run s₂ := he₁.trans he₂.symm
      exact (hc_simp ⟨hs₁.1.le, hs₁.2.le⟩ ⟨hs₂.1.le, hs₂.2.le⟩ this).le
    · by_contra hnot
      have hs_gt : s₂ < s₁ := not_le.1 hnot
      have h1 := hheight_c hs₂ hs₁ hs_gt
      have h2 := hheight_y t₁ ht₁ t₂ ht₂ (he₁ ▸ hmem_shore s₁ hs₁) (he₂ ▸ hmem_shore s₂ hs₂) hlt
      rw [← he₁, ← he₂] at h2
      linarith

end IGBlueprint.Lib.N27_4
