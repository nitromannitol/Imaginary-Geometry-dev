import IGBlueprint.Lib.N34_4PocketChart
import IGBlueprint.Lib.N29_5PinOrder
import IGBlueprint.Lib.N6_6Region

/-!
The base of the pocket of the second ray in the lens of the complement of the first ray lies over the
left bank of the lens between the second ray and the first ray one sheet up. Piece `pocket_bank` of
`tasks/34.4/MarkSampleRoot.lean`, node 34.4.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_4

open IGBlueprint IGBlueprint.Lib.N29_5
open IGBlueprint.Lib.N34_3 (fp)
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)

/-- A continuous injective real function on a neighbourhood of a point does not tend to `-∞` there. -/
theorem not_tendsto_atBot_of_injOn {h : ℝ → ℝ} {a s b : ℝ} (has : a < s) (hsb : s < b)
    (hc : ContinuousOn h (Icc a b \ {s})) (hi : InjOn h (Icc a b \ {s}))
    (ht : Tendsto h (𝓝[≠] s) atBot) : False := by
  have hab : a ∈ Icc a b \ {s} := ⟨⟨le_rfl, (has.trans hsb).le⟩, has.ne⟩
  have hbb : b ∈ Icc a b \ {s} := ⟨⟨(has.trans hsb).le, le_rfl⟩, hsb.ne'⟩
  set M := min (h a) (h b) - 1 with hM
  have hev : ∀ᶠ x in 𝓝[≠] s, h x < M := ht.eventually (eventually_lt_atBot M)
  have hl : ∀ᶠ x in 𝓝[<] s, h x < M ∧ a < x ∧ x < s := by
    filter_upwards [hev.filter_mono (nhdsWithin_mono s fun x hx => ne_of_lt hx),
      Ioo_mem_nhdsLT has] with x hx hx'
    exact ⟨hx, hx'⟩
  have hr : ∀ᶠ x in 𝓝[>] s, h x < M ∧ s < x ∧ x < b := by
    filter_upwards [hev.filter_mono (nhdsWithin_mono s fun x hx => ne_of_gt hx),
      Ioo_mem_nhdsGT hsb] with x hx hx'
    exact ⟨hx, hx'⟩
  obtain ⟨u, hu, hau, hus⟩ := hl.exists
  obtain ⟨v, hv, hsv, hvb⟩ := hr.exists
  have huv : u < v := hus.trans hsv
  have hMa : M < h a := by
    have := min_le_left (h a) (h b)
    linarith
  have hMb : M < h b := by
    have := min_le_right (h a) (h b)
    linarith
  rcases le_total (h u) (h v) with hle | hle
  · have hsub : Icc a u ⊆ Icc a b \ {s} := fun x hx =>
      ⟨⟨hx.1, hx.2.trans (hus.trans hsb).le⟩, (hx.2.trans_lt hus).ne⟩
    obtain ⟨w, hw, e⟩ := intermediate_value_Icc' hau.le (hc.mono hsub)
      (show h v ∈ Icc (h u) (h a) from ⟨hle, (hv.trans hMa).le⟩)
    have := hi (hsub hw) ⟨⟨(has.trans hsv).le, hvb.le⟩, hsv.ne'⟩ e
    exact absurd (this ▸ hw.2) (not_le.2 huv)
  · have hsub : Icc v b ⊆ Icc a b \ {s} := fun x hx =>
      ⟨⟨(has.trans hsv).le.trans hx.1, hx.2⟩, (hsv.trans_le hx.1).ne'⟩
    obtain ⟨w, hw, e⟩ := intermediate_value_Icc hvb.le (hc.mono hsub)
      (show h u ∈ Icc (h v) (h b) from ⟨hle, (hu.trans hMb).le⟩)
    have := hi (hsub hw) ⟨⟨hau.le, (hus.trans hsb).le⟩, hus.ne⟩ e
    exact absurd (this ▸ hw.1) (not_le.2 huv)

/-- The base of the pocket lies over the left bank of `m`. -/
theorem pocket_bank {k : ℝ} {α β : Ray} {f m : Lens} (S : RoomPair k α β f m) {p : Pocket}
    (hp : p.ofChord (f.transit (fp k) (3*π/2) β)) (hs : p.side = .left)
    (hroom : f.liftMap '' points p.dom = points m.dom) :
    f.chart '' p.base = bank m.chart .left := by
  set c := f.transit (fp k) (3*π/2) β with hcdef
  have hinc : f.incident (sheets (fp k) (π/2) α 0) (sheets (fp k) (π/2) α 1) := S.full.1
  have hfv := hinc.1
  have hmv := S.half.1
  set a := sheets (fp k) (π/2) α 0 with hadef
  set a1 := sheets (fp k) (π/2) α 1 with ha1def
  set b := sheets (fp k) (3*π/2) β 0 with hbdef
  have pa : ProperLine a.pos := properLine_of_line S.strip.1
  have pb : ProperLine b.pos := properLine_of_line S.strip.2.1
  have pa1 : ProperLine a1.pos := properLine_of_line S.strip.2.2.1
  have hbpos : b.pos = Ray.logPath ⊤ β := by
    funext t
    show deck 0 (Ray.logPath ⊤ β t) = _
    simp [deck]
  have cd := Lib.N29_7.chartData_of_walls hfv pa pa1 hinc.2.2
  have cdm := Lib.N29_7.chartData_of_walls hmv pb pa1 S.half.2.2
  obtain ⟨hi1, hi2, hi3⟩ := inverse_chart cd
  set U := onSphere p.dom with hUdef
  have hps : StripChart p.chart U _ _ := hp.2.2.2.2.1
  have hpH : points p.dom ⊆ H := by
    obtain ⟨v, -, hV⟩ := hp.2.2.2.1
    rw [hV]
    exact (connectedComponentIn_subset _ _).trans sdiff_subset
  have hUf : f.chart '' U = m.room := by
    change f.chart '' (pt '' points p.dom) = packed '' points m.dom
    rw [← hroom, image_image, image_image]
    exact image_congr fun w hw => (liftMap_mem hfv (hpH hw)).2
  have hUhalf : U ⊆ half := by
    rintro _ ⟨w, hw, rfl⟩
    exact mem_image_of_mem _ (hpH hw)
  have hclU : closure U ⊆ closure half := closure_mono hUhalf
  have hmroom : m.room ⊆ f.chart '' half := by
    rw [← hUf]
    exact image_mono hUhalf
  have hmcl : closure m.room ⊆ closure f.room := by
    refine closure_mono (image_mono ?_)
    rw [← hroom]
    rintro _ ⟨w, hw, rfl⟩
    exact (liftMap_mem hfv (hpH hw)).1
  -- the trace of the chord is the preimage of the middle line
  have htrace : ∀ x ∈ Lib.N29_7.chartDom, f.chart (pt x) ∈ b.packedLine.trace → pt x ∈ c.trace := by
    intro x hx h
    rw [cd.packed_eq x hx, packed_mem_line b pb, hbpos] at h
    exact (transit_mem k S.full S.strip hx).2 h
  have hcd : ∀ x : ℝ, x ≠ 0 → (x : ℂ) ∈ Lib.N29_7.chartDom := fun x hx =>
    Lib.N29_7.mem_chartDom.2 ⟨by simp, by exact_mod_cast hx⟩
  have hbase : p.base = p.chart '' Side.left.physicalRay := by
    change bank p.chart p.side = _
    rw [hs]
    rfl
  have hbaseL : p.base ⊆ Side.left.physicalRay := by
    have h := hp.2.2.2.2.2.1
    rwa [hs] at h
  have hdisj : Disjoint p.base c.trace := hp.2.2.2.2.2.2.1
  have hneg : ∀ x : ℝ, x ∈ Side.left.ray ↔ x < 0 := fun x => by
    show 0 < (-1 : ℝ) * x ↔ x < 0
    constructor <;> intro h <;> linarith
  -- the walls of `m`
  obtain ⟨hbe, ha1e, hbr, hbl⟩ := S.half.2.2
  obtain ⟨τr, hτr, -, -⟩ := Lib.N29_7.wall_time (e := .right) cdm.bij cdm.cont pb hbe hbr
  obtain ⟨τl, hτl, -, -⟩ := Lib.N29_7.wall_time (e := .left) cdm.bij cdm.cont pa1 ha1e hbl
  have hends : ∀ q ∈ b.packedLine.trace, ∀ x ∈ Lib.N29_7.chartDom, f.chart (pt x) = q →
      pt x ∈ c.trace := fun q hq x hx e => htrace x hx (e ▸ hq)
  have hentry : m.chart (pt 0) ∈ b.packedLine.trace ∧ m.chart pole ∈ b.packedLine.trace := by
    exact ⟨hbe.1, hbe.2.1⟩
  -- the base lies over the left bank of `m`
  have hsub1 : f.chart '' p.base ⊆ bank m.chart .left := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨x, hx, rfl⟩ := hbaseL hz
    have hx0 : x < 0 := (hneg x).1 hx
    have hxc : (x : ℂ) ∈ Lib.N29_7.chartDom := hcd x hx0.ne
    have hxn : realPt x ∉ c.trace := fun h => Set.disjoint_left.1 hdisj hz h
    have hzU : realPt x ∈ closure U := N6_6Region.base_closure hp hz
    have hy : f.chart (realPt x) ∈ closure m.room := by
      rw [← hUf]
      exact ((cd.cont.mono hclU).image_closure) (mem_image_of_mem _ hzU)
    obtain ⟨q, hq, e⟩ := cdm.bij.surjOn hy
    have hxh : realPt x ∈ closure half := N9_8.realPt_mem_closure_half x
    have hxnh : realPt x ∉ half := by
      rintro ⟨w, hw, h⟩
      have h' : w = (x : ℂ) := OnePoint.coe_injective h
      rw [h'] at hw
      have : (0 : ℝ) < ((x : ℂ)).im := hw
      simp at this
    have hqh : q ∉ half := by
      intro h
      have h1 : m.chart q ∈ m.room := hmv.2.1 h
      obtain ⟨w, hw, e'⟩ := hmroom h1
      have := cd.bij.injOn (subset_closure hw) hxh (e'.trans e)
      exact hxnh (this ▸ hw)
    induction q using OnePoint.rec with
    | infty =>
      exact absurd (hends _ hentry.2 x hxc e.symm) hxn
    | coe w =>
      have hw0 : 0 ≤ w.im := by
        have h : w ∈ closure H := by
          have : (pt w : Sph) ∈ closure half := hq
          rw [show half = pt '' H from rfl] at this
          exact (OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image H ▸ this)
        rw [show H = {z : ℂ | 0 < z.im} from rfl, Complex.closure_setOfPred_lt_im] at h
        exact h
      have hw1 : w.im = 0 := by
        refine le_antisymm (not_lt.1 fun h => hqh (mem_image_of_mem _ h)) hw0
      obtain ⟨t, rfl⟩ : ∃ t : ℝ, (t : ℂ) = w :=
        ⟨w.re, Complex.ext (by simp) (by simp [hw1])⟩
      rcases lt_trichotomy t 0 with ht | ht | ht
      · exact ⟨realPt t, ⟨t, (hneg t).2 ht, rfl⟩, e⟩
      · subst ht
        exact absurd (hends _ hentry.1 x hxc e.symm) hxn
      · have h1 := hτr t (show 0 < (1 : ℝ) * t by rwa [one_mul])
        have h2 : f.chart (pt x) ∈ b.packedLine.trace := by
          have e' : f.chart (pt x) = packed (b.pos (τr t)) := e.symm.trans h1
          rw [e', packed_mem_line b pb]
          exact mem_range_self _
        exact absurd (htrace x hxc h2) hxn
  refine Subset.antisymm hsub1 ?_
  -- the left bank of `m` lies under the base
  set g : ℝ → Sph := fun t => InverseOn f.chart (closure half) (m.chart (pt (t : ℂ))) with hgdef
  have hth : ∀ t : ℝ, pt (t : ℂ) ∈ closure half := N9_8.realPt_mem_closure_half
  have hmy : ∀ t : ℝ, m.chart (pt (t : ℂ)) ∈ closure m.room := fun t => cdm.bij.mapsTo (hth t)
  have hg : ∀ t : ℝ, g t ∈ closure half ∧ f.chart (g t) = m.chart (pt (t : ℂ)) :=
    fun t => hi2 _ (hmcl (hmy t))
  have hgc : Continuous g := by
    refine hi3.comp_continuous ?_ fun t => hmcl (hmy t)
    exact cdm.cont.comp_continuous (OnePoint.continuous_coe.comp Complex.continuous_ofReal) hth
  have hgi : InjOn g (Iio 0) := by
    intro s _ t _ h
    have h1 : m.chart (pt (s : ℂ)) = m.chart (pt (t : ℂ)) := by
      rw [← (hg s).2, ← (hg t).2, h]
    have h2 := cdm.bij.injOn (hth s) (hth t) h1
    exact_mod_cast OnePoint.coe_injective h2
  have hgU : ∀ t : ℝ, g t ∈ closure U := by
    intro t
    have h1 : g t ∈ closure (InverseOn f.chart (closure half) '' m.room) :=
      (hi3.mono hmcl).image_closure (mem_image_of_mem _ (hmy t))
    refine closure_mono ?_ h1
    rw [← hUf]
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    rw [hi1 w (subset_closure (hUhalf hw))]
    exact hw
  -- a point of the left bank is not on the right bank of `f`
  have hleft : ∀ t : ℝ, t < 0 → m.chart (pt (t : ℂ)) = packed (a1.pos (τl t)) := fun t ht =>
    hτl t ((hneg t).2 ht)
  have hgR : ∀ t : ℝ, t < 0 → g t = pole ∨ ∃ x : ℝ, x ≤ 0 ∧ g t = realPt x := by
    intro t ht
    have hgt := (hg t).1
    have hna1 : ∀ w ∈ H, f.liftMap w ∉ range a1.pos := by
      intro w hw h
      have h1 := (liftMap_mem hfv hw).1
      obtain ⟨v, -, hcomp⟩ := hinc.2.1
      have h2 : f.liftMap w ∈ a.gapRegion a1 := by
        rw [hcomp] at h1
        exact connectedComponentIn_subset _ _ h1
      have h3 : f.liftMap w ∈ downSet a1.pos := h2.2
      exact (pa1.sides.2.2.2.1.subset (Or.inr h3)) h
    have hgh : g t ∉ half := by
      rintro ⟨w, hw, e⟩
      have h1 : packed (f.liftMap w) = packed (a1.pos (τl t)) := by
        rw [← (liftMap_mem hfv hw).2, e, (hg t).2, hleft t ht]
      exact hna1 w hw ⟨_, (Lib.N34_3.packed_injective h1).symm⟩
    induction hq : g t using OnePoint.rec with
    | infty => exact Or.inl rfl
    | coe w =>
      right
      rw [hq] at hgt hgh
      have hw0 : 0 ≤ w.im := by
        have h : w ∈ closure H := by
          have : (pt w : Sph) ∈ closure half := hgt
          rw [show half = pt '' H from rfl] at this
          exact (OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image H ▸ this)
        rw [show H = {z : ℂ | 0 < z.im} from rfl, Complex.closure_setOfPred_lt_im] at h
        exact h
      have hw1 : w.im = 0 := le_antisymm (not_lt.1 fun h => hgh (mem_image_of_mem _ h)) hw0
      obtain ⟨x, rfl⟩ : ∃ x : ℝ, (x : ℂ) = w := ⟨w.re, Complex.ext (by simp) (by simp [hw1])⟩
      refine ⟨x, not_lt.1 fun hx => ?_, rfl⟩
      -- the order of the contacts of the two outer walls
      have ho := pinOrder S.strip
      obtain ⟨hfa, hfa1, hfr, hfl⟩ := hinc.2.2
      obtain ⟨τ, hτ, -, -⟩ := Lib.N29_7.wall_time (e := .right) cd.bij cd.cont pa hfa hfr
      have hy : f.chart (pt (x : ℂ)) = m.chart (pt (t : ℂ)) := by
        have := (hg t).2
        rwa [hq] at this
      have hyR : f.chart (pt (x : ℂ)) ∈ bank f.chart .right :=
        ⟨realPt x, N9_8.mem_physicalRay.2 (show 0 < (1 : ℝ) * x by rwa [one_mul]), rfl⟩
      have hyA : f.chart (pt (x : ℂ)) ∈ (a.packedLine.between f.entry f.exit).openTrace := by
        rw [hfr]
        exact hyR
      have hyA1 : f.chart (pt (x : ℂ)) ∈ a1.packedLine.trace := by
        rw [hy, hleft t ht, packed_mem_line a1 pa1]
        exact mem_range_self _
      have hnotL : f.chart (pt (x : ℂ)) ∉ bank f.chart .left := by
        rintro ⟨_, ⟨r, hr, rfl⟩, e⟩
        have h1 := cd.bij.injOn (N9_8.realPt_mem_closure_half r) (hth x) e
        have h2 : r = x := N9_8.realPt_injective h1
        have h3 : r < 0 := (hneg r).1 hr
        linarith
      refine hnotL ?_
      rw [← hfl]
      set y := f.chart (pt (x : ℂ)) with hydef
      -- times of the ends and of the point on the two walls
      have key : ∀ e₀ e₁ : Sph, a.packedLine.precedes e₀ e₁ → a1.packedLine.precedes e₀ e₁ →
          y ∈ (a.packedLine.between e₀ e₁).openTrace → y ∈ a1.packedLine.trace →
          e₀ ≠ e₁ → e₀ ∈ a1.packedLine.trace → e₁ ∈ a1.packedLine.trace →
          y ∈ (a1.packedLine.between e₀ e₁).openTrace := by
        intro e₀ e₁ h01 h01' hyo hy1 hne h0m h1m
        have hA := curve_facts (line_facts pa).1 (line_facts pa).2
        have hA1 := curve_facts (line_facts pa1).1 (line_facts pa1).2
        simp only [packedLine_eq] at h01 h01' hyo hy1 h0m h1m ⊢
        rw [hA1.2.1] at hy1 h0m h1m
        obtain ⟨u0, hu0, eu0⟩ : e₀ ∈ packedPath a.pos '' Icc 0 1 := hA.2.1 ▸ h01.1
        obtain ⟨u1, hu1, eu1⟩ : e₁ ∈ packedPath a.pos '' Icc 0 1 := hA.2.1 ▸ h01.2.1
        have hu01 : u0 < u1 := by
          refine lt_of_le_of_ne ((hA.2.2.1 u0 hu0 u1 hu1).1 (by rw [eu0, eu1]; exact h01))
            fun h => hne (by rw [← eu0, ← eu1, h])
        rw [← eu0, ← eu1, hA.2.2.2.2 u0 hu0 u1 hu1 hu01] at hyo
        obtain ⟨u, hu, eu⟩ := hyo
        have huI : u ∈ Icc (0 : ℝ) 1 := ⟨hu0.1.trans hu.1.le, hu.2.le.trans hu1.2⟩
        have hpin : ∀ s ∈ Icc (0 : ℝ) 1, packedPath a.pos s ∈ packedPath a1.pos '' Icc 0 1 →
            packedPath a.pos s ∈ Pins a a1 := by
          intro s hs' h
          refine ⟨?_, ?_⟩
          · rw [packedLine_eq, hA.2.1]
            exact mem_image_of_mem _ hs'
          · rw [packedLine_eq, hA1.2.1]
            exact h
        have p0 := hpin u0 hu0 (eu0 ▸ h0m)
        have p1 := hpin u1 hu1 (eu1 ▸ h1m)
        have py := hpin u huI (by rw [eu]; exact hy1)
        have o1 := (ho.2.2.2 _ p0 _ py (by
          rw [packedLine_eq, hA.2.2.1 u0 hu0 u huI]; exact hu.1.le)).1
        have o2 := (ho.2.2.2 _ py _ p1 (by
          rw [packedLine_eq, hA.2.2.1 u huI u1 hu1]; exact hu.2.le)).1
        rw [eu0, eu, packedLine_eq] at o1
        rw [eu, eu1, packedLine_eq] at o2
        obtain ⟨v0, hv0, ev0⟩ := h0m
        obtain ⟨v1, hv1, ev1⟩ := h1m
        obtain ⟨v, hv, ev⟩ := hy1
        rw [← ev0, ← ev] at o1
        rw [← ev, ← ev1] at o2
        rw [hA1.2.2.1 v0 hv0 v hv] at o1
        rw [hA1.2.2.1 v hv v1 hv1] at o2
        have hy0 : y ≠ e₀ := by
          rw [← eu, ← eu0]
          exact fun h => hu.1.ne' ((line_facts pa).2 huI hu0 h)
        have hy1' : y ≠ e₁ := by
          rw [← eu, ← eu1]
          exact fun h => hu.2.ne ((line_facts pa).2 huI hu1 h)
        have l1 : v0 < v := lt_of_le_of_ne o1 fun h => hy0 (by rw [← ev, ← ev0, h])
        have l2 : v < v1 := lt_of_le_of_ne o2 fun h => hy1' (by rw [← ev, ← ev1, h])
        rw [← ev0, ← ev1, hA1.2.2.2.2 v0 hv0 v1 hv1 (l1.trans l2), ← ev]
        exact mem_image_of_mem _ ⟨l1, l2⟩
      have hmem : ∀ q : Sph, ∀ L : Curve, ∀ q' : Sph, L.precedes q q' → q ∈ L.trace ∧ q' ∈ L.trace := by
        intro q L q' h
        exact ⟨h.1, h.2.1⟩
      have hne : f.entry ≠ f.exit := by
        intro h
        have h0 : pt 0 ∈ closure half := by simpa [realPt] using N9_8.realPt_mem_closure_half 0
        have := cd.bij.injOn h0 Lib.N29_7.pole_mem_closureHalf h
        exact OnePoint.coe_ne_infty _ this
      exact key _ _ hfa hfa1 hyA hyA1 hne (hmem _ _ _ hfa1).1 (hmem _ _ _ hfa1).2
  -- a point of the left bank of `m` off the chord lies under the base
  have hinbase : ∀ t : ℝ, g t ∉ c.trace → t < 0 → g t ∈ p.base := by
    intro t htc ht
    rcases N6_6Region.closed_cases hp (hgU t) with h | h | ⟨r, hr, e⟩
    · have hhalf' := hUhalf h
      rcases hgR t ht with h' | ⟨x, -, h'⟩
      · rw [h'] at hhalf'
        obtain ⟨w, -, e⟩ := hhalf'
        exact absurd e (OnePoint.coe_ne_infty w)
      · rw [h'] at hhalf'
        obtain ⟨w, hw, e⟩ := hhalf'
        have h'' : w = (x : ℂ) := OnePoint.coe_injective e
        rw [h''] at hw
        have : (0 : ℝ) < ((x : ℂ)).im := hw
        simp at this
    · exact h
    · exact absurd ⟨r, ⟨hp.1.trans hr.1, hr.2.trans hp.2.2.1⟩, e⟩ htc
  -- values of the finite part
  set v : ℝ → ℝ := fun t => (value (g t)).re with hvdef
  have hv : ∀ t : ℝ, t < 0 → g t ≠ pole → v t ≤ 0 ∧ g t = realPt (v t) := by
    intro t ht hne
    rcases hgR t ht with h | ⟨x, hx, h⟩
    · exact absurd h hne
    · have : v t = x := by
        change (value (g t)).re = x
        rw [h]
        rfl
      rw [this]
      exact ⟨hx, h⟩
  have hvc : ∀ s : Set ℝ, (∀ t ∈ s, t < 0 ∧ g t ≠ pole) → ContinuousOn v s := by
    intro s hs' t ht
    refine Complex.continuous_re.continuousAt.comp_continuousWithinAt ?_
    have h3 : ContinuousAt value (g t) := by
      rw [(hv t (hs' t ht).1 (hs' t ht).2).2]
      refine OnePoint.isOpenEmbedding_coe.continuousAt_iff.1 ?_
      exact continuousAt_id
    exact h3.comp_continuousWithinAt hgc.continuousWithinAt
  have hvi : ∀ s : Set ℝ, (∀ t ∈ s, t < 0 ∧ g t ≠ pole) → InjOn v s := by
    intro s hs' x hx y hy h
    refine hgi (hs' x hx).1 (hs' y hy).1 ?_
    rw [(hv x (hs' x hx).1 (hs' x hx).2).2, (hv y (hs' y hy).1 (hs' y hy).2).2, h]
  have hpole1 : ∀ t : ℝ, t < 0 → g t = pole → ∀ᶠ u in 𝓝[≠] t, u < 0 ∧ g u ≠ pole := by
    intro t ht h
    filter_upwards [(eventually_lt_nhds ht).filter_mono nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin] with u hu hut
    exact ⟨hu, fun h' => hut (hgi hu ht (h'.trans h.symm))⟩
  have hnp : ∀ t : ℝ, t < 0 → g t ≠ pole := by
    intro t ht h
    obtain ⟨l, r, ⟨hl, hr⟩, hlr⟩ := mem_nhds_iff_exists_Ioo_subset.1
      (show {u : ℝ | u ≠ t → u < 0 ∧ g u ≠ pole} ∈ 𝓝 t from
        eventually_nhdsWithin_iff.1 (hpole1 t ht h))
    have hsub : ∀ u ∈ Icc ((l + t)/2) ((t + r)/2) \ {t}, u < 0 ∧ g u ≠ pole := fun u hu =>
      hlr ⟨by linarith [hu.1.1], by linarith [hu.1.2]⟩ (by simpa using hu.2)
    refine not_tendsto_atBot_of_injOn (h := v) (a := (l + t)/2) (s := t) (b := (t + r)/2)
      (by linarith) (by linarith) (hvc _ hsub) (hvi _ hsub) ?_
    refine tendsto_atBot.2 fun M => ?_
    have hopen : IsOpen ((pt '' {z : ℂ | ¬ ‖z‖ ≤ |M|})ᶜᶜ ∪ {pole} : Set Sph) := by
      rw [compl_compl]
      have hK : IsCompact (Metric.closedBall (0 : ℂ) |M|) := isCompact_closedBall _ _
      have : (pt '' {z : ℂ | ¬ ‖z‖ ≤ |M|}) ∪ {pole} =
          (pt '' Metric.closedBall (0 : ℂ) |M|)ᶜ := by
        ext q
        induction q using OnePoint.rec with
        | infty =>
          constructor
          · rintro _ ⟨z, -, e⟩
            exact OnePoint.coe_ne_infty z e
          · exact fun _ => Or.inr rfl
        | coe z =>
          constructor
          · rintro (⟨w, hw, e⟩ | e) ⟨w', hw', e'⟩
            · rw [show w' = w from OnePoint.coe_injective (e'.trans e.symm)] at hw'
              exact hw (by simpa using hw')
            · exact OnePoint.coe_ne_infty z e
          · intro h
            refine Or.inl ⟨z, fun hz => h ⟨z, by simpa using hz, rfl⟩, rfl⟩
      rw [this]
      exact (hK.image OnePoint.continuous_coe).isClosed.isOpen_compl
    rw [compl_compl] at hopen
    have hmem : g t ∈ (pt '' {z : ℂ | ¬ ‖z‖ ≤ |M|}) ∪ {pole} := Or.inr h
    have hev := hgc.continuousAt.preimage_mem_nhds (hopen.mem_nhds hmem)
    filter_upwards [hpole1 t ht h, mem_nhdsWithin_of_mem_nhds hev] with u hu hu'
    obtain ⟨hv0, hvg⟩ := hv u hu.1 hu.2
    rcases hu' with ⟨z, hz, e⟩ | e
    · have hz' : z = (v u : ℂ) := OnePoint.coe_injective (e.trans hvg)
      rw [hz'] at hz
      have h1 : |M| < |v u| := by
        have := not_le.1 hz
        rwa [Complex.norm_real, Real.norm_eq_abs] at this
      rw [abs_of_nonpos hv0] at h1
      linarith [neg_abs_le M]
    · exact absurd e hu.2
  -- the chord meets the left bank of `m` on a set with empty interior
  have hdense : ∀ x y : ℝ, x < y → y < 0 → ∃ t ∈ Ioo x y, g t ∉ c.trace := by
    intro x y hxy hy0
    by_contra hcon
    push Not at hcon
    have hsub : ∀ t ∈ Icc x y, t < 0 ∧ g t ≠ pole := fun t ht =>
      ⟨ht.2.trans_lt hy0, hnp t (ht.2.trans_lt hy0)⟩
    have hsub' : Ioo x y ⊆ Icc x y := Ioo_subset_Icc_self
    have hcont := hvc (Icc x y) hsub
    have hinj := hvi (Icc x y) hsub
    set z := (x + y)/2 with hz
    have hz1 : x < z := by rw [hz]; linarith
    have hz2 : z < y := by rw [hz]; linarith
    have hne : v x ≠ v z := fun h => hz1.ne (hinj ⟨le_rfl, hxy.le⟩ ⟨hz1.le, hz2.le⟩ h)
    have hIV : Ioo (min (v x) (v z)) (max (v x) (v z)) ⊆ v '' Ioo x y := by
      intro w hw
      have h1 : uIcc x z = Icc x z := uIcc_of_le hz1.le
      have h2 : w ∈ uIcc (v x) (v z) := Ioo_subset_Icc_self hw
      obtain ⟨t, ht, e⟩ := intermediate_value_uIcc
        (hcont.mono (h1 ▸ Icc_subset_Icc_right hz2.le)) h2
      rw [h1] at ht
      refine ⟨t, ⟨lt_of_le_of_ne ht.1 fun h => ?_, ht.2.trans_lt hz2⟩, e⟩
      rw [← h] at e
      rw [← e] at hw
      rcases le_total (v x) (v z) with hle | hle
      · rw [min_eq_left hle] at hw
        exact lt_irrefl _ hw.1
      · rw [max_eq_left hle] at hw
        exact lt_irrefl _ hw.2
    have hint : Ioo (min (v x) (v z)) (max (v x) (v z)) ⊆ c.realTrace ∩ Side.left.ray := by
      intro w hw
      obtain ⟨t, ht, rfl⟩ := hIV hw
      have htt := hsub t (hsub' ht)
      have h1 := hv t htt.1 htt.2
      refine ⟨?_, (hneg _).2 ?_⟩
      · change realPt (v t) ∈ c.trace
        rw [← h1.2]
        exact hcon t ht
      · have h2 : max (v x) (v z) ≤ 0 := max_le (hv x (hxy.trans hy0) (hsub x ⟨le_rfl, hxy.le⟩).2).1
          (hv z (hz2.trans hy0) (hsub z ⟨hz1.le, hz2.le⟩).2).1
        exact hw.2.trans_le h2
    have h1 := interior_maximal hint isOpen_Ioo
    rw [show interior (c.realTrace ∩ Side.left.ray) = ∅ from S.free] at h1
    exact (nonempty_Ioo.2 (min_lt_max.2 hne)).ne_empty (subset_empty_iff.1 h1)
  -- conclusion
  have hgbase : ∀ t : ℝ, t < 0 → g t ∈ p.base := by
    intro t ht
    obtain ⟨x, ⟨hx1, hx2⟩, hxc⟩ := hdense (t - 1) t (by linarith) ht
    obtain ⟨y, ⟨hy1, hy2⟩, hyc⟩ := hdense t (t/2) (by linarith) (by linarith)
    have hy0 : y < 0 := by linarith
    have hx0 : x < 0 := by linarith
    have hbx := hinbase x hxc hx0
    have hby := hinbase y hyc hy0
    set B : Set ℝ := (fun r : ℝ => (value (p.chart (realPt r))).re) '' Side.left.ray with hBdef
    have hpr : ∀ r ∈ Side.left.ray, ∃ s ∈ Side.left.ray, p.chart (realPt r) = realPt s := by
      intro r hr
      have h1 : p.chart (realPt r) ∈ p.base := by
        rw [hbase]
        exact mem_image_of_mem _ ⟨r, hr, rfl⟩
      obtain ⟨s, hs', e⟩ := hbaseL h1
      exact ⟨s, hs', e.symm⟩
    have hmemB : ∀ s : ℝ, realPt s ∈ p.base → s ∈ B := by
      intro s hs'
      rw [hbase] at hs'
      obtain ⟨_, ⟨r, hr, rfl⟩, e⟩ := hs'
      refine ⟨r, hr, ?_⟩
      change (value (p.chart (realPt r))).re = s
      rw [e]
      rfl
    have hBmem : ∀ s ∈ B, realPt s ∈ p.base := by
      rintro _ ⟨r, hr, rfl⟩
      obtain ⟨s, -, e⟩ := hpr r hr
      have : (value (p.chart (realPt r))).re = s := by
        rw [e]
        rfl
      change realPt (value (p.chart (realPt r))).re ∈ p.base
      rw [this, ← e, hbase]
      exact mem_image_of_mem _ ⟨r, hr, rfl⟩
    have hBc : IsPreconnected B := by
      have h1 : IsPreconnected Side.left.ray := by
        have : Side.left.ray = Iio (0 : ℝ) := by
          ext r
          exact hneg r
        rw [this]
        exact isPreconnected_Iio
      refine h1.image _ fun r hr => ?_
      refine Complex.continuous_re.continuousAt.comp_continuousWithinAt ?_
      obtain ⟨s, -, e⟩ := hpr r hr
      have h3 : ContinuousAt value (p.chart (realPt r)) := by
        rw [e]
        refine OnePoint.isOpenEmbedding_coe.continuousAt_iff.1 ?_
        exact continuousAt_id
      have h4 : ContinuousOn p.chart (closure half) := hps.1.1.2
      have h5 : ContinuousWithinAt (fun u : ℝ => p.chart (realPt u)) Side.left.ray r :=
        (h4.comp (OnePoint.continuous_coe.comp Complex.continuous_ofReal).continuousOn
          fun u _ => hth u) r hr
      exact ContinuousAt.comp_continuousWithinAt (f := fun u : ℝ => p.chart (realPt u)) h3 h5
    have hxg := hv x hx0 (hnp x hx0)
    have hyg := hv y hy0 (hnp y hy0)
    have htg := hv t ht (hnp t ht)
    have hxB : v x ∈ B := hmemB _ (hxg.2 ▸ hbx)
    have hyB : v y ∈ B := hmemB _ (hyg.2 ▸ hby)
    have hsub : ∀ u ∈ Icc x y, u < 0 ∧ g u ≠ pole := fun u hu =>
      ⟨hu.2.trans_lt hy0, hnp u (hu.2.trans_lt hy0)⟩
    have htI : t ∈ Icc x y := ⟨hx2.le, hy1.le⟩
    have htB : v t ∈ B := by
      have hord := hBc.ordConnected
      rcases (hvc _ hsub).strictMonoOn_of_injOn_Icc' (hx2.trans hy1).le (hvi _ hsub) with hm | hm
      · exact hord.out hxB hyB ⟨(hm ⟨le_rfl, htI.1.trans htI.2⟩ htI hx2).le,
          (hm htI ⟨htI.1.trans htI.2, le_rfl⟩ hy1).le⟩
      · exact hord.out hyB hxB ⟨(hm htI ⟨htI.1.trans htI.2, le_rfl⟩ hy1).le,
          (hm ⟨le_rfl, htI.1.trans htI.2⟩ htI hx2).le⟩
    rw [htg.2]
    exact hBmem _ htB
  rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
  have ht0 : t < 0 := (hneg t).1 ht
  exact ⟨g t, hgbase t ht0, (hg t).2⟩

end IGBlueprint.Lib.N34_4
