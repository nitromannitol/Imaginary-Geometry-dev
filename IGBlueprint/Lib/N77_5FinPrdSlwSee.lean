import IGBlueprint.Lib.N77_5FinPrdSlwLen
import IGBlueprint.Lib.N77_3FinCmp

/-!
# 77.5, `SecondLaw`: the stubs seen in the lens

`mem_first`, `mem_last`: in the lens with both tips the inner stub is the head of the chord and the outer stub is the tail.
`mem_kept`: together.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric

attribute [-instance] IGBlueprint.curveTopology

namespace IGBlueprint.Lib.N77_5FinPrd.Slw
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N77_2Fin IGBlueprint.Lib.N77_1Fin
open IGBlueprint.Lib.N77_5FinFst (Fam ch Cl exists_cl Rd exists_rd outS once Nice ord_lifts Chord trace_inv invert_exp)

/-- A point of the middle line which is over a point of the open gap is this point. -/
theorem gap_pt {f g : ℝ → ℂ} (h : Core f g) {w : ℂ} (hw : w ∈ Gap f (deck 1 ∘ f)) {x : ℝ} (hx : Complex.exp (g x) = Complex.exp w) :
    g x = w := by
  have hS := (bijOn_gap h.lf (h.lo.trans h.hi)).mapsTo hw
  have ho : ∀ r, Complex.exp w ≠ Complex.exp (f r) := fun r e => hS (Or.inr ⟨_, ⟨r, rfl⟩, e.symm⟩)
  have a1 : g x ∈ (range f)ᶜ := by rintro ⟨r, hr⟩; exact ho r (by rw [← hx, hr])
  have a2 : g x ∈ (range (deck 1 ∘ f))ᶜ := by
    rintro ⟨r, hr⟩
    exact ho r (by rw [← hx, ← hr]; exact N29_5Fin.exp_deck 1 (f r))
  have b1 := (sides_closure h.lf h.lg h.lo).2 (mem_range_self x)
  have b2 := (sides_closure h.lg (proper_deck h.lf 1) h.hi).1 (mem_range_self x)
  obtain ⟨c1, c2, c3, c4, -⟩ := h.lf.sides
  obtain ⟨d1, d2, d3, d4, -⟩ := (proper_deck h.lf 1).sides
  rw [← c4] at a1
  rw [← d4] at a2
  refine (bijOn_gap h.lf (h.lo.trans h.hi)).injOn ⟨a1.resolve_right fun h2 => ?_, a2.resolve_left fun h2 => ?_⟩ hw hx
  · obtain ⟨y, hy, hy'⟩ := _root_.mem_closure_iff.1 b1 _ c2 h2
    exact Set.disjoint_left.1 c3 hy' hy
  · obtain ⟨y, hy, hy'⟩ := _root_.mem_closure_iff.1 b2 _ d1 h2
    exact Set.disjoint_left.1 d3 hy hy'

variable {Y X : Curve} {ι : Type} {L : ι → Lens} (hF : Fam Y L) (hX : Nice X Y) {i : ι} {s t a b : ℝ}
include hF hX

/-- An interior point over a point of the lift is on the chord. -/
theorem seen {τ : ℝ → ℝ} (C : Cl (L i) (relativeLift (heldLift Y) X) (ch Y (L i) X) τ) {p : Sph} (hp : p ∈ half) {r : ℝ}
    (h : lensMap (L i) p = pt (Complex.exp ((relativeLift (heldLift Y) X).pos r))) : ∃ u ∈ Ioo (0 : ℝ) 1, (ch Y (L i) X).run u = p ∧ τ u = r := by
  have hc := core_of_ordered (ord_lifts hX.ord)
  obtain ⟨w, hw, w1, w2⟩ := lens_pt hF i hp
  have h1 := gap_pt hc (Lin.dom_sub (hF.inc i).1 hw) (x := r) (OnePoint.coe_injective (h.symm.trans w2))
  obtain ⟨u, hu, e⟩ := C.onto r (h1 ▸ hw)
  refine ⟨u, hu, ?_, e⟩
  refine lens_inj hF hX i ((chord_of hF hX i).2.2.2 ⟨u, Ioo_subset_Icc_self hu, rfl⟩) hp ?_
  have h2 := (Lin.lift_ok hc (hF.inc i).1).chart _ (C.val u hu).2
  rw [(C.val u hu).1, C.lift u hu] at h2
  rw [h]
  show expPacked ((L i).chart _) = _
  rw [h2, N34_5FinPrj.expPacked_pk, e]

/-- **The inner stub in the lens.** -/
theorem mem_first (T : Two Y (L i) X s t a b) {p : Sph} (hp : p ∈ half) :
    lensMap (L i) p ∈ (retainedPair X s t).1.trace ↔ p ∈ ((ch Y (L i) X).part 0 a).trace := by
  obtain ⟨⟨c, κ, R⟩, -⟩ := rays hX
  have hc := core_of_ordered (ord_lifts hX.ord)
  obtain ⟨τ, C⟩ := exists_cl hc (hF.inc i).1
  have hok := Lin.lift_ok hc (hF.inc i).1
  obtain ⟨a1, a2, a3⟩ := T.one
  obtain ⟨e1, -⟩ := tip_time hc (hF.inc i).1 C a1 a2 (a3.trans (R.finish s))
  have hs := (chord_of hF hX i).1
  rw [N15_1.trace_part _ le_rfl a1.1.le a1.2.le]
  constructor
  · intro h
    have h1 : lensMap (L i) p ∈ ((coordinateRay X).prefixTo s).trace := h
    rw [trace_prefix R.gen, R.trace] at h1
    obtain ⟨_, h2 | ⟨_, ⟨r, hr, rfl⟩, rfl⟩, h3⟩ := h1
    · obtain ⟨w, -, -, w2⟩ := lens_pt hF i hp
      rw [w2, h2] at h3
      exact absurd (OnePoint.coe_injective h3).symm (Complex.exp_ne_zero _)
    obtain ⟨u, hu, rfl, e⟩ := seen hF hX C hp h3.symm
    refine ⟨u, ⟨hu.1.le, ?_⟩, rfl⟩
    by_contra hn
    have h4 := le_antisymm ((e ▸ hr : τ u ≤ c s).trans e1.ge) (C.mono a a1 u hu (not_le.1 hn).le)
    have h5 : (ch Y (L i) X).run u = (ch Y (L i) X).run a := by
      refine lens_inj hF hX i ((chord_of hF hX i).2.2.2 ⟨u, Ioo_subset_Icc_self hu, rfl⟩) a2 ?_
      exact ((C.half hok (Ioo_subset_Icc_self hu) hp).2.trans (by rw [h4])).trans (C.half hok (Ioo_subset_Icc_self a1) a2).2.symm
    exact hn (hs (Ioo_subset_Icc_self hu) (Ioo_subset_Icc_self a1) h5).le
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨h1, h2⟩ := C.half hok ⟨hu.1, hu.2.trans a1.2.le⟩ hp
    rw [show lensMap (L i) ((ch Y (L i) X).run u) = _ from h2]
    exact R.mem_stub (e1 ▸ C.mono u h1 a a1 hu.2)

/-- **The outer stub in the lens.** -/
theorem mem_last (T : Two Y (L i) X s t a b) {p : Sph} (hp : p ∈ half) :
    lensMap (L i) p ∈ (outS (retainedPair X s t)).trace ↔ p ∈ ((ch Y (L i) X).part b 1).trace := by
  obtain ⟨-, d, δ, N⟩ := rays hX
  have hc := core_of_ordered (ord_lifts hX.ord)
  obtain ⟨τ, C⟩ := exists_cl hc (hF.inc i).1
  have hok := Lin.lift_ok hc (hF.inc i).1
  obtain ⟨a1, a2, a3⟩ := T.two
  obtain ⟨e1, -⟩ := tip_time hc (hF.inc i).1 C a1 a2 (a3.trans (out_start N))
  have hs := (chord_of hF hX i).1
  rw [N15_1.trace_part _ a1.1.le a1.2.le le_rfl, show outS (retainedPair X s t) = invertedReverse (orderedPrefix (invertedReverse X) t) from rfl,
    trace_inv]
  constructor
  · rintro ⟨x, hx, hxp⟩
    have h1 : x ∈ ((coordinateRay (invertedReverse X)).prefixTo t).trace := hx
    rw [trace_prefix N.gen, N.trace] at h1
    obtain ⟨w, -, -, w2⟩ := lens_pt hF i hp
    obtain ⟨_, h2 | ⟨_, ⟨r, hr, rfl⟩, rfl⟩, rfl⟩ := h1
    · rw [w2, h2, show invert (pt (0 : ℂ)) = pole from SphereTopology.invert_pt_zero] at hxp
      exact absurd hxp (OnePoint.infty_ne_coe _)
    rw [invert_exp] at hxp
    simp only [ngl, neg_neg] at hxp
    obtain ⟨u, hu, rfl, e⟩ := seen hF hX C hp hxp.symm
    refine ⟨u, ⟨?_, hu.2.le⟩, rfl⟩
    have hr' : r ≤ d t := hr
    by_contra hn
    have h4 := le_antisymm (C.mono u hu b a1 (not_le.1 hn).le) (e1.le.trans (by rw [e]; linarith))
    have h5 : (ch Y (L i) X).run u = (ch Y (L i) X).run b := by
      refine lens_inj hF hX i ((chord_of hF hX i).2.2.2 ⟨u, Ioo_subset_Icc_self hu, rfl⟩) a2 ?_
      exact ((C.half hok (Ioo_subset_Icc_self hu) hp).2.trans (by rw [h4])).trans (C.half hok (Ioo_subset_Icc_self a1) a2).2.symm
    exact hn (hs (Ioo_subset_Icc_self hu) (Ioo_subset_Icc_self a1) h5).ge
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨h1, h2⟩ := C.half hok ⟨a1.1.le.trans hu.1, hu.2⟩ hp
    have h3 := C.mono b a1 u h1 hu.1
    refine ⟨_, N.mem_stub (s := t) (t := -(τ u)) (by linarith), ?_⟩
    rw [invert_exp, show lensMap (L i) ((ch Y (L i) X).run u) = _ from h2]
    simp only [ngl, neg_neg]

theorem mem_kept (T : Two Y (L i) X s t a b) {p : Sph} (hp : p ∈ half) :
    lensMap (L i) p ∈ (retainedPair X s t).1.trace ∪ (outS (retainedPair X s t)).trace ∪ Y.trace ↔
      p ∈ N77_3Fin.kept ((ch Y (L i) X).part 0 a, ((ch Y (L i) X).part b 1).rev) := by
  unfold N77_3Fin.kept
  rw [N14_1.trace_rev_eq, mem_union, mem_union, mem_union, mem_first hF hX T hp, mem_last hF hX T hp]
  exact or_iff_left (lens_off hF hX i hp)

end IGBlueprint.Lib.N77_5FinPrd.Slw
