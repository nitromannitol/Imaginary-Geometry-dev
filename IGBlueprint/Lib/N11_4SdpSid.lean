import IGBlueprint.Lib.N11_4RdlBox
import IGBlueprint.Lib.N11_4AvtTop
import IGBlueprint.Lib.N57_2FinHol
import IGBlueprint.Lib.N11_4SdpWal
import IGBlueprint.Lib.N15_3Access
import IGBlueprint.Lib.N37_3MC

/-!
# Node 11.4, the departure of a walk: the side of a middle

`Sid s T p`: off the closed set `T` (a middle) and the ray opposite to `s`, the point `p` is joined to a point below the line; so `p` lies on
the side `s` of the middle. `sid_region`, `sid_lane`: a point of the box lies in the lane if and only if it lies on this side. `sid_swap`: the side
stays when a piece of the middle is changed. `meas_sid`: it is a Borel condition on the middle.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N11_4Sdp

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdl

/-- The closed ray opposite to `s`. -/
def Bar (s : Side) : Set Sph := closure s.opp.physicalRay

theorem bar_half (s : Side) : Bar s ⊆ halfᶜ := N11_4F.physicalRay_compl_half _

theorem bar_shut (s : Side) : Bar s ⊆ closure half := by
  refine closure_minimal ?_ isClosed_closure
  rintro _ ⟨x, -, rfl⟩
  exact N7_3Fin.realPt_mem x

theorem bar_conn (s : Side) : IsPreconnected (Bar s) := by
  refine IsPreconnected.closure ?_
  have h : Convex ℝ s.opp.ray := by
    intro x hx y hy a b ha hb hab
    have h1 : 0 < s.opp.sign * x := hx
    have h2 : 0 < s.opp.sign * y := hy
    show 0 < s.opp.sign * (a * x + b * y)
    have e : s.opp.sign * (a * x + b * y) = a * (s.opp.sign * x) + b * (s.opp.sign * y) := by ring
    rw [e]
    rcases ha.eq_or_lt with h | h
    · have hb1 : b = 1 := by linarith
      rw [← h, hb1]; linarith
    · have := mul_pos h h1
      have := mul_nonneg hb h2.le
      linarith
  exact h.isPreconnected.image _ (OnePoint.continuous_coe.comp Complex.continuous_ofReal).continuousOn

theorem bar_zero (s : Side) : pt 0 ∈ Bar s := ray_closure _ ⟨0, ⟨le_rfl, zero_le_one⟩, (N9_4Fin.ray_chord s.opp).1⟩
theorem bar_pole (s : Side) : pole ∈ Bar s := ray_closure _ ⟨1, ⟨zero_le_one, le_rfl⟩, (N9_4Fin.ray_chord s.opp).2.1⟩

theorem ray_bar {s : Side} {w : Sph} (hw : w ∈ s.physicalRay) : w ∉ Bar s := by
  obtain ⟨x, hx, rfl⟩ := hw
  intro h
  have hx' : 0 < s.sign * x := hx
  rcases N14_1.closure_physicalRay _ h with e | ⟨y, hy, e⟩
  · exact OnePoint.coe_ne_infty _ e
  · have e1 : y = x := Complex.ofReal_injective (OnePoint.coe_injective e)
    have h2 : 0 ≤ s.opp.sign * x := e1 ▸ hy
    have e2 : s.opp.sign = -s.sign := by cases s <;> simp [Side.opp, Side.sign]
    rw [e2] at h2
    linarith

/-- The point `p` lies on the side `s` of `T`. -/
def Sid (s : Side) (T : Set Sph) (p : Sph) : Prop := ∃ E : Set Sph, IsPreconnected E ∧ p ∈ E ∧ low_l ∈ E ∧ Disjoint E (T ∪ Bar s)

theorem l_bar (s : Side) : low_l ∉ Bar s := fun h => l_off (bar_shut s h)

theorem Sid.mono {s : Side} {T T' : Set Sph} {p : Sph} (h : Sid s T p) (hT : T' ⊆ T) : Sid s T' p := by
  obtain ⟨E, h1, h2, h3, h4⟩ := h
  exact ⟨E, h1, h2, h3, h4.mono_right (union_subset_union_left _ hT)⟩

/-- The side is the same along a connected set off the middle and off the ray. -/
theorem Sid.along {s : Side} {T K : Set Sph} {p q : Sph} (h : Sid s T p) (hK : IsPreconnected K) (hd : Disjoint K (T ∪ Bar s)) (hp : p ∈ K) (hq : q ∈ K) :
    Sid s T q := by
  obtain ⟨E, h1, h2, h3, h4⟩ := h
  exact ⟨K ∪ E, hK.union _ hp h2 h1, Or.inl hq, Or.inr h3, hd.union_left h4⟩

/-- **A region beside `T` with a point of the ray `s` in its closure lies on the side `s`.** -/
theorem sid_region {s : Side} {V T : Set Sph} (hV : IsPreconnected V) (hVh : V ⊆ half) (cT : IsClosed T) (hT : T ⊆ closure half) (hd : Disjoint V T)
    {w : Sph} (hw : w ∈ s.physicalRay) (wT : w ∉ T) (wV : w ∈ closure V) {p : Sph} (hp : p ∈ V) : Sid s T p := by
  have : LocallyConnectedSpace Sph := inferInstance
  set O : Set Sph := (T ∪ Bar s)ᶜ with hO
  have oO : IsOpen O := (cT.union isClosed_closure).isOpen_compl
  have wO : w ∈ O := fun h => h.elim wT (ray_bar hw)
  set C := connectedComponentIn O w with hC
  have oC : IsOpen C := oO.connectedComponentIn
  have wC : w ∈ C := mem_connectedComponentIn wO
  have cC : IsPreconnected C := isPreconnected_connectedComponentIn
  have big : ∀ K : Set Sph, IsPreconnected K → K ⊆ O → w ∈ closure K → K ⊆ C := fun K hK h hw' => by
    obtain ⟨z, hz, hzK⟩ := _root_.mem_closure_iff.1 hw' C oC wC
    have h1 := hK.subset_connectedComponentIn hzK h
    rwa [← connectedComponentIn_eq hz] at h1
  have h1 : V ⊆ C := big V hV (fun z hz h => h.elim (disjoint_left.1 hd hz) fun k => bar_half s k (hVh hz)) wV
  have h2 : (closure half)ᶜ ⊆ C := big _ N57_2Fin.lower_conn (fun z hz h => hz (h.elim (fun k => hT k) fun k => bar_shut s k)) (by
    obtain ⟨x, -, rfl⟩ := hw
    rw [_root_.mem_closure_iff]
    intro U oU hU
    by_contra hn
    have hs : U ⊆ closure half := fun z hz => by
      by_contra k
      exact hn ⟨z, hz, k⟩
    exact N17_2Chart.mem_half.not.2 (by simp) (N57_2Fin.open_half oU hs hU))
  exact ⟨C, cC, h1 hp, h2 l_off, disjoint_left.2 fun z hz => connectedComponentIn_subset _ _ hz⟩

/-- Two points of the half-plane on one side of `T` are joined in the half-plane. -/
theorem sid_half {s : Side} {T : Set Sph} (cT : IsClosed T) (hT : T ∩ halfᶜ ⊆ Bar s) {p q : Sph} (hp : p ∈ half) (hq : q ∈ half)
    (h1 : Sid s T p) (h2 : Sid s T q) : ∃ E : Set Sph, IsPreconnected E ∧ p ∈ E ∧ q ∈ E ∧ Disjoint E (T ∪ halfᶜ) := by
  obtain ⟨E, a1, a2, a3, a4⟩ := h1
  obtain ⟨F, b1, b2, b3, b4⟩ := h2
  have cH : IsClosed (halfᶜ : Set Sph) := N1_1.isOpen_half.isClosed_compl
  have e : (T ∪ Bar s) ∩ halfᶜ = Bar s := by
    refine Subset.antisymm ?_ fun z hz => ⟨Or.inr hz, bar_half s hz⟩
    rintro z ⟨h | h, k⟩
    exacts [hT ⟨h, k⟩, h]
  obtain ⟨G, c1, c2, c3, c4⟩ := N11_4Rba.jan_join (A := T ∪ Bar s) (B := halfᶜ) (cT.union isClosed_closure) cH (e.symm ▸ bar_conn s)
    (a1.union _ a3 b3 b1) N57_2Fin.half_conn (a4.union_left b4) disjoint_compl_right (Or.inl a2) (Or.inr b2) hp hq
  exact ⟨G, c1, c2, c3, c4.mono_right (union_subset_union_left _ subset_union_left)⟩

/-- **A point on the side `s` of the middle, beside the wall `Y`, lies in the region between the two.** `N` is a window in which `Y` lies on the line. -/
theorem sid_lane {s : Side} {V T Y N : Set Sph} (hV : IsComp (half \ (Y ∪ T)) V) (cT : IsClosed T) (cY : IsClosed Y) (hT : T ∩ halfᶜ ⊆ Bar s)
    (hYT : Y ∩ T ⊆ halfᶜ) (oN : IsOpen N) (cN : IsPreconnected (half ∩ N)) (hN : Y ∩ N ⊆ halfᶜ)
    (hTs : T ⊆ closure half) {w : Sph} (hw : w ∈ s.physicalRay) (wT : w ∉ T) (wV : w ∈ closure V) (wN : w ∈ N)
    {p : Sph} (hp : p ∈ half ∩ N) (h : Sid s T p) : p ∈ V := by
  obtain ⟨z₀, hz₀, eV⟩ := hV
  have sV : V ⊆ half \ (Y ∪ T) := eV ▸ connectedComponentIn_subset _ _
  have cV : IsPreconnected V := eV ▸ isPreconnected_connectedComponentIn
  obtain ⟨q, qN, qV⟩ := _root_.mem_closure_iff.1 wV N oN wN
  have hq : Sid s T q := sid_region cV (fun z hz => (sV hz).1) cT hTs (disjoint_left.2 fun z hz k => (sV hz).2 (Or.inr k)) hw wT wV qV
  obtain ⟨E, a1, a2, a3, a4⟩ := sid_half cT hT hp.1 (sV qV).1 h hq
  have cH : IsClosed (halfᶜ : Set Sph) := N1_1.isOpen_half.isClosed_compl
  have e : (T ∪ halfᶜ) ∩ (Y ∪ halfᶜ) = halfᶜ := by
    refine Subset.antisymm ?_ fun z hz => ⟨Or.inr hz, Or.inr hz⟩
    rintro z ⟨h | h, k | k⟩
    exacts [hYT ⟨k, h⟩, k, h, h]
  obtain ⟨G, c1, c2, c3, c4⟩ := N11_4Rba.jan_join (cT.union cH) (cY.union cH) (e.symm ▸ N15_3Acc.isConnected_compl_half.isPreconnected) a1 cN a4
    (disjoint_left.2 fun z hz k => k.elim (fun k => hN ⟨k, hz.2⟩ hz.1) fun k => k hz.1) a2 a3 hp ⟨(sV qV).1, qN⟩
  have h3 : G ⊆ half \ (Y ∪ T) := fun z hz => by
    have h4 := disjoint_left.1 c4 hz
    by_contra k
    by_cases h5 : z ∈ half
    · rcases not_not.1 fun h6 => k ⟨h5, h6⟩ with h6 | h6
      exacts [h4 (Or.inr (Or.inl h6)), h4 (Or.inl (Or.inl h6))]
    · exact h4 (Or.inl (Or.inr h5))
  have h4 := c1.subset_connectedComponentIn c3 h3 c2
  rw [eV] at qV
  rw [eV, connectedComponentIn_eq qV]
  exact h4

/-- **The side does not change when the piece `t'` of the middle is replaced by `t`.** -/
theorem sid_swap {s : Side} {T t t' : Set Sph} (cT : IsClosed T) (ct : IsClosed t) (ct' : IsClosed t') (ht' : t' ⊆ T) (kt : IsPreconnected t')
    (hm : t ∩ (T ∪ Bar s) ⊆ t') {p : Sph} (h : Sid s T p) {D : Set Sph} (hD : IsPreconnected D) (pD : p ∈ D) (lD : low_l ∈ D)
    (dD : Disjoint D (t ∪ t')) : Sid s (T ∪ t) p := by
  obtain ⟨E, a1, a2, a3, a4⟩ := h
  have e : (T ∪ Bar s) ∩ (t ∪ t') = t' := by
    refine Subset.antisymm ?_ fun z hz => ⟨Or.inl (ht' hz), Or.inr hz⟩
    rintro z ⟨h, k | k⟩
    exacts [hm ⟨k, h⟩, k]
  obtain ⟨G, c1, c2, c3, c4⟩ := N11_4Rba.jan_join (cT.union isClosed_closure) (ct.union ct') (e.symm ▸ kt) a1 hD a4 dD a2 a3 pD lD
  refine ⟨G, c1, c2, c3, c4.mono_right ?_⟩
  rintro z ((h | h) | h)
  exacts [Or.inl (Or.inl h), Or.inr (Or.inl h), Or.inl (Or.inr h)]

/-! ### Measurability -/

theorem sid_compact {s : Side} {T : Set Sph} (cT : IsClosed T) {p : Sph} (h : Sid s T p) :
    ∃ K : Set Sph, IsCompact K ∧ IsPreconnected K ∧ p ∈ K ∧ low_l ∈ K ∧ Disjoint K (T ∪ Bar s) := by
  obtain ⟨E, h1, h2, h3, h4⟩ := h
  have hr : ∀ z ∈ E, ∃ x : ℂ, pt x = z := fun z hz => by
    induction z using OnePoint.rec with
    | infty => exact absurd (Or.inr (bar_pole s)) (disjoint_left.1 h4 hz)
    | coe x => exact ⟨x, rfl⟩
  obtain ⟨a, rfl⟩ := hr p h2
  have eE : pt '' (pt ⁻¹' E) = E := image_preimage_eq_iff.2 fun z hz => hr z hz
  have h1' : IsPreconnected (pt ⁻¹' E) := OnePoint.isOpenEmbedding_coe.isInducing.isPreconnected_image.1 (eE.symm ▸ h1)
  set O : Set ℂ := pt ⁻¹' (T ∪ Bar s)ᶜ with hO
  have oO : IsOpen O := (cT.union isClosed_closure).isOpen_compl.preimage OnePoint.continuous_coe
  have hEO : pt ⁻¹' E ⊆ O := fun z hz => disjoint_left.1 h4 hz
  have hC := (oO.connectedComponentIn (x := a)).isConnected_iff_isPathConnected.1
    ⟨⟨a, mem_connectedComponentIn (hEO h2)⟩, isPreconnected_connectedComponentIn⟩
  obtain ⟨γ, hγ⟩ := hC.joinedIn a (mem_connectedComponentIn (hEO h2)) (-Complex.I) (h1'.subset_connectedComponentIn h2 hEO h3)
  refine ⟨range fun t => pt (γ t), isCompact_range (OnePoint.continuous_coe.comp γ.continuous),
    isPreconnected_range (OnePoint.continuous_coe.comp γ.continuous), ⟨0, by simp only [γ.source]⟩, ⟨1, by simp only [γ.target]; rfl⟩, ?_⟩
  rw [disjoint_left]
  rintro _ ⟨t, rfl⟩
  exact connectedComponentIn_subset _ _ (hγ t)

/-- **The side is a Borel condition on the middle.** -/
theorem meas_sid (s : Side) (p : Sph) : MeasurableSet {c : Curve | Sid s c.trace p} := by
  let F : Set (Set Sph) := {K | IsCompact K ∧ IsPreconnected K ∧ p ∈ K ∧ low_l ∈ K ∧ Disjoint K (Bar s)}
  have ho : IsOpen (⋃ K ∈ F, {r : RawCurve | ∃ t : unitInterval, (t : ℝ) ≤ 1 ∧ r t ∈ K}ᶜ) :=
    isOpen_biUnion fun K hK => (N37_3.isClosed_meets hK.1.isClosed 1).isOpen_compl
  have e : {c : Curve | Sid s c.trace p} = Curve.rep ⁻¹' (⋃ K ∈ F, {r : RawCurve | ∃ t : unitInterval, (t : ℝ) ≤ 1 ∧ r t ∈ K}ᶜ) := by
    ext c
    have key : ∀ K : Set Sph, Disjoint K c.trace ↔ ¬ ∃ t : unitInterval, (t : ℝ) ≤ 1 ∧ c.rep t ∈ K := fun K => by
      rw [N17_2Ends.trace_eq_range, disjoint_right]
      constructor
      · rintro h ⟨t, -, ht⟩
        exact h ⟨t, rfl⟩ ht
      · rintro h _ ⟨t, rfl⟩ ht
        exact h ⟨t, t.2.2, ht⟩
    simp only [mem_preimage, mem_iUnion, mem_compl_iff, mem_ofPred_eq, exists_prop]
    constructor
    · intro h
      obtain ⟨K, k1, k2, k3, k4, k5⟩ := sid_compact (N4_1.isCompact_trace c).isClosed h
      exact ⟨K, ⟨k1, k2, k3, k4, k5.mono_right subset_union_right⟩, (key K).1 (k5.mono_right subset_union_left)⟩
    · rintro ⟨K, ⟨-, k2, k3, k4, k5⟩, h⟩
      exact ⟨K, k2, k3, k4, ((key K).2 h).union_right k5⟩
  rw [e]
  exact CurveRepMeasurable.measurable_rep ho.measurableSet

end IGBlueprint.Lib.N11_4Sdp
