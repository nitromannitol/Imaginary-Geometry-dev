import IGBlueprint.Lib.N11_4TgcPln
import IGBlueprint.Lib.N11_4RrdOrd
import IGBlueprint.Lib.N11_4RnoTim

/-! # The side of a common access of two chords (node 11.4)

`Meets a b u v`: the boundary point `u` of the chart of `a` is the boundary point `v` of the chart of `b`.
* `partner`: where the two regions agree near the value at `u`, there is such a `v`.
* `side_out`: let both regions lie in a domain `U₀`, with a chart, and let the two chords have the same accesses at the tip and at the goal. Then a common
  access which lies on the boundary of `U₀` is on the same side of both. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric

namespace IGBlueprint.Lib.N11_4Tgc
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4
open IGBlueprint.Lib.N11_4Aco (Good exists_line)

variable {a b : ChordData}

/-- The change of the charts at an access. -/
def Meets (a b : ChordData) (u v : Sph) : Prop :=
  (∀ᶠ z in 𝓝[half] u, a.f z ∈ b.region) ∧ Tendsto (InverseOn b.f half ∘ a.f) (𝓝[half] u) (𝓝 v)

theorem diff_at (ha : a.good) (z : ℂ) (hz : pt z ∈ half) : DifferentiableAt ℂ (localCoord a.f) z :=
  ha.2.1.1.2.2.2.2 z hz fun k => N11_4Aco.half_ne (ha.2.2 ⟨_, hz, rfl⟩) k

/-- The inverse chart on the region. -/
theorem inv_eq {f : SphereMap} (hf : InjOn f half) {w : Sph} (hw : w ∈ half) : InverseOn f half (f w) = w := by
  obtain ⟨h5, h6⟩ := N14_1.inverseOn_spec (f := f) (K := half) (y := f w) ⟨w, hw, rfl⟩
  exact hf h5 hw h6

theorem inv_mem {f : SphereMap} {y : Sph} (hy : y ∈ f '' half) : InverseOn f half y ∈ half ∧ f (InverseOn f half y) = y :=
  N14_1.inverseOn_spec (f := f) (K := half) (y := y) hy

/-- **The partner of an access** over an open set in which the regions agree. -/
theorem partner (ha : a.good) (hb : b.good) {O : Region} (hO : IsOpen O) (hr : a.region ∩ O = b.region ∩ O) {u : Sph} (hu : u ∈ closure half \ half)
    (hz : a.f u ∈ O) : ∃ v ∈ closure half \ half, b.f v = a.f u ∧ Meets a b u v := by
  have loc : ∀ᶠ z in 𝓝[half] u, a.f z ∈ b.region := by
    have h1 : Tendsto a.f (𝓝[half] u) (𝓝 (a.f u)) := (ha.2.1.2 _ hu.1).tendsto.mono_left (nhdsWithin_mono _ subset_closure)
    filter_upwards [h1 (hO.mem_nhds hz), eventually_mem_nhdsWithin] with z h2 h3
    exact (hr.subset ⟨⟨z, h3, rfl⟩, h2⟩).1
  obtain ⟨φ, φc, φe, φh, φS, -⟩ := chart_change hb.2.1 hb.2.2 ha.2.1.2 (fun z hz => diff_at ha z hz.1) (S := {u}) (singleton_subset_iff.2 hu.1)
    (by rintro _ rfl; exact loc)
  have e1 : b.f (φ u) = a.f u := φe (Or.inl rfl)
  refine ⟨φ u, ⟨φS rfl, fun k => hu.2 (N11_4Rno.bd_region ha hu.1 ?_)⟩, e1, loc, ?_⟩
  · exact (hr.symm.subset ⟨e1 ▸ ⟨_, k, rfl⟩, hz⟩).1
  · have h1 : Tendsto φ (𝓝[half ∩ a.f ⁻¹' b.region] u) (𝓝 (φ u)) := (φc _ (Or.inl rfl)).tendsto.mono_left (nhdsWithin_mono _ subset_union_right)
    have h2 : 𝓝[half] u ≤ 𝓝[half ∩ a.f ⁻¹' b.region] u := le_inf nhdsWithin_le_nhds (le_principal_iff.2 (eventually_mem_nhdsWithin.and loc))
    refine (h1.mono_left h2).congr' ?_
    filter_upwards [eventually_mem_nhdsWithin, loc] with z hz hz'
    obtain ⟨h5, h6⟩ := inv_mem hz'
    exact hb.2.1.1.2.2.1.injOn (φh ⟨hz, hz'⟩) h5 ((φe (Or.inr ⟨hz, hz'⟩)).trans h6.symm)

theorem near_ne {u : Sph} (hu : u ∈ closure half) : (𝓝[half] u).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hu

theorem Meets.unique {u v w : Sph} (hu : u ∈ closure half) (h : Meets a b u v) (k : Meets a b u w) : v = w :=
  have := near_ne hu
  tendsto_nhds_unique h.2 k.2

/-! ### The chart of a chord in a larger domain -/

/-- The chart of `a` through a chart of a larger domain. -/
theorem lift (ha : a.good) {g : SphereMap} {U₀ : Region} (hg : Extended g half U₀) (hU : U₀ ⊆ half) (sa : a.region ⊆ U₀) :
    ∃ φ : SphereMap, ContinuousOn φ (closure half) ∧ EqOn (g ∘ φ) a.f (closure half) ∧ MapsTo φ half half ∧ MapsTo φ (closure half) (closure half) ∧
      InjOn φ half := by
  have e : half ∩ a.f ⁻¹' U₀ = half := inter_eq_left.2 fun z hz => sa ⟨z, hz, rfl⟩
  obtain ⟨φ, φc, φe, φh, φS, -⟩ := chart_change hg hU ha.2.1.2 (fun z hz => diff_at ha z hz.1) (S := closure half) Subset.rfl
    (fun q _ => eventually_mem_nhdsWithin.mono fun z hz => sa ⟨z, hz, rfl⟩)
  rw [e] at φc φe φh
  have s : closure half ∪ half = closure half := union_eq_left.2 subset_closure
  rw [s] at φc φe
  exact ⟨φ, φc, φe, φh, φS, fun z hz w hw k => ha.2.1.1.2.2.1.injOn hz hw (by
    rw [← φe (subset_closure hz), ← φe (subset_closure hw)]; exact congrArg g k)⟩

/-- At a common access the two maps have the same value. -/
theorem lift_eq {g : SphereMap} (hgi : InjOn g half) {φ χ : SphereMap} (φc : ContinuousOn φ (closure half)) (φe : EqOn (g ∘ φ) a.f (closure half))
    (φh : MapsTo φ half half) (χc : ContinuousOn χ (closure half)) (χe : EqOn (g ∘ χ) b.f (closure half)) (χh : MapsTo χ half half) {u v : Sph}
    (hu : u ∈ closure half) (hv : v ∈ closure half) (h : Meets a b u v) : φ u = χ v := by
  have := near_ne hu
  have t1 : Tendsto φ (𝓝[half] u) (𝓝 (φ u)) := (φc _ hu).tendsto.mono_left (nhdsWithin_mono _ subset_closure)
  have t2 : Tendsto (InverseOn b.f half ∘ a.f) (𝓝[half] u) (𝓝[closure half] v) := tendsto_nhdsWithin_iff.2
    ⟨h.2, h.1.mono fun z hz => subset_closure (inv_mem hz).1⟩
  refine tendsto_nhds_unique t1 (((χc _ hv).tendsto.comp t2).congr' ?_)
  filter_upwards [h.1, eventually_mem_nhdsWithin] with z hz hz'
  obtain ⟨h5, h6⟩ := inv_mem hz
  refine hgi (χh h5) (φh hz') ?_
  have e1 := χe (subset_closure h5)
  have e2 := φe (subset_closure hz')
  exact e1.trans (h6.trans e2.symm)

/-- A chart of the domain with a given boundary point at the pole. -/
theorem rechart {g : SphereMap} {U₀ : Region} (hg : Extended g half U₀) {ω : Sph} (hω : ω ∈ closure half \ half) :
    ∃ S : SphereMap, Function.Injective S ∧ Continuous S ∧ S pole = ω ∧ Extended (g ∘ S) half U₀ ∧ MapsTo S half half := by
  have real : ∀ X : ℝ, ∃ S : SphereMap, Function.Injective S ∧ Continuous S ∧ S pole = realPt X ∧ Extended (g ∘ S) half U₀ ∧ MapsTo S half half := fun X => by
    have h := N16_1Fin.mob_turn (-X⁻¹)
    exact ⟨_, h.bij.1, h.cont, by rw [N16_1Fin.turn_pole, inv_neg, inv_inv, neg_neg], h.pre hg, h.half.mapsTo⟩
  rcases N11_4F.boundary_cases hω.1 hω.2 with h | h | ⟨s, y, -, h⟩
  · obtain ⟨S, h1⟩ := real 0
    exact ⟨S, h.trans N11_4Rtw.zero_real ▸ h1⟩
  · exact ⟨id, Function.injective_id, continuous_id, h.symm, hg, mapsTo_id _⟩
  · exact h ▸ real y

/-- What is used of one chord near the tip. -/
theorem line_at (ha : a.good) {g : SphereMap} {U₀ : Region} (hg : Extended g half U₀) (hU : U₀ ⊆ half) (sa : a.region ⊆ U₀) {φ : SphereMap}
    (φc : ContinuousOn φ (closure half)) (φe : EqOn (g ∘ φ) a.f (closure half)) (φh : MapsTo φ half half)
    (na : ∀ᶠ x : ℝ in 𝓝 0, a.f (realPt x) ∉ U₀) (ga : ∀ x : ℝ, a.f (realPt x) ≠ g pole) :
    ∃ δ > 0, ∃ ψ : ℝ → ℝ, StrictMonoOn ψ (Ioo (-δ) δ) ∧ ContinuousAt ψ 0 ∧ ∀ x ∈ Ioo (-δ) δ, φ (realPt x) = realPt (ψ x) := by
  have e : (⟨a.w, g⟩ : ChordData).region = U₀ := hg.1.2.2.1.image_eq
  have hb : (⟨a.w, g⟩ : ChordData).good := ⟨ha.1, by rw [e]; exact hg, by rw [e]; exact hU⟩
  obtain ⟨δ, hδ, h1⟩ := Metric.eventually_nhds_iff.1 na
  obtain ⟨ψ, h2, h3⟩ := exists_line (b := ⟨a.w, g⟩) (α := -δ) (β := δ) ha hb ga fun x hx => by
    refine ⟨eventually_mem_nhdsWithin.mono fun z hz => ?_, ?_⟩
    · rw [e]; exact sa ⟨z, hz, rfl⟩
    · rw [e]; exact h1 (by rw [Real.dist_eq, sub_zero, abs_lt]; exact hx)
  have h4 : ∀ x ∈ Ioo (-δ) δ, φ (realPt x) = realPt (ψ x) := fun x hx => by
    have hm := N7_3Fin.realPt_mem x
    have := near_ne hm
    have t1 : Tendsto φ (𝓝[half] (realPt x)) (𝓝 (φ (realPt x))) := (φc _ hm).tendsto.mono_left (nhdsWithin_mono _ subset_closure)
    refine tendsto_nhds_unique t1 ((h3 x hx).2.congr' ?_)
    filter_upwards [eventually_mem_nhdsWithin] with z hz
    show InverseOn g half (a.f z) = _
    rw [← φe (subset_closure hz)]
    exact inv_eq hg.1.2.2.1.injOn (φh hz)
  refine ⟨δ, hδ, ψ, h2, ?_, h4⟩
  have i0 : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨by linarith, hδ⟩
  have c1 : ContinuousAt (fun x : ℝ => φ (realPt x)) 0 := by
    have h5 : Tendsto (fun x : ℝ => realPt x) (𝓝 0) (𝓝[closure half] (realPt 0)) := tendsto_nhdsWithin_iff.2
      ⟨(OnePoint.continuous_coe.comp Complex.continuous_ofReal).tendsto 0, Eventually.of_forall N7_3Fin.realPt_mem⟩
    exact (φc _ (N7_3Fin.realPt_mem 0)).tendsto.comp h5
  have c2 : ContinuousAt (fun x : ℝ => (value (φ (realPt x))).re) 0 := by
    refine Complex.continuous_re.continuousAt.comp (ContinuousAt.comp (g := value) ?_ c1)
    rw [h4 0 i0]; exact N1_1.continuousAt_value _
  refine c2.congr ?_
  filter_upwards [Ioo_mem_nhds i0.1 i0.2] with x hx
  rw [h4 x hx]; rfl

/-- **A common access on the boundary of the larger domain is on the same side of both chords.** -/
theorem side_out (ha : a.good) (hb : b.good) {g : SphereMap} {U₀ : Region} (hg : Extended g half U₀) (hU : U₀ ⊆ half) (sa : a.region ⊆ U₀)
    (sb : b.region ⊆ U₀) (t : Meets a b (pt 0) (pt 0)) (p : Meets a b pole pole) (na : ∀ᶠ x : ℝ in 𝓝 0, a.f (realPt x) ∉ U₀)
    (nb : ∀ᶠ x : ℝ in 𝓝 0, b.f (realPt x) ∉ U₀) (ga : ∀ x : ℝ, a.f (realPt x) ≠ a.f pole) (gb : ∀ x : ℝ, b.f (realPt x) ≠ b.f pole)
    (go : a.f pole ∉ U₀) (e : a.f pole = b.f pole) {u v : ℝ} (hu : 0 < u) (hv : v < 0) (m : Meets a b (realPt u) (realPt v)) (ho : a.f (realPt u) ∉ U₀)
    (h0 : a.f (realPt u) ≠ a.f (pt 0)) : False := by
  have mp := pole_mem_closure_half
  obtain ⟨φ₀, c₀, e₀, h₀, s₀, -⟩ := lift ha hg hU sa
  have w₀ : g (φ₀ pole) = a.f pole := e₀ mp
  obtain ⟨S, Si, Sc, Sp, hg', Sh⟩ := rechart hg (ω := φ₀ pole) ⟨s₀ mp, fun k => go (w₀ ▸ hg.1.2.2.1.mapsTo k)⟩
  obtain ⟨φ, φc, φe, φh, φS, φi⟩ := lift ha hg' hU sa
  obtain ⟨χ, χc, χe, χh, -, χi⟩ := lift hb hg' hU sb
  have gp : (g ∘ S) pole = a.f pole := by show g (S pole) = _; rw [Sp, w₀]
  have φp : φ pole = pole := by
    apply Si
    rw [Sp]
    have := near_ne mp
    have t1 : Tendsto φ₀ (𝓝[half] pole) (𝓝 (φ₀ pole)) := (c₀ _ mp).tendsto.mono_left (nhdsWithin_mono _ subset_closure)
    have t2 : Tendsto (fun z => S (φ z)) (𝓝[half] pole) (𝓝 (S (φ pole))) :=
      (Sc.tendsto _).comp ((φc _ mp).tendsto.mono_left (nhdsWithin_mono _ subset_closure))
    refine tendsto_nhds_unique t2 (t1.congr' ?_)
    filter_upwards [eventually_mem_nhdsWithin] with z hz
    exact hg.1.2.2.1.injOn (h₀ hz) (Sh (φh hz)) ((e₀ (subset_closure hz)).trans (φe (subset_closure hz)).symm)
  have gi := hg'.1.2.2.1.injOn
  have eq := fun {u v : Sph} (hu : u ∈ closure half) (hv : v ∈ closure half) (h : Meets a b u v) => lift_eq gi φc φe φh χc χe χh hu hv h
  have χp : χ pole = pole := (eq mp mp p).symm.trans φp
  obtain ⟨δ, hδ, ψ, m1, c1, l1⟩ := line_at ha hg' hU sa φc φe φh na fun x => by rw [gp]; exact ga x
  obtain ⟨δ', hδ', ψ', m2, c2, l2⟩ := line_at hb hg' hU sb χc χe χh nb fun x => by rw [gp, e]; exact gb x
  have s1 : Ioo (-min δ δ') (min δ δ') ⊆ Ioo (-δ) δ := Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _)
  have s2 : Ioo (-min δ δ') (min δ δ') ⊆ Ioo (-δ') δ' := Ioo_subset_Ioo (neg_le_neg (min_le_right _ _)) (min_le_right _ _)
  have i0 : (0 : ℝ) ∈ Ioo (-min δ δ') (min δ δ') := ⟨neg_lt_zero.2 (lt_min hδ hδ'), lt_min hδ hδ'⟩
  have z0 := N11_4Rtw.zero_real
  have h1 : ψ 0 = ψ' 0 := by
    have k := eq (u := pt 0) (v := pt 0) zero_mem_closure_half zero_mem_closure_half t
    rw [z0, l1 0 (s1 i0), l2 0 (s2 i0)] at k
    exact Complex.ofReal_injective (OnePoint.coe_injective k)
  have mu := N7_3Fin.realPt_mem u
  have gu : (g ∘ S) (φ (realPt u)) = a.f (realPt u) := φe mu
  obtain ⟨q, hq⟩ : ∃ q : ℝ, φ (realPt u) = realPt q := by
    rcases N11_4F.boundary_cases (φS mu) (fun k => ho (gu ▸ hg'.1.2.2.1.mapsTo k)) with h | h | ⟨s, y, -, h⟩
    · exact ⟨0, h.trans z0⟩
    · exact absurd (by rw [← gu, h, gp]) (ga u)
    · exact ⟨y, h⟩
  have hq' : χ (realPt v) = realPt q := (eq mu (N7_3Fin.realPt_mem v) m).symm.trans hq
  have fin := Slot.no_turn ⟨φc, φh, φi, φp⟩ ⟨χc, χh, χi, χp⟩ (lt_min hδ hδ') (m1.mono s1) (m2.mono s2) c1 c2 (fun x hx => l1 x (s1 hx))
    (fun x hx => l2 x (s2 hx)) h1 hu hv hq hq'
  refine h0 ?_
  rw [← gu, hq, fin, ← l1 0 (s1 i0), ← z0]
  exact φe zero_mem_closure_half

end IGBlueprint.Lib.N11_4Tgc
