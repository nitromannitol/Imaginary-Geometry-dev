import IGBlueprint.SectorGaps
import IGBlueprint.OccupiedStrip
import IGBlueprint.Lib.N16_1FinThr
import IGBlueprint.Lib.N19_2
import IGBlueprint.Lib.N34_3_StripChart
import IGBlueprint.Lib.N29_5Diamond
import IGBlueprint.Lib.N17_2Raw
import IGBlueprint.Lib.N17_2Rev

/-!
# One visit of the physical label (node 46.1)

The chord of the critical pair visits the point over the label once in its chart. The lens chart
and the exponential chart carry this to the projected chord.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex
open scoped Real

namespace IGBlueprint.Lib.N46_1

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N16_1Fin

attribute [-instance] curveTopology

theorem zero_mem_closure : (pt 0 : Sph) ∈ closure half := by
  have h0 : (0 : ℂ) ∈ closure H := by
    have e : H = {z : ℂ | 0 < z.im} := rfl
    rw [e, Complex.closure_setOf_lt_im]
    simp
  exact image_closure_subset_closure_image (f := pt) OnePoint.continuous_coe ⟨0, h0, rfl⟩

/-- A sphere map which is continuous along a curve, not constant on it and takes the value `y` at one
parameter only gives an image curve with one visit of `y`. -/
theorem visit_map {d : Curve} {T : SphereMap} (hG : ContinuousOn (T ∘ d.run) unitInterval)
    (hne : ∃ s ∈ unitInterval, ∃ t ∈ unitInterval, T (d.run s) ≠ T (d.run t)) {y : Sph}
    (h : ∃! u, u ∈ unitInterval ∧ T (d.run u) = y) :
    ∃! t, t ∈ (d.map T).times y := by
  obtain ⟨a, ha, b, hb, hab⟩ := hne
  have hL : 0 < Curve.clock (N5_2.rawOf (T ∘ d.run)) 1 := clock_of_ne hG ha hb hab
  have hrun : ∀ u : unitInterval,
      (d.map T).run (N4_3Rep.Phi (N5_2.rawOf (T ∘ d.run)) u) = T (d.run u) :=
    fun u => N5_2.run_Phi hG hL u
  obtain ⟨u0, ⟨hu0, he0⟩, huniq⟩ := h
  refine ⟨N4_3Rep.Phi (N5_2.rawOf (T ∘ d.run)) ⟨u0, hu0⟩,
    ⟨(N4_3Rep.Phi (N5_2.rawOf (T ∘ d.run)) ⟨u0, hu0⟩).2, (hrun _).trans he0⟩, ?_⟩
  rintro t ⟨ht, he⟩
  obtain ⟨u, hu⟩ := N4_3Rep.Phi_surj (N5_2.rawOf (T ∘ d.run)) hL ⟨t, ht⟩
  have h1 : (d.map T).run t = T (d.run u) := by
    have := hrun u
    rw [hu] at this
    exact this
  rw [h1] at he
  have h2 : u = ⟨u0, hu0⟩ := Subtype.ext (huniq u ⟨u.2, he⟩)
  rw [← h2, hu]

/-- The chart form of the clause: a chord filling the closed half plane which visits the point over
`w` once, carried by a lens chart and then by the exponential chart, visits `exp w` once. -/
theorem visit_chart (p : Seed) (d : Walls) (l : Lens) (hl : l.valid) (c : Curve) (w : ℂ)
    (hdom : points l.dom = sectorInterior p d) (hc : c.trace = closure half)
    (hin : (c.map (l.chart ∘ exchange)).trace ⊆ packedSector p d)
    (hw : w ∈ sectorInterior p d)
    (hmiss : ∀ v : ℂ, Complex.exp v = Complex.exp w → v ∈ sectorClosed p d → v ∈ sectorInterior p d)
    (hinj : InjOn Complex.exp (sectorInterior p d))
    (honce : ∀ z ∈ H, (l.chart ∘ exchange) (pt z) = packed w → ∃! t, t ∈ c.times (pt z)) :
    ∃! t, t ∈ ((c.map (l.chart ∘ exchange)).map expPacked).times (pt (Complex.exp w)) := by
  set T : SphereMap := l.chart ∘ exchange with hTdef
  have hmt := N17_2Raw.mapsTo_exchange
  have hch : ContinuousOn l.chart (closure half) := hl.2.2.1
  have hbij := hl.2.2.2.1
  have hTc : ContinuousOn T (closure half) :=
    hch.comp N17_2Rev.continuous_exchange.continuousOn hmt
  have hTinj : InjOn T (closure half) := fun a ha b hb hab => by
    have h1 := hbij.injOn (hmt ha) (hmt hb) hab
    calc a = exchange (exchange a) := (N3_2.exchange_exchange a).symm
      _ = exchange (exchange b) := by rw [h1]
      _ = b := N3_2.exchange_exchange b
  -- the point of the half plane over `w`
  have hxhalf : ∃ x ∈ half, T x = packed w := by
    have hwon : pt w ∈ onSphere l.dom := ⟨w, hdom ▸ hw, rfl⟩
    obtain ⟨q, hq, he⟩ := hl.1.2.2.1.surjOn hwon
    obtain ⟨v, hv, hve⟩ := hl.2.1 hq
    have h1 : pt (unpack (l.chart q)) = pt w := he
    rw [← hve, N29_5.unpack_packed v] at h1
    refine ⟨exchange q, N17_2Raw.mapsTo_exchange_half hq, ?_⟩
    show l.chart (exchange (exchange q)) = packed w
    rw [N3_2.exchange_exchange, ← hve, OnePoint.coe_injective h1]
  obtain ⟨x, ⟨z, hz, rfl⟩, hTz⟩ := hxhalf
  -- one visit in the lens
  have hrun_mem : ∀ s ∈ unitInterval, c.run s ∈ closure half := fun s hs => hc ▸ ⟨s, hs, rfl⟩
  have hG : ContinuousOn (T ∘ c.run) unitInterval :=
    hTc.comp (N1_2.continuousOn_run c) hrun_mem
  have h0mem : (pt 0 : Sph) ∈ closure half := zero_mem_closure
  have hz0 : (pt z : Sph) ≠ pt 0 := fun h => by
    have : z = 0 := OnePoint.coe_injective h
    rw [this] at hz
    have hz' : 0 < (0 : ℂ).im := hz
    simp at hz' 
  have hzmem : (pt z : Sph) ∈ closure half := subset_closure ⟨z, hz, rfl⟩
  obtain ⟨s0, hs0, hs0e⟩ : (pt z : Sph) ∈ c.trace := hc ▸ hzmem
  obtain ⟨s1, hs1, hs1e⟩ : (pt 0 : Sph) ∈ c.trace := hc ▸ h0mem
  have hTne : T (pt 0) ≠ packed w := fun h =>
    hz0 (hTinj hzmem h0mem (hTz.trans h.symm))
  have hfirst : ∃! t, t ∈ (c.map T).times (packed w) := by
    refine visit_map hG ⟨s0, hs0, s1, hs1, ?_⟩ ?_
    · rw [hs0e, hs1e, hTz]
      exact Ne.symm hTne
    · obtain ⟨t, ht, huniq⟩ := honce z hz hTz
      refine ⟨t, ⟨ht.1, by rw [ht.2]; exact hTz⟩, fun s hs => huniq s ⟨hs.1, ?_⟩⟩
      exact hTinj (hrun_mem s hs.1) hzmem (hs.2.trans hTz.symm)
  -- the exponential chart
  set e : Curve := c.map T with hedef
  have htr : e.trace = T '' c.trace := N19_2.trace_map_eq hc.le hTc
  have hcont : ContinuousOn expPacked (packedSector p d) := by
    refine (N34_3.continuousOn_expPacked_gap (sectorClosed p d)).mono fun x hx => ?_
    rcases hx with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  have hsole : ∀ x ∈ packedSector p d, expPacked x = pt (Complex.exp w) → x = packed w := by
    intro x hx h
    rcases hx with h1 | h1 | ⟨v, hv, rfl⟩
    · rw [h1, N34_3.expPacked_neg_one] at h
      exact absurd (OnePoint.coe_injective h).symm (Complex.exp_ne_zero w)
    · rw [mem_singleton_iff.1 h1, N34_3.expPacked_one] at h
      exact absurd h.symm (OnePoint.coe_ne_infty _)
    · rw [N34_3.expPacked_packed_gap] at h
      have hev : Complex.exp v = Complex.exp w := OnePoint.coe_injective h
      rw [hinj (hmiss v hev hv) hw hev]
  have hemem : ∀ s ∈ unitInterval, e.run s ∈ packedSector p d := fun s hs => hin ⟨s, hs, rfl⟩
  have hGe : ContinuousOn (expPacked ∘ e.run) unitInterval :=
    hcont.comp (N1_2.continuousOn_run e) hemem
  obtain ⟨a, ha, hae⟩ : packed w ∈ e.trace := htr ▸ ⟨pt z, hc ▸ hzmem, hTz⟩
  obtain ⟨b, hb, hbe⟩ : T (pt 0) ∈ e.trace := htr ▸ ⟨pt 0, hc ▸ h0mem, rfl⟩
  have hew : expPacked (packed w) = pt (Complex.exp w) := N34_3.expPacked_packed_gap w
  refine visit_map hGe ⟨a, ha, b, hb, ?_⟩ ?_
  · rw [hae, hbe, hew]
    intro h
    exact hTne (hsole _ (hbe ▸ hemem b hb) h.symm)
  · obtain ⟨t, ht, huniq⟩ := hfirst
    refine ⟨t, ⟨ht.1, by rw [ht.2]; exact hew⟩, fun s hs => huniq s ⟨hs.1, ?_⟩⟩
    exact hsole _ (hemem s hs.1) hs.2

/-- The projected chord visits the physical label exactly once. The inputs are the projection of
the sector, the trace of the chord in the strip, the labels over the physical label, and the one
visit of the chart chord. -/
theorem visit_once (K : ℝ) (p : Seed) (hK : 8 ≤ K) (u : ℂ)
    (hshape : ∀ᵐ x ∂wpField p.r, sectorShape K p (sectorWalls p x.rep))
    (hin : ∀ᵐ x ∂wpField p.r,
      (highStrip K p x.rep).trace ⊆ packedSector p (sectorWalls p x.rep))
    (hmiss : ∀ᵐ x ∂wpField p.r, ∀ v, Complex.exp v = Complex.exp u →
      v ∈ sectorClosed p (sectorWalls p x.rep) → v ∈ sectorInterior p (sectorWalls p x.rep))
    (hchart : ∀ᵐ x ∂wpField p.r, stripInside p u x.rep →
      let l := occupiedStrip p (sectorWalls p x.rep)
      let c := graphPath K (criticalPair K)
        (signedIn (dual K) (shift (l.field p 0 x.rep) (π * chi (dual K))))
      c.trace = closure half ∧
        ∀ z ∈ H, (l.chart ∘ exchange) (pt z) = packed u → ∃! t, t ∈ c.times (pt z)) :
    ∀ᵐ x ∂wpField p.r, stripInside p u x.rep →
      ∃! t, t ∈ (highProjection K p x.rep).times (pt (Complex.exp u)) := by
  filter_upwards [hshape, hin, hmiss, hchart] with x hs hi hm hc hu
  obtain ⟨-, -, hne, hinj, hlens, h8, -⟩ := hs
  have hconn := (h8 hK).2
  set d := sectorWalls p x.rep with hd
  have hcomp : IsComp (sectorInterior p d) (sectorInterior p d) := by
    obtain ⟨a, ha⟩ := hne
    exact ⟨a, ha, (hconn.isPreconnected.connectedComponentIn ha).symm⟩
  have hex : ∃ l : Lens, l.occupied p d ∧ l.scaled := by
    obtain ⟨l, h1, h2, -⟩ := hlens _ hcomp
    exact ⟨l, h1, h2⟩
  have hsp : (occupiedStrip p d).occupied p d ∧ (occupiedStrip p d).scaled :=
    Classical.epsilon_spec hex
  have hdom : points (occupiedStrip p d).dom = sectorInterior p d := by
    obtain ⟨a, ha, he⟩ := hsp.1.1.2.1
    rw [he]
    exact hconn.isPreconnected.connectedComponentIn ha
  obtain ⟨hc1, hc2⟩ := hc hu
  exact visit_chart p d (occupiedStrip p d) hsp.1.1.1 _ u hdom hc1 hi hu hm hinj hc2

end IGBlueprint.Lib.N46_1
