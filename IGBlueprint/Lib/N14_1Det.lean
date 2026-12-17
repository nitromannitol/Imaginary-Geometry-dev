import IGBlueprint.Lib.N14_1Right
import IGBlueprint.Lib.N17_2Comp
import IGBlueprint.Lib.N4_5B
import IGBlueprint.Lib.N6_3Open

/-!
# Node 14.1: an ordered pair from a path inside the left pocket

* `map_inj`: the image of a simple curve under a map continuous and injective on a compact set
  containing its trace: simple, with the image open trace, endpoints and trace.
* **`orderedPair_of`**: let `R` be a good chord missing the left ray, `q` its left pocket, and `L`
  a good chord missing the right ray, inside the closed left pocket of `R` and with open trace
  missing `R`. Then `OrderedPair L R`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N14_1

open IGBlueprint

local notation "I" => unitInterval

/-! ### Images of simple curves -/

theorem map_inj {c : Curve} {g : SphereMap} {K : Set Sph} (hK : IsCompact K) (hc : c.trace ⊆ K)
    (hg : ContinuousOn g K) (hi : InjOn g K) (hs : c.Simple) :
    (c.map g).Simple ∧ (c.map g).openTrace = g '' c.openTrace ∧
      (c.map g).run 0 = g (c.run 0) ∧ (c.map g).run 1 = g (c.run 1) ∧
      (c.map g).trace = g '' c.trace := by
  have hpK : ∀ u, c.rep u ∈ K := fun u => hc (N17_2Chart.rep_mem_trace c u)
  rw [N17_2Chart.map_eq hK hc hg]
  set p := N17_2Chart.comp g c.rep hg hpK with hp
  have hinj : Function.Injective p := by
    intro u u' he
    have h1 : g (c.rep u) = g (c.rep u') := he
    have h2 := hi (hpK u) (hpK u') h1
    rw [← N17_2Chart.run_coe, ← N17_2Chart.run_coe] at h2
    exact Subtype.ext (hs u.2 u'.2 h2)
  have hL := N4_5B.clock_pos hinj
  have hrun : ∀ t : I, (Curve.ofRaw p).run (N4_3Rep.Phi p t) = g (c.run t) := by
    intro t
    rw [N4_5B.run_Phi hinj, N17_2Chart.run_coe]
    rfl
  have h0 : (Curve.ofRaw p).run 0 = g (c.run 0) := by
    have := hrun 0
    rwa [N4_3Rep.Phi_zero p hL] at this
  have h1 : (Curve.ofRaw p).run 1 = g (c.run 1) := by
    have := hrun 1
    rwa [N4_3Rep.Phi_one p hL] at this
  refine ⟨N4_5B.simple_ofRaw hinj, ?_, h0, h1, ?_⟩
  · rw [N4_5B.openTrace_ofRaw hinj]
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨c.run t, ⟨t, ht, rfl⟩, by rw [N17_2Chart.run_coe]; rfl⟩
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      exact ⟨⟨t, Ioo_subset_Icc_self ht⟩, ht, by
        show g (c.rep _) = _
        rw [← N17_2Chart.run_coe]⟩
  · ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨u, hu⟩ := N4_3Rep.Phi_surj p hL ⟨t, ht⟩
      have : (Curve.ofRaw p).run t = g (c.run u) := by
        rw [← hrun u, hu]
      exact ⟨c.run u, ⟨u, u.2, rfl⟩, this.symm⟩
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      exact ⟨N4_3Rep.Phi p ⟨t, ht⟩, (N4_3Rep.Phi p ⟨t, ht⟩).2, hrun ⟨t, ht⟩⟩

theorem openTrace_subset_trace (c : Curve) : c.openTrace ⊆ c.trace :=
  image_mono Ioo_subset_Icc_self

/-! ### The ordered pair -/

theorem onSphere_subset_half {R : Curve} {q : Pocket} (hq : q.ofChord R) :
    onSphere q.dom ⊆ half := by
  obtain ⟨z, hz, he⟩ := hq.2.2.2.1
  rintro _ ⟨w, hw, rfl⟩
  have : w ∈ connectedComponentIn (H \ R.finiteTrace) z := he ▸ hw
  exact ⟨w, (connectedComponentIn_subset _ _ this).1, rfl⟩

theorem disjoint_physical {c : Curve} {s : Side} (h : Disjoint c.realTrace s.ray) :
    Disjoint c.openTrace s.physicalRay := by
  rw [Set.disjoint_left]
  rintro _ hy ⟨x, hx, rfl⟩
  exact Set.disjoint_left.1 h (show realPt x ∈ c.trace from openTrace_subset_trace c hy) hx

/-- **An ordered pair from a path inside the left pocket.** -/
theorem orderedPair_of {L R : Curve} (hL : N4_5I.Good L) (hLr : Disjoint L.realTrace Side.right.ray)
    (hR : N4_5I.Good R) (hRl : Disjoint R.realTrace Side.left.ray)
    {q : Pocket} (hq : q.ofChord R) (hqs : q.side = .left)
    (hin : L.trace ⊆ q.chart '' closure half) (hdis : Disjoint L.openTrace R.trace) :
    OrderedPair L R := by
  obtain ⟨hLs, hL0, hL1, hLh, -⟩ := hL
  obtain ⟨hRs, hR0, hR1, hRh, -⟩ := hR
  have hfl := first_last hRs hR0 hR1 hq (hqs ▸ hRl)
  have hsc := hq.2.2.2.2.1
  rw [hfl.1, hfl.2, hR0, hR1] at hsc
  have hqh := onSphere_subset_half hq
  have hqp : pole ∉ onSphere q.dom := fun h => N17_2Comp.pole_not_mem_half (hqh h)
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  set K := closure half with hKdef
  have hcont := hsc.1.1.2
  have hinjq := hsc.2
  set gi := InverseOn q.chart K with hgi
  have hgic : ContinuousOn gi (q.chart '' K) := continuousOn_inverseOn hK hcont hinjq
  have hgiK : MapsTo gi (q.chart '' K) K := fun y hy => (inverseOn_spec hy).1
  have hgii : InjOn gi (q.chart '' K) := fun y hy y' hy' he => by
    have h1 := (inverseOn_spec hy).2
    have h2 := (inverseOn_spec hy').2
    rw [← hgi] at h1 h2
    rw [← h1, ← h2, he]
  have hgi_eq : ∀ y ∈ K, gi (q.chart y) = y := fun y hy =>
    hinjq (inverseOn_spec (mem_image_of_mem _ hy)).1 hy (inverseOn_spec (mem_image_of_mem _ hy)).2
  have hpt0 : pt 0 ∈ K := N17_2Chart.pt_zero_mem
  have hpole : pole ∈ K := N17_2Chart.pole_mem
  obtain ⟨hbs, hbo, hb0, hb1, hbt⟩ := map_inj (hK.image_of_continuousOn hcont) hin hgic hgii hLs
  set b := L.map gi with hb
  rw [hL0, ← hsc.1.2.1, hgi_eq _ hpt0] at hb0
  rw [hL1, ← hsc.1.2.2, hgi_eq _ hpole] at hb1
  have hbK : b.trace ⊆ K := by rw [hbt]; exact (image_mono hin).trans hgiK.image_subset
  -- the right bank of the pocket is the open trace of `R`
  have hbankR : bank q.chart .right = R.openTrace := by
    have := hq.2.2.2.2.2.2.2.1
    rw [hqs] at this
    rw [show Side.right = Side.left.opp from rfl, this]
    unfold Pocket.arc
    rw [hfl.1, hfl.2, N1_1.part_zero_one]
  -- `b` misses the right ray
  have hbav : Disjoint b.realTrace Side.right.ray := by
    rw [Set.disjoint_left]
    intro x hx hxr
    have hx' : realPt x ∈ b.trace := hx
    have hx0 : (x : ℝ) ≠ 0 := fun h => by
      have : (0 : ℝ) < 1 * x := hxr
      rw [h] at this; simp at this
    rcases N6_3.trace_sub b hx' with ho | he
    · rw [hbo] at ho
      obtain ⟨y, hy, hye⟩ := ho
      have hyK : y ∈ q.chart '' K := hin (openTrace_subset_trace L hy)
      have hyq : q.chart (realPt x) = y := by rw [← hye, (inverseOn_spec hyK).2]
      have hmem : y ∈ R.openTrace := by
        rw [← hbankR, ← hyq]; exact ⟨realPt x, ⟨x, hxr, rfl⟩, rfl⟩
      exact Set.disjoint_left.1 hdis hy (openTrace_subset_trace R hmem)
    · rcases he with he | he
      · have : realPt x = pt 0 := by rw [he]; exact hb0
        exact hx0 (Complex.ofReal_injective (OnePoint.coe_injective this))
      · have : realPt x = pole := by rw [he]; exact hb1
        exact OnePoint.coe_ne_infty _ this
  -- the right pocket of `b`
  obtain ⟨p, hp, hps, hp0, hp1⟩ := exists_side_pocket hbs hb0 hb1 hbK .right hbav
  have hpbase := base_eq' hbs hb0 hb1 hbav hp hps
  have hpsc := hp.2.2.2.2.1
  rw [hp0, hp1, hb0, hb1] at hpsc
  have hph := onSphere_subset_half hp
  have hcomp := N17_2Comp.stripChart_comp hqp hsc hpsc hph
  rw [hsc.1.2.1, hsc.1.2.2] at hcomp
  have hbankL : bank p.chart .left = b.openTrace := by
    have := hp.2.2.2.2.2.2.2.1
    rw [hps] at this
    rw [show Side.left = Side.right.opp from rfl, this]
    unfold Pocket.arc
    rw [hp0, hp1, N1_1.part_zero_one]
  have hLsub : L.openTrace ⊆ q.chart '' K := (openTrace_subset_trace L).trans hin
  refine ⟨⟨⟨hL0, hL1, hLh⟩, ⟨hR0, hR1, hRh⟩, hLs, hRs, q.chart '' onSphere p.dom, ?_,
    q.chart ∘ p.chart, ?_⟩, ?_, disjoint_physical hLr, disjoint_physical hRl⟩
  · exact (image_mono hph).trans (hsc.1.1.1.2.2.1.mapsTo.image_subset.trans hqh)
  · refine ⟨?_, hR0.trans hL0.symm, hR1.trans hL1.symm, ?_, ?_⟩
    · show StripChart _ _ (L.run 0) (L.run 1)
      rw [hL0, hL1]; exact hcomp
    · show (q.chart ∘ p.chart) '' Side.left.physicalRay = L.openTrace
      rw [image_comp]
      change q.chart '' bank p.chart .left = _
      rw [hbankL, hbo, ← image_comp]
      refine (image_congr fun y hy => ?_).trans (image_id _)
      exact (inverseOn_spec (hLsub hy)).2
    · show (q.chart ∘ p.chart) '' Side.right.physicalRay = R.openTrace
      rw [image_comp]
      have e : p.chart '' Side.right.physicalRay = p.base := by rw [← hps]; rfl
      rw [e, hpbase]
      exact hbankR
  · rw [Set.disjoint_left]
    intro y hy hyR
    exact Set.disjoint_left.1 hdis hy (openTrace_subset_trace R hyR)

end IGBlueprint.Lib.N14_1
