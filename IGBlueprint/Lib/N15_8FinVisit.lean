import IGBlueprint.Lib.N15_8FinArc
import IGBlueprint.Lib.N6_3FinReach
import IGBlueprint.Lib.N3_2Select
import IGBlueprint.Lib.N3_2Code
import IGBlueprint.Lib.N5_3FinSecant
import IGBlueprint.Lib.N15_7FinProb
import IGBlueprint.Lib.N5_2FinT

/-!
# Node 15.8: a line which follows a pocket path visits the arc of the pocket

* `map_clock`: the clock of the image of a path;
* `visit`: if the pocket path leaves through the far side of its chart, then the second line reaches the
  arc of the pocket at the image of this point and was off the holder before.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric

namespace IGBlueprint.Lib.N15_8Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_2Fin IGBlueprint.Lib.N3_2
open IGBlueprint.Lib.N5_3Fin (Good)

local notation "I" => unitInterval

/-- **The clock of an image.** -/
theorem map_clock {c : Curve} {F : SphereMap} {K : Set Sph} (hc : c.trace ⊆ K)
    (hF : ContinuousOn F K) : ∃ φ : I → I, Monotone φ ∧ Function.Surjective φ ∧
      ∀ u : I, (c.map F).run (φ u) = F (c.run u) :=
  exists_clock (hF.comp (run_cont c) fun t ht => hc ⟨t, ht, rfl⟩)

/-- A first visit read in an image. -/
theorem map_first {c : Curve} {F : SphereMap} {K : Set Sph} (hc : c.trace ⊆ K)
    (hF : ContinuousOn F K) {s : ℝ} (hs : s ∈ I) {P : Sph → Prop}
    (h : ∀ u ∈ Ico 0 s, P (F (c.run u))) :
    ∃ s' ∈ I, (c.map F).run s' = F (c.run s) ∧ ∀ u ∈ Ico 0 s', P ((c.map F).run u) := by
  obtain ⟨φ, h1, h2, h3⟩ := map_clock hc hF
  refine ⟨φ ⟨s, hs⟩, (φ ⟨s, hs⟩).2, h3 ⟨s, hs⟩, fun u hu => ?_⟩
  obtain ⟨v, hv⟩ := h2 ⟨u, hu.1, hu.2.le.trans (φ ⟨s, hs⟩).2.2⟩
  have hvs : (v : ℝ) < s := by
    by_contra hn
    have h4 : φ ⟨s, hs⟩ ≤ φ v := h1 (show (⟨s, hs⟩ : I) ≤ v from not_lt.1 hn)
    rw [hv] at h4
    exact absurd hu.2 (not_lt.2 h4)
  have h5 := h3 v
  rw [hv] at h5
  rw [show (c.map F).run u = F (c.run v) from h5]
  exact h v ⟨v.2.1, hvs⟩

theorem good_ispec {c : Curve} (hc : Good c) {x : ℝ} (hx : realPt x ∉ c.trace) :
    N9_8.ispec c x (incident c x) :=
  N9_8.incident_spec (N6_6Pocket.exists_ispec hc.1 hc.2.1 hc.2.2.1 hc.2.2.2 hx)

variable {p : Pocket} {c : Curve}

/-- The far side of the chart goes to the arc before the end of the holder. -/
theorem far_point (hc : Good c) (hp : p.ofChord c) {x : ℝ} (hx : x ∈ p.side.opp.ray) :
    ∃ t ∈ Ioo p.first p.last, p.chart (realPt x) = c.run t := by
  obtain ⟨h0, h01, h1, -, -, -, -, ha, -, -⟩ := hp
  have h2 : p.chart (realPt x) ∈ (p.arc c).openTrace := ha ▸ ⟨realPt x, ⟨x, hx, rfl⟩, rfl⟩
  obtain ⟨t, ht, he⟩ := N5_2.exists_of_mem_openTrace_part c h0 h01 h1
    (fun h => h01.ne (hc.1 ⟨h0, h01.le.trans h1⟩ ⟨h0.trans h01.le, h1⟩ h)) h2
  exact ⟨t, ht, he.symm⟩

theorem far_ne_pole (hc : Good c) (hp : p.ofChord c) {x : ℝ} (hx : x ∈ p.side.opp.ray) :
    p.chart (realPt x) ∈ c.trace ∧ p.chart (realPt x) ≠ pole := by
  obtain ⟨t, ht, he⟩ := far_point hc hp hx
  have htI : t ∈ I := ⟨hp.1.trans ht.1.le, ht.2.le.trans hp.2.2.1⟩
  refine ⟨he ▸ ⟨t, htI, rfl⟩, fun h => ?_⟩
  have h2 : c.run t = c.run 1 := he.symm.trans (h.trans hc.2.2.1.symm)
  exact absurd (hc.1 htI ⟨zero_le_one, le_rfl⟩ h2) (ne_of_lt (ht.2.trans_le hp.2.2.1))

/-- The half plane and the near side stay off the holder. -/
theorem near_off (hp : p.ofChord c) {z : Sph} (hz : z ∈ half ∪ realPt '' p.side.ray) :
    p.chart z ∉ c.trace := by
  rcases hz with h | ⟨x, hx, rfl⟩
  · exact (N6_6Region.dom_in hp (hp.2.2.2.2.1.1.1.1.2.2.1.mapsTo h)).2
  · exact fun h => Set.disjoint_left.1 hp.2.2.2.2.2.2.1 ⟨realPt x, ⟨x, hx, rfl⟩, rfl⟩ h

/-- **The second line reaches the arc of the pocket.** -/
theorem visit (hc : Good c) (hp : p.ofChord c) {ρ y₀ : ℝ} (hρ : 0 < ρ) {e d : Curve}
    (he : e.trace ⊆ closure half) {τ : ℝ} (hτ0 : 0 < τ) (hτI : τ ∈ I)
    (hin : ∀ t ∈ Ico 0 τ, translate (p.side.sign * ρ : ℝ) (e.run t) ∈ half ∪ realPt '' p.side.ray)
    (hend : ∃ x ∈ p.side.opp.ray, translate (p.side.sign * ρ : ℝ) (e.run τ) = realPt x)
    (hfol : ∀ m, Follows p ρ y₀ e d (rad 1 m)) :
    ∃ s ∈ I, translate y₀ (d.run s) = p.chart (translate (p.side.sign * ρ : ℝ) (e.run τ)) ∧
      translate y₀ (d.run s) ∈ c.trace ∧ translate y₀ (d.run s) ≠ pole ∧
      ∀ u ∈ Ico 0 s, translate y₀ (d.run u) ∉ c.trace ∧ ∃ u' ∈ Ico 0 τ,
        translate y₀ (d.run u) = p.chart (translate (p.side.sign * ρ : ℝ) (e.run u')) := by
  have hcov : ∀ t ∈ Ico 0 τ, ∃ z ∈ ball (0 : ℂ) 1, 0 ≤ z.im ∧ e.run t = pt (koe p.side.sign ρ z) := by
    intro t ht
    have key : ∀ ζ : ℂ, (0 < ζ.im ∨ ζ.im = 0 ∧ 0 < p.side.sign * ζ.re) →
        translate (p.side.sign * ρ : ℝ) (e.run t) = pt ζ →
          ∃ z ∈ ball (0 : ℂ) 1, 0 ≤ z.im ∧ e.run t = pt (koe p.side.sign ρ z) := by
      intro ζ hζ hζe
      obtain ⟨z, hz, hz0, hz1⟩ := koe_surj (σ := p.side.sign) (sign_sq' p.side) hρ hζ
      refine ⟨z, hz, hz0, ?_⟩
      have hinj : Function.Injective (translate ((p.side.sign * ρ : ℝ) : ℂ)) :=
        Function.LeftInverse.injective (g := translate (-((p.side.sign * ρ : ℝ) : ℂ))) fun q =>
          congrFun (N15_4Fin.translate_back ((p.side.sign * ρ : ℝ) : ℂ)) q
      refine hinj (hζe.trans ?_)
      rw [← hz1]
      rfl
    rcases hin t ht with ⟨ζ, hζ, h⟩ | ⟨x, hx, h⟩
    · exact key ζ (Or.inl hζ) h.symm
    · exact key x (Or.inr ⟨Complex.ofReal_im x, by rw [Complex.ofReal_re]; exact hx⟩) h.symm
  obtain ⟨s, hs, h1, h2⟩ := N6_3Fin.reach_point hp hρ (rad_mono one_pos) (fun _ => rad_exists) he hτ0
    hτI hcov hfol
  obtain ⟨x, hx, hxe⟩ := hend
  have h3 := far_ne_pole hc hp hx
  rw [← hxe, ← h1] at h3
  refine ⟨s, hs, h1, h3.1, h3.2, fun u hu => ?_⟩
  obtain ⟨u', hu', h4⟩ := h2 u hu
  exact ⟨h4 ▸ near_off hp (hin u' hu'), u', hu', h4⟩

end IGBlueprint.Lib.N15_8Fin
