import IGBlueprint.Lib.N11_4SdyPas
import IGBlueprint.Lib.N12_2FinSet

/-!
# Node 11.4, `StayStep`: a walk which has come to its bank follows it to the end

`Stick e d a c`: `a` begins at the end `e`. If `a` is near the end until `t`, and `c` contains the part of `a` between `r` and `t`,
then `c` contains `a` up to `r`. `stick_of`: this holds for the picture `c` of the path of a pass and the bank `a` of the pass, if near
the end no wall value is positive.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N11_4Sdy

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N7_3Fin
open IGBlueprint.Lib.N9_3Fin (Cht Rim rim_cases rim_real rim_sub)
open IGBlueprint.Lib.N10_7Fin
open IGBlueprint.Lib.N12_2Fin (bp bp_cont bp_inj initial)

local notation "I" => unitInterval

/-- Where `c` runs along `a` near the end `e`, it follows `a` to the end. -/
def Stick (e : End) (d : ℝ) (a c : Curve) : Prop := ∀ r t : ℝ, 0 < r → r < t → t ≤ 1 → (∀ u ∈ Icc 0 t, a.run u ∈ e.near d) →
  (∀ u ∈ Icc r t, a.run u ∈ c.trace) → ∀ u ∈ Icc 0 r, a.run u ∈ c.trace

section
variable {F : SphereMap} {σ : Side} {a : Curve}

/-- The bank beyond `y`, with its end. -/
def beyond (F : SphereMap) (σ : Side) (y : ℝ) : Set Sph := insert (F pole) ((fun z => F (bp σ z)) '' Ici y)

theorem beyond_set (hF : Cht F) (y : ℝ) : IsClosed (beyond F σ y) ∧ IsPreconnected (beyond F σ y) := by
  have hc : Continuous fun z => F (bp σ z) := hF.cont.comp_continuous (bp_cont _) fun _ => realPt_mem _
  have hlim : Tendsto (fun z => F (bp σ z)) atTop (𝓝 (F pole)) := by
    have h1 := hF.cont _ N17_2Chart.pole_mem
    exact Tendsto.comp h1 (tendsto_nhdsWithin_iff.2 ⟨far_pole _, Eventually.of_forall fun z => realPt_mem _⟩)
  refine ⟨?_, ?_⟩
  · refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun z hz => ?_)
    unfold beyond at hz ⊢
    rw [mem_compl_iff, mem_insert_iff, not_or] at hz
    obtain ⟨U, V, hU, hV, h1, h2, h3⟩ := t2_separation hz.1
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually (hV.mem_nhds h2))
    have h4 : IsClosed ((fun z => F (bp σ z)) '' Icc y N) := (isCompact_Icc.image hc).isClosed
    filter_upwards [hU.mem_nhds h1, h4.isOpen_compl.mem_nhds fun ⟨u, hu, h5⟩ => hz.2 ⟨u, hu.1, h5⟩] with w hw hw'
    rintro (rfl | ⟨u, hu, rfl⟩)
    · exact disjoint_left.1 h3 hw h2
    · by_cases h6 : u ≤ N
      · exact hw' ⟨u, ⟨hu, h6⟩, rfl⟩
      · exact disjoint_left.1 h3 hw (hN u (not_le.1 h6).le)
  · refine IsPreconnected.subset_closure (isPreconnected_Ici.image _ hc.continuousOn) (subset_insert _ _) ?_
    refine insert_subset ?_ subset_closure
    exact mem_closure_of_tendsto hlim ((eventually_ge_atTop y).mono fun u hu => ⟨u, hu, rfl⟩)

theorem fb_inj (hF : Cht F) {y z : ℝ} (h : F (bp σ y) = F (bp σ z)) : y = z :=
  bp_inj σ (hF.inj (realPt_mem _) (realPt_mem _) h)

theorem fb_pole (hF : Cht F) (y : ℝ) : F (bp σ y) ≠ F pole := fun h =>
  OnePoint.coe_ne_infty _ (hF.inj (realPt_mem _) N17_2Chart.pole_mem h)

/-- **The bank in the order of the curve `a`**: the part up to a time is the bank beyond a point. -/
theorem upto (hF : Cht F) (ha : a.Simple) (h0 : a.start = F pole) (htr : a.trace = F '' Rim σ) {u : ℝ} (hu : u ∈ I) (hu0 : 0 < u) :
    ∃ y, 0 ≤ y ∧ a.run u = F (bp σ y) ∧ ∀ v ∈ I, a.run v ∈ beyond F σ y ↔ v ≤ u := by
  have pt_ : ∀ v ∈ I, 0 < v → ∃ y, 0 ≤ y ∧ a.run v = F (bp σ y) := fun v hv hv0 => by
    obtain ⟨q, hq, e⟩ := htr.subset ⟨v, hv, rfl⟩
    rcases rim_cases hq with rfl | ⟨x, hx, rfl⟩
    · exact absurd (ha ⟨le_rfl, zero_le_one⟩ hv (h0.trans e)) hv0.ne
    · exact ⟨σ.sign * x, hx, by rw [← e]; show _ = F (realPt _); rw [sgn]⟩
  have sub : ∀ y, 0 ≤ y → beyond F σ y ⊆ a.trace := fun y hy => by
    rw [htr]
    refine insert_subset ⟨pole, Or.inr (Or.inl rfl), rfl⟩ ?_
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨_, rim_real (by rw [sgn]; exact hy.trans hz), rfl⟩
  have ini : ∀ y, 0 ≤ y → ∃ t ∈ I, ∀ v ∈ I, a.run v ∈ beyond F σ y ↔ v ≤ t := fun y hy =>
    initial ha (beyond_set hF y).1 (beyond_set hF y).2 (sub y hy) (h0 ▸ mem_insert _ _)
  obtain ⟨y, hy, e⟩ := pt_ u hu hu0
  obtain ⟨t, ht, h1⟩ := ini y hy
  have h2 : u ≤ t := (h1 u hu).1 (e ▸ Or.inr ⟨y, self_mem_Ici, rfl⟩)
  have h3 : t ≤ u := by
    obtain ⟨z, hz, ez⟩ := pt_ t ht (hu0.trans_le h2)
    have h4 := (h1 t ht).2 le_rfl
    rw [ez] at h4
    rcases h4 with h4 | ⟨z', h4, h5⟩
    · exact absurd h4 (fb_pole hF _)
    obtain rfl := fb_inj hF h5
    obtain ⟨t', ht', h6⟩ := ini z' hz
    have h7 : t ≤ t' := (h6 t ht).1 (ez ▸ Or.inr ⟨z', self_mem_Ici, rfl⟩)
    have h8 := (h6 u hu).2 (h2.trans h7)
    rw [e] at h8
    rcases h8 with h8 | ⟨z, h8, h9⟩
    · exact absurd h8 (fb_pole hF _)
    obtain rfl := fb_inj hF h9
    have : z' = z := le_antisymm h8 h4
    exact (ha ht hu (by rw [ez, e, this])).le
  exact ⟨y, hy, e, by rwa [← le_antisymm h2 h3] at h1⟩

/-- **A pass which has come to its bank follows it.** -/
theorem stick_of (hF : Cht F) (ha : a.Simple) (h0 : a.start = F pole) (htr : a.trace = F '' Rim σ) {p : Pass} (hs : p.side = σ)
    (hk : ordinary p.k) (hu : p.data.valid) (hR : Regular p) (hg : p.good) {c : Curve} (hc : c.trace = F '' p.arc.trace) {e : End} {d : ℝ}
    (hv : ∀ x z, 0 ≤ x → x < z → (∀ r ∈ Ioo x z, F (bp σ r) ∈ e.near d) → ∃ r ∈ Ioo x z, p.data.val r ≤ 0) : Stick e d a c := by
  subst hs
  intro r t hr hrt ht hn hi
  have tI : t ∈ I := ⟨(hr.trans hrt).le, ht⟩
  have rI : r ∈ I := ⟨hr.le, hrt.le.trans ht⟩
  obtain ⟨yt, t0, et, ht1⟩ := upto hF ha h0 htr tI (hr.trans hrt)
  obtain ⟨yr, r0, er, hr1⟩ := upto hF ha h0 htr rI hr
  have sub : ∀ y, 0 ≤ y → F (bp p.side y) ∈ a.trace := fun y hy => by
    rw [htr]; exact ⟨_, rim_real (by rw [sgn]; exact hy), rfl⟩
  have lt : yt < yr := by
    have h1 := (ht1 r rI).2 hrt.le
    rw [er] at h1
    rcases h1 with h1 | ⟨z, h1, h2⟩
    · exact absurd h1 (fb_pole hF _)
    obtain rfl := fb_inj hF h2
    refine lt_of_le_of_ne h1 fun h => hrt.ne (ha rI tI (by rw [er, et, h]))
  have arc : ∀ y, F (bp p.side y) ∈ c.trace → bp p.side y ∈ p.arc.trace := fun y hy => by
    rw [hc] at hy
    obtain ⟨q, hq, e1⟩ := hy
    have e2 : q = bp p.side y := hF.inj (hg.2.1.2.2 hq) (realPt_mem _) e1
    exact e2 ▸ hq
  have h2 := rest_on hk hu hR lt (fun y hy => by
    obtain ⟨u, hu, e1⟩ := sub y (t0.trans hy.1)
    have h3 : u ≤ t := (ht1 u hu).1 (by rw [e1]; exact Or.inr ⟨y, hy.1, rfl⟩)
    have h4 : r ≤ u := by
      by_contra h4
      have hu0 : 0 < u := lt_of_le_of_ne hu.1 fun h5 => fb_pole hF y (by rw [← e1, ← h5]; exact h0)
      obtain ⟨y', -, e2, h5⟩ := upto hF ha h0 htr hu hu0
      obtain rfl := fb_inj hF (e1.symm.trans e2)
      exact h4 ((h5 r rI).1 (by rw [er]; exact Or.inr ⟨yr, hy.2, rfl⟩))
    exact arc y (e1 ▸ hi u ⟨h4, h3⟩)) fun x z hx hxz => hv x z (t0.trans hx) hxz fun s hs => by
      obtain ⟨u, hu, e1⟩ := sub s ((t0.trans hx).trans hs.1.le)
      have h3 : u ≤ t := (ht1 u hu).1 (by rw [e1]; exact Or.inr ⟨s, hx.trans hs.1.le, rfl⟩)
      exact e1 ▸ hn u ⟨hu.1, h3⟩
  intro u hu
  rw [hc]
  rcases (hr1 u ⟨hu.1, hu.2.trans rI.2⟩).2 hu.2 with h3 | ⟨y, hy, h3⟩
  · rw [h3]
    refine ⟨pole, ?_, rfl⟩
    have := finish_mem p.arc
    rwa [hg.2.1.2.1] at this
  · rw [← h3]; exact ⟨_, h2 y hy, rfl⟩

end

end IGBlueprint.Lib.N11_4Sdy

end
