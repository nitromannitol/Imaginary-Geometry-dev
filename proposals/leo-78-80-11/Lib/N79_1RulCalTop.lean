import IGBlueprint.Lib.N79_1RulCalEdg
import IGBlueprint.Lib.N79_1RulCalSee
import IGBlueprint.Lib.N79_1RulCalNea

/-!
# Node 79.1: the calibration `CalNear`

`strand_hold`: almost surely, at every time of a line in the open strip the angular field has the flow line heights of the line on both sides, with the
absolute turn. The whole number of turns is constant near each time, also across the visits of the left edge; it is `0` at the start.
`calNear`: so the turn of the line is near each time the turn of the ray.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N79_1RulCal

open IGBlueprint IGBlueprint.Lib IGBlueprint.AnnularCut IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N79_1RulOrd
open IGBlueprint.Lib.N79_1RulMet
open IGBlueprint.Lib.N79_1RulSty (Strand)
open IGBlueprint.Lib.N66_1Fin (Sided)
open IGBlueprint.Lib.N79_1PosSta (edgeWord)

variable {p : PairParameters} {I : AnnularCut} {s : Bool} {h : Fld I.window} {A : Curve} {a b c ε y : ℝ}

/-- A rational point. -/
def pnt (x : ℚ × ℚ) : ℂ := (x.1 : ℂ) + (x.2 : ℂ) * Complex.I

/-- The height of the start. -/
def root (I : AnnularCut) (s : Bool) : ℝ := if s then I.force else I.driver

/-- Between two times of an edge line there is a time in the open strip. -/
theorem runs_dense {M : ℝ} {W : ℂ} (gr : Graph M A W) {k x θ : ℝ} {g : HField} {Y : Stage} {κ : ℝ → ℝ} (hY : Held k x θ g Y) (R : Runs A Y c ε y a b κ)
    (h1 : M ≤ I.modulus) (ha : 0 ≤ a) (hb : b < 1) {r w : ℝ} (hr : a ≤ r) (hrw : r < w) (hw : w < b) :
    ∃ u ∈ Ioo r w, N79_1Cross.ext A u ∈ I.openStrip := by
  have hrI : r ∈ Ico a b := ⟨hr, hrw.trans hw⟩
  have hwI : w ∈ Ico a b := ⟨hr.trans hrw.le, hw⟩
  obtain ⟨q, hq, hq'⟩ := hY.leaves _ _ (R.time r hrI).1 (R.mono hrI hwI hrw) (R.time w hwI).2
  obtain ⟨u, hu, rfl⟩ := intermediate_value_Ioo hrw.le (R.cont.mono fun t ht => ⟨hr.trans ht.1, ht.2.trans_lt hw⟩) hq
  have huI : u ∈ Ico a b := ⟨hr.trans hu.1.le, hu.2.trans hw⟩
  refine ⟨u, hu, ?_, ?_⟩
  · obtain ⟨z, hz, e⟩ := hq'
    rw [R.pos u huI, ← e, N79_1Cross.value_pt]
    have : 0 < z.im := hz
    simpa using this
  · exact (gr.re_mid ⟨ha.trans huI.1, huI.2.trans hb⟩).2.trans_le h1

/-- Near the time `t` the number of whole turns is `m` wherever the line is in the open strip. -/
def Near (p : PairParameters) (I : AnnularCut) (s : Bool) (A : Curve) (h : Fld I.window) (m : ℤ) (t : ℝ) : Prop :=
  ∀ᶠ u in 𝓝 t, u ∈ Ioo (0:ℝ) 1 → N79_1Cross.ext A u ∈ I.openStrip → Hold p I s A h u m

/-- **One line.** The number of whole turns spreads from the start over all times. -/
theorem spread (hp : p.good) (hI : I.marked)
    (h1 : ∀ t ∈ Ioo (0:ℝ) 1, ∃ m, Near p I s A h m t) (h2 : ∃ t ∈ Ioo (0:ℝ) 1, Near p I s A h 0 t)
    (h3 : ∀ t ∈ Ioo (0:ℝ) 1, ∃ᶠ u in 𝓝 t, N79_1Cross.ext A u ∈ I.openStrip)
    (h4 : ∀ u ∈ Ioo (0:ℝ) 1, N79_1Cross.ext A u ∈ I.openStrip → Sided univ (full p s 0 A) u) :
    ∀ t ∈ Ioo (0:ℝ) 1, N79_1Cross.ext A t ∈ I.openStrip → Hold p I s A h t 0 := by
  have ho : ∀ m, IsOpen {t | Near p I s A h m t} := fun m => isOpen_iff_mem_nhds.2 fun t ht => ht.eventually_nhds
  have ho' : IsOpen {t | ∃ m ≠ 0, Near p I s A h m t} := by
    have : {t | ∃ m ≠ 0, Near p I s A h m t} = ⋃ m ∈ {m : ℤ | m ≠ 0}, {t | Near p I s A h m t} := by ext t; simp
    rw [this]; exact isOpen_biUnion fun m _ => ho m
  have key : ∀ t ∈ Ioo (0:ℝ) 1, Near p I s A h 0 t := by
    by_contra hcon
    push Not at hcon
    obtain ⟨t, ht, hn⟩ := hcon
    obtain ⟨m, hm⟩ := h1 t ht
    have hm0 : m ≠ 0 := fun e => hn (e ▸ hm)
    obtain ⟨t₀, ht₀, hn₀⟩ := h2
    obtain ⟨v, hv, hv0, m', hm', hvm⟩ := (isPreconnected_Ioo (a := (0:ℝ)) (b := 1)) _ _ (ho 0) ho' (fun t ht => by
      obtain ⟨m, hm⟩ := h1 t ht
      by_cases e : m = 0
      · exact Or.inl (e ▸ hm)
      · exact Or.inr ⟨m, e, hm⟩) ⟨t₀, ht₀, hn₀⟩ ⟨t, ht, m, hm0, hm⟩
    obtain ⟨u, hu, ⟨u1, u2⟩, u3⟩ := ((h3 v hv).and_eventually ((show ∀ᶠ u in 𝓝 v, _ from hv0).and hvm |>.and (Ioo_mem_nhds hv.1 hv.2))).exists
    exact hm' (Hold.unique hp hI (u2 u3 hu) (u1 u3 hu) (h4 u u3 hu))
  exact fun t ht hs => (key t ht).self_of_nhds ht hs

/-- **The heights of the field along every line, with the absolute turn.** -/
theorem strand_hold (hp : p.good) (hI : I.marked) (s : Bool) :
    ∀ᵐ h ∂I.gaussian p, ∀ A : Curve, Strand p I h s A → ∀ t ∈ Ioo (0:ℝ) 1, N79_1Cross.ext A t ∈ I.openStrip →
      Hold p I s A h t 0 ∧ Sided univ (full p s 0 A) t := by
  have k1 : ∀ᵐ h ∂I.gaussian p, ∀ (x y : ℚ × ℚ) (δ η ε : ℚ), pnt y ∈ ball (pnt x) (δ:ℝ) → (δ:ℝ) < η → (η:ℝ) < ε → 2 * (ε:ℝ) < π →
      ball (pnt x) (ε:ℝ) ⊆ I.openStrip → ∀ A : Curve, Strand p I h s A → ∀ a b : ℝ, 0 < a → a < b → b < 1 →
      (A.part a b).subarc (I.localRay p s (win (ball (pnt x) δ)) (win (ball (pnt x) η)) (win (ball (pnt x) ε)) (pnt y) h) →
        ∀ t ∈ Ioo a b, ∃ m : ℤ, ∀ᶠ u in 𝓝 t, Hold p I s A h u m ∧ Sided univ (full p s 0 A) u := by
    simp only [ae_all_iff]
    intro x y δ η ε h1 h2 h3 h4 h5
    have := ae_local_hold hp hI s h1 h2 h3 h4 h5
    simpa only [ae_all_iff] using this
  have k2 : ∀ᵐ h ∂I.gaussian p, ∀ c ε : ℚ, 0 < (ε:ℝ) → 2 * (ε:ℝ) < min π I.modulus →
      (∀ x : ℚ, |(x:ℝ) - c| < ε → (edgeWord p I s c ε x).ready → Edged p I s c ε x (I.edgeField p h c ε)) ∧
      (|root I s - c| < ε → (edgeWord p I s c ε (root I s)).ready → Edged p I s c ε (root I s) (I.edgeField p h c ε)) := by
    simp only [ae_all_iff, eventually_and]
    intro c ε h1 h2
    exact ⟨fun x h3 h4 => ae_edge hp hI h1 h2 h3 h4, fun h3 h4 => ae_edge hp hI h1 h2 h3 h4⟩
  filter_upwards [k1, k2] with h k1 k2 A hA
  obtain ⟨M, hM0, gr⟩ := hA.2
  obtain ⟨hs, h0, hfin, htr, f1, f2⟩ := hA.1
  have hM : M ≤ I.modulus := by
    obtain ⟨z, hz, e⟩ := hfin
    have h5 := gr.good.finish_re
    rw [← e, N79_1Cross.value_pt] at h5
    rw [← h5]; exact (show z.re ∈ Ioo 0 I.modulus from hz).2.le
  have hsp : ∀ (c : ℂ) (r : ℝ), onSphere (win (ball c r)) ⊆ I.strip → ball c r ⊆ I.openStrip := fun c r h w hw => by
    obtain ⟨w', hw', e⟩ := h ⟨w, by rw [N79_1.points_disc]; exact hw, rfl⟩
    rwa [← OnePoint.coe_injective e]
  have hrun : ∀ t ∈ Ioo (0:ℝ) 1, A.run t = pt (N79_1Cross.ext A t) := fun t ht => (gr.pt_ext ⟨ht.1.le, ht.2.le⟩).symm
  have strip : ∀ t ∈ Ioo (0:ℝ) 1, N79_1Cross.ext A t ∈ I.openStrip → ∃ m : ℤ, ∀ᶠ u in 𝓝 t, Hold p I s A h u m ∧ Sided univ (full p s 0 A) u :=
    fun t ht hst => by
      obtain ⟨c, z, δ, η, ε, a, b, ⟨x1, x2, rfl⟩, ⟨y1, y2, rfl⟩, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10⟩ := f1 t ht (by rw [hrun t ht]; exact ⟨_, hst, rfl⟩)
      rw [N79_1.points_disc] at m4
      exact k1 (x1, x2) (y1, y2) δ η ε m4 (by exact_mod_cast m1) (by exact_mod_cast m2) m3 (hsp _ _ m5) A hA a b m6 (m7.trans m8) m9 m10 t ⟨m7, m8⟩
  have sided : ∀ u ∈ Ioo (0:ℝ) 1, N79_1Cross.ext A u ∈ I.openStrip → Sided univ (full p s 0 A) u := fun u hu hst => by
    obtain ⟨m, hm⟩ := strip u hu hst
    exact hm.self_of_nhds.2
  -- the visits of the edge
  have base : ∀ t ∈ Ico (0:ℝ) 1, A.run t ∈ I.base → ∃ (c ε y a b : ℝ) (g : HField) (Y : Stage) (κ : ℝ → ℝ) (m : ℤ),
      ((t = 0 ∧ a = 0 ∧ y = root I s) ∨ (0 < a ∧ a < t)) ∧ t < b ∧ b < 1 ∧ Held p.q (-y) (pathAngle p s) g Y ∧ Runs A Y c ε y a b κ ∧
      (∀ r w : ℝ, a ≤ r → r < w → w < b →
        (full p s 0 A).arg r w = (boundaryPassage p.q 0 Y.path).arg (κ r) (κ w) - π / 2 + fullTurn * m) ∧
      ∀ u ∈ Ioo a b, N79_1Cross.ext A u ∈ I.openStrip → Hold p I s A h u m := fun t ht htb => by
    obtain ⟨c, ε, y, a, b, e1, e2, e3, e4, e5, e6, e7, e8⟩ := f2 t ht htb
    have e1' : (0:ℝ) < ε := by exact_mod_cast e1
    have hE : Edged p I s c ε y (I.edgeField p h c ε) := by
      rcases e4 with ⟨-, -, hy⟩ | ⟨-, -, x, rfl⟩
      · have hy : y = root I s := hy
        rw [hy] at e3 e5 ⊢
        exact (k2 c ε e1' e2).2 e3 e5
      · exact (k2 c ε e1' e2).1 x e3 e5
    have ha : 0 ≤ a := by rcases e4 with ⟨-, h, -⟩ | ⟨h, -⟩ <;> [exact h.ge; exact h.le]
    have hab : a < b := by rcases e4 with ⟨h, h', -⟩ | ⟨-, h, -⟩ <;> [(rw [h'] ; rwa [h] at e6); exact h.trans e6]
    obtain ⟨g, Y, κ, l1, l2, l3⟩ := exists_runs hs ha hab e7 hE e8
    obtain ⟨m, hm⟩ := runs_turn (p := p) (s := s) gr l2 l3 hab
    refine ⟨c, ε, y, a, b, g, Y, κ, m, ?_, e6, e7, l2, l3, hm, fun u hu hst => runs_hold hp hI e2 e1' gr l1 l2 l3 hm hu hst⟩
    rcases e4 with h | ⟨h, h', -⟩
    · exact Or.inl h
    · exact Or.inr ⟨h, h'⟩
  have cases : ∀ t ∈ Ioo (0:ℝ) 1, N79_1Cross.ext A t ∈ I.openStrip ∨ A.run t ∈ I.base := fun t ht => by
    rcases htr ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩ with h | h
    · rw [hrun t ht] at h
      obtain ⟨z, hz, e⟩ := h
      left; rw [← OnePoint.coe_injective e]; exact hz
    · exact Or.inr h
  have key := spread (s := s) (A := A) (h := h) hp hI (fun t ht => ?_) ?_ (fun t ht => ?_) sided
  · exact fun t ht hst => ⟨key t ht hst, sided t ht hst⟩
  · rcases cases t ht with h5 | h5
    · obtain ⟨m, hm⟩ := strip t ht h5
      exact ⟨m, hm.mono fun u hu _ _ => hu.1⟩
    · obtain ⟨c, ε, y, a, b, g, Y, κ, m, e1, e2, e3, -, -, -, e4⟩ := base t ⟨ht.1.le, ht.2⟩ h5
      have hat : a < t := by rcases e1 with ⟨h, -, -⟩ | ⟨-, h⟩ <;> [exact absurd h ht.1.ne'; exact h]
      exact ⟨m, by filter_upwards [Ioo_mem_nhds hat e2] with u hu _ using e4 u hu⟩
  · have hst : A.run 0 = pt (((root I s : ℝ) : ℂ) * Complex.I) := by
      have : A.run 0 = I.start s := h0
      rw [this]; unfold AnnularCut.start root; split_ifs <;> rfl
    obtain ⟨c, ε, y, a, b, g, Y, κ, m, e1, e2, e3, l2, l3, hm, e4⟩ := base 0 ⟨le_rfl, one_pos⟩ (by rw [hst]; exact ⟨_, by simp, rfl⟩)
    rcases e1 with ⟨-, rfl, rfl⟩ | ⟨h5, h6⟩
    · have gr' : Graph M A (((root I s : ℝ) : ℂ) * Complex.I) := by
        refine ⟨gr.good, gr.inf, ?_, gr.last⟩
        show value (A.run 0) = _
        rw [hst]; rfl
      have hm0 : m = 0 := runs_zero gr' l2 l3 e2 hm
      rw [hm0] at e4
      refine ⟨b / 2, ⟨by linarith, by linarith⟩, ?_⟩
      filter_upwards [Ioo_mem_nhds (show 0 < b / 2 by linarith) (show b / 2 < b by linarith)] with u hu _ using e4 u hu
    · exact absurd (h5.trans h6) (lt_irrefl _)
  · rcases cases t ht with h5 | h5
    · exact (gr.proper.cont.continuousAt.eventually ((isOpen_Ioo.preimage Complex.continuous_re).mem_nhds h5)).frequently
    · obtain ⟨c, ε, y, a, b, g, Y, κ, m, e1, e2, e3, l2, l3, -, -⟩ := base t ⟨ht.1.le, ht.2⟩ h5
      have ha : 0 ≤ a := by rcases e1 with ⟨-, h, -⟩ | ⟨h, -⟩ <;> [exact h.ge; exact h.le]
      have hat : a ≤ t := by rcases e1 with ⟨h, h', -⟩ | ⟨-, h⟩ <;> [rw [h, h']; exact h.le]
      refine Metric.nhds_basis_ball.frequently_iff.2 fun δ hδ => ?_
      obtain ⟨u, hu, hu'⟩ := runs_dense gr l2 l3 hM ha e3 hat (show t < min (t + δ) ((t + b) / 2) from lt_min (by linarith) (by linarith))
        ((min_le_right _ _).trans_lt (by linarith))
      refine ⟨u, ?_, hu'⟩
      rw [Real.ball_eq_Ioo]
      exact ⟨by linarith [hu.1], hu.2.trans_le (min_le_left _ _)⟩

/-- **The calibration.** Near each time of a local ray the turn of a line of the strip is the turn of the ray of the field. -/
theorem calNear : CalNear := by
  intro p hp _ I hI _ s c z δ η ε hz h1 h2 h3 hU F hF Ω _ P _ h G b
  have k := strand_hold hp hI s
  rw [← b.law.2] at k
  filter_upwards [ae_ray_hold (s := s) hp hI hz h1 h2 h3 hU hF b, ae_of_ae_map b.law.1 k] with ω r1 r2 A hA a' b' ha hab hb hs i hi f f1 f2 f3 t ht
  obtain ⟨m, m1, m2⟩ := (r1 A hA a' b' ha hab hb hs).2 i hi f f1 f2 (fun u hu => (f3 u hu).1) t ht
  obtain ⟨g1, g2⟩ := m2.self_of_nhds
  have hst : N79_1Cross.ext A t ∈ I.openStrip := by
    obtain ⟨w, r, a1, -, a3, -⟩ := g1
    exact a1 a3
  have hm : m = 0 := Hold.unique hp hI g1 (r2 A hA t ⟨ha.trans ht.1, ht.2.trans hb⟩ hst).1 g2
  filter_upwards [m1] with e he hlt
  rw [he hlt, hm]; simp

end IGBlueprint.Lib.N79_1RulCal
