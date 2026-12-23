import IGBlueprint.Lib.N9_6FinBdd
import IGBlueprint.Lib.N9_6FinTight
import IGBlueprint.Lib.N9_4FinTrn

/-!
# Node 9.6: profiles with one required wall

`dens_some`, `ref_pmend1`, `dens_pmend1`: the density and the reference law of a profile with a wall on the
side `s` only, and of the same profile with changed ends. `ref_G1`: the paths of the reference law avoid the
shore `s`. `tight_sideD`: the side derivatives at the points of the shore `s` are tight, uniformly in the wall.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal

namespace IGBlueprint.Lib.N9_6Fin

open IGBlueprint IGBlueprint.Lib.N7_2Fin IGBlueprint.Lib.N9_4Fin

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

variable {k : ℝ} {p q : Profile} {s : Side} {a b : Side → ℝ} {fb ft : Side → Bool}

theorem req_iff (h : p.one = some s) (d : Side) : p.required d ↔ d = s := by
  unfold Profile.required
  rw [h]
  constructor
  · rintro (h | h)
    · cases h
    · exact (Option.some.inj h).symm
  · rintro rfl; exact Or.inr rfl

/-- **The density of a profile with one wall.** -/
theorem dens_some (h : p.one = some s) (k : ℝ) (c : Curve) : p.density k c = wf k s (p.wall s) c := by
  have h1 : p.factor k s c = wf k s (p.wall s) c := by
    unfold Profile.factor wf
    rw [ite_eq_left ((req_iff h s).2 rfl)]
  have h2 : p.factor k s.opp c = 1 := by
    unfold Profile.factor
    exact ite_eq_right (not_opp (req_iff h))
  unfold Profile.density
  cases s
  · rw [h1, show p.factor k .right c = 1 from h2, mul_one]
  · rw [h1, show p.factor k .left c = 1 from h2, one_mul]

/-- Profiles with the same absolute displacements have the same reference law. -/
theorem ref_congr1 (hk : 0 < k) (hp : p.valid) (hq : q.valid) (h1 : p.one = some s) (h2 : q.one = some s)
    (hr : p.r = q.r) (h : ∀ r, |(p.wall s).val r| = |(q.wall s).val r|) : p.reference k = q.reference k := by
  have ho : ∀ {p : Profile}, p.valid → (p.protectedWord k).ordered := fun {p} hp => by
    unfold Profile.protectedWord; rw [wordFor_eq hp]; exact Shp.ordered _ _
  refine N14_1.chordal_eq_of_cum hk (ho hp) (ho hq) fun d r hr' => ?_
  unfold Profile.protectedWord
  by_cases hd : d = s
  · subst hd
    rw [cum_word hp ((req_iff h1 d).2 rfl) k _ hr', cum_word hq ((req_iff h2 d).2 rfl) k _ hr', h]
  · rw [N9_1Fin.cum_free (fun h => hd ((req_iff h1 d).1 h)) k _ hr',
      N9_1Fin.cum_free (fun h => hd ((req_iff h2 d).1 h)) k _ hr', hr]

theorem ref_pmend1 (hk : 0 < k) (hp : p.valid) (h1 : p.one = some s)
    (h : ∀ s, (p.wall s).endCuts (a s) (b s)) : (pmend p fb ft a b).reference k = p.reference k :=
  ref_congr1 hk (pmend_valid hp h) hp h1 h1 rfl fun r => (mend_facts (hp.1 s) (h s) _ _).2.1 r

/-- **The density of a profile with changed ends.** -/
theorem dens_pmend1 (h1 : p.one = some s) (h : ∀ s, (p.wall s).endCuts (a s) (b s)) (k : ℝ) (c : Curve) :
    (pmend p fb ft a b).density k c = p.density k c * eW k (fb s) (ft s) (a s) (b s) s (p.wall s) c *
      eB k (fb s) (ft s) (a s) (b s) s (p.wall s) c := by
  rw [dens_some (p := pmend p fb ft a b) h1, dens_some h1]
  exact wf_mend k s (h s).2.1 (steps_cut (h s)).1 (steps_cut (h s)).2 _ _ c

/-- **Almost every path of the reference law avoids the shore of the wall.** -/
theorem ref_G1 (hko : ordinary k) (hp : p.valid) (h1 : p.one = some s) : ∀ᵐ c ∂p.reference k, G1 s c := by
  have h := part_mid hko hp
  rw [ref_eq hp] at h ⊢
  filter_upwards [h, ae_ref hko hp] with c h2 h3
  have hs := (req_iff h1 s).2 rfl
  exact ⟨mid_of h2.1.1 h2.1.2.1 (h3.2.1.2 s hs), h3.2.2 s hs⟩

/-- **The reference law is the ordinary law for the absolute displacements.** -/
theorem ref_abs (hko : ordinary k) (hp : p.valid) (h1 : p.one = some s) :
    (absP p).ordinaryLaw k = p.reference k := by
  have hq := absP_valid hp
  have h2 : (absP p).reference k = p.reference k := ref_congr1 hko.1 hq hp h1 h1 rfl fun r => by
    rw [absP_val hp, abs_abs]
  have h3 : chordal k ((absP p).actual k) = p.reference k := by
    rw [← h2]
    unfold Profile.actual Profile.reference Profile.protectedWord
    have ho : ∀ f, ((absP p).wordFor k f).ordered := fun f => by
      rw [wordFor_eq hq]; exact Shp.ordered _ _
    refine N14_1.chordal_eq_of_cum hko.1 (ho _) (ho _) fun d r hr => ?_
    by_cases hd : (absP p).required d
    · rw [cum_word hq hd k _ hr, cum_word hq hd k _ hr]
      simp only [absP_val hp, abs_abs, id]
    · rw [N9_1Fin.cum_free hd k _ hr, N9_1Fin.cum_free hd k _ hr]
  have := ref_prob hko.1 hp
  have h4 : (absP p).restricted k = p.reference k := by
    unfold Profile.restricted
    rw [h3]
    refine Measure.restrict_eq_self_of_ae_mem ?_
    have h := part_mid hko hq
    rw [h2] at h
    exact h.mono fun c hc => hc.1.2.2
  unfold Profile.ordinaryLaw normalize
  rw [h4, measure_univ, inv_one, one_smul]

/-- **The side derivatives at the marks are a.e. measurable.** -/
theorem aem_mark1 (hko : ordinary k) (hp : p.valid) (h1 : p.one = some s) {m : ℝ × ℝ}
    (hm : m ∈ (p.wall s).steps) : AEMeasurable (fun c => sideD c (s.sign * m.1)) (p.reference k) := by
  have hs := (req_iff h1 s).2 rfl
  have hW : WP p s = p.wall s := WP_req hs
  rw [← hW] at hm
  obtain ⟨i, rfl⟩ := List.get_of_mem hm
  rw [ref_eq hp]
  exact aem_d (shpP p hp) (σ := valP p hp k abs) hko (ref_legal hko.1 hp) (s := s)
    ((ae_ref hko hp).mono fun c hc => hc.2.1.2 s hs) i

/-- **Tightness of the side derivatives on the shore of the wall**, uniformly over all walls with nonnegative
ends. -/
theorem tight_sideD (hk : ordinary k) (r : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℝ, 0 < L ∧ ∀ (s : Side) (q : Profile), q.valid → q.endsOK → q.one = some s → q.r = r →
      ∀ x ∈ s.ray, (q.ordinaryLaw k).real {c | L < sideD c x} ≤ ε := by
  obtain ⟨η, hη, h⟩ := tight_one hk r hε
  refine ⟨48 / η, by positivity, fun s q hq he h1 hr x hx => ?_⟩
  have hs := req_iff h1
  have hx0 : x ≠ 0 := ray_ne hx
  have hae : ∀ᵐ c ∂q.ordinaryLaw k, halfChord c ∧ c.Simple := by
    have h2 : q.ordinaryLaw k ≪ q.restricted k := Measure.AbsolutelyContinuous.smul_left (Measure.AbsolutelyContinuous.refl _) _
    refine h2.ae_le ((N7_4Fin.ae_res hk hq he).mono fun c hc => ?_)
    obtain ⟨g1, g2, -⟩ := hc.2 s ((hs s).2 rfl)
    exact ⟨⟨hc.1.zero, g1, hc.1.sub⟩, g2⟩
  refine ENNReal.toReal_le_of_le_ofReal hε.le ((measure_mono_ae ?_).trans (h s q hq he hs hr x hx))
  filter_upwards [hae] with c hc hL
  by_contra hd
  refine absurd hL (not_lt.2 (N9_3Fin.sideD_le hc.2 hc.1 hx0 hη fun z hz hz' => ?_))
  exact disjoint_left.1 hd hz' ⟨z, ball_subset_closedBall hz, rfl⟩

end IGBlueprint.Lib.N9_6Fin
