import IGBlueprint.Lib.N77_3FinSpd

/-!
# Node 77.3: the chord of a ready word lands close to a middle path

`land`: step 2, `Land`. The chord is close to the path up to the exit from a large disk (`start_near`). The rest runs in the
chart of the complement; there it stays near infinity up to its landing (`rest_far`), and both rests are small.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical Real NNReal ENNReal

namespace IGBlueprint.Lib.N77_3Fin.Sup

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N7_3Fin (realPt_not_half realPt_mem finish_mem)
open IGBlueprint.Lib.N17_2Chart (mem_half pt_zero_mem pole_mem)
open IGBlueprint.Lib.N6_4Fin (trace_map_on cpt_half start_map_on finish_map_on)
open IGBlueprint.Lib.N10_6Fin (ES Tm)
open IGBlueprint.Lib.N4_6ClosedHit (closedHit)
open IGBlueprint.Lib.N13_2Fin (split_simple)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

variable {k : ℝ}

/-- The points of the line outside a disk, and infinity. -/
def Pfr (R : ℝ) : Set Sph := closure half ∩ halfᶜ ∩ circ R

theorem pfr_closed (R : ℝ) : IsClosed (Pfr R) :=
  (isClosed_closure.inter N1_1.isOpen_half.isClosed_compl).inter (circ_closed R)

/-- **The rest after a good beginning.** -/
theorem rest_lands (hk : ordinary k) {w : Word} (hw : w.ready) {V : Set Sph} (hV : IsClosed V) (hVp : pole ∈ V) {R ρ : ℝ}
    (hR : 0 < R) (hRρ : R < ρ)
    (hfar : ∀ (s : Side) (r : ℝ), R < r → crit k < w.cum s r ∧ (realPt (s.sign * r) ∈ V ∨ -2 < w.cum s r))
    {a : Stage} (ha : Ok w (circ ρ) a) (hf : a.path.finish ∈ Fsh w) (h1 : (a.path.through (circ ρ)).finish ∈ circ ρ)
    (h2 : (a.path.through (circ ρ)).finish ∈ half) (h3 : Disjoint (a.path.through (circ ρ)).trace V)
    (h4 : Disjoint (a.path.through (circ ρ)).trace (Pfr R)) {M : Set Curve} (hz : Zer k w V (circ ρ) M a) :
    ∃ b : Curve, (a.path.through (circ ρ)).finish = b.start ∧ b.trace ⊆ closure half ∩ far R ∧ b.finish ∈ V ∧
      (a.path.through (circ ρ)).join b ∉ M := by
  have hρ : 0 < ρ := hR.trans hRρ
  set b := a.path.through (circ ρ) with hb
  have hbp : pole ∉ b.trace := fun h => disjoint_left.1 h3 h hVp
  have hfb : b.finish ≠ pole := fun h => hbp (h ▸ finish_mem b)
  obtain ⟨T, t1, t2, t3, -, -, t6, t7⟩ := ha.visit (circ_closed ρ) (zero_circ hρ) h1 hfb
  have hlt : (T : ℝ≥0∞) < a.life := lt_of_le_of_ne t2 fun h => by
    have h5 := (t7 h).2
    rw [← h5] at hf
    rcases hf with h6 | ⟨s, x, -, h6, -⟩
    · exact hfb h6
    · exact realPt_not_half x (h6 ▸ h2)
  obtain ⟨hE, hTm⟩ := t6 hlt
  have hz1 := hz.1 ⟨hE, fun h => disjoint_left.1 h3 (finish_mem b) h⟩
  have hrdy := ha.rdy hE
  rw [hTm] at hz1 hrdy
  set f := a.zipChart T with hfd
  set v := a.reword w T with hv
  -- the chart of the rest
  have hgeo := ha.reg.geo t1 t2
  rw [t3] at hgeo
  obtain ⟨b', hb', -, -, hbZ, hbs, -⟩ := ha.reg.exists_fine t1 t2
  obtain ⟨U, hU, hch⟩ := StrongMarkov.zipChart_chord hb'.good.2.2.1 hb'.good.2.2.2 hb'.good.1 hb'.good.2.1 t1
  rw [hbZ, hbs, t3] at hch
  rw [hbs, t3] at hU
  have bs : b.Simple := by
    refine N4_5B.simple_part ha.simple le_rfl ?_ (N15_3G1Cut.firstTime_mem _ _).2
    refine lt_of_le_of_ne (N15_3G1Cut.firstTime_mem _ _).1 fun h => zero_circ hρ ?_
    have h5 := h1
    rw [hb, through_fin, ← h, show a.path.run 0 = pt 0 from ha.start] at h5
    exact h5
  have hfine := low_fine bs h2 hbp hU hch
  have bd : b.trace ⊆ disk ρ := disk_of hρ ha.start
  -- the ray
  obtain ⟨z, hz0, hzb⟩ := h2
  have hzρ : ‖z‖ = ρ := by
    refine le_antisymm (pt_disk.1 (by rw [show pt z = b.finish from hzb]; exact bd (finish_mem b))) (not_lt.1 fun h => ?_)
    rw [← hzb] at h1
    exact h1 ⟨z, mem_ball_zero_iff.2 h, rfl⟩
  obtain ⟨r1, r2, r3, r4⟩ := ray_facts hz0
  have rf : ∀ p ∈ (ray z).trace, p ∈ far R := fun p hp => by
    by_cases hpp : p = pole
    · rw [hpp]; exact pole_far R
    · obtain ⟨y, -, rfl, h5, -⟩ := r4 p hp hpp
      exact pt_far.2 (by linarith)
  have ho : (ray z).openTrace ⊆ f '' half := by
    rintro _ ⟨t, ht, rfl⟩
    have htI : t ∈ unitInterval := ⟨ht.1.le, ht.2.le⟩
    have n1 : (ray z).run t ≠ pole := fun e => ht.2.ne (r1 htI ⟨zero_le_one, le_rfl⟩ (e.trans r3.symm))
    have n2 : (ray z).run t ≠ pt z := fun e => ht.1.ne' (r1 htI ⟨le_rfl, zero_le_one⟩ (e.trans r2.symm))
    obtain ⟨y, hy, e, -, h5⟩ := r4 _ ⟨t, htI, rfl⟩ n1
    rw [e]; exact out_sub bd hU hch hy (by have := h5 n2; linarith)
  obtain ⟨m1, m2⟩ := hfine.lift_mid r1 (by rw [r2, hch.2.1]; exact hzb) (by rw [r3, hch.2.2]) ho
  set c₂ := (ray z).map (InverseOn f (closure half)) with hc₂
  have hc₂O : ∀ p ∈ c₂.trace, f p ∈ far R := fun p hp => rf _ (by
    rw [← m2, trace_map_on cpt_half m1.1.2.2 hfine.cont]; exact ⟨p, hp, rfl⟩)
  -- the sums of the restarted word
  have hcr : crit k < 0 := by have := hk.2; unfold crit; linarith
  have hv0 : ∀ (s : Side) (r : ℝ), 0 < r → f (realPt (s.sign * r)) ∈ far R →
      crit k < v.cum s r ∧ (f (realPt (s.sign * r)) ∈ V ∨ -2 < v.cum s r) := fun s r hr hO => by
    have hx : s.sign * r ∈ s.ray := by show 0 < s.sign * (s.sign * r); rw [← mul_assoc, N7_3Fin.sign_sq, one_mul]; exact hr
    have hsub : f (realPt (s.sign * r)) ∈ closure half := hfine.maps (realPt_mem _)
    have hside := side_zero w a T s (s.sign * r) ha.reg hw.1 t1 t2 hx
    rw [abs_sgn s hr.le] at hside
    rcases hgeo.bd s _ hx with h5 | ⟨y, hy, h5⟩
    · have h6 : f (realPt (s.sign * r)) ∈ half := by
        by_contra h7
        exact disjoint_left.1 h4 h5 ⟨⟨hsub, h7⟩, far_circ hO⟩
      rw [hside h6]; exact ⟨hcr, .inr (by norm_num)⟩
    · by_cases h6 : realPt y ∈ b.trace
      · refine absurd ⟨⟨realPt_mem y, realPt_not_half y⟩, ?_⟩ (disjoint_left.1 h4 h6)
        rw [← h5]; exact far_circ hO
      · have h7 := (cum_zip ha.reg hw.1 t1 t2 hx h5 (by rw [t3]; exact h6)).2
        rw [abs_sgn s hr.le] at h7
        have h8 : R < |y| := by
          have hO' : a.zipChart T (realPt (s.sign * r)) ∈ far R := hO
          rw [h5] at hO'
          have h9 := pt_far.1 (show pt (y : ℂ) ∈ far R from hO')
          rwa [Complex.norm_real, Real.norm_eq_abs] at h9
        have h9 := hfar s |y| h8
        rw [show s.sign * |y| = y by rw [abs_side (le_of_lt hy), ← mul_assoc, N7_3Fin.sign_sq, one_mul]] at h9
        rw [show f (realPt (s.sign * r)) = realPt y from h5, show v.cum s r = w.cum s |y| from h7]
        exact h9
  have key := rest_far hk hrdy hfine.cont hch.2.2 m1 (far_open R) hc₂O hV hVp
    (by rw [hch.2.1]; exact fun h => disjoint_left.1 h3 (finish_mem b) h) hv0
  by_contra hcon
  refine key ?_
  filter_upwards [hz1, N3_2.ae_trace hk.1 hrdy.1, N7_4Fin.ae_line' hk hrdy] with Z z1 z2 z3 z4
  refine hcon ⟨(Z.through (closure half ∩ f ⁻¹' V)).map f, ?_, ?_, ?_, ?_⟩
  · rw [start_map_on ((thr_sub _ _).trans z2) hfine.cont, through_st, show Z.start = pt 0 from z3.zero, hch.2.1]
  · rw [trace_map_on cpt_half ((thr_sub _ _).trans z2) hfine.cont]
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨hfine.maps (z4.1 p hp).1, (z4.1 p hp).2⟩
  · rw [finish_map_on ((thr_sub _ _).trans z2) hfine.cont]; exact z4.2.2
  · rw [← through_pre hfine.cont hV z2, ← N63_6Fin.join_through_in ?_ hV h3]
    · exact z1
    · rw [start_map_on z2 hfine.cont, show Z.start = pt 0 from z3.zero, hch.2.1]

end IGBlueprint.Lib.N77_3Fin.Sup
