import IGBlueprint.Lib.N79_1RulLauOne
import IGBlueprint.Lib.N79_1RulRpkCrv
import IGBlueprint.Lib.N79_1CloEdg

/-!
# `LaunchStep`: the held line runs along lines of the edge

`ae_hug`: almost surely each line of the edge is a simple curve of the closed strip in a small box. `run_of`: a common piece gives a clock. `pick`: near a
contact, and at the start, the line runs along a line of the edge.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N79_1Rul.Lau

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Rul IGBlueprint.Lib.N79_1Rul.Law IGBlueprint.Lib.N79_1Rul.Rai
open IGBlueprint.Lib.N79_1Clo (InHalf lineIn ae_lineIn edge_transfer edgeLine_rot rot_run rot_end half_mem half_ne locSimple_of_simple)

attribute [-instance] curveTopology

variable {p : PairParameters} {I : AnnularCut} {A L : Curve} {s : Bool}

/-- **The lines of the edge.** -/
theorem ae_hug (hp : p.good) (hI : I.marked) {D : Seat} (hD : D.ok p I s) :
    ∀ᵐ h ∂I.gaussian p, Hug I (D.line p I s h) D.c D.ε ∧ (D.line p I s h).run 0 = pt ((D.y I s : ℂ) * Complex.I) := by
  obtain ⟨h0, h1, h2, h3⟩ := hD
  filter_upwards [edge_transfer (P := fun f => InHalf D.c D.ε (D.y I s) (lineIn p I s D.c D.ε (D.y I s) f)) hI h0 h1 (ae_lineIn hp h2 h3)] with h hL
  have e : D.line p I s h = (lineIn p I s D.c D.ε (D.y I s) (I.edgeField p h D.c D.ε)).map N79_1Edge.rot := edgeLine_rot hL
  have hr := rot_run hL.simple
  rw [e]
  refine ⟨⟨hr.1, h1.trans_le (min_le_left _ _), fun t ht => ?_⟩, by rw [hr.2, hL.start, rot_end]⟩
  have hx : ((lineIn p I s D.c D.ε (D.y I s) (I.edgeField p h D.c D.ε)).map N79_1Edge.rot).run t ∈
      ((lineIn p I s D.c D.ε (D.y I s) (I.edgeField p h D.c D.ε)).map N79_1Edge.rot).trace := ⟨t, ht, rfl⟩
  rw [N30_2Trace.trace_map _ N79_1Edge.continuous_rot] at hx
  obtain ⟨x, hx, ex⟩ := hx
  obtain ⟨z, rfl, hz⟩ := half_mem (hL.half hx) (half_ne (hL.near hx))
  obtain ⟨z', hz', e'⟩ := hL.near hx
  obtain rfl := OnePoint.coe_injective e'
  rw [mem_closedBall_iff_norm, sub_neg_eq_add] at hz'
  have a1 := abs_le.1 ((Complex.abs_re_le_norm _).trans hz')
  have a2 := abs_le.1 ((Complex.abs_im_le_norm _).trans hz')
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, add_zero] at a1 a2
  have hm : 2 * D.ε < I.modulus := h1.trans_le (min_le_right _ _)
  refine ⟨-Complex.I * z', by rw [← ex, N79_1Edge.rot_pt], ?_, ?_, ?_⟩
  · simpa using hz
  · simp; linarith
  · rw [abs_le]; simp; constructor <;> linarith

/-- **A common piece gives a clock.** -/
theorem run_of (hA : A.Simple) (hL : L.Simple) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (h : (A.part a b).subarc L) :
    ∃ (p' q' : ℝ) (τ : ℝ → ℝ), Run A L a b p' q' τ ∧ A.run a = L.run p' ∧ p' ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨p₁, hp, q₁, hq, e⟩ := h
  have hpq : p₁ < q₁ := by
    refine lt_of_le_of_ne hq.1 fun h1 => ?_
    have h2 : A.run a ∈ (A.part a b).trace := by rw [N15_1.trace_part A ha hab.le hb]; exact ⟨a, ⟨le_rfl, hab.le⟩, rfl⟩
    have h3 : A.run b ∈ (A.part a b).trace := by rw [N15_1.trace_part A ha hab.le hb]; exact ⟨b, ⟨hab.le, le_rfl⟩, rfl⟩
    rw [← e, N15_1.trace_part L hp.1 hq.1 hq.2, ← h1, Icc_self, image_singleton] at h2 h3
    exact hab.ne (hA ⟨ha, hab.le.trans hb⟩ ⟨ha.trans hab.le, hb⟩ (h2.trans h3.symm))
  obtain ⟨hinj, τ, t1, t2, t3, t4⟩ := Rpk.exists_time hA (locSimple_of_simple hL) ha hab hb hp.1 hpq hq.2 e
  have ma : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have mb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have hsurj : ∀ r ∈ Icc p₁ q₁, ∃ s ∈ Icc a b, τ s = r := fun r hr => by
    have h1 : L.run r ∈ (L.part p₁ q₁).trace := by rw [N15_1.trace_part L hp.1 hq.1 hq.2]; exact ⟨r, hr, rfl⟩
    rw [e, N15_1.trace_part A ha hab.le hb] at h1
    obtain ⟨s, hs, e1⟩ := h1
    exact ⟨s, hs, hinj (t3 hs) hr ((t4 s hs).symm.trans e1)⟩
  have ea : τ a = p₁ := by
    obtain ⟨s, hs, e1⟩ := hsurj p₁ ⟨le_rfl, hpq.le⟩
    exact le_antisymm (e1 ▸ t1.monotoneOn ma hs hs.1) (t3 ma).1
  have eb : τ b = q₁ := by
    obtain ⟨s, hs, e1⟩ := hsurj q₁ ⟨hpq.le, le_rfl⟩
    exact le_antisymm (t3 mb).2 (e1 ▸ t1.monotoneOn hs mb hs.2)
  refine ⟨p₁, q₁, τ, ⟨ha, hab, hb, hp.1, hq.2, t1.mono Ioo_subset_Icc_self, t2, fun s hs => ?_, fun s hs => t4 s (Ioo_subset_Icc_self hs),
    fun r hr => ?_⟩, by rw [t4 a ma, ea], hp⟩
  · have ms := Ioo_subset_Icc_self hs
    exact ⟨ea ▸ t1 ma ms hs.1, eb ▸ t1 ms mb hs.2⟩
  · obtain ⟨s, hs, rfl⟩ := hsurj r (Ioo_subset_Icc_self hr)
    exact ⟨s, ⟨(t1.lt_iff_lt ma hs).1 (ea ▸ hr.1), (t1.lt_iff_lt hs mb).1 (eb ▸ hr.2)⟩, rfl⟩

/-- **The choice of the line of the edge.** -/
theorem pick {h : Fld I.window} (hG : I.graphAt p h s A)
    (hL : ∀ D : Seat, D.ok p I s → Hug I (D.line p I s h) D.c D.ε ∧ (D.line p I s h).run 0 = pt ((D.y I s : ℂ) * Complex.I))
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (hb : A.run t ∈ I.base) : ∃ D : Seat, D.ok p I s ∧ ∃ (u v a b : ℝ) (τ : ℝ → ℝ),
      Run A (D.line p I s h) u v a b τ ∧ t < v ∧ (0 < t → u < t) ∧ (t = 0 → u = 0 ∧ a = 0) := by
  obtain ⟨hA, h0, -, -, -, -, hE⟩ := hG
  obtain ⟨c, ε, y, a, b, k1, k2, k3, k4, k5, k6, k7, k8⟩ := hE t ht hb
  have hε : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast k1
  rcases k4 with ⟨rfl, rfl, rfl⟩ | ⟨g1, g2, x, rfl⟩
  · have ok : Seat.ok p I s (c, ε, none) := ⟨hε, k2, k3, k5⟩
    obtain ⟨m1, m2⟩ := hL _ ok
    obtain ⟨p', q', τ, r1, r2, r3⟩ := run_of hA m1.simple le_rfl k6 k7.le k8
    have e : p' = 0 := m1.simple r3 ⟨le_rfl, zero_le_one⟩ (by
      show (Seat.line p I s (c, ε, none) h).run p' = _
      rw [← r2, m2]; exact h0)
    exact ⟨_, ok, 0, b, p', q', τ, r1, k6, fun h => absurd h (lt_irrefl _), fun _ => ⟨rfl, e⟩⟩
  · have ok : Seat.ok p I s (c, ε, some x) := ⟨hε, k2, k3, k5⟩
    obtain ⟨m1, m2⟩ := hL _ ok
    obtain ⟨p', q', τ, r1, -, -⟩ := run_of hA m1.simple g1.le (g2.trans k6) k7.le k8
    exact ⟨_, ok, a, b, p', q', τ, r1, k6, fun _ => g2, fun h => absurd (g1.trans g2) (by rw [h]; exact lt_irrefl _)⟩

end IGBlueprint.Lib.N79_1Rul.Lau
