import IGBlueprint.Lib.N79_1CovPai
import IGBlueprint.Lib.N79_1CovPts
import IGBlueprint.Lib.N5_2ReversePocket

/-!
# A second line near a contact: the pocket before the contact

`first_pocket`: a line with completion data which meets a ray at `z` at the time `u`, and misses a point `q` of the ray before `z`: the first contact beyond `q` ends a
pocket, not after `u`, and lies between `q` and `z`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N79_1Cov

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N62_6Fin IGBlueprint.Lib.N62_6Fin.Qk IGBlueprint.Lib.N5_2Fin

variable {c : Curve} {s : Side} {z q u δ : ℝ}

/-- The points of a ray from `g` on, and the pole. -/
def Beyond (s : Side) (g : ℝ) : Set Sph := {pole} ∪ pt '' {ζ : ℂ | ζ.im = 0 ∧ g ≤ s.sign * ζ.re}

theorem isClosed_beyond (s : Side) (g : ℝ) : IsClosed (Beyond s g) := by
  rw [← isOpen_compl_iff]
  refine (OnePoint.isOpen_iff_of_notMem (not_not.2 (Or.inl rfl))).2 ?_
  have e : ((↑) : ℂ → Sph) ⁻¹' (Beyond s g)ᶜ = {ζ : ℂ | ζ.im = 0 ∧ g ≤ s.sign * ζ.re}ᶜ := by
    ext ζ
    refine not_congr ⟨?_, fun h => Or.inr ⟨ζ, h, rfl⟩⟩
    rintro (h | ⟨w, hw, h⟩)
    · exact absurd h (OnePoint.coe_ne_infty ζ)
    · exact OnePoint.coe_injective h ▸ hw
  rw [e]
  exact ((isClosed_eq Complex.continuous_im continuous_const).inter (isClosed_le continuous_const (continuous_const.mul Complex.continuous_re))).isOpen_compl

theorem mem_beyond {g a : ℝ} : realPt a ∈ Beyond s g ↔ g ≤ s.sign * a := by
  constructor
  · rintro (h | ⟨w, hw, h⟩)
    · exact absurd h (OnePoint.coe_ne_infty _)
    · have := OnePoint.coe_injective h
      rw [this] at hw
      simpa using hw.2
  · exact fun h => Or.inr ⟨(a:ℂ), ⟨by simp, by simpa using h⟩, rfl⟩

theorem sign_abs {a : ℝ} (h : a ∈ s.ray) : s.sign * a = |a| := by
  cases s
  · have : a < 0 := by simpa [Side.ray, Side.sign] using h
    rw [abs_of_neg this]; simp [Side.sign]
  · have : 0 < a := by simpa [Side.ray, Side.sign] using h
    rw [abs_of_pos this]; simp [Side.sign]

theorem dist_ray {a b : ℝ} (ha : a ∈ s.ray) (hb : b ∈ s.ray) : |a - b| = |(|a| - |b|)| := by
  rw [← sign_abs ha, ← sign_abs hb, ← mul_sub, abs_mul]
  cases s <;> simp [Side.sign]

theorem first_pocket (hcd : N5_2.CompletionData c) (h0 : c.run 0 = pt 0) (hpole : ∀ u ∈ Ico (0:ℝ) 1, c.run u ≠ pole)
    (hz : z ∈ s.ray) (hu : u ∈ Ioo (0:ℝ) 1) (huz : c.run u = realPt z) (hq : q ∈ s.ray) (hqz : |q| < |z|) (hqδ : |q - z| < δ) (hqc : realPt q ∉ c.trace) :
    ∃ g : ℚ, ∃ p : Pocket, p.ofChord c ∧ p.side = s ∧ p.last ≤ u ∧ (∀ r ∈ Ico 0 p.last, c.run r ∉ Beyond s g) ∧ c.run p.last ∈ Beyond s g ∧
      ∃ a ∈ s.ray, p.exit = realPt a ∧ c.run p.last = realPt a ∧ |a - z| < δ := by
  have hcont : Continuous c.run := N17_2Window.continuous_run c
  have hrc : Continuous realPt := OnePoint.continuous_coe.comp Complex.continuous_ofReal
  have htc : IsClosed c.trace := (isCompact_Icc.image hcont).isClosed
  -- a rational bound just beyond `q`
  obtain ⟨η, hη, hηq⟩ := Metric.isOpen_iff.1 (htc.isOpen_compl.preimage hrc) q hqc
  obtain ⟨g, hg1, hg2⟩ := exists_rat_btwn (show |q| < min |z| (|q| + η) from lt_min hqz (by linarith))
  have hgz := (hg2.trans_le (min_le_left _ _)).le
  have hgη := hg2.trans_le (min_le_right _ _)
  have hg0 : (0:ℝ) < g := (abs_nonneg _).trans_lt hg1
  have hKc := (isClosed_beyond s g).preimage hcont
  -- the first contact beyond
  obtain ⟨t, ⟨ht1, ht2⟩, htm⟩ := (isCompact_Icc.inter_right hKc : IsCompact (Icc 0 u ∩ _)).exists_isLeast
    ⟨u, ⟨hu.1.le, le_rfl⟩, by show c.run u ∈ Beyond s g; rw [huz, mem_beyond, sign_abs hz]; exact hgz⟩
  have hbef : ∀ r ∈ Ico 0 t, c.run r ∉ Beyond s g := fun r hr h => absurd (htm ⟨⟨hr.1, hr.2.le.trans ht1.2⟩, h⟩) (not_le.2 hr.2)
  have ht3 : c.run t ∈ Beyond s g := ht2
  have ht0 : 0 < t := by
    refine lt_of_le_of_ne ht1.1 fun h => ?_
    rw [← h, h0] at ht3
    have h1 : realPt 0 ∈ Beyond s g := by simpa [realPt] using ht3
    rw [mem_beyond, mul_zero] at h1
    exact absurd h1 (not_le.2 hg0)
  have htI : t ∈ Ioo (0:ℝ) 1 := ⟨ht0, ht1.2.trans_lt hu.2⟩
  obtain ⟨a, ha⟩ : ∃ a : ℝ, c.run t = realPt a := by
    rcases ht3 with h | ⟨w, hw, h⟩
    · exact absurd h (hpole t (Ioo_subset_Ico_self htI))
    · exact ⟨w.re, by rw [← h]; exact congrArg pt (Complex.ext rfl (by simpa using hw.1))⟩
  have hga : (g:ℝ) ≤ s.sign * a := by rw [ha, mem_beyond] at ht3; exact ht3
  have har : a ∈ s.ray := by show 0 < s.sign * a; exact hg0.trans_le hga
  have hga' : (g:ℝ) ≤ |a| := sign_abs har ▸ hga
  obtain ⟨p, hp, hps, hqb, hpl, hpe⟩ := N5_2.reverse_pocket hcd hq har (hg1.trans_le hga') hqc htI ha (by
    intro r hr a' ha' hra
    have h1 := hbef r hr
    rw [hra, mem_beyond, sign_abs ha', not_le] at h1
    by_contra h2
    have h3 : a' ∈ ball q η := by
      rw [mem_ball, Real.dist_eq, dist_ray ha' hq, abs_of_nonneg (by linarith [not_lt.1 h2])]; linarith
    exact hηq h3 ⟨r, ⟨hr.1, hr.2.le.trans htI.2.le⟩, hra⟩)
  refine ⟨g, p, hp, hps, hpl.trans_le ht1.2, by rw [hpl]; exact hbef, by rw [hpl]; exact ht3, a, har, hpe, by rw [hpl]; exact ha, ?_⟩
  -- the contact is not beyond `z`
  have haz : |a| ≤ |z| := by
    by_contra hn
    rw [not_le] at hn
    obtain ⟨M, hM, hMa⟩ := atReal_exit hp hpe (sub_pos.2 hn)
    have hw : p.side.sign * (M + 1) ∈ p.side.ray := sign_mem p.side (by linarith)
    have h1 := hMa _ hw (by
      rw [abs_mul, abs_of_pos (by linarith : (0:ℝ) < M + 1)]
      cases p.side <;> simp [Side.sign])
    have hb := base_atReal hp hw
    set w := p.atReal (p.side.sign * (M + 1)) with hwd
    have hwr : w ∈ s.ray := by
      obtain ⟨w', hw', he⟩ := hp.2.2.2.2.2.1 hb
      have : w' = w := Complex.ofReal_injective (OnePoint.coe_injective he)
      rw [← hps, ← this]; exact hw'
    have hzw : |z| < |w| := by
      rw [dist_ray hwr har] at h1
      have := (abs_lt.1 h1).1; linarith
    have hfr := base_free hp hqb hb
    refine disjoint_left.1 hfr ⟨u, Ioo_subset_Icc_self hu, huz⟩ ⟨z, ?_, rfl⟩
    rw [mem_uIcc]
    have e1 := sign_abs hq; have e2 := sign_abs hz; have e3 := sign_abs hwr
    cases s <;> simp only [Side.sign] at e1 e2 e3
    · right; constructor <;> linarith
    · left; constructor <;> linarith
  rw [dist_ray har hz] at *
  rw [dist_ray hq hz] at hqδ
  rw [abs_of_nonpos (by linarith)]
  rw [abs_of_neg (by linarith)] at hqδ
  linarith

end IGBlueprint.Lib.N79_1Cov
