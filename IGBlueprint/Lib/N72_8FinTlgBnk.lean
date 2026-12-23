import IGBlueprint.Lib.N27_4FinNear
import IGBlueprint.Lib.N62_8FinDetMrk

/-!
# Node 72.8, `Tsn.LocalGo`: the bank beyond a landing

`bank_beyond`: at a landing on the side `s` the zipping chart takes the whole ray `s` to real points beyond the landing.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N72_8Fin.Tlg

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N27_4Fin
open QuantumZipper (Hbar fwdHull fwdMap fwdMapInv)

variable {s : Side} {a : Stage} {w : Word} {v : ℝ} {t : ℝ≥0}

theorem opp_opp (s : Side) : s.opp.opp = s := by cases s <;> rfl

theorem opp_sign (s : Side) : s.opp.sign = -s.sign := by cases s <;> simp [Side.opp, Side.sign]

theorem sign_sq (s : Side) : s.sign * s.sign = 1 := by cases s <;> simp [Side.sign]

theorem land_pos (h : Reg w a) (he : a.landingEnd w s v t) : 0 < t := pos_iff_ne_zero.2 fun h0 => by
  have hr := he.2.1.2.1
  rw [h0, h.gen.1.1] at hr
  cases s <;> simp [Side.ray] at hr

theorem bank_beyond (h : Reg w a) (hw : w.ordered) (he : a.landingEnd w s v t) {x : ℝ} (hx : 0 < x) :
    ∃ y : ℝ, s.sign * (a.η t).re < s.sign * y ∧ zipMap a t ((s.sign * x : ℝ) : ℂ) = (y : ℂ) := by
  have ht0 := land_pos h he
  have hrec : NewRecord a s.opp.opp t := by rw [opp_opp]; exact he.2.1
  have hL := landing_map (e := s.opp) h ht0 he.1.le hrec
  obtain ⟨-, -, p, hp, hp'⟩ := N62_8Fin.landing_facts hw h.gen h.fr.1 h.zero h.tr he
  have hg := h.geo ht0 he.1.le
  have hz : ∀ x : ℝ, a.zipChart t (realPt x) = pt (zipMap a t (x : ℂ)) := fun x => (pt_zip hg (real_mem_Hbar x)).symm
  have hsg : ∀ x : ℝ, -(s.opp.sign * x) = s.sign * x := fun x => by rw [opp_sign]; ring
  have hray : 0 < s.sign * (a.η t).re := he.2.1.2.1
  have htip : a.η t = (((a.η t).re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [he.2.1.1])
  set m := s.sign * (a.η t).re with hm
  have hy1 : |(a.η t).re| = m := by rw [← side_abs s, abs_of_pos hray]
  set f : ℝ → ℂ := fun x => zipMap a t ((s.sign * x : ℝ) : ℂ) with hf
  have hfc : Continuous f := by
    rw [← continuousOn_univ]
    exact hL.plate.cont.comp (by fun_prop) fun x _ => real_mem_Hbar _
  have f0 : f 0 = a.η t := by rw [hf]; simp only [mul_zero, Complex.ofReal_zero]; exact hL.zero
  -- the two cases
  have hcase : ∀ x > 0, f x ∈ a.η '' Icc 0 t ∨ ∃ y : ℝ, m < s.sign * y ∧ f x = (y : ℂ) := fun x hx => by
    by_cases h1 : f x ∈ a.η '' Icc 0 t
    · exact Or.inl h1
    · have h2 := hL.bank x hx
      rw [hsg] at h2
      obtain ⟨y, hy, h3⟩ := h2.resolve_left h1
      rw [hsg] at h3
      refine Or.inr ⟨s.sign * y, ?_, h3⟩
      rw [← mul_assoc, sign_sq, one_mul]
      refine lt_of_le_of_ne (hy1 ▸ hy) fun h4 => h1 ⟨t, ⟨bot_le, le_rfl⟩, ?_⟩
      show _ = zipMap a t _
      rw [h3, ← h4, hm, ← mul_assoc, sign_sq, one_mul]; exact htip
  -- a real point of the past which is not before the landing is the landing
  have hback : ∀ z ∈ a.η '' Icc 0 t, z.im = 0 → m ≤ s.sign * z.re → z = a.η t := by
    rintro _ ⟨τ, hτ, rfl⟩ h1 h2
    have h3 := hL.record τ hτ.2 (s.sign * (a.η τ).re) (hy1 ▸ h2) (by
      rw [hsg, ← mul_assoc, sign_sq, one_mul]; exact Complex.ext (by simp) (by simp [h1]))
    rw [h3]
  have hlive : ∀ x₁ x₂ : ℝ, ∀ y : ℝ, m < s.sign * y → f x₁ = (y : ℂ) → f x₂ = (y : ℂ) → x₁ = x₂ := fun x₁ x₂ y hy e1 e2 => by
    have h1 : ∀ x, f x = (y : ℂ) → fwdMap a.toDrive.realDriver t (y : ℂ) = ((s.sign * x : ℝ) : ℂ) := fun x hx =>
      N4_6ForwardValue.forward_eq_of_zip_live h.gen h.fr.1 h.zero ht0 he.1 (by rw [hz]; exact congrArg pt hx) (hp' y hy).2
    have h2 := Complex.ofReal_injective ((h1 _ e1).symm.trans (h1 _ e2))
    have h3 : s.sign ≠ 0 := by cases s <;> simp [Side.sign]
    exact mul_left_cancel₀ h3 h2
  suffices hne : f x ∉ a.η '' Icc 0 t from (hcase x hx).resolve_left hne
  intro hbad
  -- a point near the root which goes beyond the landing
  obtain ⟨q, hq0, hqx, y₀, hy₀, hfq⟩ : ∃ q > 0, q < x ∧ ∃ y : ℝ, m < s.sign * y ∧ f q = (y : ℂ) := by
    have hne : (𝓝[{y | s.sign * (a.η t).re < s.sign * y}] (a.η t).re).NeBot := by
      cases s
      · rw [show {y : ℝ | Side.left.sign * (a.η t).re < Side.left.sign * y} = Iio (a.η t).re by ext y; simp [Side.sign]]; infer_instance
      · rw [show {y : ℝ | Side.right.sign * (a.η t).re < Side.right.sign * y} = Ioi (a.η t).re by ext y; simp [Side.sign]]; infer_instance
    obtain ⟨y, hy1, hy2⟩ := ((hp.eventually (Ioo_mem_nhds (neg_lt_zero.2 hx) hx)).and self_mem_nhdsWithin).exists
    have h1 := (hp' y hy2).1
    have h2 : f (s.sign * p y) = (y : ℂ) := by
      show zipMap a t _ = _
      rw [← mul_assoc, sign_sq, one_mul]
      exact OnePoint.coe_injective ((hz (p y)).symm.trans h1)
    have h3 : 0 < s.sign * p y := by
      by_contra hn
      rcases (not_lt.1 hn).lt_or_eq with h4 | h4
      · have h5 := hL.base (-(s.sign * p y)) (by linarith)
        have h6 : s.opp.sign * -(s.sign * p y) = s.sign * (s.sign * p y) := by rw [opp_sign]; ring
        rw [h6] at h5
        rw [show zipMap a t ((s.sign * (s.sign * p y) : ℝ) : ℂ) = (y : ℂ) from h2] at h5
        rcases h5 with h5 | ⟨y', hy', h5⟩
        · have h7 := hback _ h5 (by simp) (by simpa using hy2.le)
          have h8 : y = (a.η t).re := by rw [← h7]; simp
          exact absurd hy2 (by show ¬ _ < _; rw [h8]; exact lt_irrefl _)
        · have h7 := Complex.ofReal_injective h5
          have h8 : s.sign * (a.η t).re < s.sign * y := hy2
          rw [h7, opp_sign] at h8
          have h9 : s.sign * (-s.sign * y') = -y' := by rw [neg_mul, mul_neg, ← mul_assoc, sign_sq, one_mul]
          rw [h9] at h8; linarith
      · rw [h4, f0] at h2
        have h8 : s.sign * (a.η t).re < s.sign * y := hy2
        rw [h2] at h8; simp at h8
    refine ⟨_, h3, ?_, y, hy2, h2⟩
    have h4 : |s.sign * p y| = |p y| := by cases s <;> simp [Side.sign]
    calc s.sign * p y ≤ |s.sign * p y| := le_abs_self _
      _ = |p y| := h4
      _ < x := abs_lt.2 hy1
  have hK : IsClosed (f ⁻¹' (a.η '' Icc 0 t)) := (isCompact_Icc.image h.cont).isClosed.preimage hfc
  have hnq : f q ∉ a.η '' Icc 0 t := fun h1 => by
    have h2 := hback _ h1 (by simp [hfq]) (by rw [hfq]; simpa using hy₀.le)
    rw [hfq] at h2
    have : y₀ = (a.η t).re := by rw [← h2]; simp
    rw [this] at hy₀; exact lt_irrefl _ hy₀
  -- the ends of the interval around `q`
  obtain ⟨b, hqb, hb, hb'⟩ : ∃ b > q, f b ∈ a.η '' Icc 0 t ∧ ∀ u ∈ Ico q b, f u ∉ a.η '' Icc 0 t := by
    set S := Icc q x ∩ f ⁻¹' (a.η '' Icc 0 t)
    have hS : IsClosed S := isClosed_Icc.inter hK
    have hSn : S.Nonempty := ⟨x, ⟨hqx.le, le_rfl⟩, hbad⟩
    have hSb : BddBelow S := ⟨q, fun u hu => hu.1.1⟩
    have h1 := hS.csInf_mem hSn hSb
    refine ⟨sInf S, lt_of_le_of_ne h1.1.1 fun h2 => hnq (by rw [h2]; exact h1.2), h1.2, fun u hu h2 => ?_⟩
    exact absurd (csInf_le hSb ⟨⟨hu.1, hu.2.le.trans h1.1.2⟩, h2⟩) (not_le.2 hu.2)
  obtain ⟨c, hcq, hc0, hc, hc'⟩ : ∃ c < q, 0 ≤ c ∧ f c ∈ a.η '' Icc 0 t ∧ ∀ u ∈ Ioc c q, f u ∉ a.η '' Icc 0 t := by
    set S := Icc 0 q ∩ f ⁻¹' (a.η '' Icc 0 t)
    have hS : IsClosed S := isClosed_Icc.inter hK
    have hSn : S.Nonempty := ⟨0, ⟨le_rfl, hq0.le⟩, mem_preimage.2 (by rw [f0]; exact ⟨t, ⟨bot_le, le_rfl⟩, rfl⟩)⟩
    have hSb : BddAbove S := ⟨q, fun u hu => hu.1.2⟩
    have h1 := hS.csSup_mem hSn hSb
    refine ⟨sSup S, lt_of_le_of_ne h1.1.2 fun h2 => hnq (by rw [← h2]; exact h1.2), h1.1.1, h1.2, fun u hu h2 => ?_⟩
    exact absurd (le_csSup hSb ⟨⟨h1.1.1.trans hu.1.le, hu.2⟩, h2⟩) (not_le.2 hu.1)
  have hreal : ∀ u ∈ Ioo c b, (f u).im = 0 ∧ m ≤ s.sign * (f u).re := fun u hu => by
    have h1 : f u ∉ a.η '' Icc 0 t := by
      rcases le_total u q with h2 | h2
      · exact hc' u ⟨hu.1, h2⟩
      · exact hb' u ⟨h2, hu.2⟩
    obtain ⟨y, hy, h3⟩ := (hcase u (hc0.trans_lt hu.1)).resolve_left h1
    rw [h3]; exact ⟨by simp, by simpa using hy.le⟩
  have hcl : ∀ u ∈ Icc c b, (f u).im = 0 ∧ m ≤ s.sign * (f u).re := by
    have h1 : IsClosed {u | (f u).im = 0 ∧ m ≤ s.sign * (f u).re} :=
      (isClosed_eq (Complex.continuous_im.comp hfc) continuous_const).inter
        (isClosed_le continuous_const (continuous_const.mul (Complex.continuous_re.comp hfc)))
    have h2 := closure_minimal (show Ioo c b ⊆ _ from hreal) h1
    rwa [closure_Ioo (hcq.trans hqb).ne] at h2
  have ec : f c = a.η t := hback _ hc (hcl c ⟨le_rfl, (hcq.trans hqb).le⟩).1 (hcl c ⟨le_rfl, (hcq.trans hqb).le⟩).2
  have eb : f b = a.η t := hback _ hb (hcl b ⟨(hcq.trans hqb).le, le_rfl⟩).1 (hcl b ⟨(hcq.trans hqb).le, le_rfl⟩).2
  have hgc : Continuous fun u => s.sign * (f u).re := continuous_const.mul (Complex.continuous_re.comp hfc)
  have hgq : s.sign * (f q).re = s.sign * y₀ := by rw [hfq]; simp
  obtain ⟨l, hl1, hl2⟩ := exists_between hy₀
  obtain ⟨u₁, hu₁, g1⟩ := intermediate_value_Icc hcq.le hgc.continuousOn (show l ∈ Icc _ _ from ⟨by rw [ec]; exact hl1.le, by rw [hgq]; exact hl2.le⟩)
  obtain ⟨u₂, hu₂, g2⟩ := intermediate_value_Icc' hqb.le hgc.continuousOn (show l ∈ Icc _ _ from ⟨by rw [eb]; exact hl1.le, by rw [hgq]; exact hl2.le⟩)
  have key : ∀ u ∈ Icc c b, s.sign * (f u).re = l → f u = ((s.sign * l : ℝ) : ℂ) := fun u hu h1 =>
    Complex.ext (by rw [← h1, ← mul_assoc, sign_sq, one_mul]; simp) (by rw [(hcl u hu).1]; simp)
  have h3 := hlive u₁ u₂ (s.sign * l) (by rw [← mul_assoc, sign_sq, one_mul]; exact hl1) (key _ ⟨hu₁.1, hu₁.2.trans hqb.le⟩ g1)
    (key _ ⟨hcq.le.trans hu₂.1, hu₂.2⟩ g2)
  have h4 : u₁ = q := le_antisymm hu₁.2 (h3 ▸ hu₂.1)
  rw [h4] at g1
  have g1' : s.sign * (f q).re = l := g1
  rw [hgq] at g1'; exact hl2.ne' g1'

end IGBlueprint.Lib.N72_8Fin.Tlg
