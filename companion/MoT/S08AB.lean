import MoT.S08AA
import MoT.S08ADef

/-!
# Piece 8a, part B: excursions in capacity time and excursions of the curve

The library treats the excursions `Exc c u v x y` of a curve in its own clock. `exists_clock` compares the clocks;
`exc_of_gap`, `loop_eq` and `gap_of_exc` translate.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal unitInterval

namespace MoT.S08A

open Anc8 N4_5B
open InteractingSLE.Foundations.ThetaCurve (arc arcInt)

variable {a : Stage}

/-- The clock of the path as a function of capacity time. -/
structure Clock (a : Stage) (τ : ℝ≥0 → ℝ) : Prop where
  mono : StrictMono τ
  mem : ∀ t, τ t ∈ Ico (0 : ℝ) 1
  onto : ∀ s ∈ Ico (0 : ℝ) 1, ∃ t, τ t = s
  run : ∀ t, a.path.run (τ t) = pt (a.η t)

theorem Chord.exists_clock (h : Chord a) : ∃ τ, Clock a τ := by
  have hg := h.shore.gen
  have hl := h.shore.top
  set p := N1_1.rawOf (N4_3Start.fromTime_continuousOn hg) with hpdef
  have hpath : a.path = Curve.ofRaw p := N1_1.ofFun_eq_rawOf _
  have hp : ∀ t : I, p t = a.fromTime t := fun t => rfl
  have hinj : Function.Injective p := by
    intro s t he
    rw [hp, hp] at he
    rcases lt_trichotomy (s : ℝ) t with h1 | h1 | h1
    · exact absurd he (N4_5I.fromTime_ne h.shore.simple hl s.2.1 h1 t.2.2)
    · exact Subtype.ext h1
    · exact absurd he.symm (N4_5I.fromTime_ne h.shore.simple hl t.2.1 h1 s.2.2)
  have hL := clock_pos hinj
  have hm : ∀ t : ℝ≥0, (t : ℝ) / (1 + t) ∈ I := fun t =>
    ⟨by positivity, (div_le_one (by positivity)).2 (by linarith [t.coe_nonneg])⟩
  have h1 : ∀ t : ℝ≥0, (t : ℝ) / (1 + t) < 1 := fun t => (div_lt_one (by positivity)).2 (by linarith)
  refine ⟨fun t => N4_3Rep.Phi p ⟨_, hm t⟩, fun s t hst => ?_, fun t => ?_, fun s hs => ?_, fun t => ?_⟩
  · have hlt : (s : ℝ) / (1 + s) < t / (1 + t) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith [NNReal.coe_lt_coe.2 hst]
    refine lt_of_le_of_ne (N4_3Rep.Phi_mono p (Subtype.mk_le_mk.2 hlt.le)) fun e => ?_
    exact hlt.ne (congrArg Subtype.val (Phi_inj hinj (Subtype.ext e)))
  · exact ⟨(N4_3Rep.Phi p _).2.1, lt_of_le_of_ne (N4_3Rep.Phi p _).2.2 (Phi_ne_one hinj (h1 t).ne)⟩
  · obtain ⟨u, hu⟩ := N4_3Rep.Phi_surj p hL ⟨s, hs.1, hs.2.le⟩
    have hu1 : (u : ℝ) < 1 := lt_of_le_of_ne u.2.2 fun e => by
      rw [show u = 1 from Subtype.ext e, N4_3Rep.Phi_one p hL] at hu
      exact hs.2.ne (congrArg Subtype.val hu).symm
    have h2 : (0 : ℝ) < 1 - u := by linarith
    refine ⟨⟨u / (1 - u), div_nonneg u.2.1 h2.le⟩, ?_⟩
    rw [← show (N4_3Rep.Phi p u : ℝ) = s from congrArg Subtype.val hu]
    congr 2
    refine Subtype.ext ?_
    show (u : ℝ) / (1 - u) / (1 + u / (1 - u)) = u
    field_simp
    ring
  · show a.path.run (N4_3Rep.Phi p ⟨_, hm t⟩) = _
    rw [hpath, run_Phi hinj, hp, N4_5I.fromTime_lt hl (h1 t)]
    congr 2
    rw [show (t : ℝ) / (1 + t) / (1 - t / (1 + t)) = t by field_simp; ring, Real.toNNReal_coe]

variable {τ : ℝ≥0 → ℝ}

theorem Clock.mem_trace (hτ : Clock a τ) (h : Chord a) {z : ℂ} : z ∈ a.path.finiteTrace ↔ ∃ t, a.η t = z := by
  constructor
  · rintro ⟨s, hs, he⟩
    have hs1 : s < 1 := lt_of_le_of_ne hs.2 fun e => by
      rw [e, h.shore.good.2.2.1] at he
      exact OnePoint.infty_ne_coe _ he
    obtain ⟨t, rfl⟩ := hτ.onto s ⟨hs.1, hs1⟩
    exact ⟨t, OnePoint.coe_injective ((hτ.run t).symm.trans he)⟩
  · rintro ⟨t, rfl⟩
    exact ⟨τ t, ⟨(hτ.mem t).1, (hτ.mem t).2.le⟩, hτ.run t⟩

theorem mem_zeros (h : Chord a) {t : ℝ≥0} : t ∈ zeros a ↔ (a.η t).im = 0 := by
  rw [h.zeros_eq]; rfl

section Gap

variable {T : ℝ≥0} (g : ArcGap a T)

theorem gap_im₀ (h : Chord a) : (a.η g.1.1).im = 0 := (mem_zeros h).1 g.2.1.left
theorem gap_im₁ (h : Chord a) : (a.η g.1.2).im = 0 := (mem_zeros h).1 g.2.1.right
theorem gap_lt (h : Chord a) : g.p < g.q := h.re_lt g.2.1.lt (gap_im₀ g h) (gap_im₁ g h)

/-- The chord does not visit the open interval under an excursion. -/
theorem gap_free (h : Chord a) {x : ℝ} (hx : x ∈ Ioo g.p g.q) (t : ℝ≥0) : a.η t ≠ x := by
  intro e
  have hi : (a.η t).im = 0 := by rw [e]; simp
  have hr : (a.η t).re = x := by rw [e]; simp
  refine g.2.1.empty t ⟨?_, ?_⟩ ((mem_zeros h).2 hi)
  · by_contra! hle
    rcases hle.lt_or_eq with h1 | h1
    · have := h.re_lt h1 hi (gap_im₀ g h); rw [hr] at this; exact lt_asymm this hx.1
    · rw [h1] at hr; exact hx.1.ne hr
  · by_contra! hle
    rcases hle.lt_or_eq with h1 | h1
    · have := h.re_lt h1 (gap_im₁ g h) hi; rw [hr] at this; exact lt_asymm this hx.2
    · rw [← h1] at hr; exact hx.2.ne hr.symm

theorem exc_of_gap (hτ : Clock a τ) (h : Chord a) : Exc a.path (τ g.1.1) (τ g.1.2) g.p g.q where
  simple := h.shore.good.1
  one := h.shore.good.2.2.1
  zero := h.shore.good.2.1
  inside := h.shore.good.2.2.2.1
  u0 := (hτ.mem _).1
  uv := hτ.mono g.2.1.lt
  v1 := (hτ.mem _).2
  ru := by rw [hτ.run, real_eq (gap_im₀ g h)]; rfl
  rv := by rw [hτ.run, real_eq (gap_im₁ g h)]; rfl
  ab := (gap_lt g h).ne
  gap s hs hm := by
    obtain ⟨t, ht⟩ := (hτ.mem_trace h).1 hm
    have := gap_lt g h
    exact gap_free g h (x := g.p + (g.q - g.p) * s) ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩ t ht

theorem image_aff {E : Type*} (f : ℝ → E) {u v : ℝ} (huv : u < v) :
    (fun s => f (u + (v - u) * s)) '' Icc 0 1 = f '' Icc u v := by
  have h0 : 0 < v - u := sub_pos.2 huv
  ext z
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨_, ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    refine ⟨(r - u) / (v - u), ⟨div_nonneg (by linarith [hr.1]) h0.le, (div_le_one h0).2 (by linarith [hr.2])⟩, ?_⟩
    show f (u + (v - u) * ((r - u) / (v - u))) = f r
    rw [mul_div_cancel₀ _ h0.ne']; congr 1; ring

theorem loop_eq (hτ : Clock a τ) (h : Chord a) : J a.path (τ g.1.1) (τ g.1.2) g.p g.q = g.loop := by
  refine congrArg₂ (· ∪ ·) ?_ ?_
  · refine (image_aff (N4_5B.g a.path) (hτ.mono g.2.1.lt)).trans ?_
    have hg : ∀ t, N4_5B.g a.path (τ t) = a.η t := fun t => by unfold N4_5B.g; rw [hτ.run]; rfl
    ext z
    constructor
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨t, rfl⟩ := hτ.onto s ⟨(hτ.mem _).1.trans hs.1, hs.2.trans_lt (hτ.mem _).2⟩
      exact ⟨t, ⟨hτ.mono.le_iff_le.1 hs.1, hτ.mono.le_iff_le.1 hs.2⟩, (hg t).symm⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨τ t, ⟨hτ.mono.monotone ht.1, hτ.mono.monotone ht.2⟩, hg t⟩
  · exact image_aff (fun x : ℝ => (x : ℂ)) (gap_lt g h)

end Gap

/-- An excursion of the curve is a gap of the contact times. -/
theorem gap_of_exc (hτ : Clock a τ) (h : Chord a) {u v x y : ℝ} (e : Exc a.path u v x y) (hxy : x < y) :
    ∃ v₀ v₁, Lev.IsGap (zeros a) v₀ v₁ ∧ τ v₀ = u ∧ τ v₁ = v ∧ (a.η v₀).re = x ∧ (a.η v₁).re = y := by
  obtain ⟨v₀, h0⟩ := hτ.onto u ⟨e.u0, e.uv.trans e.v1⟩
  obtain ⟨v₁, h1⟩ := hτ.onto v ⟨e.u0.trans e.uv.le, e.v1⟩
  have e0 : a.η v₀ = x := OnePoint.coe_injective ((hτ.run v₀).symm.trans (h0 ▸ e.ru))
  have e1 : a.η v₁ = y := OnePoint.coe_injective ((hτ.run v₁).symm.trans (h1 ▸ e.rv))
  have i0 : (a.η v₀).im = 0 := by rw [e0]; simp
  have i1 : (a.η v₁).im = 0 := by rw [e1]; simp
  refine ⟨v₀, v₁, ⟨hτ.mono.lt_iff_lt.1 (by rw [h0, h1]; exact e.uv), (mem_zeros h).2 i0, (mem_zeros h).2 i1, fun t ht hz => ?_⟩,
    h0, h1, by rw [e0]; simp, by rw [e1]; simp⟩
  have hi := (mem_zeros h).1 hz
  have l0 := h.re_lt ht.1 i0 hi
  have l1 := h.re_lt ht.2 hi i1
  rw [e0, Complex.ofReal_re] at l0
  rw [e1, Complex.ofReal_re] at l1
  have hd : 0 < y - x := sub_pos.2 hxy
  refine e.gap (((a.η t).re - x) / (y - x)) ⟨div_pos (by linarith) hd, (div_lt_one hd).2 (by linarith)⟩ ?_
  rw [mul_div_cancel₀ _ hd.ne', add_sub_cancel]
  exact (hτ.mem_trace h).2 ⟨t, real_eq hi⟩

end MoT.S08A
