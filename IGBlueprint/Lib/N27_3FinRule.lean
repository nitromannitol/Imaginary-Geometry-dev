import IGBlueprint.Lib.N27_3FinSame
import IGBlueprint.Lib.N30_1FinPairLift

/-!
# Node 27.3: the rule at a contact from one verdict for each side of arrival

`Verdict a b k s t e D` collects what is needed at a contact when the incoming passage arrives from
the side `e`: the value `D` of the signed gap, its range, and the consequence of each sign. The
frozen `Passage.rule` follows from the verdicts (`rule_of_verdict`): the side of arrival exists
because the incoming passage misses the receiver before the contact, and the three outcomes exclude
each other because sides do not depend on the flattening.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N27_3Fin

open IGBlueprint

variable {a b : Passage} {s t k : ℝ} {e : Side}

theorem localArc_continuousAt (h : a.localArc s) : ContinuousAt a.pos s := by
  obtain ⟨d, hd, -, hc, -⟩ := h
  exact hc.continuousAt (Icc_mem_nhds (by linarith) (by linarith))

/-- A frozen straightening on a symmetric time interval. -/
theorem straight_of {f : Flattening} (hf : f.straight a s) (ha : a.localArc s) :
    ∃ d₀ > 0, ∀ d, 0 < d → d ≤ d₀ → Icc (s - d) (s + d) ⊆ a.I ∧ Straight f.F a.pos s d ∧
      ContinuousOn a.pos (Icc (s - d) (s + d)) ∧ InjOn a.pos (Icc (s - d) (s + d)) ∧
      liftedSecants (Icc (s - d) (s + d)) a.pos a.arg := by
  obtain ⟨-, h0, N, hN, hmono, hreal⟩ := hf
  obtain ⟨d₁, hd₁, hI, hc, hi, hl⟩ := ha
  obtain ⟨ε, hε, hεN⟩ := Metric.mem_nhds_iff.1 hN
  refine ⟨min d₁ (ε / 2), lt_min hd₁ (by linarith), fun d hd hdd => ?_⟩
  have h1 : Icc (s - d) (s + d) ⊆ Icc (s - d₁) (s + d₁) :=
    Icc_subset_Icc (by linarith [min_le_left d₁ (ε / 2)]) (by linarith [min_le_left d₁ (ε / 2)])
  have h2 : Icc (s - d) (s + d) ⊆ N := fun u hu => hεN (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hu.1, hu.2, min_le_right d₁ (ε / 2)])
  exact ⟨h1.trans hI, ⟨hd, h0, hmono.mono h2, fun u hu => hreal u (h2 hu)⟩, hc.mono h1,
    hi.mono h1, hl.1.mono fun p hp => ⟨h1 hp.1, h1 hp.2.1, hp.2.2⟩,
    fun p hp => hl.2 p ⟨h1 hp.1, h1 hp.2.1, hp.2.2⟩⟩

theorem exists_straight (ha : a.localArc s) : ∃ f : Flattening, f.straight a s := by
  obtain ⟨d, hd, hI, hc, hi, hl⟩ := ha
  let w : ℝ → ℝ := fun r => s - d + 2 * d * r
  have hw : MapsTo w (Icc 0 1) (Icc (s - d) (s + d)) := fun r hr => by
    constructor <;> simp only [w] <;> nlinarith [hr.1, hr.2]
  have hwi : Function.Injective w := fun x y h => by
    simp only [w] at h
    have : 2 * d * (x - y) = 0 := by linarith
    rcases mul_eq_zero.1 this with h1 | h1 <;> linarith
  obtain ⟨f, hf, h0, N, hN, hmono, hreal⟩ := N30_1Fin.exists_flattening_arc (w := a.pos ∘ w)
    (hc.comp (by fun_prop) hw) (hi.comp hwi.injOn hw) (t := 1 / 2) ⟨by norm_num, by norm_num⟩
  let r : ℝ → ℝ := fun u => (u - s + d) / (2 * d)
  have hr : ∀ u, w (r u) = u := fun u => by simp only [w, r]; field_simp; ring
  have hrs : r s = 1 / 2 := by simp only [r]; field_simp; ring
  have hrc : Continuous r := by fun_prop
  have hrm : StrictMono r := fun x y h => by
    simp only [r]; exact div_lt_div_of_pos_right (by linarith) (by linarith)
  refine ⟨f, hf, ?_, r ⁻¹' N, hrc.continuousAt (by rw [hrs]; exact hN), ?_, ?_⟩
  · have := h0
    simp only [Function.comp] at this
    rwa [← hrs, hr] at this
  · intro x hx y hy hxy
    have := hmono hx hy (hrm hxy)
    simpa only [Function.comp, hr] using this
  · intro u hu
    have := hreal (r u) hu
    simpa only [Function.comp, hr] using this

/-- The sides of two frozen straightenings agree. -/
theorem flattening_sides {f f' : Flattening} (hf : f.straight a s) (hf' : f'.straight a s)
    (ha : a.localArc s) : ∀ᶠ z in 𝓝 (a.pos s),
      (0 < (f.F z).im ↔ 0 < (f'.F z).im) ∧ ((f.F z).im < 0 ↔ (f'.F z).im < 0) := by
  obtain ⟨d₁, hd₁, h1⟩ := straight_of hf ha
  obtain ⟨d₂, hd₂, h2⟩ := straight_of hf' ha
  obtain ⟨-, hF, hc, -⟩ := h1 (min d₁ d₂) (lt_min hd₁ hd₂) (min_le_left _ _)
  obtain ⟨-, hF', -, -⟩ := h2 (min d₁ d₂) (lt_min hd₁ hd₂) (min_le_right _ _)
  refine same_side hf.1 hf'.1 univ_mem f'.F.continuous.continuousOn hF hF' hc ?_
  filter_upwards [hF'.on_arc hc] with z hz h0
  obtain ⟨u, hu, rfl⟩ := hz h0
  exact hF.real u hu

theorem height_pos_iff {f : Flattening} {u : ℝ} :
    0 < f.height e b u ↔ (match e with
      | .left => 0 < (f.F (b.pos u)).im
      | .right => (f.F (b.pos u)).im < 0) := by
  cases e <;> simp [Flattening.height, Side.sign]

theorem height_opp {f : Flattening} {u : ℝ} : f.height e.opp b u = -f.height e b u := by
  cases e <;> simp [Flattening.height, Side.sign, Side.opp]

theorem height_nonneg_iff {f : Flattening} {u : ℝ} :
    0 ≤ f.height e b u ↔ ¬ 0 < f.height e.opp b u := by
  rw [height_opp, neg_pos, not_lt]

/-- Heights of two straightenings have the same sign near the contact. -/
theorem height_congr {f f' : Flattening} (hf : f.straight a s) (hf' : f'.straight a s)
    (hp : a.pairedAt b s t) (e : Side) :
    ∀ᶠ u in 𝓝 t, (0 < f.height e b u ↔ 0 < f'.height e b u) := by
  have h1 : Tendsto b.pos (𝓝 t) (𝓝 (a.pos s)) := by
    rw [hp.2.2]; exact localArc_continuousAt hp.2.1
  filter_upwards [h1 (flattening_sides hf hf' hp.1)] with u hu
  rw [height_pos_iff, height_pos_iff]
  cases e
  · exact hu.1
  · exact hu.2

/-- Before a first contact the incoming passage lies strictly on one side. -/
theorem exists_fromSide {f : Flattening} (hf : f.straight a s) (hp : a.pairedAt b s t)
    (hmiss' : ∃ d > 0, ∀ᶠ v in 𝓝[<] t, b.pos v ∉ a.pos '' Icc (s - d) (s + d)) :
    ∃ e, ∀ᶠ v in 𝓝[<] t, 0 < f.height e b v := by
  obtain ⟨d₀, hd₀, hS⟩ := straight_of hf hp.1
  obtain ⟨d₁, hd₁, hm⟩ := hmiss'
  obtain ⟨-, hF, hc, -⟩ := hS (min d₀ d₁) (lt_min hd₀ hd₁) (min_le_left _ _)
  have h1 : Tendsto b.pos (𝓝 t) (𝓝 (a.pos s)) := by
    rw [hp.2.2]; exact localArc_continuousAt hp.2.1
  have h2 : ∀ᶠ v in 𝓝[<] t, (f.F (b.pos v)).im ≠ 0 := by
    filter_upwards [(h1.mono_left nhdsWithin_le_nhds) (hF.on_arc hc), hm] with v h3 h4 h5
    refine h4 (image_mono (Icc_subset_Icc ?_ ?_) (h3 h5)) <;>
      linarith [min_le_right d₀ d₁]
  obtain ⟨d, hd, -, hbc, -⟩ := hp.2.1
  obtain ⟨c, hc', hcP⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' (show t - d < t by linarith)).1
    (inter_mem h2 (Ioo_mem_nhdsLT (show t - d < t by linarith)))
  have hcont : ContinuousOn (fun v => (f.F (b.pos v)).im) (Ioo c t) := by
    refine Complex.continuous_im.comp_continuousOn (f.F.continuous.comp_continuousOn (hbc.mono ?_))
    intro v hv
    have := (hcP hv).2
    exact ⟨this.1.le, by linarith [this.2]⟩
  have hmem : Ioo c t ∈ 𝓝[<] t := Ioo_mem_nhdsLT hc'
  have hv₀ : (c + t) / 2 ∈ Ioo c t := by have : c < t := hc'; constructor <;> linarith
  rcases lt_or_gt_of_ne (hcP hv₀).1 with h3 | h3
  · refine ⟨.right, ?_⟩
    filter_upwards [hmem] with v hv
    rw [height_pos_iff]
    show (f.F (b.pos v)).im < 0
    by_contra! h4
    obtain ⟨w, hw, hw0⟩ := isPreconnected_Ioo.intermediate_value hv₀ hv hcont
      (show (0 : ℝ) ∈ Icc _ _ from ⟨h3.le, h4⟩)
    exact (hcP hw).1 hw0
  · refine ⟨.left, ?_⟩
    filter_upwards [hmem] with v hv
    rw [height_pos_iff]
    show 0 < (f.F (b.pos v)).im
    by_contra! h4
    obtain ⟨w, hw, hw0⟩ := isPreconnected_Ioo.intermediate_value hv hv₀ hcont
      (show (0 : ℝ) ∈ Icc _ _ from ⟨h4, h3.le⟩)
    exact (hcP hw).1 hw0

/-- The outcome of a contact at which the incoming passage arrives from the side `e`. -/
structure Verdict (a b : Passage) (k s t : ℝ) (e : Side) (D : ℝ) : Prop where
  gap : ∀ f : Flattening, f.straight a s → f.fromSide e b t → ∀ d, f.gap e a b k s t d ↔ d = D
  low : -π * chi k < e.sign * D
  high : e.sign * D < 2 * lam k - π * chi k
  raises : a.raises b k D
  neg : e.sign * D < 0 → a.noCommonNear b s t ∧
    ∃ f : Flattening, f.straight a s ∧ ∃ᶠ v in 𝓝[>] t, 0 < f.height e.opp b v
  zero : e.sign * D = 0 → a.matchedOut b k s t ∧
    ∀ ε > 0, ∀ᶠ v in 𝓝[>] t, b.pos v ∈ a.pos '' Icc (s - ε) (s + ε)
  pos : 0 < e.sign * D → a.onSide b s t e ∧ a.noCommonNear b s t

theorem sign_ne (e : Side) : e.sign ≠ 0 := by cases e <;> norm_num [Side.sign]

/-- **The frozen rule at a contact from the verdicts for the two sides of arrival.** -/
theorem rule_of_verdict (hp : a.pairedAt b s t)
    (hmiss : ∃ d > 0, ∀ᶠ v in 𝓝[<] t, b.pos v ∉ a.pos '' Icc (s - d) (s + d))
    (hV : ∀ (e : Side) (f : Flattening), f.straight a s → (∀ᶠ v in 𝓝[<] t, 0 < f.height e b v) →
      ∃ D, Verdict a b k s t e D) : a.rule b k s t := by
  -- a strict side of arrival for every straightening
  have hstrict : ∀ f : Flattening, f.straight a s → ∀ e,
      (∃ᶠ v in 𝓝[<] t, 0 < f.height e b v) → ∀ᶠ v in 𝓝[<] t, 0 < f.height e b v := by
    intro f hf e he
    obtain ⟨d, hd, hm⟩ := hmiss
    obtain ⟨e', he'⟩ := exists_fromSide hf hp ⟨d, hd, hm⟩
    have : e' = e := by
      by_contra hne
      have h1 : e = e'.opp := by cases e <;> cases e' <;> simp_all [Side.opp]
      obtain ⟨v, h2, h3⟩ := (he.and_eventually he').exists
      rw [h1, height_opp] at h2
      linarith
    exact this ▸ he'
  have hfrom : ∀ f : Flattening, ∀ e, (∀ᶠ v in 𝓝[<] t, 0 < f.height e b v) → f.fromSide e b t :=
    fun f e h => ⟨h.mono fun v hv => hv.le, h.frequently⟩
  -- the three outcomes exclude each other
  have hcross : ∀ e D, Verdict a b k s t e D → a.crossesAt b s t e → e.sign * D < 0 := by
    intro e D hD hc
    obtain ⟨-, f, hf, -, hsw⟩ := hc
    rcases lt_trichotomy (e.sign * D) 0 with h | h | h
    · exact h
    · exfalso
      obtain ⟨d₀, hd₀, hS⟩ := straight_of hf hp.1
      obtain ⟨-, hF, -⟩ := hS d₀ hd₀ le_rfl
      obtain ⟨v, hv, u, hu, hu'⟩ := (hsw.and_eventually ((hD.zero h).2 d₀ hd₀)).exists
      have h1 := hF.real u hu
      rw [hu'] at h1
      simp [Flattening.height, h1] at hv
    · exfalso
      obtain ⟨-, f', hf', hon⟩ := (hD.pos h).1
      obtain ⟨v, hv, h1, h2⟩ := (hsw.and_eventually ((hon.filter_mono nhdsWithin_le_nhds).and
        ((height_congr hf hf' hp e.opp).filter_mono nhdsWithin_le_nhds))).exists
      have h3 := h2.1 hv
      rw [height_opp] at h3
      linarith
  have hmatch : ∀ e D, Verdict a b k s t e D → a.matchedOut b k s t → e.sign * D = 0 := by
    intro e D hD hm
    have hno : ¬ a.noCommonNear b s t := by
      rintro ⟨N, hN, V, hV', h⟩
      obtain ⟨u, hu, v, hv, hsu, htv, hag⟩ := hm
      exact h s (mem_of_mem_nhds hN) t (mem_of_mem_nhds hV') ⟨u, hu, v, hv, hsu, htv, hag.1⟩
    rcases lt_trichotomy (e.sign * D) 0 with h | h | h
    · exact absurd (hD.neg h).1 hno
    · exact h
    · exact absurd (hD.pos h).2 hno
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨f, hf⟩ := exists_straight hp.1
    obtain ⟨d, hd, hm⟩ := hmiss
    obtain ⟨e, he⟩ := exists_fromSide hf hp ⟨d, hd, hm⟩
    obtain ⟨D, hD⟩ := hV e f hf he
    exact ⟨e, D, hp, f, hf, hfrom f e he, (hD.gap f hf (hfrom f e he) D).2 rfl⟩
  · rintro e d ⟨-, f, hf, hfs, hgap⟩
    have he := hstrict f hf e hfs.2
    obtain ⟨D, hD⟩ := hV e f hf he
    obtain rfl : d = D := (hD.gap f hf hfs d).1 hgap
    refine ⟨⟨hD.low, hD.high⟩, hD.raises, ⟨fun h => ?_, hcross e d hD⟩,
      ⟨fun h => (hD.zero h).1, hmatch e d hD⟩, ⟨fun h => hD.pos h, fun h => ?_⟩⟩
    · obtain ⟨-, f', hf', hsw⟩ := hD.neg h
      refine ⟨hp, f', hf', ?_, hsw⟩
      refine (he.frequently.and_eventually ((height_congr hf hf' hp e).filter_mono
        nhdsWithin_le_nhds)).mono fun v hv => hv.2.1 hv.1
    · rcases lt_trichotomy (e.sign * d) 0 with h1 | h1 | h1
      · exfalso
        obtain ⟨-, f', hf', hon⟩ := h.1
        obtain ⟨-, f'', hf'', hsw⟩ := hD.neg h1
        obtain ⟨v, hv, h2, h3⟩ := (hsw.and_eventually ((hon.filter_mono nhdsWithin_le_nhds).and
          ((height_congr hf'' hf' hp e.opp).filter_mono nhdsWithin_le_nhds))).exists
        have h4 := h3.1 hv
        rw [height_opp] at h4
        linarith
      · exfalso
        obtain ⟨N, hN, V, hV', hno⟩ := h.2
        obtain ⟨u, hu, v, hv, hsu, htv, hag⟩ := (hD.zero h1).1
        exact hno s (mem_of_mem_nhds hN) t (mem_of_mem_nhds hV') ⟨u, hu, v, hv, hsu, htv, hag.1⟩
      · exact h1
  · intro e hc
    obtain ⟨-, f, hf, hsw⟩ := id hc
    have he := hstrict f hf e hsw.1
    obtain ⟨D, hD⟩ := hV e f hf he
    exact ⟨D, ⟨hp, f, hf, hfrom f e he, (hD.gap f hf (hfrom f e he) D).2 rfl⟩, hD.low,
      hcross e D hD hc⟩

end IGBlueprint.Lib.N27_3Fin
