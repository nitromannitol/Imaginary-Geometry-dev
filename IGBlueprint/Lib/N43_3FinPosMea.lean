import IGBlueprint.Lib.N43_3FinPosDefs
import IGBlueprint.Lib.N43_3FinMeaH

/-!
# Node 43.3, the second stage: reaching the matching interval is a measurable event

`exists_reach`: for a measurable stage and measurable marks there is a measurable event which says that the stage is regular and
reaches the interval beyond `q` as in `Reaches`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Classical NNReal ENNReal

namespace IGBlueprint.Lib.N43_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N8_1Fin (measurableSet_reg)

variable {Ω : Type} [MeasurableSpace Ω]

/-- A random continuous path at a measurable time. -/
theorem mea_at {v : Ω → ℝ≥0 → ℂ} (hc : ∀ ω, Continuous (v ω)) (hm : ∀ t, Measurable fun ω => v ω t) {T : Ω → ℝ≥0}
    (hT : Measurable T) : Measurable fun ω => v ω (T ω) :=
  (measurable_uncurry_of_continuous_of_measurable (u := fun (t : ℝ≥0) ω => v ω t) hc hm).comp (hT.prodMk measurable_id)

/-- **Meeting a random interval before a random time** is a measurable event. -/
theorem mea_meet {v : Ω → ℝ≥0 → ℂ} (hc : ∀ ω, Continuous (v ω)) (hm : ∀ t, Measurable fun ω => v ω t) {T : Ω → ℝ≥0}
    (hT : Measurable T) {a b : Ω → ℝ} (ha : Measurable a) (hb : Measurable b) :
    MeasurableSet {ω | ∃ s ≤ T ω, ∃ x : ℝ, a ω ≤ x ∧ x ≤ b ω ∧ v ω s = (x : ℂ)} := by
  let φ : Ω → ℂ → ℝ := fun ω z => z.im ^ 2 + max (a ω - z.re) 0 ^ 2 + max (z.re - b ω) 0 ^ 2
  have hφ : ∀ ω z, φ ω z ≤ 0 ↔ ∃ x : ℝ, a ω ≤ x ∧ x ≤ b ω ∧ z = (x : ℂ) := fun ω z => by
    constructor
    · intro h
      have h' : z.im ^ 2 + max (a ω - z.re) 0 ^ 2 + max (z.re - b ω) 0 ^ 2 ≤ 0 := h
      have h1 : z.im = 0 := by nlinarith [sq_nonneg z.im, sq_nonneg (max (a ω - z.re) 0), sq_nonneg (max (z.re - b ω) 0)]
      have h2 : max (a ω - z.re) 0 = 0 := by
        nlinarith [sq_nonneg z.im, sq_nonneg (max (a ω - z.re) 0), sq_nonneg (max (z.re - b ω) 0)]
      have h3 : max (z.re - b ω) 0 = 0 := by
        nlinarith [sq_nonneg z.im, sq_nonneg (max (a ω - z.re) 0), sq_nonneg (max (z.re - b ω) 0)]
      have h4 := le_max_left (a ω - z.re) 0
      have h5 := le_max_left (z.re - b ω) 0
      rw [h2] at h4
      rw [h3] at h5
      exact ⟨z.re, by linarith, by linarith, Complex.ext rfl (by simp [h1])⟩
    · rintro ⟨x, h1, h2, rfl⟩
      show ((x : ℂ).im) ^ 2 + max (a ω - (x : ℂ).re) 0 ^ 2 + max ((x : ℂ).re - b ω) 0 ^ 2 ≤ 0
      rw [Complex.ofReal_im, Complex.ofReal_re, max_eq_right (by linarith), max_eq_right (by linarith)]; norm_num
  have h1 := N4_5CompactObservation.measurableSet_exists_le_compact (isCompact_Icc (a := (0 : ℝ≥0)) (b := 1))
    (f := fun ω u => φ ω (v ω (u * T ω)))
    (fun ω => by
      have h2 : Continuous fun u : ℝ≥0 => v ω (u * T ω) := (hc ω).comp (continuous_id.mul continuous_const)
      have h3 : Continuous (φ ω) := by
        show Continuous fun z : ℂ => z.im ^ 2 + max (a ω - z.re) 0 ^ 2 + max (z.re - b ω) 0 ^ 2
        exact ((Complex.continuous_im.pow 2).add (((continuous_const.sub Complex.continuous_re).max continuous_const).pow 2)).add
          (((Complex.continuous_re.sub continuous_const).max continuous_const).pow 2)
      exact (h3.comp h2).continuousOn)
    (fun u _ => by
      have h2 := mea_at hc hm (hT.const_mul u)
      exact (((Complex.measurable_im.comp h2).pow_const 2).add
        (((ha.sub (Complex.measurable_re.comp h2)).max measurable_const).pow_const 2)).add
          ((((Complex.measurable_re.comp h2).sub hb).max measurable_const).pow_const 2))
    (r := fun _ => 0) measurable_const
  refine (congrArg MeasurableSet (ext fun ω => ?_)).mp h1
  constructor
  · rintro ⟨u, hu, h⟩
    exact ⟨u * T ω, mul_le_of_le_one_left' hu.2, (hφ ω _).1 h⟩
  · rintro ⟨s, hs, h⟩
    rcases eq_or_lt_of_le (zero_le (a := T ω)) with h0 | h0
    · have h2 : s = 0 := le_antisymm (hs.trans h0.symm.le) zero_le
      refine ⟨0, ⟨le_rfl, zero_le⟩, (hφ ω _).2 ?_⟩
      rw [zero_mul, ← h2]; exact h
    · refine ⟨s / T ω, ⟨zero_le, (div_le_one h0).2 hs⟩, (hφ ω _).2 ?_⟩
      rw [div_mul_cancel₀ _ h0.ne']; exact h

/-- **Reaching the matching interval is a measurable event.** `p i` are the points to be avoided. -/
theorem exists_reach {Y : Ω → Stage} {m q : Ω → ℝ} {ι : Type} [Countable ι] {p : ι → Ω → ℝ} (hY : Measurable Y)
    (hm : Measurable m) (hq : Measurable q) (hp : ∀ i, Measurable (p i)) :
    ∃ E : Set Ω, MeasurableSet E ∧ ∀ ω, 0 < q ω → m ω < q ω →
      (ω ∈ E → ∀ S : Finset ℝ, (∀ x ∈ S, ∃ i, p i ω = x) → ∃ t, Reaches (Y ω) (m ω) (q ω) S t) ∧
      (Y ω ∈ N8_1Fin.Reg → ∀ S : Finset ℝ, (∀ i, p i ω ∈ S) → (∃ t, Reaches (Y ω) (m ω) (q ω) S t) → ω ∈ E) := by
  let Y' : Ω → Stage := fun ω => if Y ω ∈ N8_1Fin.Reg then Y ω else still
  have hY' : Measurable Y' := Measurable.ite (measurableSet_reg.preimage hY) hY measurable_const
  have hc : ∀ ω, Continuous (Y' ω).η := fun ω => by
    by_cases h : Y ω ∈ N8_1Fin.Reg
    · show Continuous (ite _ _ _ : Stage).η; rw [ite_eq_left h]; exact (cont_reg h).2
    · show Continuous (ite _ _ _ : Stage).η; rw [ite_eq_right h]; exact cont_still.2
  have hl : Measurable fun ω => (Y' ω).life := PathMeasurable.measurable_life.comp hY'
  have hvm : ∀ t, Measurable fun ω => (Y' ω).η t := fun t => (PathMeasurable.measurable_eta_at t).comp hY'
  have hz : ∀ (z : ℂ) (q : ℝ), z.im ^ 2 + max (q - z.re) 0 ^ 2 = 0 ↔ z ∈ Complex.ofReal '' Ici q := fun z q => by
    constructor
    · intro h
      have h1 : z.im = 0 := by nlinarith [sq_nonneg z.im, sq_nonneg (max (q - z.re) 0)]
      have h2 : max (q - z.re) 0 = 0 := by nlinarith [sq_nonneg z.im, sq_nonneg (max (q - z.re) 0)]
      refine ⟨z.re, ?_, Complex.ext rfl (by simp [h1])⟩
      have h3 := le_max_left (q - z.re) 0
      rw [h2] at h3
      show q ≤ z.re
      linarith
    · rintro ⟨x, hx, rfl⟩
      have hx' : q ≤ x := hx
      simp [hx']
  obtain ⟨τ, hτ, hτl⟩ := exists_first (u := fun ω t => ((Y' ω).η t).im ^ 2 + max (q ω - ((Y' ω).η t).re) 0 ^ 2)
    (fun ω => ((Complex.continuous_im.comp (hc ω)).pow 2).add
      (((continuous_const.sub (Complex.continuous_re.comp (hc ω))).max continuous_const).pow 2))
    (fun ω t => by positivity)
    (fun t => ((Complex.measurable_im.comp (hvm t)).pow_const 2).add
      (((hq.sub (Complex.measurable_re.comp (hvm t))).max measurable_const).pow_const 2))
  let T : Ω → ℝ≥0 := fun ω => (τ ω).toNNReal
  have hT : Measurable T := hτ.ennreal_toNNReal
  have hηT : Measurable fun ω => (Y' ω).η (T ω) := mea_at hc hvm hT
  -- the hits of `[q, ∞)`
  have hfirst : ∀ ω t, (Y' ω).η t ∈ Complex.ofReal '' Ici (q ω) → IsLeast {t | (Y' ω).η t ∈ Complex.ofReal '' Ici (q ω)} (T ω) ∧
      T ω ≤ t := fun ω t ht => by
    have hcl : IsClosed {t | (Y' ω).η t ∈ Complex.ofReal '' Ici (q ω)} :=
      (Complex.isometry_ofReal.isClosedEmbedding.isClosedMap _ isClosed_Ici).preimage (hc ω)
    have h1 : IsLeast {t | (Y' ω).η t ∈ Complex.ofReal '' Ici (q ω)} (sInf {t | (Y' ω).η t ∈ Complex.ofReal '' Ici (q ω)}) :=
      ⟨hcl.csInf_mem ⟨t, ht⟩ (OrderBot.bddBelow _), fun t ht => csInf_le (OrderBot.bddBelow _) ht⟩
    have h2 : τ ω = _ := hτl ω _ (by
      convert h1 using 1
      ext s; exact hz _ _)
    have h3 : T ω = sInf {t | (Y' ω).η t ∈ Complex.ofReal '' Ici (q ω)} := by
      show (τ ω).toNNReal = _
      rw [h2, ENNReal.toNNReal_coe]
    rw [h3]
    exact ⟨h1, h1.2 ht⟩
  let M : Ω → ℝ → ℝ → Prop := fun ω a b => ∃ s ≤ T ω, ∃ x : ℝ, a ≤ x ∧ x ≤ b ∧ (Y' ω).η s = (x : ℂ)
  refine ⟨{ω | Y ω ∈ N8_1Fin.Reg} ∩ ({ω | (T ω : ℝ≥0∞) ≤ (Y' ω).life} ∩ ({ω | ((Y' ω).η (T ω)).im = 0} ∩
    ({ω | q ω < ((Y' ω).η (T ω)).re} ∩ ({ω | InjOn (Y' ω).η {t : ℝ≥0 | (t : ℝ≥0∞) < (T ω : ℝ≥0∞)}} ∩
    ((⋂ n : ℕ, {ω | M ω (1 / ((n : ℝ) + 1)) (m ω)}ᶜ) ∩ (⋂ i, ({ω | p i ω ≠ 0} ∩ {ω | M ω (p i ω) (p i ω)})ᶜ)))))), ?_, fun ω hq0 hmq => ⟨?_, ?_⟩⟩
  · refine (measurableSet_reg.preimage hY).inter ((measurableSet_le hT.coe_nnreal_ennreal hl).inter
      ((measurableSet_eq_fun (Complex.measurable_im.comp hηT) measurable_const).inter
      ((measurableSet_lt hq (Complex.measurable_re.comp hηT)).inter
      ((N4_5DriverRead.measurableSet_injective_before hc hvm hT.coe_nnreal_ennreal).inter
      ((MeasurableSet.iInter fun n => (mea_meet hc hvm hT measurable_const hm).compl).inter
      (MeasurableSet.iInter fun i => ((measurableSet_eq_fun (hp i) measurable_const).compl.inter
        (mea_meet hc hvm hT (hp i) (hp i))).compl))))))
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩ S hS
    have e : Y' ω = Y ω := ite_eq_left h1
    simp only [mem_ofPred_eq] at h1 h2 h3 h4 h5
    have h0 : (Y' ω).η 0 = 0 := by
      have h8 : StrongMarkov.ηP (Y ω) 0 = 0 := h1.2.2.1.1
      unfold StrongMarkov.ηP at h8
      rw [ite_eq_left h1.2.1.1] at h8
      rw [e]; exact h8
    have hhit : (Y' ω).η (T ω) ∈ Complex.ofReal '' Ici (q ω) :=
      ⟨((Y' ω).η (T ω)).re, h4.le, Complex.ext rfl (by simpa using h3.symm)⟩
    have hL := (hfirst ω _ hhit).1
    have hT0 : 0 < T ω := by
      refine pos_iff_ne_zero.2 fun h => ?_
      rw [h, h0] at h4; simp at h4; linarith
    have hinj : InjOn (Y' ω).η (Icc 0 (T ω)) := by
      have key : ∀ s ∈ Icc 0 (T ω), s ≠ T ω → (Y' ω).η s ≠ (Y' ω).η (T ω) := fun s hs hne he =>
        hne (le_antisymm hs.2 (hL.2 (show (Y' ω).η s ∈ Complex.ofReal '' Ici (q ω) from he ▸ hhit)))
      intro s hs s' hs' he
      by_cases e1 : s = T ω
      · by_cases e2 : s' = T ω
        · rw [e1, e2]
        · rw [e1] at he; exact absurd he.symm (key s' hs' e2)
      · by_cases e2 : s' = T ω
        · rw [e2] at he; exact absurd he (key s hs e1)
        · exact h5 (ENNReal.coe_lt_coe.2 (lt_of_le_of_ne hs.2 e1)) (ENNReal.coe_lt_coe.2 (lt_of_le_of_ne hs'.2 e2)) he
    have hne0 : ∀ s ∈ Icc 0 (T ω), 0 < s → (Y' ω).η s ≠ 0 := fun s hs hs0 he =>
      hs0.ne' (hinj hs ⟨le_rfl, hT0.le⟩ (he.trans h0.symm))
    refine ⟨T ω, ?_⟩
    rw [e] at h2 h4 h0 hinj hne0 hL
    refine ⟨⟨⟨h2, hL.1⟩, fun s hs => hL.2 hs.2⟩, hT0, h4, h0, ?_, hinj, fun s hs => ?_, fun s hs hs0 x hx he => ?_⟩
    · have := hc ω; rwa [e] at this
    · have him : 0 ≤ ((Y ω).η s).im := im_reg h1 s
      rcases him.lt_or_eq with h | h
      · exact .inl h
      right
      have hx' : (Y ω).η s = ((((Y ω).η s).re : ℝ) : ℂ) := Complex.ext (by simp) (by simpa using h.symm)
      refine ⟨_, hx', ?_⟩
      set x' := ((Y ω).η s).re
      rcases lt_trichotomy x' 0 with h8 | h8 | h8
      · exact .inl h8
      · exact absurd (by rw [hx', h8, Complex.ofReal_zero]) (hne0 s ⟨hs.1.le, hs.2.le⟩ hs.1)
      · right
        constructor
        · by_contra h9
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt h8
          refine mem_iInter.1 h6 n ⟨s, hs.2.le, x', hn.le, not_lt.1 h9, ?_⟩
          rw [e]; exact hx'
        · by_contra h9
          have h10 : (Y ω).η s ∈ Complex.ofReal '' Ici (q ω) := ⟨x', not_lt.1 h9, hx'.symm⟩
          exact absurd (hL.2 h10) (not_le.2 hs.2)
    · obtain ⟨i, hi⟩ := hS x hx
      by_cases hx0 : x = 0
      · exact hne0 s hs hs0 (by rw [he, hx0, Complex.ofReal_zero])
      · refine mem_iInter.1 h7 i ⟨by show p i ω ≠ 0; rwa [hi], s, hs.2, x, hi.le, hi.ge, ?_⟩
        rw [e]; exact he
  · rintro h1 S hS ⟨t, hR⟩
    have e : Y' ω = Y ω := ite_eq_left h1
    have hhit : (Y' ω).η t ∈ Complex.ofReal '' Ici (q ω) := by rw [e]; exact hR.least.1.2
    obtain ⟨hL, hTt⟩ := hfirst ω t hhit
    have hTe : T ω = t := by
      have h2 : (Y' ω).η (T ω) ∈ Complex.ofReal '' Ici (q ω) := hL.1
      rw [e] at h2
      exact le_antisymm hTt (hR.least.2 ⟨(ENNReal.coe_le_coe.2 hTt).trans hR.least.1.1, h2⟩)
    have him : ((Y ω).η t).im = 0 := by
      obtain ⟨x, -, hx⟩ := hR.least.1.2
      rw [← hx]; simp
    refine ⟨h1, ?_, ?_, ?_, ?_, mem_iInter.2 fun n => ?_, mem_iInter.2 fun i => ?_⟩
    · show (T ω : ℝ≥0∞) ≤ (Y' ω).life; rw [e, hTe]; exact hR.least.1.1
    · show ((Y' ω).η (T ω)).im = 0; rw [e, hTe]; exact him
    · show q ω < ((Y' ω).η (T ω)).re; rw [e, hTe]; exact hR.beyond
    · show InjOn (Y' ω).η {t : ℝ≥0 | (t : ℝ≥0∞) < (T ω : ℝ≥0∞)}
      rw [e, hTe]
      exact hR.inj.mono fun s hs => mem_Icc.2 ⟨zero_le, (ENNReal.coe_lt_coe.1 hs).le⟩
    · rintro ⟨s, hs, x, h2, h3, h4⟩
      rw [e] at h4
      rw [hTe] at hs
      have hx0 : 0 < x := lt_of_lt_of_le (by positivity) h2
      have hs0 : 0 < s := pos_iff_ne_zero.2 fun h => by
        rw [h, hR.zero] at h4
        exact hx0.ne (by exact_mod_cast h4)
      rcases eq_or_lt_of_le hs with h5 | h5
      · have h6 := hR.beyond
        rw [← h5, h4, Complex.ofReal_re] at h6; linarith
      · rcases hR.before s ⟨hs0, h5⟩ with h6 | ⟨x', h6, h7⟩
        · have h7 : 0 < ((Y ω).η s).im := h6
          rw [h4] at h7; simp at h7
        · have h8 : x = x' := by exact_mod_cast h4.symm.trans h6
          rcases h7 with h7 | h7
          · linarith
          · linarith [h7.1]
    · rintro ⟨h2, s, hs, x, h3, h4, h5⟩
      rw [e] at h5
      rw [hTe] at hs
      have hx : x = p i ω := le_antisymm h4 h3
      have hs0 : 0 < s := pos_iff_ne_zero.2 fun h => by
        rw [h, hR.zero, hx] at h5
        exact h2 (by exact_mod_cast h5.symm)
      exact hR.avoids s ⟨zero_le, hs⟩ hs0 _ (hS i) (hx ▸ h5)

end IGBlueprint.Lib.N43_3Fin
