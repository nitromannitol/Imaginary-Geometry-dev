import IGBlueprint.Lib.N1_1Stop

/-!
# Node 1.1, step 4: first-passage stops of a prefix functional (IG.tex 268-272)

"Continuous integral clocks on compact positive gap intervals are adapted, so their inverse cuts
and first exits are curve stopping rules." Here is the general form. Let `Φ` be a measurable
functional of curves, nondecreasing along the prefixes of every curve. The stop `passStop Φ ℓ`
cuts a curve at the first time `passT Φ ℓ c` at which the prefix reaches `ℓ` (`ℓ ≤ Φ`). It hits
when that first time is attained, and the stop is valid (`passStop_valid`). The cut depends only
on the prefix, because a prefix of a prefix is a prefix (`part_part`).

The s-clock stops `t = T s` of step 4 are `passStop` of the s-clock of the prefix.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace IGBlueprint.Lib.N1_1

open IGBlueprint IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.CurveRepMeasurable
  IGBlueprint.Lib.N4_3Rep

local notation "I" => unitInterval

/-- **A prefix of a prefix is a prefix.** -/
theorem part_part (c : Curve) {t v : ℝ} (ht : t ∈ I) (hv : v ∈ I) :
    (c.part 0 t).part 0 v = c.part 0 (t * v) := by
  rw [part_eq_scale (c.part 0 t) hv, rep_part c ht, part_eq_scale c (unitInterval.mul_mem ht hv)]
  congr 1
  ext u
  show c.rep (scaleI ⟨t, ht⟩ (scaleI ⟨v, hv⟩ u)) = c.rep (scaleI ⟨t * v, _⟩ u)
  congr 1
  apply Subtype.ext
  show t * (v * u) = t * v * u
  ring

/-- The prefix at a fixed time is measurable in the curve. -/
theorem measurable_part_at (q : ℝ) : Measurable fun c : Curve => c.part 0 q := by
  have e : (fun c : Curve => c.part 0 q) =
      (Curve.ofRaw ∘ N37_3.cutRaw) ∘ fun c => (c.rep, q) :=
    funext fun c => part_eq_cutRaw c _
  rw [e]
  exact (continuous_ofRaw.comp N37_3.continuous_cutRaw).measurable.comp
    (measurable_rep.prodMk measurable_const)

/-- The prefix at a measurable time is measurable in the curve. -/
theorem measurable_part_of {τ : Curve → ℝ} (hτ : Measurable τ) :
    Measurable fun c : Curve => c.part 0 (τ c) := by
  have e : (fun c : Curve => c.part 0 (τ c)) =
      (Curve.ofRaw ∘ N37_3.cutRaw) ∘ fun c => (c.rep, τ c) :=
    funext fun c => part_eq_cutRaw c _
  rw [e]
  exact (continuous_ofRaw.comp N37_3.continuous_cutRaw).measurable.comp
    (measurable_rep.prodMk hτ)

/-- The times at which the prefix has reached `ℓ`. -/
def passSet (Φ : Curve → ℝ≥0∞) (ℓ : ℝ≥0∞) (c : Curve) : Set ℝ :=
  {u | u ∈ I ∧ ℓ ≤ Φ (c.part 0 u)}

/-- The first passage time (`1` if the level is never reached). -/
def passT (Φ : Curve → ℝ≥0∞) (ℓ : ℝ≥0∞) (c : Curve) : ℝ :=
  sInf (insert 1 (passSet Φ ℓ c))

variable {Φ : Curve → ℝ≥0∞} {ℓ : ℝ≥0∞}

theorem bddBelow_pass (c : Curve) : BddBelow (insert (1 : ℝ) (passSet Φ ℓ c)) :=
  ⟨0, fun u hu => by
    rcases hu with rfl | hu
    · exact zero_le_one
    · exact hu.1.1⟩

theorem passT_mem (c : Curve) : passT Φ ℓ c ∈ I :=
  ⟨le_csInf (insert_nonempty _ _) fun u hu => by
      rcases hu with rfl | hu
      · exact zero_le_one
      · exact hu.1.1,
    csInf_le (bddBelow_pass c) (mem_insert _ _)⟩

theorem passT_le {c : Curve} {u : ℝ} (hu : u ∈ I) (h : ℓ ≤ Φ (c.part 0 u)) : passT Φ ℓ c ≤ u :=
  csInf_le (bddBelow_pass c) (mem_insert_of_mem _ ⟨hu, h⟩)

theorem not_le_of_lt_passT {c : Curve} {u : ℝ} (hu : u ∈ I) (hlt : u < passT Φ ℓ c) :
    ¬ ℓ ≤ Φ (c.part 0 u) := fun h => absurd (passT_le hu h) (not_le.2 hlt)

/-- `passT` is measurable when `Φ` is nondecreasing along prefixes. -/
theorem measurable_passT (hΦ : Measurable Φ) (hmono : ∀ c : Curve, MonotoneOn (fun u => Φ (c.part 0 u)) I) :
    Measurable (passT Φ ℓ) := by
  refine measurable_of_Iio fun x => ?_
  have e : passT Φ ℓ ⁻¹' Iio x = {c | 1 < x} ∪
      ⋃ q ∈ {q : ℚ | (q : ℝ) ∈ I ∧ (q : ℝ) < x}, {c | ℓ ≤ Φ (c.part 0 q)} := by
    ext c
    simp only [mem_preimage, mem_Iio, mem_union, mem_setOf_eq, mem_iUnion, exists_prop]
    constructor
    · intro h
      obtain ⟨b, hb, hbx⟩ := (csInf_lt_iff (bddBelow_pass c) (insert_nonempty _ _)).1 h
      rcases hb with rfl | ⟨hbI, hbl⟩
      · exact Or.inl hbx
      · by_cases h1 : 1 < x
        · exact Or.inl h1
        · obtain ⟨q, hbq, hqx⟩ := exists_rat_btwn hbx
          have hqI : (q : ℝ) ∈ I := ⟨hbI.1.trans hbq.le, hqx.le.trans (not_lt.1 h1)⟩
          exact Or.inr ⟨q, ⟨hqI, hqx⟩, hbl.trans (hmono c hbI hqI hbq.le)⟩
    · rintro (h1 | ⟨q, ⟨hqI, hqx⟩, hq⟩)
      · exact (passT_mem c).2.trans_lt h1
      · exact (passT_le hqI hq).trans_lt hqx
  rw [e]
  refine (MeasurableSet.const (1 < x)).union (MeasurableSet.biUnion (to_countable _) fun q _ => ?_)
  exact measurableSet_le measurable_const (hΦ.comp (measurable_part_at _))

/-- The stop at the first passage of `Φ` at level `ℓ`. -/
def passStop (Φ : Curve → ℝ≥0∞) (ℓ : ℝ≥0∞) : PrefixStop where
  hits := {c | ℓ ≤ Φ (c.part 0 (passT Φ ℓ c))}
  cut c := c.part 0 (passT Φ ℓ c)

theorem passStop_cut (c : Curve) : (passStop Φ ℓ).cut c = c.part 0 (passT Φ ℓ c) := rfl

/-- **First-passage stops are valid.** -/
theorem passStop_valid (hΦ : Measurable Φ)
    (hmono : ∀ c : Curve, MonotoneOn (fun u => Φ (c.part 0 u)) I) : (passStop Φ ℓ).Valid := by
  have hτ := measurable_passT (ℓ := ℓ) hΦ hmono
  refine ⟨measurableSet_le measurable_const (hΦ.comp (measurable_part_of hτ)),
    measurable_part_of hτ, fun c hc => ⟨⟨_, passT_mem c, rfl⟩, ?_⟩⟩
  rintro d ⟨t, ht, hdt⟩
  rw [passStop_cut] at hdt ⊢
  have hc' : ℓ ≤ Φ (c.part 0 (passT Φ ℓ c)) := hc
  set τ := passT Φ ℓ c with hτdef
  have hτI : τ ∈ I := passT_mem c
  -- it suffices that the prefix of `d` at its first passage is the cut of `c`
  suffices hd : d.part 0 (passT Φ ℓ d) = c.part 0 τ by
    refine ⟨?_, hd⟩
    show ℓ ≤ Φ (d.part 0 (passT Φ ℓ d))
    rw [hd]
    exact hc'
  have hle : passT Φ ℓ d ≤ t := passT_le ht (by rw [hdt]; exact hc')
  have hdI := passT_mem (Φ := Φ) (ℓ := ℓ) d
  rcases eq_or_lt_of_le ht.1 with ht0 | htpos
  · have : passT Φ ℓ d = t := le_antisymm hle (ht0 ▸ hdI.1)
    rw [this, hdt]
  -- the prefixes of `d` before `t` are prefixes of the cut of `c`
  have hpre : ∀ v ∈ I, v ≤ t → d.part 0 v = c.part 0 (τ * (v / t)) := fun v hv hvt => by
    have hvt' : v / t ∈ I := ⟨div_nonneg hv.1 htpos.le, (div_le_one htpos).2 hvt⟩
    have h1 := part_part d ht hvt'
    rw [mul_div_cancel₀ v htpos.ne', hdt] at h1
    rw [← h1, part_part c hτI hvt']
  rcases eq_or_lt_of_le hτI.1 with hτ0 | hτpos
  · rw [hpre _ hdI hle, ← hτ0, zero_mul]
  · have heq : passT Φ ℓ d = t := by
      refine le_antisymm hle (not_lt.1 fun hlt => ?_)
      obtain ⟨b, hb, hbt⟩ := (csInf_lt_iff (bddBelow_pass d) (insert_nonempty _ _)).1 hlt
      rcases hb with rfl | ⟨hbI, hbl⟩
      · exact absurd ht.2 (not_le.2 hbt)
      · rw [hpre b hbI hbt.le] at hbl
        have hwI : τ * (b / t) ∈ I :=
          unitInterval.mul_mem hτI ⟨div_nonneg hbI.1 htpos.le, (div_le_one htpos).2 hbt.le⟩
        have hwlt : τ * (b / t) < τ :=
          mul_lt_of_lt_one_right hτpos ((div_lt_one htpos).2 hbt)
        exact not_le_of_lt_passT hwI hwlt hbl
    rw [heq, hdt]

/-! ### The rational-length envelope

A prefix functional read off a curve need not be nondecreasing along the prefixes of *every*
curve. Its envelope over the prefixes at rational clock lengths is nondecreasing for every curve
(`monotoneOn_envL`) and measurable (`measurable_envL`), and it agrees with the functional along
the prefixes of a curve on which the functional is nondecreasing and left-continuous
(`envL_part`). The functional may depend on the rational length `r` (`Ψ r`), so that it only
needs to be a Borel function of the prefix at length `r` (`exists_measurable_factor`). -/

/-- The envelope of `Ψ r` over the prefixes at rational clock lengths `r`. -/
def envL (Ψ : ℚ → Curve → ℝ≥0∞) (a : Curve) : ℝ≥0∞ :=
  ⨆ r : ℚ, {a : Curve | 0 ≤ (r : ℝ) ∧ (r : ℝ) ≤ Lc a}.indicator
    (fun a => Ψ r (a.part 0 (r / Lc a))) a

theorem measurable_envL {Ψ : ℚ → Curve → ℝ≥0∞} (hΨ : ∀ r, Measurable (Ψ r)) :
    Measurable (envL Ψ) := by
  unfold envL
  refine Measurable.iSup (fun r : ℚ => Measurable.indicator ?_ ?_)
  · exact (hΨ r).comp (measurable_part_of
      (show Measurable fun a : Curve => (r : ℝ) / Lc a from measurable_Lc.const_div _))
  · exact (MeasurableSet.const (0 ≤ (r : ℝ))).inter
      (measurableSet_le measurable_const measurable_Lc)

theorem envL_part_eq (Ψ : ℚ → Curve → ℝ≥0∞) (c : Curve) {v : ℝ} (hv : v ∈ I) :
    envL Ψ (c.part 0 v) = ⨆ r : ℚ, {_a : Curve | 0 ≤ (r : ℝ) ∧ (r : ℝ) ≤ v * Lc c}.indicator
      (fun _ => Ψ r (c.part 0 (r / Lc c))) c := by
  unfold envL
  refine iSup_congr fun r => ?_
  have hLv := Lc_part c hv
  by_cases h : 0 ≤ (r : ℝ) ∧ (r : ℝ) ≤ v * Lc c
  · rw [indicator_of_mem (s := {a : Curve | 0 ≤ (r : ℝ) ∧ (r : ℝ) ≤ Lc a}) (by
        show 0 ≤ (r : ℝ) ∧ (r : ℝ) ≤ Lc (c.part 0 v)
        rw [hLv]
        exact h),
      indicator_of_mem (s := {_a : Curve | 0 ≤ (r : ℝ) ∧ (r : ℝ) ≤ v * Lc c}) h]
    rw [hLv]
    have hL := Lc_nonneg c
    have hrI : (r : ℝ) / (v * Lc c) ∈ I := by
      rcases eq_or_lt_of_le (mul_nonneg hv.1 hL) with h0 | hpos
      · rw [← h0, div_zero]
        exact unitInterval.zero_mem
      · exact ⟨div_nonneg h.1 hpos.le, (div_le_one hpos).2 h.2⟩
    rw [part_part c hv hrI]
    congr 2
    rcases eq_or_lt_of_le hv.1 with hv0 | hvpos
    · have hr0 : (r : ℝ) = 0 := le_antisymm (by simpa [← hv0] using h.2) h.1
      rw [← hv0, hr0]
      simp
    · rcases eq_or_lt_of_le hL with hL0 | hLpos
      · have hr0 : (r : ℝ) = 0 := le_antisymm (by simpa [← hL0] using h.2) h.1
        rw [hr0]
        simp
      · field_simp
  · rw [indicator_of_notMem (s := {a : Curve | 0 ≤ (r : ℝ) ∧ (r : ℝ) ≤ Lc a}) (by
        show ¬ (0 ≤ (r : ℝ) ∧ (r : ℝ) ≤ Lc (c.part 0 v))
        rw [hLv]
        exact h),
      indicator_of_notMem (s := {_a : Curve | 0 ≤ (r : ℝ) ∧ (r : ℝ) ≤ v * Lc c}) h]

/-- **The envelope is nondecreasing along the prefixes of every curve.** -/
theorem monotoneOn_envL (Ψ : ℚ → Curve → ℝ≥0∞) (c : Curve) :
    MonotoneOn (fun u => envL Ψ (c.part 0 u)) I := by
  intro v hv v' hv' hvv'
  simp only
  rw [envL_part_eq Ψ c hv, envL_part_eq Ψ c hv']
  refine iSup_mono fun r => indicator_le_indicator_of_subset
    (s := {_a : Curve | 0 ≤ (r : ℝ) ∧ (r : ℝ) ≤ v * Lc c})
    (t := {_a : Curve | 0 ≤ (r : ℝ) ∧ (r : ℝ) ≤ v' * Lc c}) (fun _ h =>
    ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_right hvv' (Lc_nonneg c))⟩) (fun _ => by simp) c

/-- **The envelope agrees with a nondecreasing, left-continuous function** that `Ψ` gives at the
prefixes of rational clock length. -/
theorem envL_part_of {Ψ : ℚ → Curve → ℝ≥0∞} {c : Curve} (hL : 0 < Lc c) {φ : ℝ → ℝ≥0∞}
    (hφ : ∀ r : ℚ, 0 ≤ (r : ℝ) → (r : ℝ) ≤ Lc c → Ψ r (c.part 0 (r / Lc c)) = φ (r / Lc c))
    (hmono : MonotoneOn φ I) (hlc : ∀ u ∈ I, 0 < u → φ u ≤ ⨆ w ∈ Ico (0 : ℝ) u, φ w)
    {v : ℝ} (hv : v ∈ I) : envL Ψ (c.part 0 v) = φ v := by
  rw [envL_part_eq Ψ c hv]
  have hrL : ∀ r : ℝ, r ≤ v * Lc c → r ≤ Lc c := fun r h => h.trans (by nlinarith [hv.2])
  refine le_antisymm (iSup_le fun r => ?_) ?_
  · by_cases h : 0 ≤ (r : ℝ) ∧ (r : ℝ) ≤ v * Lc c
    · rw [indicator_of_mem (s := {_a : Curve | 0 ≤ (r : ℝ) ∧ (r : ℝ) ≤ v * Lc c}) h]
      have hrI : (r : ℝ) / Lc c ∈ I :=
        ⟨div_nonneg h.1 hL.le, (div_le_one hL).2 (hrL _ h.2)⟩
      show Ψ r (c.part 0 (r / Lc c)) ≤ φ v
      rw [hφ r h.1 (hrL _ h.2)]
      exact hmono hrI hv ((div_le_iff₀ hL).2 h.2)
    · rw [indicator_of_notMem (s := {_a : Curve | 0 ≤ (r : ℝ) ∧ (r : ℝ) ≤ v * Lc c}) h]
      simp
  · have hterm : ∀ w ∈ Ico (0 : ℝ) v, φ w ≤ ⨆ r : ℚ,
        {_a : Curve | 0 ≤ (r : ℝ) ∧ (r : ℝ) ≤ v * Lc c}.indicator
          (fun _ => Ψ r (c.part 0 (r / Lc c))) c := fun w hw => by
      obtain ⟨r, hwr, hrv⟩ := exists_rat_btwn (mul_lt_mul_of_pos_right hw.2 hL)
      have h : 0 ≤ (r : ℝ) ∧ (r : ℝ) ≤ v * Lc c :=
        ⟨(mul_nonneg hw.1 hL.le).trans hwr.le, hrv.le⟩
      refine le_trans ?_ (le_iSup _ r)
      rw [indicator_of_mem (s := {_a : Curve | 0 ≤ (r : ℝ) ∧ (r : ℝ) ≤ v * Lc c}) h]
      have hwI : w ∈ I := ⟨hw.1, hw.2.le.trans hv.2⟩
      have hrI : (r : ℝ) / Lc c ∈ I :=
        ⟨div_nonneg h.1 hL.le, (div_le_one hL).2 (hrL _ h.2)⟩
      show φ w ≤ Ψ r (c.part 0 (r / Lc c))
      rw [hφ r h.1 (hrL _ h.2)]
      exact hmono hwI hrI ((le_div_iff₀ hL).2 hwr.le)
    rcases eq_or_lt_of_le hv.1 with hv0 | hvpos
    · rw [← hv0]
      refine le_trans ?_ (le_iSup _ (0 : ℚ))
      rw [indicator_of_mem (s := {_a : Curve | 0 ≤ ((0 : ℚ) : ℝ) ∧ ((0 : ℚ) : ℝ) ≤ 0 * Lc c})
        (by simp)]
      show φ 0 ≤ Ψ 0 (c.part 0 (((0 : ℚ) : ℝ) / Lc c))
      rw [hφ 0 (by simp) (by simpa using (Lc_nonneg c)), Rat.cast_zero, zero_div]
    · exact (hlc v hv hvpos).trans (iSup₂_le hterm)

/-- **The envelope agrees with a nondecreasing, left-continuous prefix functional.** -/
theorem envL_part {Ψ : Curve → ℝ≥0∞} {c : Curve} (hL : 0 < Lc c)
    (hmono : MonotoneOn (fun u => Ψ (c.part 0 u)) I)
    (hlc : ∀ u ∈ I, 0 < u → Ψ (c.part 0 u) ≤ ⨆ w ∈ Ico (0 : ℝ) u, Ψ (c.part 0 w))
    {v : ℝ} (hv : v ∈ I) : envL (fun _ => Ψ) (c.part 0 v) = Ψ (c.part 0 v) :=
  envL_part_of hL (φ := fun u => Ψ (c.part 0 u)) (fun _ _ _ => rfl) hmono hlc hv

/-- **The first passage of the envelope of measurable prefix functionals is a valid stop.** -/
theorem passStop_envL_valid {Ψ : ℚ → Curve → ℝ≥0∞} (hΨ : ∀ r, Measurable (Ψ r)) (ℓ : ℝ≥0∞) :
    (passStop (envL Ψ) ℓ).Valid :=
  passStop_valid (measurable_envL hΨ) (monotoneOn_envL Ψ)

end IGBlueprint.Lib.N1_1
