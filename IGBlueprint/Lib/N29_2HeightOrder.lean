import IGBlueprint.Lib.N29_2OrderEvent
import IGBlueprint.Lib.N29_1SideTranslate

set_option autoImplicit false
noncomputable section

open Filter MeasureTheory Set Topology

namespace IGBlueprint.Lib.N29_2

open N29_1

/-- The highest integer probe on a vertical axis lying on the lower side of a proper line. -/
def lowerProbes (c : ℝ) (f : ℝ → ℂ) : Set ℤ :=
  {j | (((j : ℝ) * c : ℝ) : ℂ) * Complex.I ∈ downSet f}

def lowerHeight (c : ℝ) (f : ℝ → ℂ) : ℤ := sSup (lowerProbes c f)

private theorem lowerProbes_bounds {c : ℝ} (hc : 0 < c) {f : ℝ → ℂ} (hf : ProperLine f) :
    (lowerProbes c f).Nonempty ∧ BddAbove (lowerProbes c f) := by
  obtain ⟨-, -, hd, -, -, -, ⟨U, hU⟩, ⟨D, hD⟩⟩ := hf.sides
  obtain ⟨m, hm⟩ := exists_int_lt (D / c)
  obtain ⟨n, hn⟩ := exists_int_gt (U / c)
  refine ⟨⟨m, hD _ ((lt_div_iff₀ hc).1 hm).le⟩, ⟨n, ?_⟩⟩
  intro k hk
  by_contra h
  have hkn : (n : ℝ) < k := by exact_mod_cast (lt_of_not_ge h)
  have hu : U ≤ (k : ℝ) * c := ((div_lt_iff₀ hc).1 hn).le.trans (mul_le_mul_of_nonneg_right hkn.le hc.le)
  exact Set.disjoint_left.1 hd (hU _ hu) hk

/-- The integer probe height is monotone in the weak order of proper lines. -/
theorem lowerHeight_le {c : ℝ} (hc : 0 < c) {f g : ℝ → ℂ} (hf : ProperLine f) (hg : ProperLine g)
    (hab : Above f g) : lowerHeight c f ≤ lowerHeight c g := by
  have hfb := lowerProbes_bounds hc hf
  exact le_csSup (lowerProbes_bounds hc hg).2 (Above.down_subset hf hg hab (Int.csSup_mem hfb.1 hfb.2))

/-- Translating a proper line by an integer number of probe spacings adds that integer to
its height. Only the translated range is needed. -/
theorem lowerHeight_translate {c : ℝ} (hc : 0 < c) {f g : ℝ → ℂ} (hf : ProperLine f) (hg : ProperLine g)
    (k : ℤ) (hrange : range g = (fun z => z + (((k : ℝ) * c : ℝ) : ℂ) * Complex.I) '' range f) :
    lowerHeight c g = lowerHeight c f + k := by
  have hb := lowerProbes_bounds hc hf
  have hb' := lowerProbes_bounds hc hg
  have he (j : ℤ) : j + k ∈ lowerProbes c g ↔ j ∈ lowerProbes c f := by
    have h := (sides_translate hf hg hrange ((((j : ℝ) * c : ℝ) : ℂ) * Complex.I)).2
    simpa only [lowerProbes, mem_setOf_eq, Int.cast_add, add_mul, Complex.ofReal_add, Complex.ofReal_mul, add_mul] using h
  have hi : lowerHeight c f + k ∈ lowerProbes c g := (he _).2 (Int.csSup_mem hb.1 hb.2)
  refine le_antisymm (csSup_le hb'.1 fun j hj => ?_) (le_csSup hb'.2 hi)
  have hj' : j - k ∈ lowerProbes c f := (he _).1 (by simpa only [sub_add_cancel] using hj)
  have hle := le_csSup hb.2 hj'
  change j - k ≤ lowerHeight c f at hle
  omega

/-- Rational observations suffice to recover a Borel integer height, correct on all proper
lines. -/
theorem exists_measurable_lowerHeight {Ω : Type} [MeasurableSpace Ω] {c : ℝ} (hc : 0 < c)
    (f : Ω → ℝ → ℂ) (hm : ∀ q : ℚ, Measurable fun ω => f ω q) :
    ∃ M : Ω → ℤ, Measurable M ∧ ∀ ω, ProperLine (f ω) → M ω = lowerHeight c (f ω) := by
  classical
  choose E hE he using fun j : ℤ => exists_measurableSet_mem_downSet hm
    (show Measurable (fun _ : Ω => (((j : ℝ) * c : ℝ) : ℂ) * Complex.I) from measurable_const)
  let G : ℤ → Set Ω := fun j => E j ∩ ⋂ k : ℤ, if j < k then (E k)ᶜ else univ
  have hG (j : ℤ) : MeasurableSet (G j) := (hE j).inter (MeasurableSet.iInter fun k => by
    split_ifs <;> first | exact (hE k).compl | exact MeasurableSet.univ)
  have hdis (ω : Ω) (j k : ℤ) (hj : ω ∈ G j) (hk : ω ∈ G k) : j = k := by
    rcases lt_trichotomy j k with hjk | rfl | hkj
    · have hn := mem_iInter.1 hj.2 k
      simp only [if_pos hjk, mem_compl_iff] at hn
      exact False.elim (hn hk.1)
    · rfl
    · have hn := mem_iInter.1 hk.2 j
      simp only [if_pos hkj, mem_compl_iff] at hn
      exact False.elim (hn hj.1)
  let U := ⋃ j : ℤ, G j
  have hUm : MeasurableSet U := MeasurableSet.iUnion hG
  let M (ω : Ω) : ℤ := if h : ω ∈ U then Classical.choose (mem_iUnion.1 h) else 0
  have hm' (j : ℤ) : MeasurableSet {ω | M ω = j} := by
    have heq : {ω | M ω = j} = G j ∪ (if j = 0 then Uᶜ else ∅) := by
      ext ω
      by_cases hω : ω ∈ U
      · have hmem : ω ∈ G (Classical.choose (mem_iUnion.1 hω)) := Classical.choose_spec (mem_iUnion.1 hω)
        simp only [mem_setOf_eq, M, dif_pos hω, mem_union]
        have hn : ω ∉ (if j = 0 then Uᶜ else ∅) := by split_ifs <;> simp [hω]
        simp only [hn, or_false]
        exact ⟨fun h => h ▸ hmem, fun h => hdis ω _ _ hmem h⟩
      · have hn : ω ∉ G j := fun h => hω (mem_iUnion.2 ⟨j, h⟩)
        by_cases hj : j = 0 <;> simp [M, hω, hn, hj, eq_comm]
    rw [heq]
    exact (hG j).union (by split_ifs <;> first | exact hUm.compl | exact MeasurableSet.empty)
  refine ⟨M, measurable_to_countable' hm', ?_⟩
  intro ω hf
  let j := lowerHeight c (f ω)
  have hfb := lowerProbes_bounds hc hf
  have hj : ω ∈ G j := by
    refine ⟨(he j ω hf).2 (Int.csSup_mem hfb.1 hfb.2), mem_iInter.2 fun k => ?_⟩
    by_cases hk : j < k
    · simp only [if_pos hk, mem_compl_iff]
      intro h
      have hb := le_csSup hfb.2 ((he k ω hf).1 h)
      exact hk.not_ge hb
    · simp [hk]
  have hω : ω ∈ U := mem_iUnion.2 ⟨j, hj⟩
  change M ω = j
  simp only [M, dif_pos hω]
  exact hdis ω _ _ (Classical.choose_spec (mem_iUnion.1 hω)) hj

end IGBlueprint.Lib.N29_2
