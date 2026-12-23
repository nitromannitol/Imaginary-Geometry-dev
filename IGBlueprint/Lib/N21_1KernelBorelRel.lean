import IGBlueprint.Lib.N21_1ParamWordAt
import IGBlueprint.Lib.N21_1PartsWord

/-!
# Node 21.1, Fact 1: the solution relation is jointly Borel in the word and the code

For words of a fixed length `N` the relation `codeSolves q μ (paramWord N u) c` is Borel in the pair
`(u, c)`. The only new point against `measurable_codeSolves` is the killing test, where the angles,
the turns and the weights now vary.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1KernelBorel

open InteractingSLE.Sec2.Assembly (dyad exists_dyad_btwn)
open IGBlueprint.Lib.N21_1Pair

variable {N : ℕ}

/-- The exact contact pattern `G` at the level `e`, with margin `d` for the other labels. -/
def paramScore (G : Finset (Fin N)) (e d : ℝ) (p : ParamWord N × RadialCode) (t : ℝ≥0) : ℝ :=
  ∑ i : Fin N, if i ∈ G then |paramGap i p t - e| else max 0 (d - |paramGap i p t - e|)

theorem paramScore_nonneg (G : Finset (Fin N)) (e d : ℝ) (p : ParamWord N × RadialCode) (t : ℝ≥0) :
    0 ≤ paramScore G e d p t :=
  Finset.sum_nonneg fun i _ => by split_ifs <;> positivity

theorem paramScore_zero_iff (G : Finset (Fin N)) (e d : ℝ) (p : ParamWord N × RadialCode) (t : ℝ≥0) :
    paramScore G e d p t = 0 ↔
      (∀ i ∈ G, paramGap i p t = e) ∧ ∀ i ∉ G, d ≤ |paramGap i p t - e| := by
  unfold paramScore
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by split_ifs <;> positivity)]
  constructor
  · intro h
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have hh := h i (Finset.mem_univ i)
      simpa only [hi, ite_true, abs_eq_zero, sub_eq_zero] using hh
    · have hh := h i (Finset.mem_univ i)
      simp only [hi, ite_false] at hh
      exact sub_nonpos.1 ((le_max_right _ _).trans_eq hh)
  · rintro ⟨h, h'⟩ i _
    by_cases hi : i ∈ G
    · simp [hi, h i hi]
    · simp [hi, max_eq_left (sub_nonpos.2 (h' i hi))]

theorem continuous_paramScore (G : Finset (Fin N)) (e d : ℝ) (p : ParamWord N × RadialCode) :
    Continuous (paramScore G e d p) := by
  unfold paramScore
  refine continuous_finsetSum _ fun i _ => ?_
  have hg := continuous_paramGap i p
  by_cases hi : i ∈ G
  · simp only [hi, ite_true]; exact (hg.sub continuous_const).abs
  · simp only [hi, ite_false]
    exact continuous_const.max (continuous_const.sub (hg.sub continuous_const).abs)

theorem measurable_paramScore (G : Finset (Fin N)) (e d : ℝ) (t : ℝ≥0) :
    Measurable fun p : ParamWord N × RadialCode => paramScore G e d p t := by
  unfold paramScore
  refine Finset.measurable_sum _ fun i _ => ?_
  have hg : Measurable fun p : ParamWord N × RadialCode => |paramGap i p t - e| :=
    continuous_abs.measurable.comp
      (((measurable_paramGap i).comp (measurable_id.prodMk measurable_const)).sub_const e)
  by_cases hi : i ∈ G
  · simp only [hi, ite_true]; exact hg
  · simp only [hi, ite_false]; exact measurable_const.max (measurable_const.sub hg)

/-- The contact mass at a cut, in fixed labels. -/
theorem paramCut_atGap (u : ParamWord N) (c : RadialCode) (t : ℝ≥0) (e : ℝ) :
    ((decodeRadial c).atCut (paramWord N u) t).atGap e =
      ∑ i ∈ Finset.univ.filter (fun i : Fin N => paramGap i (u, c) t = e), (u.2 i).2.1 := by
  rw [cut_atGap_sum, ← Equiv.sum_comp (paramLabel u), Finset.sum_filter]
  simp only [paramGap_eq, paramLabel_ρ]

/-- The excluded labels stay at a positive distance from the level. -/
theorem param_margin (G : Finset (Fin N)) (p : ParamWord N × RadialCode) (t : ℝ≥0) (e : ℝ)
    (h : ∀ i ∉ G, paramGap i p t ≠ e) :
    ∃ n : ℕ, ∀ i ∉ G, 1/((n : ℝ)+1) ≤ |paramGap i p t - e| := by
  have hi (i : Fin N) : ∃ n : ℕ, i ∉ G → 1/((n : ℝ)+1) ≤ |paramGap i p t - e| := by
    by_cases hG : i ∈ G
    · exact ⟨0, fun h => (h hG).elim⟩
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.2 (sub_ne_zero.2 (h i hG)))
      exact ⟨n, fun _ => hn.le⟩
  choose n hn using hi
  refine ⟨Finset.univ.sup n, fun i hG => (one_div_le_one_div_of_le (by positivity) ?_).trans (hn i hG)⟩
  have : n i ≤ Finset.univ.sup n := Finset.le_sup (Finset.mem_univ i)
  have : (n i : ℝ) ≤ (Finset.univ.sup n : ℕ) := by exact_mod_cast this
  linarith

/-- An earlier threshold contact is a Borel event in the word and the code together. -/
theorem measurable_param_early_atGap (e : ℝ) :
    Measurable fun p : ParamWord N × RadialCode => ∃ t : ℝ≥0, (t : ℝ≥0∞) < p.2.2.2 ∧
      ((decodeRadial p.2).atCut (paramWord N p.1) t).atGap e ≤ -2 := by
  have he (p : ParamWord N × RadialCode) : (∃ t : ℝ≥0, (t : ℝ≥0∞) < p.2.2.2 ∧
      ((decodeRadial p.2).atCut (paramWord N p.1) t).atGap e ≤ -2) ↔
      ∃ j k : ℕ, (dyad j k : ℝ≥0∞) < p.2.2.2 ∧ ∃ G : Finset (Fin N),
        (∑ i ∈ G, (p.1.2 i).2.1) ≤ -2 ∧
          ∃ n : ℕ, ∃ t ≤ dyad j k, paramScore G e (1/((n : ℝ)+1)) p t = 0 := by
    constructor
    · rintro ⟨t, ht, hkill⟩
      obtain ⟨j, k, htd, hd⟩ := exists_dyad_btwn ht
      rw [paramCut_atGap] at hkill
      obtain ⟨n, hn⟩ := param_margin (Finset.univ.filter fun i : Fin N => paramGap i p t = e) p t e
        (fun i hi h => hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩))
      exact ⟨j, k, hd, _, hkill, n, t, htd.le,
        (paramScore_zero_iff _ _ _ _ _).2 ⟨fun i hi => (Finset.mem_filter.1 hi).2, hn⟩⟩
    · rintro ⟨j, k, hdk, G, hG, n, t, ht, hzero⟩
      obtain ⟨h1, h2⟩ := (paramScore_zero_iff _ _ _ _ _).1 hzero
      refine ⟨t, (ENNReal.coe_le_coe.2 ht).trans_lt hdk, ?_⟩
      rw [paramCut_atGap]
      have hGe : (Finset.univ.filter fun i : Fin N => paramGap i (p.1, p.2) t = e) = G := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun hi => ?_, h1 i⟩
        by_contra hn
        have hh := h2 i hn
        change paramGap i p t = e at hi
        rw [hi, sub_self, abs_zero] at hh
        exact (not_le_of_gt (by positivity : 0 < 1/((n : ℝ)+1))) hh
      rw [hGe]; exact hG
  rw [funext fun p => propext (he p)]
  refine Measurable.exists fun j => Measurable.exists fun k =>
    (measurableSet_setOfPred.1 (measurableSet_lt measurable_const measurable_snd.snd.snd)).and
      (Measurable.exists fun G => Measurable.and ?_ (Measurable.exists fun n => ?_))
  · exact measurableSet_setOfPred.1 (measurableSet_le (Finset.measurable_sum _ fun i _ =>
      ((measurable_pi_apply i).comp measurable_fst.snd).snd.fst) measurable_const)
  · exact measurableSet_setOfPred.1 (measurableSet_exists_zero_on (measurable_paramScore G e _)
      (continuous_paramScore G e _) (paramScore_nonneg G e _) (dyad j k))

theorem measurable_param_early_killed :
    Measurable fun p : ParamWord N × RadialCode => ∃ t : ℝ≥0, (t : ℝ≥0∞) < p.2.2.2 ∧
      ((decodeRadial p.2).atCut (paramWord N p.1) t).killed := by
  have h := (measurable_param_early_atGap (N := N) 0).or (measurable_param_early_atGap (2*π))
  refine (congrArg Measurable (funext fun p => propext ?_)).mp h
  simp only [CircleWord.killed, and_or_left, exists_or]

/-- The cut of a word of length `N` at a measurable time is a Borel word. -/
theorem measurable_paramCut {T : ParamWord N × RadialCode → ℝ≥0} (hT : Measurable T) :
    Measurable fun p : ParamWord N × RadialCode => (decodeRadial p.2).atCut (paramWord N p.1) (T p) := by
  have he (p : ParamWord N × RadialCode) : (decodeRadial p.2).atCut (paramWord N p.1) (T p) =
      paramWord N ((decodeRadial p.2).W (T p),
        fun i => ((decodeRadial p.2).V i.val (T p), (p.1.2 i).2.1, (p.1.2 i).2.2)) := by
    refine congrArg (CircleWord.mk _) (List.ext_getElem (by simp) fun n h₁ h₂ => ?_)
    have hn : n < N := by simpa using h₂
    simp only [List.getElem_ofFn]
    exact Prod.ext rfl (Prod.ext (paramLabel_ρ p.1 ⟨n, hn⟩) (paramLabel_turns p.1 ⟨n, hn⟩))
  rw [funext he]
  refine (measurable_paramWord N).comp
    ((measurable_decodeRadial_W.comp (measurable_snd.prodMk hT)).prodMk (measurable_pi_iff.2 fun i => ?_))
  have hi : Measurable fun p : ParamWord N × RadialCode => p.1.2 i :=
    (measurable_pi_apply i).comp measurable_fst.snd
  exact ((measurable_decodeRadial_V i.val).comp (measurable_snd.prodMk hT)).prodMk hi.snd

/-- **The solution relation is Borel in the word and the code together.** -/
theorem measurable_param_codeSolves (q μ : ℝ) :
    Measurable fun p : ParamWord N × RadialExperimentCode => codeSolves q μ (paramWord N p.1) p.2 := by
  have hl : Measurable fun p : ParamWord N × RadialExperimentCode => p.2.2.2.2 :=
    measurable_snd.snd.snd.snd
  have hL := ENNReal.measurable_toNNReal.comp hl
  have hn : Measurable fun p : ParamWord N × RadialExperimentCode => p.2.2.2.2 ≠ ⊤ :=
    measurableSet_setOfPred.1 ((measurableSet_eq_fun hl measurable_const).compl)
  have hr : Measurable fun p : ParamWord N × RadialExperimentCode => (p.1, p.2.2) :=
    measurable_fst.prodMk measurable_snd.snd
  have hf : Measurable fun p : ParamWord N × RadialExperimentCode =>
      codeFrozen (paramWord N p.1) p.2.2 := by
    have he (p : ParamWord N × RadialExperimentCode) :
        codeFrozen (paramWord N p.1) p.2.2 = codeFrozen (paramWord N 0) p.2.2 := by
      simp only [codeFrozen, paramWord_length]
    rw [funext he]
    exact (measurable_codeFrozen _).comp measurable_snd.snd
  have hk : Measurable fun p : ParamWord N × RadialExperimentCode =>
      ((decodeRadial p.2.2).atCut (paramWord N p.1) p.2.2.2.2.toNNReal).killed :=
    (measurableSet_setOfPred.1 N21_1Parts.measurableSet_killed).comp
      ((measurable_paramCut (ENNReal.measurable_toNNReal.comp measurable_snd.snd.snd)).comp hr)
  unfold codeSolves
  exact hf.and ((Measurable.forall fun j => Measurable.forall fun k =>
      (measurableSet_setOfPred.1 (measurableSet_lt measurable_const hl)).imp
        (measurable_paramCodeAt q μ (measurable_const (a := dyad j k)))).and
    ((hn.imp (measurable_paramCodeAt q μ hL)).and
      ((measurable_param_early_killed.comp hr).not.and (hn.imp hk))))

end IGBlueprint.Lib.N21_1KernelBorel
