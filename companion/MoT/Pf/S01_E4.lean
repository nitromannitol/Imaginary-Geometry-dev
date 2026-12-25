import QuantumZipper.Proofs.Probability.Williams.Markov

/-!
# 1.E4: reflection at the running minimum

`B - min B` has the finite dimensional laws of `|B|`. Route: the reflection principle (from the
strong Markov property at the hitting time of a level); the two processes are Markov with the same
kernel `x ↦ law |x + B_h|`; induction on the finite set of times.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace MoT.Pf.S01_E4

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {b : ℝ≥0 → Ω → ℝ}

/-! ### Running supremum and infimum -/

instance : Nonempty (Icc (0 : ℝ≥0) 1) := ⟨⟨0, le_rfl, zero_le_one⟩⟩

/-- A dense sequence of `[0, 1]`. -/
noncomputable def u (n : ℕ) : ℝ≥0 := (TopologicalSpace.denseSeq (Icc (0 : ℝ≥0) 1) n).1

noncomputable def supTo (f : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ := sSup (f '' Icc 0 t)

noncomputable def infTo (f : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ := sInf (f '' Icc 0 t)

lemma u_le (n : ℕ) : u n ≤ 1 := (TopologicalSpace.denseSeq (Icc (0 : ℝ≥0) 1) n).2.2

lemma mul_u_le (t : ℝ≥0) (n : ℕ) : t * u n ≤ t := mul_le_of_le_one_right zero_le (u_le n)

lemma bddA {f : ℝ≥0 → ℝ} (hf : Continuous f) (t : ℝ≥0) : BddAbove (f '' Icc 0 t) :=
  (isCompact_Icc.image hf).bddAbove

lemma bddB {f : ℝ≥0 → ℝ} (hf : Continuous f) (t : ℝ≥0) : BddBelow (f '' Icc 0 t) :=
  (isCompact_Icc.image hf).bddBelow

lemma neIm (f : ℝ≥0 → ℝ) (t : ℝ≥0) : (f '' Icc 0 t).Nonempty :=
  (nonempty_Icc.2 zero_le).image f

lemma supTo_eq_iSup {f : ℝ≥0 → ℝ} (hf : Continuous f) (t : ℝ≥0) :
    supTo f t = ⨆ n, f (t * u n) := by
  have hmem : ∀ n, f (t * u n) ∈ f '' Icc 0 t := fun n =>
    mem_image_of_mem f ⟨zero_le, mul_u_le t n⟩
  have hb : BddAbove (range fun n => f (t * u n)) := (bddA hf t).mono (range_subset_iff.2 hmem)
  refine le_antisymm (csSup_le (neIm f t) ?_) (ciSup_le fun n => le_csSup (bddA hf t) (hmem n))
  rintro _ ⟨x, hx, rfl⟩
  have key : ∀ y : Icc (0 : ℝ≥0) 1, f (t * y.1) ≤ ⨆ n, f (t * u n) := fun y =>
    (TopologicalSpace.denseRange_denseSeq (Icc (0 : ℝ≥0) 1)).induction_on
      (p := fun y => f (t * y.1) ≤ ⨆ n, f (t * u n)) y
      (isClosed_le (by fun_prop) continuous_const) (fun n => le_ciSup hb n)
  have hxt : x / t ∈ Icc (0 : ℝ≥0) 1 := ⟨zero_le, div_le_one_of_le₀ hx.2 zero_le⟩
  have htx : t * (x / t) = x := by
    rcases eq_or_ne t 0 with h | h
    · have : x = 0 := le_antisymm (h ▸ hx.2) zero_le
      simp [h, this]
    · rw [mul_div_cancel₀ _ h]
  simpa [htx] using key ⟨x / t, hxt⟩

lemma infTo_eq_neg (f : ℝ≥0 → ℝ) (t : ℝ≥0) : infTo f t = -supTo (fun s => -f s) t := by
  have : -(f '' Icc 0 t) = (fun s => -f s) '' Icc 0 t := by
    rw [← image_neg_eq_neg, image_image]
  rw [infTo, supTo, Real.sInf_def, this]

lemma infTo_eq_iInf {f : ℝ≥0 → ℝ} (hf : Continuous f) (t : ℝ≥0) :
    infTo f t = ⨅ n, f (t * u n) := by
  have hmem : ∀ n, f (t * u n) ∈ f '' Icc 0 t := fun n =>
    mem_image_of_mem f ⟨zero_le, mul_u_le t n⟩
  have hb : BddBelow (range fun n => f (t * u n)) := (bddB hf t).mono (range_subset_iff.2 hmem)
  refine le_antisymm (le_ciInf fun n => csInf_le (bddB hf t) (hmem n)) ?_
  rw [infTo_eq_neg, le_neg, supTo_eq_iSup (f := fun s => -f s) hf.neg]
  exact ciSup_le fun n => neg_le_neg (ciInf_le hb n)

lemma measurable_supTo (hbc : ∀ ω, Continuous (b · ω)) (hbm : ∀ t, Measurable (b t)) (t : ℝ≥0) :
    Measurable fun ω => supTo (b · ω) t := by
  simp_rw [supTo_eq_iSup (hbc _)]
  exact Measurable.iSup fun n => hbm _

/-- One step of the running minimum: the deterministic identity behind the Markov property. -/
lemma refl_step {f : ℝ≥0 → ℝ} (hf : Continuous f) (t h : ℝ≥0) :
    f (t + h) - infTo f (t + h) =
      max ((f t - infTo f t) + (f (t + h) - f t))
        (supTo (fun s => (f (t + max s h) - f t) - (f (t + (h - min s h)) - f t)) h) := by
  set W : ℝ≥0 → ℝ := fun s => f (t + s) - f t with hW
  have hWc : Continuous W := by rw [hW]; fun_prop
  have h1 : infTo f (t + h) = min (infTo f t) (f t + infTo W h) := by
    have hu : Icc (0 : ℝ≥0) (t + h) = Icc 0 t ∪ Icc t (t + h) :=
      (Icc_union_Icc_eq_Icc zero_le le_self_add).symm
    have hs : Icc t (t + h) = (fun s => t + s) '' Icc 0 h := by
      rw [image_const_add_Icc, add_zero]
    have hi : f '' Icc t (t + h) = (fun y => f t + y) '' (W '' Icc 0 h) := by
      rw [hs, image_image, image_image]
      exact image_congr fun s _ => by simp [hW]
    have hne : (f '' Icc t (t + h)).Nonempty := (nonempty_Icc.2 le_self_add).image f
    have h2 : sInf (f '' Icc t (t + h)) = f t + infTo W h := by
      rw [hi]
      exact ((OrderIso.addLeft (f t)).map_csInf' (neIm W h) (bddB hWc h)).symm
    rw [infTo, hu, image_union, csInf_union (bddB hf t) (neIm f t)
      (isCompact_Icc.image hf).bddBelow hne, h2]
    rfl
  have h3 : supTo (fun s => W (max s h) - W (h - min s h)) h = W h - infTo W h := by
    have himg : (fun s => W (max s h) - W (h - min s h)) '' Icc 0 h
        = (fun y => W h - y) '' (W '' Icc 0 h) := by
      rw [image_image]
      apply Subset.antisymm
      · rintro _ ⟨s, hs, rfl⟩
        refine ⟨h - s, ⟨zero_le, tsub_le_self⟩, ?_⟩
        simp [max_eq_right hs.2, min_eq_left hs.2]
      · rintro _ ⟨s, hs, rfl⟩
        refine ⟨h - s, ⟨zero_le, tsub_le_self⟩, ?_⟩
        simp [tsub_tsub_cancel_of_le hs.2]
    have hbd : BddAbove ((fun y => W h - y) '' (W '' Icc 0 h)) := by
      rw [image_image]
      exact (isCompact_Icc.image (continuous_const.sub hWc)).bddAbove
    rw [supTo, himg]
    refine le_antisymm (csSup_le ((neIm W h).image _) ?_) ?_
    · rintro _ ⟨y, hy, rfl⟩
      exact sub_le_sub_left (csInf_le (bddB hWc h) hy) _
    · refine sub_le_comm.1 (le_csInf (neIm W h) fun y hy => sub_le_comm.1 ?_)
      exact le_csSup hbd (mem_image_of_mem (fun y => W h - y) hy)
  change f (t + h) - infTo f (t + h) =
    max ((f t - infTo f t) + W h) (supTo (fun s => W (max s h) - W (h - min s h)) h)
  have hWh : f (t + h) = f t + W h := by simp [hW]
  rw [h1, h3, hWh]
  rcases le_total (infTo f t) (f t + infTo W h) with h4 | h4
  · rw [min_eq_left h4, max_eq_left (by linarith)]; ring
  · rw [min_eq_right h4, max_eq_right (by linarith)]; ring

/-! ### Laws -/

lemma map_path_eq {c : ℝ≥0 → Ω → ℝ} (hb : IsPreBrownianReal b P) (hc : IsPreBrownianReal c P)
    (hbm : ∀ t, Measurable (b t)) (hcm : ∀ t, Measurable (c t)) :
    P.map (fun ω t => b t ω) = P.map (fun ω t => c t ω) := by
  have : IsProbabilityMeasure P := hb.isGaussianProcess.isProbabilityMeasure
  have key : ∀ d : ℝ≥0 → Ω → ℝ, IsPreBrownianReal d P → (∀ t, Measurable (d t)) →
      IsProjectiveLimit (P.map fun ω t => d t ω) BrownianReal.projectiveFamily := by
    intro d hd hdm I
    rw [Measure.map_map (Finset.measurable_restrict I) (measurable_pi_iff.2 hdm)]
    exact (hd.hasLaw I).map_eq
  exact (key b hb hbm).unique (key c hc hcm)

lemma ae_ne_eval (hb : IsPreBrownianReal b P) (h : ℝ≥0) {a : ℝ} (ha : a ≠ 0) :
    ∀ᵐ ω ∂P, b h ω ≠ a := by
  have h0 : gaussianReal 0 h {a} = 0 := by
    rcases eq_or_ne h 0 with hh | hh
    · rw [hh, gaussianReal_zero_var, Measure.dirac_apply' _ (measurableSet_singleton a)]
      simp [Ne.symm ha]
    · have := nullSingletonClass_gaussianReal (μ := 0) hh
      exact measure_singleton a
  have hl := hb.hasLaw_eval h
  rw [ae_iff]
  have : {ω | ¬ b h ω ≠ a} = b h ⁻¹' {a} := by ext ω; simp
  rw [this, ← Measure.map_apply_of_aemeasurable hl.aemeasurable (measurableSet_singleton a),
    hl.map_eq, h0]

/-! ### The reflection principle -/

/-- Value of a path at time `h - s`, measurably in `(s, path)`. -/
noncomputable def evalAt (h : ℝ≥0) (q : ℝ≥0 × (ℝ≥0 → ℝ)) : ℝ :=
  limsup (fun n : ℕ => q.2 ((⌈(h - q.1) * 2 ^ n⌉₊ : ℝ≥0) / 2 ^ n)) atTop

lemma measurable_evalAt (h : ℝ≥0) : Measurable (evalAt h) := by
  refine Measurable.limsup fun n => ?_
  have h1 : Measurable fun q : ℕ × (ℝ≥0 → ℝ) => q.2 ((q.1 : ℝ≥0) / 2 ^ n) :=
    measurable_from_prod_countable_right fun k => measurable_pi_apply ((k : ℝ≥0) / 2 ^ n)
  have h2 : Measurable fun q : ℝ≥0 × (ℝ≥0 → ℝ) => ⌈(h - q.1) * 2 ^ n⌉₊ :=
    Nat.measurable_ceil.comp ((measurable_const.sub measurable_fst).mul_const _)
  exact h1.comp (h2.prodMk measurable_snd)

lemma evalAt_eq (h s : ℝ≥0) {w : ℝ≥0 → ℝ} (hw : Continuous w) : evalAt h (s, w) = w (h - s) := by
  have h1 : Tendsto (fun n : ℕ => (⌈(h - s) * 2 ^ n⌉₊ : ℝ≥0) / 2 ^ n) atTop (𝓝 (h - s)) := by
    have h2 : Tendsto (fun n : ℕ => (h - s) + (1 / 2 : ℝ≥0) ^ n) atTop (𝓝 (h - s)) := by
      have h3 := (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
        (show (1 / 2 : ℝ≥0) < 1 by norm_num)).const_add (h - s)
      rwa [add_zero] at h3
    have h2n : ∀ n : ℕ, (0 : ℝ≥0) < 2 ^ n := fun n => pow_pos two_pos n
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun n => ?_)
      (fun n => ?_)
    · exact (le_div_iff₀ (h2n n)).2 (Nat.le_ceil _)
    · refine (div_le_iff₀ (h2n n)).2 ?_
      rw [add_mul, ← mul_pow, one_div, inv_mul_cancel₀ (two_ne_zero : (2 : ℝ≥0) ≠ 0), one_pow]
      exact (Nat.ceil_lt_add_one zero_le).le
  exact ((hw.tendsto _).comp h1).limsup_eq

lemma indep_past (hb : IsPreBrownianReal b P) (hbm : ∀ t, Measurable (b t)) (t : ℝ≥0) :
    Indep (QuantumZipper.Williams.pastFilt b hbm t)
      (MeasurableSpace.comap (QuantumZipper.StrongMarkov.smPath b (fun _ => t))
        MeasurableSpace.pi) P :=
  ((IndepFun_iff_Indep _ _ _).1 (hb.indepFun_shift t)).symm

theorem prob_reflect (hb : IsPreBrownianReal b P) (hbc : ∀ ω, Continuous (b · ω))
    (hbm : ∀ t, Measurable (b t)) (h : ℝ≥0) {a c : ℝ} (ha : 0 < a) (hc : c ≤ a) :
    P {ω | a ≤ supTo (b · ω) h ∧ b h ω < c} = P {ω | 2 * a - c < b h ω} := by
  have : IsProbabilityMeasure P := hb.isGaussianProcess.isProbabilityMeasure
  set T : Ω → ℝ≥0 := fun ω => hittingBtwn b {a} 0 h ω with hTdef
  have hAd : Adapted (QuantumZipper.Williams.pastFilt b hbm) b := fun t => by
    have h1 : Measurable[MeasurableSpace.comap (fun ω (r : Iic t) => b r ω) MeasurableSpace.pi]
        (fun ω (r : Iic t) => b r ω) := comap_measurable _
    exact (measurable_pi_apply (⟨t, self_mem_Iic⟩ : Iic t)).comp h1
  have hT : IsStoppingTime (QuantumZipper.Williams.pastFilt b hbm)
      (fun ω => (T ω : WithTop ℝ≥0)) :=
    QuantumZipper.ItoLite.isStoppingTime_hittingBtwn_of_isClosed hAd hbc isClosed_singleton h
  have hTF : Measurable[hT.measurableSpace] T := by
    have h1 := WithTop.measurable_untopA.comp hT.measurable
    exact h1
  have hTm : Measurable T := hTF.mono hT.measurableSpace_le le_rfl
  set W := QuantumZipper.StrongMarkov.smPath b T with hWdef
  have hWm : Measurable W := QuantumZipper.StrongMarkov.measurable_smPath hbc hbm hTm
  have hind : IndepFun T W P :=
    QuantumZipper.StrongMarkov.indepFun_smPath hb hbc hbm (indep_past hb hbm) hT hTF
  have hpm : Measurable (fun ω t => b t ω) := measurable_pi_iff.2 hbm
  have hWlaw : P.map W = P.map (fun ω t => b t ω) := by
    have h1 := QuantumZipper.StrongMarkov.map_restrict_smPath_eq hb hbc hbm (indep_past hb hbm)
      hT (@MeasurableSet.univ Ω hT.measurableSpace)
    rwa [Measure.restrict_univ, measure_univ, one_smul] at h1
  have hneg : P.map (fun ω => -W ω) = P.map W := by
    have h1 : P.map (fun ω => -W ω) = (P.map W).map Neg.neg :=
      (Measure.map_map measurable_neg hWm).symm
    have h2 : (P.map (fun ω t => b t ω)).map Neg.neg = P.map (fun ω t => (-b) t ω) :=
      Measure.map_map measurable_neg hpm
    rw [h1, hWlaw, h2]
    exact map_path_eq hb.neg hb (fun t => (hbm t).neg) hbm
  have hjoint : P.map (fun ω => (T ω, -W ω)) = P.map (fun ω => (T ω, W ω)) := by
    have h1 : IndepFun T (fun ω => -W ω) P := hind.comp measurable_id measurable_neg
    have hWn : Measurable (fun ω => -W ω) := measurable_neg.comp hWm
    rw [(indepFun_iff_map_prod_eq_prod_map_map hTm.aemeasurable hWn.aemeasurable).1 h1,
      (indepFun_iff_map_prod_eq_prod_map_map hTm.aemeasurable hWm.aemeasurable).1 hind]
    exact congrArg _ hneg
  set S : Set (ℝ≥0 × (ℝ≥0 → ℝ)) := {q | q.1 < h ∧ evalAt h q < c - a} with hSdef
  have hS : MeasurableSet S :=
    (measurableSet_lt measurable_fst measurable_const).inter
      (measurableSet_lt (measurable_evalAt h) measurable_const)
  have hfacts : ∀ᵐ ω ∂P, ((∃ s ∈ Icc 0 h, b s ω = a) ↔ T ω < h) ∧
      (T ω < h → b (T ω) ω = a ∧ evalAt h (T ω, W ω) = b h ω - a ∧
        evalAt h (T ω, -W ω) = -(b h ω - a)) ∧
      (a ≤ supTo (b · ω) h ↔ T ω < h) ∧ (a < b h ω → T ω < h) := by
    filter_upwards [hb.eval_zero_ae_eq_zero, ae_ne_eval hb h ha.ne'] with ω h0 hne
    have hle : T ω ≤ h := hittingBtwn_le ω
    have hmem : (∃ s ∈ Icc 0 h, b s ω = a) → b (T ω) ω = a := by
      intro hex
      have hex' : ∃ j ∈ Icc 0 h, b j ω ∈ ({a} : Set ℝ) := hex
      have hTe : T ω = sInf (Icc 0 h ∩ {i | b i ω ∈ ({a} : Set ℝ)}) := by
        simp only [hTdef, hittingBtwn, ite_eq_left hex']
      have h1 : sInf (Icc 0 h ∩ {i | b i ω ∈ ({a} : Set ℝ)}) ∈
          Icc 0 h ∩ {i | b i ω ∈ ({a} : Set ℝ)} :=
        (isClosed_Icc.inter (isClosed_singleton.preimage (hbc ω))).csInf_mem hex'
          (OrderBot.bddBelow _)
      rw [hTe]; exact h1.2
    have hiff : (∃ s ∈ Icc 0 h, b s ω = a) ↔ T ω < h := by
      constructor
      · intro hex
        refine lt_of_le_of_ne hle fun heq => hne ?_
        rw [← heq]; exact hmem hex
      · intro hlt
        by_contra hex
        have hex' : ¬ ∃ j ∈ Icc 0 h, b j ω ∈ ({a} : Set ℝ) := hex
        have : T ω = h := by simp only [hTdef, hittingBtwn, ite_eq_right hex']
        exact hlt.ne this
    have hivt : ∀ s ≤ h, a ≤ b s ω → ∃ r ∈ Icc 0 h, b r ω = a := by
      intro s hs has
      have h1 : a ∈ Icc (b 0 ω) (b s ω) := ⟨by rw [h0]; exact ha.le, has⟩
      obtain ⟨r, hr, hra⟩ := intermediate_value_Icc (zero_le : 0 ≤ s) (hbc ω).continuousOn h1
      exact ⟨r, ⟨hr.1, hr.2.trans hs⟩, hra⟩
    refine ⟨hiff, fun hlt => ?_, ?_, fun hab => hiff.1 (hivt h le_rfl hab.le)⟩
    · have hbT := hmem (hiff.2 hlt)
      have hWc : Continuous (W ω) := by
        change Continuous fun s => b (T ω + s) ω - b (T ω) ω
        exact ((hbc ω).comp (continuous_const.add continuous_id)).sub continuous_const
      have hWv : W ω (h - T ω) = b h ω - a := by
        change b (T ω + (h - T ω)) ω - b (T ω) ω = b h ω - a
        rw [add_tsub_cancel_of_le hle, hbT]
      refine ⟨hbT, ?_, ?_⟩
      · rw [evalAt_eq h _ hWc, hWv]
      · rw [evalAt_eq h _ hWc.neg, Pi.neg_apply, hWv]
    · rw [← hiff]
      constructor
      · intro has
        obtain ⟨s, hs, hsv⟩ := isCompact_Icc.exists_sSup_image_eq
          (nonempty_Icc.2 (zero_le : 0 ≤ h)) (hbc ω).continuousOn
        exact hivt s hs.2 (has.trans_eq hsv)
      · rintro ⟨s, hs, hsa⟩
        exact le_csSup (bddA (hbc ω) h) ⟨s, hs, hsa⟩
  have hL : P {ω | a ≤ supTo (b · ω) h ∧ b h ω < c} = P ((fun ω => (T ω, W ω)) ⁻¹' S) := by
    refine measure_congr (hfacts.mono fun ω hω => ?_)
    obtain ⟨-, hW', hsup, -⟩ := hω
    refine propext ?_
    change (a ≤ supTo (b · ω) h ∧ b h ω < c) ↔ (T ω < h ∧ evalAt h (T ω, W ω) < c - a)
    rw [hsup]
    refine and_congr_right fun hlt => ?_
    rw [(hW' hlt).2.1, sub_lt_sub_iff_right]
  have hR : P {ω | 2 * a - c < b h ω} = P ((fun ω => (T ω, -W ω)) ⁻¹' S) := by
    refine measure_congr (hfacts.mono fun ω hω => ?_)
    obtain ⟨-, hW', -, hab⟩ := hω
    refine propext ?_
    change 2 * a - c < b h ω ↔ (T ω < h ∧ evalAt h (T ω, -W ω) < c - a)
    constructor
    · intro h2
      have hlt := hab (by linarith)
      refine ⟨hlt, ?_⟩
      rw [(hW' hlt).2.2]; linarith
    · rintro ⟨hlt, h2⟩
      rw [(hW' hlt).2.2] at h2; linarith
  have hWn : Measurable (fun ω => -W ω) := measurable_neg.comp hWm
  rw [hL, hR, ← Measure.map_apply (hTm.prodMk hWm) hS,
    ← Measure.map_apply (hTm.prodMk hWn) hS, hjoint]

/-! ### The kernel -/

/-- For `x ≥ 0`, `max (x + B_h) (max_{[0,h]} B)` has the law of `|x + B_h|`. -/
theorem map_max_eq (hb : IsPreBrownianReal b P) (hbc : ∀ ω, Continuous (b · ω))
    (hbm : ∀ t, Measurable (b t)) (h : ℝ≥0) {x : ℝ} (hx : 0 ≤ x) :
    P.map (fun ω => max (x + b h ω) (supTo (b · ω) h)) = P.map (fun ω => |x + b h ω|) := by
  have : IsProbabilityMeasure P := hb.isGaussianProcess.isProbabilityMeasure
  have hMm := measurable_supTo hbc hbm h
  have hm1 : Measurable fun ω => max (x + b h ω) (supTo (b · ω) h) :=
    ((hbm h).const_add x).max hMm
  have hm2 : Measurable fun ω => |x + b h ω| := continuous_abs.measurable.comp ((hbm h).const_add x)
  have := Measure.isFiniteMeasure_map P (fun ω => max (x + b h ω) (supTo (b · ω) h))
  refine Measure.ext_of_Ici _ _ fun a => ?_
  rw [Measure.map_apply hm1 measurableSet_Ici, Measure.map_apply hm2 measurableSet_Ici]
  rcases le_or_gt a 0 with ha | ha
  · refine measure_congr (hb.eval_zero_ae_eq_zero.mono fun ω h0 => propext ?_)
    have h1 : b 0 ω ≤ supTo (b · ω) h :=
      le_csSup (bddA (hbc ω) h) ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩
    have h2 : a ≤ supTo (b · ω) h := ha.trans (h0 ▸ h1)
    exact iff_of_true (le_max_of_le_right h2) (ha.trans (abs_nonneg _))
  set c := a - x with hc
  have hca : c ≤ a := by linarith
  set A : Set Ω := {ω | a ≤ supTo (b · ω) h} with hA
  set B : Set Ω := {ω | c ≤ b h ω} with hB
  have hAm : MeasurableSet A := measurableSet_le measurable_const hMm
  have hBm : MeasurableSet B := measurableSet_le measurable_const (hbm h)
  have e1 : (fun ω => max (x + b h ω) (supTo (b · ω) h)) ⁻¹' Ici a = A ∪ (B \ A) := by
    ext ω
    have : a ≤ x + b h ω ↔ ω ∈ B := by
      change a ≤ x + b h ω ↔ a - x ≤ b h ω
      exact sub_le_iff_le_add'.symm
    rw [union_sdiff_self, mem_preimage, mem_Ici, le_max_iff, this, or_comm]
    rfl
  have e2 : (fun ω => |x + b h ω|) ⁻¹' Ici a = B ∪ {ω | b h ω ≤ -(a + x)} := by
    ext ω
    rw [mem_preimage, mem_Ici, le_abs, mem_union]
    refine or_congr ?_ ?_
    · change a ≤ x + b h ω ↔ a - x ≤ b h ω
      exact sub_le_iff_le_add'.symm
    · change a ≤ -(x + b h ω) ↔ b h ω ≤ -(a + x)
      constructor <;> intro h1 <;> linarith
  have hd2 : Disjoint B {ω | b h ω ≤ -(a + x)} := by
    refine disjoint_left.2 fun ω h1 h2 => ?_
    have h1' : a - x ≤ b h ω := h1
    have h2' : b h ω ≤ -(a + x) := h2
    linarith
  have hsym : P {ω | b h ω ≤ -(a + x)} = P {ω | a + x < b h ω} := by
    have hl := hb.hasLaw_eval h
    have h1 : P {ω | b h ω ≤ -(a + x)} = gaussianReal 0 h (Iic (-(a + x))) := by
      rw [← hl.map_eq, Measure.map_apply (hbm h) measurableSet_Iic]; rfl
    have h2 : gaussianReal 0 h (Iic (-(a + x))) = gaussianReal 0 h (Ici (a + x)) := by
      have h3 : (gaussianReal 0 h).map (fun y => -y) = gaussianReal 0 h := by
        rw [gaussianReal_map_neg, neg_zero]
      conv_lhs => rw [← h3]
      rw [Measure.map_apply measurable_neg measurableSet_Iic]
      congr 1
      ext y
      simp
    have h4 : gaussianReal 0 h (Ici (a + x)) = P {ω | a + x ≤ b h ω} := by
      rw [← hl.map_eq, Measure.map_apply (hbm h) measurableSet_Ici]; rfl
    rw [h1, h2, h4]
    refine measure_congr ((ae_ne_eval hb h (by linarith : a + x ≠ 0)).mono fun ω hne => ?_)
    change (a + x ≤ b h ω) = (a + x < b h ω)
    exact propext ⟨fun h5 => lt_of_le_of_ne h5 hne.symm, le_of_lt⟩
  have hrefl : P (A \ B) = P {ω | a + x < b h ω} := by
    have h1 : A \ B = {ω | a ≤ supTo (b · ω) h ∧ b h ω < c} := by
      ext ω
      simp only [hA, hB, Set.mem_sdiff, mem_ofPred_eq, not_le]
    rw [h1, prob_reflect hb hbc hbm h ha hca]
    have : 2 * a - c = a + x := by rw [hc]; ring
    rw [this]
  rw [e1, e2, measure_union disjoint_sdiff_self_right (hBm.diff hAm),
    measure_union hd2 (measurableSet_le (hbm h) measurable_const), hsym, ← hrefl,
    ← measure_inter_add_sdiff (μ := P) A hBm, ← measure_inter_add_sdiff (μ := P) B hAm,
    inter_comm B A]
  ring

/-! ### The Markov step -/

/-- The Markov property at a fixed time `t`: a measurable function of the past and the restarted
path are independent, and the restarted path has the law of the path. -/
lemma prob_markov (hb : IsPreBrownianReal b P) (hbm : ∀ t, Measurable (b t)) (t : ℝ≥0)
    {α : Type*} [MeasurableSpace α] (F : (Iic t → ℝ) → α) (hF : Measurable F)
    (S : Set (α × (ℝ≥0 → ℝ))) (hS : MeasurableSet S) :
    P {ω | (F (fun r => b r ω), fun s => b (t + s) ω - b t ω) ∈ S} =
      ∫⁻ ω, P {ω' | (F (fun r => b r ω), fun s => b s ω') ∈ S} ∂P := by
  have : IsProbabilityMeasure P := hb.isGaussianProcess.isProbabilityMeasure
  set Z : Ω → α := fun ω => F (fun r => b r ω) with hZ
  set W : Ω → (ℝ≥0 → ℝ) := fun ω s => b (t + s) ω - b t ω with hW
  have hZm : Measurable Z := hF.comp (measurable_pi_iff.2 fun r => hbm r)
  have hWm : Measurable W := measurable_pi_iff.2 fun s => (hbm _).sub (hbm _)
  have hpm : Measurable (fun ω s => b s ω) := measurable_pi_iff.2 hbm
  have hind : IndepFun Z W P := ((hb.indepFun_shift t).symm).comp hF measurable_id
  have hlaw : P.map W = P.map (fun ω s => b s ω) :=
    map_path_eq (hb.shift t) hb (fun s => (hbm _).sub (hbm _)) hbm
  change P ((fun ω => (Z ω, W ω)) ⁻¹' S) = ∫⁻ ω, P {ω' | (Z ω, fun s => b s ω') ∈ S} ∂P
  rw [← Measure.map_apply (hZm.prodMk hWm) hS,
    (indepFun_iff_map_prod_eq_prod_map_map hZm.aemeasurable hWm.aemeasurable).1 hind, hlaw,
    Measure.prod_apply hS, lintegral_map (measurable_measure_prodMk_left hS) hZm]
  refine lintegral_congr fun ω => ?_
  rw [Measure.map_apply hpm (measurable_prodMk_left hS)]
  rfl

/-- `B - min B`. -/
noncomputable def Rp (b : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (ω : Ω) : ℝ := b s ω - infTo (b · ω) s

lemma measurable_Rp (hbc : ∀ ω, Continuous (b · ω)) (hbm : ∀ t, Measurable (b t)) (s : ℝ≥0) :
    Measurable (Rp b s) := by
  refine (hbm s).sub ?_
  simp_rw [infTo_eq_iInf (hbc _)]
  exact Measurable.iInf fun n => hbm _

/-- The covariance of the path reversed on `[0, h]`. -/
lemma rev_cov (h s t : ℝ≥0) (hst : s ≤ t) :
    ((min (max s h) (max t h) : ℝ≥0) : ℝ) - (min (max s h) (h - min t h) : ℝ≥0)
      - ((min (h - min s h) (max t h) : ℝ≥0) - (min (h - min s h) (h - min t h) : ℝ≥0)) = s := by
  rcases le_total t h with ht | ht
  · have hs : s ≤ h := hst.trans ht
    rw [min_eq_left hs, min_eq_left ht, max_eq_right hs, max_eq_right ht, min_self,
      min_eq_right (tsub_le_self : h - t ≤ h), min_eq_left (tsub_le_self : h - s ≤ h),
      min_eq_right (tsub_le_tsub_left hst h), NNReal.coe_sub hs, NNReal.coe_sub ht]
    ring
  · rcases le_total s h with hs | hs
    · rw [min_eq_left hs, min_eq_right ht, max_eq_right hs, max_eq_left ht, tsub_self,
        min_eq_left ht, min_eq_right zero_le, min_eq_left ((tsub_le_self : h - s ≤ h).trans ht),
        min_eq_right zero_le, NNReal.coe_sub hs]
      push_cast
      ring
    · rw [min_eq_right hs, min_eq_right ht, max_eq_left hs, max_eq_left ht, tsub_self,
        min_eq_left hst, min_eq_right zero_le, min_eq_left zero_le, min_self]
      push_cast
      ring

/-- The kernel step for `B - min B`. -/
lemma step_R (hb : IsPreBrownianReal b P) (hbc : ∀ ω, Continuous (b · ω))
    (hbm : ∀ t, Measurable (b t)) (J : Finset ℝ≥0) (t h : ℝ≥0) (ht : t ∈ J) (hJ : ∀ j ∈ J, j ≤ t)
    (A : Set ((J → ℝ) × ℝ)) (hA : MeasurableSet A) :
    P {ω | ((fun j : J => Rp b j ω), Rp b (t + h) ω) ∈ A} =
      ∫⁻ ω, gaussianReal 0 h {y | ((fun j : J => Rp b j ω), |Rp b t ω + y|) ∈ A} ∂P := by
  have : IsProbabilityMeasure P := hb.isGaussianProcess.isProbabilityMeasure
  -- the vector as a function of the past
  set F : (Iic t → ℝ) → (J → ℝ) := fun p j =>
    p ⟨j.1, hJ j.1 j.2⟩ - ⨅ n, p ⟨j.1 * u n, (mul_u_le _ _).trans (hJ j.1 j.2)⟩ with hFdef
  have hF : Measurable F := measurable_pi_iff.2 fun j =>
    (measurable_pi_apply _).sub (Measurable.iInf fun n => measurable_pi_apply _)
  have hFR : ∀ ω, F (fun r => b r ω) = fun j : J => Rp b j ω := fun ω => by
    funext j
    rw [Rp, infTo_eq_iInf (hbc ω)]
  set V : (ℝ≥0 → ℝ) → (ℝ≥0 → ℝ) := fun w s => w (max s h) - w (h - min s h) with hVdef
  have hVm : Measurable V := measurable_pi_iff.2 fun s =>
    (measurable_pi_apply _).sub (measurable_pi_apply _)
  set Ψ : ℝ → (ℝ≥0 → ℝ) → ℝ := fun x w => max (x + w h) (⨆ n, w (h * u n)) with hΨ
  have hΨm : Measurable fun q : ℝ × (ℝ≥0 → ℝ) => Ψ q.1 q.2 := by
    have he : ∀ r : ℝ≥0, Measurable fun q : ℝ × (ℝ≥0 → ℝ) => q.2 r := fun r =>
      (measurable_pi_apply r).comp measurable_snd
    exact (measurable_fst.add (he h)).max (Measurable.iSup fun n => he (h * u n))
  set S : Set ((J → ℝ) × (ℝ≥0 → ℝ)) := {q | (q.1, Ψ (q.1 ⟨t, ht⟩) (V q.2)) ∈ A} with hSdef
  have hS : MeasurableSet S := by
    have h2 : Measurable fun q : (J → ℝ) × (ℝ≥0 → ℝ) => (q.1 ⟨t, ht⟩, V q.2) :=
      ((measurable_pi_apply (⟨t, ht⟩ : J)).comp measurable_fst).prodMk (hVm.comp measurable_snd)
    have h1 : Measurable fun q : (J → ℝ) × (ℝ≥0 → ℝ) => (q.1, Ψ (q.1 ⟨t, ht⟩) (V q.2)) :=
      measurable_fst.prodMk (hΨm.comp h2)
    exact h1 hA
  have hL : {ω | ((fun j : J => Rp b j ω), Rp b (t + h) ω) ∈ A} =
      {ω | (F (fun r => b r ω), fun s => b (t + s) ω - b t ω) ∈ S} := by
    ext ω
    have hVc : Continuous (V fun s => b (t + s) ω - b t ω) := by
      have hc := hbc ω
      simp only [hVdef]
      fun_prop
    have h0 : Rp b (t + h) ω = Ψ (Rp b t ω) (V fun s => b (t + s) ω - b t ω) := by
      have h1 := refl_step (hbc ω) t h
      simp only [hΨ]
      rw [← supTo_eq_iSup hVc]
      have h2 : V (fun s => b (t + s) ω - b t ω) h = b (t + h) ω - b t ω := by
        simp [hVdef]
      rw [h2]
      exact h1
    change _ ∈ A ↔ (F (fun r => b r ω),
      Ψ (F (fun r => b r ω) ⟨t, ht⟩) (V fun s => b (t + s) ω - b t ω)) ∈ A
    rw [hFR, h0]
  rw [hL, prob_markov hb hbm t F hF S hS]
  refine lintegral_congr fun ω => ?_
  rw [hFR]
  set z : J → ℝ := fun j => Rp b j ω with hz
  have hx : 0 ≤ Rp b t ω :=
    sub_nonneg.2 (csInf_le (bddB (hbc ω) t) ⟨t, ⟨zero_le, le_rfl⟩, rfl⟩)
  -- the reversed path is a Brownian motion again
  set c : ℝ≥0 → Ω → ℝ := fun s ω' => V (fun r => b r ω') s with hcdef
  have hcm : ∀ s, Measurable (c s) := fun s => (hbm _).sub (hbm _)
  have hcpre : IsPreBrownianReal c P := by
    have hG : IsGaussianProcess c P := by
      classical
      exact hb.isGaussianProcess.of_isGaussianProcess fun s => ⟨{max s h, h - min s h},
        { toFun x := x ⟨max s h, by simp⟩ - x ⟨h - min s h, by simp⟩
          map_add' x y := by simp only [Pi.add_apply]; ring
          map_smul' r x := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring },
        by simp [hcdef, hVdef]⟩
    refine hG.isPreBrownianReal_of_covariance (fun s => ?_) (fun r s hrs => ?_)
    · simp only [hcdef, hVdef]
      rw [integral_sub, hb.integral_eval, hb.integral_eval, sub_zero]
      all_goals exact (hb.isGaussianProcess.hasGaussianLaw_eval _).integrable
    · simp only [hcdef, hVdef]
      rw [covariance_fun_sub_left, covariance_fun_sub_right, covariance_fun_sub_right,
        hb.covariance_eval, hb.covariance_eval, hb.covariance_eval, hb.covariance_eval]
      · exact rev_cov h r s hrs
      any_goals exact (hb.isGaussianProcess.hasGaussianLaw_eval _).memLp_two
      exact hb.isGaussianProcess.hasGaussianLaw_sub.memLp_two
  have hlaw := map_path_eq hcpre hb hcm hbm
  set E : Set (ℝ≥0 → ℝ) := {w | (z, Ψ (Rp b t ω) w) ∈ A} with hE
  have hEm : MeasurableSet E :=
    (measurable_const.prodMk (hΨm.comp (measurable_const.prodMk measurable_id)) :
      Measurable fun w : ℝ≥0 → ℝ => (z, Ψ (Rp b t ω) w)) hA
  have h1 : P {ω' | (z, fun s => b s ω') ∈ S} = P {ω' | (fun s => b s ω') ∈ E} := by
    have h2 : P ((fun ω' s => c s ω') ⁻¹' E) = P ((fun ω' s => b s ω') ⁻¹' E) := by
      rw [← Measure.map_apply (measurable_pi_iff.2 hcm) hEm,
        ← Measure.map_apply (measurable_pi_iff.2 hbm) hEm, hlaw]
    exact h2
  have h3 : {ω' | (fun s => b s ω') ∈ E} =
      (fun ω' => max (Rp b t ω + b h ω') (supTo (b · ω') h)) ⁻¹' {m | (z, m) ∈ A} := by
    ext ω'
    change (z, max (Rp b t ω + b h ω') (⨆ n, b (h * u n) ω')) ∈ A ↔ _
    rw [← supTo_eq_iSup (hbc ω')]
    rfl
  have hAz : MeasurableSet {m : ℝ | (z, m) ∈ A} := measurable_prodMk_left hA
  have hm : Measurable fun ω' => |Rp b t ω + b h ω'| :=
    continuous_abs.measurable.comp ((hbm h).const_add _)
  rw [h1, h3, ← Measure.map_apply (((hbm h).const_add _).max (measurable_supTo hbc hbm h)) hAz,
    map_max_eq hb hbc hbm h hx, ← (hb.hasLaw_eval h).map_eq, Measure.map_apply hm hAz,
    Measure.map_apply (hbm h)]
  · rfl
  · exact (continuous_abs.measurable.comp (measurable_const.add measurable_id)) hAz

/-- The kernel step for `|B|`. -/
lemma step_B (hb : IsPreBrownianReal b P) (hbm : ∀ t, Measurable (b t)) (J : Finset ℝ≥0)
    (t h : ℝ≥0) (_ht : t ∈ J) (hJ : ∀ j ∈ J, j ≤ t)
    (A : Set ((J → ℝ) × ℝ)) (hA : MeasurableSet A) :
    P {ω | ((fun j : J => |b j ω|), |b (t + h) ω|) ∈ A} =
      ∫⁻ ω, gaussianReal 0 h {y | ((fun j : J => |b j ω|), |(|b t ω|) + y|) ∈ A} ∂P := by
  have : IsProbabilityMeasure P := hb.isGaussianProcess.isProbabilityMeasure
  set F : (Iic t → ℝ) → (J → ℝ) × ℝ := fun p =>
    (fun j => |p ⟨j.1, hJ j.1 j.2⟩|, p ⟨t, self_mem_Iic⟩) with hFdef
  have hF : Measurable F :=
    (measurable_pi_iff.2 fun j => continuous_abs.measurable.comp
      (measurable_pi_apply (⟨j.1, hJ j.1 j.2⟩ : Iic t))).prodMk
      (measurable_pi_apply (⟨t, self_mem_Iic⟩ : Iic t))
  set S : Set (((J → ℝ) × ℝ) × (ℝ≥0 → ℝ)) := {q | (q.1.1, |q.1.2 + q.2 h|) ∈ A} with hSdef
  have hS : MeasurableSet S := by
    have h1 : Measurable fun q : ((J → ℝ) × ℝ) × (ℝ≥0 → ℝ) => (q.1.1, |q.1.2 + q.2 h|) :=
      (measurable_fst.comp measurable_fst).prodMk (continuous_abs.measurable.comp
        ((measurable_snd.comp measurable_fst).add
          ((measurable_pi_apply h).comp measurable_snd)))
    exact h1 hA
  have hL : {ω | ((fun j : J => |b j ω|), |b (t + h) ω|) ∈ A} =
      {ω | (F (fun r => b r ω), fun s => b (t + s) ω - b t ω) ∈ S} := by
    ext ω
    change _ ↔ ((fun j : J => |b j ω|), |b t ω + (b (t + h) ω - b t ω)|) ∈ A
    rw [add_sub_cancel]
    rfl
  rw [hL, prob_markov hb hbm t F hF S hS]
  refine lintegral_congr fun ω => ?_
  set z : J → ℝ := fun j => |b j ω| with hz
  set E : Set ℝ := {y | (z, |b t ω + y|) ∈ A} with hE
  have hEm : MeasurableSet E :=
    (measurable_const.prodMk (continuous_abs.measurable.comp
      (measurable_const.add measurable_id)) :
        Measurable fun y : ℝ => (z, |b t ω + y|)) hA
  have h1 : P {ω' | (F (fun r => b r ω), fun s => b s ω') ∈ S} = gaussianReal 0 h E := by
    rw [← (hb.hasLaw_eval h).map_eq, Measure.map_apply (hbm h) hEm]
    rfl
  rw [h1]
  rcases le_total 0 (b t ω) with hs | hs
  · rw [abs_of_nonneg hs]
  · have h2 : {y | (z, |(|b t ω|) + y|) ∈ A} = (fun y => -y) ⁻¹' E := by
      ext y
      have : |(|b t ω|) + y| = |b t ω + -y| := by
        rw [abs_of_nonpos hs, ← abs_neg]
        congr 1
        ring
      change (z, |(|b t ω|) + y|) ∈ A ↔ (z, |b t ω + -y|) ∈ A
      rw [this]
    have h3 : (gaussianReal 0 h).map (fun y => -y) = gaussianReal 0 h := by
      rw [gaussianReal_map_neg, neg_zero]
    rw [h2, ← Measure.map_apply measurable_neg hEm, h3]

/-! ### The finite dimensional laws -/

lemma law_eq (hb : IsPreBrownianReal b P) (hbc : ∀ ω, Continuous (b · ω))
    (hbm : ∀ t, Measurable (b t)) (I : Finset ℝ≥0) :
    P.map (fun ω (j : ↥(insert 0 I)) => Rp b j ω) =
      P.map (fun ω (j : ↥(insert 0 I)) => |b j ω|) := by
  have : IsProbabilityMeasure P := hb.isGaussianProcess.isProbabilityMeasure
  induction I using Finset.induction_on_max with
  | empty =>
    refine Measure.map_congr (hb.eval_zero_ae_eq_zero.mono fun ω h0 => funext fun j => ?_)
    have hj : (j : ℝ≥0) = 0 := by simpa using j.2
    have h1 : infTo (b · ω) 0 = b 0 ω := by
      rw [infTo, Icc_self, image_singleton, csInf_singleton]
    simp [Rp, hj, h1, h0]
  | insert a J hlt ih =>
    set J0 := insert 0 J with hJ0
    have hne : J0.Nonempty := Finset.insert_nonempty _ _
    set t := J0.max' hne with htdef
    have ht : t ∈ J0 := J0.max'_mem hne
    have hJt : ∀ j ∈ J0, j ≤ t := fun j hj => J0.le_max' j hj
    have hta : t ≤ a := by
      rcases Finset.mem_insert.1 ht with h | h
      · rw [h]; exact zero_le
      · exact (hlt t h).le
    have hath : t + (a - t) = a := add_tsub_cancel_of_le hta
    have hmR : Measurable fun ω (j : J0) => Rp b j ω :=
      measurable_pi_iff.2 fun j => measurable_Rp hbc hbm _
    have hmB : Measurable fun ω (j : J0) => |b j ω| :=
      measurable_pi_iff.2 fun j => continuous_abs.measurable.comp (hbm _)
    have hpR : Measurable fun ω => ((fun j : J0 => Rp b j ω), Rp b a ω) :=
      hmR.prodMk (measurable_Rp hbc hbm a)
    have hpB : Measurable fun ω => ((fun j : J0 => |b j ω|), |b a ω|) :=
      hmB.prodMk (continuous_abs.measurable.comp (hbm a))
    have hpair : P.map (fun ω => ((fun j : J0 => Rp b j ω), Rp b a ω)) =
        P.map (fun ω => ((fun j : J0 => |b j ω|), |b a ω|)) := by
      refine Measure.ext fun A hA => ?_
      rw [Measure.map_apply hpR hA, Measure.map_apply hpB hA]
      set κ : (J0 → ℝ) → ℝ≥0∞ := fun z =>
        gaussianReal 0 (a - t) {y | (z, |z ⟨t, ht⟩ + y|) ∈ A} with hκ
      have hκm : Measurable κ := by
        have h1 : Measurable fun q : (J0 → ℝ) × ℝ => (q.1, |q.1 ⟨t, ht⟩ + q.2|) :=
          measurable_fst.prodMk (continuous_abs.measurable.comp
            (((measurable_pi_apply (⟨t, ht⟩ : J0)).comp measurable_fst).add measurable_snd))
        exact measurable_measure_prodMk_left (ν := gaussianReal 0 (a - t)) (h1 hA)
      have hR := step_R hb hbc hbm J0 t (a - t) ht hJt A hA
      have hB := step_B hb hbm J0 t (a - t) ht hJt A hA
      rw [hath] at hR hB
      change P {ω | ((fun j : J0 => Rp b j ω), Rp b a ω) ∈ A} =
        P {ω | ((fun j : J0 => |b j ω|), |b a ω|) ∈ A}
      rw [hR, hB]
      change ∫⁻ ω, κ (fun j : J0 => Rp b j ω) ∂P = ∫⁻ ω, κ (fun j : J0 => |b j ω|) ∂P
      rw [← lintegral_map hκm hmR, ← lintegral_map hκm hmB, ih]
    set K := insert 0 (insert a J) with hK
    set G : (J0 → ℝ) × ℝ → (K → ℝ) := fun q k =>
      if hk : (k : ℝ≥0) ∈ J0 then q.1 ⟨k, hk⟩ else q.2 with hGdef
    have hG : Measurable G := by
      refine measurable_pi_iff.2 fun k => ?_
      by_cases hk : (k : ℝ≥0) ∈ J0
      · simp only [hGdef, dite_eq_left hk]
        exact (measurable_pi_apply (⟨k, hk⟩ : J0)).comp measurable_fst
      · simp only [hGdef, dite_eq_right hk]
        exact measurable_snd
    have hka : ∀ k : K, (k : ℝ≥0) ∉ J0 → (k : ℝ≥0) = a := by
      intro k hk
      have h1 := k.2
      simp only [hK, hJ0, Finset.mem_insert] at h1 hk
      tauto
    have hvec : ∀ X : ℝ≥0 → Ω → ℝ,
        (fun ω (k : K) => X k ω) = G ∘ fun ω => ((fun j : J0 => X j ω), X a ω) := by
      intro X
      funext ω k
      by_cases hk : (k : ℝ≥0) ∈ J0
      · simp only [Function.comp, hGdef, dite_eq_left hk]
      · simp only [Function.comp, hGdef, dite_eq_right hk, hka k hk]
    rw [hvec (Rp b), hvec (fun s ω => |b s ω|), ← Measure.map_map hG hpR,
      ← Measure.map_map hG hpB, hpair]

/-- **1.E4.** Reflection at the running minimum: `B - min B` has the finite dimensional laws of
`|B|`. -/
theorem sub_runningMin_law {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (I : Finset ℝ≥0) :
    IdentDistrib (fun ω (t : I) => B t.1 ω - sInf ((fun s => B s ω) '' Icc 0 t.1))
      (fun ω (t : I) => |B t.1 ω|) P P := by
  obtain ⟨b, hbm, hbc, hbe⟩ := QuantumZipper.CharFun.exists_good_version hB
  have hb : IsPreBrownianReal b P :=
    hB.toIsPreBrownianReal.congr fun t => hbe.mono fun ω h => (h t).symm
  have h1 : (fun ω (t : I) => Rp b t.1 ω) =ᵐ[P]
      fun ω (t : I) => B t.1 ω - sInf ((fun s => B s ω) '' Icc 0 t.1) := by
    refine hbe.mono fun ω h => funext fun t => ?_
    have h2 : (fun s => b s ω) = fun s => B s ω := funext h
    simp only [Rp, infTo, h]
  have h2 : (fun ω (t : I) => |b t.1 ω|) =ᵐ[P] fun ω (t : I) => |B t.1 ω| :=
    hbe.mono fun ω h => funext fun t => by simp only [h]
  have hmR : Measurable fun ω (j : ↥(insert 0 I)) => Rp b j ω :=
    measurable_pi_iff.2 fun j => measurable_Rp hbc hbm _
  have hmB : Measurable fun ω (j : ↥(insert 0 I)) => |b j ω| :=
    measurable_pi_iff.2 fun j => continuous_abs.measurable.comp (hbm _)
  set r : (↥(insert 0 I) → ℝ) → (I → ℝ) := fun v i => v ⟨i.1, Finset.mem_insert_of_mem i.2⟩ with hr
  have hrm : Measurable r := measurable_pi_iff.2 fun i => measurable_pi_apply _
  have hlaw : P.map (fun ω (t : I) => Rp b t.1 ω) = P.map (fun ω (t : I) => |b t.1 ω|) := by
    have e1 : (fun ω (t : I) => Rp b t.1 ω) = r ∘ fun ω (j : ↥(insert 0 I)) => Rp b j ω := rfl
    have e2 : (fun ω (t : I) => |b t.1 ω|) = r ∘ fun ω (j : ↥(insert 0 I)) => |b j ω| := rfl
    rw [e1, e2, ← Measure.map_map hrm hmR, ← Measure.map_map hrm hmB, law_eq hb hbc hbm I]
  have hm1 : Measurable fun ω (t : I) => Rp b t.1 ω :=
    measurable_pi_iff.2 fun t => measurable_Rp hbc hbm _
  have hm2 : Measurable fun ω (t : I) => |b t.1 ω| :=
    measurable_pi_iff.2 fun t => continuous_abs.measurable.comp (hbm _)
  refine ⟨hm1.aemeasurable.congr h1, hm2.aemeasurable.congr h2, ?_⟩
  rw [← Measure.map_congr h1, ← Measure.map_congr h2, hlaw]

end MoT.Pf.S01_E4
