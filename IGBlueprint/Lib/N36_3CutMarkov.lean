import IGBlueprint.Lib.N36_3CutKernel
import IGBlueprint.Lib.N36_3CutStop
import IGBlueprint.Lib.N29_2ChartPullback
import IGBlueprint.Lib.N35_3TurnField

/-!
# Node 36.3: the strong Markov property at the cut

At the first time the gap of the force mark is `b`, the rest of the path and the recharted field,
turned so that the driver is at zero, have the disk kernel of the force word and are independent
of the record.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real NNReal ENNReal Classical

namespace IGBlueprint.Lib.N36_3

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N35_3 IGBlueprint.Lib.N21_1Pair

/-- The rest of a path turned by `-w`, keeping the mark `j` only. -/
def turnForce (j : ℕ) (w : ℝ) (r : Radial) : Radial :=
  if r ∈ RadTransfer.Cont then
    ⟨fun t => r.W t + -w, fun i t => if i < 1 then r.V j t + -w else 0, r.life⟩
  else default

theorem measurable_turnForce (j : ℕ) : Measurable fun p : ℝ × Radial => turnForce j p.1 p.2 := by
  have hW (t : ℝ≥0) : Measurable fun p : ℝ × Radial => p.2.W t + -p.1 :=
    ((RadTransfer.measurable_W t).comp measurable_snd).add measurable_fst.neg
  have hV (i : ℕ) (t : ℝ≥0) :
      Measurable fun p : ℝ × Radial => if i < 1 then p.2.V j t + -p.1 else 0 := by
    split_ifs
    · exact ((RadTransfer.measurable_V j t).comp measurable_snd).add measurable_fst.neg
    · exact measurable_const
  have hl : Measurable fun p : ℝ × Radial => p.2.life :=
    (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp
      RadTransfer.measurable_obs))).comp measurable_snd
  have hset : MeasurableSet {p : ℝ × Radial | p.2 ∈ RadTransfer.Cont} :=
    measurable_snd RadTransfer.measurableSet_cont
  refine measurable_comap_iff.2 ?_
  have key : (fun r : Radial => (r.W,r.V,r.life,decide (Continuous r.W ∧ ∀ i, Continuous (r.V i)))) ∘
        (fun p : ℝ × Radial => turnForce j p.1 p.2) =
      fun p => if p.2 ∈ RadTransfer.Cont then
        ((fun t => p.2.W t + -p.1), (fun i t => if i < 1 then p.2.V j t + -p.1 else 0),
          p.2.life, true)
      else ((default : Radial).W,(default : Radial).V,(default : Radial).life,
        decide (Continuous (default : Radial).W ∧ ∀ i, Continuous ((default : Radial).V i))) := by
    funext p
    by_cases h : p.2 ∈ RadTransfer.Cont
    · have h2 : Continuous (fun t => p.2.W t + -p.1) ∧
          ∀ i : ℕ, Continuous (fun t => if i < 1 then p.2.V j t + -p.1 else 0) := by
        refine ⟨h.1.add continuous_const, fun i => ?_⟩
        split_ifs
        · exact (h.2 j).add continuous_const
        · exact continuous_const
      simp only [Function.comp_apply, turnForce, h, if_true, decide_eq_true h2]
    · simp only [Function.comp_apply, turnForce, h, if_false]
  rw [key]
  exact Measurable.ite hset ((Measurable.of_eval hW).prodMk
    ((Measurable.of_eval fun i => Measurable.of_eval (hV i)).prodMk
      (hl.prodMk measurable_const))) measurable_const

theorem turnForce_eq {K d : ℝ} {a : CircleWord} (j : a.Idx) (ht : a.turns j = 0) (r : Radial) :
    turnForce j.val a.w r = turnRadial (forceWord K d) a (-a.w) (fun _ => j) r := by
  unfold turnForce turnRadial turnCore
  by_cases h : r ∈ RadTransfer.Cont
  · rw [if_pos h, if_pos h]
    congr 1
    funext i t
    have hl : (forceWord K d).data.length = 1 := rfl
    by_cases hi : i < 1
    · have hi0 : i = 0 := Nat.lt_one_iff.1 hi
      subst hi0
      rw [if_pos hi, dif_pos (show 0 < (forceWord K d).data.length from Nat.one_pos)]
      have h1 : a.offset j = 0 := by simp [CircleWord.offset, ht]
      have h2 : (forceWord K d).offset ⟨0, Nat.one_pos⟩ = 0 := by
        show 2 * π * (((0 : ℤ)) : ℝ) = 0
        simp
      rw [h1, h2]
      ring
    · rw [if_neg hi, dif_neg (show ¬ i < (forceWord K d).data.length from hi)]
  · rw [if_neg h, if_neg h]

theorem measurable_rotField_joint :
    Measurable fun p : DiskField × (ℝ × ℝ) => rotField p.2.1 p.2.2 p.1 := by
  refine N29_2.measurable_pullAdd_chartFamily (U := dWin) (V := dWin)
    (fun (ω : ℝ × ℝ) (z : ℂ) => cis (-ω.1) * z) (fun (ω : ℝ × ℝ) (_ : ℂ) => ω.2)
    (fun ω => (differentiable_id.const_mul _).differentiableOn) (fun ω x _ y _ h => ?_)
    (fun ω z hz => mem_dWin.2 (rot_mem (mem_dWin.1 hz))) (fun z _ => ?_)
    (fun _ => continuousOn_const) (fun _ _ => measurable_snd)
  · have h2 := congrArg (fun z => cis ω.1 * z) h
    simpa only [cis_mul_neg] using h2
  · have hc : Continuous fun c : ℝ => cis (-c) := by
      unfold cis
      fun_prop
    exact (hc.comp continuous_fst |>.mul continuous_const).measurable

/-- A word whose only weighted mark has weight `K - 6` is legal once it is ordered. -/
theorem legal_of_force {K : ℝ} (hK : 4 < K) {a : CircleWord} (ha : a.ordered) (j : a.Idx)
    (hρ : ∀ i, a.ρ i = if i = j then K - 6 else 0) : a.legal := by
  have hs (P : a.Idx → Prop) [DecidablePred P] : -2 < ∑ i, if P i then a.ρ i else 0 := by
    rw [Finset.sum_eq_single j]
    · split_ifs
      · rw [hρ, if_pos rfl]; linarith
      · norm_num
    · intro i _ hi
      rw [hρ, if_neg hi, ite_self]
    · exact fun h => absurd (Finset.mem_univ j) h
  exact ⟨ha, fun x _ => ⟨hs _, hs _⟩⟩

theorem atCut_length (r : Radial) (a : CircleWord) (t : ℝ≥0) :
    (r.atCut a t).data.length = a.data.length := by
  simp [Radial.atCut]

theorem atCut_get (r : Radial) (a : CircleWord) (t : ℝ≥0) (i : (r.atCut a t).Idx) :
    (r.atCut a t).data.get i =
      (r.V i.val t, a.ρ (i.cast (atCut_length r a t)), a.turns (i.cast (atCut_length r a t))) := by
  exact List.get_ofFn _ i

theorem atCut_gap (r : Radial) (a : CircleWord) (t : ℝ≥0) (i : (r.atCut a t).Idx) :
    (r.atCut a t).gap i = r.gap a (i.cast (atCut_length r a t)) t := by
  unfold CircleWord.gap CircleWord.v CircleWord.offset CircleWord.turns Radial.gap
  rw [atCut_get]
  rfl

theorem atCut_ordered_iff (r : Radial) (a : CircleWord) (t : ℝ≥0) :
    (r.atCut a t).ordered ↔
      (∀ i j : a.Idx, i ≤ j → r.gap a i t ≤ r.gap a j t) ∧
        ∀ i : a.Idx, r.gap a i t ∈ Icc 0 (2 * π) := by
  have hl := atCut_length r a t
  constructor
  · rintro ⟨hm, hi⟩
    refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · have h := hm (show i.cast hl.symm ≤ j.cast hl.symm from hij)
      rwa [atCut_gap, atCut_gap] at h
    · have h := hi (i.cast hl.symm)
      rwa [atCut_gap] at h
  · rintro ⟨hm, hi⟩
    refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · rw [atCut_gap, atCut_gap]
      exact hm _ _ hij
    · rw [atCut_gap]
      exact hi _

/-- The marks stay ordered at every time on the paths of infinite life. -/
theorem ae_atCut_ordered {K : ℝ} (hK : 0 < K) {a : CircleWord} (ha : a.legal) :
    ∀ᵐ r ∂radial K 0 a, r.life = ⊤ → ∀ t, (r.atCut a t).ordered := by
  set S : Set Radial := ⋂ q : ℚ, {r |
    (∀ i j : a.Idx, i ≤ j → r.gap a i (q : ℝ).toNNReal ≤ r.gap a j (q : ℝ).toNNReal) ∧
      ∀ i : a.Idx, r.gap a i (q : ℝ).toNNReal ∈ Icc 0 (2 * π)} with hS
  have hg (i : a.Idx) (t : ℝ≥0) : Measurable fun r : Radial => r.gap a i t :=
    ((RadTransfer.measurable_V _ t).add_const _).sub (RadTransfer.measurable_W t)
  have hSm : MeasurableSet S := by
    refine MeasurableSet.iInter fun q => ?_
    simp only [setOf_and, setOf_forall]
    exact (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => measurableSet_le (hg i _) (hg j _)).inter
      (MeasurableSet.iInter fun i => hg i _ measurableSet_Icc)
  have hLm : MeasurableSet {r : Radial | r.life = ⊤} :=
    (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp RadTransfer.measurable_obs)))
      (measurableSet_singleton ⊤)
  have hlaw : RadialLaw K 0 a (radial K 0 a) :=
    Classical.epsilon_spec (N21_1Pair.existsUnique_radialLaw_all hK ha.1).exists
  have hT : ∀ᵐ r ∂radial K 0 a, r.life = ⊤ → r ∈ S := by
    obtain ⟨e, F, X, B, hsde, hX⟩ := hlaw
    rw [← hX.2, ae_map_iff hX.1 (p := fun r : Radial => r.life = ⊤ → r ∈ S)
      (by
        have : {r : Radial | r.life = ⊤ → r ∈ S} = {r : Radial | r.life = ⊤}ᶜ ∪ S := by
          ext r
          exact imp_iff_not_or
        rw [this]
        exact hLm.compl.union hSm)]
    filter_upwards [hsde.2.2.2.2] with ω hsol hl
    refine mem_iInter.2 fun q => ?_
    exact (atCut_ordered_iff _ _ _).1 (hsol.2 _ (by rw [hl]; exact le_top)).1
  filter_upwards [hT, N24_1.ae_radial_solves_all (μ := 0) hK ha] with r hr hsol hl t
  have hc (i : a.Idx) : Continuous fun t => r.gap a i t :=
    ((hsol.2.2.1 _).add continuous_const).sub hsol.2.1
  have hdense : DenseRange fun q : ℚ => (q : ℝ).toNNReal :=
    (Function.Surjective.denseRange fun x : ℝ≥0 => ⟨(x : ℝ), Real.toNNReal_coe⟩).comp
      Rat.denseRange_cast continuous_real_toNNReal
  have hclosed : IsClosed {t : ℝ≥0 |
      (∀ i j : a.Idx, i ≤ j → r.gap a i t ≤ r.gap a j t) ∧
        ∀ i : a.Idx, r.gap a i t ∈ Icc 0 (2 * π)} := by
    simp only [setOf_and, setOf_forall]
    exact (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_le (hc i) (hc j)).inter (isClosed_iInter fun i => isClosed_Icc.preimage (hc i))
  refine (atCut_ordered_iff _ _ _).2 (hdense.induction_on (p := fun t : ℝ≥0 =>
    (∀ i j : a.Idx, i ≤ j → r.gap a i t ≤ r.gap a j t) ∧
      ∀ i : a.Idx, r.gap a i t ∈ Icc 0 (2 * π)) t hclosed fun q => ?_)
  exact mem_iInter.1 (hr hl) q

/-- The record at the cut. -/
def cutRecord (a : CircleWord) (j : ℕ) (b : ℝ) (x : DiskPair) :=
  x.1.record a (hitTime j b x.1)

/-- The rest at the cut, turned so that the driver is at zero. -/
def cutRest (K b C0 C : ℝ) (a : CircleWord) (j : ℕ) (x : DiskPair) : DiskPair :=
  let τ := hitTime j b x.1
  (turnForce j (x.1.W τ) (x.1.rest τ),
    rotField (-(x.1.W τ)) (forceShift K K (2 * π - b) C C0 (x.1.W τ))
      (x.1.rechart (a.strength K) (chi K) 0 τ x.2))

theorem cut_markov {K b C0 C : ℝ} (hK : 4 < K) (hb0 : 0 < b) (hbπ : b < π) {a : CircleWord}
    (ha : a.legal) (j : a.Idx) (hgap : a.gap j = 2 * π) (ht : a.turns j = 0)
    (hρ : ∀ i, a.ρ i = if i = j then K - 6 else 0)
    (hlife : ∀ᵐ x ∂diskK K 0 C0 a, x.1.life = ⊤) :
    AEMeasurable (fun x => (cutRecord a j.val b x, cutRest K b C0 C a j.val x))
        (diskK K 0 C0 a) ∧
      (diskK K 0 C0 a).map (fun x => (cutRecord a j.val b x, cutRest K b C0 C a j.val x)) =
        ((diskK K 0 C0 a).map (cutRecord a j.val b)).prod
          (diskK K 0 C (forceWord K (2 * π - b))) := by
  have hK0 : 0 < K := by linarith
  have hd : 2 * π - b ∈ Icc (0 : ℝ) (2 * π) := ⟨by linarith [Real.pi_pos], by linarith⟩
  have hL : DiskKernels K 0 C0 (diskK K 0 C0) :=
    Classical.epsilon_spec (exists_diskKernels_all K 0 C0 hK0)
  obtain ⟨hcoup, -, M, -, hstop⟩ := hL.2 a ha.1
  rw [zero_div] at hcoup hstop
  set P := diskK K 0 C0 a with hP
  have hLm : MeasurableSet {r : Radial | r.life = ⊤} :=
    (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp RadTransfer.measurable_obs)))
      (measurableSet_singleton ⊤)
  have hlr : ∀ᵐ r ∂radial K 0 a, r.life = ⊤ := by
    rw [← hcoup.1, ae_map_iff measurable_fst.aemeasurable hLm]
    exact hlife
  have hRS : RecordStop (radial K 0 a) Radial.past (hitTime j.val b) := by
    refine recordStop_hitTime ?_
    filter_upwards [ae_hit_level hK hb0 hbπ ha j hgap ht hρ, hlr] with r hr hl
    exact ⟨hr.1, hr.2.1, hr.2.2 hl⟩
  have hG := (hstop _ hRS).2.2
  have hν : P.restrict {x | (hitTime j.val b x.1 : ℝ≥0∞) < x.1.life} = P :=
    Measure.restrict_eq_self_of_ae_mem (hlife.mono fun x hx => by
      show (hitTime j.val b x.1 : ℝ≥0∞) < x.1.life
      rw [hx]
      exact ENNReal.coe_lt_top)
  rw [hν] at hG
  have hfin : IsProbabilityMeasure P := hL.1.2 a ha.1
  have hfin' : IsProbabilityMeasure (diskK K 0 C (forceWord K (2 * π - b))) :=
    (Classical.epsilon_spec (exists_diskKernels_all K 0 C hK0)).1.2 _
      (forceWord_legal hK hd).1
  -- the turned rest as a function of the record and the rest
  let Ξ : (ℝ≥0 × ((ℝ≥0 → ℝ) × (ℕ → ℝ≥0 → ℝ) × ℝ≥0∞) × CircleWord) × DiskPair → DiskPair := fun p =>
    (turnForce j.val p.1.2.2.w p.2.1,
      rotField (-p.1.2.2.w) (forceShift K K (2 * π - b) C C0 p.1.2.2.w) p.2.2)
  have hΞ : Measurable Ξ := by
    have hw : Measurable fun a : CircleWord => a.w :=
      measurable_fst.comp (Measurable.of_comap_le le_rfl :
        Measurable fun a : CircleWord => (a.w, a.data))
    have hw' : Measurable fun p : (ℝ≥0 × ((ℝ≥0 → ℝ) × (ℕ → ℝ≥0 → ℝ) × ℝ≥0∞) × CircleWord) × DiskPair =>
        p.1.2.2.w :=
      hw.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))
    have hs : Measurable fun w => forceShift K K (2 * π - b) C C0 w := by
      unfold forceShift
      fun_prop
    have h1 : Measurable fun p : (ℝ≥0 × ((ℝ≥0 → ℝ) × (ℕ → ℝ≥0 → ℝ) × ℝ≥0∞) × CircleWord) ×
        DiskPair => (p.1.2.2.w, p.2.1) := hw'.prodMk (measurable_fst.comp measurable_snd)
    have h2 : Measurable fun p : (ℝ≥0 × ((ℝ≥0 → ℝ) × (ℕ → ℝ≥0 → ℝ) × ℝ≥0∞) × CircleWord) ×
        DiskPair => ((p.2.2 : DiskField),
          ((-p.1.2.2.w : ℝ), forceShift K K (2 * π - b) C C0 p.1.2.2.w)) :=
      (measurable_snd.comp measurable_snd).prodMk (hw'.neg.prodMk (hs.comp hw'))
    have h3 := Measurable.comp (g := fun p : ℝ × Radial => turnForce j.val p.1 p.2)
      (measurable_turnForce j.val) h1
    have h4 := Measurable.comp (g := fun p : DiskField × (ℝ × ℝ) => rotField p.2.1 p.2.2 p.1)
      measurable_rotField_joint h2
    exact h3.prodMk h4
  have hrad : ∀ᵐ x ∂P, Continuous x.1.W ∧ Continuous (x.1.V j.val) ∧
      (∃ s, gapAt x.1 j.val s = b) ∧ ∀ t, (x.1.atCut a t).ordered := by
    have h : ∀ᵐ r ∂radial K 0 a, Continuous r.W ∧ Continuous (r.V j.val) ∧
        (∃ s, gapAt r j.val s = b) ∧ ∀ t, (r.atCut a t).ordered := by
      filter_upwards [ae_hit_level hK hb0 hbπ ha j hgap ht hρ, ae_atCut_ordered hK0 ha, hlr]
        with r h1 h2 hl
      exact ⟨h1.1, h1.2.1, h1.2.2 hl, h2 hl⟩
    rw [← hcoup.1] at h
    exact ae_of_ae_map measurable_fst.aemeasurable h
  have hpair := hG.1.prodMk hG.2.1
  refine ⟨hG.1.prodMk (hΞ.comp_aemeasurable hpair), map_prod_of_given hG Ξ hΞ _ ?_⟩
  filter_upwards [hrad] with x hx
  obtain ⟨hW, hV, hit, hord⟩ := hx
  set τ := hitTime j.val b x.1 with hτ
  set a' := x.1.atCut a τ with ha'
  have hlen : a'.data.length = a.data.length := atCut_length _ _ _
  set j' : a'.Idx := j.cast hlen.symm with hj'
  have hρ' (i : a'.Idx) : a'.ρ i = if i = j' then K - 6 else 0 := by
    have h1 : a'.ρ i = a.ρ (i.cast hlen) :=
      congrArg (fun y => y.2.1) (atCut_get x.1 a τ i)
    have h2 : (i.cast hlen = j) = (i = j') := by
      rw [hj', Fin.ext_iff, Fin.ext_iff]
      rfl
    rw [h1, hρ]
    simp only [h2]
  have ht' : a'.turns j' = 0 := by
    have h1 : a'.turns j' = a.turns (j'.cast hlen) :=
      congrArg (fun y => y.2.2) (atCut_get x.1 a τ j')
    rw [h1]
    exact ht
  have hgap' : a'.gap j' = 2 * π - b := by
    have h1 : a'.gap j' = x.1.gap a j τ := atCut_gap x.1 a τ j'
    have h2 : gapAt x.1 j.val τ = b := gapAt_hitTime hW hV hit
    have h3 : a.offset j = 0 := by simp [CircleWord.offset, ht]
    rw [h1]
    unfold gapAt fullTurn at h2
    unfold Radial.gap
    rw [h3]
    linarith
  have hleg : a'.legal := legal_of_force hK (hord τ) j' hρ'
  have hk := kernel_force (C := C) (C' := C0) hK hd hleg j' hgap' ht' hρ'
  change (diskK K 0 C0 a').map (fun g => Ξ (x.1.record a τ, g)) = _
  rw [hk]
  congr 1
  funext g
  have e : turnForce j.val a'.w g.1 =
      turnRadial (forceWord K (2 * π - b)) a' (-a'.w) (fun _ => j') g.1 :=
    turnForce_eq j' ht' g.1
  exact Prod.ext e rfl

end IGBlueprint.Lib.N36_3
