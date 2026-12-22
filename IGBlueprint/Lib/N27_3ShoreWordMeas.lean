import IGBlueprint.Lib.N27_3ShoreChartLaw
import IGBlueprint.Lib.N4_6Rs
import InteractingSLE.Spec.Restart.FlowCodeWord

/-! The chart word of node 27.3 depends measurably on the decoded key. -/

set_option autoImplicit false

noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3

open InteractingSLE

section General

variable {α : Type} [MeasurableSpace α]

theorem exists_eventually_eq_left {b : ℝ → ℝ} {J : Finset ℝ}
    (hb : IsPiecewiseConstantBoundaryData b J) (y : ℝ) : ∃ c, ∀ᶠ z in 𝓝[<] y, b z = c := by
  set S : Finset ℝ := insert (y - 1) (J.filter (· < y)) with hS
  have hne : S.Nonempty := ⟨y - 1, Finset.mem_insert_self _ _⟩
  set a := S.max' hne with ha
  have hay : a < y := by
    refine (Finset.max'_lt_iff S hne).2 fun t ht => ?_
    rcases Finset.mem_insert.1 ht with rfl | ht
    · linarith
    · exact (Finset.mem_filter.1 ht).2
  have hJ : ∀ z ∈ Ioo a y, z ∉ J := by
    intro z hz hzJ
    have hle : z ≤ a :=
      S.le_max' z (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hzJ, hz.2⟩))
    exact absurd hz.1 (not_lt.2 hle)
  have : PreconnectedSpace (Ioo a y) := Subtype.preconnectedSpace isPreconnected_Ioo
  have hlc : IsLocallyConstant (fun z : Ioo a y => b z) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro z
    exact continuous_subtype_val.continuousAt.eventually (hb z (hJ z z.2))
  have hm : (a + y) / 2 ∈ Ioo a y := ⟨by linarith, by linarith⟩
  refine ⟨b ((a + y) / 2), ?_⟩
  filter_upwards [Ioo_mem_nhdsLT hay] with z hz
  exact hlc.apply_eq_of_preconnectedSpace ⟨z, hz⟩ ⟨_, hm⟩

theorem exists_eventually_eq_right {b : ℝ → ℝ} {J : Finset ℝ}
    (hb : IsPiecewiseConstantBoundaryData b J) (y : ℝ) : ∃ c, ∀ᶠ z in 𝓝[>] y, b z = c := by
  set S : Finset ℝ := insert (y + 1) (J.filter (y < ·)) with hS
  have hne : S.Nonempty := ⟨y + 1, Finset.mem_insert_self _ _⟩
  set a := S.min' hne with ha
  have hay : y < a := by
    refine (Finset.lt_min'_iff S hne).2 fun t ht => ?_
    rcases Finset.mem_insert.1 ht with rfl | ht
    · linarith
    · exact (Finset.mem_filter.1 ht).2
  have hJ : ∀ z ∈ Ioo y a, z ∉ J := by
    intro z hz hzJ
    have hle : a ≤ z :=
      S.min'_le z (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hzJ, hz.1⟩))
    exact absurd hz.2 (not_lt.2 hle)
  have : PreconnectedSpace (Ioo y a) := Subtype.preconnectedSpace isPreconnected_Ioo
  have hlc : IsLocallyConstant (fun z : Ioo y a => b z) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro z
    exact continuous_subtype_val.continuousAt.eventually (hb z (hJ z z.2))
  have hm : (y + a) / 2 ∈ Ioo y a := ⟨by linarith, by linarith⟩
  refine ⟨b ((y + a) / 2), ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hay] with z hz
  exact hlc.apply_eq_of_preconnectedSpace ⟨z, hz⟩ ⟨_, hm⟩

theorem measurable_family_leftLim {b : α → ℝ → ℝ} {J : α → Finset ℝ}
    (hv : ∀ a, IsPiecewiseConstantBoundaryData (b a) (J a))
    (hb : Measurable fun z : α × ℝ => b z.1 z.2) {y : α → ℝ} (hy : Measurable y) :
    Measurable fun a => PiecewiseConstantBoundaryData.leftLim (b a) (y a) := by
  refine measurable_of_tendsto_metrizable (f := fun (m : ℕ) a => b a (y a - 1 / ((m : ℝ) + 1)))
    (fun m => hb.comp (measurable_id.prodMk (hy.sub_const _))) (tendsto_pi_nhds.2 fun a => ?_)
  obtain ⟨c, hc⟩ := exists_eventually_eq_left (hv a) (y a)
  have h1 : Tendsto (b a) (𝓝[<] y a) (𝓝 c) :=
    tendsto_const_nhds.congr' (hc.mono fun _ h => h.symm)
  have e : PiecewiseConstantBoundaryData.leftLim (b a) (y a) = c := h1.limUnder_eq
  rw [e]
  refine h1.comp (tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun m => ?_⟩)
  · simpa using (tendsto_const_nhds (x := y a)).sub
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  · have : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    exact sub_lt_self _ this

theorem measurable_family_rightLim {b : α → ℝ → ℝ} {J : α → Finset ℝ}
    (hv : ∀ a, IsPiecewiseConstantBoundaryData (b a) (J a))
    (hb : Measurable fun z : α × ℝ => b z.1 z.2) {y : α → ℝ} (hy : Measurable y) :
    Measurable fun a => PiecewiseConstantBoundaryData.rightLim (b a) (y a) := by
  refine measurable_of_tendsto_metrizable (f := fun (m : ℕ) a => b a (y a + 1 / ((m : ℝ) + 1)))
    (fun m => hb.comp (measurable_id.prodMk (hy.add_const _))) (tendsto_pi_nhds.2 fun a => ?_)
  obtain ⟨c, hc⟩ := exists_eventually_eq_right (hv a) (y a)
  have h1 : Tendsto (b a) (𝓝[>] y a) (𝓝 c) :=
    tendsto_const_nhds.congr' (hc.mono fun _ h => h.symm)
  have e : PiecewiseConstantBoundaryData.rightLim (b a) (y a) = c := h1.limUnder_eq
  rw [e]
  refine h1.comp (tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun m => ?_⟩)
  · simpa using (tendsto_const_nhds (x := y a)).add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  · have : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    exact lt_add_of_pos_right _ this

theorem measurable_list_of_getElem {β : Type} [MeasurableSpace β] {l : α → List β}
    (h : ∀ i : ℕ, Measurable fun a => (l a)[i]?) : Measurable l := by
  rw [measurable_iff_comap_le]
  show MeasurableSpace.comap _ (MeasurableSpace.comap _ _) ≤ _
  rw [MeasurableSpace.comap_comp]
  exact measurable_iff_comap_le.1 (measurable_pi_iff.2 h)

/-- The flow-line word of a measurably parametrized family of step data is measurable. -/
theorem measurable_steps_word {n : ℕ} {p : ℕ → α → ℝ} (hp : ∀ i, Measurable (p i))
    {b : α → Steps} (hJ : ∀ a, (b a).changes = (Finset.range n).image fun i => p i a)
    (hv : ∀ a, (b a).valid) (hb : Measurable fun z : α × ℝ => (b z.1).value z.2)
    {x : α → ℝ} (hx : Measurable x) (κ θ : ℝ) :
    Measurable fun a => (b a).word κ (x a) θ := by
  have hL : ∀ y : α → ℝ, Measurable y →
      Measurable fun a => PiecewiseConstantBoundaryData.leftLim (b a).value (y a) :=
    fun y hy => measurable_family_leftLim (J := fun a => (b a).changes) hv hb hy
  have hR : ∀ y : α → ℝ, Measurable y →
      Measurable fun a => PiecewiseConstantBoundaryData.rightLim (b a).value (y a) :=
    fun y hy => measurable_family_rightLim (J := fun a => (b a).changes) hv hb hy
  set QL : α → ℝ → Prop := fun a y =>
    PiecewiseConstantBoundaryData.leftLim (b a).value y ≠
      PiecewiseConstantBoundaryData.rightLim (b a).value y ∧ y < x a with hQLd
  set QR : α → ℝ → Prop := fun a y =>
    PiecewiseConstantBoundaryData.leftLim (b a).value y ≠
      PiecewiseConstantBoundaryData.rightLim (b a).value y ∧ x a < y with hQRd
  have hQL : ∀ i, MeasurableSet {a | QL a (p i a)} := fun i =>
    (measurableSet_eq_fun (hL _ (hp i)) (hR _ (hp i))).compl.inter (measurableSet_lt (hp i) hx)
  have hQR : ∀ i, MeasurableSet {a | QR a (p i a)} := fun i =>
    (measurableSet_eq_fun (hL _ (hp i)) (hR _ (hp i))).compl.inter (measurableSet_lt hx (hp i))
  have eL : ∀ a, (PiecewiseConstantBoundaryData.jumpSet (b a).value (b a).changes).filter
      (· < x a) = Restart.valSet (fun _ => n) p QL a := by
    intro a
    ext y
    simp only [PiecewiseConstantBoundaryData.jumpSet, Restart.valSet, hQLd, hJ a,
      Finset.mem_filter]
    tauto
  have eR : ∀ a, (PiecewiseConstantBoundaryData.jumpSet (b a).value (b a).changes).filter
      (x a < ·) = Restart.valSet (fun _ => n) p QR a := by
    intro a
    ext y
    simp only [PiecewiseConstantBoundaryData.jumpSet, Restart.valSet, hQRd, hJ a,
      Finset.mem_filter]
    tauto
  have cL : Measurable fun a => (Restart.valSet (fun _ => n) p QL a).card :=
    Restart.measurable_card_valSet measurable_const hp hQL
  have cR : Measurable fun a => (Restart.valSet (fun _ => n) p QR a).card :=
    Restart.measurable_card_valSet measurable_const hp hQR
  set sL : ℕ → α → ℝ := fun m a => Restart.orderStat (fun _ => n) p QL
    ((Restart.valSet (fun _ => n) p QL a).card - (m + 1)) a with hsLd
  set sR : ℕ → α → ℝ := fun m a => Restart.orderStat (fun _ => n) p QR m a with hsRd
  have hsL : ∀ m, Measurable (sL m) := fun m => by
    have h2 : Measurable fun q : α × ℕ => Restart.orderStat (fun _ => n) p QL q.2 q.1 :=
      measurable_from_prod_countable_left fun k =>
        Restart.measurable_orderStat measurable_const hp hQL k
    exact h2.comp (measurable_id.prodMk
      ((measurable_from_nat (f := fun c : ℕ => c - (m + 1))).comp cL))
  have hsR : ∀ m, Measurable (sR m) := fun m =>
    Restart.measurable_orderStat measurable_const hp hQR m
  have hleft : Measurable fun a => ((b a).word κ (x a) θ).left := by
    refine measurable_list_of_getElem fun i => ?_
    cases i with
    | zero =>
      have e : (fun a => (((b a).word κ (x a) θ).left)[0]?) = fun a =>
          some ((0 : ℝ), -(PiecewiseConstantBoundaryData.leftLim (b a).value (x a) +
            θ * QuantumZipper.chiC κ) / sleLambda κ - 1) := by
        funext a
        have h0 : 0 < flowLineNL (b a).value (b a).changes (x a) := Nat.succ_pos _
        simp only [Steps.word, List.getElem?_ofFn, h0, ↓reduceDIte]
        rfl
      rw [e]
      exact Lib.N21_3.measurable_some_comp (measurable_const.prodMk
        (((((hL _ hx).add measurable_const).neg).div_const _).sub_const _))
    | succ m =>
      have e : (fun a => (((b a).word κ (x a) θ).left)[m + 1]?) = fun a =>
          if m < (Restart.valSet (fun _ => n) p QL a).card then
            some (sL m a - x a,
              (PiecewiseConstantBoundaryData.rightLim (b a).value (sL m a) -
                PiecewiseConstantBoundaryData.leftLim (b a).value (sL m a)) / sleLambda κ)
          else none := by
        funext a
        have hc : ((PiecewiseConstantBoundaryData.jumpSet (b a).value (b a).changes).filter
            (· < x a)).card = (Restart.valSet (fun _ => n) p QL a).card := by rw [eL a]
        have hN : flowLineNL (b a).value (b a).changes (x a) =
            (Restart.valSet (fun _ => n) p QL a).card + 1 := by rw [← hc]; rfl
        by_cases hm : m < (Restart.valSet (fun _ => n) p QL a).card
        · have h1 : m + 1 < flowLineNL (b a).value (b a).changes (x a) := by omega
          have hm' : m < ((PiecewiseConstantBoundaryData.jumpSet (b a).value
              (b a).changes).filter (· < x a)).card := by omega
          have key : ((PiecewiseConstantBoundaryData.jumpSet (b a).value (b a).changes).filter
              (· < x a)).orderEmbOfFin rfl (Fin.rev ⟨m, hm'⟩) = sL m a := by
            rw [Restart.orderEmbOfFin_congr (eL a)]
            have hk : ((Fin.cast (congrArg Finset.card (eL a)) (Fin.rev ⟨m, hm'⟩) :
                Fin (Restart.valSet (fun _ => n) p QL a).card) : ℕ) =
                (Restart.valSet (fun _ => n) p QL a).card - (m + 1) := by
              simp only [Fin.val_cast, Fin.val_rev, hc]
            simp only [hsLd]
            rw [← hk]
            exact (Restart.orderStat_eq
              (Fin.cast (congrArg Finset.card (eL a)) (Fin.rev ⟨m, hm'⟩))).symm
          simp only [Steps.word, List.getElem?_ofFn, h1, ↓reduceDIte, hm, ↓reduceIte]
          rw [← key]
          rfl
        · have h1 : ¬ m + 1 < flowLineNL (b a).value (b a).changes (x a) := by omega
          simp only [Steps.word, List.getElem?_ofFn, h1, ↓reduceDIte, hm, ↓reduceIte]
      rw [e]
      exact Measurable.ite (cL (MeasurableSet.of_discrete (s := {c : ℕ | m < c})))
        (Lib.N21_3.measurable_some_comp (((hsL m).sub hx).prodMk
          (((hR _ (hsL m)).sub (hL _ (hsL m))).div_const _))) measurable_const
  have hright : Measurable fun a => ((b a).word κ (x a) θ).right := by
    refine measurable_list_of_getElem fun i => ?_
    cases i with
    | zero =>
      have e : (fun a => (((b a).word κ (x a) θ).right)[0]?) = fun a =>
          some ((0 : ℝ), (PiecewiseConstantBoundaryData.rightLim (b a).value (x a) +
            θ * QuantumZipper.chiC κ) / sleLambda κ - 1) := by
        funext a
        have h0 : 0 < flowLineNR (b a).value (b a).changes (x a) := Nat.succ_pos _
        simp only [Steps.word, List.getElem?_ofFn, h0, ↓reduceDIte]
        rfl
      rw [e]
      exact Lib.N21_3.measurable_some_comp (measurable_const.prodMk
        ((((hR _ hx).add measurable_const).div_const _).sub_const _))
    | succ m =>
      have e : (fun a => (((b a).word κ (x a) θ).right)[m + 1]?) = fun a =>
          if m < (Restart.valSet (fun _ => n) p QR a).card then
            some (sR m a - x a,
              (PiecewiseConstantBoundaryData.rightLim (b a).value (sR m a) -
                PiecewiseConstantBoundaryData.leftLim (b a).value (sR m a)) / sleLambda κ)
          else none := by
        funext a
        have hc : ((PiecewiseConstantBoundaryData.jumpSet (b a).value (b a).changes).filter
            (x a < ·)).card = (Restart.valSet (fun _ => n) p QR a).card := by rw [eR a]
        have hN : flowLineNR (b a).value (b a).changes (x a) =
            (Restart.valSet (fun _ => n) p QR a).card + 1 := by rw [← hc]; rfl
        by_cases hm : m < (Restart.valSet (fun _ => n) p QR a).card
        · have h1 : m + 1 < flowLineNR (b a).value (b a).changes (x a) := by omega
          have hm' : m < ((PiecewiseConstantBoundaryData.jumpSet (b a).value
              (b a).changes).filter (x a < ·)).card := by omega
          have key : ((PiecewiseConstantBoundaryData.jumpSet (b a).value (b a).changes).filter
              (x a < ·)).orderEmbOfFin rfl ⟨m, hm'⟩ = sR m a := by
            rw [Restart.orderEmbOfFin_congr (eR a)]
            exact (Restart.orderStat_eq
              (Fin.cast (congrArg Finset.card (eR a)) ⟨m, hm'⟩)).symm
          simp only [Steps.word, List.getElem?_ofFn, h1, ↓reduceDIte, hm, ↓reduceIte]
          rw [← key]
          rfl
        · have h1 : ¬ m + 1 < flowLineNR (b a).value (b a).changes (x a) := by omega
          simp only [Steps.word, List.getElem?_ofFn, h1, ↓reduceDIte, hm, ↓reduceIte]
      rw [e]
      exact Measurable.ite (cR (MeasurableSet.of_discrete (s := {c : ℕ | m < c})))
        (Lib.N21_3.measurable_some_comp (((hsR m).sub hx).prodMk
          (((hR _ (hsR m)).sub (hL _ (hsR m))).div_const _))) measurable_const
  exact StageLaw.measurable_of_comap (F := fun w : Word => (w.left, w.right))
    (hleft.prodMk hright)

end General

section Chart

variable {k : ℝ} {g : GatePair}

theorem measurable_keyVals : Measurable (keyVals (k := k) (g := g)) := by
  have h1 : Measurable fun q : ShoreKey k g × ℕ => q.1.1.2 (q.2 : ℚ≥0) :=
    measurable_from_prod_countable_left fun m =>
      (measurable_pi_apply (m : ℚ≥0)).comp (measurable_snd.comp measurable_fst)
  have h2 : Measurable fun K : ShoreKey k g => ⌈keyTime K⌉₊ :=
    Nat.measurable_ceil.comp (InteractingSLE.LocalExt.measurable_histTime.comp measurable_fst)
  exact h1.comp (measurable_id.prodMk h2)

theorem keyShift_measurable : Measurable (keyShift (k := k) (g := g)) := by
  unfold keyShift
  by_cases h1 : ∃ j, (recWord k g).xR j = g.y - g.x
  · simp only [dif_pos h1]
    exact ((measurable_pi_apply h1.choose).comp
      (measurable_snd.comp (measurable_snd.comp measurable_keyVals))).sub
      (measurable_fst.comp measurable_keyVals)
  · simp only [dif_neg h1]
    by_cases h2 : ∃ i, (recWord k g).xL i = g.y - g.x
    · simp only [dif_pos h2]
      exact ((measurable_pi_apply h2.choose).comp
        (measurable_fst.comp (measurable_snd.comp measurable_keyVals))).sub
        (measurable_fst.comp measurable_keyVals)
    · simp only [dif_neg h2]
      exact measurable_const

/-- The left and right mark positions of the key word. -/
def posL (K : ShoreKey k g) (i : Fin (recWord k g).left.length) : ℝ :=
  (keyVals K).2.1 i - (keyVals K).1

def posR (K : ShoreKey k g) (j : Fin (recWord k g).right.length) : ℝ :=
  (keyVals K).2.2 j - (keyVals K).1

theorem measurable_posL (i : Fin (recWord k g).left.length) :
    Measurable fun K : ShoreKey k g => posL K i :=
  ((measurable_pi_apply i).comp
    (measurable_fst.comp (measurable_snd.comp measurable_keyVals))).sub
    (measurable_fst.comp measurable_keyVals)

theorem measurable_posR (j : Fin (recWord k g).right.length) :
    Measurable fun K : ShoreKey k g => posR K j :=
  ((measurable_pi_apply j).comp
    (measurable_snd.comp (measurable_snd.comp measurable_keyVals))).sub
    (measurable_fst.comp measurable_keyVals)

/-- All change points of `chartSteps`, indexed by naturals. -/
def chartPos (i : ℕ) (K : ShoreKey k g) : ℝ :=
  if h : 0 < i ∧ i - 1 < (recWord k g).left.length then posL K ⟨i - 1, h.2⟩
  else if h : 0 < i ∧ i - 1 - (recWord k g).left.length < (recWord k g).right.length then
    posR K ⟨i - 1 - (recWord k g).left.length, h.2⟩
  else 0

theorem measurable_chartPos (i : ℕ) : Measurable (chartPos (k := k) (g := g) i) := by
  unfold chartPos
  split_ifs
  exacts [measurable_posL _, measurable_posR _, measurable_const]

theorem chartSteps_changes (K : ShoreKey k g) :
    (chartSteps K).changes = (Finset.range
      (1 + (recWord k g).left.length + (recWord k g).right.length)).image
        fun i => chartPos i K := by
  have e : (chartSteps K).changes = insert 0 ((List.ofFn (posL K) ++
      List.ofFn (posR K)).toFinset) := by
    change insert 0 (((keyWord K).left.map Prod.fst ++
      (keyWord K).right.map Prod.fst).toFinset) = _
    simp only [keyWord, List.map_ofFn]
    rfl
  rw [e]
  ext y
  simp only [Finset.mem_insert, List.mem_toFinset, List.mem_append, List.mem_ofFn,
    Set.mem_range, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro (rfl | ⟨i, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨0, by omega, by simp [chartPos]⟩
    · have hi := i.2
      refine ⟨i.1 + 1, by omega, ?_⟩
      have h : 0 < i.1 + 1 ∧ i.1 + 1 - 1 < (recWord k g).left.length := ⟨by omega, by omega⟩
      unfold chartPos
      rw [dif_pos h]
      exact congrArg (posL K) (Fin.ext (by simp))
    · have hj := j.2
      refine ⟨(recWord k g).left.length + j.1 + 1, by omega, ?_⟩
      have h1 : ¬ (0 < (recWord k g).left.length + j.1 + 1 ∧
          (recWord k g).left.length + j.1 + 1 - 1 < (recWord k g).left.length) := by omega
      have h2 : 0 < (recWord k g).left.length + j.1 + 1 ∧
          (recWord k g).left.length + j.1 + 1 - 1 - (recWord k g).left.length <
            (recWord k g).right.length := ⟨by omega, by omega⟩
      unfold chartPos
      rw [dif_neg h1, dif_pos h2]
      exact congrArg (posR K) (Fin.ext (by simp only; omega))
  · rintro ⟨i, _, rfl⟩
    unfold chartPos
    split_ifs
    exacts [Or.inr (Or.inl ⟨_, rfl⟩), Or.inr (Or.inr ⟨_, rfl⟩), Or.inl rfl]

theorem chartSteps_value (K : ShoreKey k g) (u : ℝ) :
    (chartSteps K).value u =
      (if u < 0 then -(Real.pi / Real.sqrt k) *
          (1 + ∑ i, if u < posL K i then (recWord k g).ρL i else 0)
        else (Real.pi / Real.sqrt k) *
          (1 + ∑ j, if posR K j ≤ u then (recWord k g).ρR j else 0)) + tilt k g := by
  have hsum : ∀ (l : List (ℝ × ℝ)) (P : ℝ → Prop) [DecidablePred P],
      (∑ i ∈ Finset.univ.filter (fun i : Fin l.length => P (l.get i).1), (l.get i).2) =
        (l.map fun q => if P q.1 then q.2 else 0).sum := by
    intro l P _
    rw [Finset.sum_filter]
    exact Fin.sum_univ_fun_getElem l fun q => if P q.1 then q.2 else 0
  have hL : (∑ i ∈ Finset.univ.filter (fun i => u < (keyWord K).xL i), (keyWord K).ρL i) =
      ∑ i, if u < posL K i then (recWord k g).ρL i else 0 := by
    refine (hsum (keyWord K).left (fun t => u < t)).trans ?_
    simp only [keyWord, List.map_ofFn, List.sum_ofFn]
    rfl
  have hR : (∑ j ∈ Finset.univ.filter (fun j => (keyWord K).xR j ≤ u), (keyWord K).ρR j) =
      ∑ j, if posR K j ≤ u then (recWord k g).ρR j else 0 := by
    refine (hsum (keyWord K).right (fun t => t ≤ u)).trans ?_
    simp only [keyWord, List.map_ofFn, List.sum_ofFn]
    rfl
  change InteractingSLE.forceBoundaryData k (keyWord K).ρL (keyWord K).ρR (keyWord K).xL
    (keyWord K).xR u + tilt k g = _
  unfold InteractingSLE.forceBoundaryData
  rw [hL, hR]

theorem measurable_chartSteps_value :
    Measurable fun z : ShoreKey k g × ℝ => (chartSteps z.1).value z.2 := by
  simp only [chartSteps_value]
  refine (Measurable.ite (measurableSet_lt measurable_snd measurable_const) ?_ ?_).add_const _
  · refine (measurable_const.add (Finset.measurable_sum _ fun i _ => ?_)).const_mul _
    exact Measurable.ite (measurableSet_lt measurable_snd ((measurable_posL i).comp measurable_fst))
      measurable_const measurable_const
  · refine (measurable_const.add (Finset.measurable_sum _ fun j _ => ?_)).const_mul _
    exact Measurable.ite (measurableSet_le ((measurable_posR j).comp measurable_fst) measurable_snd)
      measurable_const measurable_const

theorem measurable_chartWord : Measurable (chartWord (k := k) (g := g)) :=
  measurable_steps_word (b := chartSteps) measurable_chartPos chartSteps_changes
    chartSteps_valid measurable_chartSteps_value keyShift_measurable k 0

end Chart

end IGBlueprint.Lib.N27_3
