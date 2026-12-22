import IGBlueprint.Lib.N27_3_CutStop
import IGBlueprint.Lib.N25_6MaxCutRead
import IGBlueprint.Lib.N25_6Clock

/-! Node 27.3, slit reading: the stop "first exit from a window, or first visit of a closed set
after the time `r`, truncated at `s`". With `K` the complement of a disk about the ray this is the
exit time of the disk, clipped at the level. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N27_3

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N27_1

/-- The first time of exit from `V` or of a visit to `K` at a time `≥ r`, truncated at `s`. -/
def diskStop (K : Set ℂ) (r s : ℝ) (V : Window) (a : PlaneRay) : ℝ :=
  sInf (insert s {u | a.η u ∉ points V ∨ (r ≤ u ∧ a.η u ∈ K)})

theorem diskStop_split (s r : ℝ) (K : Set ℂ) (V : Window) (a : PlaneRay) :
    insert s {u | a.η u ∉ points V ∨ (r ≤ u ∧ a.η u ∈ K)}
      = insert s {u | a.η u ∉ points V} ∪ {u | r ≤ u ∧ a.η u ∈ K} := by
  rw [insert_union]
  rfl

theorem diskStop_eq (K : Set ℂ) (r s : ℝ) (V : Window) (a : PlaneRay)
    [Decidable ({u | r ≤ u ∧ a.η u ∈ K}.Nonempty ∧ BddBelow {u | a.η u ∉ points V})] :
    diskStop K r s V a =
      if {u | r ≤ u ∧ a.η u ∈ K}.Nonempty ∧ BddBelow {u | a.η u ∉ points V} then
        min (cutStop V s a) (sInf {u | r ≤ u ∧ a.η u ∈ K})
      else cutStop V s a := by
  have hH : BddBelow {u | r ≤ u ∧ a.η u ∈ K} := ⟨r, fun u hu => hu.1⟩
  unfold diskStop cutStop
  rw [diskStop_split]
  split_ifs with h
  · exact csInf_union (h.2.insert s) (insert_nonempty _ _) hH h.1
  · by_cases hb : BddBelow {u | a.η u ∉ points V}
    · have h0 : {u | r ≤ u ∧ a.η u ∈ K} = ∅ :=
        not_nonempty_iff_eq_empty.1 fun hne => h ⟨hne, hb⟩
      rw [h0, union_empty]
    · have h1 : ¬ BddBelow (insert s {u | a.η u ∉ points V}) := fun hc =>
        hb (hc.mono (subset_insert _ _))
      rw [Real.sInf_of_not_bddBelow h1, Real.sInf_of_not_bddBelow]
      exact fun hc => h1 (hc.mono subset_union_left)

theorem measurable_diskStop {K : Set ℂ} (hK : IsClosed K) (r s : ℝ) (V : Window) :
    Measurable fun e : N24_5.Good => diskStop K r s V e.1 := by
  classical
  set H : N24_5.Good → Set ℝ := fun e => {u | r ≤ u ∧ e.1.η u ∈ K} with hHd
  have hHb : ∀ e, BddBelow (H e) := fun e => ⟨r, fun u hu => hu.1⟩
  have hHc : ∀ e : N24_5.Good, IsClosed (H e) := fun e =>
    (isClosed_Ici (a := r)).inter (hK.preimage e.2.2.1)
  have hle : ∀ (x : ℝ) (e : N24_5.Good), (H e).Nonempty →
      (sInf (H e) ≤ x ↔ (e : PlaneRay) ∈ N29_2Seq.hits K r x) := by
    intro x e hne
    constructor
    · intro h
      have hm := (hHc e).csInf_mem hne (hHb e)
      exact ⟨sInf (H e), ⟨hm.1, h⟩, hm.2⟩
    · rintro ⟨u, hu, huK⟩
      exact (csInf_le (hHb e) (show u ∈ H e from ⟨hu.1, huK⟩)).trans hu.2
  have hne : MeasurableSet {e : N24_5.Good | (H e).Nonempty} := by
    have he : {e : N24_5.Good | (H e).Nonempty} = ⋃ n : ℕ,
        (Subtype.val : N24_5.Good → PlaneRay) ⁻¹' N29_2Seq.hits K r (r + n) := by
      ext e
      simp only [mem_setOf_eq, mem_iUnion, mem_preimage]
      constructor
      · rintro ⟨u, hu⟩
        obtain ⟨n, hn⟩ := exists_nat_ge (u - r)
        exact ⟨n, u, ⟨hu.1, by linarith⟩, hu.2⟩
      · rintro ⟨n, u, hu, huK⟩
        exact ⟨u, hu.1, huK⟩
    rw [he]
    exact MeasurableSet.iUnion fun n => N29_2Seq.measurableSet_val_hits hK _ _
  have hinf : Measurable fun e : N24_5.Good => sInf (H e) := by
    refine measurable_of_Iic fun x => ?_
    have he : (fun e : N24_5.Good => sInf (H e)) ⁻¹' Iic x
        = ({e : N24_5.Good | (H e).Nonempty} ∩
            (Subtype.val : N24_5.Good → PlaneRay) ⁻¹' N29_2Seq.hits K r x) ∪
          ({e : N24_5.Good | (H e).Nonempty}ᶜ ∩ {_e | (0 : ℝ) ≤ x}) := by
      ext e
      by_cases h : (H e).Nonempty
      · simp only [mem_preimage, mem_Iic, mem_union, mem_inter_iff, mem_setOf_eq, mem_compl_iff,
          h, true_and, not_true_eq_false, false_and, or_false]
        exact hle x e h
      · have h0 : H e = ∅ := not_nonempty_iff_eq_empty.1 h
        simp only [mem_preimage, mem_Iic, mem_union, mem_inter_iff, mem_setOf_eq, mem_compl_iff,
          h, false_and, not_false_eq_true, true_and, false_or]
        rw [h0, Real.sInf_empty]
    rw [he]
    exact (hne.inter (N29_2Seq.measurableSet_val_hits hK _ _)).union
      (hne.compl.inter (MeasurableSet.const _))
  have hEc : IsClosed (points V)ᶜ := V.isOpen.isClosed_compl
  have hbb : MeasurableSet {e : N24_5.Good | BddBelow {u | e.1.η u ∉ points V}} := by
    have he : {e : N24_5.Good | BddBelow {u | e.1.η u ∉ points V}}
        = (Subtype.val : N24_5.Good → PlaneRay) ⁻¹'
          ⋃ c : ℕ, ⋂ n : ℕ, (N29_2Seq.hits (points V)ᶜ (-(c : ℝ) - n) (-c))ᶜ := by
      ext e
      exact N29_2Seq.bddBelow_iff (e := e.1) (K := (points V)ᶜ)
    rw [he]
    simp only [preimage_iUnion, preimage_iInter, preimage_compl]
    exact MeasurableSet.iUnion fun c => MeasurableSet.iInter fun n =>
      (N29_2Seq.measurableSet_val_hits hEc _ _).compl
  have he : (fun e : N24_5.Good => diskStop K r s V e.1) = fun e : N24_5.Good =>
      if (H e).Nonempty ∧ BddBelow {u | e.1.η u ∉ points V} then
        min (cutStop V s e.1) (sInf (H e))
      else cutStop V s e.1 := by
    funext e
    exact diskStop_eq K r s V e.1
  rw [he]
  exact Measurable.ite (hne.inter hbb) ((measurable_cutStop V s).min hinf)
    (measurable_cutStop V s)

/-- `diskStop` is determined by the past on rays with continuous tip and bounded-below exit set. -/
theorem galm_diskStop {K : Set ℂ} (hK : IsClosed K) {r s : ℝ} {V : Window} {a : PlaneRay}
    (hc : Continuous a.η) (hb : BddBelow {u | a.η u ∉ points V}) :
    Galmarino.Galm (diskStop K r s V) a := by
  set S : PlaneRay → Set ℝ := fun b =>
    insert s {u | b.η u ∉ points V ∨ (r ≤ u ∧ b.η u ∈ K)} with hS
  have hcl : ∀ b : PlaneRay, Continuous b.η → IsClosed (S b) := by
    intro b hbc
    have h1 : IsClosed ({u | b.η u ∉ points V} ∪ {u | r ≤ u ∧ b.η u ∈ K}) :=
      (V.isOpen.isClosed_compl.preimage hbc).union
        ((isClosed_Ici (a := r)).inter (hK.preimage hbc))
    have h2 := (isClosed_singleton (x := s)).union h1
    rwa [← insert_eq] at h2
  have hbi : BddBelow (S a) := by
    refine BddBelow.insert s ?_
    exact hb.union (⟨r, fun u hu => hu.1⟩ : BddBelow {u | r ≤ u ∧ a.η u ∈ K})
  have hmem : diskStop K r s V a ∈ S a := (hcl a hc).csInf_mem (insert_nonempty _ _) hbi
  have hle : diskStop K r s V a ≤ s := csInf_le hbi (mem_insert _ _)
  have hout : ∀ u < diskStop K r s V a, a.η u ∈ points V ∧ (r ≤ u → a.η u ∉ K) := by
    intro u hu
    constructor
    · by_contra h
      exact hu.not_ge (csInf_le hbi (mem_insert_of_mem _ (Or.inl h)))
    · intro hr h
      exact hu.not_ge (csInf_le hbi (mem_insert_of_mem _ (Or.inr ⟨hr, h⟩)))
  intro t
  have hη : ∀ u, (a.absolute t).η u = a.η (min t u) := fun _ => rfl
  constructor
  · intro ht
    have hlow : ∀ u ∈ S (a.absolute t), diskStop K r s V a ≤ u := by
      intro u hu
      rcases hu with rfl | hu
      · exact hle
      · by_contra h
        push Not at h
        have hm : min t u = u := min_eq_right (h.le.trans ht)
        rcases hu with hu | ⟨hr, hu⟩
        · rw [hη, hm] at hu
          exact hu (hout u h).1
        · rw [hη, hm] at hu
          exact (hout u h).2 hr hu
    have hmem' : diskStop K r s V a ∈ S (a.absolute t) := by
      rcases hmem with h | h
      · rw [h]
        exact mem_insert _ _
      · refine mem_insert_of_mem _ ?_
        have hm : min t (diskStop K r s V a) = diskStop K r s V a := min_eq_right ht
        rcases h with h | ⟨hr, h⟩
        · refine Or.inl ?_
          rw [hη, hm]
          exact h
        · refine Or.inr ⟨hr, ?_⟩
          rw [hη, hm]
          exact h
    exact le_antisymm (csInf_le ⟨_, hlow⟩ hmem') (le_csInf ⟨_, hmem'⟩ hlow)
  · intro ht
    have hac : Continuous (a.absolute t).η := by
      have : (a.absolute t).η = fun u => a.η (min t u) := funext hη
      rw [this]
      exact hc.comp (continuous_const.min continuous_id)
    have hgt : ∀ u ∈ S (a.absolute t), t < u := by
      intro u hu
      rcases hu with rfl | hu
      · exact ht.trans_le hle
      · by_contra h
        push Not at h
        have hm : min t u = u := min_eq_right h
        have hu' := hout u (h.trans_lt ht)
        rcases hu with hu | ⟨hr, hu⟩
        · rw [hη, hm] at hu
          exact hu hu'.1
        · rw [hη, hm] at hu
          exact hu'.2 hr hu
    have hbd : BddBelow (S (a.absolute t)) := ⟨t, fun u hu => (hgt u hu).le⟩
    exact hgt _ ((hcl _ hac).csInf_mem (insert_nonempty _ _) hbd)

/-- The stop is a chain stop on laws of exit rays, and it precedes the exit. -/
theorem chainStop_disk {P : Measure PlaneRay} {V : Window} {K : Set ℂ} (hK : IsClosed K)
    (r s : ℝ) (hV0 : 0 ∈ points V) (hb : Bornology.IsBounded (points V))
    (hP : ∀ᵐ a ∂P, ∃ e : PlaneRay, e.generated ∧ Continuous e.X ∧ a = e.exitRay V) :
    RadStop.ChainStop P (diskStop K r s V) ∧ ∀ᵐ a ∂P, diskStop K r s V a ≤ a.exitTime V := by
  refine ⟨RadStop.chainStop_of_galm (measurable_diskStop hK r s V) (hP.mono ?_), hP.mono ?_⟩
  · rintro a ⟨e, hg, hX, rfl⟩
    have hc : e.exitRay V ∈ N20_0.planeCont :=
      CodedAE.cont_absolute (RadStop.good_cont (RadCap.good_of_generated hg hX)) (e.exitTime V)
    exact ⟨⟨hc.1.1, hc.1.2, hc.2⟩,
      galm_diskStop hK hc.1.2 (exitSet_exitRay hg hV0 hb).2⟩
  · rintro a ⟨e, hg, -, rfl⟩
    obtain ⟨h1, h2⟩ := exitSet_exitRay hg hV0 hb
    refine le_csInf h1 fun u hu => ?_
    refine csInf_le ?_ (mem_insert_of_mem _ (Or.inl hu))
    exact BddBelow.insert s (h2.union (⟨r, fun v hv => hv.1⟩ :
      BddBelow {v | r ≤ v ∧ (e.exitRay V).η v ∈ K}))

/-- The cut at the disk stop of level `n`. -/
def levelStop (K : Set ℂ) (r s : ℝ) (U : Window) (n : ℕ) (γ : Ray) : ℝ × PlaneRay :=
  let t := diskStop K r s (exhauster U n) (γ n)
  (t, (γ n).absolute t)

theorem levelStop_common {U : Window} {γ : Ray} (hEx : Exhausts U (exhauster U))
    (hC : Ray.consistent (exhauster U) γ)
    (hAd : ∀ n, (γ n).admissibleTo (Ray.endTime U γ n))
    (hCont : ∀ n, γ n ∈ N20_0.planeCont) (hne : ∀ n, {u | (γ n).η u ∉ points (exhauster U n)}.Nonempty)
    (hbdd : ∀ n, BddBelow {u | (γ n).η u ∉ points (exhauster U n)})
    {K : Set ℂ} (hK : IsClosed K) (r s : ℝ) {n j : ℕ} (hnj : n ≤ j) :
    (levelStop K r s U j γ ∈ N25_6.beforeLevel (exhauster U n) ↔
        diskStop K r s (exhauster U n) (γ n) < Ray.endTime U γ n) ∧
      (diskStop K r s (exhauster U n) (γ n) < Ray.endTime U γ n →
        levelStop K r s U j γ = levelStop K r s U n γ) := by
  obtain ⟨hT, hAbs⟩ := N25_6.ordered_absolute_record hEx hC hAd hnj
  set T := Ray.endTime U γ n with hTd
  set σn := diskStop K r s (exhauster U n) (γ n) with hσn
  set σj := diskStop K r s (exhauster U j) (γ j) with hσj
  have hηc : ∀ i, Continuous (γ i).η := fun i => (hCont i).1.2
  have heta : ∀ u ≤ T, (γ n).η u = (γ j).η u := by
    intro u hu
    have he := congrArg (fun e : PlaneRay => e.η u) (hAbs u hu)
    simpa only [PlaneRay.absolute, Function.comp_apply, min_self] using he
  have hsub : ∀ {i m : ℕ}, i ≤ m → points (exhauster U i) ⊆ points (exhauster U m) := by
    intro i m h
    induction h with
    | refl => exact subset_rfl
    | step _ ih => exact ih.trans (subset_closure.trans (hEx.1 _).2.2)
  have hnE : T = sInf {u | (γ n).η u ∉ points (exhauster U n)} := rfl
  have hclE : IsClosed {u | (γ n).η u ∉ points (exhauster U n)} :=
    (exhauster U n).isOpen.isClosed_compl.preimage (hηc n)
  have hTout : (γ n).η T ∉ points (exhauster U n) := hclE.csInf_mem (hne n) (hbdd n)
  have hTin : ∀ t < T, (γ n).η t ∈ points (exhauster U n) := by
    intro t ht
    by_contra h
    exact ht.not_ge (csInf_le (hbdd n) h)
  set S : ℕ → Set ℝ := fun i =>
    insert s {u | (γ i).η u ∉ points (exhauster U i) ∨ (r ≤ u ∧ (γ i).η u ∈ K)} with hS
  have hbi : ∀ i, BddBelow (S i) := fun i => BddBelow.insert s
    ((hbdd i).union (⟨r, fun v hv => hv.1⟩ : BddBelow {v | r ≤ v ∧ (γ i).η v ∈ K}))
  have hmem : ∀ i, sInf (S i) ∈ S i := by
    intro i
    have h1 : IsClosed ({u | (γ i).η u ∉ points (exhauster U i)} ∪
        {u | r ≤ u ∧ (γ i).η u ∈ K}) :=
      ((exhauster U i).isOpen.isClosed_compl.preimage (hηc i)).union
        ((isClosed_Ici (a := r)).inter (hK.preimage (hηc i)))
    have h2 : IsClosed (S i) := by
      have h3 := (isClosed_singleton (x := s)).union h1
      rwa [← insert_eq] at h3
    exact h2.csInf_mem (insert_nonempty _ _) (hbi i)
  have hdown : ∀ u < T, u ∈ S j → u ∈ S n := by
    intro u hu h
    rcases h with h | h | ⟨hr, h⟩
    · exact Or.inl h
    · rw [← heta u hu.le] at h
      exact absurd (hsub hnj (hTin u hu)) h
    · rw [← heta u hu.le] at h
      exact Or.inr (Or.inr ⟨hr, h⟩)
  have hup : ∀ u < T, u ∈ S n → u ∈ S j := by
    intro u hu h
    rcases h with h | h | ⟨hr, h⟩
    · exact Or.inl h
    · exact absurd (hTin u hu) h
    · rw [heta u hu.le] at h
      exact Or.inr (Or.inr ⟨hr, h⟩)
  have h1 : σn < T → σj = σn := by
    intro h
    have hj : σj ≤ σn := csInf_le (hbi j) (hup _ h (hmem n))
    exact le_antisymm hj (csInf_le (hbi n) (hdown _ (hj.trans_lt h) (hmem j)))
  have h2 : σj < T → σj = σn := by
    intro h
    have hn : σn ≤ σj := csInf_le (hbi n) (hdown _ h (hmem j))
    exact le_antisymm (csInf_le (hbi j) (hup _ (hn.trans_lt h) (hmem n))) hn
  have hIff := N22_1.hitPast_absolute_iff (e := γ j) (V := exhauster U n) (T := T) (hCont j)
    (by rw [← heta T le_rfl]; exact hTout)
    (fun t ht => by rw [← heta t ht.le]; exact hTin t ht) (s := σj)
  refine ⟨?_, fun h => ?_⟩
  · change (γ j).absolute σj ∉ N22_1.hitPast (exhauster U n) ↔ σn < T
    rw [hIff, not_le]
    exact ⟨fun h => h2 h ▸ h, fun h => (h1 h).symm ▸ h⟩
  · have h' := h1 h
    have he : (γ j).absolute σn = (γ n).absolute σn := (hAbs σn h.le).symm
    show (σj, (γ j).absolute σj) = (σn, (γ n).absolute σn)
    rw [h', he]

end IGBlueprint.Lib.N27_3
