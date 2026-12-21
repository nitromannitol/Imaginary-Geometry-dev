import IGBlueprint.Lib.N6_3Field
import IGBlueprint.Lib.N6_3Init
import IGBlueprint.Lib.N6_3Match
import IGBlueprint.Lib.N7_1All
import IGBlueprint.Lib.N7_1

/-!
# Node 9.1: the two ends of the reference chord (`EndTrivial (p.reference k)`)

Exact conditional assembly of `IGBlueprint.n9_1`:
- For `0 < k < 4` (`flowing k`), `p.protectedWord k` is `legal`, so exact frozen `IGBlueprint.n6_3`
  supplies `EndTrivial (p.reference k)` directly.
- For `k = 4`, `N7_1All.reversal_four` (sole reviewed carrier `External.WangWuLevel.level_line_reversal`)
  supplies `reverseLaw (chordal 4 w) = chordal 4 w.check` for every `legal` word `w`. Because the
  `N6_3` initial-germ and restart-bridge pipeline (`N6_3Init`, `N6_3Run`, `N6_3Keep`, `N6_3Open`,
  `N6_3Match`, `N6_3Field`, `N6_3Arg`, `N6_3Zero`, `N6_3.n6_3_of_bridges`) relies only on `0 < k`,
  re-assembling those exact steps for `hk : 0 < k` gives `EndTrivial (chordal 4 w)` for every legal
  word `w`, and in particular for `p.protectedWord 4` (`p.reference 4`).

Import closure is 100% `IGBlueprint.S09`-free.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N9_1

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N6_3

/-! ### 1. Legality of `p.protectedWord k` for every valid profile `p` and `0 < k` -/

private theorem val_pos_eq_sum_le {u : Wall} (hu : u.valid) (i : u.Idx) :
    u.val (u.pos i) = u.bottom + ∑ j : u.Idx, if j ≤ i then u.diff j else 0 := by
  unfold Wall.val
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [hu.1.le_iff_le]

private theorem prior_pos_eq_sum_lt {u : Wall} (hu : u.valid) (i : u.Idx) :
    u.prior (u.pos i) = u.bottom + ∑ j : u.Idx, if j < i then u.diff j else 0 := by
  unfold Wall.prior
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [hu.1.lt_iff_lt]

private theorem val_of_ge_pos {u : Wall} {r : ℝ} (hr : ∀ i, u.pos i ≤ r) :
    u.val r = u.top := by
  unfold Wall.val Wall.top
  simp [hr]

private theorem val_change_pos_eq {u : Wall} (f : ℝ → ℝ) (i : (u.change f).Idx) :
    (u.change f).pos i = u.pos (Fin.cast (List.length_map ..) i) := by
  simp only [Wall.change, Wall.pos, List.get_eq_getElem, List.getElem_map, Fin.val_cast]

private theorem diff_change_eq (u : Wall) (f : ℝ → ℝ) (i : (u.change f).Idx) :
    (u.change f).diff i =
      f (u.val (u.pos (Fin.cast (List.length_map ..) i))) -
        f (u.prior (u.pos (Fin.cast (List.length_map ..) i))) := by
  simp only [Wall.change, Wall.diff, Wall.pos, List.get_eq_getElem, List.getElem_map, Fin.val_cast]

private theorem valid_change {u : Wall} (hu : u.valid) (f : ℝ → ℝ) : (u.change f).valid := by
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · rw [val_change_pos_eq, val_change_pos_eq]
    exact hu.1 (by exact hij)
  · rw [val_change_pos_eq]
    exact hu.2 _

private theorem sum_change_prefix {u : Wall} (hu : u.valid) (f : ℝ → ℝ) :
    ∀ (k : ℕ) (hk : k ≤ u.steps.length),
      f u.bottom + ∑ j : u.Idx, (if (j : ℕ) < k then
          f (u.val (u.pos j)) - f (u.prior (u.pos j)) else 0) =
        if hlt : k < u.steps.length then f (u.prior (u.pos ⟨k, hlt⟩)) else f u.top := by
  intro k
  induction k with
  | zero =>
    intro _
    simp only [Nat.not_lt_zero, ↓reduceIte, Finset.sum_const_zero, add_zero]
    split_ifs with hlt
    · congr 1
      rw [prior_pos_eq_sum_lt hu ⟨0, hlt⟩]
      have h0 : ∀ j : u.Idx, ¬ j < ⟨0, hlt⟩ := fun j => not_lt.2 (Nat.zero_le _)
      simp [h0]
    · have hlen : u.steps.length = 0 := Nat.eq_zero_of_not_pos hlt
      congr 1
      unfold Wall.top
      have : IsEmpty u.Idx := by unfold Wall.Idx; rw [hlen]; infer_instance
      simp
  | succ k ih =>
    intro hk
    have hkl : k < u.steps.length := Nat.lt_of_succ_le hk
    have hih := ih (Nat.le_of_lt hkl)
    rw [dif_pos hkl] at hih
    have hsplit : ∑ j : u.Idx, (if (j : ℕ) < k + 1 then
        f (u.val (u.pos j)) - f (u.prior (u.pos j)) else 0) =
      (∑ j : u.Idx, if (j : ℕ) < k then
        f (u.val (u.pos j)) - f (u.prior (u.pos j)) else 0) +
      (f (u.val (u.pos ⟨k, hkl⟩)) - f (u.prior (u.pos ⟨k, hkl⟩))) := by
      have hstep : ∀ j : u.Idx,
          (if (j : ℕ) < k + 1 then f (u.val (u.pos j)) - f (u.prior (u.pos j)) else 0) =
          (if (j : ℕ) < k then f (u.val (u.pos j)) - f (u.prior (u.pos j)) else 0) +
          (if j = ⟨k, hkl⟩ then f (u.val (u.pos j)) - f (u.prior (u.pos j)) else 0) := by
        intro j
        by_cases hjk : (j : ℕ) < k
        · have h1 : (j : ℕ) < k + 1 := Nat.lt_succ_of_lt hjk
          have h2 : j ≠ ⟨k, hkl⟩ := fun he => (ne_of_lt hjk) (congrArg Fin.val he)
          simp [hjk, h1, h2]
        · by_cases heq : (j : ℕ) = k
          · have h1 : (j : ℕ) < k + 1 := by omega
            have h2 : j = ⟨k, hkl⟩ := Fin.ext heq
            simp [hjk, h1, h2]
          · have h1 : ¬ (j : ℕ) < k + 1 := by omega
            have h2 : j ≠ ⟨k, hkl⟩ := fun he => heq (congrArg Fin.val he)
            simp [hjk, h1, h2]
      simp_rw [hstep, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp
    rw [hsplit, ← add_assoc, hih, add_sub_cancel]
    split_ifs with hlt2
    · congr 1
      rw [val_pos_eq_sum_le hu ⟨k, hkl⟩, prior_pos_eq_sum_lt hu ⟨k + 1, hlt2⟩]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      have hiff : j ≤ ⟨k, hkl⟩ ↔ j < ⟨k + 1, hlt2⟩ := by
        show (j : ℕ) ≤ k ↔ (j : ℕ) < k + 1; omega
      simp [hiff]
    · have hlen : u.steps.length = k + 1 := by omega
      congr 1
      rw [val_pos_eq_sum_le hu ⟨k, hkl⟩]
      unfold Wall.top
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj : j ≤ ⟨k, hkl⟩ := by show (j : ℕ) ≤ k; omega
      simp [hj]

private theorem val_change_eq {u : Wall} (hu : u.valid) (f : ℝ → ℝ) (r : ℝ) :
    (u.change f).val r = f (u.val r) := by
  have hS : ∃ k ≤ u.steps.length, ∀ j : u.Idx, u.pos j ≤ r ↔ (j : ℕ) < k := by
    by_cases hne : ∃ j : u.Idx, r < u.pos j
    · let S := Finset.univ.filter fun j : u.Idx => r < u.pos j
      have hSne : S.Nonempty := let ⟨j, hj⟩ := hne; ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩⟩
      let j₀ := S.min' hSne
      have hj₀ : r < u.pos j₀ := (Finset.mem_filter.1 (Finset.min'_mem S hSne)).2
      refine ⟨j₀.1, j₀.2.le, fun j => ?_⟩
      constructor
      · intro hle
        by_contra hge
        exact not_lt.2 hle (hj₀.trans_le (hu.1.monotone (not_lt.1 hge)))
      · intro hlt
        by_contra hgt
        exact not_le.2 hlt (Finset.min'_le S j (Finset.mem_filter.2 ⟨Finset.mem_univ j, not_le.1 hgt⟩))
    · push_neg at hne
      exact ⟨u.steps.length, le_rfl, fun j => ⟨fun _ => j.2, fun _ => hne j⟩⟩
  obtain ⟨k, hk, hiff⟩ := hS
  have hlhs : (u.change f).val r =
      f u.bottom + ∑ j : u.Idx, if (j : ℕ) < k then
        f (u.val (u.pos j)) - f (u.prior (u.pos j)) else 0 := by
    unfold Wall.val
    show f u.bottom + _ = _
    congr 1
    refine Fintype.sum_equiv (finCongr (List.length_map ..)) _ _ fun i => ?_
    let i' : (u.change f).Idx := i
    change (if (u.change f).pos i' ≤ r then (u.change f).diff i' else 0) = _
    rw [val_change_pos_eq, diff_change_eq]
    simp only [hiff]
    rfl
  rw [hlhs, sum_change_prefix hu f k hk]
  split_ifs with hlt
  · congr 1
    rw [prior_pos_eq_sum_lt hu ⟨k, hlt⟩]
    unfold Wall.val
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have hlt_iff : j < ⟨k, hlt⟩ ↔ (j : ℕ) < k := Iff.rfl
    simp only [hiff j, hlt_iff]
  · congr 1
    have hlen : k = u.steps.length := le_antisymm hk (not_lt.1 hlt)
    rw [val_of_ge_pos fun j => (hiff j).2 (hlen ▸ j.2)]

private theorem cum_marks_eq_val {u : Wall} (hu : u.valid) (s : Side) {r : ℝ} (hr : 0 ≤ r) :
    let l := u.marks s
    (∑ i : Fin l.length, if |(l.get i).1| ≤ r then (l.get i).2 else 0) = u.val r := by
  intro l
  have hlen : l.length = u.steps.length + 1 := by simp [l, Wall.marks]
  rw [Fintype.sum_equiv (finCongr hlen) _ (fun i : Fin (u.steps.length + 1) =>
      if |(l.get (Fin.cast hlen.symm i)).1| ≤ r then (l.get (Fin.cast hlen.symm i)).2 else 0)
      (fun i => by simp)]
  rw [Fin.sum_univ_succ]
  have hhead : (if |(l.get (Fin.cast hlen.symm 0)).1| ≤ r then
      (l.get (Fin.cast hlen.symm 0)).2 else 0) = u.bottom := by
    change (if |(0 : ℝ)| ≤ r then u.bottom else 0) = u.bottom
    simp [hr]
  rw [hhead]
  unfold Wall.val
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hget : l.get (Fin.cast hlen.symm i.succ) = (s.sign * u.pos i, u.diff i) := by
    simp only [l, Wall.marks, Wall.pos, Wall.diff, List.get_eq_getElem, Fin.val_cast, Fin.val_succ,
      List.getElem_cons_succ, List.getElem_map]
  rw [hget, abs_mul, Side.abs_sign, one_mul, abs_of_pos (hu.2 i)]

private theorem marks_ordered_left {u : Wall} (hu : u.valid) :
    let l := u.marks .left
    Antitone (fun i : Fin l.length => (l.get i).1) ∧ ∀ i : Fin l.length, (l.get i).1 ≤ 0 := by
  intro l
  have hval : ∀ i : Fin l.length, (l.get i).1 =
      if h0 : (i : ℕ) = 0 then 0 else -u.pos ⟨(i : ℕ) - 1, by
        have := i.2; simp only [l, Wall.marks, List.length_cons, List.length_map] at this; omega⟩ := by
    intro i
    cases i using Fin.cases with
    | zero => simp [l, Wall.marks]
    | succ j =>
      simp only [l, Wall.marks, Wall.pos, Side.sign, List.get_eq_getElem, Fin.val_succ,
        List.getElem_cons_succ, List.getElem_map, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel,
        neg_mul, one_mul]
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · dsimp only
    rw [hval i, hval j]
    split_ifs with hj hi hi
    · exact le_rfl
    · have : (i : ℕ) ≤ (j : ℕ) := hij; omega
    · linarith [hu.2 ⟨(j : ℕ) - 1, by
        have := j.2; simp only [l, Wall.marks, List.length_cons, List.length_map] at this; omega⟩]
    · have hle : (⟨(i : ℕ) - 1, by
          have := i.2; simp only [l, Wall.marks, List.length_cons, List.length_map] at this; omega⟩ : u.Idx) ≤
        ⟨(j : ℕ) - 1, by
          have := j.2; simp only [l, Wall.marks, List.length_cons, List.length_map] at this; omega⟩ := by
        show (i : ℕ) - 1 ≤ (j : ℕ) - 1; have : (i : ℕ) ≤ (j : ℕ) := hij; omega
      linarith [hu.1.monotone hle]
  · rw [hval i]
    split_ifs with hi
    · exact le_rfl
    · linarith [hu.2 ⟨(i : ℕ) - 1, by
        have := i.2; simp only [l, Wall.marks, List.length_cons, List.length_map] at this; omega⟩]

private theorem marks_ordered_right {u : Wall} (hu : u.valid) :
    let l := u.marks .right
    Monotone (fun i : Fin l.length => (l.get i).1) ∧ ∀ i : Fin l.length, 0 ≤ (l.get i).1 := by
  intro l
  have hval : ∀ i : Fin l.length, (l.get i).1 =
      if h0 : (i : ℕ) = 0 then 0 else u.pos ⟨(i : ℕ) - 1, by
        have := i.2; simp only [l, Wall.marks, List.length_cons, List.length_map] at this; omega⟩ := by
    intro i
    cases i using Fin.cases with
    | zero => simp [l, Wall.marks]
    | succ j =>
      simp only [l, Wall.marks, Wall.pos, Side.sign, List.get_eq_getElem, Fin.val_succ,
        List.getElem_cons_succ, List.getElem_map, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel,
        one_mul]
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · dsimp only
    rw [hval i, hval j]
    split_ifs with hi hj hj
    · exact le_rfl
    · exact (hu.2 _).le
    · have : (i : ℕ) ≤ (j : ℕ) := hij; omega
    · have hle : (⟨(i : ℕ) - 1, by
          have := i.2; simp only [l, Wall.marks, List.length_cons, List.length_map] at this; omega⟩ : u.Idx) ≤
        ⟨(j : ℕ) - 1, by
          have := j.2; simp only [l, Wall.marks, List.length_cons, List.length_map] at this; omega⟩ := by
        show (i : ℕ) - 1 ≤ (j : ℕ) - 1; have : (i : ℕ) ≤ (j : ℕ) := hij; omega
      exact hu.1.monotone hle
  · rw [hval i]
    split_ifs with hi
    · exact le_rfl
    · exact (hu.2 _).le

theorem protectedWord_legal {p : Profile} (hp : p.valid) {k : ℝ} (hk : 0 < k) :
    (p.protectedWord k).legal := by
  refine ⟨?_, fun s r hr => ?_⟩
  · have hleft : ∀ l : Marks,
        (Antitone (fun i : Fin l.length => (l.get i).1) ∧ ∀ i : Fin l.length, (l.get i).1 ≤ 0) →
        ∀ l' : Marks,
        (Monotone (fun i : Fin l'.length => (l'.get i).1) ∧ ∀ i : Fin l'.length, 0 ≤ (l'.get i).1) →
        Word.ordered ⟨l, l'⟩ := fun _ h1 _ h2 => ⟨h1.1, h1.2, h2.1, h2.2⟩
    refine hleft _ ?_ _ ?_
    · dsimp only [Profile.protectedWord, Profile.wordFor, Profile.wallWeights]
      split_ifs with hL
      · exact marks_ordered_left (valid_change (hp.1 .left) _)
      · exact ⟨fun i j _ => by fin_cases i; fin_cases j; exact le_rfl,
          fun i => by fin_cases i; exact le_rfl⟩
    · dsimp only [Profile.protectedWord, Profile.wordFor, Profile.wallWeights]
      split_ifs with hR
      · exact marks_ordered_right (valid_change (hp.1 .right) _)
      · exact ⟨fun i j _ => by fin_cases i; fin_cases j; exact le_rfl,
          fun i => by fin_cases i; exact le_rfl⟩
  · have hside : (p.protectedWord k).atSide s = p.wallWeights k abs s := by cases s <;> rfl
    unfold Word.cum
    rw [hside]
    unfold Profile.wallWeights
    split_ifs with hs
    · rw [cum_marks_eq_val (valid_change (hp.1 s) _) s hr, val_change_eq (hp.1 s)]
      unfold avoid
      linarith [abs_nonneg ((p.wall s).val r)]
    · simp only [List.length_singleton, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, List.get_eq_getElem, List.getElem_cons_zero, abs_zero, if_pos hr]
      exact hp.2 fun hnone => hs (Or.inl hnone)

/-! ### 2. The `0 < k` generalization of the `N6_3` initial-germ and restart pipeline -/

/-- Exact `0 < k` version of `N6_3.init_germ_of` (never uses `k < 4`). -/
theorem init_germ_of_pos {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.legal) (hseed : SeedExt k w)
    (T : Set Curve) (hT : Germ stubSeq T) :
    chordal k w T = adjLaw k (w.cum .left 0) (w.cum .right 0) T := by
  have hS : IsStageLaw k w (stageLaw k w) := Classical.epsilon_spec (StageLaw.exists_isStageLaw hk hw.1)
  obtain ⟨e, X, hR, hlaw⟩ := hS
  obtain ⟨hXm, ⟨F, B, hE⟩, hae⟩ := hR
  haveI := hE.1
  have hζ : ∀ᵐ ω ∂e.law, (Drive.life ∘ (Stage.toDrive ∘ X)) ω = ⊤ :=
    InteractingSLE.Theorem14.GW0.ae_lifetime_eq_top_of_neg_two_lt hw.1 (leftAdm hw)
      (rightAdm hw) hE.2
  have hgood : ∀ᵐ ω ∂e.law, (X ω).life = ⊤ ∧ Continuous (X ω).W ∧ (X ω).W 0 = 0 := by
    filter_upwards [hζ, hE.2.2.2.2.2] with ω h1 hp
    rw [h1] at hp
    exact ⟨h1, continuousOn_univ.1 (by simpa using hp.2.2.2.1), hp.1⟩
  have ha : -2 < w.cum .left 0 := hw.2 .left 0 le_rfl
  have hb : -2 < w.cum .right 0 := hw.2 .right 0 le_rfl
  obtain ⟨nL, nR, xL, xR, ρL, ρR, VL', VR', pL, pR, hord, hpL, hpR, hsL, hsR, hE'⟩ :=
    hseed e.law F _ _ _ B _ hE.2
  have hΦ : ∀ᵐ ω ∂e.law, ((fun t => (X ω).W t) ∈ germA T hT ↔
      adjLaw k (w.cum .left 0) (w.cum .right 0) T = 1) := by
    refine InteractingSLE.CfNoReturn.Germ.ae_of_twoSeed hk hord hpL hpR hE' hζ
      (Φ := fun x => (x ∈ germA T hT ↔ adjLaw k (w.cum .left 0) (w.cum .right 0) T = 1)) ?_ ?_
    · intro x x' _ _ _ _ hxx' hx
      rwa [← germ_local (germA_past hT) hxx']
    · intro Q _ 𝓖 Gw Gl Gr Bh ζG hG
      rw [hsL, hsR] at hG
      exact twoSeed_ae hk ha hb hG hT
  have hm : MeasurableSet {ω | (X ω).W ∈ germA T hT} :=
    (measurable_stageW.comp hXm) (measurableSet_germA hT)
  have hval : e.law {ω | (X ω).W ∈ germA T hT} = adjLaw k (w.cum .left 0) (w.cum .right 0) T := by
    rcases adj_germ_zeroOne k _ _ hk ha hb T hT with h0 | h1
    · rw [h0, measure_eq_zero_iff_ae_notMem]
      filter_upwards [hΦ] with ω h hmem
      rw [h0] at h
      exact zero_ne_one (h.1 hmem)
    · rw [h1, ← prob_compl_eq_zero_iff hm, measure_eq_zero_iff_ae_notMem]
      filter_upwards [hΦ] with ω h hmem
      exact hmem (h.2 h1)
  calc chordal k w T = (e.law.map X).map Stage.path T := by
        unfold chordal
        rw [← hlaw.2]
    _ = e.law {ω | (X ω).W ∈ germA T hT} := stage_germ ⟨hXm, ⟨F, B, hE⟩, hae⟩ hgood hT
    _ = _ := hval

/-- Initial germ identification for every `0 < k` and every `legal` word `w`. -/
theorem init_germ_pos {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.legal)
    (T : Set Curve) (hT : Germ stubSeq T) :
    chordal k w T = adjLaw k (w.cum .left 0) (w.cum .right 0) T := by
  have hpL : (seeded w).xL ⟨0, by simp [seeded]⟩ = 0 := rfl
  have hpR : (seeded w).xR ⟨0, by simp [seeded]⟩ = 0 := rfl
  rw [← chordal_more hk hw.1, init_germ_of_pos hk (legal_more hw)
    (seedExt_of_marks (ordered_more hw.1) hpL hpR) T hT, cum_more, cum_more]

/-- Exact `0 < k` version of `N6_3.hterm_run`. -/
theorem hterm_run_pos {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.legal) (N : ℕ) {t : ℝ≥0}
    (ht : 0 < t) (hNt : (rad N ^ 2).toNNReal ≤ t)
    (hlife : ∀ᵐ a ∂stageLaw k w, a.life = ⊤)
    (Θ : Stage → Curve → Curve)
    (hΘ : Measurable[(pastσ w t).prod inferInstance] fun p : Stage × Curve => Θ p.1 p.2)
    (hpath : RunAe k w fun a => ∀ G, Germ stubSeq G →
      (a.path.rev ∈ G ↔ Θ a (rpath w t a) ∈ G))
    (hker : RunAe k w fun a => ∀ G, Germ stubSeq G →
      rker hk w t a (Θ a ⁻¹' G) = termRef k (w.total .right) (w.total .left) G)
    (E : Set (Curve × Curve)) (hE : MeasurableSet E)
    (hs : ∀ y, Germ stubSeq (Prod.mk y ⁻¹' E)) :
    chordal k w {c | (stubSeq N c, c.rev) ∈ E} =
      ∫⁻ c, termRef k (w.total .right) (w.total .left) (Prod.mk (stubSeq N c) ⁻¹' E)
        ∂chordal k w := by
  set β := termRef k (w.total .right) (w.total .left) with hβ
  haveI : IsProbabilityMeasure β := isProbabilityMeasure_ref hk
  obtain ⟨e, X, hR, hXa, hlaw₀⟩ := Classical.epsilon_spec (StageLaw.exists_isStageLaw hk hw.1)
  have hlaw : e.law.map X = stageLaw k w := hlaw₀
  have hch : chordal k w = e.law.map fun ω => Curve.ofRaw (PathMeasurable.raw (X ω)) :=
    chordal_eq_raw hk hw.1 hR
  have hpathω := hpath e X hR hlaw
  have hkerω := hker e X hR hlaw
  obtain ⟨hXm, ⟨F, Bm, hEv⟩, hfg⟩ := hR
  have hY : Measurable fun ω => Curve.ofRaw (PathMeasurable.raw (X ω)) :=
    PathMeasurable.measurable_path'.comp hXm
  rw [← hlaw] at hlife
  have hlifeω := ae_of_ae_map hXm.aemeasurable hlife
  have hstub : ∀ᵐ ω ∂e.law, (X ω).life = ⊤ ∧
      Curve.ofRaw (PathMeasurable.raw (X ω)) = (X ω).path ∧
      stubSeq N (X ω).path = pstub N (X ω) := by
    filter_upwards [hfg, hEv.2.2.2.2.2, hlifeω] with ω h hp hl
    exact ⟨hl, (PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated h.2)).symm,
      (pstub_eq h.2 hl h.1.1 hp.1 N).symm⟩
  set D : Set (Stage × Curve) := {p | (pstub N p.1, Θ p.1 p.2) ∈ E} with hDdef
  have h1 : Measurable[(pastσ w t).prod inferInstance] fun p : Stage × Curve => pstub N p.1 := by
    intro S hS
    have e1 : (fun p : Stage × Curve => pstub N p.1) ⁻¹' S = (pstub N ⁻¹' S) ×ˢ univ := by
      ext p; simp
    rw [e1]
    exact @MeasurableSet.prod Stage Curve (pastσ w t) _ _ _
      (measurable_pstub_past w N hNt hS) MeasurableSet.univ
  have hD : MeasurableSet[(pastσ w t).prod inferInstance] D := (h1.prodMk hΘ) hE
  have hDb : MeasurableSet D := prod_past_le w t D hD
  have hT : MeasurableSet {a : Stage | (t : ℝ≥0∞) < a.life} :=
    measurableSet_lt measurable_const PathMeasurable.measurable_life
  have hSm : MeasurableSet {a : Stage | (t : ℝ≥0∞) < a.life ∧ (a, rpath w t a) ∈ D} :=
    hT.inter ((measurable_id.prodMk (measurable_rpath w t)) hDb)
  have hmk := markov_past hk hw.1 ht hD
  have hL : chordal k w {c | (stubSeq N c, c.rev) ∈ E} =
      stageLaw k w {a | (t : ℝ≥0∞) < a.life ∧ (a, rpath w t a) ∈ D} := by
    rw [hch, Measure.map_apply hY (s := {c : Curve | (stubSeq N c, c.rev) ∈ E})
      ((measurable_stubRev N) hE), ← hlaw, Measure.map_apply hXm hSm]
    refine measure_congr (Filter.eventuallyEq_set.2 ?_)
    filter_upwards [hstub, hpathω] with ω h hp
    obtain ⟨hl, hc, hst⟩ := h
    have hmem := hp (Prod.mk (pstub N (X ω)) ⁻¹' E) (hs _)
    simp only [mem_preimage, mem_setOf_eq, hc, hst, hl, ENNReal.coe_lt_top, true_and, hDdef]
    exact hmem
  have hβm : Measurable fun y : Curve => β (Prod.mk y ⁻¹' E) := measurable_measure_prodMk_left hE
  have hTae : ∀ᵐ a ∂stageLaw k w, a ∈ {a : Stage | (t : ℝ≥0∞) < a.life} := by
    rw [← hlaw]
    refine (ae_map_iff hXm.aemeasurable hT).2 ?_
    filter_upwards [hlifeω] with ω hl
    show (t : ℝ≥0∞) < (X ω).life
    rw [hl]
    exact ENNReal.coe_lt_top
  rw [hL, hmk, Measure.restrict_eq_self_of_ae_mem hTae]
  haveI := isFiniteKernel_rker hk w t
  have hκm : Measurable fun a => rker hk w t a (Prod.mk a ⁻¹' D) :=
    Kernel.measurable_kernel_prodMk_left hDb
  have hR1 : ∫⁻ a, rker hk w t a (Prod.mk a ⁻¹' D) ∂(e.law.map X) =
      ∫⁻ a, β (Prod.mk (pstub N a) ⁻¹' E) ∂(e.law.map X) := by
    rw [lintegral_map hκm hXm, lintegral_map (f := fun a => β (Prod.mk (pstub N a) ⁻¹' E))
      (hβm.comp (measurable_pstub N)) hXm]
    refine lintegral_congr_ae ?_
    filter_upwards [hkerω] with ω ha
    exact ha (Prod.mk (pstub N (X ω)) ⁻¹' E) (hs _)
  rw [← hlaw, hR1, lintegral_map (f := fun a => β (Prod.mk (pstub N a) ⁻¹' E))
    (hβm.comp (measurable_pstub N)) hXm, hch,
    lintegral_map (f := fun c => β (Prod.mk (stubSeq N c) ⁻¹' E))
      (hβm.comp (measurable_stub _)) hY]
  refine lintegral_congr_ae ?_
  filter_upwards [hstub] with ω h
  obtain ⟨-, hc, hst⟩ := h
  simp only [Function.comp_apply, hc, hst]

/-- Exact `0 < k` version of `N6_3.chart_ident0`. -/
theorem chart_ident0_pos {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.legal) {w' : Word}
    (hw' : w'.legal) (hid : TermIdent k w') (hL : w'.total .left = w.total .left)
    (hR : w'.total .right = w.total .right) {f : SphereMap}
    (hf : KeepsTarget0 k (w.total .right) (w.total .left) f) (G : Set Curve)
    (hG : Germ stubSeq G) :
    chordal k w' ((fun x : Curve => x.rev.map f) ⁻¹' G) =
      termRef k (w.total .right) (w.total .left) G := by
  obtain ⟨hfc, hft⟩ := hf
  haveI := StageLaw.isProbabilityMeasure_chordal hk hw'.1
  haveI := isProbabilityMeasure_ref (a := w.total .right) (b := w.total .left) hk
  have h01 := zeroOne_exchange fun T hT =>
    adj_germ_zeroOne k _ _ hk (total_gt hw .right) (total_gt hw .left) T hT
  have hm : Measurable fun x : Curve => x.rev.map f :=
    (N61_1.measurable_cmap hfc).comp N17_2Rev.continuous_rev.measurable
  haveI : IsProbabilityMeasure ((chordal k w').map fun x : Curve => x.rev.map f) :=
    inferInstance
  have hval : ∀ G, Germ stubSeq G → ((chordal k w').map fun x : Curve => x.rev.map f) G =
      termRef k (w.total .right) (w.total .left) ((fun c : Curve => c.map f) ⁻¹' G) := by
    intro G hG
    have hGf := (hft G hG).1
    rw [Measure.map_apply hm (germ_measurable (measurable_stub _) hG)]
    have e1 : chordal k w' ((fun x : Curve => x.rev.map f) ⁻¹' G) =
        chordal k w' (Curve.rev ⁻¹' (S0 ∩ (fun c : Curve => c.map f) ⁻¹' G)) := by
      refine measure_congr (Filter.eventuallyEq_set.2 ?_)
      filter_upwards [ae_finish_legal hk hw'] with c hc
      simp only [mem_preimage, mem_inter_iff, S0, mem_setOf_eq, start_rev, hc, true_and]
    have e2 : termRef k (w.total .right) (w.total .left) (S0 ∩ (fun c : Curve => c.map f) ⁻¹' G) =
        termRef k (w.total .right) (w.total .left) ((fun c : Curve => c.map f) ⁻¹' G) := by
      refine measure_congr (Filter.eventuallyEq_set.2 ?_)
      filter_upwards [ae_start_termRef hk (w.total .right) (w.total .left)] with c hc
      simp only [mem_inter_iff, hc, true_and]
    rw [e1, hid _ hGf, hL, hR, e2]
  have h := eq_of_null h01 (fun G hG h0 => by rw [hval G hG]; exact (hft G hG).2 h0) G hG
  rw [← h, Measure.map_apply hm (germ_measurable (measurable_stub _) hG)]

/-- Exact `0 < k` version of `N6_3Field.n6_3_of_hid`. -/
theorem endTrivial_of_hid_pos {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.legal)
    (hid : ∀ w' : Word, w'.legal → TermIdent k w') :
    EndTrivial (chordal k w) ∧ CommonGerm (twoEnds (chordal k w)) (endReference k w) := by
  have hlife := ae_life_legal hk hw
  have hsemi := N6_3Arg.hsemi_of_rest hw (N6_3Field.hrest_of hk hw)
  have hnull : ∀ t : ℝ≥0, 0 < t → RunAe k w fun a => ∀ G, Germ stubSeq G →
      termRef k (w.total .right) (w.total .left) G = 0 →
        termRef k (w.total .right) (w.total .left)
          ((fun c : Curve => c.map (N6_3Inv.uzChart a.toDrive.realDriver t)) ⁻¹' G) = 0 :=
    fun t ht =>
      ((uzChart_cont_run hk hw ht).and
        ((hsemi t ht).mono fun _ h => openLaunch_of_seg (N6_3Nest.segLaunch_of_semi h))).mono
        fun _ h G hG h0 =>
          null_of_open hk (total_gt hw .right) (total_gt hw .left) h.1 h.2 G hG h0
  have hG1 : ∀ T, Germ stubSeq T →
      ZeroOne (adjLaw k (w.cum .left 0) (w.cum .right 0)) T ∧
      ZeroOne (adjLaw k (w.total .right) (w.total .left)) T := fun T hT =>
    ⟨adj_germ_zeroOne k _ _ hk (hw.2 .left 0 le_rfl) (hw.2 .right 0 le_rfl) T hT,
     adj_germ_zeroOne k _ _ hk (total_gt hw .right) (total_gt hw .left) T hT⟩
  refine n6_3_of_bridges k w hk hG1 (fun T hT => init_germ_pos hk hw T hT) fun N E hE hs => ?_
  let t : ℝ≥0 := (rad N ^ 2).toNNReal
  have ht : 0 < t := Real.toNNReal_pos.2 (pow_pos (rad_pos N) 2)
  have hchart : RunAe k w fun a => ∃ f : SphereMap,
      KeepsTarget0 k (w.total .right) (w.total .left) f ∧ ∀ x, regRead t a x = x.rev.map f :=
    ((((uzChart_cont_run hk hw ht).and (germ_run hk hw ht)).and
      (hnull t ht)).and (regRead_run hk hw ht)).mono fun _ h =>
        ⟨_, ⟨h.1.1.1, fun G hG => ⟨h.1.1.2 G hG, h.1.2 G hG⟩⟩, fun x => by rw [h.2]; rfl⟩
  have hker : RunAe k w fun a => ∀ G, Germ stubSeq G →
      rker hk w t a (regRead t a ⁻¹' G) = termRef k (w.total .right) (w.total .left) G := by
    refine ((((RunAe.of_ae hlife).and (RunAe.of_ae (ae_legal_reword hk hw t hlife))).and hchart).and
      (RunAe.of_ae (ae_rker hk hw.1 ht))).mono ?_
    rintro a ⟨⟨⟨hl, hleg⟩, hch⟩, hr⟩ G hG
    have htl : (t : ℝ≥0∞) < a.life := by rw [hl]; exact ENNReal.coe_lt_top
    obtain ⟨f, hf, hΘ⟩ := hch
    have e : regRead t a = fun x : Curve => x.rev.map f := funext hΘ
    rw [← hr htl, e]
    exact chart_ident0_pos hk hw (hleg htl) (hid _ (hleg htl)) (total_reword a w t .left)
      (total_reword a w t .right) hf G hG
  have hpath : RunAe k w fun a => ∀ G, Germ stubSeq G →
      (a.path.rev ∈ G ↔ regRead t a (rpath w t a) ∈ G) :=
    ((hpath_run hk hw ht).and (regRead_run hk hw ht)).mono fun _ h G hG => by
      rw [h.2]; exact h.1 G hG
  exact hterm_run_pos hk hw N ht le_rfl hlife (regRead t) (measurable_regRead w ht)
    hpath hker E hE hs

/-! ### 3. Terminal identification at `κ = 4` via `N7_1All.reversal_four` -/

private theorem cum_check_zero (w : Word) (t : Side) : w.check.cum t.opp 0 = w.total t := by
  have e : w.check.atSide t.opp = w.checkSide t := by cases t <;> rfl
  rw [N6_3.cum_eq', e, N7_1K.cum_checkSide w t le_rfl, N7_1H.total_eq w t]
  congr 1
  refine List.map_congr_left fun m _ => ?_
  by_cases hm : m.1 = 0
  · simp [hm]
  · have hpos : 0 < |m.1|⁻¹ := inv_pos.2 (abs_pos.2 hm)
    simp [hm, hpos]

/-- Terminal germ identification for every legal word at `κ = 4`. -/
theorem termIdent_four (w : Word) (hw : w.legal) : TermIdent 4 w := by
  intro G hG
  have hk4 : (0 : ℝ) < 4 := by norm_num
  set G' : Set Curve := N1_1.cmap iso_exchange ⁻¹' G with hG'def
  have hG' : Germ stubSeq G' := germ_preimage_exchange hG
  have hGm : MeasurableSet G := germ_measurable (measurable_stub _) hG
  have hG'm : MeasurableSet G' := germ_measurable (measurable_stub _) hG'
  have hrev_eq : reverseLaw (chordal 4 w) G' = chordal 4 w (Curve.rev ⁻¹' G) := by
    rw [N7_1.reverseLaw_eq]
    unfold inChart
    rw [N1_1.map_eq_cmap' iso_exchange,
      Measure.map_apply (N1_1.measurable_cmap iso_exchange) hG'm,
      Measure.map_apply N17_2Rev.continuous_rev.measurable
        ((N1_1.measurable_cmap iso_exchange) hG'm)]
    congr 1
    ext c
    simp only [mem_preimage, hG'def]
    have hinv : N1_1.cmap iso_exchange (N1_1.cmap iso_exchange c.rev) = c.rev := by
      have h1 : N1_1.cmap iso_exchange (N1_1.cmap iso_exchange c.rev) =
          (c.rev.map exchange).map exchange := by
        rw [← N1_1.map_eq_cmap iso_exchange, ← N1_1.map_eq_cmap iso_exchange]
      rw [h1, N17_2Chart.map_map isCompact_univ isCompact_univ (subset_univ _)
        iso_exchange.continuous.continuousOn iso_exchange.continuous.continuousOn]
      have hcomp : exchange ∘ exchange = id := funext N3_2.exchange_exchange
      rw [hcomp, N1_1.map_id]
    rw [hinv]
  have hwc : w.check.legal := N7_1K.legal_check hw
  have hinit := init_germ_pos hk4 hwc G' hG'
  have hL : w.check.cum .left 0 = w.total .right := by
    simpa [Side.opp] using cum_check_zero w .right
  have hR : w.check.cum .right 0 = w.total .left := by
    simpa [Side.opp] using cum_check_zero w .left
  rw [← hrev_eq, N7_1All.reversal_four w hw, hinit, hL, hR]
  unfold termRef inChart
  rw [N1_1.map_eq_cmap' iso_exchange, Measure.map_apply (N1_1.measurable_cmap iso_exchange) hGm]

/-- End triviality at `κ = 4` for every legal word `w`. -/
theorem endTrivial_four (w : Word) (hw : w.legal) : EndTrivial (chordal 4 w) :=
  (endTrivial_of_hid_pos (by norm_num : (0 : ℝ) < 4) hw termIdent_four).1

/-! ### 4. Main conditional assembly for Node 9.1 -/

/-- **Node 9.1 (`IGBlueprint.n9_1`)**, conditional on exact frozen `IGBlueprint.n6_3` for `0 < k < 4`
(and using `N7_1All.reversal_four`, sole reviewed external `WangWuLevel.level_line_reversal`, for `k = 4`). -/
theorem n9_1_of_n6_3
    (h63 : ∀ (k : ℝ) (w : Word), flowing k → w.legal →
      EndTrivial (chordal k w) ∧ CommonGerm (twoEnds (chordal k w)) (endReference k w))
    (k : ℝ) (p : Profile) (hk : ordinary k) (hp : p.valid) :
    EndTrivial (p.reference k) := by
  have hleg : (p.protectedWord k).legal := protectedWord_legal hp hk.1
  rcases lt_or_eq_of_le hk.2 with hlt | rfl
  · exact (h63 k (p.protectedWord k) ⟨hk.1, hlt⟩ hleg).1
  · exact endTrivial_four (p.protectedWord 4) hleg

end IGBlueprint.Lib.N9_1
