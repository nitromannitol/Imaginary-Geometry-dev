import IGBlueprint.Lib.N77_1FinMixAna
import IGBlueprint.Lib.N78_DecHgt
import IGBlueprint.Lib.N78_1FinWrdB

/-! Node 78.1, the true marks, abstract part: the list of the breaks of a function which depends measurably on a parameter (`aem_jmp`). -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Real Classical

namespace IGBlueprint.Lib.N78_Dec
open IGBlueprint.Lib.N77_1Fin

/-- The breaks of a function in one turn. -/
def brk (h : ℝ → ℝ) : Set ℝ := {x ∈ Ioo (0 : ℝ) fullTurn | ¬ ∃ ε > 0, ∀ y ∈ Ioo (x - ε) (x + ε), h y = h x}

/-- The list of the first value and the jumps. -/
def jmp (h : ℝ → ℝ) : Marks :=
  if hf : (brk h).Finite then
    let l := hf.toFinset.sort (· ≤ ·)
    (0, h 0) :: List.zipWith (fun a b => (b, h b - h a)) (0 :: l) l
  else []

theorem jumps_eq (p : PairParameters) (e : IGBlueprint.E3.Exp) (m : Curve × Curve) :
    IGBlueprint.E3.Datum.jumps p e m = jmp (IGBlueprint.E3.Datum.heightFrom p e m) := rfl

/-! ### Finite sets as codes -/

/-- Pairs of rational numbers. -/
abbrev QQ := ℚ × ℚ

/-- What is left of one turn when the certified intervals are taken out. -/
def Br (γ : QQ → Prop) : Set ℝ := {x ∈ Ioo (0 : ℝ) fullTurn | x ∉ Un Prod.fst Prod.snd γ}

/-- Code of a set: 0 if it is infinite, otherwise its size plus one and its points in order. -/
def zc (S : Set ℝ) : ℕ × (ℕ → ℝ) :=
  if hS : S.Finite then ((hS.toFinset.sort (· ≤ ·)).length + 1, fun i => (hS.toFinset.sort (· ≤ ·)).getD i 0) else (0, fun _ => 0)

/-- The Borel relation between the bits and the code. -/
def ZRel (w : (QQ → Prop) × (ℕ × (ℕ → ℝ))) : Prop :=
  0 < w.2.1 ∧ (∀ i j : ℕ, i < j → j + 1 < w.2.1 → w.2.2 i < w.2.2 j) ∧
    (∀ i : ℕ, i + 1 < w.2.1 → w.2.2 i ∈ Ioo (0 : ℝ) fullTurn ∧ w.2.2 i ∉ Un Prod.fst Prod.snd w.1) ∧
    (∀ i : ℕ, w.2.1 ≤ i + 1 → w.2.2 i = 0) ∧
    ∀ a b : ℚ, 0 < (a : ℝ) → (b : ℝ) < fullTurn → (∃ i : ℕ, i + 1 < w.2.1 ∧ w.2.2 i ∈ Icc (a : ℝ) b) ∨ Icc (a : ℝ) b ⊆ Un Prod.fst Prod.snd w.1

theorem measurable_ZRel : Measurable ZRel := by
  have hn : Measurable fun w : (QQ → Prop) × (ℕ × (ℕ → ℝ)) => w.2.1 := measurable_snd.fst
  have hu : ∀ i, Measurable fun w : (QQ → Prop) × (ℕ × (ℕ → ℝ)) => w.2.2 i := fun i => (measurable_pi_apply i).comp measurable_snd.snd
  have hN : ∀ P : ℕ → Prop, Measurable fun w : (QQ → Prop) × (ℕ × (ℕ → ℝ)) => P w.2.1 := fun P => (measurable_from_top (f := P)).comp hn
  have hU : ∀ i, Measurable fun w : (QQ → Prop) × (ℕ × (ℕ → ℝ)) => w.2.2 i ∈ Un Prod.fst Prod.snd w.1 := fun i =>
    (measurableSet_setOfPred.1 (meas_in Prod.fst Prod.snd)).comp (f := fun w : (QQ → Prop) × (ℕ × (ℕ → ℝ)) => (w.1, w.2.2 i))
      (measurable_fst.prodMk (hu i))
  have himp : ∀ {P Q : (QQ → Prop) × (ℕ × (ℕ → ℝ)) → Prop}, Measurable P → Measurable Q → Measurable fun w => P w → Q w := fun hP hQ => hP.imp hQ
  refine (hN fun n => 0 < n).and (.and ?_ (.and ?_ (.and ?_ ?_)))
  · exact .forall fun i => .forall fun j => himp measurable_const (himp (hN fun n => j + 1 < n) (measurableSet_setOfPred.1 (measurableSet_lt (hu i) (hu j))))
  · exact .forall fun i => himp (hN fun n => i + 1 < n) ((measurableSet_setOfPred.1 (measurableSet_Ioo.preimage (hu i))).and (hU i).not)
  · exact .forall fun i => himp (hN fun n => n ≤ i + 1) (measurableSet_setOfPred.1 (measurableSet_eq_fun (hu i) measurable_const))
  · exact .forall fun a => .forall fun b => himp measurable_const (himp measurable_const
      ((Measurable.exists fun i => (hN fun n => i + 1 < n).and (measurableSet_setOfPred.1 (measurableSet_Icc.preimage (hu i)))).or
        ((meas_cover Prod.fst Prod.snd a b).comp measurable_fst)))

theorem zrel_iff (γ : QQ → Prop) (z : ℕ × (ℕ → ℝ)) : ZRel (γ, z) ↔ (Br γ).Finite ∧ zc (Br γ) = z := by
  constructor
  · rintro ⟨h0, h1, h2, h3, h4⟩
    obtain ⟨n, u⟩ := z
    simp only at h0 h1 h2 h3 h4
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
    set L : List ℝ := (List.range n).map u with hL
    have hlen : L.length = n := by simp [hL]
    have hmem : ∀ x, x ∈ L ↔ x ∈ Br γ := by
      intro x
      constructor
      · intro hx
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
        exact h2 i (by have := List.mem_range.1 hi; omega)
      · intro hx
        by_contra hcon
        have hfin : (L.toFinset : Set ℝ).Finite := L.toFinset.finite_toSet
        have hopen : IsOpen (Ioo (0 : ℝ) fullTurn ∩ (L.toFinset : Set ℝ)ᶜ) := isOpen_Ioo.inter hfin.isClosed.isOpen_compl
        obtain ⟨δ, hδ, hδs⟩ := Metric.isOpen_iff.1 hopen x ⟨hx.1, by simpa using hcon⟩
        rw [Real.ball_eq_Ioo] at hδs
        obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show x - δ < x by linarith)
        obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show x < x + δ by linarith)
        have hin : ∀ y ∈ Icc (a : ℝ) b, y ∈ Ioo (x - δ) (x + δ) := fun y hy => ⟨ha1.trans_le hy.1, hy.2.trans_lt hb2⟩
        rcases h4 a b (hδs (hin a ⟨le_rfl, (ha2.trans hb1).le⟩)).1.1 (hδs (hin b ⟨(ha2.trans hb1).le, le_rfl⟩)).1.2 with ⟨i, hi, hiu⟩ | h5
        · refine (hδs (hin _ hiu)).2 ?_
          simp only [List.coe_toFinset, mem_ofPred_eq]
          exact List.mem_map.2 ⟨i, List.mem_range.2 (by omega), rfl⟩
        · exact hx.2 (h5 ⟨ha2.le, hb1.le⟩)
    have hBr : Br γ = (L.toFinset : Set ℝ) := by ext x; simp [hmem]
    have hBf : (Br γ).Finite := by rw [hBr]; exact L.toFinset.finite_toSet
    have hsorted : L.Pairwise (· < ·) := by
      rw [hL, List.pairwise_map]
      refine List.pairwise_lt_range.imp_of_mem fun {i j} _ hj hij => h1 i j hij ?_
      have := List.mem_range.1 hj
      omega
    have hsort : hBf.toFinset.sort (· ≤ ·) = L := by
      have h5 : hBf.toFinset = L.toFinset := by ext x; simp [hmem]
      rw [h5]
      exact (List.toFinset_sort (· ≤ ·) (hsorted.imp fun h => h.ne)).2 (hsorted.imp fun h => h.le)
    refine ⟨hBf, ?_⟩
    unfold zc
    rw [dite_eq_left hBf, hsort, hlen]
    refine Prod.ext rfl (funext fun i => ?_)
    show L.getD i 0 = u i
    by_cases hi : i < n
    · simp [hL, hi]
    · rw [h3 i (by show n + 1 ≤ i + 1; omega)]
      simp [hL, hi]
  · rintro ⟨hf, rfl⟩
    unfold zc
    rw [dite_eq_left hf]
    set L := hf.toFinset.sort (· ≤ ·) with hL
    have hmem : ∀ x, x ∈ L ↔ x ∈ Br γ := fun x => by simp [hL]
    have hs : L.Pairwise (· < ·) := Finset.sortedLT_sort _ |>.pairwise
    have hget : ∀ i (hi : i < L.length), L.getD i 0 = L[i] := fun i hi => by simp [hi]
    refine ⟨Nat.succ_pos _, ?_, ?_, ?_, ?_⟩
    · intro i j hij hj
      have hj' : j < L.length := Nat.succ_lt_succ_iff.1 hj
      show L.getD i 0 < L.getD j 0
      rw [hget i (hij.trans hj'), hget j hj']
      exact List.pairwise_iff_getElem.1 hs i j _ _ hij
    · intro i hi
      have hi' : i < L.length := Nat.succ_lt_succ_iff.1 hi
      show L.getD i 0 ∈ _ ∧ L.getD i 0 ∉ _
      rw [hget i hi']
      exact (hmem _).1 (List.getElem_mem hi')
    · intro i hi
      have hi' : L.length ≤ i := Nat.succ_le_succ_iff.1 hi
      show L.getD i 0 = 0
      simp [hi']
    · intro a b ha hb
      by_cases h : Icc (a : ℝ) b ⊆ Un Prod.fst Prod.snd γ
      · exact Or.inr h
      · left
        obtain ⟨x, hx, hxn⟩ := not_subset.1 h
        obtain ⟨i, hi, he⟩ := List.getElem_of_mem ((hmem x).2 ⟨⟨ha.trans_le hx.1, hx.2.trans_lt hb⟩, hxn⟩)
        refine ⟨i, Nat.succ_lt_succ hi, ?_⟩
        show L.getD i 0 ∈ _
        rw [hget i hi, he]
        exact hx

theorem aem_zc (ν : Measure (QQ → Prop)) [IsFiniteMeasure ν] : AEMeasurable (fun γ => zc (Br γ)) ν := by
  refine Ana.graph (R := ZRel) (.of_meas measurable_ZRel) (z₀ := (0, fun _ => 0)) (fun γ z h => ((zrel_iff γ z).1 h).2) (fun γ h => ?_) ν
  have : ¬ (Br γ).Finite := fun hf => h ⟨_, (zrel_iff γ _).2 ⟨hf, rfl⟩⟩
  exact dite_eq_right this

/-! ### The list as a function of the code -/

/-- The list read from the code. -/
def Phi {X : Type} (h : X → ℝ → ℝ) (w : X × (ℕ × (ℕ → ℝ))) : Marks :=
  if w.2.1 = 0 then [] else
    let l := (List.range (w.2.1 - 1)).map w.2.2
    (0, h w.1 0) :: List.zipWith (fun a b => (b, h w.1 b - h w.1 a)) (0 :: l) l

theorem measurable_some' {α : Type} [MeasurableSpace α] : Measurable (some : α → Option α) := by
  refine measurable_generateFrom ?_
  rintro B (rfl | ⟨A, hA, rfl⟩)
  · convert MeasurableSet.empty using 1
    ext x; simp
  · rwa [preimage_image_eq _ (Option.some_injective α)]

theorem measurable_Phi {X : Type} [MeasurableSpace X] {h : X → ℝ → ℝ} (hh : Measurable fun w : X × ℝ => h w.1 w.2) : Measurable (Phi h) := by
  have hN : ∀ S : Set ℕ, MeasurableSet {w : X × (ℕ × (ℕ → ℝ)) | w.2.1 ∈ S} := fun S => (MeasurableSet.of_discrete (s := S)).preimage measurable_snd.fst
  have hu : ∀ i, Measurable fun w : X × (ℕ × (ℕ → ℝ)) => w.2.2 i := fun i => (measurable_pi_apply i).comp measurable_snd.snd
  have hhu : ∀ {g : X × (ℕ × (ℕ → ℝ)) → ℝ}, Measurable g → Measurable fun w => h w.1 (g w) := fun hg => hh.comp (measurable_fst.prodMk hg)
  refine measurable_comap_iff.2 (measurable_pi_iff.2 fun i => ?_)
  show Measurable fun w => (Phi h w)[i]?
  rcases i with _ | i
  · have e : (fun w => (Phi h w)[0]?) = fun w => if w.2.1 = 0 then none else some ((0 : ℝ), h w.1 0) := by
      funext w
      unfold Phi
      split_ifs <;> simp
    rw [e]
    exact Measurable.ite (hN {0}) measurable_const (measurable_some'.comp (measurable_const.prodMk (hhu measurable_const)))
  · have e : (fun w => (Phi h w)[i + 1]?) = fun w => if i + 1 < w.2.1 then
        some (w.2.2 i, h w.1 (w.2.2 i) - h w.1 (if i = 0 then 0 else w.2.2 (i - 1))) else none := by
      funext w
      unfold Phi
      by_cases h0 : w.2.1 = 0
      · simp [h0]
      · rw [ite_eq_right h0]
        by_cases h1 : i + 1 < w.2.1
        · have h2 : i < w.2.1 - 1 := by omega
          rw [ite_eq_left h1]
          rcases i with _ | i
          · simp [h2]
          · simp [h2]
        · have h2 : ¬ i < w.2.1 - 1 := by omega
          rw [ite_eq_right h1]
          simp [h2]
    rw [e]
    refine Measurable.ite (hN {n | i + 1 < n}) (measurable_some'.comp ((hu i).prodMk ((hhu (hu i)).sub (hhu ?_)))) measurable_const
    split_ifs
    · exact measurable_const
    · exact hu _

theorem jmp_eq {X : Type} (h : X → ℝ → ℝ) (x : X) : jmp (h x) = Phi h (x, zc (brk (h x))) := by
  unfold jmp Phi zc
  by_cases hf : (brk (h x)).Finite
  · rw [dite_eq_left hf, dite_eq_left hf]
    set L := hf.toFinset.sort (· ≤ ·) with hL
    have : (List.range (L.length + 1 - 1)).map (fun i => L.getD i 0) = L := by
      refine List.ext_getElem (by simp) fun i h1 h2 => ?_
      simp [h2]
    simp only [this, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false]
  · rw [dite_eq_right hf, dite_eq_right hf]
    simp

/-- A null-measurable event as a function. -/
theorem aem_prop {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {A : Ω → Prop} (h : NullMeasurableSet {ω | A ω} μ) : AEMeasurable A μ := by
  refine NullMeasurable.aemeasurable fun S _ => ?_
  by_cases hT : True ∈ S <;> by_cases hF : False ∈ S
  · convert MeasurableSet.univ.nullMeasurableSet using 1
    ext x; by_cases hx : A x <;> simp [hx, hT, hF]
  · convert h using 1
    ext x; by_cases hx : A x <;> simp [hx, hT, hF]
  · convert h.compl using 1
    ext x; by_cases hx : A x <;> simp [hx, hT, hF]
  · convert MeasurableSet.empty.nullMeasurableSet using 1
    ext x; by_cases hx : A x <;> simp [hx, hT, hF]

/-- **The list of the breaks is almost everywhere measurable.** -/
theorem aem_jmp {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X] [StandardBorelSpace X] {μ : Measure Ω} [IsFiniteMeasure μ] {g : Ω → X}
    (hg : AEMeasurable g μ) {h : X → ℝ → ℝ} (hh : Measurable fun w : X × ℝ => h w.1 w.2) : AEMeasurable (fun ω => jmp (h (g ω))) μ := by
  -- the function is constant on a rational interval
  set γ : X → QQ → Prop := fun x cd => ∀ y ∈ Ioo (cd.1 : ℝ) cd.2, h x y = h x (((cd.1 : ℝ) + cd.2) / 2) with hγ
  have hγm : ∀ cd, NullMeasurableSet {x | γ x cd} (μ.map g) := by
    intro cd
    have h1 : Ana fun x : X => ∃ y : ℝ, y ∈ Ioo (cd.1 : ℝ) cd.2 ∧ h x y ≠ h x (((cd.1 : ℝ) + cd.2) / 2) := by
      refine Ana.ex (P := fun w : X × ℝ => w.2 ∈ Ioo (cd.1 : ℝ) cd.2 ∧ h w.1 w.2 ≠ h w.1 (((cd.1 : ℝ) + cd.2) / 2)) (.of_meas ?_)
      refine (measurableSet_setOfPred.1 (measurableSet_Ioo.preimage measurable_snd)).and (Measurable.not ?_)
      exact measurableSet_setOfPred.1 (measurableSet_eq_fun hh (hh.comp (measurable_fst.prodMk measurable_const)))
    have h2 := (h1.null (μ.map g)).compl
    refine h2.congr (Eventually.of_forall fun x => propext ?_)
    show (¬ ∃ y : ℝ, y ∈ Ioo (cd.1 : ℝ) cd.2 ∧ h x y ≠ h x (((cd.1 : ℝ) + cd.2) / 2)) ↔ γ x cd
    simp only [not_exists, not_and, not_not]
    exact Iff.rfl
  have hγa : AEMeasurable γ (μ.map g) := by
    refine aemeasurable_pi_iff.2 fun cd => ?_
    exact aem_prop (hγm cd)
  have hbr : ∀ x, brk (h x) = Br (γ x) := by
    intro x
    unfold brk Br
    ext y
    refine and_congr_right fun _ => not_congr ?_
    constructor
    · rintro ⟨ε, hε, hy⟩
      obtain ⟨c, hc1, hc2⟩ := exists_rat_btwn (show y - ε < y by linarith)
      obtain ⟨d, hd1, hd2⟩ := exists_rat_btwn (show y < y + ε by linarith)
      refine ⟨(c, d), fun z hz => ?_, hc2, hd1⟩
      exact (hy z ⟨hc1.trans hz.1, hz.2.trans hd2⟩).trans (hy (((c : ℝ) + d) / 2) ⟨by linarith, by linarith⟩).symm
    · rintro ⟨⟨c, d⟩, hcd, hc, hd⟩
      simp only at hc hd
      refine ⟨min (y - c) (d - y), lt_min (by linarith) (by linarith), fun z hz => ?_⟩
      have h1 := min_le_left (y - (c : ℝ)) (d - y)
      have h2 := min_le_right (y - (c : ℝ)) (d - y)
      rw [hcd z ⟨by linarith [hz.1], by linarith [hz.2]⟩, hcd y ⟨hc, hd⟩]
  have h1 : AEMeasurable (fun x => zc (Br (γ x))) (μ.map g) := (aem_zc ((μ.map g).map γ)).comp_aemeasurable hγa
  have h2 : AEMeasurable (fun x => jmp (h x)) (μ.map g) := by
    have h3 : AEMeasurable (fun x => Phi h (x, zc (Br (γ x)))) (μ.map g) :=
      (measurable_Phi hh).comp_aemeasurable (aemeasurable_id.prodMk h1)
    exact h3.congr (Eventually.of_forall fun x => by
      show Phi h (x, zc (Br (γ x))) = jmp (h x)
      rw [jmp_eq, hbr])
  exact h2.comp_aemeasurable hg

end IGBlueprint.Lib.N78_Dec
