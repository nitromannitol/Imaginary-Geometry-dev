import IGBlueprint.Lib.N7_3ActiveStep
import IGBlueprint.Lib.N1_1Aut
import IGBlueprint.Lib.N1_1Comp
import IGBlueprint.Lib.N4_1Mk
import IGBlueprint.Lib.N4_1CorrH
import IGBlueprint.Lib.N4_6FieldCompose
import LQGMetric.Complex.HarmonicComp
import IGBlueprint.Lib.N59_2SimpleJoin
import IGBlueprint.Lib.N62_4StoppedLift
import IGBlueprint.Lib.N62_4TipGeometry
import IGBlueprint.Lib.N62_4RestartRead
import IGBlueprint.Lib.N42_1StageChartCode
import IGBlueprint.Lib.N42_1ClosedChart
import IGBlueprint.Lib.N42_1NewBank
import IGBlueprint.Lib.N42_1RecordOperations
import IGBlueprint.Lib.N5_3PocketWordAssemble
import IGBlueprint.Lib.CurveMeasCore
import IGBlueprint.Lib.AeFactor
import IGBlueprint.Lib.N4_6PostPhys
import InteractingSLE.Spec.Supplement.G7RetainedChart
import InteractingSLE.Spec.Supplement.Aux10FullLocal
import InteractingSLE.Spec.Supplement.GW2NuConv
import InteractingSLE.Spec.Sec7.R6FdLand
import InteractingSLE.Foundations.Loewner.YuanCharacterisationLimit
import InteractingSLE.Foundations.Loewner.YuanFiber
import InteractingSLE.Foundations.Loewner.Capacity
import InteractingSLE.Foundations.Topology.JaniszewskiHalfPlane
import InteractingSLE.Spec.Sec7.SideHeightGeom

/-! # Node 7.3, Module 3: cursor geometry, base lemmas

Split from `N7_3Geometry`, same namespace and statements. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N7_3Geometry

open IGBlueprint InteractingSLE LQGMetric
open IGBlueprint.Lib IGBlueprint.Lib.N7_3Base IGBlueprint.Lib.N7_2Algebra

local notation "QH" => QuantumZipper.H
/-! ### 1. Coalescing a finite piecewise-constant function on `(0, ∞)` into a valid `Wall` -/

/-- Build a reduced step list from strictly increasing breakpoints `b : Fin m → ℝ` and
interval values `v : Fin (m + 1) → ℝ`, keeping only nonzero jumps `v (i+1) - v i ≠ 0`. -/
def coalesceSteps : ∀ {m : ℕ}, (Fin m → ℝ) → (Fin (m + 1) → ℝ) → List (ℝ × ℝ)
  | 0, _, _ => []
  | m + 1, b, v =>
    let tail := coalesceSteps (fun i : Fin m => b i.succ) (fun i : Fin (m + 1) => v i.succ)
    if v 1 - v 0 = 0 then tail else (b 0, v 1 - v 0) :: tail

theorem coalesceSteps_spec : ∀ {m : ℕ} (b : Fin m → ℝ) (v : Fin (m + 1) → ℝ),
    StrictMono b → (∀ i, 0 < b i) →
    let u : Wall := ⟨v 0, coalesceSteps b v⟩
    u.valid ∧ (∀ i : u.Idx, u.diff i ≠ 0) ∧
    (∀ r : ℝ, 0 ≤ r → (∀ i, r < b i) → u.val r = v 0) ∧
    (∀ i : Fin m, ∀ r : ℝ, b i ≤ r → (∀ j : Fin m, i < j → r < b j) → u.val r = v i.succ) := by
  intro m
  induction m with
  | zero =>
    intro b v _ _
    refine ⟨⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩, fun i => Fin.elim0 i,
      fun r _ _ => by change v 0 + ∑ i : Fin 0, _ = v 0; simp, fun i => Fin.elim0 i⟩
  | succ m ih =>
    intro b v hbm hbpos
    let b' : Fin m → ℝ := fun i => b i.succ
    let v' : Fin (m + 1) → ℝ := fun i => v i.succ
    have hbm' : StrictMono b' := fun i j hij => hbm (Fin.succ_lt_succ_iff.2 hij)
    have hbpos' : ∀ i, 0 < b' i := fun i => hbpos i.succ
    obtain ⟨hval', hdiff', hlt0', hmid'⟩ := ih b' v' hbm' hbpos'
    let u' : Wall := ⟨v 1, coalesceSteps b' v'⟩
    have hgt_b0 : ∀ p ∈ coalesceSteps b' v', b 0 < p.1 := by
      -- Every element of `coalesceSteps b' v'` has `p.1` equal to `b' j = b j.succ > b 0`!
      have hmem : ∀ {n : ℕ} (c : Fin n → ℝ) (w : Fin (n + 1) → ℝ),
          ∀ p ∈ coalesceSteps c w, ∃ j : Fin n, p.1 = c j := by
        intro n; induction n with
        | zero => intro _ _ _ hp; simp [coalesceSteps] at hp
        | succ n ihn =>
          intro c w p hp
          simp only [coalesceSteps] at hp
          split_ifs at hp with h0
          · obtain ⟨j, hj⟩ := ihn _ _ p hp; exact ⟨j.succ, hj⟩
          · rcases List.mem_cons.1 hp with rfl | htail
            · exact ⟨0, rfl⟩
            · obtain ⟨j, hj⟩ := ihn _ _ p htail; exact ⟨j.succ, hj⟩
      intro p hp
      obtain ⟨j, hj⟩ := hmem b' v' p hp
      rw [hj]; exact hbm (Fin.succ_pos j)
    by_cases h0 : v 1 - v 0 = 0
    · have hv10 : v 1 = v 0 := sub_eq_zero.1 h0
      have hu_eq : (⟨v 0, coalesceSteps b v⟩ : Wall) = u' := by
        change (⟨v 0, if v 1 - v 0 = 0 then coalesceSteps b' v' else _⟩ : Wall) = ⟨v 1, coalesceSteps b' v'⟩
        rw [ite_eq_left h0, hv10]
      have hval_eq : ∀ r : ℝ, (⟨v 0, coalesceSteps b v⟩ : Wall).val r = u'.val r :=
        fun r => congrArg (fun w : Wall => w.val r) hu_eq
      refine ⟨hu_eq.symm ▸ hval', ?_, fun r hr hlt => ?_, fun i r hge hlt => ?_⟩
      · intro i
        have hst : (⟨v 0, coalesceSteps b v⟩ : Wall).steps = u'.steps := congrArg Wall.steps hu_eq
        have hlen : (⟨v 0, coalesceSteps b v⟩ : Wall).steps.length = u'.steps.length :=
          congrArg List.length hst
        have heq_d : (⟨v 0, coalesceSteps b v⟩ : Wall).diff i = u'.diff (Fin.cast hlen i) := by
          simp only [Wall.diff, List.get_eq_getElem, Fin.val_cast]
          have hget : ∀ (l₁ l₂ : List (ℝ × ℝ)) (hl : l₁ = l₂) (k : ℕ) (hk : k < l₁.length),
              l₁[k] = l₂[k]'(hl ▸ hk) := by rintro l₁ _ rfl k hk; rfl
          exact congrArg Prod.snd (hget _ _ hst i.1 i.2)
        rw [heq_d]; exact hdiff' _
      · rw [hval_eq]; exact (hlt0' r hr fun j => hlt j.succ).trans hv10
      · rw [hval_eq]
        cases i using Fin.cases with
        | zero => exact (hlt0' r (le_trans (hbpos 0).le hge) fun j => hlt j.succ (Fin.succ_pos j)).trans (rfl : v' 0 = v (Fin.succ 0))
        | succ i' => exact hmid' i' r hge fun j hij => hlt j.succ (Fin.succ_lt_succ_iff.2 hij)
    · have hu_steps : coalesceSteps b v = (b 0, v 1 - v 0) :: u'.steps := by
        simp [u', coalesceSteps, h0, b', v']
      set u : Wall := ⟨v 0, coalesceSteps b v⟩
      have hu_val_eq : ∀ r : ℝ, u.val r = (if b 0 ≤ r then v 1 - v 0 else 0) +
          (u'.val r - v 1) + v 0 := fun r => by
        unfold Wall.val
        have hlen : u.steps.length = u'.steps.length + 1 := by simp [u, hu_steps]
        have hsum_eq : (∑ i : u.Idx, if u.pos i ≤ r then u.diff i else 0) =
            ∑ i : Fin (u'.steps.length + 1),
              if (u.steps.get (Fin.cast hlen.symm i)).1 ≤ r then (u.steps.get (Fin.cast hlen.symm i)).2 else 0 :=
          Fintype.sum_equiv (finCongr hlen) _ _ fun _ => rfl
        rw [hsum_eq, Fin.sum_univ_succ]
        have hhead : u.steps.get (Fin.cast hlen.symm 0) = (b 0, v 1 - v 0) := by
          simp [u, hu_steps, List.get_eq_getElem]
        have htail : ∀ j : u'.Idx, u.steps.get (Fin.cast hlen.symm j.succ) = u'.steps.get j := fun j => by
          simp [u, hu_steps, List.get_eq_getElem]
        rw [hhead]
        simp_rw [htail]
        change v 0 + ((if b 0 ≤ r then v 1 - v 0 else 0) + ∑ j : u'.Idx, if u'.pos j ≤ r then u'.diff j else 0) = _
        change _ = (if b 0 ≤ r then v 1 - v 0 else 0) + (v 1 + (∑ j : u'.Idx, if u'.pos j ≤ r then u'.diff j else 0) - v 1) + v 0
        ring
      have hvalid : u.valid := by
        have hlen : u.steps.length = u'.steps.length + 1 := by simp [u, hu_steps]
        refine ⟨fun i j hij => ?_, fun i => ?_⟩
        · obtain ⟨i', rfl⟩ : ∃ i' : Fin (u'.steps.length + 1), i = Fin.cast hlen.symm i' := ⟨Fin.cast hlen i, by ext; simp⟩
          obtain ⟨j', rfl⟩ : ∃ j' : Fin (u'.steps.length + 1), j = Fin.cast hlen.symm j' := ⟨Fin.cast hlen j, by ext; simp⟩
          have hij' : i' < j' := hij
          cases i' using Fin.cases with
          | zero =>
            cases j' using Fin.cases with
            | zero => exact absurd hij' (lt_irrefl _)
            | succ j'' =>
              have h1 : u.pos (Fin.cast hlen.symm 0) = b 0 := by simp [u, Wall.pos, hu_steps, List.get_eq_getElem]
              have h2 : u.pos (Fin.cast hlen.symm j''.succ) = u'.pos j'' := by simp [u, Wall.pos, hu_steps, List.get_eq_getElem]
              rw [h1, h2]
              exact hgt_b0 (u'.steps.get j'') (List.get_mem _ _)
          | succ i'' =>
            cases j' using Fin.cases with
            | zero => exact absurd hij' (not_lt.2 (Fin.zero_le _))
            | succ j'' =>
              have hi''j'' : i'' < j'' := Fin.succ_lt_succ_iff.1 hij'
              have h1 : u.pos (Fin.cast hlen.symm i''.succ) = u'.pos i'' := by simp [u, Wall.pos, hu_steps, List.get_eq_getElem]
              have h2 : u.pos (Fin.cast hlen.symm j''.succ) = u'.pos j'' := by simp [u, Wall.pos, hu_steps, List.get_eq_getElem]
              rw [h1, h2]; exact hval'.1 hi''j''
        · obtain ⟨i', rfl⟩ : ∃ i' : Fin (u'.steps.length + 1), i = Fin.cast hlen.symm i' := ⟨Fin.cast hlen i, by ext; simp⟩
          cases i' using Fin.cases with
          | zero =>
            have h1 : u.pos (Fin.cast hlen.symm 0) = b 0 := by simp [u, Wall.pos, hu_steps, List.get_eq_getElem]
            rw [h1]; exact hbpos 0
          | succ i'' =>
            have h1 : u.pos (Fin.cast hlen.symm i''.succ) = u'.pos i'' := by simp [u, Wall.pos, hu_steps, List.get_eq_getElem]
            rw [h1]; exact hval'.2 i''
      have hdiff_ne : ∀ i : u.Idx, u.diff i ≠ 0 := by
        intro i
        have hlen : u.steps.length = u'.steps.length + 1 := by simp [u, hu_steps]
        obtain ⟨i', rfl⟩ : ∃ i' : Fin (u'.steps.length + 1), i = Fin.cast hlen.symm i' := ⟨Fin.cast hlen i, by ext; simp⟩
        cases i' using Fin.cases with
        | zero =>
          have h1 : u.diff (Fin.cast hlen.symm 0) = v 1 - v 0 := by simp [u, Wall.diff, hu_steps, List.get_eq_getElem]
          rw [h1]; exact h0
        | succ i'' =>
          have h1 : u.diff (Fin.cast hlen.symm i''.succ) = u'.diff i'' := by simp [u, Wall.diff, hu_steps, List.get_eq_getElem]
          rw [h1]; exact hdiff' i''
      refine ⟨hvalid, hdiff_ne, fun r hr hlt => ?_, fun i r hge hlt => ?_⟩
      · have h1 : u'.val r = v 1 := hlt0' r hr fun j => hlt j.succ
        change u.val r = v 0; rw [hu_val_eq r, if_neg (not_le.2 (hlt 0)), h1]; ring
      · cases i using Fin.cases with
        | zero =>
          have h1 : u'.val r = v 1 := hlt0' r (le_trans (hbpos 0).le hge) fun j => hlt j.succ (Fin.succ_pos j)
          change u.val r = v 1; rw [hu_val_eq r, if_pos hge, h1]; ring
        | succ i' =>
          have hge0 : b 0 ≤ r := (hbm (Fin.succ_pos i')).le.trans hge
          have h1 : u'.val r = v i'.succ.succ := hmid' i' r hge fun j hij => hlt j.succ (Fin.succ_lt_succ_iff.2 hij)
          change u.val r = v i'.succ.succ; rw [hu_val_eq r, if_pos hge0, h1]; ring

/-- **Existence of a valid reduced `Wall` matching any finite piecewise-constant function a.e. on `(0, ∞)`**,
preserving pointwise `≤ 0` and `= 0` bounds everywhere on `[0, ∞)`! -/
theorem exists_wall_of_piecewise_const {f : ℝ → ℝ} {m : ℕ} {b : Fin m → ℝ} {v : Fin (m + 1) → ℝ}
    (hbm : StrictMono b) (hbpos : ∀ i, 0 < b i)
    (h0 : ∀ r ∈ Ioo (0 : ℝ) (if h : 0 < m then b ⟨0, h⟩ else r + 1), f r = v 0)
    (hmid : ∀ i : Fin m, ∀ r : ℝ, b i < r → (∀ j : Fin m, i < j → r < b j) → f r = v i.succ) :
    ∃ u : Wall, u.valid ∧ (∀ i : u.Idx, u.diff i ≠ 0) ∧
      (∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), u.val r = f r) ∧
      ((∀ r > 0, f r ≤ 0) → ∀ x : ℝ, 0 ≤ x → u.val x ≤ 0) ∧
      ((∀ r > 0, f r = 0) → ∀ x : ℝ, 0 ≤ x → u.val x = 0) := by
  obtain ⟨hval, hdiff, hlt0, hge_mid⟩ := coalesceSteps_spec b v hbm hbpos
  let u : Wall := ⟨v 0, coalesceSteps b v⟩
  refine ⟨u, hval, hdiff, ?_, ?_, ?_⟩
  · -- Equal everywhere on `Ioi 0` outside the finite set `range b` (which has measure 0)!
    have hnull : volume (Set.range b) = 0 := (Set.finite_range b).measure_zero volume
    have hae : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), r ∈ Ioi (0 : ℝ) ∧ r ∉ Set.range b := by
      refine (ae_restrict_mem measurableSet_Ioi).and ?_
      rw [ae_iff]; simp only [not_not]
      rw [Measure.restrict_apply' measurableSet_Ioi]; exact measure_mono_null inter_subset_left hnull
    filter_upwards [hae] with r ⟨hrpos, hrnot⟩
    by_cases hlt_all : ∀ i : Fin m, r < b i
    · rw [hlt0 r hrpos.le hlt_all]
      refine (h0 r ⟨hrpos, ?_⟩).symm
      split_ifs with hm
      · exact hlt_all ⟨0, hm⟩
      · linarith
    · push_neg at hlt_all
      let S := Finset.univ.filter fun i : Fin m => b i ≤ r
      have hSne : S.Nonempty := let ⟨i, hi⟩ := hlt_all; ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
      let i₀ := S.max' hSne
      have hi₀_le : b i₀ ≤ r := (Finset.mem_filter.1 (Finset.max'_mem S hSne)).2
      have hi₀_lt : b i₀ < r := lt_of_le_of_ne hi₀_le fun heq => hrnot ⟨i₀, heq⟩
      have hgt_above : ∀ j : Fin m, i₀ < j → r < b j := fun j hj => by
        by_contra hle; push_neg at hle
        exact not_le.2 hj (Finset.le_max' S j (Finset.mem_filter.2 ⟨Finset.mem_univ _, hle⟩))
      rw [hge_mid i₀ r hi₀_le hgt_above, hmid i₀ r hi₀_lt hgt_above]
  · intro hf_le x hx
    -- Every value `v i` is achieved at some `r > 0`!
    have hv_le : ∀ i : Fin (m + 1), v i ≤ 0 := fun i => by
      cases i using Fin.cases with
      | zero =>
        let r : ℝ := if h : 0 < m then b ⟨0, h⟩ / 2 else 1
        have hrpos : 0 < r := by dsimp only [r]; split_ifs with h; exact half_pos (hbpos _); exact one_pos
        have hrlt : r < if h : 0 < m then b ⟨0, h⟩ else r + 1 := by
          dsimp only [r]; split_ifs with h
          · linarith [hbpos ⟨0, h⟩]
          · linarith
        rw [← h0 r ⟨hrpos, hrlt⟩]; exact hf_le r hrpos
      | succ i' =>
        let r : ℝ := if h : (i' : ℕ) + 1 < m then (b i' + b ⟨i'.1 + 1, h⟩) / 2 else b i' + 1
        have hbi_lt : b i' < r := by
          dsimp only [r]; split_ifs with h
          · have := hbm (show i' < ⟨i'.1 + 1, h⟩ from Nat.lt_succ_self i'.1); linarith
          · linarith
        have hgt : ∀ j : Fin m, i' < j → r < b j := fun j hj => by
          dsimp only [r]; split_ifs with h
          · have hle : (⟨i'.1 + 1, h⟩ : Fin m) ≤ j := Nat.succ_le_of_lt hj
            have h1 := hbm (show i' < ⟨i'.1 + 1, h⟩ from Nat.lt_succ_self i'.1)
            have h2 := hbm.monotone hle
            linarith
          · exfalso; have := j.2; omega
        rw [← hmid i' r hbi_lt hgt]; exact hf_le r ((hbpos i').trans hbi_lt)
    by_cases hlt_all : ∀ i : Fin m, x < b i
    · rw [hlt0 x hx hlt_all]; exact hv_le 0
    · push_neg at hlt_all
      let S := Finset.univ.filter fun i : Fin m => b i ≤ x
      have hSne : S.Nonempty := let ⟨i, hi⟩ := hlt_all; ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
      let i₀ := S.max' hSne
      have hi₀_le : b i₀ ≤ x := (Finset.mem_filter.1 (Finset.max'_mem S hSne)).2
      have hgt_above : ∀ j : Fin m, i₀ < j → x < b j := fun j hj => by
        by_contra hle; push_neg at hle
        exact not_le.2 hj (Finset.le_max' S j (Finset.mem_filter.2 ⟨Finset.mem_univ _, hle⟩))
      rw [hge_mid i₀ x hi₀_le hgt_above]; exact hv_le i₀.succ
  · intro hf_eq x hx
    have hv_eq : ∀ i : Fin (m + 1), v i = 0 := fun i => by
      cases i using Fin.cases with
      | zero =>
        let r : ℝ := if h : 0 < m then b ⟨0, h⟩ / 2 else 1
        have hrpos : 0 < r := by dsimp only [r]; split_ifs with h; exact half_pos (hbpos _); exact one_pos
        have hrlt : r < if h : 0 < m then b ⟨0, h⟩ else r + 1 := by
          dsimp only [r]; split_ifs with h
          · linarith [hbpos ⟨0, h⟩]
          · linarith
        rw [← h0 r ⟨hrpos, hrlt⟩]; exact hf_eq r hrpos
      | succ i' =>
        let r : ℝ := if h : (i' : ℕ) + 1 < m then (b i' + b ⟨i'.1 + 1, h⟩) / 2 else b i' + 1
        have hbi_lt : b i' < r := by
          dsimp only [r]; split_ifs with h
          · have := hbm (show i' < ⟨i'.1 + 1, h⟩ from Nat.lt_succ_self i'.1); linarith
          · linarith
        have hgt : ∀ j : Fin m, i' < j → r < b j := fun j hj => by
          dsimp only [r]; split_ifs with h
          · have hle : (⟨i'.1 + 1, h⟩ : Fin m) ≤ j := Nat.succ_le_of_lt hj
            have h1 := hbm (show i' < ⟨i'.1 + 1, h⟩ from Nat.lt_succ_self i'.1)
            have h2 := hbm.monotone hle
            linarith
          · exfalso; have := j.2; omega
        rw [← hmid i' r hbi_lt hgt]; exact hf_eq r ((hbpos i').trans hbi_lt)
    by_cases hlt_all : ∀ i : Fin m, x < b i
    · rw [hlt0 x hx hlt_all]; exact hv_eq 0
    · push_neg at hlt_all
      let S := Finset.univ.filter fun i : Fin m => b i ≤ x
      have hSne : S.Nonempty := let ⟨i, hi⟩ := hlt_all; ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
      let i₀ := S.max' hSne
      have hi₀_le : b i₀ ≤ x := (Finset.mem_filter.1 (Finset.max'_mem S hSne)).2
      have hgt_above : ∀ j : Fin m, i₀ < j → x < b j := fun j hj => by
        by_contra hle; push_neg at hle
        exact not_le.2 hj (Finset.le_max' S j (Finset.mem_filter.2 ⟨Finset.mem_univ _, hle⟩))
      rw [hge_mid i₀ x hi₀_le hgt_above]; exact hv_eq i₀.succ

/-! ### 2. Generated SLE trace contains no nondegenerate real interval -/

/-- A generated simple stage has `a.η '' [t₁, t₂] ⊄ ℝ` for every `0 ≤ t₁ < t₂ < a.life`:
otherwise `fillH (a.track t₂) = fillH (a.track t₁)`, contradicting strict capacity growth `hcap(K_t) = 2t`. -/
theorem not_real_interval_of_generated {a : Stage} (hg : a.generated) (hW : Continuous a.W)
    (hW0 : a.W 0 = 0) {t₁ t₂ : ℝ≥0} (h12 : t₁ < t₂) (h2l : (t₂ : ℝ≥0∞) < a.life) :
    ∃ r ∈ Ioo t₁ t₂, 0 < (a.η r).im := by
  by_contra hall; push_neg at hall
  have hreal : ∀ r ∈ Icc t₁ t₂, (a.η r).im = 0 := by
    intro r hr
    rcases eq_or_lt_of_le hr.1 with rfl | h1r
    · -- Continuity of `a.η` from the right on `(t₁, t₂)` gives `(a.η t₁).im = 0`!
      have hc : ContinuousOn (fun r : ℝ≥0 => (a.η r).im) (Icc t₁ t₂) :=
        Complex.continuous_im.comp_continuousOn ((N2_5.continuous_eta_of_generated hg).continuousOn)
      have h0 : ∀ᶠ r in 𝓝[Ioo t₁ t₂] t₁, (a.η r).im = 0 :=
        eventually_nhdsWithin_of_forall fun r hr' =>
          le_antisymm (hall r hr') (hg.2.1 r ((ENNReal.coe_le_coe.2 hr'.2.le).trans h2l.le))
      haveI : NeBot (𝓝[Ioo t₁ t₂] t₁) := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo h12.ne]; exact ⟨le_rfl, h12.le⟩
      exact tendsto_nhds_unique ((hc t₁ ⟨le_rfl, h12.le⟩).mono_left (nhdsWithin_mono _ Ioo_subset_Icc_self))
        ((tendsto_const_nhds (x := (0 : ℝ))).congr' (h0.mono fun _ h => h.symm))
    · rcases eq_or_lt_of_le hr.2 with hr2eq | hr2
      · rw [hr2eq]
        have hc : ContinuousOn (fun r : ℝ≥0 => (a.η r).im) (Icc t₁ t₂) :=
          Complex.continuous_im.comp_continuousOn ((N2_5.continuous_eta_of_generated hg).continuousOn)
        have h0 : ∀ᶠ r in 𝓝[Ioo t₁ t₂] t₂, (a.η r).im = 0 :=
          eventually_nhdsWithin_of_forall fun r hr' =>
            le_antisymm (hall r hr') (hg.2.1 r ((ENNReal.coe_le_coe.2 hr'.2.le).trans h2l.le))
        haveI : NeBot (𝓝[Ioo t₁ t₂] t₂) := by
          rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo h12.ne]; exact ⟨h12.le, le_rfl⟩
        exact tendsto_nhds_unique ((hc t₂ ⟨h12.le, le_rfl⟩).mono_left (nhdsWithin_mono _ Ioo_subset_Icc_self))
          ((tendsto_const_nhds (x := (0 : ℝ))).congr' (h0.mono fun _ h => h.symm))
      · exact le_antisymm (hall r ⟨h1r, hr2⟩) (hg.2.1 r ((ENNReal.coe_le_coe.2 hr2.le).trans h2l.le))
  -- Therefore `QH \ a.track t₂ = QH \ a.track t₁`, so `fillH (a.track t₂) = fillH (a.track t₁)`,
  -- hence `fwdHull W t₂ = fwdHull W t₁`, contradicting `hcap(fwdHull W t) = 2t`!
  have hdiff_eq : QH \ a.track t₂ = QH \ a.track t₁ := by
    ext z; simp only [mem_diff, Stage.track, mem_image, mem_Icc, not_exists, not_and]
    refine ⟨fun ⟨hz, h2⟩ => ⟨hz, fun r hr => h2 r ⟨hr.1, hr.2.trans h12.le⟩⟩,
      fun ⟨hz, h1⟩ => ⟨hz, fun r hr hrz => ?_⟩⟩
    rcases le_or_gt r t₁ with hle | hgt
    · exact h1 r ⟨hr.1, hle⟩ hrz
    · have him0 := hreal r ⟨hgt.le, hr.2⟩
      rw [hrz] at him0
      exact (show (0 : ℝ) < z.im from hz).ne' him0
  have hfill1 := InteractingSLE.Sec7.SideHeight.fwdHull_eq_fillH_of_isGeneratingTrace hg.1
    ((ENNReal.coe_lt_coe.2 h12).trans h2l)
  have hfill2 := InteractingSLE.Sec7.SideHeight.fwdHull_eq_fillH_of_isGeneratingTrace hg.1 h2l
  have htrack1 : IsCompact (a.track t₁) := isCompact_Icc.image (N2_5.continuous_eta_of_generated hg)
  have htrack2 : IsCompact (a.track t₂) := isCompact_Icc.image (N2_5.continuous_eta_of_generated hg)
  have hfill_eq : InteractingSLE.fillH (a.track t₂) = InteractingSLE.fillH (a.track t₁) := by
    have hcl_eq : ∀ z ∈ QH, z ∈ a.track t₂ ↔ z ∈ a.track t₁ := fun z hz => by
      have := Set.ext_iff.1 hdiff_eq z
      simpa only [mem_diff, hz, true_and, not_iff_not] using this
    ext z; simp only [InteractingSLE.fillH, mem_setOf_eq, htrack1.isClosed.closure_eq,
      htrack2.isClosed.closure_eq, hdiff_eq]
    refine ⟨fun ⟨hz, h⟩ => ⟨hz, h.imp (hcl_eq z hz).1 id⟩, fun ⟨hz, h⟩ => ⟨hz, h.imp (hcl_eq z hz).2 id⟩⟩
  have hhull_eq : QuantumZipper.fwdHull a.toDrive.realDriver t₂ = QuantumZipper.fwdHull a.toDrive.realDriver t₁ :=
    hfill2.trans (hfill_eq.trans hfill1.symm)
  -- `fwdHull W t₁ = fwdHull W t₂` contradicts strict increase of half-plane capacity `2 * t₁ < 2 * t₂`!
  have hW' := hW.comp continuous_real_toNNReal
  have hW0' : a.toDrive.realDriver 0 = 0 := by simpa [Drive.realDriver] using hW0
  have hcap1 := InteractingSLE.hcap_fwdHull hW' hW0' t₁.coe_nonneg
  have hcap2 := InteractingSLE.hcap_fwdHull hW' hW0' t₂.coe_nonneg
  simp_rw [show QuantumZipper.fwdHull (a.W ∘ Real.toNNReal) (t₂ : ℝ) = QuantumZipper.fwdHull (a.W ∘ Real.toNNReal) (t₁ : ℝ) from hhull_eq] at hcap2
  rw [hcap1] at hcap2
  have : (t₁ : ℝ) < (t₂ : ℝ) := h12
  linarith

/-! ### 3. Inductive geometric invariant `CursorGeom` for a pass -/

/-- A single finite piece of `c.past` is either an active SLE piece (containing no nondegenerate real
interval) or a real connector piece lying on `s.physicalRay` with constant nonpositive wall value `≤ 0`. -/
structure PieceSpec (s : Side) (u : Wall) (c : Curve) : Prop where
  start_eq : c.start = pt 0
  simple : c = Curve.const (pt 0) ∨ c.Simple
  in_cl : c.trace ⊆ closure half
  disj_opp : Disjoint c.trace s.opp.physicalRay
  /-- Every point `z ∈ c.openTrace` that has an open neighborhood in `c.openTrace` contained in
  `s.physicalRay` satisfies `u.val |(value z).re| ≤ 0`, and `c.openTrace ∩ s.physicalRay` has
  only finitely many connected components (corresponding to connector segments). -/
  exposed_nonpos : ∀ t ∈ Ioo (0 : ℝ) 1,
    (∀ᶠ r in 𝓝 t, c.run r ∈ s.physicalRay) → u.val |(value (c.run t)).re| ≤ 0
  /-- Finitely many break times `0 = τ_0 < τ_1 < ... < τ_m = 1` separating active pieces (which
  never contain a real interval) from connector pieces (lying in `s.physicalRay` with monotone
  coordinate and constant `≤ 0` wall value). -/
  finite_pieces : ∃ (m : ℕ) (τ : Fin (m + 1) → ℝ),
    StrictMono τ ∧ τ 0 = 0 ∧ τ (Fin.last m) = 1 ∧
    ∀ i : Fin m,
      ((∀ t ∈ Ioo (τ i.castSucc) (τ i.succ), ¬ ∀ᶠ r in 𝓝 t, c.run r ∈ s.physicalRay) ∨
       (∀ t ∈ Ioo (τ i.castSucc) (τ i.succ), c.run t ∈ s.physicalRay ∧
         ∃ v ≤ 0, ∀ t' ∈ Ioo (τ i.castSucc) (τ i.succ), u.val |(value (c.run t')).re| = v))

/-- Any generated stage path stays inside `closure half`. -/
theorem path_in_closure_half {a : Stage} (hg : a.generated) : a.path.trace ⊆ closure half := by
  have hgood := PathMeasurable.good_of_generated hg
  rw [PathMeasurable.path_eq_raw hgood, N15_3G1Cut.trace_ofRaw]
  rintro _ ⟨u, rfl⟩
  rw [PathMeasurable.raw_apply, if_pos hgood]
  unfold Stage.fromTime
  split_ifs with hlt
  · by_cases hr_le : ((((u : ℝ) / (1 - (u : ℝ))).toNNReal : ℝ≥0) : ℝ≥0∞) ≤ a.life
    · exact N1_1.pt_mem_cl (hg.2.1 _ hr_le)
    · have htop : a.life ≠ ⊤ := fun ht => hr_le (ht ▸ le_top)
      rw [hg.2.2.1 _ (not_le.1 hr_le).le]
      exact N1_1.pt_mem_cl (hg.2.1 a.life.toNNReal (ENNReal.coe_toNNReal htop).le)
  · by_cases htop : a.life = ⊤
    · simp only [Stage.endPoint, htop, ↓reduceIte]; exact N17_2Chart.pole_mem
    · simp only [Stage.endPoint, htop, ↓reduceIte]
      exact N1_1.pt_mem_cl (hg.2.1 a.life.toNNReal (ENNReal.coe_toNNReal htop).le)

/-- Joining `Curve.const (pt 0)` on the left with a curve `B` starting at `pt 0` returns `B`. -/
theorem const_join_eq {B : Curve} (hB0 : B.start = pt 0) :
    (Curve.const (pt 0)).join B = B := by
  let ψ : ℝ → ℝ := fun t => if t ≤ 1 / 2 then 0 else 2 * t - 1
  have hψc : ContinuousOn ψ unitInterval := by
    refine ContinuousOn.if (fun t ht => ?_) continuousOn_const
      ((continuousOn_const.mul continuousOn_id).sub continuousOn_const)
    have hle1 : t ≤ 1 / 2 := by
      have hc : IsClosed {a : ℝ | a ≤ 1 / 2} := isClosed_le continuous_id continuous_const
      exact (Set.ext_iff.1 hc.closure_eq t).1 ht.2.1
    have hge1 : 1 / 2 ≤ t := by
      have hc : IsClosed {a : ℝ | 1 / 2 ≤ a} := isClosed_le continuous_const continuous_id
      have hcl : t ∈ closure {a : ℝ | ¬ a ≤ 1 / 2} := by
        have hnot : t ∉ interior {a : ℝ | a ≤ 1 / 2} := ht.2.2
        change t ∈ (interior {a : ℝ | a ≤ 1 / 2})ᶜ at hnot
        rwa [← closure_compl] at hnot
      have hmem : t ∈ closure {a : ℝ | 1 / 2 ≤ a} :=
        closure_mono (show {a : ℝ | ¬ a ≤ 1 / 2} ⊆ {a : ℝ | 1 / 2 ≤ a} from fun a ha => (lt_of_not_ge ha).le) hcl
      exact (Set.ext_iff.1 hc.closure_eq t).1 hmem
    have hfr : t = 1 / 2 := le_antisymm hle1 hge1
    simp [hfr]
  have hψm : MonotoneOn ψ unitInterval := fun x hx y hy hxy => by
    dsimp only [ψ]; split_ifs with h1 h2 h2
    · exact le_rfl
    · linarith
    · linarith
    · linarith
  have hψmap : ∀ x ∈ unitInterval, ψ x ∈ unitInterval := fun x hx => by
    dsimp only [ψ]; split_ifs with h
    · exact unitInterval.zero_mem
    · exact ⟨by linarith, by linarith [hx.2]⟩
  have heq : (Curve.const (pt 0)).join B = Curve.ofFun (B.run ∘ ψ) := by
    unfold Curve.join
    refine N5_2.ofFun_congr fun t ht => ?_
    dsimp only [Function.comp_apply, ψ, N1_1J.joinF]
    split_ifs with h
    · simp [N7_3Base.curve_const_run, ← hB0, Curve.start]
    · rfl
  rw [heq, N5_2.ofFun_comp (N1_2.continuousOn_run B) hψmap hψc hψm (by simp [ψ]) (by norm_num [ψ])]
  exact N1_2.ofFun_run (N4_3Rep.hasRep B)

/-- Exact clock reparametrization of `A.join B` when `A` and `B` are simple curves meeting only at
`A.finish = B.start`: gives a strictly increasing continuous bijection `φ : [0, 1] → [0, 1]` with
junction time `θ ∈ (0, 1)` (`φ θ = 1 / 2`) such that `(A.join B).run t = A.run (2 * φ t)` on `[0, θ]`
and `= B.run (2 * φ t - 1)` on `[θ, 1]`! -/
theorem join_reparam {A B : Curve} (hA : A.Simple) (hB : B.Simple)
    (hjoin : A.finish = B.start) (hdis : A.trace ∩ B.trace = {A.finish}) :
    (A.join B).Simple ∧ (A.join B).start = A.start ∧ (A.join B).finish = B.finish ∧
    (A.join B).trace = A.trace ∪ B.trace ∧
    ∃ (θ : ℝ) (φ : ℝ → ℝ) (ψ : ℝ → ℝ),
      θ ∈ Ioo (0 : ℝ) 1 ∧
      StrictMonoOn φ unitInterval ∧ ContinuousOn φ unitInterval ∧ φ 0 = 0 ∧ φ θ = 1 / 2 ∧ φ 1 = 1 ∧
      StrictMonoOn ψ unitInterval ∧ ContinuousOn ψ unitInterval ∧ ψ 0 = 0 ∧ ψ (1 / 2) = θ ∧ ψ 1 = 1 ∧
      (∀ t ∈ unitInterval, ψ (φ t) = t) ∧ (∀ u ∈ unitInterval, φ (ψ u) = u) ∧
      (∀ t ∈ Icc (0 : ℝ) θ, (A.join B).run t = A.run (2 * φ t)) ∧
      (∀ t ∈ Icc θ 1, (A.join B).run t = B.run (2 * φ t - 1)) := by
  have hSJT := N59_2.simple_join_trace hA hB hjoin hdis
  refine ⟨hSJT.1, hSJT.2.1, hSJT.2.2.1, hSJT.2.2.2, ?_⟩
  let j := N1_1J.joinF A B
  let p : RawCurve := ⟨fun t : unitInterval => j t, (N1_1J.continuous_joinF hjoin).comp continuous_subtype_val⟩
  have hp_inj : Function.Injective p := by
    intro s t hst
    apply Subtype.ext
    have hcross {a b : ℝ} (ha : a ∈ unitInterval) (hb : b ∈ unitInterval)
        (ha' : a ≤ 1 / 2) (hb' : 1 / 2 < b) (he : A.run (2 * a) = B.run (2 * b - 1)) : False := by
      have haA : 2 * a ∈ unitInterval := ⟨by linarith [ha.1], by linarith⟩
      have hbB : 2 * b - 1 ∈ unitInterval := ⟨by linarith, by linarith [hb.2]⟩
      have hmem : A.run (2 * a) ∈ A.trace ∩ B.trace := ⟨⟨_, haA, rfl⟩, ⟨_, hbB, he.symm⟩⟩
      rw [hdis] at hmem
      have hB0 : B.run (2 * b - 1) = B.start := he.symm.trans ((show A.run (2 * a) = A.finish from hmem).trans hjoin)
      linarith [hB hbB unitInterval.zero_mem hB0]
    change (if (s : ℝ) ≤ 1 / 2 then A.run (2 * s) else B.run (2 * s - 1)) =
      (if (t : ℝ) ≤ 1 / 2 then A.run (2 * t) else B.run (2 * t - 1)) at hst
    by_cases hs' : (s : ℝ) ≤ 1 / 2
    · by_cases ht' : (t : ℝ) ≤ 1 / 2
      · rw [if_pos hs', if_pos ht'] at hst
        linarith [hA ⟨by linarith [s.2.1], by linarith⟩ ⟨by linarith [t.2.1], by linarith⟩ hst]
      · rw [if_pos hs', if_neg ht'] at hst
        exact (hcross s.2 t.2 hs' (lt_of_not_ge ht') hst).elim
    · by_cases ht' : (t : ℝ) ≤ 1 / 2
      · rw [if_neg hs', if_pos ht'] at hst
        exact (hcross t.2 s.2 ht' (lt_of_not_ge hs') hst.symm).elim
      · rw [if_neg hs', if_neg ht'] at hst
        linarith [hB ⟨by linarith, by linarith [s.2.2]⟩ ⟨by linarith, by linarith [t.2.2]⟩ hst]
  have hL : 0 < Curve.clock p 1 := N4_5B.clock_pos hp_inj
  have hPhi_inj : Function.Injective (N4_3Rep.Phi p) := fun a b h => hp_inj (N4_3Rep.eq_of_Phi_eq p hL h)
  have hPhi_sm : StrictMono (N4_3Rep.Phi p) := fun a b hab => lt_of_le_of_ne (N4_3Rep.Phi_mono p hab.le) fun h => hab.ne (hPhi_inj h)
  have hsec_left : Function.LeftInverse (N4_3Rep.sec p hL) (N4_3Rep.Phi p) := fun u =>
    hPhi_inj (N4_3Rep.Phi_sec p hL (N4_3Rep.Phi p u))
  have hsec_right : Function.RightInverse (N4_3Rep.sec p hL) (N4_3Rep.Phi p) := N4_3Rep.Phi_sec p hL
  let homeo : unitInterval ≃ₜ unitInterval :=
    (N4_3Rep.Phi_continuous p).homeoOfEquivCompactToT2
      (f := Equiv.ofBijective (N4_3Rep.Phi p) ⟨hPhi_inj, N4_3Rep.Phi_surj p hL⟩)
  have hhomeo_apply : ∀ u : unitInterval, homeo u = N4_3Rep.Phi p u := fun _ => rfl
  have hsec_eq : (homeo.symm : unitInterval → unitInterval) = N4_3Rep.sec p hL := by
    funext s; exact hPhi_inj ((hhomeo_apply _).symm.trans ((homeo.apply_symm_apply s).trans (hsec_right s).symm))
  let halfI : unitInterval := ⟨1 / 2, by norm_num⟩
  let θ : ℝ := (N4_3Rep.Phi p halfI : ℝ)
  let ψ : ℝ → ℝ := fun u => (N4_3Rep.Phi p (Set.projIcc 0 1 zero_le_one u) : ℝ)
  let φ : ℝ → ℝ := fun t => (homeo.symm (Set.projIcc 0 1 zero_le_one t) : ℝ)
  have hθ0 : 0 < θ := by
    have : N4_3Rep.Phi p 0 < N4_3Rep.Phi p halfI := hPhi_sm (Subtype.mk_lt_mk.2 (by norm_num [halfI]))
    rwa [N4_3Rep.Phi_zero p hL] at this
  have hθ1 : θ < 1 := by
    have : N4_3Rep.Phi p halfI < N4_3Rep.Phi p 1 := hPhi_sm (Subtype.mk_lt_mk.2 (by norm_num [halfI]))
    rwa [N4_3Rep.Phi_one p hL] at this
  have hφ_sm : StrictMonoOn φ unitInterval := fun a ha b hb hab => by
    have h1 : Set.projIcc (0 : ℝ) 1 zero_le_one a < Set.projIcc 0 1 zero_le_one b := by
      change ((Set.projIcc (0 : ℝ) 1 zero_le_one a : unitInterval) : ℝ) < ((Set.projIcc 0 1 zero_le_one b : unitInterval) : ℝ)
      rw [Set.projIcc_of_mem zero_le_one ha, Set.projIcc_of_mem zero_le_one hb]; exact hab
    by_contra hle; push_neg at hle
    have := hPhi_sm.monotone (show homeo.symm (Set.projIcc 0 1 zero_le_one b) ≤ homeo.symm (Set.projIcc 0 1 zero_le_one a) from hle)
    rw [← hhomeo_apply, ← hhomeo_apply, homeo.apply_symm_apply, homeo.apply_symm_apply] at this
    exact not_lt.2 this h1
  have hψ_sm : StrictMonoOn ψ unitInterval := fun a ha b hb hab => by
    refine hPhi_sm ?_
    change ((Set.projIcc (0 : ℝ) 1 zero_le_one a : unitInterval) : ℝ) < ((Set.projIcc 0 1 zero_le_one b : unitInterval) : ℝ)
    rw [Set.projIcc_of_mem zero_le_one ha, Set.projIcc_of_mem zero_le_one hb]; exact hab
  have hjoin_eq : A.join B = Curve.ofRaw p := N1_2.ofFun_eq_ofRaw (fun _ => rfl)
  have hrun_φ : ∀ t ∈ unitInterval, (A.join B).run t = j (φ t) := fun t ht => by
    have hproj : Set.projIcc (0 : ℝ) 1 zero_le_one t = ⟨t, ht⟩ := Set.projIcc_of_mem zero_le_one ht
    have ht_eq : (N4_3Rep.Phi p (homeo.symm ⟨t, ht⟩) : ℝ) = t :=
      congrArg Subtype.val ((hhomeo_apply _).symm.trans (homeo.apply_symm_apply ⟨t, ht⟩))
    rw [hjoin_eq, ← ht_eq]
    have hrun : (Curve.ofRaw p).rep (N4_3Rep.Phi p (homeo.symm ⟨t, ht⟩)) = p (homeo.symm ⟨t, ht⟩) :=
      N1_1.rep_ofRaw_Phi hL (homeo.symm ⟨t, ht⟩)
    rw [N1_2.run_eq_rep, hrun]
    change j (homeo.symm ⟨t, ht⟩ : ℝ) = j (φ (N4_3Rep.Phi p (homeo.symm ⟨t, ht⟩) : ℝ))
    dsimp only [φ]; rw [Set.projIcc_of_mem zero_le_one (N4_3Rep.Phi p (homeo.symm ⟨t, ht⟩)).2, ← hhomeo_apply, homeo.symm_apply_apply]
  have hφθ : φ θ = 1 / 2 := by
    simp only [φ, θ, Set.projIcc_of_mem zero_le_one (N4_3Rep.Phi p halfI).2, hsec_eq, hsec_left halfI]; rfl
  refine ⟨θ, φ, ψ, ⟨hθ0, hθ1⟩, hφ_sm,
    (continuous_subtype_val.comp (homeo.symm.continuous.comp continuous_projIcc)).continuousOn,
    by simp only [φ, Set.projIcc_of_mem zero_le_one unitInterval.zero_mem, hsec_eq]
       change ((N4_3Rep.sec p hL 0 : unitInterval) : ℝ) = 0
       rw [← N4_3Rep.Phi_zero p hL, hsec_left 0]; rfl,
    hφθ,
    by simp only [φ, Set.projIcc_of_mem zero_le_one unitInterval.one_mem, hsec_eq]
       change ((N4_3Rep.sec p hL 1 : unitInterval) : ℝ) = 1
       rw [← N4_3Rep.Phi_one p hL, hsec_left 1]; rfl,
    hψ_sm, (continuous_subtype_val.comp ((N4_3Rep.Phi_continuous p).comp continuous_projIcc)).continuousOn,
    by simp only [ψ, Set.projIcc_of_mem zero_le_one unitInterval.zero_mem]
       exact congrArg Subtype.val (N4_3Rep.Phi_zero p hL),
    by dsimp only [ψ, θ]; rw [Set.projIcc_of_mem zero_le_one halfI.2],
    by simp only [ψ, Set.projIcc_of_mem zero_le_one unitInterval.one_mem]
       exact congrArg Subtype.val (N4_3Rep.Phi_one p hL),
    fun t ht => by
      dsimp only [ψ, φ]
      rw [Set.projIcc_of_mem zero_le_one ht, Set.projIcc_of_mem zero_le_one (homeo.symm ⟨t, ht⟩).2]
      exact congrArg Subtype.val ((hhomeo_apply _).symm.trans (homeo.apply_symm_apply ⟨t, ht⟩)),
    fun u hu => by
      simp only [ψ, φ, Set.projIcc_of_mem zero_le_one hu, Set.projIcc_of_mem zero_le_one (N4_3Rep.Phi p ⟨u, hu⟩).2,
        hsec_eq, hsec_left ⟨u, hu⟩],
    fun t ht => by
      have htI : t ∈ unitInterval := ⟨ht.1, ht.2.trans hθ1.le⟩
      rw [hrun_φ t htI]
      have hφle : φ t ≤ 1 / 2 := by rw [← hφθ]; exact hφ_sm.monotoneOn htI ⟨hθ0.le, hθ1.le⟩ ht.2
      dsimp only [j, N1_1J.joinF]; rw [if_pos hφle],
    fun t ht => by
      have htI : t ∈ unitInterval := ⟨hθ0.le.trans ht.1, ht.2⟩
      rw [hrun_φ t htI]
      by_cases hteq : t = θ
      · rw [hteq]; simp only [j, N1_1J.joinF, hφθ, le_refl, ↓reduceIte,
          show 2 * (1 / 2 : ℝ) = 1 by norm_num, show 2 * (1 / 2 : ℝ) - 1 = 0 by norm_num]
        exact hjoin.trans (by rw [Curve.start, sub_self])
      · have hφgt : 1 / 2 < φ t := by rw [← hφθ]; exact hφ_sm ⟨hθ0.le, hθ1.le⟩ htI (lt_of_le_of_ne ht.1 (Ne.symm hteq))
        dsimp only [j, N1_1J.joinF]; rw [if_neg (not_le.2 hφgt)]⟩

/-- Append a monotone connector piece `B` (lying in `s.physicalRay` on `(0, 1)` with constant wall
value `v₀ ≤ 0`) to a `PieceSpec` curve `A`. -/
theorem pieceSpec_join_connector {s : Side} {u : Wall} {A B : Curve}
    (hA : PieceSpec s u A) (hBsimp : B.Simple)
    (hjoin : A.finish = B.start) (hdis : A.trace ∩ B.trace = {A.finish})
    (hBin : B.trace ⊆ closure half) (hBopp : Disjoint B.trace s.opp.physicalRay)
    {v₀ : ℝ} (hv₀ : v₀ ≤ 0)
    (hBray : ∀ t ∈ Ioo (0 : ℝ) 1, B.run t ∈ s.physicalRay ∧ u.val |(value (B.run t)).re| = v₀)
    (hB0_le : B.run 0 ∈ s.physicalRay → u.val |(value (B.run 0)).re| ≤ 0) :
    PieceSpec s u (A.join B) := by
  rcases hA.simple with rfl | hAsimp
  · have hB0 : B.start = pt 0 := hjoin.symm.trans (by simp [Curve.finish, N7_3Base.curve_const_run])
    rw [const_join_eq hB0]
    refine ⟨hB0, Or.inr hBsimp, hBin, hBopp,
      fun t ht _ => (hBray t ht).2.le.trans hv₀,
      ⟨1, ![0, 1], fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all, rfl, rfl, fun i => by
        fin_cases i; right; intro t ht; exact ⟨(hBray t ht).1, v₀, hv₀, fun t' ht' => (hBray t' ht').2⟩⟩⟩
  · obtain ⟨hJsimp, hJstart, _, hJtrace, θ, φ, ψ, hθ, hφsm, hφc, hφ0, hφθ, hφ1,
      hψsm, hψc, hψ0, hψhalf, hψ1, hψφ, hφψ, hrunL, hrunR⟩ := join_reparam hAsimp hBsimp hjoin hdis
    refine ⟨hJstart.trans hA.start_eq, Or.inr hJsimp, hJtrace ▸ union_subset hA.in_cl hBin,
      hJtrace ▸ Disjoint.union_left hA.disj_opp hBopp, ?_, ?_⟩
    · intro t ht hev
      rcases lt_trichotomy t θ with hlt | hteq | hgt
      · have hrun_ev : ∀ᶠ r in 𝓝 t, (A.join B).run r = A.run (2 * φ r) := by
          filter_upwards [isOpen_Ioo.mem_nhds ⟨ht.1, hlt⟩] with r hr
          exact hrunL r ⟨hr.1.le, hr.2.le⟩
        have h2φ : 2 * φ t ∈ Ioo (0 : ℝ) 1 := by
          have h1 : 0 < φ t := hφ0 ▸ hφsm unitInterval.zero_mem ⟨ht.1.le, ht.2.le⟩ ht.1
          have h2 : φ t < 1 / 2 := hφθ ▸ hφsm ⟨ht.1.le, ht.2.le⟩ ⟨hθ.1.le, hθ.2.le⟩ hlt
          exact ⟨by linarith, by linarith⟩
        have hψ_at : ContinuousAt (fun x : ℝ => ψ (x / 2)) (2 * φ t) :=
          (hψc.continuousAt (Filter.mem_of_superset (isOpen_Ioo.mem_nhds ⟨by linarith [h2φ.1], by linarith [h2φ.2]⟩)
            Ioo_subset_Icc_self)).comp (continuous_id.div_const 2).continuousAt
        have hpre := hψ_at.preimage_mem_nhds (by
          have : ψ (2 * φ t / 2) = t := by rw [mul_div_cancel_left₀ _ two_ne_zero]; exact hψφ t ⟨ht.1.le, ht.2.le⟩
          rw [this]; exact hev.and hrun_ev)
        have hevA : ∀ᶠ x in 𝓝 (2 * φ t), A.run x ∈ s.physicalRay := by
          filter_upwards [hpre, isOpen_Ioo.mem_nhds h2φ] with x ⟨hx1, hx2⟩ hxI
          have hφψx : φ (ψ (x / 2)) = x / 2 := hφψ (x / 2) ⟨by linarith [hxI.1], by linarith [hxI.2]⟩
          rwa [hx2, hφψx, mul_div_cancel₀ _ two_ne_zero] at hx1
        rw [hrunL t ⟨ht.1.le, hlt.le⟩]
        exact hA.exposed_nonpos (2 * φ t) h2φ hevA
      · rw [hteq, hrunR θ ⟨le_rfl, hθ.2.le⟩, hφθ, show 2 * (1 / 2 : ℝ) - 1 = 0 by norm_num]
        exact hB0_le (by
          have := hev.self_of_nhds
          rwa [hteq, hrunR θ ⟨le_rfl, hθ.2.le⟩, hφθ, show 2 * (1 / 2 : ℝ) - 1 = 0 by norm_num] at this)
      · have h2φ : 2 * φ t - 1 ∈ Ioo (0 : ℝ) 1 := by
          have h1 : 1 / 2 < φ t := hφθ ▸ hφsm ⟨hθ.1.le, hθ.2.le⟩ ⟨ht.1.le, ht.2.le⟩ hgt
          have h2 : φ t < 1 := hφ1 ▸ hφsm ⟨ht.1.le, ht.2.le⟩ unitInterval.one_mem ht.2
          exact ⟨by linarith, by linarith⟩
        rw [hrunR t ⟨hgt.le, ht.2.le⟩]
        exact (hBray _ h2φ).2.le.trans hv₀
    · obtain ⟨m, τ, hτm, hτ0, hτ1, hpieces⟩ := hA.finite_pieces
      let τ' : Fin (m + 2) → ℝ := fun i => if h : i.1 ≤ m then ψ (τ ⟨i.1, by omega⟩ / 2) else 1
      have hτ_mem : ∀ i : Fin (m + 1), τ i / 2 ∈ Icc (0 : ℝ) (1 / 2) := fun i =>
        ⟨by linarith [hτ0 ▸ hτm.monotone (Fin.zero_le i)], by linarith [hτ1 ▸ hτm.monotone (Fin.le_last i)]⟩
      refine ⟨m + 1, τ', ?_, ?_, ?_, ?_⟩
      · intro i j hij
        dsimp only [τ']; split_ifs with hi hj
        · exact hψsm ⟨(hτ_mem _).1, (hτ_mem _).2.trans (by norm_num)⟩
            ⟨(hτ_mem _).1, (hτ_mem _).2.trans (by norm_num)⟩ (div_lt_div_of_pos_right (hτm hij) two_pos)
        · have hle : ψ (τ ⟨i.1, by omega⟩ / 2) ≤ θ := by
            rw [← hψhalf]
            exact hψsm.monotoneOn ⟨(hτ_mem _).1, (hτ_mem _).2.trans (by norm_num)⟩ (by norm_num) (hτ_mem _).2
          exact hle.trans_lt hθ.2
        · omega
        · omega
      · simp [τ', hτ0, hψ0]
      · simp [τ']
      · intro i
        by_cases hi : i.1 < m
        · have hτl : τ' i.castSucc = ψ (τ ⟨i.1, by omega⟩ / 2) := by simp [τ', hi.le]
          have hτr : τ' i.succ = ψ (τ ⟨i.1 + 1, by omega⟩ / 2) := by simp [τ', Nat.succ_le_of_lt hi]
          rw [hτl, hτr]
          have hmap_Ioo : ∀ t ∈ Ioo (ψ (τ ⟨i.1, by omega⟩ / 2)) (ψ (τ ⟨i.1 + 1, by omega⟩ / 2)),
              t ∈ Ioo (0 : ℝ) θ ∧ 2 * φ t ∈ Ioo (τ ⟨i.1, by omega⟩) (τ ⟨i.1 + 1, by omega⟩) := fun t ht => by
            have h0le : 0 ≤ ψ (τ ⟨i.1, by omega⟩ / 2) := by
              rw [← hψ0]; exact hψsm.monotoneOn unitInterval.zero_mem ⟨(hτ_mem _).1, (hτ_mem _).2.trans (by norm_num)⟩ (hτ_mem _).1
            have hleθ : ψ (τ ⟨i.1 + 1, by omega⟩ / 2) ≤ θ := by
              rw [← hψhalf]; exact hψsm.monotoneOn ⟨(hτ_mem _).1, (hτ_mem _).2.trans (by norm_num)⟩ (by norm_num) (hτ_mem _).2
            have htI : t ∈ Ioo (0 : ℝ) θ := ⟨h0le.trans_lt ht.1, ht.2.trans_le hleθ⟩
            have h0le1 : ψ (τ ⟨i.1, by omega⟩ / 2) ≤ 1 := by
              rw [← hψ1]; exact hψsm.monotoneOn ⟨(hτ_mem _).1, (hτ_mem _).2.trans (by norm_num)⟩ unitInterval.one_mem ((hτ_mem _).2.trans (by norm_num))
            have hlt1 : τ ⟨i.1, by omega⟩ / 2 < φ t := by
              rw [← hφψ _ ⟨(hτ_mem _).1, (hτ_mem _).2.trans (by norm_num)⟩]
              exact hφsm ⟨h0le, h0le1⟩ ⟨htI.1.le, htI.2.le.trans hθ.2.le⟩ ht.1
            have hlt2 : φ t < τ ⟨i.1 + 1, by omega⟩ / 2 := by
              rw [← hφψ _ ⟨(hτ_mem _).1, (hτ_mem _).2.trans (by norm_num)⟩]
              exact hφsm ⟨htI.1.le, htI.2.le.trans hθ.2.le⟩ ⟨h0le.trans (ht.1.le.trans ht.2.le), hleθ.trans hθ.2.le⟩ ht.2
            exact ⟨htI, by linarith, by linarith⟩
          rcases hpieces ⟨i.1, hi⟩ with hact | hconn
          · left; intro t ht hev
            obtain ⟨htI, h2φ⟩ := hmap_Ioo t ht
            have hrun_ev : ∀ᶠ r in 𝓝 t, (A.join B).run r = A.run (2 * φ r) := by
              filter_upwards [isOpen_Ioo.mem_nhds htI] with r hr; exact hrunL r ⟨hr.1.le, hr.2.le⟩
            have h2φ01 : 2 * φ t ∈ Ioo (0 : ℝ) 1 :=
              ⟨lt_of_le_of_lt (hτ0 ▸ hτm.monotone (Fin.zero_le _)) h2φ.1, h2φ.2.trans_le (hτ1 ▸ hτm.monotone (Fin.le_last _))⟩
            have hψ_at : ContinuousAt (fun x : ℝ => ψ (x / 2)) (2 * φ t) :=
              (hψc.continuousAt (Filter.mem_of_superset (isOpen_Ioo.mem_nhds ⟨by linarith [h2φ01.1], by linarith [h2φ01.2]⟩)
                Ioo_subset_Icc_self)).comp (continuous_id.div_const 2).continuousAt
            have hpre := hψ_at.preimage_mem_nhds (by
              have : ψ (2 * φ t / 2) = t := by rw [mul_div_cancel_left₀ _ two_ne_zero]; exact hψφ t ⟨htI.1.le, htI.2.le.trans hθ.2.le⟩
              rw [this]; exact hev.and hrun_ev)
            have hevA : ∀ᶠ x in 𝓝 (2 * φ t), A.run x ∈ s.physicalRay := by
              filter_upwards [hpre, isOpen_Ioo.mem_nhds h2φ01] with x ⟨hx1, hx2⟩ hxI
              have hφψx : φ (ψ (x / 2)) = x / 2 := hφψ (x / 2) ⟨by linarith [hxI.1], by linarith [hxI.2]⟩
              rwa [hx2, hφψx, mul_div_cancel₀ _ two_ne_zero] at hx1
            exact hact (2 * φ t) h2φ hevA
          · right; intro t ht
            obtain ⟨htI, h2φ⟩ := hmap_Ioo t ht
            rw [hrunL t ⟨htI.1.le, htI.2.le⟩]
            obtain ⟨hray, v, hv, hval⟩ := hconn (2 * φ t) h2φ
            refine ⟨hray, v, hv, fun t' ht' => ?_⟩
            obtain ⟨ht'I, h2φ'⟩ := hmap_Ioo t' ht'
            rw [hrunL t' ⟨ht'I.1.le, ht'I.2.le⟩]
            exact hval (2 * φ t') h2φ'
        · have him : i.1 = m := by omega
          have hτl : τ' i.castSucc = θ := by
            simp [τ', him, show (⟨m, by omega⟩ : Fin (m + 1)) = Fin.last m from rfl, hτ1, ← one_div, hψhalf]
          have hτr : τ' i.succ = 1 := by simp [τ', him]
          rw [hτl, hτr]
          right; intro t ht
          have h2φ : 2 * φ t - 1 ∈ Ioo (0 : ℝ) 1 := by
            have h1 : 1 / 2 < φ t := hφθ ▸ hφsm ⟨hθ.1.le, hθ.2.le⟩ ⟨hθ.1.le.trans ht.1.le, ht.2.le⟩ ht.1
            have h2 : φ t < 1 := hφ1 ▸ hφsm ⟨hθ.1.le.trans ht.1.le, ht.2.le⟩ unitInterval.one_mem ht.2
            exact ⟨by linarith, by linarith⟩
          rw [hrunR t ⟨ht.1.le, ht.2.le⟩]
          refine ⟨(hBray _ h2φ).1, v₀, hv₀, fun t' ht' => ?_⟩
          have h2φ' : 2 * φ t' - 1 ∈ Ioo (0 : ℝ) 1 := by
            have h1 : 1 / 2 < φ t' := hφθ ▸ hφsm ⟨hθ.1.le, hθ.2.le⟩ ⟨hθ.1.le.trans ht'.1.le, ht'.2.le⟩ ht'.1
            have h2 : φ t' < 1 := hφ1 ▸ hφsm ⟨hθ.1.le.trans ht'.1.le, ht'.2.le⟩ unitInterval.one_mem ht'.2
            exact ⟨by linarith, by linarith⟩
          rw [hrunR t' ⟨ht'.1.le, ht'.2.le⟩]
          exact (hBray _ h2φ').2

/-- Append an active SLE piece `B` (containing no open interval in `s.physicalRay`) to a `PieceSpec` curve `A`. -/
theorem pieceSpec_join_active {s : Side} {u : Wall} {A B : Curve}
    (hA : PieceSpec s u A) (hBsimp : B.Simple)
    (hjoin : A.finish = B.start) (hdis : A.trace ∩ B.trace = {A.finish})
    (hBin : B.trace ⊆ closure half) (hBopp : Disjoint B.trace s.opp.physicalRay)
    (hBno : ∀ t ∈ Ioo (0 : ℝ) 1, ¬ ∀ᶠ r in 𝓝 t, B.run r ∈ s.physicalRay) :
    PieceSpec s u (A.join B) := by
  rcases hA.simple with rfl | hAsimp
  · have hB0 : B.start = pt 0 := hjoin.symm.trans (by simp [Curve.finish, N7_3Base.curve_const_run])
    rw [const_join_eq hB0]
    refine ⟨hB0, Or.inr hBsimp, hBin, hBopp, fun t ht hev => (hBno t ht hev).elim,
      ⟨1, ![0, 1], fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all, rfl, rfl, fun i => by
        fin_cases i; left; exact hBno⟩⟩
  · obtain ⟨hJsimp, hJstart, _, hJtrace, θ, φ, ψ, hθ, hφsm, hφc, hφ0, hφθ, hφ1,
      hψsm, hψc, hψ0, hψhalf, hψ1, hψφ, hφψ, hrunL, hrunR⟩ := join_reparam hAsimp hBsimp hjoin hdis
    have hno_ge : ∀ t ∈ Ico θ 1, ¬ ∀ᶠ r in 𝓝 t, (A.join B).run r ∈ s.physicalRay := by
      intro t ht hev
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hev.and (isOpen_Iio.mem_nhds ht.2))
      let t₀ := t + min (δ / 2) ((1 - t) / 2)
      have ht₀_gt : θ < t₀ := lt_of_le_of_lt ht.1 (by linarith [lt_min (half_pos hδ) (half_pos (sub_pos.2 ht.2))])
      have ht₀_lt : t₀ < 1 := by linarith [min_le_right (δ / 2) ((1 - t) / 2), sub_pos.2 ht.2]
      have h2φ : 2 * φ t₀ - 1 ∈ Ioo (0 : ℝ) 1 := by
        have h1 : 1 / 2 < φ t₀ := hφθ ▸ hφsm ⟨hθ.1.le, hθ.2.le⟩ ⟨hθ.1.le.trans ht₀_gt.le, ht₀_lt.le⟩ ht₀_gt
        have h2 : φ t₀ < 1 := hφ1 ▸ hφsm ⟨hθ.1.le.trans ht₀_gt.le, ht₀_lt.le⟩ unitInterval.one_mem ht₀_lt
        exact ⟨by linarith, by linarith⟩
      have hψ_at : ContinuousAt (fun x : ℝ => ψ ((x + 1) / 2)) (2 * φ t₀ - 1) :=
        (hψc.continuousAt (Filter.mem_of_superset (isOpen_Ioo.mem_nhds ⟨by linarith [h2φ.1], by linarith [h2φ.2]⟩)
          Ioo_subset_Icc_self)).comp ((continuous_id.add continuous_const).div_const 2).continuousAt
      have ht₀_ball : t₀ ∈ Metric.ball t δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith [lt_min (half_pos hδ) (half_pos (sub_pos.2 ht.2))])]
        linarith [min_le_left (δ / 2) ((1 - t) / 2)]
      have hpre := hψ_at.preimage_mem_nhds (by
        have : ψ (((2 * φ t₀ - 1) + 1) / 2) = t₀ := by
          rw [show ((2 * φ t₀ - 1) + 1) / 2 = φ t₀ by ring]; exact hψφ t₀ ⟨hθ.1.le.trans ht₀_gt.le, ht₀_lt.le⟩
        rw [this]; exact (Metric.isOpen_ball.inter (isOpen_Ioo (a := θ) (b := 1))).mem_nhds ⟨ht₀_ball, ht₀_gt, ht₀_lt⟩)
      have hevB : ∀ᶠ x in 𝓝 (2 * φ t₀ - 1), B.run x ∈ s.physicalRay := by
        filter_upwards [hpre, isOpen_Ioo.mem_nhds h2φ] with x ⟨hxB, hxI⟩ hx01
        have h1 := (hball hxB).1
        have hφψx : φ (ψ ((x + 1) / 2)) = (x + 1) / 2 := hφψ _ ⟨by linarith [hx01.1], by linarith [hx01.2]⟩
        rwa [hrunR _ ⟨hxI.1.le, hxI.2.le⟩, hφψx, show 2 * ((x + 1) / 2) - 1 = x by ring] at h1
      exact hBno _ h2φ hevB
    refine ⟨hJstart.trans hA.start_eq, Or.inr hJsimp, hJtrace ▸ union_subset hA.in_cl hBin,
      hJtrace ▸ Disjoint.union_left hA.disj_opp hBopp, ?_, ?_⟩
    · intro t ht hev
      rcases lt_or_ge t θ with hlt | hge
      · have hrun_ev : ∀ᶠ r in 𝓝 t, (A.join B).run r = A.run (2 * φ r) := by
          filter_upwards [isOpen_Ioo.mem_nhds ⟨ht.1, hlt⟩] with r hr; exact hrunL r ⟨hr.1.le, hr.2.le⟩
        have h2φ : 2 * φ t ∈ Ioo (0 : ℝ) 1 := by
          have h1 : 0 < φ t := hφ0 ▸ hφsm unitInterval.zero_mem ⟨ht.1.le, ht.2.le⟩ ht.1
          have h2 : φ t < 1 / 2 := hφθ ▸ hφsm ⟨ht.1.le, ht.2.le⟩ ⟨hθ.1.le, hθ.2.le⟩ hlt
          exact ⟨by linarith, by linarith⟩
        have hψ_at : ContinuousAt (fun x : ℝ => ψ (x / 2)) (2 * φ t) :=
          (hψc.continuousAt (Filter.mem_of_superset (isOpen_Ioo.mem_nhds ⟨by linarith [h2φ.1], by linarith [h2φ.2]⟩)
            Ioo_subset_Icc_self)).comp (continuous_id.div_const 2).continuousAt
        have hpre := hψ_at.preimage_mem_nhds (by
          have : ψ (2 * φ t / 2) = t := by rw [mul_div_cancel_left₀ _ two_ne_zero]; exact hψφ t ⟨ht.1.le, ht.2.le⟩
          rw [this]; exact hev.and hrun_ev)
        have hevA : ∀ᶠ x in 𝓝 (2 * φ t), A.run x ∈ s.physicalRay := by
          filter_upwards [hpre, isOpen_Ioo.mem_nhds h2φ] with x ⟨hx1, hx2⟩ hxI
          have hφψx : φ (ψ (x / 2)) = x / 2 := hφψ (x / 2) ⟨by linarith [hxI.1], by linarith [hxI.2]⟩
          rwa [hx2, hφψx, mul_div_cancel₀ _ two_ne_zero] at hx1
        rw [hrunL t ⟨ht.1.le, hlt.le⟩]
        exact hA.exposed_nonpos (2 * φ t) h2φ hevA
      · exact (hno_ge t ⟨hge, ht.2⟩ hev).elim
    · obtain ⟨m, τ, hτm, hτ0, hτ1, hpieces⟩ := hA.finite_pieces
      let τ' : Fin (m + 2) → ℝ := fun i => if h : i.1 ≤ m then ψ (τ ⟨i.1, by omega⟩ / 2) else 1
      have hτ_mem : ∀ i : Fin (m + 1), τ i / 2 ∈ Icc (0 : ℝ) (1 / 2) := fun i =>
        ⟨by linarith [hτ0 ▸ hτm.monotone (Fin.zero_le i)], by linarith [hτ1 ▸ hτm.monotone (Fin.le_last i)]⟩
      refine ⟨m + 1, τ', ?_, ?_, ?_, ?_⟩
      · intro i j hij
        dsimp only [τ']; split_ifs with hi hj
        · exact hψsm ⟨(hτ_mem _).1, (hτ_mem _).2.trans (by norm_num)⟩
            ⟨(hτ_mem _).1, (hτ_mem _).2.trans (by norm_num)⟩ (div_lt_div_of_pos_right (hτm hij) two_pos)
        · have hle : ψ (τ ⟨i.1, by omega⟩ / 2) ≤ θ := by
            rw [← hψhalf]; exact hψsm.monotoneOn ⟨(hτ_mem _).1, (hτ_mem _).2.trans (by norm_num)⟩ (by norm_num) (hτ_mem _).2
          exact hle.trans_lt hθ.2
        · omega
        · omega
      · simp [τ', hτ0, hψ0]
      · simp [τ']
      · intro i
        by_cases hi : i.1 < m
        · have hτl : τ' i.castSucc = ψ (τ ⟨i.1, by omega⟩ / 2) := by simp [τ', hi.le]
          have hτr : τ' i.succ = ψ (τ ⟨i.1 + 1, by omega⟩ / 2) := by simp [τ', Nat.succ_le_of_lt hi]
          rw [hτl, hτr]
          have hmap_Ioo : ∀ t ∈ Ioo (ψ (τ ⟨i.1, by omega⟩ / 2)) (ψ (τ ⟨i.1 + 1, by omega⟩ / 2)),
              t ∈ Ioo (0 : ℝ) θ ∧ 2 * φ t ∈ Ioo (τ ⟨i.1, by omega⟩) (τ ⟨i.1 + 1, by omega⟩) := fun t ht => by
            have h0le : 0 ≤ ψ (τ ⟨i.1, by omega⟩ / 2) := by
              rw [← hψ0]; exact hψsm.monotoneOn unitInterval.zero_mem ⟨(hτ_mem _).1, (hτ_mem _).2.trans (by norm_num)⟩ (hτ_mem _).1
            have hleθ : ψ (τ ⟨i.1 + 1, by omega⟩ / 2) ≤ θ := by
              rw [← hψhalf]; exact hψsm.monotoneOn ⟨(hτ_mem _).1, (hτ_mem _).2.trans (by norm_num)⟩ (by norm_num) (hτ_mem _).2
            have htI : t ∈ Ioo (0 : ℝ) θ := ⟨h0le.trans_lt ht.1, ht.2.trans_le hleθ⟩
            have h0le1 : ψ (τ ⟨i.1, by omega⟩ / 2) ≤ 1 := (ht.1.le.trans ht.2.le).trans (hleθ.trans hθ.2.le)
            have hlt1 : τ ⟨i.1, by omega⟩ / 2 < φ t := by
              rw [← hφψ _ ⟨(hτ_mem _).1, (hτ_mem _).2.trans (by norm_num)⟩]
              exact hφsm ⟨h0le, h0le1⟩ ⟨htI.1.le, htI.2.le.trans hθ.2.le⟩ ht.1
            have hlt2 : φ t < τ ⟨i.1 + 1, by omega⟩ / 2 := by
              rw [← hφψ _ ⟨(hτ_mem _).1, (hτ_mem _).2.trans (by norm_num)⟩]
              exact hφsm ⟨htI.1.le, htI.2.le.trans hθ.2.le⟩ ⟨h0le.trans (ht.1.le.trans ht.2.le), hleθ.trans hθ.2.le⟩ ht.2
            exact ⟨htI, by linarith, by linarith⟩
          rcases hpieces ⟨i.1, hi⟩ with hact | hconn
          · left; intro t ht hev
            obtain ⟨htI, h2φ⟩ := hmap_Ioo t ht
            have hrun_ev : ∀ᶠ r in 𝓝 t, (A.join B).run r = A.run (2 * φ r) := by
              filter_upwards [isOpen_Ioo.mem_nhds htI] with r hr; exact hrunL r ⟨hr.1.le, hr.2.le⟩
            have h2φ01 : 2 * φ t ∈ Ioo (0 : ℝ) 1 :=
              ⟨lt_of_le_of_lt (hτ0 ▸ hτm.monotone (Fin.zero_le _)) h2φ.1, h2φ.2.trans_le (hτ1 ▸ hτm.monotone (Fin.le_last _))⟩
            have hψ_at : ContinuousAt (fun x : ℝ => ψ (x / 2)) (2 * φ t) :=
              (hψc.continuousAt (Filter.mem_of_superset (isOpen_Ioo.mem_nhds ⟨by linarith [h2φ01.1], by linarith [h2φ01.2]⟩)
                Ioo_subset_Icc_self)).comp (continuous_id.div_const 2).continuousAt
            have hpre := hψ_at.preimage_mem_nhds (by
              have : ψ (2 * φ t / 2) = t := by rw [mul_div_cancel_left₀ _ two_ne_zero]; exact hψφ t ⟨htI.1.le, htI.2.le.trans hθ.2.le⟩
              rw [this]; exact hev.and hrun_ev)
            have hevA : ∀ᶠ x in 𝓝 (2 * φ t), A.run x ∈ s.physicalRay := by
              filter_upwards [hpre, isOpen_Ioo.mem_nhds h2φ01] with x ⟨hx1, hx2⟩ hxI
              have hφψx : φ (ψ (x / 2)) = x / 2 := hφψ (x / 2) ⟨by linarith [hxI.1], by linarith [hxI.2]⟩
              rwa [hx2, hφψx, mul_div_cancel₀ _ two_ne_zero] at hx1
            exact hact (2 * φ t) h2φ hevA
          · right; intro t ht
            obtain ⟨htI, h2φ⟩ := hmap_Ioo t ht
            rw [hrunL t ⟨htI.1.le, htI.2.le⟩]
            obtain ⟨hray, v, hv, hval⟩ := hconn (2 * φ t) h2φ
            refine ⟨hray, v, hv, fun t' ht' => ?_⟩
            obtain ⟨ht'I, h2φ'⟩ := hmap_Ioo t' ht'
            rw [hrunL t' ⟨ht'I.1.le, ht'I.2.le⟩]
            exact hval (2 * φ t') h2φ'
        · have him : i.1 = m := by omega
          have hτl : τ' i.castSucc = θ := by
            simp [τ', him, show (⟨m, by omega⟩ : Fin (m + 1)) = Fin.last m from rfl, hτ1, ← one_div, hψhalf]
          have hτr : τ' i.succ = 1 := by simp [τ', him]
          rw [hτl, hτr]
          left; intro t ht hev
          exact hno_ge t ⟨ht.1.le, ht.2⟩ hev

/-- Full inductive geometric invariant of a `Cursor` during a pass `⟨k, s, u, h⟩`. -/
structure CursorGeom (k : ℝ) (s : Side) (u : Wall) (h0 : HField) (c : Cursor) : Prop where
  word_ok : PassWordOK k s c.w
  piece : PieceSpec s u c.past
  finish_eq : if c.done then c.past.finish = pole else c.past.finish = c.chart (pt 0)
  pole_not_mem : c.done = false → pole ∉ c.past.trace
  finite_on_cl : c.done = false → ∀ z : ℂ, 0 ≤ z.im → c.chart (pt z) ≠ pole
  /-- When `c.done = false`, `c.chart` is a continuous conformal map of `closure half` onto the
  unbounded component `H \ fillH c.past.finiteTrace` sending `pole ↦ pole`, with a unique origin
  preimage `y_* ∈ s.opp.ray ∪ {0}` separating `s.opp.physicalRay` from the `s.opp`-side of `c.past`,
  and a calibrated argument lift `α` so `c.h = coordField hWin (localCoord c.chart) α (chi k) h0`. -/
  chart_spec : c.done = false →
    ∃ (y_star : ℝ) (α : ℂ → ℝ),
      ((y_star = 0 ∨ y_star ∈ s.opp.ray) ∧ (c.past = .const (pt 0) → y_star = 0)) ∧
      ContinuousOn c.chart (closure half) ∧
      MapsTo c.chart (closure half) (closure half) ∧
      DifferentiableOn ℂ (localCoord c.chart) QH ∧
      InjOn (localCoord c.chart) QH ∧
      localCoord c.chart '' QH = QH \ InteractingSLE.fillH c.past.finiteTrace ∧
      c.chart pole = pole ∧
      c.chart (realPt y_star) = pt 0 ∧
      (∀ x : ℝ, s.opp.sign * (x - y_star) > 0 → c.chart (realPt x) ∈ s.opp.physicalRay) ∧
      (∀ x : ℝ, s.opp.sign * (x - y_star) > 0 → c.w.cum s.opp |x| = avoid k) ∧
      (∀ x : ℝ, 0 < s.sign * x → c.chart (realPt x) ∈ s.physicalRay) ∧
      Disjoint (c.chart '' (realPt '' s.ray)) c.past.trace ∧
      StrictMonoOn (fun t : ℝ => s.sign * (value (c.chart (realPt (s.sign * t)))).re) (Ioi 0) ∧
      (∀ x : ℝ, x ∈ s.ray → |(value (c.chart (realPt x))).re| ∉ u.steps.map Prod.fst →
        c.w.cum s |x| = -2 + u.val |(value (c.chart (realPt x))).re|) ∧
      (∀ x : ℝ, 0 < s.opp.sign * x → s.opp.sign * x < s.opp.sign * y_star →
        c.chart (realPt x) ∈ c.past.trace ∧
        ((∀ᶠ z in 𝓝[≠] x, c.chart (realPt z) ∈ s.physicalRay) → c.chart (realPt x) ∈ s.physicalRay) ∧
        (x ∉ c.w.marks → (∀ᶠ y in 𝓝 x, c.chart (realPt y) ∈ s.physicalRay) →
          |(value (c.chart (realPt x))).re| ∉ u.steps.map Prod.fst →
          c.w.heights k x = s.sign * lam k * (-1 + u.val |(value (c.chart (realPt x))).re|)) ∧
        (x ∉ c.w.marks → ¬ (∀ᶠ y in 𝓝 x, c.chart (realPt y) ∈ s.physicalRay) →
          ∀ᶠ y in 𝓝 x, y ∉ c.w.marks → c.chart (realPt y) ∉ s.physicalRay → c.w.heights k y = -s.sign * lam k)) ∧
      Lift QH (localCoord c.chart) α ∧
      (∀ x : ℝ, s.opp.sign * (x - y_star) > 0 → Tendsto α (𝓝[QH] (x : ℂ)) (𝓝 0)) ∧
      c.h = coordField hWin (localCoord c.chart) α (chi k) h0

/-- Right-continuity of `Wall.val`: if `u.val` equals `v` on all points in a right neighborhood of
`r₀` avoiding `u.steps.map Prod.fst`, then `u.val r₀ = v`. -/
theorem wall_val_eq_of_right_const (u : Wall) {r₀ v : ℝ}
    (h : ∀ᶠ r in 𝓝[>] r₀, r ∉ u.steps.map Prod.fst → u.val r = v) :
    u.val r₀ = v := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 h
  let S : Finset u.Idx := Finset.univ.filter fun i => r₀ < u.pos i
  let ε : ℝ := if hS : S.Nonempty then min δ ((S.inf' hS fun i => u.pos i) - r₀) else δ
  have hε : 0 < ε := by
    dsimp only [ε]; split_ifs with hS
    · refine lt_min hδ (sub_pos.2 ?_)
      obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_inf' hS (fun i => u.pos i)
      rw [heq]; exact (Finset.mem_filter.1 hi).2
    · exact hδ
  let r₁ := r₀ + ε / 2
  have hr₁_gt : r₀ < r₁ := by dsimp only [r₁]; linarith
  have hr₁_lt : r₁ < r₀ + δ := by
    have : ε ≤ δ := by dsimp only [ε]; split_ifs; exact min_le_left _ _; exact le_rfl
    dsimp only [r₁]; linarith
  have hr₁_not : r₁ ∉ u.steps.map Prod.fst := by
    intro hmem
    obtain ⟨p, hp, hp_eq⟩ := List.mem_map.1 hmem
    obtain ⟨i, hi⟩ := List.mem_iff_get.1 hp
    have hpos_eq : u.pos i = r₁ := (congrArg Prod.fst hi).trans hp_eq
    have hiS : i ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, hpos_eq.symm ▸ hr₁_gt⟩
    have hinf_le : (S.inf' ⟨i, hiS⟩ fun j => u.pos j) ≤ u.pos i := Finset.inf'_le _ hiS
    have hε_le : ε ≤ (S.inf' ⟨i, hiS⟩ fun j => u.pos j) - r₀ := by
      dsimp only [ε]; rw [dif_pos ⟨i, hiS⟩]; exact min_le_right _ _
    dsimp only [r₁] at hpos_eq; linarith
  have hval_eq : u.val r₀ = u.val r₁ := by
    unfold Wall.val; congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have hiff : u.pos i ≤ r₀ ↔ u.pos i ≤ r₁ := by
      constructor
      · intro hle; linarith
      · intro hle
        by_contra hgt; push_neg at hgt
        have hiS : i ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, hgt⟩
        have hinf_le : (S.inf' ⟨i, hiS⟩ fun j => u.pos j) ≤ u.pos i := Finset.inf'_le _ hiS
        have hε_le : ε ≤ (S.inf' ⟨i, hiS⟩ fun j => u.pos j) - r₀ := by
          dsimp only [ε]; rw [dif_pos ⟨i, hiS⟩]; exact min_le_right _ _
        dsimp only [r₁] at hle; linarith
    simp [hiff]
  rw [hval_eq]
  exact hball ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.2 hr₁_gt)]; linarith, hr₁_gt⟩ hr₁_not

/-- Along a ray interval `(t₀, t₁)` (`0 ≤ t₀ < t₁`) where `c.w.cum s` is identically `v - 2`,
right-continuity of `u.val` and IVT along the strictly increasing continuous map
`t ↦ s.sign * (value (c.chart (realPt (s.sign * t)))).re` force `u.val |(value (c.chart (realPt (s.sign * t₀)))).re| = v`. -/
theorem wall_val_eq_along_ray {s : Side} {u : Wall} {w : Word} {f : SphereMap}
    (hcont : ContinuousOn f (closure half))
    (hs_ray : ∀ x : ℝ, 0 < s.sign * x → f (realPt x) ∈ s.physicalRay)
    (hs_mono : StrictMonoOn (fun t : ℝ => s.sign * (value (f (realPt (s.sign * t)))).re) (Ioi 0))
    (hs_cum : ∀ x : ℝ, x ∈ s.ray → |(value (f (realPt x))).re| ∉ u.steps.map Prod.fst →
      w.cum s |x| = -2 + u.val |(value (f (realPt x))).re|)
    {t₀ t₁ v : ℝ} (ht₀ : 0 ≤ t₀) (ht01 : t₀ < t₁)
    (hf0_ne : f (realPt (s.sign * t₀)) ≠ pole)
    (hf0_abs : |(value (f (realPt (s.sign * t₀)))).re| = s.sign * (value (f (realPt (s.sign * t₀)))).re)
    (hcum : ∀ t ∈ Ioo t₀ t₁, w.cum s t = v - 2) :
    u.val |(value (f (realPt (s.sign * t₀)))).re| = v := by
  let g : ℝ → ℝ := fun t => s.sign * (value (f (realPt (s.sign * t)))).re
  have hg_cont : ContinuousOn g (Icc t₀ t₁) := fun t ht => by
    have hne : f (realPt (s.sign * t)) ≠ pole := by
      rcases eq_or_lt_of_le ht.1 with rfl | hgt
      · exact hf0_ne
      · obtain ⟨y, _, hy⟩ := hs_ray (s.sign * t) (by rw [← mul_assoc, Side.sign_sq, one_mul]; exact ht₀.trans_lt hgt)
        rw [← hy]; exact OnePoint.coe_ne_infty (y : ℂ)
    have h1 : ContinuousWithinAt (fun r : ℝ => f (realPt (s.sign * r))) (Icc t₀ t₁) t :=
      ContinuousWithinAt.comp (g := f) (f := fun r : ℝ => realPt (s.sign * r))
        (hcont _ (N4_5J.realPt_mem_closure _))
        ((OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))).continuousWithinAt)
        (fun _ _ => N4_5J.realPt_mem_closure _)
    have h2 : ContinuousWithinAt (fun r : ℝ => value (f (realPt (s.sign * r)))) (Icc t₀ t₁) t :=
      ContinuousAt.comp_continuousWithinAt (g := value) (N4_5.continuousAt_value hne) h1
    exact continuousWithinAt_const.mul (Complex.continuous_re.continuousAt.comp_continuousWithinAt h2)
  have hg_lt : g t₀ < g t₁ := by
    let tm := (t₀ + t₁) / 2
    have htm_pos : 0 < tm := by dsimp only [tm]; linarith
    have ht1_pos : 0 < t₁ := by linarith
    have hmid_lt : g tm < g t₁ := hs_mono htm_pos ht1_pos (by dsimp only [tm]; linarith)
    have h0_le : g t₀ ≤ g tm := by
      rcases eq_or_lt_of_le ht₀ with rfl | ht0pos
      · have hlim : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 (g 0)) :=
          (hg_cont 0 ⟨le_rfl, ht01.le⟩).tendsto.mono_left (nhdsWithin_le_iff.2 (by
            filter_upwards [Ioo_mem_nhdsGT ht01] with r hr; exact ⟨hr.1.le, hr.2.le⟩))
        exact le_of_tendsto hlim (by
          filter_upwards [Ioo_mem_nhdsGT htm_pos] with r hr
          exact (hs_mono hr.1 htm_pos hr.2).le)
      · exact (hs_mono ht0pos htm_pos (by dsimp only [tm]; linarith)).le
    exact h0_le.trans_lt hmid_lt
  rw [hf0_abs]
  refine wall_val_eq_of_right_const u ?_
  filter_upwards [Ioo_mem_nhdsGT hg_lt] with r hr hnot
  obtain ⟨t, ht, hgt⟩ := intermediate_value_Ioo ht01.le hg_cont hr
  have htpos : 0 < t := ht₀.trans_lt ht.1
  have hsr : s.sign * t ∈ s.ray := by show 0 < s.sign * (s.sign * t); rw [← mul_assoc, Side.sign_sq, one_mul]; exact htpos
  have hray := hs_ray (s.sign * t) hsr
  have habs_eq : |(value (f (realPt (s.sign * t)))).re| = r := by
    obtain ⟨y, hyr, hy⟩ := hray
    have hv : (value (f (realPt (s.sign * t)))).re = y := by rw [← hy]; simp [realPt, value, pt]
    rw [← hgt]; dsimp only [g]; rw [hv]
    cases s
    · have hyn : y < 0 := by have : 0 < (-1 : ℝ) * y := hyr; linarith
      rw [abs_of_neg hyn]; simp [Side.sign]
    · have hyp : 0 < y := by simpa [Side.ray, Side.sign] using hyr
      rw [abs_of_pos hyp]; simp [Side.sign]
  have hcum_t := hs_cum (s.sign * t) hsr (habs_eq ▸ hnot)
  have habs_t : |s.sign * t| = t := by rw [abs_mul, Side.abs_sign, one_mul, abs_of_pos htpos]
  rw [habs_eq, habs_t, hcum t ht] at hcum_t
  linarith

/-- Base case: `Cursor.beginPass k s u h` satisfies `CursorGeom`. -/
theorem cursorGeom_beginPass {k : ℝ} (hk : ordinary k) (s : Side) {u : Wall} (hu : u.valid) (h0 : HField) :
    CursorGeom k s u h0 (Cursor.beginPass k s u h0) := by
  refine ⟨passWord_ok hk s hu, ?_, by simp [Cursor.beginPass, Curve.finish, N7_3Base.curve_const_run], ?_, fun _ z _ => OnePoint.coe_ne_infty z, ?_⟩
  · -- `PieceSpec` for `.const (pt 0)` (degenerate starting curve: `openTrace` is `{pt 0}`, never in `s.physicalRay`)
    refine ⟨by simp [Cursor.beginPass, Curve.start, N7_3Base.curve_const_run], Or.inl rfl,
      by
        rintro z ⟨t, _, rfl⟩
        simp only [Cursor.beginPass, N7_3Base.curve_const_run]
        exact N4_5J.realPt_mem_closure 0,
      Set.disjoint_left.2 fun z hz ⟨x, hxr, hzx⟩ => by
        simp only [Cursor.beginPass, Curve.trace, N7_3Base.curve_const_run, mem_image, mem_Icc] at hz
        obtain ⟨_, _, rfl⟩ := hz
        have hx0 : x = 0 := Complex.ofReal_injective (OnePoint.coe_injective hzx)
        rw [hx0] at hxr; simp [Side.ray] at hxr,
      fun t ht hev => by
        exfalso
        have hmem := hev.self_of_nhds
        simp only [Cursor.beginPass, N7_3Base.curve_const_run] at hmem
        obtain ⟨x, hxr, hzx⟩ := hmem
        have hx0 : x = 0 := Complex.ofReal_injective (OnePoint.coe_injective hzx)
        rw [hx0] at hxr; simp [Side.ray] at hxr,
      ⟨1, ![0, 1], fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all, rfl, rfl, fun i => by
        fin_cases i; left; intro t _ hev
        have hmem := hev.self_of_nhds
        simp only [Cursor.beginPass, N7_3Base.curve_const_run] at hmem
        obtain ⟨x, hxr, hzx⟩ := hmem
        have hx0 : x = 0 := Complex.ofReal_injective (OnePoint.coe_injective hzx)
        rw [hx0] at hxr; simp [Side.ray] at hxr⟩⟩
  · intro _ hmem
    simp only [Cursor.beginPass, Curve.trace, N7_3Base.curve_const_run, mem_image, mem_Icc] at hmem
    obtain ⟨_, _, hp⟩ := hmem
    exact OnePoint.coe_ne_infty 0 hp
  · intro _
    refine ⟨0, fun _ => 0, ⟨Or.inl rfl, fun _ => rfl⟩, continuousOn_id, mapsTo_id _, differentiableOn_id,
      injOn_id _, ?_, rfl, rfl,
      fun x hx => ⟨x, by simpa [Side.ray] using hx, rfl⟩,
      fun x hx => by
        have hat : (Cursor.beginPass k s u h0).w.atSide s.opp = [(0, avoid k)] := by cases s <;> rfl
        unfold Word.cum; rw [hat]; simp [abs_nonneg x],
      fun x hx => ⟨x, hx, rfl⟩,
      Set.disjoint_left.2 (fun z ⟨_, ⟨x, hxr, rfl⟩, hzx⟩ hz => by
        simp only [Cursor.beginPass, Curve.trace, N7_3Base.curve_const_run, mem_image, mem_Icc] at hz
        obtain ⟨_, _, rfl⟩ := hz
        have hx0 : x = 0 := Complex.ofReal_injective (OnePoint.coe_injective hzx)
        rw [hx0] at hxr; simp [Side.ray] at hxr),
      fun t₁ h1 t₂ h2 h12 => by
        show s.sign * (s.sign * t₁) < s.sign * (s.sign * t₂)
        rw [← mul_assoc, ← mul_assoc, Side.sign_sq, one_mul, one_mul]; exact h12,
      fun x hx _ => by
        exact N7_3Base.passWord_cum_self k s hu (abs_nonneg _),
      fun x h1 h2 => by linarith,
      ⟨continuousOn_const, fun z _ => by
        have hlc : value ∘ (Cursor.beginPass k s u h0).chart ∘ pt = id := by
          ext w; simp [Cursor.beginPass, value, pt]
        simp [ArgOf, localCoord, hlc, deriv_id'', cis]⟩,
      fun _ _ => tendsto_const_nhds, ?_⟩
    · -- `id '' QH = QH \ fillH {0} = QH`
      have hlc_id : localCoord (Cursor.beginPass k s u h0).chart = id := by
        ext z; simp [Cursor.beginPass, localCoord, value, pt]
      rw [hlc_id, image_id]
      ext z; simp only [mem_diff, iff_self_and]
      intro hz hfill
      have hsub : ({(0 : ℂ)} : Set ℂ) ⊆ {w : ℂ | w.im ≤ 0} := by simp
      have h0 : (Cursor.beginPass k s u h0).past.finiteTrace = {(0 : ℂ)} := by
        ext w; simp [Cursor.beginPass, Curve.finiteTrace, Curve.trace, N7_3Base.curve_const_run, pt]
      rw [h0] at hfill
      exact (InteractingSLE.YuanCharacterisation.fillH_eq_empty_of_subset hsub ▸ hfill).elim
    · -- `h0 = coordField hWin id 0 (chi k) h0`
      unfold Cursor.beginPass coordField
      simp only [neg_mul, mul_zero]
      have hpull : PullAdd (U := hWin) (V := hWin) id (fun _ => (0 : ℝ)) h0 h0 := fun φ =>
        ⟨φ, by rw [image_id]; exact φ.tsupport_subset, fun z _ => by simp [deriv_id''], by simp⟩
      have hspec := Classical.epsilon_spec (p := PullAdd (U := hWin) (V := hWin) id (fun _ => (0 : ℝ)) h0) ⟨h0, hpull⟩
      ext φ
      obtain ⟨ψ, _, hψ, heq⟩ := hspec φ
      have hψeq : ψ = φ := by ext z; by_cases hz : z ∈ QH; simpa [deriv_id''] using hψ z hz; simp [ψ.zero_on_compl hz, φ.zero_on_compl hz]
      change h0 φ = (Classical.epsilon (PullAdd (U := hWin) (V := hWin) id (fun _ => (0 : ℝ)) h0)) φ
      simpa [hψeq] using heq.symm

/-! ### 4. Conformal uniqueness on `H`: real affine factor between two full-ray charts -/

/-- Uniqueness of continuous argument lift on `QH` anchored to `0` at a real boundary point `r`. -/
theorem lift_eqOn_of_tendsto_zero {f : ℂ → ℂ} {α₁ α₂ : ℂ → ℝ} {r : ℝ}
    (hdiff : DifferentiableOn ℂ f QH) (hinj : InjOn f QH)
    (h1 : Lift QH f α₁) (h2 : Lift QH f α₂)
    (ht1 : Tendsto α₁ (𝓝[QH] (r : ℂ)) (𝓝 0)) (ht2 : Tendsto α₂ (𝓝[QH] (r : ℂ)) (𝓝 0)) :
    EqOn α₁ α₂ QH := by
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  have hmemZ : ∀ z ∈ QH, ∃ m : ℤ, α₁ z - α₂ z = (m : ℝ) * (2 * Real.pi) := fun z hz => by
    have hne : deriv f z ≠ 0 := QuantumZipper.CA.deriv_ne_zero_of_injOn N1_1.isOpen_H hdiff hinj hz
    have hnorm : (‖deriv f z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hne)
    have he1 : deriv f z = (‖deriv f z‖ : ℂ) * Complex.exp (Complex.I * (α₁ z : ℂ)) := by
      have := (h1.2 z hz).2; unfold cis at this; rwa [mul_comm (α₁ z : ℂ) Complex.I] at this
    have he2 : deriv f z = (‖deriv f z‖ : ℂ) * Complex.exp (Complex.I * (α₂ z : ℂ)) := by
      have := (h2.2 z hz).2; unfold cis at this; rwa [mul_comm (α₂ z : ℂ) Complex.I] at this
    have hexp : Complex.exp (Complex.I * ((α₁ z - α₂ z : ℝ) : ℂ)) = 1 := by
      have hdiv := mul_left_cancel₀ hnorm (he1.symm.trans he2)
      rw [Complex.ofReal_sub, mul_sub, Complex.exp_sub, hdiv, div_self (Complex.exp_ne_zero _)]
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.1 hexp
    refine ⟨m, ?_⟩
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have hEq : ((α₁ z - α₂ z : ℝ) : ℂ) = ((m : ℝ) * (2 * Real.pi) : ℝ) := by
      apply mul_left_cancel₀ hI
      calc Complex.I * ((α₁ z - α₂ z : ℝ) : ℂ) = (m : ℂ) * (2 * Real.pi * Complex.I) := hm
        _ = Complex.I * (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by push_cast; ring
    exact Complex.ofReal_injective hEq
  let g : ℂ → ℝ := fun z => (α₁ z - α₂ z) / (2 * Real.pi)
  have hg_cont : ContinuousOn g QH := (h1.1.sub h2.1).div_const _
  have hconst : ∀ z ∈ QH, g z = g Complex.I := by
    have hI : (Complex.I : ℂ) ∈ QH := by simp [QuantumZipper.H]
    obtain ⟨m₀, hm₀⟩ := hmemZ Complex.I hI
    have hgm0 : g Complex.I = (m₀ : ℝ) := by simp [g, hm₀, mul_div_cancel_right₀ _ hpi]
    have hclopen : IsOpen {z ∈ QH | g z = (m₀ : ℝ)} ∧ IsOpen {z ∈ QH | g z ≠ (m₀ : ℝ)} := by
      constructor
      · rw [show {z ∈ QH | g z = (m₀ : ℝ)} = QH ∩ g ⁻¹' Ioo ((m₀ : ℝ) - 1 / 2) ((m₀ : ℝ) + 1 / 2) by
          ext z; simp only [mem_setOf_eq, mem_inter_iff, mem_preimage, mem_Ioo, and_congr_right_iff]
          intro hz; obtain ⟨m, hm⟩ := hmemZ z hz
          have hgz : g z = (m : ℝ) := by simp [g, hm, mul_div_cancel_right₀ _ hpi]
          rw [hgz]; constructor
          · intro hm'; rw [hm']; constructor <;> linarith
          · rintro ⟨h1', h2'⟩; exact_mod_cast (by
              have : (m₀ : ℤ) - 1 < m := by exact_mod_cast (by linarith : ((m₀ : ℤ) - 1 : ℝ) < m)
              have : m < (m₀ : ℤ) + 1 := by exact_mod_cast (by linarith : (m : ℝ) < (m₀ : ℤ) + 1)
              omega : m = m₀)]
        exact hg_cont.isOpen_inter_preimage N1_1.isOpen_H isOpen_Ioo
      · exact hg_cont.isOpen_inter_preimage N1_1.isOpen_H isOpen_ne
    have hconn : IsPreconnected QH := (InteractingSLE.convex_H).isPreconnected
    by_contra hnot; push_neg at hnot
    obtain ⟨z₁, hz₁, hne₁⟩ := hnot
    have hcov : QH ⊆ {z ∈ QH | g z = (m₀ : ℝ)} ∪ {z ∈ QH | g z ≠ (m₀ : ℝ)} := fun z hz => by
      by_cases h : g z = (m₀ : ℝ) <;> simp [hz, h]
    have hneA : (QH ∩ {z ∈ QH | g z = (m₀ : ℝ)}).Nonempty := ⟨Complex.I, hI, hI, hgm0⟩
    have hneB : (QH ∩ {z ∈ QH | g z ≠ (m₀ : ℝ)}).Nonempty := ⟨z₁, hz₁, hz₁, hgm0 ▸ hne₁⟩
    obtain ⟨w, _, hw1, hw2⟩ := hconn _ _ hclopen.1 hclopen.2 hcov hneA hneB
    exact hw2.2 hw1.2
  have hlim0 : Tendsto g (𝓝[QH] (r : ℂ)) (𝓝 0) := by
    simpa [g] using (ht1.sub ht2).div_const (2 * Real.pi)
  have hlimC : Tendsto g (𝓝[QH] (r : ℂ)) (𝓝 (g Complex.I)) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun z hz => (hconst z hz).symm)
  haveI : NeBot (𝓝[QH] (r : ℂ)) := N4_5X.nhdsWithin_QH_neBot r
  have hgI0 : g Complex.I = 0 := tendsto_nhds_unique hlimC hlim0
  intro z hz
  have hgz0 : g z = 0 := (hconst z hz).trans hgI0
  have hsub0 : α₁ z - α₂ z = 0 := (div_eq_zero_iff.1 hgz0).resolve_right hpi
  linarith

/-- Conformal factorization between two continuous maps `f, g : closure half → Sph` sending `QH`
conformally onto the same open domain `D ⊆ QH`, with `f pole = g pole = pole` and `f` finite on
`{pt z | 0 ≤ z.im}`: `localCoord g = localCoord f ∘ (z ↦ a * z + b)` on `QH` with `a > 0, b ∈ ℝ`. -/
theorem conformal_factor_of_same_dom {f g : SphereMap} {D : Set ℂ} (hD : IsOpen D) (hD_sub : D ⊆ QH)
    (hf_cont : ContinuousOn f (closure half)) (hf_fin : ∀ z : ℂ, 0 ≤ z.im → f (pt z) ≠ pole)
    (hf_diff : DifferentiableOn ℂ (localCoord f) QH) (hf_inj : InjOn (localCoord f) QH)
    (hf_dom : localCoord f '' QH = D)
    (hg_cont : ContinuousOn g (closure half)) (hg_pole : g pole = pole)
    (hg_diff : DifferentiableOn ℂ (localCoord g) QH) (hg_inj : InjOn (localCoord g) QH)
    (hg_dom : localCoord g '' QH = D) :
    ∃ a b : ℝ, 0 < a ∧ ∀ z ∈ QH, localCoord g z = localCoord f ((a : ℂ) * z + (b : ℂ)) := by
  have hf_bij : SupercriticalConformalCovariance.IsConformalBijection (localCoord f) QH D :=
    ⟨hf_diff, fun z hz => hf_dom ▸ mem_image_of_mem _ hz, hf_inj, hf_dom.superset⟩
  have hf_inv_bij : SupercriticalConformalCovariance.IsConformalBijection (Function.invFunOn (localCoord f) QH) D QH :=
    InteractingSLE.isConformalBijection_invFunOn N1_1.isOpen_H hf_bij
  let θ : ℂ → ℂ := Function.invFunOn (localCoord f) QH ∘ localCoord g
  have hθ_maps : MapsTo θ QH QH := fun z hz => hf_inv_bij.2.mapsTo (hg_dom ▸ mem_image_of_mem _ hz)
  have hθ_diff : DifferentiableOn ℂ θ QH :=
    hf_inv_bij.1.comp hg_diff (fun z hz => hg_dom ▸ mem_image_of_mem _ hz)
  have hθ_inj : InjOn θ QH :=
    hf_inv_bij.2.injOn.comp hg_inj (fun z hz => hg_dom ▸ mem_image_of_mem _ hz)
  have hθ_surj : SurjOn θ QH QH := fun w hw => by
    obtain ⟨z, hz, hzg⟩ := (hg_dom.symm ▸ (hf_dom ▸ mem_image_of_mem (localCoord f) hw) : localCoord f w ∈ localCoord g '' QH)
    exact ⟨z, hz, by change Function.invFunOn (localCoord f) QH (localCoord g z) = w; rw [hzg]; exact hf_inj.leftInvOn_invFunOn hw⟩
  have hθ_eq : ∀ z ∈ QH, localCoord f (θ z) = localCoord g z := fun z hz =>
    hf_bij.2.surjOn.rightInvOn_invFunOn (hg_dom ▸ mem_image_of_mem _ hz)
  have hf_pt : ∀ z ∈ QH, f (pt z) = pt (localCoord f z) := fun z hz =>
    (N17_2Chart.pt_value (hf_fin z (le_of_lt hz))).symm
  have hg_pt : ∀ z ∈ QH, g (pt z) = pt (localCoord g z) := fun z hz => by
    have hne : g (pt z) ≠ pole := fun hp => by
      have h1 : localCoord g z = 0 := by simp [localCoord, hp, value, pole]
      have hmem : localCoord g z ∈ QH := hD_sub (hg_dom ▸ mem_image_of_mem _ hz)
      rw [h1] at hmem; exact lt_irrefl 0 (show (0 : ℝ) < (0 : ℂ).im from hmem)
    exact (N17_2Chart.pt_value hne).symm
  have hinf : Tendsto θ (Bornology.cobounded ℂ ⊓ 𝓟 QH) (Bornology.cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded, Filter.tendsto_atTop]
    intro R
    let K : Set ℂ := Metric.closedBall (0 : ℂ) (max R 0) ∩ {z : ℂ | 0 ≤ z.im}
    have hKc : IsCompact K := (isCompact_closedBall (0 : ℂ) (max R 0)).inter_right
      (isClosed_le continuous_const Complex.continuous_im)
    have hK_cl : pt '' K ⊆ closure half := by
      rintro _ ⟨z, ⟨_, hzim⟩, rfl⟩; exact N1_1.pt_mem_cl hzim
    have hfK_comp : IsCompact (f '' (pt '' K)) :=
      (hKc.image OnePoint.continuous_coe).image_of_continuousOn (hf_cont.mono hK_cl)
    have hpole_not : pole ∉ f '' (pt '' K) := by
      rintro ⟨_, ⟨z, ⟨_, hzim⟩, rfl⟩, hfp⟩; exact hf_fin z hzim hfp
    have hU_nhds : (f '' (pt '' K))ᶜ ∈ 𝓝 (g pole) := by
      rw [hg_pole]; exact hfK_comp.isClosed.isOpen_compl.mem_nhds hpole_not
    have hg_pre := (hg_cont pole N1_1.pole_mem_closure_half).tendsto hU_nhds
    obtain ⟨V, hVo, hpV, hVsub⟩ := mem_nhdsWithin.1 hg_pre
    have hKcV : IsCompact (pt ⁻¹' V)ᶜ := ((OnePoint.isOpen_iff_of_mem hpV).1 hVo).2
    obtain ⟨R', hR'⟩ := hKcV.isBounded.subset_closedBall (0 : ℂ)
    rw [Filter.eventually_inf_principal]
    have hcb : (Metric.closedBall (0 : ℂ) (max R' 0))ᶜ ∈ Bornology.cobounded ℂ := by
      rw [Metric.cobounded_eq_cocompact]; exact (isCompact_closedBall (0 : ℂ) (max R' 0)).compl_mem_cocompact
    filter_upwards [hcb] with z hz hzH
    have hzV : pt z ∈ V := by
      by_contra hnot
      exact hz (Metric.closedBall_subset_closedBall (le_max_left R' 0) (hR' hnot))
    have hg_not : g (pt z) ∉ f '' (pt '' K) := hVsub ⟨hzV, N1_1.pt_mem_cl (le_of_lt hzH)⟩
    have hf_eq_g : f (pt (θ z)) = g (pt z) := by rw [hf_pt _ (hθ_maps hzH), hθ_eq z hzH, hg_pt z hzH]
    have hθ_notK : θ z ∉ K := fun hmem => hg_not (hf_eq_g ▸ ⟨pt (θ z), ⟨θ z, hmem, rfl⟩, rfl⟩)
    by_contra hlt; push_neg at hlt
    exact hθ_notK ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact hlt.le.trans (le_max_left R 0),
      show (0 : ℝ) ≤ (θ z).im from le_of_lt (hθ_maps hzH)⟩
  obtain ⟨a, b, ha, hab⟩ := N1_1.affine_of_aut_H ⟨hθ_diff, hθ_maps, hθ_inj, hθ_surj⟩ hinf
  exact ⟨a, b, ha, fun z hz => by rw [← hθ_eq z hz, hab z hz]⟩

/-! ### 5. Completion of a pass: `p.good`, `p.remaining`, and `p.noise` boundary identification -/

/-- Compactness + injectivity transfer: on a simple chord `c` with full-ray pocket `q`,
`q.chart (realPt (s.sign * r))` having a neighborhood in `s.physicalRay` along `s.ray` implies
`c.run` lies in `s.physicalRay` on a neighborhood of `t` (where `c.run t = q.chart (realPt (s.sign * r))`). -/
theorem eventually_run_mem_of_original {s : Side} {c : Curve} {q : Pocket}
    (hq : q.ofChord c) (hsimp : c.Simple) (hbank : bank q.chart s = c.openTrace)
    {r t : ℝ} (hsr : s.sign * r ∈ s.ray) (ht : t ∈ Ioo (0 : ℝ) 1)
    (htr : c.run t = q.chart (realPt (s.sign * r)))
    (horig : ∀ᶠ a in 𝓝 r, q.chart (realPt (s.sign * a)) ∈ s.physicalRay) :
    ∀ᶠ t' in 𝓝 t, c.run t' ∈ s.physicalRay := by
  have hrpos : 0 < r := by
    have : 0 < s.sign * (s.sign * r) := hsr
    rwa [← mul_assoc, Side.sign_sq, one_mul] at this
  obtain ⟨δ, hδ, hδ_ray⟩ := Metric.eventually_nhds_iff.1 horig
  let δ' := min δ r
  have hδ' : 0 < δ' := lt_min hδ hrpos
  let S_cl : Set Sph := closure half \ (pt '' Metric.ball ((s.sign * r : ℝ) : ℂ) δ')
  have hS_comp : IsCompact S_cl :=
    (isClosed_closure.sdiff (OnePoint.isOpenMap_coe _ Metric.isOpen_ball)).isCompact
  have hImg_cl : IsClosed (q.chart '' S_cl) :=
    (hS_comp.image_of_continuousOn (hq.2.2.2.2.1.1.1.2.mono diff_subset)).isClosed
  have hnot_mem : c.run t ∉ q.chart '' S_cl := by
    rintro ⟨y, hyS, hy_eq⟩
    have heq := hq.2.2.2.2.1.2 hyS.1 (N4_5J.realPt_mem_closure (s.sign * r)) (hy_eq.trans htr)
    rw [heq] at hyS
    exact hyS.2 ⟨((s.sign * r : ℝ) : ℂ), Metric.mem_ball_self hδ', rfl⟩
  have hV_open : IsOpen ((q.chart '' S_cl)ᶜ) := hImg_cl.isOpen_compl
  have hpre : c.run ⁻¹' (q.chart '' S_cl)ᶜ ∈ 𝓝 t :=
    (N17_2Window.continuous_run c).continuousAt.preimage_mem_nhds (hV_open.mem_nhds hnot_mem)
  filter_upwards [hpre, isOpen_Ioo.mem_nhds ht] with t' ht'V ht'I
  have hmem_bank : c.run t' ∈ bank q.chart s := hbank.symm ▸ ⟨t', ht'I, rfl⟩
  obtain ⟨y, hy_ray, hy_eq⟩ := hmem_bank
  obtain ⟨x, hx_ray, rfl⟩ := hy_ray
  have hx_in_ball : realPt x ∈ pt '' Metric.ball ((s.sign * r : ℝ) : ℂ) δ' := by
    by_contra hnot
    exact ht'V ⟨realPt x, ⟨N4_5J.realPt_mem_closure x, hnot⟩, hy_eq⟩
  obtain ⟨w, hw_ball, hwx⟩ := hx_in_ball
  have hwx' : w = (x : ℂ) := OnePoint.coe_injective hwx
  rw [hwx', Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hw_ball
  set a := s.sign * x
  have hxa : s.sign * a = x := by simp only [a, ← mul_assoc, Side.sign_sq, one_mul]
  have hdist : dist a r < δ := by
    rw [Real.dist_eq]
    have h1 : |s.sign * (a - r)| = |a - r| := by rw [abs_mul, Side.abs_sign, one_mul]
    rw [← h1, mul_sub, hxa]
    exact hw_ball.trans_le (min_le_left _ _)
  rw [← hy_eq, ← hxa]
  exact hδ_ray hdist

/-- Synthetic terminal pass data `(k, side, data, field, arc)` decoupling the retained-pocket
geometry and remaining wall from the step history, so `terminal_active_affine_of_cursor` applies
uniformly across every fiber sample `aN` in `slice_terminal_noise`. -/
structure TermArc where
  k : ℝ
  side : Side
  data : Wall
  field : HField
  arc : Curve

namespace TermArc

def retained (p : TermArc) := incident p.arc p.side.opp.sign

def original (p : TermArc) (r : ℝ) : Prop :=
  ∀ᶠ a in 𝓝 r, p.retained.chart (realPt (p.side.sign * a)) ∈ p.side.physicalRay

def exposed (p : TermArc) (r : ℝ) : ℝ :=
  if p.original r then p.data.val |p.retained.atReal (p.side.sign * r)| else 0

def describes (p : TermArc) (u : Wall) : Prop :=
  u.valid ∧ (∀ i, u.diff i ≠ 0) ∧
  (∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), u.val r = p.exposed r)

def remaining (p : TermArc) : Wall := Classical.epsilon p.describes

def noise (p : TermArc) := p.retained.inPocket p.k p.field

def good (p : TermArc) : Prop :=
  True ∧ halfChord p.arc ∧ p.arc.Simple ∧ Disjoint p.arc.trace p.side.opp.physicalRay ∧
  p.retained.ofChord p.arc ∧ p.retained.base = p.side.opp.physicalRay ∧
  p.describes p.remaining ∧ ∀ x, 0 ≤ x → p.remaining.val x ≤ 0

end TermArc

def _root_.IGBlueprint.Pass.toTermArc (p : Pass) : TermArc :=
  ⟨p.k, p.side, p.data, p.field, p.arc⟩

/-- Pulling back `PieceSpec.finite_pieces` through the monotone boundary homeomorphism
`r ↦ c.firstTime {q.chart (realPt (s.sign * r))}` shows `p.exposed` is piecewise constant on
`(0, ∞)` with finitely many breakpoints! -/
theorem exposed_piecewise_const_of_pieces_termArc {p : TermArc}
    (hq : p.retained.ofChord p.arc) (hsimp : p.arc.Simple)
    (hbank : bank p.retained.chart p.side = p.arc.openTrace)
    (h0 : p.retained.chart (pt 0) = p.arc.run 0)
    (h1 : p.retained.chart pole = p.arc.run 1)
    (hfin : ∃ (m : ℕ) (τ : Fin (m + 1) → ℝ),
      StrictMono τ ∧ τ 0 = 0 ∧ τ (Fin.last m) = 1 ∧
      ∀ i : Fin m,
        ((∀ t ∈ Ioo (τ i.castSucc) (τ i.succ), ¬ ∀ᶠ r in 𝓝 t, p.arc.run r ∈ p.side.physicalRay) ∨
         (∀ t ∈ Ioo (τ i.castSucc) (τ i.succ), p.arc.run t ∈ p.side.physicalRay ∧
           ∃ v ≤ 0, ∀ t' ∈ Ioo (τ i.castSucc) (τ i.succ), p.data.val |(value (p.arc.run t')).re| = v))) :
    ∃ (n : ℕ) (b : Fin n → ℝ) (v : Fin (n + 1) → ℝ),
      StrictMono b ∧ (∀ i, 0 < b i) ∧
      (∀ r ∈ Ioo (0 : ℝ) (if h : 0 < n then b ⟨0, h⟩ else r + 1), p.exposed r = v 0) ∧
      (∀ i : Fin n, ∀ r : ℝ, b i < r → (∀ j : Fin n, i < j → r < b j) → p.exposed r = v i.succ) := by
  obtain ⟨m, τ, hτm, hτ0, hτ1, hpieces⟩ := hfin
  -- Define `θ : ℝ → ℝ` on `(0, ∞)` as `θ r := p.arc.firstTime {p.retained.chart (realPt (p.side.sign * r))}`!
  let θ : ℝ → ℝ := fun r => p.arc.firstTime {p.retained.chart (realPt (p.side.sign * r))}
  -- `θ` is continuous, strictly increasing, and maps `(0, ∞)` bijectively onto `(0, 1)`!
  have hθ_mem : ∀ r > 0, θ r ∈ Ioo (0 : ℝ) 1 ∧ p.arc.run (θ r) = p.retained.chart (realPt (p.side.sign * r)) := by
    intro r hr
    have hsr : p.side.sign * r ∈ p.side.ray := by
      show 0 < p.side.sign * (p.side.sign * r); rw [← mul_assoc, Side.sign_sq, one_mul]; exact hr
    have hmem : p.retained.chart (realPt (p.side.sign * r)) ∈ p.arc.openTrace :=
      hbank ▸ ⟨realPt (p.side.sign * r), ⟨p.side.sign * r, hsr, rfl⟩, rfl⟩
    obtain ⟨t, ht, htr⟩ := hmem
    have hft : θ r = t := by
      obtain ⟨hu, he⟩ := N17_2Step.firstTime_spec (show p.retained.chart (realPt (p.side.sign * r)) ∈ p.arc.trace from
        ⟨t, ⟨ht.1.le, ht.2.le⟩, htr⟩)
      exact hsimp hu ⟨ht.1.le, ht.2.le⟩ (he.trans htr.symm)
    exact ⟨hft ▸ ht, hft ▸ htr⟩
  have hθ_bij : BijOn θ (Ioi (0 : ℝ)) (Ioo (0 : ℝ) 1) := by
    refine ⟨fun r hr => (hθ_mem r hr).1, ?_, ?_⟩
    · intro r₁ hr₁ r₂ hr₂ heq
      have h1' := (hθ_mem r₁ hr₁).2
      have h2' := (hθ_mem r₂ hr₂).2
      rw [heq] at h1'
      have hinj := hq.2.2.2.2.1.2 (N4_5J.realPt_mem_closure _) (N4_5J.realPt_mem_closure _) (h1'.symm.trans h2')
      have hreal := Complex.ofReal_injective (OnePoint.coe_injective hinj)
      have hmul := congrArg (fun x => p.side.sign * x) hreal
      simpa only [← mul_assoc, Side.sign_sq, one_mul] using hmul
    · intro t ht
      have hmem : p.arc.run t ∈ bank p.retained.chart p.side := hbank.symm ▸ ⟨t, ht, rfl⟩
      obtain ⟨_, ⟨x, hxray, rfl⟩, hxt⟩ := hmem
      set r := p.side.sign * x
      have hrpos : 0 < r := hxray
      have hxr : p.side.sign * r = x := by simp only [r, ← mul_assoc, Side.sign_sq, one_mul]
      refine ⟨r, hrpos, ?_⟩
      have htr := (hθ_mem r hrpos).2
      rw [hxr] at htr
      exact hsimp ⟨(hθ_mem r hrpos).1.1.le, (hθ_mem r hrpos).1.2.le⟩ ⟨ht.1.le, ht.2.le⟩ (htr.trans hxt)
  -- `θ` is continuous on `Ioi 0` (since `p.arc.run` is a homeomorphism `Icc 0 1 ≃ₜ p.arc.trace`!),
  -- hence strictly monotone on `Ioi 0`; since `θ(r) → 0` as `r ↓ 0`, `θ` is STRICTLY INCREASING on `Ioi 0`!
  have hθ_cont : ContinuousOn θ (Ioi (0 : ℝ)) := by
    -- `p.arc.run` is a continuous bijection from compact `Icc 0 1` to Hausdorff `p.arc.trace`, so its inverse is continuous!
    intro r hr
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    let K_out : Set ℝ := Icc (0 : ℝ) 1 \ Metric.ball (θ r) ε
    have hK_comp : IsCompact K_out := isCompact_Icc.diff Metric.isOpen_ball
    have hImg_cl : IsClosed (p.arc.run '' K_out) :=
      (hK_comp.image_of_continuousOn (N17_2Window.continuous_run p.arc).continuousOn).isClosed
    have hnot : p.retained.chart (realPt (p.side.sign * r)) ∉ p.arc.run '' K_out := by
      rintro ⟨u, huK, hur⟩
      have heq := hsimp huK.1 ⟨(hθ_mem r hr).1.1.le, (hθ_mem r hr).1.2.le⟩ (hur.trans (hθ_mem r hr).2.symm)
      rw [heq] at huK; exact huK.2 (Metric.mem_ball_self hε)
    have hchart_cont : ContinuousOn (fun a : ℝ => p.retained.chart (realPt (p.side.sign * a))) (Ioi (0 : ℝ)) :=
      hq.2.2.2.2.1.1.1.2.comp (N7_3Pocket.continuous_realPt.comp (continuous_const.mul continuous_id)).continuousOn
        fun a _ => N4_5J.realPt_mem_closure _
    have hpre := (hchart_cont r hr).preimage_mem_nhdsWithin (hImg_cl.isOpen_compl.mem_nhds hnot)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 hpre
    refine ⟨δ, hδ, fun a ha0 had => ?_⟩
    have hnot_in := hball ⟨had, ha0⟩
    by_contra hge
    exact hnot_in ⟨θ a, ⟨⟨(hθ_mem a ha0).1.1.le, (hθ_mem a ha0).1.2.le⟩, hge⟩, (hθ_mem a ha0).2⟩
  have hθ_mono : StrictMonoOn θ (Ioi (0 : ℝ)) := by
    -- Continuous injective on convex `Ioi 0` is strictly monotone; since `θ(r) → 0` as `r ↓ 0` (from `h0`), it is strictly increasing!
    have hinc_or_dec : StrictMonoOn θ (Ioi (0 : ℝ)) ∨ StrictAntiOn θ (Ioi (0 : ℝ)) := by
      have hloc : ∀ b : ℝ, 0 < b → StrictMonoOn θ (Ioo 0 b) ∨ StrictAntiOn θ (Ioo 0 b) := fun b hb =>
        (hθ_cont.mono Ioo_subset_Ioi_self).strictMonoOn_of_injOn_Ioo hb (hθ_bij.injOn.mono Ioo_subset_Ioi_self)
      rcases hloc 2 (by norm_num) with hinc2 | hdec2
      · left; intro x hx y hy hxy
        rcases hloc (max y 2 + 1) (by positivity) with hinc' | hdec'
        · exact hinc' ⟨hx, by linarith [le_max_left y 2]⟩ ⟨hy, by linarith [le_max_left y 2]⟩ hxy
        · exfalso
          have h1 := hinc2 (show (1 / 2 : ℝ) ∈ Ioo 0 2 by norm_num) (show (1 : ℝ) ∈ Ioo 0 2 by norm_num) (by norm_num)
          have h2 := hdec' (show (1 / 2 : ℝ) ∈ Ioo 0 (max y 2 + 1) by constructor <;> linarith [le_max_right y 2])
            (show (1 : ℝ) ∈ Ioo 0 (max y 2 + 1) by constructor <;> linarith [le_max_right y 2]) (by norm_num)
          linarith
      · right; intro x hx y hy hxy
        rcases hloc (max y 2 + 1) (by positivity) with hinc' | hdec'
        · exfalso
          have h1 := hdec2 (show (1 / 2 : ℝ) ∈ Ioo 0 2 by norm_num) (show (1 : ℝ) ∈ Ioo 0 2 by norm_num) (by norm_num)
          have h2 := hinc' (show (1 / 2 : ℝ) ∈ Ioo 0 (max y 2 + 1) by constructor <;> linarith [le_max_right y 2])
            (show (1 : ℝ) ∈ Ioo 0 (max y 2 + 1) by constructor <;> linarith [le_max_right y 2]) (by norm_num)
          linarith
        · exact hdec' ⟨hx, by linarith [le_max_left y 2]⟩ ⟨hy, by linarith [le_max_left y 2]⟩ hxy
    rcases hinc_or_dec with hinc | hdec
    · exact hinc
    · exfalso
      -- If `θ` were strictly decreasing, `θ(r) → 1` as `r ↓ 0`, contradicting `p.retained.chart (pt 0) = p.arc.run 0`!
      have hlim_chart : Tendsto (fun n : ℕ => p.retained.chart (realPt (p.side.sign / ((n : ℝ) + 1)))) atTop (𝓝 (p.arc.run 0)) := by
        rw [← h0]
        have h1 : Tendsto (fun n : ℕ => realPt (p.side.sign / ((n : ℝ) + 1))) atTop (𝓝[closure half] (pt 0)) := by
          refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => N4_5J.realPt_mem_closure _⟩
          have ht : Tendsto (fun n : ℕ => p.side.sign / ((n : ℝ) + 1)) atTop (𝓝 0) :=
            (tendsto_const_div_atTop_nhds_zero_nat p.side.sign).comp (tendsto_add_atTop_nat 1) |>.congr fun n => by simp
          simpa [realPt, pt, Function.comp_def, Complex.ofReal_div] using (N7_3Pocket.continuous_realPt.tendsto 0).comp ht
        exact (hq.2.2.2.2.1.1.1.2 (pt 0) (N4_5J.realPt_mem_closure 0)).tendsto.comp h1
      -- On the other hand, `θ (1 / (n + 1)) ≥ θ 1 > 0` for all `n`!
      have hge1 : ∀ n : ℕ, θ 1 ≤ θ (((n : ℝ) + 1)⁻¹) := fun n => by
        rcases eq_or_lt_of_le (show ((n : ℝ) + 1)⁻¹ ≤ 1 by exact inv_le_one_of_one_le₀ (by linarith)) with heq | hlt
        · rw [heq]
        · exact (hdec (show (0 : ℝ) < ((n : ℝ) + 1)⁻¹ by positivity) (show (0 : ℝ) < 1 by norm_num) hlt).le
      have hcl : p.arc.run 0 ∈ p.arc.run '' Icc (θ 1) 1 := by
        have hc_img : IsClosed (p.arc.run '' Icc (θ 1) 1) :=
          (isCompact_Icc.image_of_continuousOn (N17_2Window.continuous_run p.arc).continuousOn).isClosed
        refine hc_img.mem_of_tendsto hlim_chart (Eventually.of_forall fun n => ?_)
        have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := inv_pos.2 (by positivity)
        have hrew : p.side.sign / ((n : ℝ) + 1) = p.side.sign * ((n : ℝ) + 1)⁻¹ := div_eq_mul_inv _ _
        rw [hrew, ← (hθ_mem _ hpos).2]
        exact ⟨θ (((n : ℝ) + 1)⁻¹), ⟨hge1 n, (hθ_mem _ hpos).1.2.le⟩, rfl⟩
      obtain ⟨u, hu, hu0⟩ := hcl
      have heq := hsimp ⟨le_rfl, zero_le_one⟩ ⟨(hθ_mem 1 one_pos).1.1.le.trans hu.1, hu.2⟩ hu0.symm
      linarith [(hθ_mem 1 one_pos).1.1, hu.1]
  -- Now pull back the `m - 1` interior breakpoints `τ 1, ..., τ (m - 1) ∈ Ioo 0 1`!
  cases hm : m with
  | zero =>
    exfalso; have h0l : (0 : Fin (m + 1)) = Fin.last m := by ext; simp [hm]
    have := hτ0.symm.trans (h0l ▸ hτ1); norm_num at this
  | succ n =>
    subst hm
    have hex_b : ∀ i : Fin n, ∃ r : ℝ, 0 < r ∧ θ r = τ ⟨i.1 + 1, by omega⟩ := fun i => by
      have hmem : τ ⟨i.1 + 1, by omega⟩ ∈ Ioo (0 : ℝ) 1 :=
        ⟨hτ0 ▸ hτm (show (0 : Fin (n + 2)) < ⟨i.1 + 1, by omega⟩ from Nat.succ_pos _),
         hτ1 ▸ hτm (show (⟨i.1 + 1, by omega⟩ : Fin (n + 2)) < Fin.last (n + 1) from by show i.1 + 1 < n + 1; omega)⟩
      obtain ⟨r, hr, hθr⟩ := hθ_bij.surjOn hmem
      exact ⟨r, hr, hθr⟩
    choose b hbpos hbθ using hex_b
    have hbm : StrictMono b := fun i j hij => by
      by_contra hle; push_neg at hle
      rcases eq_or_lt_of_le hle with heq | hlt
      · have h1 := (hbθ i).symm.trans (heq ▸ hbθ j)
        exact (hτm (show (⟨i.1 + 1, by omega⟩ : Fin (n + 2)) < ⟨j.1 + 1, by omega⟩ from Nat.succ_lt_succ hij)).ne h1
      · have h1 := hθ_mono (hbpos j) (hbpos i) hlt
        rw [hbθ j, hbθ i] at h1
        exact not_lt.2 h1.le (hτm (show (⟨i.1 + 1, by omega⟩ : Fin (n + 2)) < ⟨j.1 + 1, by omega⟩ from Nat.succ_lt_succ hij))
    -- Pick the constant value `v i` on each piece `i : Fin (n + 1)` (`0` on active pieces, `v_conn` on connector pieces)!
    let v : Fin (n + 1) → ℝ := fun i =>
      if h : ∀ t ∈ Ioo (τ i.castSucc) (τ i.succ), ¬ ∀ᶠ r in 𝓝 t, p.arc.run r ∈ p.side.physicalRay then 0
      else ((hpieces i).resolve_left h ((τ i.castSucc + τ i.succ) / 2)
        ⟨by linarith [hτm (show i.castSucc < i.succ from Nat.lt_succ_self i.1)],
         by linarith [hτm (show i.castSucc < i.succ from Nat.lt_succ_self i.1)]⟩).2.choose
    have hpiece_val : ∀ (i : Fin (n + 1)) (r : ℝ), 0 < r →
        θ r ∈ Ioo (τ i.castSucc) (τ i.succ) → p.exposed r = v i := by
      intro i r hr hθI
      dsimp only [v]
      split_ifs with hact
      · unfold TermArc.exposed
        have hnot_orig : ¬ p.original r := fun horig => by
          have hsr : p.side.sign * r ∈ p.side.ray := by
            show 0 < p.side.sign * (p.side.sign * r); rw [← mul_assoc, Side.sign_sq, one_mul]; exact hr
          have hnbhd := eventually_run_mem_of_original hq hsimp hbank hsr (hθ_mem r hr).1 (hθ_mem r hr).2 horig
          exact hact (θ r) hθI hnbhd
        rw [if_neg hnot_orig]
      · have hconn := (hpieces i).resolve_left hact
        have horig : p.original r := by
          -- On the open interval `θ⁻¹ (Ioo (τ i.castSucc) (τ i.succ))` around `r`, `p.retained.chart (realPt (s.sign * a)) = p.arc.run (θ a) ∈ s.physicalRay`!
          have hpre := (hθ_cont r hr).preimage_mem_nhdsWithin (isOpen_Ioo.mem_nhds hθI)
          rw [nhdsWithin_eq_nhds.2 (isOpen_Ioi.mem_nhds hr)] at hpre
          filter_upwards [hpre, isOpen_Ioi.mem_nhds hr] with a haI ha0
          rw [← (hθ_mem a ha0).2]
          exact (hconn (θ a) haI).1
        unfold TermArc.exposed; rw [if_pos horig]
        have hval_spec := (hconn ((τ i.castSucc + τ i.succ) / 2)
          ⟨by linarith [hτm (show i.castSucc < i.succ from Nat.lt_succ_self i.1)],
           by linarith [hτm (show i.castSucc < i.succ from Nat.lt_succ_self i.1)]⟩).2.choose_spec
        have heq := hval_spec.2 (θ r) hθI
        rwa [(hθ_mem r hr).2] at heq
    refine ⟨n, b, v, hbm, hbpos, ?_, ?_⟩
    · intro r hr
      refine hpiece_val 0 r hr.1 ⟨?_, ?_⟩
      · rw [show τ (0 : Fin (n + 1)).castSucc = 0 from hτ0]; exact (hθ_mem r hr.1).1.1
      · split_ifs at hr with hn
        · have h := (hbθ ⟨0, hn⟩).symm
          have hfin : (0 : Fin (n + 1)).succ = ⟨(⟨0, hn⟩ : Fin n).1 + 1, by omega⟩ := rfl
          rw [hfin, h]; exact hθ_mono hr.1 (hbpos ⟨0, hn⟩) hr.2
        · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
          have hlast : (0 : Fin (n + 1)).succ = Fin.last (n + 1) := by ext; simp [hn0]
          have hsucc : τ (0 : Fin (n + 1)).succ = 1 := by rw [hlast, hτ1]
          change θ r < τ (0 : Fin (n + 1)).succ
          rw [hsucc]; exact (hθ_mem r hr.1).1.2
    · intro i r hbir hgt
      have hrpos : 0 < r := (hbpos i).trans hbir
      refine hpiece_val i.succ r hrpos ⟨?_, ?_⟩
      · rw [show τ i.succ.castSucc = θ (b i) from (hbθ i).symm]
        exact hθ_mono (hbpos i) hrpos hbir
      · by_cases hnext : i.1 + 1 < n
        · rw [show τ i.succ.succ = θ (b ⟨i.1 + 1, hnext⟩) from (hbθ ⟨i.1 + 1, hnext⟩).symm]
          exact hθ_mono hrpos (hbpos ⟨i.1 + 1, hnext⟩) (hgt ⟨i.1 + 1, hnext⟩ (Nat.lt_succ_self i.1))
        · have hlast : i.succ.succ = Fin.last (n + 1) := by ext; simp; omega
          rw [hlast, hτ1]; exact (hθ_mem r hrpos).1.2

/-- The `Pass` form of `exposed_piecewise_const_of_pieces_termArc`. -/
theorem exposed_piecewise_const_of_pieces {p : Pass}
    (hq : p.retained.ofChord p.arc) (hsimp : p.arc.Simple)
    (hbank : bank p.retained.chart p.side = p.arc.openTrace)
    (h0 : p.retained.chart (pt 0) = p.arc.run 0)
    (h1 : p.retained.chart pole = p.arc.run 1)
    (hfin : ∃ (m : ℕ) (τ : Fin (m + 1) → ℝ),
      StrictMono τ ∧ τ 0 = 0 ∧ τ (Fin.last m) = 1 ∧
      ∀ i : Fin m,
        ((∀ t ∈ Ioo (τ i.castSucc) (τ i.succ), ¬ ∀ᶠ r in 𝓝 t, p.arc.run r ∈ p.side.physicalRay) ∨
         (∀ t ∈ Ioo (τ i.castSucc) (τ i.succ), p.arc.run t ∈ p.side.physicalRay ∧
           ∃ v ≤ 0, ∀ t' ∈ Ioo (τ i.castSucc) (τ i.succ), p.data.val |(value (p.arc.run t')).re| = v))) :
    ∃ (n : ℕ) (b : Fin n → ℝ) (v : Fin (n + 1) → ℝ),
      StrictMono b ∧ (∀ i, 0 < b i) ∧
      (∀ r ∈ Ioo (0 : ℝ) (if h : 0 < n then b ⟨0, h⟩ else r + 1), p.exposed r = v 0) ∧
      (∀ i : Fin n, ∀ r : ℝ, b i < r → (∀ j : Fin n, i < j → r < b j) → p.exposed r = v i.succ) :=
  exposed_piecewise_const_of_pieces_termArc (p := p.toTermArc) hq hsimp hbank h0 h1 hfin

/-- When a pass terminates with `CursorGeom` at `n = p.length`, `p.good` holds, and if `u ≥ 0` on
`[0, ∞)` then `p.remaining.val x = 0` for all `x ≥ 0`. -/
theorem pass_good_of_cursorGeom {k : ℝ} (hk : ordinary k) {p : Pass}
    (hpk : p.k = k) (hu : p.data.valid)
    (hterm : p.terminates)
    (hgeom : CursorGeom k p.side p.data p.field (p.cursor p.length)) :
    p.good ∧ ((∀ x : ℝ, 0 ≤ x → 0 ≤ p.data.val x) → ∀ x : ℝ, 0 ≤ x → p.remaining.val x = 0) := by
  have hdone : (p.cursor p.length).done = true := Nat.sInf_mem hterm
  have hpc := hgeom.piece
  have hfin : p.arc.finish = pole := by
    have h := hgeom.finish_eq; rwa [hdone, if_pos rfl] at h
  have hpc_simp : p.arc.Simple :=
    hpc.simple.resolve_left fun hconst => by
      have h0 : p.arc.finish = pt 0 := by change (p.cursor p.length).past.finish = pt 0; rw [hconst]; simp [Curve.finish, N7_3Base.curve_const_run]
      exact OnePoint.coe_ne_infty 0 (h0.symm.trans hfin)
  have hchord : halfChord p.arc := ⟨hpc.start_eq, hfin, hpc.in_cl⟩
  have hfp := N7_3ActiveStep.full_ray_pocket_ext hpc_simp hchord hpc.disj_opp
  -- `p.retained.chart` maps `s.ray` homeomorphically onto `p.arc.openTrace` (`hfp.2.1.2.2.2.2.2.2.2.1`)!
  -- Transfer `hpc.finite_pieces` through the homeomorphism `r ↦ p.arc.firstTime {p.retained.chart (realPt (s.sign * r))}`
  -- to see that `p.exposed` is piecewise constant on `(0, ∞)` with finitely many jumps and `≤ 0` everywhere!
  have hexp_nonpos : ∀ r : ℝ, 0 < r → p.exposed r ≤ 0 := fun r hr => by
    unfold Pass.exposed
    split_ifs with horig
    · -- `p.original r` means `p.retained.chart (realPt (s.sign * r))` has a real neighborhood in `p.arc.openTrace ∩ s.physicalRay`!
      have hsr : p.side.sign * r ∈ p.side.ray := by
        show 0 < p.side.sign * (p.side.sign * r); rw [← mul_assoc, Side.sign_sq, one_mul]; exact hr
      have hbank : bank p.retained.chart p.side = p.arc.openTrace := by
        have h1 := hfp.2.1.2.2.2.2.2.2.2.1
        have hside : (incident p.arc p.side.opp.sign).side = p.side.opp := hfp.2.2.1
        have h0 : (incident p.arc p.side.opp.sign).first = 0 := hfp.2.2.2.2.1
        have h1' : (incident p.arc p.side.opp.sign).last = 1 := hfp.2.2.2.2.2.1
        have hpart : p.arc.part 0 1 = p.arc := by
          unfold Curve.part
          simp only [sub_zero, one_mul, zero_add]
          exact N1_2.ofFun_run (N4_3Rep.hasRep p.arc)
        change bank (incident p.arc p.side.opp.sign).chart p.side = p.arc.openTrace
        have h1_rw := h1; rw [hside, Side.opp_opp] at h1_rw
        simpa only [Pocket.arc, h0, h1', hpart] using h1_rw
      have hmem_open : p.retained.chart (realPt (p.side.sign * r)) ∈ p.arc.openTrace :=
        hbank ▸ ⟨realPt (p.side.sign * r), ⟨p.side.sign * r, hsr, rfl⟩, rfl⟩
      obtain ⟨t, ht, htr⟩ := hmem_open
      -- Since `p.retained.chart` is a homeomorphism from `s.ray` onto `p.arc.openTrace`, `p.original r`
      -- implies `∀ᶠ t' in 𝓝 t, p.arc.run t' ∈ s.physicalRay`!
      have hnbhd : ∀ᶠ t' in 𝓝 t, p.arc.run t' ∈ p.side.physicalRay :=
        eventually_run_mem_of_original hfp.2.1 hpc_simp hbank hsr ht htr horig
      have hval := hpc.exposed_nonpos t ht hnbhd
      have hv_eq : p.data.val |(value (p.retained.chart (realPt (p.side.sign * r)))).re| ≤ 0 := by rw [← htr]; exact hval
      simpa only [Pocket.atReal] using hv_eq
    · exact le_rfl
  have hexp_zero_of_nonneg : (∀ x : ℝ, 0 ≤ x → 0 ≤ p.data.val x) → ∀ r : ℝ, 0 < r → p.exposed r = 0 :=
    fun hge r hr => le_antisymm (hexp_nonpos r hr) (by
      unfold Pass.exposed; split_ifs
      · exact hge _ (abs_nonneg _)
      · exact le_rfl)
  -- Build a valid `Wall` `w_rem` with `p.describes w_rem` via `exists_wall_of_piecewise_const`!
  have hdesc_ex : ∃ w_rem : Wall, p.describes w_rem ∧
      (∀ x : ℝ, 0 ≤ x → w_rem.val x ≤ 0) ∧
      ((∀ x : ℝ, 0 ≤ x → 0 ≤ p.data.val x) → ∀ x : ℝ, 0 ≤ x → w_rem.val x = 0) := by
    obtain ⟨m, b, v, hbm, hbpos, h0, hmid⟩ :=
      exposed_piecewise_const_of_pieces hfp.2.1 hpc_simp
        (by
          have h1 := hfp.2.1.2.2.2.2.2.2.2.1
          have hside : (incident p.arc p.side.opp.sign).side = p.side.opp := hfp.2.2.1
          have h0' : (incident p.arc p.side.opp.sign).first = 0 := hfp.2.2.2.2.1
          have h1' : (incident p.arc p.side.opp.sign).last = 1 := hfp.2.2.2.2.2.1
          have hpart : p.arc.part 0 1 = p.arc := by
            unfold Curve.part
            simp only [sub_zero, one_mul, zero_add]
            exact N1_2.ofFun_run (N4_3Rep.hasRep p.arc)
          change bank (incident p.arc p.side.opp.sign).chart p.side = p.arc.openTrace
          have h1_rw := h1; rw [hside, Side.opp_opp] at h1_rw
          simpa only [Pocket.arc, h0', h1', hpart] using h1_rw)
        (by
          have h0' : (incident p.arc p.side.opp.sign).first = 0 := hfp.2.2.2.2.1
          have := hfp.2.1.2.2.2.2.1.1.2.1; rwa [h0'] at this)
        (by
          have h1' : (incident p.arc p.side.opp.sign).last = 1 := hfp.2.2.2.2.2.1
          have := hfp.2.1.2.2.2.2.1.1.2.2; rwa [h1'] at this)
        hpc.finite_pieces
    obtain ⟨w_rem, hval, hdiff, hae, hle0, heq0⟩ := exists_wall_of_piecewise_const hbm hbpos h0 hmid
    exact ⟨w_rem, ⟨hval, hdiff, hae⟩, hle0 hexp_nonpos, fun hge => heq0 (hexp_zero_of_nonneg hge)⟩
  have hrem_desc : p.describes p.remaining :=
    Classical.epsilon_spec (let ⟨w, hw, _⟩ := hdesc_ex; ⟨w, hw⟩)
  -- Any two valid walls with equal `val` a.e. on `Ioi 0` have equal `val` EVERYWHERE on `[0, ∞)` (right-continuity)!
  have hwall_eq : ∀ u₁ u₂ : Wall, u₁.valid → u₂.valid →
      (∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), u₁.val r = u₂.val r) →
      ∀ x : ℝ, 0 ≤ x → u₁.val x = u₂.val x := fun u₁ u₂ hv₁ hv₂ hae x hx => by
    -- Right-continuous step functions equal a.e. on `(0, ∞)` are equal at every `x ≥ 0`!
    let S_bad : Set ℝ := Set.range u₁.pos ∪ Set.range u₂.pos
    have hSfin : S_bad.Finite := (Set.finite_range _).union (Set.finite_range _)
    have habove : (S_bad ∩ Ioi x).Finite := hSfin.subset inter_subset_left
    let x₁ : ℝ := if h : (S_bad ∩ Ioi x).Nonempty then sInf (S_bad ∩ Ioi x) else x + 1
    have hx₁_gt : x < x₁ := by
      dsimp only [x₁]; split_ifs with hne; exact (habove.isClosed.csInf_mem hne habove.bddBelow).2; linarith
    have hpos_meas : 0 < volume (Ioo x x₁) := by
      rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.2 (by linarith)
    have hsub : Ioo x x₁ ⊆ Ioi (0 : ℝ) := fun r hr => lt_of_le_of_lt hx hr.1
    have hex : ∃ r ∈ Ioo x x₁, u₁.val r = u₂.val r := by
      by_contra hnone; push_neg at hnone
      have h0 : volume (Ioo x x₁) = 0 := by
        have hle : volume (Ioo x x₁) ≤ (volume.restrict (Ioi (0 : ℝ))) {r | u₁.val r ≠ u₂.val r} := by
          rw [Measure.restrict_apply' measurableSet_Ioi]
          exact measure_mono fun r hr => ⟨hnone r hr, hsub hr⟩
        have hnull : (volume.restrict (Ioi (0 : ℝ))) {r | u₁.val r ≠ u₂.val r} = 0 := ae_iff.1 hae
        exact le_antisymm (hle.trans hnull.le) (bot_le)
      exact hpos_meas.ne' h0
    obtain ⟨r, hr, hreq⟩ := hex
    have hconst : ∀ u : Wall, Set.range u.pos ⊆ S_bad → u.val r = u.val x := fun u huS => by
      unfold Wall.val; congr 1; refine Finset.sum_congr rfl fun i _ => ?_
      have hno : ¬ (x < u.pos i ∧ u.pos i ≤ r) := by
        rintro ⟨h1, h2⟩
        have hm : u.pos i ∈ S_bad ∩ Ioi x := ⟨huS ⟨i, rfl⟩, h1⟩
        dsimp only [x₁] at hr
        split_ifs at hr with hne
        · linarith [csInf_le habove.bddBelow hm, hr.2]
        · exact hne ⟨u.pos i, hm⟩
      have hiff : u.pos i ≤ r ↔ u.pos i ≤ x :=
        ⟨fun hle => by by_contra hgt; exact hno ⟨not_le.1 hgt, hle⟩, fun hle => hle.trans hr.1.le⟩
      simp [hiff]
    rw [← hconst u₁ subset_union_left, ← hconst u₂ subset_union_right, hreq]
  obtain ⟨w_rem, hw_desc, hw_le0, hw_eq0⟩ := hdesc_ex
  have hae_eq : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), p.remaining.val r = w_rem.val r := by
    filter_upwards [hrem_desc.2.2, hw_desc.2.2] with r h1 h2; exact h1.trans h2.symm
  have hrem_eq := hwall_eq p.remaining w_rem hrem_desc.1 hw_desc.1 hae_eq
  refine ⟨⟨hterm, hchord, hpc_simp, hpc.disj_opp, hfp.2.1, hfp.2.2.2.1, hrem_desc,
      fun x hx => hrem_eq x hx ▸ hw_le0 x hx⟩,
    fun hge x hx => hrem_eq x hx ▸ hw_eq0 hge x hx⟩

/-! ### 6. Inductive preservation of `CursorGeom` across `Cursor.connect` and `Cursor.activeStep` -/

theorem heights_atNewRoot_eq {k : ℝ} (hk : ordinary k) (w : Word) (x z : ℝ)
    (hz0 : z ≠ 0) (hzB : z + x ∉ (w.breaks : Set ℝ)) :
    (w.atNewRoot k x).heights k z = w.heights k (z + x) := by
  have hseed := InteractingSLE.Exist.forceBoundaryData_flowLine_seed hk.1
    (isPiecewiseConstant_word_heights w k) x 0 hz0 hzB
  simp only [zero_mul, add_zero] at hseed
  have h1' : (w.atNewRoot k x).heights k z =
      forceBoundaryData k (flowLineRhoL k (w.heights k) w.breaks x 0)
        (flowLineRhoR k (w.heights k) w.breaks x 0)
        (flowLineXL (w.heights k) w.breaks x) (flowLineXR (w.heights k) w.breaks x) z := by
    conv_lhs => unfold Word.heights Word.atNewRoot Steps.word InteractingSLE.forceBoundaryData
    conv_rhs => unfold InteractingSLE.forceBoundaryData
    simp only [Word.xL, Word.xR, Word.ρL, Word.ρR, List.get_eq_getElem, List.getElem_ofFn, List.length_ofFn]
    split_ifs
    · congr 2
      refine Finset.sum_bij (fun i _ => (⟨i.1, by simpa using i.2⟩ : Fin _))
        (fun i hi => by simpa using hi) (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun b hb => ⟨⟨b.1, by simpa using b.2⟩, by simpa using hb, rfl⟩) (fun _ _ => rfl)
    · congr 2
      refine Finset.sum_bij (fun i _ => (⟨i.1, by simpa using i.2⟩ : Fin _))
        (fun i hi => by simpa using hi) (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun b hb => ⟨⟨b.1, by simpa using b.2⟩, by simpa using hb, rfl⟩) (fun _ _ => rfl)
  exact h1'.trans hseed

end IGBlueprint.Lib.N7_3Geometry
