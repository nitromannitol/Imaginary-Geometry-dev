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

/-!
# Node 7.3, Module 3: Pass geometry, exposed boundary wall, and retained-pocket affine factorization

Deterministic geometry of a completed pass `p = ⟨k, s, u, h⟩`:
1. `exists_wall_of_piecewise_const`: any piecewise-constant function `f : ℝ → ℝ` on `(0, ∞)` with
   finitely many breakpoints is equal a.e. on `Ioi 0` to `v.val` for a valid `v : Wall` with
   all jumps nonzero (`∀ i, v.diff i ≠ 0`), inheriting `≤ 0` and `= 0` bounds everywhere on `[0, ∞)`.
2. `no_real_interval_of_generated`: a generated SLE stage trace `a.track t` contains no nondegenerate
   open real interval (since a real interval has zero half-plane capacity while `t ↦ hcap(a.hull t) = 2t`
   is strictly increasing).
3. `CursorGeom k s u h c`: inductive geometric invariant tracking the concatenated curve `c.past`,
   conformal slit map `c.chart` (with unique origin preimage `y_* ∈ s.opp.ray ∪ {0}`), calibrated
   argument lift `α_c`, field representation `c.h = coordField hWin (localCoord c.chart) α_c (chi k) h`,
   and boundary-height matching against `passWord k s u` on `s.physicalRay`, `s.opp.physicalRay`, and
   the `s.opp`-side of `c.past`.
4. `cursorGeom_beginPass`, `cursorGeom_connect`, `cursorGeom_activeStep`: preservation at every step.
5. `pass_good_of_done`: from `CursorGeom` at termination `c_N.done = true`, deduces:
   - `p.good` (all 8 conjuncts, including `p.describes p.remaining` and `∀ x ≥ 0, p.remaining.val x ≤ 0`);
   - if `∀ x ≥ 0, u.val x ≥ 0`, then `∀ x ≥ 0, p.remaining.val x = 0`;
   - exact real affine factorization of `p.retained.chart` in terms of `c_{N-1}.chart` (final connect)
     or `c_{N-1}.chart ∘ q_N.chart` (final active), identifying `p.noise = p.retained.inPocket k p.field`
     as a real affine pullback `pullAdd hWin (fun z => λ * z + y₀) 0` whose mean equals
     `(passWord k s p.remaining).mean k` on `H`.
-/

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

/-- Pulling back `PieceSpec.finite_pieces` through the monotone boundary homeomorphism
`r ↦ c.firstTime {q.chart (realPt (s.sign * r))}` shows `p.exposed` is piecewise constant on
`(0, ∞)` with finitely many breakpoints! -/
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
      · unfold Pass.exposed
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
        unfold Pass.exposed; rw [if_pos horig]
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

private theorem heights_atNewRoot_eq {k : ℝ} (hk : ordinary k) (w : Word) (x z : ℝ)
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

/-- Preservation of `CursorGeom` under `Cursor.connect` (both the terminal `E = ∅` branch along
`alongRay s` and the finite connector branch along `linePiece 0 x`). -/
theorem cursorGeom_connect {k : ℝ} (hk : ordinary k) {s : Side} {u : Wall} {h0 : HField}
    {c : Cursor} (hgeom : CursorGeom k s u h0 c) (hnd : c.done = false) (hnr : ¬ c.w.ready) :
    CursorGeom k s u h0 (c.connect k s) := by
  obtain ⟨y_star, α, hy_star, hcont, hmaps, hdiff, hinj, hdom, hpole, h0_eq,
    hopp_ray, hopp_cum, hs_ray, hs_disj, hs_mono, hs_cum, hside_past, hlift, hα0, hh_eq⟩ :=
    hgeom.chart_spec hnd
  have hwok := hgeom.word_ok
  have hpc := hgeom.piece
  have hfin_c : c.past.finish = c.chart (pt 0) := by simpa [hnd] using hgeom.finish_eq
  -- Since `¬ c.w.ready`, the force weight at `0` on side `s` is `≤ -2`!
  have hcum0_le : c.w.cum s 0 ≤ -2 := by
    by_contra hgt; push_neg at hgt
    have hopp0 : -2 < c.w.cum s.opp 0 := by
      have hmin := hwok.2 0 le_rfl
      -- `avoid k = k/2 - 2 > -2` since `0 < k`!
      have : -2 < avoid k := by unfold avoid; linarith [hk.1]
      linarith [hwok.2 0 le_rfl]
    have hsum0 : ∀ sd : Side, c.w.cum sd 0 =
        ∑ i ∈ Finset.univ.filter (fun i : Fin (c.w.atSide sd).length => ((c.w.atSide sd).get i).1 = 0),
          ((c.w.atSide sd).get i).2 := fun sd => by
      unfold Word.cum; rw [← Finset.sum_filter]
      refine Finset.sum_congr (by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, abs_nonpos_iff, List.get_eq_getElem]) fun _ _ => rfl
    exact hnr ⟨hwok.1, fun hthr => by
      rcases hthr with hL | hR
      · have hL' : c.w.cum .left 0 ≤ -2 := by rw [hsum0 .left]; exact hL
        cases s
        · exact not_lt.2 hL' hgt
        · exact not_lt.2 hL' hopp0
      · have hR' : c.w.cum .right 0 ≤ -2 := by rw [hsum0 .right]; exact hR
        cases s
        · exact not_lt.2 hR' hopp0
        · exact not_lt.2 hR' hgt⟩
  unfold Cursor.connect
  dsimp only
  split_ifs with hE
  · -- Branch 1: `E = c.w.sites s ∩ s.ray = ∅` → terminal ray `alongRay s`!
    -- On all of `s.ray`, `c.w.cum s |r| = c.w.cum s 0 ≤ -2`, so `u.val |(value (c.chart (realPt r))).re| = c.w.cum s 0 + 2 ≤ 0`!
    have hcum_const : ∀ r ∈ s.ray, c.w.cum s |r| = c.w.cum s 0 := fun r hr => by
      unfold Word.cum; refine Finset.sum_congr rfl fun i _ => ?_
      have h0 : ((c.w.atSide s).get i).1 = 0 := by
        by_contra hne
        have hray : ((c.w.atSide s).get i).1 ∈ s.ray := by
          cases s
          · show 0 < (-1 : ℝ) * c.w.xL i; linarith [lt_of_le_of_ne (hwok.1.2.1 i) hne]
          · show 0 < (1 : ℝ) * c.w.xR i; linarith [lt_of_le_of_ne (hwok.1.2.2.2 i) (Ne.symm hne)]
        have hmem : ((c.w.atSide s).get i).1 ∈ c.w.sites s ∩ s.ray :=
          ⟨⟨((c.w.atSide s).get i).2, List.get_mem _ i⟩, hray⟩
        rw [hE] at hmem; exact hmem
      rw [List.get_eq_getElem] at h0; simp [h0, abs_nonneg r]
    let d := (alongRay s).map c.chart
    have hraw_cl : ∀ u : unitInterval, N7_3Base.rawAlongRay s u ∈ closure half := fun u => by
      dsimp only [N7_3Base.rawAlongRay, ContinuousMap.coe_mk]
      change (if (u : ℝ) < 1 then realPt (s.sign * (u : ℝ) / (1 - (u : ℝ))) else pole) ∈ closure half
      by_cases hu : (u : ℝ) < 1
      · rw [if_pos hu]; exact N4_5J.realPt_mem_closure _
      · rw [if_neg hu]; exact N1_1.pole_mem_closure_half
    let pRay : RawCurve := N17_2Chart.comp c.chart (N7_3Base.rawAlongRay s) hcont hraw_cl
    have hd_raw : d = Curve.ofRaw pRay := by
      dsimp only [d]; rw [N7_3Base.alongRay_eq_ofRaw]
      exact N17_2Chart.map_ofRaw isClosed_closure.isCompact hraw_cl hcont
    have hd_start : d.start = c.chart (pt 0) := by
      rw [hd_raw, N4_3Rep.start_ofRaw]; simp [pRay, N17_2Chart.comp, N7_3Base.rawAlongRay, realPt]
    have hd_fin : d.finish = pole := by
      rw [hd_raw, N4_3Rep.finish_ofRaw]; simp [pRay, N17_2Chart.comp, N7_3Base.rawAlongRay, hpole]
    have hd_in_cl : d.trace ⊆ closure half := by
      rw [hd_raw, N4_1.trace_ofRaw]; rintro _ ⟨u, rfl⟩; exact hmaps (hraw_cl u)
    have h0_ne_pole : c.chart (pt 0) ≠ pole := hgeom.finite_on_cl hnd 0 (by simp)
    have hpRay_open : ∀ u : unitInterval, 0 < (u : ℝ) → (u : ℝ) < 1 →
        pRay u = c.chart (realPt (s.sign * (u : ℝ) / (1 - (u : ℝ)))) ∧ s.sign * (u : ℝ) / (1 - (u : ℝ)) ∈ s.ray :=
      fun u hu0 hu1 => ⟨by change c.chart (if (u : ℝ) < 1 then realPt _ else pole) = _; rw [if_pos hu1], by
        show 0 < s.sign * (s.sign * (u : ℝ) / (1 - (u : ℝ)))
        rw [mul_div_assoc', ← mul_assoc, Side.sign_sq, one_mul]; exact div_pos hu0 (sub_pos.2 hu1)⟩
    have hpRay_inj : Function.Injective pRay := fun u₁ u₂ heq => by
      by_contra hne
      have hlt_case : ∀ {a b : unitInterval}, a < b → pRay a ≠ pRay b := fun {a b} hlt heq' => by
        rcases eq_or_lt_of_le a.2.1 with ha0 | hapos
        · have ha_eq : a = 0 := Subtype.ext ha0.symm; subst ha_eq
          rcases eq_or_lt_of_le b.2.2 with hb1 | hblt
          · have hb_eq : b = 1 := Subtype.ext hb1; subst hb_eq
            have h0 : pRay 0 = c.chart (pt 0) := by simp [pRay, N17_2Chart.comp, N7_3Base.rawAlongRay, realPt]
            have h1 : pRay 1 = pole := by simp [pRay, N17_2Chart.comp, N7_3Base.rawAlongRay, hpole]
            exact h0_ne_pole (h0.symm.trans (heq'.trans h1))
          · have ⟨hb_eq, hb_sr⟩ := hpRay_open b hlt hblt
            have hmem_s : pRay b ∈ c.chart '' (realPt '' s.ray) :=
              ⟨realPt (s.sign * (b : ℝ) / (1 - (b : ℝ))), ⟨_, hb_sr, rfl⟩, hb_eq.symm⟩
            have h0 : pRay 0 = c.past.finish := by
              rw [hfin_c]; simp [pRay, N17_2Chart.comp, N7_3Base.rawAlongRay, realPt]
            exact Set.disjoint_left.1 hs_disj hmem_s (heq' ▸ h0 ▸ ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩)
        · rcases eq_or_lt_of_le b.2.2 with hb1 | hblt
          · have hb_eq : b = 1 := Subtype.ext hb1; subst hb_eq
            have ⟨ha_eq, ha_sr⟩ := hpRay_open a hapos hlt
            have hray := hs_ray _ ha_sr
            rw [← ha_eq, heq'] at hray
            have h1 : pRay 1 = pole := by simp [pRay, N17_2Chart.comp, N7_3Base.rawAlongRay, hpole]
            rw [h1] at hray
            obtain ⟨x, _, hx⟩ := hray; exact OnePoint.coe_ne_infty (x : ℂ) hx
          · have ⟨ha_eq, _⟩ := hpRay_open a hapos (lt_trans hlt hblt)
            have ⟨hb_eq, _⟩ := hpRay_open b (hapos.trans hlt) hblt
            have hlt_x : (a : ℝ) / (1 - (a : ℝ)) < (b : ℝ) / (1 - (b : ℝ)) := by
              rw [div_lt_div_iff₀ (sub_pos.2 (show (a : ℝ) < 1 from lt_trans hlt hblt)) (sub_pos.2 hblt)]; nlinarith [show (a : ℝ) < b from hlt]
            have hne_re : s.sign * (value (pRay a)).re ≠ s.sign * (value (pRay b)).re := by
              rw [ha_eq, hb_eq, mul_div_assoc, mul_div_assoc]
              exact (hs_mono (div_pos hapos (sub_pos.2 (lt_trans hlt hblt)))
                (div_pos (hapos.trans hlt) (sub_pos.2 hblt)) hlt_x).ne
            exact hne_re (by rw [heq'])
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hlt_case hlt heq
      · exact hlt_case hgt heq.symm
    have hd_simp : d.Simple := hd_raw ▸ N4_5B.simple_ofRaw hpRay_inj
    have hd_open_ray : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ u : unitInterval, 0 < (u : ℝ) ∧ (u : ℝ) < 1 ∧
        d.run t ∈ s.physicalRay ∧ c.chart (realPt (s.sign * (u : ℝ) / (1 - (u : ℝ)))) = d.run t := fun t ht => by
      have hmem_tr : d.run t ∈ range pRay := by rw [← N4_1.trace_ofRaw, ← hd_raw]; exact ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩
      obtain ⟨u, hu⟩ := hmem_tr
      have hu0 : 0 < (u : ℝ) := lt_of_le_of_ne u.2.1 fun h0 => by
        have hueq : u = 0 := Subtype.ext h0.symm; subst hueq
        have hrun0 : d.run 0 = pRay 0 := by change d.start = pRay 0; rw [hd_start]; simp [pRay, N17_2Chart.comp, N7_3Base.rawAlongRay, realPt]
        exact ht.1.ne' (hd_simp ⟨ht.1.le, ht.2.le⟩ unitInterval.zero_mem (hu.symm.trans hrun0.symm))
      have hu1 : (u : ℝ) < 1 := lt_of_le_of_ne u.2.2 fun h1 => by
        have hueq : u = 1 := Subtype.ext h1; subst hueq
        have hrun1 : d.run 1 = pRay 1 := by change d.finish = pRay 1; rw [hd_fin]; simp [pRay, N17_2Chart.comp, N7_3Base.rawAlongRay, hpole]
        exact ht.2.ne (hd_simp ⟨ht.1.le, ht.2.le⟩ unitInterval.one_mem (hu.symm.trans hrun1.symm))
      have ⟨hpeq, hsr⟩ := hpRay_open u hu0 hu1
      exact ⟨u, hu0, hu1, (hu.symm.trans hpeq) ▸ hs_ray _ hsr, hpeq.symm.trans hu⟩
    have hdis_tr : c.past.trace ∩ d.trace = {c.past.finish} := by
      ext z; constructor
      · rintro ⟨hz1, hz2⟩
        rw [hd_raw, N4_1.trace_ofRaw] at hz2
        obtain ⟨u, rfl⟩ := hz2
        rcases eq_or_lt_of_le u.2.1 with hu0 | hu0
        · have hueq : u = 0 := Subtype.ext hu0.symm; subst hueq
          exact mem_singleton_iff.2 (by rw [hfin_c]; simp [pRay, N17_2Chart.comp, N7_3Base.rawAlongRay, realPt])
        · rcases eq_or_lt_of_le u.2.2 with hu1 | hu1
          · have hueq : u = 1 := Subtype.ext hu1; subst hueq
            have h1 : pRay 1 = pole := by simp [pRay, N17_2Chart.comp, N7_3Base.rawAlongRay, hpole]
            exact (hgeom.pole_not_mem hnd (h1 ▸ hz1)).elim
          · have ⟨hr, hsr⟩ := hpRay_open u hu0 hu1
            have hmem_s : pRay u ∈ c.chart '' (realPt '' s.ray) :=
              ⟨realPt (s.sign * (u : ℝ) / (1 - (u : ℝ))), ⟨_, hsr, rfl⟩, hr.symm⟩
            exact (Set.disjoint_left.1 hs_disj hmem_s hz1).elim
      · rintro rfl
        exact ⟨⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩, ⟨0, ⟨le_rfl, zero_le_one⟩, hd_start.trans hfin_c.symm⟩⟩
    have hval_const : ∀ t ∈ Ioo (0 : ℝ) 1, u.val |(value (d.run t)).re| = c.w.cum s 0 + 2 := fun t ht => by
      obtain ⟨v, hv0, hv1, hray, hr⟩ := hd_open_ray t ht
      have htpos : 0 < (v : ℝ) / (1 - (v : ℝ)) := div_pos hv0 (sub_pos.2 hv1)
      have hsr : s.sign * ((v : ℝ) / (1 - (v : ℝ))) ∈ s.ray := by
        show 0 < s.sign * (s.sign * ((v : ℝ) / (1 - (v : ℝ)))); rw [← mul_assoc, Side.sign_sq, one_mul]; exact htpos
      rw [← hr, mul_div_assoc]
      refine wall_val_eq_along_ray hcont hs_ray hs_mono hs_cum htpos.le (lt_add_one _)
        (by obtain ⟨y, _, hy⟩ := hray; rw [← mul_div_assoc, hr, ← hy]; exact OnePoint.coe_ne_infty (y : ℂ))
        (by
          obtain ⟨y, hyr, hy⟩ := hray
          have hv : (value (c.chart (realPt (s.sign * ((v : ℝ) / (1 - (v : ℝ))))))).re = y := by
            rw [← mul_div_assoc, hr, ← hy]; simp [realPt, value, pt]
          rw [hv]; cases s
          · have hyn : y < 0 := by have : 0 < (-1 : ℝ) * y := hyr; linarith
            rw [abs_of_neg hyn]; simp [Side.sign]
          · have hyp : 0 < y := by simpa [Side.ray, Side.sign] using hyr
            rw [abs_of_pos hyp]; simp [Side.sign])
        (fun r hr => by
          have hrpos : 0 < r := htpos.trans hr.1
          have hsr' : s.sign * r ∈ s.ray := by show 0 < s.sign * (s.sign * r); rw [← mul_assoc, Side.sign_sq, one_mul]; exact hrpos
          have := hcum_const (s.sign * r) hsr'
          rw [abs_mul, Side.abs_sign, one_mul, abs_of_pos hrpos] at this
          linarith)
    have hB0_le : d.run 0 ∈ s.physicalRay → u.val |(value (d.run 0)).re| ≤ 0 := fun hray0 => by
      have h0eq : d.run 0 = c.chart (realPt (s.sign * 0)) := by change d.start = _; simp [hd_start, realPt]
      rw [h0eq]
      have heq := wall_val_eq_along_ray hcont hs_ray hs_mono hs_cum le_rfl zero_lt_one
        (by rw [← h0eq]; obtain ⟨y, _, hy⟩ := hray0; rw [← hy]; exact OnePoint.coe_ne_infty (y : ℂ))
        (by
          obtain ⟨y, hyr, hy⟩ := hray0
          have hv : (value (c.chart (realPt (s.sign * 0)))).re = y := by rw [← h0eq, ← hy]; simp [realPt, value, pt]
          rw [hv]; cases s
          · have hyn : y < 0 := by have : 0 < (-1 : ℝ) * y := hyr; linarith
            rw [abs_of_neg hyn]; simp [Side.sign]
          · have hyp : 0 < y := by simpa [Side.ray, Side.sign] using hyr
            rw [abs_of_pos hyp]; simp [Side.sign])
        (fun r hr => by
          have hsr' : s.sign * r ∈ s.ray := by show 0 < s.sign * (s.sign * r); rw [← mul_assoc, Side.sign_sq, one_mul]; exact hr.1
          have hc := hcum_const (s.sign * r) hsr'
          rw [abs_mul, Side.abs_sign, one_mul, abs_of_pos hr.1] at hc
          change c.w.cum s r = c.w.cum s 0 + 2 - 2; linarith)
      linarith
    have hd_disj_opp : Disjoint d.trace s.opp.physicalRay := Set.disjoint_left.2 fun z hz1 hz2 => by
      obtain ⟨t, ht, rfl⟩ := hz1
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · exact Set.disjoint_left.1 hpc.disj_opp (by change d.start ∈ _; rw [hd_start, ← hfin_c]; exact ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩) hz2
      · rcases eq_or_lt_of_le ht.2 with rfl | ht1
        · obtain ⟨x, _, hx⟩ := hz2; exact OnePoint.coe_ne_infty (x : ℂ) (hx.trans (show d.run 1 = pole from hd_fin))
        · obtain ⟨_, _, _, h1, _⟩ := hd_open_ray t ⟨ht0, ht1⟩
          obtain ⟨a, ha, hae⟩ := h1
          obtain ⟨b, hb, hbe⟩ := hz2
          have hEq : a = b := Complex.ofReal_injective (OnePoint.coe_injective (hae.trans hbe.symm))
          subst hEq; have : 0 < s.sign * a := ha; have : 0 < -s.sign * a := by simpa [Side.ray, Side.opp_sign] using hb
          linarith
    refine ⟨hwok, pieceSpec_join_connector hpc hd_simp (hfin_c.trans hd_start.symm) hdis_tr
        hd_in_cl hd_disj_opp (by linarith) (fun t ht => ⟨(hd_open_ray t ht).choose_spec.2.2.1, hval_const t ht⟩) hB0_le,
      by dsimp only [Cursor.complete]; exact (N7_3Base.curve_finish_join (hfin_c.trans hd_start.symm)).trans hd_fin,
      fun h => by simp [Cursor.complete] at h,
      fun h => by simp [Cursor.complete] at h,
      fun h => by simp [Cursor.complete] at h⟩
  · -- Branch 2: `E = c.w.sites s ∩ s.ray ≠ ∅` → finite connector `linePiece 0 x`!
    have hEne : (c.w.sites s ∩ s.ray).Nonempty := Set.nonempty_iff_ne_empty.2 hE
    obtain ⟨hwok', _⟩ := connect_ok hk hwok hnr hEne
    set x := s.sign * sInf (abs '' (c.w.sites s ∩ s.ray))
    have hx_ray : x ∈ s.ray := by
      have hfin : (abs '' (c.w.sites s ∩ s.ray)).Finite :=
        ((N7_3Base.finite_sites s c.w).inter_of_left _).image _
      have hmem := hfin.isClosed.csInf_mem (hEne.image _) hfin.bddBelow
      obtain ⟨y, ⟨_, hyr⟩, hy_eq⟩ := hmem
      have hpos : 0 < sInf (abs '' (c.w.sites s ∩ s.ray)) := by
        rw [← hy_eq]; exact abs_pos.2 fun h0 => by rw [h0] at hyr; simp [Side.ray] at hyr
      show 0 < s.sign * (s.sign * sInf (abs '' (c.w.sites s ∩ s.ray)))
      rw [← mul_assoc, Side.sign_sq, one_mul]; exact hpos
    -- `c.chart ∘ translate x` shifts `y_*` to `y_* - x ∈ s.opp.ray`, `α` to `z ↦ α (z + x)`,
    -- and appends the monotone connector piece `(linePiece 0 x).map c.chart ⊆ s.physicalRay`!
    let d := (linePiece 0 x).map c.chart
    let pLine : RawCurve := N17_2Chart.comp c.chart (N42_1RecordOperations.rawLine x) hcont (fun _ => N4_5J.realPt_mem_closure _)
    have hd_raw : d = Curve.ofRaw pLine := by
      dsimp only [d]; rw [← N42_1RecordOperations.linePiece_eq x]
      exact N17_2Chart.map_ofRaw isClosed_closure.isCompact (fun _ => N4_5J.realPt_mem_closure _) hcont
    have hd_start : d.start = c.chart (pt 0) := by
      rw [hd_raw, N4_3Rep.start_ofRaw]; simp [pLine, N17_2Chart.comp, N42_1RecordOperations.rawLine, realPt]
    have hd_fin : d.finish = c.chart (realPt x) := by
      rw [hd_raw, N4_3Rep.finish_ofRaw]; simp [pLine, N17_2Chart.comp, N42_1RecordOperations.rawLine, realPt]
    have hy'_opp : y_star - x ∈ s.opp.ray := by
      show 0 < s.opp.sign * (y_star - x)
      rw [mul_sub, Side.opp_sign, neg_mul]
      have hxpos : 0 < s.sign * x := hx_ray
      rcases hy_star.1 with rfl | hyo
      · simp; linarith
      · have hypos : 0 < -(s.sign * y_star) := by
          have : 0 < s.opp.sign * y_star := hyo
          rwa [Side.opp_sign, neg_mul] at this
        linarith
    -- Assemble `CursorGeom` for the translated cursor!
    have hx_abs_pos : 0 < |x| := abs_pos.2 fun h0 => by rw [h0] at hx_ray; simp [Side.ray] at hx_ray
    have hx_sign : s.sign * |x| = x := by
      cases s
      · have hxn : x < 0 := by have : 0 < (-1 : ℝ) * x := hx_ray; linarith
        rw [abs_of_neg hxn]; simp [Side.sign]
      · have hxp : 0 < x := by simpa [Side.ray, Side.sign] using hx_ray
        rw [abs_of_pos hxp]; simp [Side.sign]
    have hd_in_cl : d.trace ⊆ closure half := by
      rw [hd_raw, N4_1.trace_ofRaw]; rintro _ ⟨u, rfl⟩; exact hmaps (N4_5J.realPt_mem_closure _)
    have hpLine_inj : Function.Injective pLine := fun u₁ u₂ heq => by
      by_contra hne
      have hlt_case : ∀ {a b : unitInterval}, a < b → pLine a ≠ pLine b := fun {a b} hlt heq' => by
        rcases eq_or_lt_of_le a.2.1 with ha0 | hapos
        · have ha_eq : a = 0 := Subtype.ext ha0.symm; subst ha_eq
          have hmem_s : pLine b ∈ c.chart '' (realPt '' s.ray) :=
            ⟨realPt ((b : ℝ) * x), ⟨(b : ℝ) * x, by show 0 < s.sign * ((b : ℝ) * x); rw [mul_left_comm]; exact mul_pos hlt hx_ray, rfl⟩, rfl⟩
          have h0 : pLine 0 = c.past.finish := by
            rw [hfin_c]; simp [pLine, N17_2Chart.comp, N42_1RecordOperations.rawLine, realPt]
          exact Set.disjoint_left.1 hs_disj hmem_s (heq' ▸ h0 ▸ ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩)
        · have hne_re : s.sign * (value (pLine a)).re ≠ s.sign * (value (pLine b)).re := by
            dsimp only [pLine, N17_2Chart.comp, N42_1RecordOperations.rawLine, ContinuousMap.coe_mk]
            have h1' : (a : ℝ) * x = s.sign * ((a : ℝ) * |x|) := by (conv_lhs => rw [← hx_sign]); ring
            have h2' : (b : ℝ) * x = s.sign * ((b : ℝ) * |x|) := by (conv_lhs => rw [← hx_sign]); ring
            change s.sign * (value (c.chart (realPt ((a : ℝ) * x)))).re ≠ s.sign * (value (c.chart (realPt ((b : ℝ) * x)))).re
            rw [h1', h2']
            exact (hs_mono (mul_pos hapos hx_abs_pos) (mul_pos (hapos.trans hlt) hx_abs_pos)
              (mul_lt_mul_of_pos_right (show (a : ℝ) < b from hlt) hx_abs_pos)).ne
          exact hne_re (by rw [heq'])
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hlt_case hlt heq
      · exact hlt_case hgt heq.symm
    have hd_simp : d.Simple := hd_raw ▸ N4_5B.simple_ofRaw hpLine_inj
    have hd_open : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ u : unitInterval, 0 < (u : ℝ) ∧ (u : ℝ) < 1 ∧
        d.run t = c.chart (realPt ((u : ℝ) * x)) ∧ (u : ℝ) * x ∈ s.ray := fun t ht => by
      have hmem_tr : d.run t ∈ range pLine := by rw [← N4_1.trace_ofRaw, ← hd_raw]; exact ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩
      obtain ⟨u, hu⟩ := hmem_tr
      have hu0 : 0 < (u : ℝ) := lt_of_le_of_ne u.2.1 fun h0 => by
        have hueq : u = 0 := Subtype.ext h0.symm; subst hueq
        have hrun0 : d.run 0 = pLine 0 := by change d.start = pLine 0; rw [hd_start]; simp [pLine, N17_2Chart.comp, N42_1RecordOperations.rawLine, realPt]
        exact ht.1.ne' (hd_simp ⟨ht.1.le, ht.2.le⟩ unitInterval.zero_mem (hu.symm.trans hrun0.symm))
      have hu1 : (u : ℝ) < 1 := lt_of_le_of_ne u.2.2 fun h1 => by
        have hueq : u = 1 := Subtype.ext h1; subst hueq
        have hrun1 : d.run 1 = pLine 1 := by change d.finish = pLine 1; rw [hd_fin]; simp [pLine, N17_2Chart.comp, N42_1RecordOperations.rawLine, realPt]
        exact ht.2.ne (hd_simp ⟨ht.1.le, ht.2.le⟩ unitInterval.one_mem (hu.symm.trans hrun1.symm))
      exact ⟨u, hu0, hu1, hu.symm, by show 0 < s.sign * ((u : ℝ) * x); rw [mul_left_comm]; exact mul_pos hu0 hx_ray⟩
    have hdis_tr : c.past.trace ∩ d.trace = {c.past.finish} := by
      ext z; constructor
      · rintro ⟨hz1, hz2⟩
        rw [hd_raw, N4_1.trace_ofRaw] at hz2
        obtain ⟨u, rfl⟩ := hz2
        rcases eq_or_lt_of_le u.2.1 with hu0 | hu0
        · have hueq : u = 0 := Subtype.ext hu0.symm; subst hueq
          exact mem_singleton_iff.2 (by rw [hfin_c]; simp [pLine, N17_2Chart.comp, N42_1RecordOperations.rawLine, realPt])
        · have hmem_s : pLine u ∈ c.chart '' (realPt '' s.ray) :=
            ⟨realPt ((u : ℝ) * x), ⟨(u : ℝ) * x, by show 0 < s.sign * ((u : ℝ) * x); rw [mul_left_comm]; exact mul_pos hu0 hx_ray, rfl⟩, rfl⟩
          exact (Set.disjoint_left.1 hs_disj hmem_s hz1).elim
      · rintro rfl
        exact ⟨⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩, ⟨0, ⟨le_rfl, zero_le_one⟩, hd_start.trans hfin_c.symm⟩⟩
    have hcum_below : ∀ r ∈ Ioo (0 : ℝ) |x|, c.w.cum s r = c.w.cum s 0 := fun r hr => by
      unfold Word.cum; refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hp0 : ((c.w.atSide s).get i).1 = 0
      · rw [List.get_eq_getElem] at hp0; simp [hp0, hr.1.le]
      · have hray : ((c.w.atSide s).get i).1 ∈ s.ray := by
          cases s
          · show 0 < (-1 : ℝ) * c.w.xL i; linarith [lt_of_le_of_ne (hwok.1.2.1 i) hp0]
          · show 0 < (1 : ℝ) * c.w.xR i; linarith [lt_of_le_of_ne (hwok.1.2.2.2 i) (Ne.symm hp0)]
        have hgt : 0 < |((c.w.atSide s).get i).1| := abs_pos.2 hp0
        have hmem : |((c.w.atSide s).get i).1| ∈ abs '' (c.w.sites s ∩ s.ray) :=
          ⟨((c.w.atSide s).get i).1, ⟨⟨((c.w.atSide s).get i).2, List.get_mem _ i⟩, hray⟩, rfl⟩
        have hle_x : |x| ≤ |((c.w.atSide s).get i).1| := by
          have hfin : (abs '' (c.w.sites s ∩ s.ray)).Finite := ((N7_3Base.finite_sites _ _).inter_of_left _).image _
          have hx_abs : |x| = sInf (abs '' (c.w.sites s ∩ s.ray)) := by
            simp only [x, abs_mul, Side.abs_sign, one_mul]
            exact abs_of_nonneg (Real.sInf_nonneg fun _ ⟨_, _, h⟩ => h ▸ abs_nonneg _)
          rw [hx_abs]; exact csInf_le hfin.bddBelow hmem
        have hnot1 : ¬ |((c.w.atSide s).get i).1| ≤ r := not_le.2 (hr.2.trans_le hle_x)
        have hnot2 : ¬ |((c.w.atSide s).get i).1| ≤ 0 := not_le.2 hgt
        rw [List.get_eq_getElem] at hnot1 hnot2
        simp [hnot1, hnot2]
    have hval_const : ∀ t ∈ Ioo (0 : ℝ) 1, u.val |(value (d.run t)).re| = c.w.cum s 0 + 2 := fun t ht => by
      obtain ⟨v, hv0, hv1, hveq, hvsr⟩ := hd_open t ht
      have htx : (v : ℝ) * x = s.sign * ((v : ℝ) * |x|) := by (conv_lhs => rw [← hx_sign]); ring
      rw [hveq, htx]
      have hray := hs_ray (s.sign * ((v : ℝ) * |x|)) (by rw [← htx]; exact hvsr)
      refine wall_val_eq_along_ray hcont hs_ray hs_mono hs_cum (mul_pos hv0 hx_abs_pos).le
        (mul_lt_of_lt_one_left hx_abs_pos hv1)
        (by obtain ⟨y, _, hy⟩ := hray; rw [← hy]; exact OnePoint.coe_ne_infty (y : ℂ))
        (by
          obtain ⟨y, hyr, hy⟩ := hray
          have hv : (value (c.chart (realPt (s.sign * ((v : ℝ) * |x|))))).re = y := by rw [← hy]; simp [realPt, value, pt]
          rw [hv]; cases s
          · have hyn : y < 0 := by have : 0 < (-1 : ℝ) * y := hyr; linarith
            rw [abs_of_neg hyn]; simp [Side.sign]
          · have hyp : 0 < y := by simpa [Side.ray, Side.sign] using hyr
            rw [abs_of_pos hyp]; simp [Side.sign])
        (fun r hr => by
          have := hcum_below r ⟨(mul_pos hv0 hx_abs_pos).trans hr.1, hr.2⟩; linarith)
    have hB0_le : d.run 0 ∈ s.physicalRay → u.val |(value (d.run 0)).re| ≤ 0 := fun hray0 => by
      have h0eq : d.run 0 = c.chart (realPt (s.sign * 0)) := by change d.start = _; simp [hd_start, realPt]
      rw [h0eq]
      have heq := wall_val_eq_along_ray hcont hs_ray hs_mono hs_cum le_rfl hx_abs_pos
        (by rw [← h0eq]; obtain ⟨y, _, hy⟩ := hray0; rw [← hy]; exact OnePoint.coe_ne_infty (y : ℂ))
        (by
          obtain ⟨y, hyr, hy⟩ := hray0
          have hv : (value (c.chart (realPt (s.sign * 0)))).re = y := by rw [← h0eq, ← hy]; simp [realPt, value, pt]
          rw [hv]; cases s
          · have hyn : y < 0 := by have : 0 < (-1 : ℝ) * y := hyr; linarith
            rw [abs_of_neg hyn]; simp [Side.sign]
          · have hyp : 0 < y := by simpa [Side.ray, Side.sign] using hyr
            rw [abs_of_pos hyp]; simp [Side.sign])
        (fun r hr => by have h1 := hcum_below r hr; change c.w.cum s r = c.w.cum s 0 + 2 - 2; linarith)
      linarith
    have hd_disj_opp : Disjoint d.trace s.opp.physicalRay := Set.disjoint_left.2 fun z hz1 hz2 => by
      rw [hd_raw, N4_1.trace_ofRaw] at hz1
      obtain ⟨v, rfl⟩ := hz1
      rcases eq_or_lt_of_le v.2.1 with hv0 | hv0
      · have hveq : v = 0 := Subtype.ext hv0.symm; subst hveq
        have h0 : pLine 0 = c.past.finish := by rw [hfin_c]; simp [pLine, N17_2Chart.comp, N42_1RecordOperations.rawLine, realPt]
        exact Set.disjoint_left.1 hpc.disj_opp (h0 ▸ ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩) hz2
      · have hsr : (v : ℝ) * x ∈ s.ray := by show 0 < s.sign * ((v : ℝ) * x); rw [mul_left_comm]; exact mul_pos hv0 hx_ray
        obtain ⟨a, ha, hae⟩ := hs_ray _ hsr
        obtain ⟨b, hb, hbe⟩ := hz2
        have hEq : a = b := Complex.ofReal_injective (OnePoint.coe_injective (hae.trans hbe.symm))
        subst hEq; have : 0 < s.sign * a := ha; have : 0 < -s.sign * a := by simpa [Side.ray, Side.opp_sign] using hb
        linarith
    refine ⟨hwok', pieceSpec_join_connector hpc hd_simp (hfin_c.trans hd_start.symm) hdis_tr
        hd_in_cl hd_disj_opp (show c.w.cum s 0 + 2 ≤ 0 by linarith)
        (fun t ht => by obtain ⟨_, _, _, hveq, hvsr⟩ := hd_open t ht; exact ⟨hveq ▸ hs_ray _ hvsr, hval_const t ht⟩) hB0_le,
      by
        change (c.past.join d).finish = c.chart (atInfinity (fun z => z + (x : ℂ)) (pt 0))
        rw [N7_3Base.curve_finish_join (hfin_c.trans hd_start.symm), hd_fin]
        simp [atInfinity, realPt, pt],
      fun _ hmem => by
        rw [N7_3Pocket.trace_join (hfin_c.trans hd_start.symm)] at hmem
        rcases hmem with h1 | h2
        · exact hgeom.pole_not_mem hnd h1
        · rw [hd_raw, N4_1.trace_ofRaw] at h2
          obtain ⟨v, hv⟩ := h2
          exact hgeom.finite_on_cl hnd (((v : ℝ) * x : ℝ) : ℂ) (by simp) (by simpa [pLine, N17_2Chart.comp, N42_1RecordOperations.rawLine, realPt] using hv),
      fun _ z hzim => by
        have : (z + (x : ℂ)).im = z.im := by simp
        simpa [translate, atInfinity, pt] using hgeom.finite_on_cl hnd (z + (x : ℂ)) (this ▸ hzim),
      fun _ => ?_⟩
    · -- `chart_spec` for `c.chart ∘ translate x` with `y_*' = y_star - x`, `α' z = α (z + x)`!
      have hjoin_not_const : c.past.join d ≠ .const (pt 0) := fun hc => by
        have hps := pieceSpec_join_connector hpc hd_simp (hfin_c.trans hd_start.symm) hdis_tr
          hd_in_cl hd_disj_opp (show c.w.cum s 0 + 2 ≤ 0 by linarith)
          (fun t ht => by obtain ⟨_, _, _, hveq, hvsr⟩ := hd_open t ht; exact ⟨hveq ▸ hs_ray _ hvsr, hval_const t ht⟩) hB0_le
        rcases hpc.simple with h0 | hAsimp
        · have hB0 : d.start = pt 0 := (hfin_c.trans hd_start.symm).symm.trans (by simp [h0, Curve.finish, N7_3Base.curve_const_run])
          rw [h0, const_join_eq hB0] at hc
          exact zero_ne_one (hd_simp unitInterval.zero_mem unitInterval.one_mem (by simp [hc, N7_3Base.curve_const_run]))
        · obtain ⟨hJsimp, _⟩ := join_reparam hAsimp hd_simp (hfin_c.trans hd_start.symm) hdis_tr
          exact zero_ne_one (hJsimp unitInterval.zero_mem unitInterval.one_mem (by simp [hc, N7_3Base.curve_const_run]))
      have hcum_shift_eq : ∀ (d_side : Side) (r : ℝ), r ∈ d_side.ray → r + x ∈ d_side.ray →
          (c.w.atNewRoot k x).cum d_side |r| = c.w.cum d_side |r + x| := fun d_side r hr hrx => by
        -- Compare right-continuous step functions at `r'` just past `|r|` avoiding all finite marks/breaks!
        let S_bad : Set ℝ :=
          {0} ∪ (fun y => |y|) '' (c.w.atNewRoot k x).marks ∪
            (fun y => |y - x|) '' (c.w.breaks : Set ℝ) ∪
            (fun y => |y - x|) '' c.w.marks
        have hSfin : S_bad.Finite :=
          (((Set.finite_singleton 0).union ((N4_5J.marks_fin _).image _)).union
            ((Finset.finite_toSet _).image _)).union ((N4_5J.marks_fin _).image _)
        have habove : (S_bad ∩ Ioi |r|).Finite := hSfin.subset inter_subset_left
        let r1 : ℝ := if h : (S_bad ∩ Ioi |r|).Nonempty then (|r| + sInf (S_bad ∩ Ioi |r|)) / 2 else |r| + 1
        have hr1_gt : |r| < r1 := by
          dsimp only [r1]; split_ifs with hne
          · have hgt : |r| < sInf (S_bad ∩ Ioi |r|) := (habove.isClosed.csInf_mem hne habove.bddBelow).2
            linarith
          · linarith
        have hr1_not : r1 ∉ S_bad := by
          dsimp only [r1]; split_ifs with hne
          · intro hm
            have hgt : |r| < sInf (S_bad ∩ Ioi |r|) := (habove.isClosed.csInf_mem hne habove.bddBelow).2
            have hle : sInf (S_bad ∩ Ioi |r|) ≤ (|r| + sInf (S_bad ∩ Ioi |r|)) / 2 :=
              csInf_le habove.bddBelow ⟨hm, show |r| < (|r| + sInf (S_bad ∩ Ioi |r|)) / 2 by linarith⟩
            linarith
          · intro hm; exact hne ⟨|r| + 1, hm, show |r| < |r| + 1 by linarith⟩
        have hno_between : ∀ y ∈ S_bad, ¬ (|r| < y ∧ y ≤ r1) := fun y hy ⟨h1, h2⟩ => by
          dsimp only [r1] at h2; split_ifs at h2 with hne
          · have hgt : |r| < sInf (S_bad ∩ Ioi |r|) := (habove.isClosed.csInf_mem hne habove.bddBelow).2
            have hle : sInf (S_bad ∩ Ioi |r|) ≤ y := csInf_le habove.bddBelow ⟨hy, h1⟩
            linarith
          · exact hne ⟨y, hy, h1⟩
        have hrpos : 0 < |r| := abs_pos.2 fun h0 => by rw [h0] at hr; simp [Side.ray] at hr
        have hr1_pos : 0 < r1 := hrpos.trans hr1_gt
        have hr_eq : d_side.sign * |r| = r := by
          cases d_side
          · have hrn : r < 0 := by have : 0 < (-1 : ℝ) * r := hr; linarith
            rw [abs_of_neg hrn]; simp [Side.sign]
          · have hrp : 0 < r := by simpa [Side.ray, Side.sign] using hr
            rw [abs_of_pos hrp]; simp [Side.sign]
        let r' := d_side.sign * r1
        have hr'abs : |r'| = r1 := by rw [abs_mul, Side.abs_sign, one_mul, abs_of_pos hr1_pos]
        have hrx_pos : 0 < d_side.sign * (r' + x) := by
          have h1 : d_side.sign * (r' + x) = r1 + d_side.sign * x := by
            dsimp only [r']; rw [mul_add, ← mul_assoc, Side.sign_sq, one_mul]
          have h2 : d_side.sign * (r + x) = |r| + d_side.sign * x := by
            conv_lhs => rw [← hr_eq]
            rw [mul_add, ← mul_assoc, Side.sign_sq, one_mul]
          have h0 : 0 < d_side.sign * (r + x) := hrx
          linarith
        have hrx_abs : |r' + x| = |r + x| + (r1 - |r|) := by
          have h1 : |r' + x| = d_side.sign * (r' + x) := by
            cases d_side
            · have hn : r' + x < 0 := by have : 0 < (-1 : ℝ) * (r' + x) := hrx_pos; linarith
              rw [abs_of_neg hn]; simp [Side.sign]
            · have hp : 0 < r' + x := by simpa [Side.sign] using hrx_pos
              rw [abs_of_pos hp]; simp [Side.sign]
          have h2 : |r + x| = d_side.sign * (r + x) := by
            cases d_side
            · have hn : r + x < 0 := by have : 0 < (-1 : ℝ) * (r + x) := hrx; linarith
              rw [abs_of_neg hn]; simp [Side.sign]
            · have hp : 0 < r + x := by simpa [Side.ray, Side.sign] using hrx
              rw [abs_of_pos hp]; simp [Side.sign]
          rw [h1, h2]; dsimp only [r']; rw [mul_add, ← mul_assoc, Side.sign_sq, one_mul]
          have h3 : d_side.sign * (r + x) = |r| + d_side.sign * x := by
            conv_lhs => rw [← hr_eq]
            rw [mul_add, ← mul_assoc, Side.sign_sq, one_mul]
          linarith
        have hcum1 : (c.w.atNewRoot k x).cum d_side |r| = (c.w.atNewRoot k x).cum d_side r1 := by
          unfold Word.cum; refine Finset.sum_congr rfl fun i _ => ?_
          have hm : |(((c.w.atNewRoot k x).atSide d_side).get i).1| ∈ S_bad := by
            left; left; right
            refine ⟨(((c.w.atNewRoot k x).atSide d_side).get i).1, ?_, rfl⟩
            cases d_side; exact Or.inr (Or.inl ⟨i, rfl⟩); exact Or.inr (Or.inr ⟨i, rfl⟩)
          have hiff : |(((c.w.atNewRoot k x).atSide d_side).get i).1| ≤ |r| ↔
              |(((c.w.atNewRoot k x).atSide d_side).get i).1| ≤ r1 :=
            ⟨fun h => h.trans hr1_gt.le, fun h => by by_contra hgt; exact hno_between _ hm ⟨not_le.1 hgt, h⟩⟩
          rw [List.get_eq_getElem] at hiff
          simp [hiff]
        have hcum2 : c.w.cum d_side |r + x| = c.w.cum d_side |r' + x| := by
          unfold Word.cum; refine Finset.sum_congr rfl fun i _ => ?_
          have hiff : |((c.w.atSide d_side).get i).1| ≤ |r + x| ↔
              |((c.w.atSide d_side).get i).1| ≤ |r' + x| := by
            refine ⟨fun h => h.trans (by linarith), fun h => ?_⟩
            by_contra hgt; push_neg at hgt
            set m := ((c.w.atSide d_side).get i).1
            have hm_mem : m ∈ c.w.marks := by
              cases d_side; exact Or.inr (Or.inl ⟨i, rfl⟩); exact Or.inr (Or.inr ⟨i, rfl⟩)
            have hm_sgn : |m| = d_side.sign * m := by
              cases d_side
              · rw [abs_of_nonpos (show m ≤ 0 from hwok.1.2.1 i)]; simp [Side.sign]
              · rw [abs_of_nonneg (show 0 ≤ m from hwok.1.2.2.2 i)]; simp [Side.sign]
            have hmx_pos : |r| < d_side.sign * (m - x) := by
              have : d_side.sign * (r + x) = |r| + d_side.sign * x := by
                conv_lhs => rw [← hr_eq]
                rw [mul_add, ← mul_assoc, Side.sign_sq, one_mul]
              have h2 : |r + x| = d_side.sign * (r + x) := by
                cases d_side
                · have hn : r + x < 0 := by have : 0 < (-1 : ℝ) * (r + x) := hrx; linarith
                  rw [abs_of_neg hn]; simp [Side.sign]
                · have hp : 0 < r + x := by simpa [Side.ray, Side.sign] using hrx
                  rw [abs_of_pos hp]; simp [Side.sign]
              rw [mul_sub, ← hm_sgn]; linarith
            have hmx_abs : |m - x| = d_side.sign * (m - x) := by
              have hpos : 0 < d_side.sign * (m - x) := hrpos.trans hmx_pos
              cases d_side
              · have hn : m - x < 0 := by have : 0 < (-1 : ℝ) * (m - x) := hpos; linarith
                rw [abs_of_neg hn]; simp [Side.sign]
              · have hp : 0 < m - x := by simpa [Side.sign] using hpos
                rw [abs_of_pos hp]; simp [Side.sign]
            have hmx_le : |m - x| ≤ r1 := by
              rw [hmx_abs, mul_sub, ← hm_sgn]
              have h1 : |r' + x| = r1 + d_side.sign * x := by
                have h2 : |r' + x| = d_side.sign * (r' + x) := by
                  cases d_side
                  · have hn : r' + x < 0 := by have : 0 < (-1 : ℝ) * (r' + x) := hrx_pos; linarith
                    rw [abs_of_neg hn]; simp [Side.sign]
                  · have hp : 0 < r' + x := by simpa [Side.sign] using hrx_pos
                    rw [abs_of_pos hp]; simp [Side.sign]
                rw [h2]; dsimp only [r']; rw [mul_add, ← mul_assoc, Side.sign_sq, one_mul]
              linarith
            exact hno_between |m - x| (Or.inr ⟨m, hm_mem, rfl⟩) ⟨hmx_abs.symm ▸ hmx_pos, hmx_le⟩
          rw [List.get_eq_getElem] at hiff
          simp [hiff]
        rw [hcum1, hcum2]
        have hr'0 : r' ≠ 0 := fun h0 => hr1_not (Or.inl (Or.inl (Or.inl (show r1 = 0 by rw [← hr'abs, h0, abs_zero]))))
        have hr'B : r' + x ∉ (c.w.breaks : Set ℝ) := fun hm =>
          hr1_not (Or.inl (Or.inr ⟨r' + x, hm, by dsimp only; rw [add_sub_cancel_right, hr'abs]⟩))
        have hr'M1 : r' ∉ (c.w.atNewRoot k x).marks := fun hm =>
          hr1_not (Or.inl (Or.inl (Or.inr ⟨r', hm, hr'abs⟩)))
        have hr'M2 : r' + x ∉ c.w.marks := fun hm =>
          hr1_not (Or.inr ⟨r' + x, hm, by dsimp only; rw [add_sub_cancel_right, hr'abs]⟩)
        have hH : (c.w.atNewRoot k x).heights k r' = c.w.heights k (r' + x) :=
          heights_atNewRoot_eq hk c.w x r' hr'0 hr'B
        have hlam_ne : lam k ≠ 0 := (InteractingSLE.Sec4.sleLambda_pos hk.1).ne'
        rw [N7_3Pocket.heights_of_unmarked_cum hwok'.1 k hr'M1, N7_3Pocket.heights_of_unmarked_cum hwok.1 k hr'M2] at hH
        cases d_side
        · have h1 : r' < 0 := by dsimp only [r']; simp [Side.sign]; linarith
          have h2 : r' + x < 0 := by have : 0 < (-1 : ℝ) * (r' + x) := hrx_pos; linarith
          rw [if_pos h1, if_pos h2, hr'abs] at hH
          exact add_left_cancel (mul_left_cancel₀ (neg_ne_zero.2 hlam_ne) hH)
        · have h1 : 0 < r' := by dsimp only [r']; simp [Side.sign]; linarith
          have h2 : 0 < r' + x := by simpa [Side.sign] using hrx_pos
          rw [if_neg (not_lt.2 h1.le), if_neg (not_lt.2 h2.le), hr'abs] at hH
          exact add_left_cancel (mul_left_cancel₀ hlam_ne hH)
      refine ⟨y_star - x, fun z => α (z + (x : ℂ)), ⟨Or.inr hy'_opp, fun hc => (hjoin_not_const hc).elim⟩,
        hcont.comp (N5_2.continuous_translate _).continuousOn (fun _ hz => N5_2L.translate_closure (by simp) hz),
        fun _ hz => hmaps (N5_2L.translate_closure (by simp) hz),
        ?_, ?_, ?_, by change c.chart (OnePoint.map (fun z => z + (x : ℂ)) pole) = pole; exact hpole,
        by change c.chart (pt (((y_star - x : ℝ) : ℂ) + (x : ℂ))) = pt 0; rw [← Complex.ofReal_add, sub_add_cancel]; exact h0_eq,
        fun r hr => by
          have hsub : s.opp.sign * ((r + x) - y_star) > 0 := by
            have : (r + x) - y_star = r - (y_star - x) := by ring
            rwa [this]
          simpa [translate, atInfinity, pt, realPt, ← Complex.ofReal_add] using hopp_ray (r + x) hsub,
        fun r hr => by
          have hsub : s.opp.sign * ((r + x) - y_star) > 0 := by
            have : (r + x) - y_star = r - (y_star - x) := by ring
            rwa [this]
          have hr_opp : r ∈ s.opp.ray := by
            show 0 < s.opp.sign * r; rw [mul_sub] at hr; linarith [show 0 < s.opp.sign * (y_star - x) from hy'_opp]
          have hrx_opp : r + x ∈ s.opp.ray := by
            show 0 < s.opp.sign * (r + x); rw [mul_sub] at hsub
            have hy0 : 0 ≤ s.opp.sign * y_star := by rcases hy_star.1 with rfl | h; simp; exact h.le
            linarith
          rw [hcum_shift_eq s.opp r hr_opp hrx_opp]; exact hopp_cum (r + x) hsub,
        fun r hr => by
          have hrx : 0 < s.sign * (r + x) := by rw [mul_add]; exact add_pos hr hx_ray
          simpa [translate, atInfinity, pt, realPt, ← Complex.ofReal_add] using hs_ray (r + x) hrx,
        Set.disjoint_left.2 (fun z ⟨_, ⟨r, hrr, rfl⟩, hzr⟩ hz => by
          -- `c.chart (realPt (r + x))` lies strictly beyond `d.finish = c.chart (realPt x)` on `s.physicalRay`!
          rw [N7_3Pocket.trace_join (hfin_c.trans hd_start.symm)] at hz
          rcases hz with hz1 | hz2
          · have hrx : r + x ∈ s.ray := by show 0 < s.sign * (r + x); rw [mul_add]; exact add_pos hrr hx_ray
            exact Set.disjoint_left.1 hs_disj ⟨realPt (r + x), ⟨r + x, hrx, rfl⟩,
              by simpa [translate, atInfinity, pt, realPt, ← Complex.ofReal_add] using hzr⟩ hz1
          · rw [hd_raw, N4_1.trace_ofRaw] at hz2
            obtain ⟨u, htz⟩ := hz2
            -- `u * x` has `s.sign * (u * x) ≤ s.sign * x < s.sign * (r + x)`!
            have hrx : r + x ∈ s.ray := by show 0 < s.sign * (r + x); rw [mul_add]; exact add_pos hrr hx_ray
            rcases eq_or_lt_of_le u.2.1 with hu0 | hu0
            · have hueq : u = 0 := Subtype.ext hu0.symm; subst hueq
              have h0 : pLine 0 = c.past.finish := by
                rw [hfin_c]; simp [pLine, N17_2Chart.comp, N42_1RecordOperations.rawLine, realPt]
              exact Set.disjoint_left.1 hs_disj ⟨realPt (r + x), ⟨r + x, hrx, rfl⟩,
                by simpa [translate, atInfinity, pt, realPt, ← Complex.ofReal_add] using hzr⟩
                (by rw [← htz, h0]; exact ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩)
            · have hne_re : s.sign * (value (c.chart (realPt ((u : ℝ) * x)))).re ≠
                  s.sign * (value (c.chart (realPt (r + x)))).re := by
                have hr_pos : 0 < s.sign * r := hrr
                have h1' : (u : ℝ) * x = s.sign * ((u : ℝ) * |x|) := by (conv_lhs => rw [← hx_sign]); ring
                have h2' : r + x = s.sign * (s.sign * r + |x|) := by
                  rw [mul_add, ← mul_assoc, Side.sign_sq, one_mul, hx_sign]
                rw [h1', h2']
                exact (hs_mono (mul_pos hu0 hx_abs_pos) (add_pos hr_pos hx_abs_pos) (by nlinarith [u.2.2])).ne
              have heq_pt : c.chart (realPt ((u : ℝ) * x)) = c.chart (realPt (r + x)) := by
                have h1 : pLine u = c.chart (realPt ((u : ℝ) * x)) := rfl
                have h2 : (c.chart ∘ translate x) (realPt r) = c.chart (realPt (r + x)) := by
                  simp [translate, atInfinity, pt, realPt, ← Complex.ofReal_add]
                exact h1.symm.trans (htz.trans (hzr.symm.trans h2))
              exact hne_re (by rw [heq_pt])),
        fun t₁ h1 t₂ h2 h12 => by
          have h1' : s.sign * t₁ + x = s.sign * (t₁ + |x|) := by (conv_lhs => rw [← hx_sign]); ring
          have h2' : s.sign * t₂ + x = s.sign * (t₂ + |x|) := by (conv_lhs => rw [← hx_sign]); ring
          have hpt1 : (c.chart ∘ translate (x : ℂ)) (realPt (s.sign * t₁)) = c.chart (realPt (s.sign * (t₁ + |x|))) := by
            show c.chart (pt (((s.sign * t₁ : ℝ) : ℂ) + (x : ℂ))) = c.chart (pt (((s.sign * (t₁ + |x|) : ℝ) : ℂ)))
            rw [← Complex.ofReal_add, h1']
          have hpt2 : (c.chart ∘ translate (x : ℂ)) (realPt (s.sign * t₂)) = c.chart (realPt (s.sign * (t₂ + |x|))) := by
            show c.chart (pt (((s.sign * t₂ : ℝ) : ℂ) + (x : ℂ))) = c.chart (pt (((s.sign * (t₂ + |x|) : ℝ) : ℂ)))
            rw [← Complex.ofReal_add, h2']
          dsimp only; rw [hpt1, hpt2]
          exact hs_mono (add_pos h1 hx_abs_pos) (add_pos h2 hx_abs_pos) (show t₁ + |x| < t₂ + |x| by linarith),
        fun r hr hnot => by
          have hrx : r + x ∈ s.ray := by show 0 < s.sign * (r + x); rw [mul_add]; exact add_pos hr hx_ray
          have hnot' : |(value (c.chart (realPt (r + x)))).re| ∉ u.steps.map Prod.fst := by
            simpa [translate, atInfinity, pt, realPt, ← Complex.ofReal_add] using hnot
          rw [hcum_shift_eq s r hr hrx]
          simpa [translate, atInfinity, pt, realPt, ← Complex.ofReal_add] using hs_cum (r + x) hrx hnot',
        fun r hr1 hr2 => by
          -- Split `r + x` into `(0, x)` on `s.ray` (new connector `d`), `r + x = 0`, or `(0, y_star)` on `s.opp.ray` (old `c.past`)!
          have hpt_tr : (c.chart ∘ translate x) (realPt r) = c.chart (realPt (r + x)) := by
            simp [translate, atInfinity, pt, realPt, ← Complex.ofReal_add]
          have hheight_at : ∀ z : ℝ, z ≠ 0 → z ∉ (c.w.atNewRoot k x).marks → z + x ∉ (c.w.breaks : Set ℝ) →
              (c.w.atNewRoot k x).heights k z = c.w.heights k (z + x) := fun z hz0 _ hzB =>
            heights_atNewRoot_eq hk c.w x z hz0 hzB
          have hr_opp_pos : 0 < s.opp.sign * r := hr1
          have hr0 : r ≠ 0 := fun h0 => by rw [h0, mul_zero] at hr1; exact lt_irrefl 0 hr1
          have hrx_lt : s.opp.sign * (r + x) < s.opp.sign * y_star := by
            have hr2' : s.opp.sign * r < s.opp.sign * (y_star - x) := hr2
            have h1 : s.opp.sign * (y_star - x) = s.opp.sign * y_star - s.opp.sign * x := mul_sub _ _ _
            have h2 : s.opp.sign * (r + x) = s.opp.sign * r + s.opp.sign * x := mul_add _ _ _
            linarith
          rcases lt_trichotomy (s.opp.sign * (r + x)) 0 with hnew | hzero | hold
          · -- Subcase 1: `r + x ∈ s.ray` with `0 < s.sign * (r + x) < s.sign * x` (strictly inside new connector `d`!)
            have hrx_s : 0 < s.sign * (r + x) := by rw [Side.opp_sign, neg_mul] at hnew; linarith
            have ht_mem : (r + x) / x ∈ Ioo (0 : ℝ) 1 := by
              have h1 : (r + x) / x = (s.sign * (r + x)) / (s.sign * x) := by
                rw [mul_div_mul_left _ _ (by cases s <;> simp [Side.sign])]
              rw [h1]; refine ⟨div_pos hrx_s hx_ray, (div_lt_one hx_ray).2 ?_⟩
              have : s.sign * r < 0 := by rw [Side.opp_sign, neg_mul] at hr1; linarith
              rw [mul_add]; linarith
            have hmem_d : (c.chart ∘ translate x) (realPt r) ∈ d.trace := by
              have hx0 : x ≠ 0 := fun h0 => by rw [h0] at hx_ray; simp [Side.ray] at hx_ray
              have hlp_cl : (linePiece 0 x).trace ⊆ closure half := by
                rintro _ ⟨t, _, rfl⟩; simp [linePiece, N4_5J.realPt_mem_closure]
              rw [hpt_tr, show d = (linePiece 0 x).map c.chart from rfl,
                N7_3Base.curve_trace_map isClosed_closure.isCompact hcont hlp_cl]
              exact ⟨realPt (r + x), ⟨(r + x) / x, ⟨ht_mem.1.le, ht_mem.2.le⟩,
                by simp [linePiece, div_mul_cancel₀ _ hx0]⟩, rfl⟩
            have hnbhd_ray : ∀ᶠ y in 𝓝 r, (c.chart ∘ translate x) (realPt y) ∈ s.physicalRay := by
              have hopen : ∀ᶠ y in 𝓝 r, 0 < s.sign * (y + x) :=
                (continuous_const.mul (continuous_id.add continuous_const)).continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds hrx_s)
              filter_upwards [hopen] with y hy
              simpa [translate, atInfinity, pt, realPt, ← Complex.ofReal_add] using hs_ray (y + x) hy
            refine ⟨by rw [N7_3Pocket.trace_join (hfin_c.trans hd_start.symm)]; exact Or.inr hmem_d,
              fun _ => hnbhd_ray.self_of_nhds,
              fun hrm _ _ => ?_, fun _ hnot => (hnot hnbhd_ray).elim⟩
            -- On `(0, x)`, `c.w` has NO sites (so `r + x ∉ c.w.breaks`) and `c.w.cum s |r + x| = c.w.cum s 0`,
            -- while `u.val |(value (c.chart (realPt (r + x)))).re| = c.w.cum s 0 + 2` by `hval_const`!
            have hnot_B : r + x ∉ (c.w.breaks : Set ℝ) := by
              intro hb
              have hrx0 : r + x ≠ 0 := fun h0 => by rw [h0, mul_zero] at hrx_s; exact lt_irrefl 0 hrx_s
              rcases Finset.mem_insert.1 hb with h0 | hmemL
              · exact hrx0 h0
              · obtain ⟨p, hp, hpx⟩ := List.mem_map.1 (List.mem_toFinset.1 hmemL)
                rcases List.mem_append.1 hp with hL | hR
                · obtain ⟨i, hi⟩ := List.mem_iff_get.1 hL
                  have hle : r + x ≤ 0 := hpx ▸ (congrArg Prod.fst hi) ▸ hwok.1.2.1 i
                  cases s
                  · have hsite : r + x ∈ c.w.sites .left ∩ Side.left.ray := ⟨⟨p.2, by rwa [← hpx]⟩, hrx_s⟩
                    have hle_inf : |x| ≤ |r + x| := by
                      have habs_x : |x| = sInf (abs '' (c.w.sites .left ∩ Side.left.ray)) := by
                        have hpos : 0 < sInf (abs '' (c.w.sites .left ∩ Side.left.ray)) := by
                          have : 0 < (-1 : ℝ) * x := hx_ray; dsimp only [x] at this; simp [Side.sign] at this; linarith
                        dsimp only [x]; rw [abs_mul, Side.abs_sign, one_mul, abs_of_pos hpos]
                      rw [habs_x]
                      exact csInf_le ((N7_3Base.finite_sites .left c.w).subset Set.inter_subset_left |>.image _).bddBelow ⟨r + x, hsite, rfl⟩
                    have h1 : |x| = -x := abs_of_neg (by have : 0 < (-1 : ℝ) * x := hx_ray; linarith)
                    have h2 : |r + x| = -(r + x) := abs_of_neg (by have : 0 < (-1 : ℝ) * (r + x) := hrx_s; linarith)
                    have h3 : 0 < r := by simpa [Side.opp, Side.sign] using hr1
                    linarith
                  · have hpos : 0 < r + x := by have : 0 < (1 : ℝ) * (r + x) := hrx_s; linarith
                    linarith
                · obtain ⟨j, hj⟩ := List.mem_iff_get.1 hR
                  have hge : 0 ≤ r + x := hpx ▸ (congrArg Prod.fst hj) ▸ hwok.1.2.2.2 j
                  cases s
                  · have hneg : r + x < 0 := by have : 0 < (-1 : ℝ) * (r + x) := hrx_s; linarith
                    linarith
                  · have hsite : r + x ∈ c.w.sites .right ∩ Side.right.ray := ⟨⟨p.2, by rwa [← hpx]⟩, hrx_s⟩
                    have hle_inf : |x| ≤ |r + x| := by
                      have habs_x : |x| = sInf (abs '' (c.w.sites .right ∩ Side.right.ray)) := by
                        have hpos : 0 < sInf (abs '' (c.w.sites .right ∩ Side.right.ray)) := by
                          have : 0 < (1 : ℝ) * x := hx_ray; dsimp only [x] at this; simp [Side.sign] at this; linarith
                        dsimp only [x]; rw [abs_mul, Side.abs_sign, one_mul, abs_of_pos hpos]
                      rw [habs_x]
                      exact csInf_le ((N7_3Base.finite_sites .right c.w).subset Set.inter_subset_left |>.image _).bddBelow ⟨r + x, hsite, rfl⟩
                    have h1 : |x| = x := abs_of_pos (by have : 0 < (1 : ℝ) * x := hx_ray; linarith)
                    have h2 : |r + x| = r + x := abs_of_pos (by have : 0 < (1 : ℝ) * (r + x) := hrx_s; linarith)
                    have h3 : r < 0 := by have : 0 < (-1 : ℝ) * r := hr1; linarith
                    linarith
            have hnot_M : r + x ∉ c.w.marks := fun hm => hnot_B (by
              rcases hm with h0 | (⟨i, hi⟩ | ⟨j, hj⟩)
              · rw [h0]; exact Finset.mem_insert_self 0 _
              · exact Finset.mem_insert_of_mem (List.mem_toFinset.2 (List.mem_map.2
                  ⟨c.w.left.get i, List.mem_append_left _ (List.get_mem _ _), hi.symm⟩))
              · exact Finset.mem_insert_of_mem (List.mem_toFinset.2 (List.mem_map.2
                  ⟨c.w.right.get j, List.mem_append_right _ (List.get_mem _ _), hj.symm⟩)))
            rw [hheight_at r hr0 hrm hnot_B, N7_3Pocket.heights_of_unmarked_cum hwok.1 k hnot_M]
            have hvc := hval_const ((r + x) / x) ht_mem
            have hd_at : d.run ((r + x) / x) = (c.chart ∘ translate x) (realPt r) := by
              have hx0 : x ≠ 0 := fun h0 => by rw [h0] at hx_ray; simp [Side.ray] at hx_ray
              have hlp_cl : (linePiece 0 x).trace ⊆ closure half := by
                rintro _ ⟨t, _, rfl⟩; simp [linePiece, N4_5J.realPt_mem_closure]
              rw [hpt_tr, show d = (linePiece 0 x).map c.chart from rfl,
                N17_2Chart.map_eq isClosed_closure.isCompact hlp_cl hcont,
                N61_1.run_of_mem ⟨ht_mem.1.le, ht_mem.2.le⟩]
              change c.chart ((linePiece 0 x).rep ⟨(r + x) / x, ⟨ht_mem.1.le, ht_mem.2.le⟩⟩) = _
              rw [← N1_2.run_eq_rep (linePiece 0 x) ⟨(r + x) / x, ⟨ht_mem.1.le, ht_mem.2.le⟩⟩]
              simp [linePiece, div_mul_cancel₀ _ hx0]
            rw [hd_at] at hvc
            have hcum_r : c.w.cum s |r + x| = c.w.cum s 0 := by
              have hlt_x : |r + x| < |x| := by
                have h1 : |x| = s.sign * x := by
                  cases s
                  · rw [abs_of_neg (by have : 0 < (-1 : ℝ) * x := hx_ray; linarith)]; simp [Side.sign]
                  · rw [abs_of_pos (by have : 0 < (1 : ℝ) * x := hx_ray; linarith)]; simp [Side.sign]
                have h2 : |r + x| = s.sign * (r + x) := by
                  cases s
                  · rw [abs_of_neg (by have : 0 < (-1 : ℝ) * (r + x) := hrx_s; linarith)]; simp [Side.sign]
                  · rw [abs_of_pos (by have : 0 < (1 : ℝ) * (r + x) := hrx_s; linarith)]; simp [Side.sign]
                have h3 : s.sign * r < 0 := by rw [Side.opp_sign, neg_mul] at hr1; linarith
                rw [h1, h2, mul_add]; linarith
              have habs_x : |x| = sInf (abs '' (c.w.sites s ∩ s.ray)) := by
                have hpos : 0 < sInf (abs '' (c.w.sites s ∩ s.ray)) := by
                  have : 0 < s.sign * x := hx_ray; dsimp only [x] at this; rw [← mul_assoc, Side.sign_sq, one_mul] at this; exact this
                dsimp only [x]; rw [abs_mul, Side.abs_sign, one_mul, abs_of_pos hpos]
              unfold Word.cum; refine Finset.sum_congr rfl fun i _ => ?_
              have hiff : |((c.w.atSide s).get i).1| ≤ |r + x| ↔ |((c.w.atSide s).get i).1| ≤ 0 := by
                refine ⟨fun hle => ?_, fun hle => hle.trans (abs_nonneg _)⟩
                by_contra hpos; push_neg at hpos
                have hm_pos : ((c.w.atSide s).get i).1 ∈ s.ray := by
                  cases s
                  · have hle0 := hwok.1.2.1 i
                    have hne0 : c.w.xL i ≠ 0 := fun h0 => by simp [h0] at hpos
                    show 0 < (-1 : ℝ) * c.w.xL i; linarith [lt_of_le_of_ne hle0 hne0]
                  · have hge0 := hwok.1.2.2.2 i
                    have hne0 : c.w.xR i ≠ 0 := fun h0 => by simp [h0] at hpos
                    show 0 < (1 : ℝ) * c.w.xR i; linarith [lt_of_le_of_ne hge0 hne0.symm]
                have hm_site : ((c.w.atSide s).get i).1 ∈ c.w.sites s ∩ s.ray :=
                  ⟨⟨((c.w.atSide s).get i).2, List.get_mem _ _⟩, hm_pos⟩
                have hinf_le : |x| ≤ |((c.w.atSide s).get i).1| := by
                  rw [habs_x]
                  exact csInf_le ((N7_3Base.finite_sites s c.w).subset Set.inter_subset_left |>.image _).bddBelow ⟨_, hm_site, rfl⟩
                linarith
              simp [hiff]
            cases s
            · have hneg : r + x < 0 := by have : 0 < (-1 : ℝ) * (r + x) := hrx_s; linarith
              rw [if_pos hneg, hcum_r, hvc]; simp [Side.sign]; ring
            · have hpos : 0 < r + x := by have : 0 < (1 : ℝ) * (r + x) := hrx_s; linarith
              rw [if_neg (not_lt.2 hpos.le), hcum_r, hvc]; simp [Side.sign]; ring
          · -- Subcase 2: `r + x = 0` (`r = -x`): `(c.chart ∘ translate x) (realPt r) = c.chart (pt 0) = c.past.finish ∈ c.past.trace`!
            have hrx0 : r + x = 0 := by cases s <;> simp only [Side.opp, Side.sign] at hzero <;> linarith
            have hmem_tr : (c.chart ∘ translate x) (realPt r) ∈ (c.past.join d).trace := by
              rw [hpt_tr, hrx0, N7_3Pocket.trace_join (hfin_c.trans hd_start.symm)]
              exact Or.inl (hfin_c ▸ ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩)
            have h0_cont_ray : (∀ᶠ z in 𝓝[≠] r, (c.chart ∘ translate x) (realPt z) ∈ s.physicalRay) →
                (c.chart ∘ translate x) (realPt r) ∈ s.physicalRay := fun _ => by
              rw [hpt_tr, hrx0, show realPt 0 = pt 0 from rfl]
              have hcl : c.chart (pt 0) ∈ closure s.physicalRay := by
                have hseq : Tendsto (fun n : ℕ => c.chart (realPt (s.sign * (1 / ((n : ℝ) + 1))))) atTop (𝓝 (c.chart (pt 0))) := by
                  have ht : Tendsto (fun n : ℕ => realPt (s.sign * (1 / ((n : ℝ) + 1)))) atTop (𝓝[closure half] (pt 0)) := by
                    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => N4_5J.realPt_mem_closure _⟩
                    have h1 : Tendsto (fun n : ℕ => s.sign * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
                      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul s.sign
                    simpa [realPt, pt, Function.comp] using (OnePoint.continuous_coe.comp Complex.continuous_ofReal).continuousAt.tendsto.comp h1
                  exact (hcont _ (N4_5J.realPt_mem_closure 0)).tendsto.comp ht
                exact mem_closure_of_tendsto hseq (Eventually.of_forall fun n => hs_ray _ (by
                  show 0 < s.sign * (s.sign * (1 / ((n : ℝ) + 1)))
                  rw [← mul_assoc, Side.sign_sq, one_mul]; positivity))
              have hys_pos : 0 < s.opp.sign * y_star := by rwa [hzero] at hrx_lt
              have hne_p : c.chart (pt 0) ≠ pole := hgeom.finite_on_cl hnd 0 (by simp)
              have hne_0 : c.chart (pt 0) ≠ pt 0 := fun h0 => by
                rcases hpc.simple with hconst | hsimp
                · have := hy_star.2 hconst; rw [this, mul_zero] at hys_pos; exact lt_irrefl 0 hys_pos
                · exact zero_ne_one (hsimp unitInterval.zero_mem unitInterval.one_mem (hpc.start_eq.trans (hfin_c.trans h0).symm))
              have hv := (N17_2Chart.pt_value hne_p).symm
              have him0 : (value (c.chart (pt 0))).im = 0 := by
                have hcl' : value (c.chart (pt 0)) ∈ closure {z : ℂ | z.im = 0 ∧ 0 < s.sign * z.re} := by
                  rw [Metric.mem_closure_iff]; intro ε hε
                  have hpre := (N4_5.continuousAt_value hne_p).preimage_mem_nhds (Metric.ball_mem_nhds _ hε)
                  obtain ⟨w, hw1, ⟨a, har, rfl⟩⟩ := mem_closure_iff_nhds.1 hcl _ hpre
                  refine ⟨(a : ℂ), ⟨by simp, by simpa [Side.ray] using har⟩, ?_⟩
                  simpa [realPt, value, pt, dist_comm] using hw1
                exact (isClosed_eq Complex.continuous_im continuous_const).closure_subset_iff.2 (fun z hz => hz.1) hcl'
              have hre_ge : 0 ≤ s.sign * (value (c.chart (pt 0))).re := by
                have hcl_re : IsClosed {z : Sph | z = pole ∨ 0 ≤ s.sign * (value z).re} := by
                  rw [← isOpen_compl_iff]; refine isOpen_iff_mem_nhds.2 fun z hz => ?_
                  simp only [mem_compl_iff, mem_setOf_eq, not_or, not_le] at hz
                  exact Filter.inter_mem (isOpen_ne.mem_nhds hz.1)
                    (((continuous_const.mul Complex.continuous_re).continuousAt.comp
                      (N4_5.continuousAt_value hz.1)).preimage_mem_nhds (isOpen_Iio.mem_nhds hz.2))
                exact (hcl_re.closure_subset_iff.2 (fun z (hz : z ∈ s.physicalRay) => by
                  obtain ⟨a, har, hza⟩ := hz
                  exact Or.inr (by rw [← hza]; have ha' : 0 < s.sign * a := har; simpa [realPt, value, pt] using ha'.le)) hcl).resolve_left hne_p
              have hre_ne : (value (c.chart (pt 0))).re ≠ 0 := fun h0 => hne_0 (hv.trans (congrArg pt (Complex.ext h0 him0)))
              have hre_pos : 0 < s.sign * (value (c.chart (pt 0))).re :=
                lt_of_le_of_ne hre_ge fun h0 => hre_ne (by cases s <;> simp [Side.sign] at h0 <;> linarith)
              exact ⟨(value (c.chart (pt 0))).re, hre_pos, (congrArg pt (Complex.ext rfl (by simp [him0]))).trans hv⟩
            refine ⟨hmem_tr, h0_cont_ray, fun hrm horig _ => ?_, fun hrm hnot => ?_⟩
            · -- Since `r ∉ marks`, `(c.w.atNewRoot k x).heights k` is locally constant around `r`;
              -- evaluate at `r' = r + s.sign * ε` (inside `(0, x)`!) using `hval_const` + right-continuity of `u.val`!
              have hloc_c : ∀ᶠ y in 𝓝 r, (c.w.atNewRoot k x).heights k y = (c.w.atNewRoot k x).heights k r := by
                have ho : IsOpen (univ \ (c.w.atNewRoot k x).marks) := by
                rw [Set.diff_eq_compl_inter, Set.inter_univ]; exact (N4_5J.marks_fin _).isClosed.isOpen_compl
                obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 ho r ⟨trivial, hrm⟩
                filter_upwards [Metric.ball_mem_nhds r (lt_min hδ (abs_pos.2 hr0))] with y hy
                have hym : y ∉ (c.w.atNewRoot k x).marks := (hball (Metric.ball_subset_ball (min_le_left _ _) hy)).2
                have hy0 : y ≠ 0 := fun h0 => by
                  have := Metric.mem_ball.1 hy; rw [h0, Real.dist_eq, zero_sub, abs_neg] at this
                  exact (not_le.2 (this.trans_le (min_le_right _ _))) le_rfl
                have hsame : y < 0 ↔ r < 0 := by
                  have h2 := (Metric.mem_ball.1 hy).trans_le (min_le_right _ _); rw [Real.dist_eq] at h2
                  rcases lt_or_gt_of_ne hr0 with hn | hp
                  · rw [abs_of_neg hn] at h2; constructor <;> intro _ <;> linarith [(abs_lt.1 h2).1, (abs_lt.1 h2).2]
                  · rw [abs_of_pos hp] at h2; constructor <;> intro _ <;> linarith [(abs_lt.1 h2).1, (abs_lt.1 h2).2]
                rw [N7_3Pocket.heights_of_unmarked_cum hwok'.1 k hym, N7_3Pocket.heights_of_unmarked_cum hwok'.1 k hrm]
                simp only [hsame]; congr 2; unfold Word.cum; congr 1; refine Finset.sum_congr rfl fun i _ => ?_
                have hiff : |(((c.w.atNewRoot k x).atSide (if r < 0 then .left else .right)).get i).1| ≤ |y| ↔
                    |(((c.w.atNewRoot k x).atSide (if r < 0 then .left else .right)).get i).1| ≤ |r| := by
                  set am := (((c.w.atNewRoot k x).atSide (if r < 0 then .left else .right)).get i).1
                  have ham_out : am ∉ Metric.ball r δ := fun h => (hball h).2 (by
                    split_ifs; exact Or.inr (Or.inl ⟨i, rfl⟩); exact Or.inr (Or.inr ⟨i, rfl⟩))
                  have hyin : |y - r| < δ := by have := (Metric.mem_ball.1 hy).trans_le (min_le_left _ _); rwa [Real.dist_eq] at this
                  by_cases ham0 : am = 0
                  · simp [ham0]
                  · constructor <;> intro hle <;> by_contra hgt <;> push_neg at hgt <;>
                    apply ham_out <;> rw [Metric.mem_ball, Real.dist_eq] <;>
                    (by_cases hrn : r < 0
                     · have hamn : am < 0 := lt_of_le_of_ne (by simpa [hrn] using hwok'.1.2.1 i) ham0
                       have hyn : y < 0 := hsame.2 hrn
                       rw [abs_of_neg hamn, abs_of_neg hyn] at hle hgt; rw [abs_of_neg hamn, abs_of_neg hrn] at hle hgt
                       rw [abs_lt]; constructor <;> linarith [(abs_lt.1 hyin).1, (abs_lt.1 hyin).2]
                     · have hrp : 0 < r := lt_of_le_of_ne (not_lt.1 hrn) hr0.symm
                       have hamp : 0 < am := lt_of_le_of_ne (by simpa [hrn] using hwok'.1.2.2.2 i) (Ne.symm ham0)
                       have hyp : 0 < y := lt_of_le_of_ne (not_lt.1 (mt hsame.1 hrn)) hy0.symm
                       rw [abs_of_pos hamp, abs_of_pos hyp] at hle hgt; rw [abs_of_pos hamp, abs_of_pos hrp] at hle hgt
                       rw [abs_lt]; constructor <;> linarith [(abs_lt.1 hyin).1, (abs_lt.1 hyin).2])
                simp [hiff]
              obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hloc_c
              let ε := min (δ / 2) (|x| / 2)
              have hε : 0 < ε := lt_min (by positivity) (by positivity)
              let y := r + s.sign * ε
              have hyx : y + x = s.sign * ε := by dsimp only [y]; rw [add_right_comm, hrx0, zero_add]
              have hy_in : dist y r < δ := by
                rw [Real.dist_eq]; dsimp only [y]; rw [add_sub_cancel_left, abs_mul, Side.abs_sign, one_mul, abs_of_pos hε]
                exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
              have hy_opp : 0 < s.opp.sign * y := by
                have : s.opp.sign * r = |x| := by
                  have hrx0' : r = -x := by linarith
                  rw [hrx0', mul_neg, Side.opp_sign, neg_mul, neg_neg]
                  cases s
                  · rw [abs_of_neg (by have : 0 < (-1 : ℝ) * x := hx_ray; linarith)]; simp [Side.sign]
                  · rw [abs_of_pos (by have : 0 < (1 : ℝ) * x := hx_ray; linarith)]; simp [Side.sign]
                have : s.opp.sign * y = |x| - ε := by
                  dsimp only [y]; rw [mul_add, this, ← mul_assoc, Side.opp_sign, neg_mul, Side.sign_sq]; ring
                linarith [min_le_right (δ / 2) (|x| / 2)]
              have hy_not_B : y + x ∉ (c.w.breaks : Set ℝ) := by
                rw [hyx]; intro hb
                have hε0 : s.sign * ε ≠ 0 := by cases s <;> simp [Side.sign] <;> linarith
                rcases Finset.mem_insert.1 hb with h0 | hmemL
                · exact hε0 h0
                · obtain ⟨p, hp, hpx⟩ := List.mem_map.1 (List.mem_toFinset.1 hmemL)
                  have hsr : s.sign * ε ∈ s.ray := by show 0 < s.sign * (s.sign * ε); rw [← mul_assoc, Side.sign_sq, one_mul]; exact hε
                  have habs_x : |x| = sInf (abs '' (c.w.sites s ∩ s.ray)) := by
                    have hpos : 0 < sInf (abs '' (c.w.sites s ∩ s.ray)) := by
                      have : 0 < s.sign * x := hx_ray; dsimp only [x] at this; rw [← mul_assoc, Side.sign_sq, one_mul] at this; exact this
                    dsimp only [x]; rw [abs_mul, Side.abs_sign, one_mul, abs_of_pos hpos]
                  have hsite : s.sign * ε ∈ c.w.sites s ∩ s.ray := by
                    refine ⟨?_, hsr⟩
                    rcases List.mem_append.1 hp with hL | hR
                    · obtain ⟨i, hi⟩ := List.mem_iff_get.1 hL
                      have hle : s.sign * ε ≤ 0 := hpx ▸ (congrArg Prod.fst hi) ▸ hwok.1.2.1 i
                      cases s; exact ⟨p.2, by rwa [← hpx]⟩; simp [Side.sign] at hle; linarith
                    · obtain ⟨j, hj⟩ := List.mem_iff_get.1 hR
                      have hge : 0 ≤ s.sign * ε := hpx ▸ (congrArg Prod.fst hj) ▸ hwok.1.2.2.2 j
                      cases s; simp [Side.sign] at hge; linarith; exact ⟨p.2, by rwa [← hpx]⟩
                  have hle_inf : |x| ≤ |s.sign * ε| := by
                    rw [habs_x]; exact csInf_le ((N7_3Base.finite_sites s c.w).subset Set.inter_subset_left |>.image _).bddBelow ⟨_, hsite, rfl⟩
                  have habs_e : |s.sign * ε| = ε := by rw [abs_mul, Side.abs_sign, one_mul, abs_of_pos hε]
                  rw [habs_e] at hle_inf
                  linarith [min_le_right (δ / 2) (|x| / 2)]
              have hy_not_M : y + x ∉ c.w.marks := fun hm => hy_not_B (by
                rcases hm with h0 | (⟨i, hi⟩ | ⟨j, hj⟩)
                · rw [h0]; exact Finset.mem_insert_self 0 _
                · exact Finset.mem_insert_of_mem (List.mem_toFinset.2 (List.mem_map.2
                    ⟨c.w.left.get i, List.mem_append_left _ (List.get_mem _ _), hi.symm⟩))
                · exact Finset.mem_insert_of_mem (List.mem_toFinset.2 (List.mem_map.2
                    ⟨c.w.right.get j, List.mem_append_right _ (List.get_mem _ _), hj.symm⟩)))
              have hy0 : y ≠ 0 := fun h0 => by rw [h0, mul_zero] at hy_opp; exact lt_irrefl 0 hy_opp
              have hy_h := hball hy_in
              rw [← hy_h, heights_atNewRoot_eq hk c.w x y hy0 hy_not_B,
                N7_3Pocket.heights_of_unmarked_cum hwok.1 k hy_not_M]
              have hray0 : c.chart (pt 0) ∈ s.physicalRay := by
                have := horig.self_of_nhds; rwa [hpt_tr, hrx0] at this
              have hval0 : u.val |(value (c.chart (pt 0))).re| = c.w.cum s 0 + 2 := by
                have h0eq : c.chart (pt 0) = c.chart (realPt (s.sign * 0)) := by simp [realPt]
                rw [h0eq]
                refine wall_val_eq_along_ray hcont hs_ray hs_mono hs_cum le_rfl hx_abs_pos
                  (by rw [← h0eq]; obtain ⟨a0, _, ha0⟩ := hray0; rw [← ha0]; exact OnePoint.coe_ne_infty (a0 : ℂ))
                  (by
                    obtain ⟨a0, ha0r, ha0⟩ := hray0
                    have hv : (value (c.chart (realPt (s.sign * 0)))).re = a0 := by rw [← h0eq, ← ha0]; simp [realPt, value, pt]
                    rw [hv]; cases s
                    · rw [abs_of_neg (by have : 0 < (-1 : ℝ) * a0 := ha0r; linarith)]; simp [Side.sign]
                    · rw [abs_of_pos (by simpa [Side.ray, Side.sign] using ha0r)]; simp [Side.sign])
                  (fun t ht => by
                    have habs_x : |x| = sInf (abs '' (c.w.sites s ∩ s.ray)) := by
                      have hpos : 0 < sInf (abs '' (c.w.sites s ∩ s.ray)) := by
                        have : 0 < s.sign * x := hx_ray; dsimp only [x] at this; rw [← mul_assoc, Side.sign_sq, one_mul] at this; exact this
                      dsimp only [x]; rw [abs_mul, Side.abs_sign, one_mul, abs_of_pos hpos]
                    have : c.w.cum s t = c.w.cum s 0 := by
                      unfold Word.cum; refine Finset.sum_congr rfl fun i _ => ?_
                      have hiff : |((c.w.atSide s).get i).1| ≤ t ↔ |((c.w.atSide s).get i).1| ≤ 0 := by
                        refine ⟨fun hle => ?_, fun hle => hle.trans ht.1.le⟩
                        by_contra hpos; push_neg at hpos
                        have hm_pos : ((c.w.atSide s).get i).1 ∈ s.ray := by
                          cases s
                          · have hne0 : c.w.xL i ≠ 0 := fun h0 => by simp [h0] at hpos
                            show 0 < (-1 : ℝ) * c.w.xL i; linarith [lt_of_le_of_ne (hwok.1.2.1 i) hne0]
                          · have hne0 : c.w.xR i ≠ 0 := fun h0 => by simp [h0] at hpos
                            show 0 < (1 : ℝ) * c.w.xR i; linarith [lt_of_le_of_ne (hwok.1.2.2.2 i) hne0.symm]
                        have hinf_le : |x| ≤ |((c.w.atSide s).get i).1| := by
                          rw [habs_x]; exact csInf_le ((N7_3Base.finite_sites s c.w).subset Set.inter_subset_left |>.image _).bddBelow
                            ⟨_, ⟨⟨((c.w.atSide s).get i).2, List.get_mem _ _⟩, hm_pos⟩, rfl⟩
                        linarith [ht.2]
                      simp [hiff]
                    linarith)
              have hcum_y : c.w.cum s |y + x| = c.w.cum s 0 := by
                rw [hyx, abs_mul, Side.abs_sign, one_mul, abs_of_pos hε]
                have habs_x : |x| = sInf (abs '' (c.w.sites s ∩ s.ray)) := by
                  have hpos : 0 < sInf (abs '' (c.w.sites s ∩ s.ray)) := by
                    have : 0 < s.sign * x := hx_ray; dsimp only [x] at this; rw [← mul_assoc, Side.sign_sq, one_mul] at this; exact this
                  dsimp only [x]; rw [abs_mul, Side.abs_sign, one_mul, abs_of_pos hpos]
                unfold Word.cum; refine Finset.sum_congr rfl fun i _ => ?_
                have hiff : |((c.w.atSide s).get i).1| ≤ ε ↔ |((c.w.atSide s).get i).1| ≤ 0 := by
                  refine ⟨fun hle => ?_, fun hle => hle.trans hε.le⟩
                  by_contra hpos; push_neg at hpos
                  have hm_pos : ((c.w.atSide s).get i).1 ∈ s.ray := by
                    cases s
                    · have hne0 : c.w.xL i ≠ 0 := fun h0 => by simp [h0] at hpos
                      show 0 < (-1 : ℝ) * c.w.xL i; linarith [lt_of_le_of_ne (hwok.1.2.1 i) hne0]
                    · have hne0 : c.w.xR i ≠ 0 := fun h0 => by simp [h0] at hpos
                      show 0 < (1 : ℝ) * c.w.xR i; linarith [lt_of_le_of_ne (hwok.1.2.2.2 i) hne0.symm]
                  have hinf_le : |x| ≤ |((c.w.atSide s).get i).1| := by
                    rw [habs_x]; exact csInf_le ((N7_3Base.finite_sites s c.w).subset Set.inter_subset_left |>.image _).bddBelow
                      ⟨_, ⟨⟨((c.w.atSide s).get i).2, List.get_mem _ _⟩, hm_pos⟩, rfl⟩
                  linarith [min_le_right (δ / 2) (|x| / 2)]
                simp [hiff]
              rw [show (c.chart ∘ translate x) (realPt r) = c.chart (pt 0) by rw [hpt_tr, hrx0]; rfl, hval0]
              cases s
              · have hyn : y + x < 0 := by rw [hyx]; simp [Side.sign]; linarith
                rw [if_pos hyn, hcum_y]; simp [Side.sign]; ring
              · have hyp : 0 < y + x := by rw [hyx]; simp [Side.sign]; linarith
                rw [if_neg (not_lt.2 hyp.le), hcum_y]; simp [Side.sign]; ring
            · -- `r = -x ∉ (c.w.atNewRoot k x).marks` and `¬ ∀ᶠ y in 𝓝 r, (c.chart ∘ translate x) (realPt y) ∈ s.physicalRay`!
              -- Since `r ∉ marks`, `c.w.heights k` has NO jump at `0` (`c.w.heights k 0⁻ = c.w.heights k 0⁺`)!
              -- Wait: on `0⁺` (side `s`), `c.w.heights k = s.sign * lam k * (1 + c.w.cum s 0) ≤ -s.sign * lam k`,
              -- while on `0⁻` (side `s.opp`), `c.w.heights k = s.opp.sign * lam k * (1 + c.w.cum s.opp 0) = -s.sign * lam k * (1 + c.w.cum s.opp 0)`.
              -- Since `r ∉ marks`, `(c.w.atNewRoot k x).heights` is locally constant around `r`; we evaluate at a point `y`
              -- slightly on the `s.opp`-side of `r` (`0 < s.opp.sign * (y + x) < s.opp.sign * y_star`) where `c.chart (realPt (y + x)) ∉ s.physicalRay`!
              have hloc_c : ∀ᶠ y in 𝓝 r, (c.w.atNewRoot k x).heights k y = (c.w.atNewRoot k x).heights k r := by
                have ho : IsOpen (univ \ (c.w.atNewRoot k x).marks) := by
                rw [Set.diff_eq_compl_inter, Set.inter_univ]; exact (N4_5J.marks_fin _).isClosed.isOpen_compl
                obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 ho r ⟨trivial, hrm⟩
                filter_upwards [Metric.ball_mem_nhds r (lt_min hδ (abs_pos.2 hr0))] with y hy
                have hym : y ∉ (c.w.atNewRoot k x).marks := (hball (Metric.ball_subset_ball (min_le_left _ _) hy)).2
                have hy0 : y ≠ 0 := fun h0 => by
                  have := Metric.mem_ball.1 hy; rw [h0, Real.dist_eq, zero_sub, abs_neg] at this
                  exact (not_le.2 (this.trans_le (min_le_right _ _))) le_rfl
                have hsame : y < 0 ↔ r < 0 := by
                  have h2 := (Metric.mem_ball.1 hy).trans_le (min_le_right _ _); rw [Real.dist_eq] at h2
                  rcases lt_or_gt_of_ne hr0 with hn | hp
                  · rw [abs_of_neg hn] at h2; constructor <;> intro _ <;> linarith [(abs_lt.1 h2).1, (abs_lt.1 h2).2]
                  · rw [abs_of_pos hp] at h2; constructor <;> intro _ <;> linarith [(abs_lt.1 h2).1, (abs_lt.1 h2).2]
                rw [N7_3Pocket.heights_of_unmarked_cum hwok'.1 k hym, N7_3Pocket.heights_of_unmarked_cum hwok'.1 k hrm]
                simp only [hsame]; congr 2; unfold Word.cum; congr 1; refine Finset.sum_congr rfl fun i _ => ?_
                have hiff : |(((c.w.atNewRoot k x).atSide (if r < 0 then .left else .right)).get i).1| ≤ |y| ↔
                    |(((c.w.atNewRoot k x).atSide (if r < 0 then .left else .right)).get i).1| ≤ |r| := by
                  set am := (((c.w.atNewRoot k x).atSide (if r < 0 then .left else .right)).get i).1
                  have ham_out : am ∉ Metric.ball r δ := fun h => (hball h).2 (by
                    split_ifs; exact Or.inr (Or.inl ⟨i, rfl⟩); exact Or.inr (Or.inr ⟨i, rfl⟩))
                  have hyin : |y - r| < δ := by have := (Metric.mem_ball.1 hy).trans_le (min_le_left _ _); rwa [Real.dist_eq] at this
                  by_cases ham0 : am = 0
                  · simp [ham0]
                  · constructor <;> intro hle <;> by_contra hgt <;> push_neg at hgt <;>
                    apply ham_out <;> rw [Metric.mem_ball, Real.dist_eq] <;>
                    (by_cases hrn : r < 0
                     · have hamn : am < 0 := lt_of_le_of_ne (by simpa [hrn] using hwok'.1.2.1 i) ham0
                       have hyn : y < 0 := hsame.2 hrn
                       rw [abs_of_neg hamn, abs_of_neg hyn] at hle hgt; rw [abs_of_neg hamn, abs_of_neg hrn] at hle hgt
                       rw [abs_lt]; constructor <;> linarith [(abs_lt.1 hyin).1, (abs_lt.1 hyin).2]
                     · have hrp : 0 < r := lt_of_le_of_ne (not_lt.1 hrn) hr0.symm
                       have hamp : 0 < am := lt_of_le_of_ne (by simpa [hrn] using hwok'.1.2.2.2 i) (Ne.symm ham0)
                       have hyp : 0 < y := lt_of_le_of_ne (not_lt.1 (mt hsame.1 hrn)) hy0.symm
                       rw [abs_of_pos hamp, abs_of_pos hyp] at hle hgt; rw [abs_of_pos hamp, abs_of_pos hrp] at hle hgt
                       rw [abs_lt]; constructor <;> linarith [(abs_lt.1 hyin).1, (abs_lt.1 hyin).2])
                simp [hiff]
              have hval_r : (c.w.atNewRoot k x).heights k r = -s.sign * lam k := by
                -- Since `hnot` holds, for arbitrarily small `ε > 0` there is `y` near `r` with `c.chart (realPt (y + x)) ∉ s.physicalRay`.
                -- Such `y` MUST have `s.opp.sign * (y + x) ≥ 0` (since `y + x ∈ s.ray` maps into `s.physicalRay` by `hs_ray`!).
                -- If `y + x = 0`, pick `y'` slightly further on `s.opp`: wait — since `r ∉ marks`, `c.w.heights k` has the SAME value
                -- on `0⁺` (where `= s.sign * lam k * (1 + c.w.cum s 0)`) and `0⁻` (where `= -s.sign * lam k * (1 + c.w.cum s.opp 0)`).
                -- In fact, `y` near `r` with `0 < s.opp.sign * (y + x) < s.opp.sign * y_star` exists (as `0 = s.opp.sign * (r + x) < s.opp.sign * y_star`!):
                -- if EVERY such `y` had `c.chart (realPt (y + x)) ∈ s.physicalRay` AND `c.chart (pt 0) ∈ s.physicalRay`, then `∀ᶠ y in 𝓝 r, ...`, contradicting `hnot`!
                -- Wait: what if `c.chart (pt 0) ∉ s.physicalRay` while `c.chart (realPt z) ∈ s.physicalRay` for all `z ≠ 0` near `0`?
                -- Even simpler: `y = r + s.opp.sign * ε` satisfies `0 < s.opp.sign * (y + x) < s.opp.sign * y_star`!
                -- If `c.chart (realPt z) ∈ s.physicalRay` for ALL `z` with `0 < s.opp.sign * z < δ`, then by continuity of `c.chart` at `pt 0`,
                -- `c.chart (pt 0)` lies in `closure s.physicalRay`, and since `c.chart (pt 0) = c.past.finish ∉ s.opp.physicalRay` and `≠ pole` and `≠ pt 0`
                -- (because `y_star ≠ 0` → `c.past.Simple` → `c.past.finish ≠ pt 0`), `c.chart (pt 0) ∈ s.physicalRay` TOO, contradicting `hnot`!
                have hys_pos : 0 < s.opp.sign * y_star := by rwa [hzero] at hrx_lt
                obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.eventually_nhds_iff.1 hloc_c
                have hfin_all : ((c.w.atNewRoot k x).marks ∪ ((fun z => z - x) '' (c.w.breaks : Set ℝ)) ∪
                    ((fun z => z - x) '' c.w.marks)).Finite :=
                  ((N4_5J.marks_fin _).union ((Finset.finite_toSet _).image _)).union ((N4_5J.marks_fin _).image _)
                have hex_z : ∃ z : ℝ, 0 < s.opp.sign * z ∧ s.opp.sign * z < min δ₁ (s.opp.sign * y_star) ∧
                    c.chart (realPt z) ∉ s.physicalRay := by
                  by_contra hall; push_neg at hall
                  -- Every `z` with `0 < s.opp.sign * z < min δ₁ (s.opp.sign * y_star)` has `c.chart (realPt z) ∈ s.physicalRay`,
                  -- AND every `z ∈ s.ray` has `c.chart (realPt z) ∈ s.physicalRay`!
                  -- By continuity of `c.chart` at `pt 0`, `c.chart (pt 0) ∈ closure s.physicalRay = s.physicalRay ∪ {pt 0, pole}`!
                  have h0_in_ray : c.chart (pt 0) ∈ s.physicalRay := by
                    have hcl : c.chart (pt 0) ∈ closure s.physicalRay := by
                      have hseq : Tendsto (fun n : ℕ => c.chart (realPt (s.sign * (1 / ((n : ℝ) + 1))))) atTop (𝓝 (c.chart (pt 0))) := by
                        have ht : Tendsto (fun n : ℕ => realPt (s.sign * (1 / ((n : ℝ) + 1)))) atTop (𝓝[closure half] (pt 0)) := by
                          refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => N4_5J.realPt_mem_closure _⟩
                          have h1 : Tendsto (fun n : ℕ => s.sign * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
                            simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul s.sign
                          simpa [realPt, pt, Function.comp] using (OnePoint.continuous_coe.comp Complex.continuous_ofReal).continuousAt.tendsto.comp h1
                        exact (hcont _ (N4_5J.realPt_mem_closure 0)).tendsto.comp ht
                      exact mem_closure_of_tendsto hseq (Eventually.of_forall fun n => hs_ray _ (by
                        show 0 < s.sign * (s.sign * (1 / ((n : ℝ) + 1)))
                        rw [← mul_assoc, Side.sign_sq, one_mul]; positivity))
                    have hne_p : c.chart (pt 0) ≠ pole := hgeom.finite_on_cl hnd 0 (by simp)
                    have hne_0 : c.chart (pt 0) ≠ pt 0 := fun h0 => by
                      rcases hpc.simple with hconst | hsimp
                      · have := hy_star.2 hconst; rw [this, mul_zero] at hys_pos; exact lt_irrefl 0 hys_pos
                      · exact zero_ne_one (hsimp unitInterval.zero_mem unitInterval.one_mem (hpc.start_eq.trans (hfin_c.trans h0).symm))
                    have hv := (N17_2Chart.pt_value hne_p).symm
                    have him0 : (value (c.chart (pt 0))).im = 0 := by
                      have hcl' : value (c.chart (pt 0)) ∈ closure {z : ℂ | z.im = 0 ∧ 0 < s.sign * z.re} := by
                        rw [Metric.mem_closure_iff]; intro ε hε
                        have hpre := (N4_5.continuousAt_value hne_p).preimage_mem_nhds (Metric.ball_mem_nhds _ hε)
                        obtain ⟨w, hw1, ⟨a, har, rfl⟩⟩ := mem_closure_iff_nhds.1 hcl _ hpre
                        refine ⟨(a : ℂ), ⟨by simp, by simpa [Side.ray] using har⟩, ?_⟩
                        simpa [realPt, value, pt, dist_comm] using hw1
                      have hcl_im : IsClosed {z : ℂ | z.im = 0} := isClosed_eq Complex.continuous_im continuous_const
                      exact hcl_im.closure_subset_iff.2 (fun z hz => hz.1) hcl'
                    have hre_ge : 0 ≤ s.sign * (value (c.chart (pt 0))).re := by
                      have hcl_re : IsClosed {z : Sph | z = pole ∨ 0 ≤ s.sign * (value z).re} := by
                        rw [← isOpen_compl_iff]
                        refine isOpen_iff_mem_nhds.2 fun z hz => ?_
                        simp only [mem_compl_iff, mem_setOf_eq, not_or, not_le] at hz
                        exact Filter.inter_mem (isOpen_ne.mem_nhds hz.1)
                          (((continuous_const.mul Complex.continuous_re).continuousAt.comp
                            (N4_5.continuousAt_value hz.1)).preimage_mem_nhds (isOpen_Iio.mem_nhds hz.2))
                      have := hcl_re.closure_subset_iff.2 (fun z (hz : z ∈ s.physicalRay) => by
                        obtain ⟨a, har, hza⟩ := hz
                        exact Or.inr (by rw [← hza]; have ha' : 0 < s.sign * a := har; simpa [realPt, value, pt] using ha'.le)) hcl
                      exact this.resolve_left hne_p
                    have hre_ne : (value (c.chart (pt 0))).re ≠ 0 := fun h0 =>
                      hne_0 (hv.trans (congrArg pt (Complex.ext h0 him0)))
                    have hre_pos : 0 < s.sign * (value (c.chart (pt 0))).re :=
                      lt_of_le_of_ne hre_ge fun h0 => hre_ne (by cases s <;> simp [Side.sign] at h0 <;> linarith)
                    exact ⟨(value (c.chart (pt 0))).re, hre_pos, (congrArg pt (Complex.ext rfl (by simp [him0]))).trans hv⟩
                  apply hnot
                  filter_upwards [Metric.ball_mem_nhds r (lt_min hδ₁ hys_pos)] with y hy
                  simp only [Function.comp_apply, translate, atInfinity, pt, realPt, ← Complex.ofReal_add]
                  have hyx_abs : |y + x| < min δ₁ (s.opp.sign * y_star) := by
                    have h1 := Metric.mem_ball.1 hy; rw [Real.dist_eq, show y - r = y + x by linarith] at h1; exact h1
                  rcases lt_trichotomy (s.opp.sign * (y + x)) 0 with h1 | h2 | h3
                  · exact hs_ray (y + x) (by rw [Side.opp_sign, neg_mul] at h1; linarith)
                  · have hyx0 : y + x = 0 := by cases s <;> simp only [Side.opp, Side.sign] at h2 <;> linarith
                    rw [hyx0]; exact h0_in_ray
                  · refine hall (y + x) h3 ?_
                    have : s.opp.sign * (y + x) = |y + x| := by
                      cases s
                      · rw [abs_of_pos (by simpa [Side.opp, Side.sign] using h3)]; simp [Side.opp, Side.sign]
                      · rw [abs_of_neg (by have : 0 < (-1 : ℝ) * (y + x) := h3; linarith)]; simp [Side.opp, Side.sign]
                    rwa [this]
                obtain ⟨z₀, hz₀_pos, hz₀_lt, hz₀_not⟩ := hex_z
                -- Since `c.chart` is continuous and `s.physicalRay` is closed in `Sph \ {pt 0, pole}`,
                -- Wait: `{z | c.chart (realPt z) ∉ s.physicalRay}` is NOT necessarily open, so just apply `hside_past` at `z₀`!
                -- Wait: if `z₀ ∈ c.w.marks`, since `hnot` applies at `r`, can `z₀` be picked avoiding `c.w.marks`?
                -- Even simpler: `z₀` is NOT in `∀ᶠ w in 𝓝 z₀, c.chart (realPt w) ∈ s.physicalRay` (since `c.chart (realPt z₀) ∉ s.physicalRay`)!
                -- Pick `z₁` close to `z₀` (or if `z₀ ∉ c.w.marks`, use `z₀` directly!):
                -- Wait: `c.chart (realPt z)` is in `c.past.trace` for all `0 < s.opp.sign * z < s.opp.sign * y_star`,
                -- and `s.opp.sign * z₀ < min δ₁ (s.opp.sign * y_star)`.
                -- Since `¬ ∀ᶠ w in 𝓝 z₀, c.chart (realPt w) ∈ s.physicalRay` and `c.w.marks` is finite,
                -- EITHER `z₀ ∉ c.w.marks` (apply `hside_past z₀`) OR `z₀ ∈ c.w.marks`: wait, `δ₁` can be shrunk below all marks `> 0` on `s.opp.ray`!
                let δ₂ := min δ₁ (min (s.opp.sign * y_star)
                  (if h : ((fun m => s.opp.sign * m) '' (c.w.marks ∪ (c.w.breaks : Set ℝ)) ∩ Ioi 0).Nonempty
                   then sInf ((fun m => s.opp.sign * m) '' (c.w.marks ∪ (c.w.breaks : Set ℝ)) ∩ Ioi 0) else 1))
                have hδ₂ : 0 < δ₂ := lt_min hδ₁ (lt_min hys_pos (by
                  split_ifs with hne
                  · have hF := ((N4_5J.marks_fin c.w).union (Finset.finite_toSet _)).image _ |>.subset inter_subset_left
                    exact (hF.isClosed.csInf_mem hne hF.bddBelow).2
                  · exact zero_lt_one))
                -- Repeat `hex_z` with `δ₂` so `z₀ ∉ c.w.marks` and `z₀ ∉ c.w.breaks` automatically!
                have hex_z₂ : ∃ z : ℝ, 0 < s.opp.sign * z ∧ s.opp.sign * z < δ₂ ∧ c.chart (realPt z) ∉ s.physicalRay := by
                  by_contra hall; push_neg at hall
                  have h0_in_ray : c.chart (pt 0) ∈ s.physicalRay := by
                    have hcl : c.chart (pt 0) ∈ closure s.physicalRay := by
                      have hseq : Tendsto (fun n : ℕ => c.chart (realPt (s.sign * (1 / ((n : ℝ) + 1))))) atTop (𝓝 (c.chart (pt 0))) := by
                        have ht : Tendsto (fun n : ℕ => realPt (s.sign * (1 / ((n : ℝ) + 1)))) atTop (𝓝[closure half] (pt 0)) := by
                          refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => N4_5J.realPt_mem_closure _⟩
                          have h1 : Tendsto (fun n : ℕ => s.sign * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
                            simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul s.sign
                          simpa [realPt, pt, Function.comp] using (OnePoint.continuous_coe.comp Complex.continuous_ofReal).continuousAt.tendsto.comp h1
                        exact (hcont _ (N4_5J.realPt_mem_closure 0)).tendsto.comp ht
                      exact mem_closure_of_tendsto hseq (Eventually.of_forall fun n => hs_ray _ (by
                        show 0 < s.sign * (s.sign * (1 / ((n : ℝ) + 1)))
                        rw [← mul_assoc, Side.sign_sq, one_mul]; positivity))
                    have hne_p : c.chart (pt 0) ≠ pole := hgeom.finite_on_cl hnd 0 (by simp)
                    have hne_0 : c.chart (pt 0) ≠ pt 0 := fun h0 => by
                      rcases hpc.simple with hconst | hsimp
                      · have := hy_star.2 hconst; rw [this, mul_zero] at hys_pos; exact lt_irrefl 0 hys_pos
                      · exact zero_ne_one (hsimp unitInterval.zero_mem unitInterval.one_mem (hpc.start_eq.trans (hfin_c.trans h0).symm))
                    have hv := (N17_2Chart.pt_value hne_p).symm
                    have him0 : (value (c.chart (pt 0))).im = 0 := by
                      have hcl' : value (c.chart (pt 0)) ∈ closure {z : ℂ | z.im = 0 ∧ 0 < s.sign * z.re} := by
                        rw [Metric.mem_closure_iff]; intro ε hε
                        have hpre := (N4_5.continuousAt_value hne_p).preimage_mem_nhds (Metric.ball_mem_nhds _ hε)
                        obtain ⟨w, hw1, ⟨a, har, rfl⟩⟩ := mem_closure_iff_nhds.1 hcl _ hpre
                        refine ⟨(a : ℂ), ⟨by simp, by simpa [Side.ray] using har⟩, ?_⟩
                        simpa [realPt, value, pt, dist_comm] using hw1
                      exact (isClosed_eq Complex.continuous_im continuous_const).closure_subset_iff.2 (fun z hz => hz.1) hcl'
                    have hre_ge : 0 ≤ s.sign * (value (c.chart (pt 0))).re := by
                      have hcl_re : IsClosed {z : Sph | z = pole ∨ 0 ≤ s.sign * (value z).re} := by
                        rw [← isOpen_compl_iff]; refine isOpen_iff_mem_nhds.2 fun z hz => ?_
                        simp only [mem_compl_iff, mem_setOf_eq, not_or, not_le] at hz
                        exact Filter.inter_mem (isOpen_ne.mem_nhds hz.1)
                          (((continuous_const.mul Complex.continuous_re).continuousAt.comp
                            (N4_5.continuousAt_value hz.1)).preimage_mem_nhds (isOpen_Iio.mem_nhds hz.2))
                      exact (hcl_re.closure_subset_iff.2 (fun z ⟨a, har, hza⟩ =>
                        Or.inr (by rw [← hza]; simpa [realPt, value] using har.le)) hcl).resolve_left hne_p
                    have hre_ne : (value (c.chart (pt 0))).re ≠ 0 := fun h0 => hne_0 (hv.trans (congrArg pt (Complex.ext h0 him0)))
                    have hre_pos : 0 < s.sign * (value (c.chart (pt 0))).re :=
                      lt_of_le_of_ne hre_ge fun h0 => hre_ne (by cases s <;> simp [Side.sign] at h0 <;> linarith)
                    exact ⟨(value (c.chart (pt 0))).re, hre_pos, (congrArg pt (Complex.ext rfl (by simp [him0]))).trans hv⟩
                  apply hnot
                  filter_upwards [Metric.ball_mem_nhds r hδ₂] with y hy
                  rw [hpt_tr]
                  have hyx_abs : |y + x| < δ₂ := by
                    have h1 := Metric.mem_ball.1 hy; rw [Real.dist_eq, show y - r = y + x by linarith] at h1; exact h1
                  rcases lt_trichotomy (s.opp.sign * (y + x)) 0 with h1 | h2 | h3
                  · exact hs_ray (y + x) (by rw [Side.opp_sign, neg_mul] at h1; linarith)
                  · have hyx0 : y + x = 0 := by cases s <;> simp only [Side.opp, Side.sign] at h2 <;> linarith
                    rw [hyx0]; exact h0_in_ray
                  · refine hall (y + x) h3 ?_
                    have : s.opp.sign * (y + x) = |y + x| := by
                      cases s
                      · rw [abs_of_pos (by simpa [Side.opp, Side.sign] using h3)]; simp [Side.opp, Side.sign]
                      · rw [abs_of_neg (by have : 0 < (-1 : ℝ) * (y + x) := h3; linarith)]; simp [Side.opp, Side.sign]
                    rwa [this]
                obtain ⟨z₂, hz₂_pos, hz₂_lt, hz₂_not⟩ := hex_z₂
                have hz₂_notM : z₂ ∉ c.w.marks ∧ z₂ ∉ (c.w.breaks : Set ℝ) := by
                  have hnotU : z₂ ∉ c.w.marks ∪ (c.w.breaks : Set ℝ) := fun hm => by
                    have hmem : s.opp.sign * z₂ ∈ (fun m => s.opp.sign * m) '' (c.w.marks ∪ (c.w.breaks : Set ℝ)) ∩ Ioi 0 :=
                      ⟨⟨z₂, hm, rfl⟩, hz₂_pos⟩
                    have hle : δ₂ ≤ s.opp.sign * z₂ := (min_le_right _ _).trans ((min_le_right _ _).trans (by
                      rw [dif_pos ⟨_, hmem⟩]
                      exact csInf_le ((((N4_5J.marks_fin c.w).union (Finset.finite_toSet _)).image _ |>.subset inter_subset_left).bddBelow) hmem))
                    linarith
                  exact ⟨fun h => hnotU (Or.inl h), fun h => hnotU (Or.inr h)⟩
                have hz₂_lt_y : s.opp.sign * z₂ < s.opp.sign * y_star :=
                  hz₂_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
                have hact := (hside_past z₂ hz₂_pos hz₂_lt_y).2.2.2 hz₂_notM.1 (fun hev => hz₂_not hev.self_of_nhds)
                have hcz := hact.self_of_nhds hz₂_notM.1 hz₂_not
                have hy2_in : dist (z₂ - x) r < δ₁ := by
                  rw [Real.dist_eq, show (z₂ - x) - r = z₂ by linarith]
                  have : |z₂| = s.opp.sign * z₂ := by
                    cases s
                    · rw [abs_of_pos (by simpa [Side.opp, Side.sign] using hz₂_pos)]; simp [Side.opp, Side.sign]
                    · rw [abs_of_neg (by have : 0 < (-1 : ℝ) * z₂ := hz₂_pos; linarith)]; simp [Side.opp, Side.sign]
                  rw [this]; exact hz₂_lt.trans_le (min_le_left _ _)
                have hy2_0 : z₂ - x ≠ 0 := by
                  have h1 : s.opp.sign * (z₂ - x) = s.opp.sign * z₂ + s.sign * x := by
                    rw [mul_sub, Side.opp_sign, neg_mul]; ring
                  intro h0; rw [h0, mul_zero] at h1; linarith [hx_ray]
                rw [← hball₁ hy2_in]
                have h1 := InteractingSLE.Exist.forceBoundaryData_flowLine_seed hk.1
                  (isPiecewiseConstant_word_heights c.w k) x 0 hy2_0 (by simpa using hz₂_notM.2)
                simp only [zero_mul, add_zero] at h1
                have h2 : (c.w.atNewRoot k x).heights k (z₂ - x) = c.w.heights k z₂ := by
                  simpa [Word.atNewRoot, Steps.word, Word.heights, Word.xL, Word.xR, Word.ρL, Word.ρR, sub_add_cancel] using h1
                rw [h2, hcz]
              filter_upwards [hloc_c] with y hy _ _
              exact hy.trans hval_r
          · -- Subcase 3: `0 < s.opp.sign * (r + x) < s.opp.sign * y_star` (strictly inside old `c.past`!)
            obtain ⟨hmem_old, hpunc_old, horig_old, hact_old⟩ := hside_past (r + x) hold hrx_lt
            have hmem_tr : (c.chart ∘ translate x) (realPt r) ∈ (c.past.join d).trace := by
              rw [hpt_tr, N7_3Pocket.trace_join (hfin_c.trans hd_start.symm)]; exact Or.inl hmem_old
            have hshift_orig : (∀ᶠ y in 𝓝 r, (c.chart ∘ translate x) (realPt y) ∈ s.physicalRay) ↔
                (∀ᶠ z in 𝓝 (r + x), c.chart (realPt z) ∈ s.physicalRay) := by
              constructor
              · intro hev
                have hpre := (continuous_id.sub continuous_const (y := x)).continuousAt.preimage_mem_nhds
                  (by simpa [add_sub_cancel_right] using hev)
                filter_upwards [hpre] with z hz
                simpa [translate, realPt, ← Complex.ofReal_add, sub_add_cancel] using hz
              · intro hev
                have hpre := (continuous_id.add continuous_const (y := x)).continuousAt.preimage_mem_nhds hev
                filter_upwards [hpre] with y hy
                simpa [translate, atInfinity, pt, realPt, ← Complex.ofReal_add] using hy
            have hpunc_tr : (∀ᶠ y in 𝓝[≠] r, (c.chart ∘ translate x) (realPt y) ∈ s.physicalRay) →
                (c.chart ∘ translate x) (realPt r) ∈ s.physicalRay := fun hev => by
              rw [hpt_tr]
              refine hpunc_old ?_
              have htend : Tendsto (fun z : ℝ => z - x) (𝓝[≠] (r + x)) (𝓝[≠] r) :=
                tendsto_nhdsWithin_iff.2
                  ⟨by simpa [add_sub_cancel_right] using (continuous_id.sub continuous_const (y := x)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
                   eventually_nhdsWithin_of_forall fun z hz => fun h => hz (by linarith)⟩
              filter_upwards [htend hev] with z hz
              simpa [translate, realPt, ← Complex.ofReal_add, sub_add_cancel] using hz
            have hrx_notM_of : r ∉ (c.w.atNewRoot k x).marks →
                ∀ᶠ y in 𝓝 r, (c.w.atNewRoot k x).heights k y = (c.w.atNewRoot k x).heights k r := fun hrm => by
              have ho : IsOpen (univ \ (c.w.atNewRoot k x).marks) := by
                rw [Set.diff_eq_compl_inter, Set.inter_univ]; exact (N4_5J.marks_fin _).isClosed.isOpen_compl
              obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 ho r ⟨trivial, hrm⟩
              filter_upwards [Metric.ball_mem_nhds r (lt_min hδ (abs_pos.2 hr0))] with y hy
              have hym : y ∉ (c.w.atNewRoot k x).marks := (hball (Metric.ball_subset_ball (min_le_left _ _) hy)).2
              have hy0 : y ≠ 0 := fun h0 => by
                have := Metric.mem_ball.1 hy; rw [h0, Real.dist_eq, zero_sub, abs_neg] at this
                exact (not_le.2 (this.trans_le (min_le_right _ _))) le_rfl
              have hsame : y < 0 ↔ r < 0 := by
                have h2 := (Metric.mem_ball.1 hy).trans_le (min_le_right _ _); rw [Real.dist_eq] at h2
                rcases lt_or_gt_of_ne hr0 with hn | hp
                · rw [abs_of_neg hn] at h2; constructor <;> intro _ <;> linarith [(abs_lt.1 h2).1, (abs_lt.1 h2).2]
                · rw [abs_of_pos hp] at h2; constructor <;> intro _ <;> linarith [(abs_lt.1 h2).1, (abs_lt.1 h2).2]
              rw [N7_3Pocket.heights_of_unmarked_cum hwok'.1 k hym, N7_3Pocket.heights_of_unmarked_cum hwok'.1 k hrm]
              simp only [hsame]; congr 2; unfold Word.cum; congr 1; refine Finset.sum_congr rfl fun i _ => ?_
              have hiff : |(((c.w.atNewRoot k x).atSide (if r < 0 then .left else .right)).get i).1| ≤ |y| ↔
                  |(((c.w.atNewRoot k x).atSide (if r < 0 then .left else .right)).get i).1| ≤ |r| := by
                set am := (((c.w.atNewRoot k x).atSide (if r < 0 then .left else .right)).get i).1
                have ham_out : am ∉ Metric.ball r δ := fun h => (hball h).2 (by
                  split_ifs; exact Or.inr (Or.inl ⟨i, rfl⟩); exact Or.inr (Or.inr ⟨i, rfl⟩))
                have hyin : |y - r| < δ := by have := (Metric.mem_ball.1 hy).trans_le (min_le_left _ _); rwa [Real.dist_eq] at this
                by_cases ham0 : am = 0
                · simp [ham0]
                · constructor <;> intro hle <;> by_contra hgt <;> push_neg at hgt <;>
                  apply ham_out <;> rw [Metric.mem_ball, Real.dist_eq] <;>
                  (by_cases hrn : r < 0
                   · have hamn : am < 0 := lt_of_le_of_ne (by simpa [hrn] using hwok'.1.2.1 i) ham0
                     have hyn : y < 0 := hsame.2 hrn
                     rw [abs_of_neg hamn, abs_of_neg hyn] at hle hgt; rw [abs_of_neg hamn, abs_of_neg hrn] at hle hgt
                     rw [abs_lt]; constructor <;> linarith [(abs_lt.1 hyin).1, (abs_lt.1 hyin).2]
                   · have hrp : 0 < r := lt_of_le_of_ne (not_lt.1 hrn) hr0.symm
                     have hamp : 0 < am := lt_of_le_of_ne (by simpa [hrn] using hwok'.1.2.2.2 i) (Ne.symm ham0)
                     have hyp : 0 < y := lt_of_le_of_ne (not_lt.1 (mt hsame.1 hrn)) hy0.symm
                     rw [abs_of_pos hamp, abs_of_pos hyp] at hle hgt; rw [abs_of_pos hamp, abs_of_pos hrp] at hle hgt
                     rw [abs_lt]; constructor <;> linarith [(abs_lt.1 hyin).1, (abs_lt.1 hyin).2])
              simp [hiff]
            refine ⟨hmem_tr, hpunc_tr, fun hrm horig hnotU => ?_, fun hrm hnot => ?_⟩
            · have horig' := hshift_orig.1 horig
              have hloc := hrx_notM_of hrm
              have hnotU' : |(value (c.chart (realPt (r + x)))).re| ∉ u.steps.map Prod.fst := by
                rwa [hpt_tr] at hnotU
              -- Since `r₀ := |(value (c.chart (realPt (r + x)))).re| ∉ u.steps.map Prod.fst`,
              -- `u.val` is locally constant around `r₀` and `z ↦ |(value (c.chart (realPt z))).re|` is continuous at `r + x`!
              let r₀ := |(value (c.chart (realPt (r + x)))).re|
              have hu_loc : ∀ᶠ v in 𝓝 r₀, v ∉ u.steps.map Prod.fst ∧ u.val v = u.val r₀ := by
                have hfin_u : {v : ℝ | v ∈ u.steps.map Prod.fst}.Finite := Set.toFinite _
                obtain ⟨δu, hδu, hbu⟩ := Metric.mem_nhds_iff.1 (hfin_u.isClosed.isOpen_compl.mem_nhds hnotU')
                filter_upwards [Metric.ball_mem_nhds r₀ hδu] with v hv
                refine ⟨hbu hv, ?_⟩
                unfold Wall.val; congr 1; refine Finset.sum_congr rfl fun i _ => ?_
                have hpi_out : u.pos i ∉ Metric.ball r₀ δu := fun hm =>
                  hbu hm (List.mem_map.2 ⟨u.steps.get i, List.get_mem _ _, rfl⟩)
                have hv_dist : |v - r₀| < δu := by rwa [Metric.mem_ball, Real.dist_eq] at hv
                have hiff : u.pos i ≤ v ↔ u.pos i ≤ r₀ := by
                  constructor <;> intro hle <;> by_contra hgt <;> push_neg at hgt <;>
                  (apply hpi_out; rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [(abs_lt.1 hv_dist).1, (abs_lt.1 hv_dist).2])
                simp [hiff]
              have hcont_re : ContinuousAt (fun z : ℝ => |(value (c.chart (realPt z))).re|) (r + x) := by
                have hne : c.chart (realPt (r + x)) ≠ pole := hgeom.finite_on_cl hnd ((r + x : ℝ) : ℂ) (by simp)
                refine continuous_abs.continuousAt.comp (Complex.continuous_re.continuousAt.comp ((N4_5.continuousAt_value hne).comp ?_))
                exact ((hcont _ (N4_5J.realPt_mem_closure _)).continuousWithinAt.comp
                  ((OnePoint.continuous_coe.comp Complex.continuous_ofReal).continuousWithinAt)
                  fun _ _ => N4_5J.realPt_mem_closure _).continuousAt Filter.univ_mem
              have hu_z := hcont_re.preimage_mem_nhds hu_loc
              have hpre_loc := (continuous_id.sub continuous_const (y := x)).continuousAt.preimage_mem_nhds
                (by simpa [add_sub_cancel_right] using hloc)
              have hopen_int : ∀ᶠ z in 𝓝 (r + x), 0 < s.opp.sign * z ∧ s.opp.sign * z < s.opp.sign * y_star :=
                ((continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds hold)).and
                  ((continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds (isOpen_Iio.mem_nhds hrx_lt))
              have hopen_orig : ∀ᶠ z in 𝓝 (r + x), ∀ᶠ w in 𝓝 z, c.chart (realPt w) ∈ s.physicalRay :=
                eventually_eventually_nhds.2 horig'
              have hne_x : ∀ᶠ z in 𝓝 (r + x), z - x ≠ 0 :=
                (continuous_id.sub continuous_const).continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds (by simpa [add_sub_cancel_right] using hr0))
              have hnotM_new : ∀ᶠ z in 𝓝 (r + x), z - x ∉ (c.w.atNewRoot k x).marks :=
                (continuous_id.sub continuous_const).continuousAt.preimage_mem_nhds
                  ((N4_5J.marks_fin _).isClosed.isOpen_compl.mem_nhds (by simpa [add_sub_cancel_right] using hrm))
              have hall_ev := (((((hu_z.and hpre_loc).and hopen_int).and hopen_orig).and hne_x).and hnotM_new)
              obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hall_ev
              have hfin_d : (c.w.marks \ {r + x}).Finite := (N4_5J.marks_fin c.w).diff _
              obtain ⟨δ', hδ', hball'⟩ := Metric.mem_nhds_iff.1 (hfin_d.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)
              let z := (r + x) + min δ δ' / 2
              have hz_ne : z ≠ r + x := by dsimp only [z]; linarith [lt_min hδ hδ']
              have hz_in : dist z (r + x) < δ := by
                rw [Real.dist_eq]; dsimp only [z]; rw [add_sub_cancel_left, abs_of_pos (by positivity)]
                exact lt_of_le_of_lt (div_le_self (by positivity) (by norm_num : (1 : ℝ) ≤ 2)) (by linarith [min_le_left δ δ', lt_min hδ hδ'])
              have hz_in' : z ∈ Metric.ball (r + x) δ' := by
                rw [Metric.mem_ball, Real.dist_eq]; dsimp only [z]; rw [add_sub_cancel_left, abs_of_pos (by positivity)]
                exact lt_of_le_of_lt (div_le_self (by positivity) (by norm_num : (1 : ℝ) ≤ 2)) (by linarith [min_le_right δ δ', lt_min hδ hδ'])
              have hzm : z ∉ c.w.marks := fun hm => hball' hz_in' ⟨hm, hz_ne⟩
              obtain ⟨⟨⟨⟨⟨⟨hz_notU, hzu_eq⟩, hz_loc⟩, ⟨hz1, hz2⟩⟩, hz_orig⟩, hzx0⟩, hzm'⟩ := hball hz_in
              have hzB : z ∉ (c.w.breaks : Set ℝ) := fun hb => by
                rcases Finset.mem_insert.1 hb with rfl | hmemL
                · exact hzm (Or.inl rfl)
                · obtain ⟨p, hp, hpx⟩ := List.mem_map.1 (List.mem_toFinset.1 hmemL)
                  rcases List.mem_append.1 hp with hL | hR
                  · obtain ⟨i, hi⟩ := List.mem_iff_get.1 hL
                    exact hzm (Or.inr (Or.inl ⟨i, (congrArg Prod.fst hi).trans hpx⟩))
                  · obtain ⟨j, hj⟩ := List.mem_iff_get.1 hR
                    exact hzm (Or.inr (Or.inr ⟨j, (congrArg Prod.fst hj).trans hpx⟩))
              have h1 := (hside_past z hz1 hz2).2.2.1 hzm hz_orig hz_notU
              have h2 := hheight_at (z - x) hzx0 hzm' (by simpa [sub_add_cancel] using hzB)
              rw [sub_add_cancel] at h2
              rw [← hz_loc, h2, h1, hzu_eq, hpt_tr]
            · have hnot' : ¬ ∀ᶠ z in 𝓝 (r + x), c.chart (realPt z) ∈ s.physicalRay := mt hshift_orig.2 hnot
              have hloc := hrx_notM_of hrm
              have hval_r : (c.w.atNewRoot k x).heights k r = -s.sign * lam k := by
                have hopen_int : ∀ᶠ z in 𝓝 (r + x), 0 < s.opp.sign * z ∧ s.opp.sign * z < s.opp.sign * y_star :=
                  ((continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds hold)).and
                    ((continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds (isOpen_Iio.mem_nhds hrx_lt))
                have hpre_loc := (continuous_id.sub continuous_const (y := x)).continuousAt.preimage_mem_nhds
                  (by simpa [add_sub_cancel_right] using hloc)
                have hne_x : ∀ᶠ z in 𝓝 (r + x), z - x ≠ 0 :=
                  (continuous_id.sub continuous_const).continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds (by simpa [add_sub_cancel_right] using hr0))
                have hnotM_new : ∀ᶠ z in 𝓝 (r + x), z - x ∉ (c.w.atNewRoot k x).marks :=
                  (continuous_id.sub continuous_const).continuousAt.preimage_mem_nhds
                    ((N4_5J.marks_fin _).isClosed.isOpen_compl.mem_nhds (by simpa [add_sub_cancel_right] using hrm))
                obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
                  ((hopen_int.and hpre_loc).and (hne_x.and hnotM_new))
                have hfin_diff : (c.w.marks \ {r + x}).Finite := (N4_5J.marks_fin c.w).diff _
                obtain ⟨δ', hδ', hball'⟩ := Metric.mem_nhds_iff.1 (hfin_diff.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)
                have hex_z : ∃ z, dist z (r + x) < min δ δ' ∧ z ≠ r + x ∧ c.chart (realPt z) ∉ s.physicalRay := by
                  by_contra hno; push_neg at hno
                  have hpunc : ∀ᶠ z in 𝓝[≠] (r + x), c.chart (realPt z) ∈ s.physicalRay := by
                    rw [eventually_nhdsWithin_iff]
                    filter_upwards [Metric.ball_mem_nhds (r + x) (lt_min hδ hδ')] with z hz hzne
                    exact hno z hz hzne
                  have hat_rx : c.chart (realPt (r + x)) ∈ s.physicalRay := hpunc_old hpunc
                  apply hnot'
                  filter_upwards [Metric.ball_mem_nhds (r + x) (lt_min hδ hδ')] with z hz
                  by_cases hzne : z = r + x
                  · exact hzne ▸ hat_rx
                  · exact hno z hz hzne
                obtain ⟨z, hz_d, hz_ne, hz_not⟩ := hex_z
                obtain ⟨⟨⟨hz1, hz2⟩, hz_loc⟩, ⟨hzx0, hzm'⟩⟩ := hball (hz_d.trans_le (min_le_left _ _))
                have hzm : z ∉ c.w.marks := fun hm => hball' (hz_d.trans_le (min_le_right _ _)) ⟨hm, hz_ne⟩
                have hzB : z ∉ (c.w.breaks : Set ℝ) := fun hb => by
                  rcases Finset.mem_insert.1 hb with rfl | hmemL
                  · exact hzm (Or.inl rfl)
                  · obtain ⟨p, hp, hpx⟩ := List.mem_map.1 (List.mem_toFinset.1 hmemL)
                    rcases List.mem_append.1 hp with hL | hR
                    · obtain ⟨i, hi⟩ := List.mem_iff_get.1 hL
                      exact hzm (Or.inr (Or.inl ⟨i, (congrArg Prod.fst hi).trans hpx⟩))
                    · obtain ⟨j, hj⟩ := List.mem_iff_get.1 hR
                      exact hzm (Or.inr (Or.inr ⟨j, (congrArg Prod.fst hj).trans hpx⟩))
                have hact := (hside_past z hz1 hz2).2.2.2 hzm (fun hev => hz_not hev.self_of_nhds)
                have hcz := hact.self_of_nhds hzm hz_not
                have h2 := hheight_at (z - x) hzx0 hzm' (by simpa [sub_add_cancel] using hzB)
                rw [sub_add_cancel] at h2
                rw [← hz_loc, h2, hcz]
              filter_upwards [hloc] with y hy _ _
              exact hy.trans hval_r,
        ?_, ?_, ?_⟩
      · -- `DifferentiableOn` of `z ↦ localCoord c.chart (z + x)` on `QH`
        have heq_lc : EqOn (localCoord (c.chart ∘ translate x)) (fun z => localCoord c.chart (z + (x : ℂ))) QH :=
          fun z _ => by simp [localCoord, translate]
        exact (hdiff.comp (differentiableOn_id.add (differentiableOn_const _))
          fun z hz => by simpa [QuantumZipper.H] using hz).congr heq_lc
      · -- `InjOn` on `QH`
        intro z₁ h1 z₂ h2 heq
        have h1' : z₁ + (x : ℂ) ∈ QH := by simpa [QuantumZipper.H] using h1
        have h2' : z₂ + (x : ℂ) ∈ QH := by simpa [QuantumZipper.H] using h2
        have heq' : localCoord c.chart (z₁ + (x : ℂ)) = localCoord c.chart (z₂ + (x : ℂ)) := by
          simpa [localCoord, translate] using heq
        exact add_right_cancel (hinj h1' h2' heq')
      · -- Image equals `QH \ fillH (c.past.join d).finiteTrace` (since `d ⊆ ℝ` does not change `fillH`!)
        have hfill_eq : InteractingSLE.fillH (c.past.join d).finiteTrace = InteractingSLE.fillH c.past.finiteTrace := by
          have hcl_past : IsClosed c.past.finiteTrace := by
            have hcp : IsCompact c.past.trace :=
              isCompact_Icc.image (N17_2Window.continuous_run c.past)
            have : c.past.finiteTrace = pt ⁻¹' c.past.trace := rfl
            rw [this]; exact hcp.isClosed.preimage OnePoint.continuous_coe
          refine N1_1.fillH_eq_of_inter_H hcl_past ?_
          ext z; simp only [mem_inter_iff, and_congr_left_iff]
          intro hzH
          rw [N7_3Base.curve_finiteTrace_join (hfin_c.trans hd_start.symm)]
          constructor
          · rintro (h1 | ⟨t, ht, htz⟩)
            · exact h1
            · rcases eq_or_lt_of_le ht.1 with rfl | ht0
              · exact ⟨1, ⟨zero_le_one, le_rfl⟩, by simpa [d, linePiece, hfin_c] using htz⟩
              · exfalso
                have hsr : t * x ∈ s.ray := by show 0 < s.sign * (t * x); rw [mul_left_comm]; exact mul_pos ht0 hx_ray
                obtain ⟨r', _, hr'⟩ := hs_ray _ hsr
                have hz_eq : z = (r' : ℂ) := OnePoint.coe_injective (by simpa [d, linePiece] using htz.symm.trans hr'.symm)
                rw [hz_eq] at hzH; exact lt_irrefl 0 (show (0 : ℝ) < ((r' : ℂ)).im from hzH)
          · exact Or.inl
        rw [hfill_eq, ← hdom]
        ext w; constructor
        · rintro ⟨z, hz, rfl⟩
          exact ⟨z + (x : ℂ), by simpa [QuantumZipper.H] using hz, by simp [localCoord, translate]⟩
        · rintro ⟨z, hz, rfl⟩
          exact ⟨z - (x : ℂ), by simpa [QuantumZipper.H] using hz, by simp [localCoord, translate]⟩
      · -- `Lift QH (localCoord (c.chart ∘ translate x)) (fun z => α (z + x))`
        refine ⟨hlift.1.comp (continuous_id.add continuous_const).continuousOn fun z hz => by simpa [QuantumZipper.H] using hz,
          fun z hz => ?_⟩
        have hderiv : deriv (localCoord (c.chart ∘ translate x)) z = deriv (localCoord c.chart) (z + (x : ℂ)) := by
          have hev : localCoord (c.chart ∘ translate x) =ᶠ[𝓝 z] fun w => localCoord c.chart (w + (x : ℂ)) :=
            Eventually.of_forall fun w => by simp [localCoord, translate]
          rw [hev.deriv_eq]
          have hhd := (hdiff (z + (x : ℂ)) (by simpa [QuantumZipper.H] using hz)).differentiableAt
            (N1_1.isOpen_H.mem_nhds (by simpa [QuantumZipper.H] using hz))
          simpa using (hhd.comp z ((differentiableAt_id.add (differentiableAt_const (x : ℂ))))).deriv
        rw [hderiv]; exact hlift.2 (z + (x : ℂ)) (by simpa [QuantumZipper.H] using hz)
      · -- `Tendsto (fun z => α (z + x)) (𝓝[QH] r) (𝓝 0)` for `s.opp.sign * (r - (y_star - x)) > 0`
        intro r hr
        have hsub : s.opp.sign * ((r + x) - y_star) > 0 := by
          have : (r + x) - y_star = r - (y_star - x) := by ring
          rwa [this]
        exact (hα0 (r + x) hsub).comp (tendsto_nhdsWithin_iff.2
          ⟨(continuous_id.add continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
            |>.congr (fun _ => rfl),
           eventually_nhdsWithin_of_forall fun z hz => by simpa [QuantumZipper.H] using hz⟩)
      · -- Field composition: `pullAdd (z ↦ z + x) 0 (coordField (localCoord c.chart) α (chi k) h0)` via `N4_6FieldCompose.pullAdd_comp`!
        rw [hh_eq]
        have hmapsH : MapsTo (localCoord c.chart) (points hWin) (points hWin) := fun z hz => (hdom ▸ mem_image_of_mem _ hz).1
        have htr_d : DifferentiableOn ℂ (fun z : ℂ => z + (x : ℂ)) (points hWin) := differentiableOn_id.add (differentiableOn_const _)
        have htr_i : InjOn (fun z : ℂ => z + (x : ℂ)) (points hWin) := fun _ _ _ _ h => add_right_cancel h
        have htr_m : MapsTo (fun z : ℂ => z + (x : ℂ)) (points hWin) (points hWin) := fun z hz => by simpa [points, hWin, QuantumZipper.H] using hz
        unfold coordField
        rw [N4_6FieldCompose.pullAdd_comp hdiff hinj hmapsH (hlift.1.const_mul (-chi k)) htr_d htr_i htr_m continuousOn_const]
        exact N4_6FieldRead.pullAdd_congr_on h0 (fun z _ => by simp [localCoord, translate]) (fun z _ => by ring)

/-- Preservation of `CursorGeom` under `Cursor.activeStep` on any regular stage `a` (both `a.life = ⊤`
and `a.life < ⊤`). -/
theorem cursorGeom_activeStep {k : ℝ} (hk : ordinary k) {s : Side} {u : Wall} {h0 : HField}
    {c : Cursor} (hgeom : CursorGeom k s u h0 c) (hnd : c.done = false) (hrdy : c.w.ready)
    (hreg : let a := sampleStage (k, c.w, c.h)
      a.generated ∧ Continuous a.W ∧ a.W 0 = 0 ∧ a.path.Simple ∧
      Disjoint a.path.trace s.opp.physicalRay ∧
      (a.life = ⊤ → a.path.finish = pole) ∧
      (∀ t : ℝ≥0, (t : ℝ≥0∞) = a.life →
        PassWordOK k s (a.reword c.w t) ∧ sepSiteCount s (a.reword c.w t) < sepSiteCount s c.w ∧
        ¬ (a.reword c.w t).ready ∧
        (∀ i : Fin c.w.left.length, a.toDrive.left c.w i t =
          -InteractingSLE.MartChar.RealFlow.rightImg (fun r => -a.toDrive.realDriver r) (-c.w.xL i) t) ∧
        (∀ j : Fin c.w.right.length, a.toDrive.right c.w j t =
          InteractingSLE.MartChar.RealFlow.rightImg a.toDrive.realDriver (c.w.xR j) t))) :
    CursorGeom k s u h0 (c.activeStep k) ∧
    ((c.activeStep k).done = false → sepSiteCount s (c.activeStep k).w < sepSiteCount s c.w) := by
  obtain ⟨y_star, α, hy_star, hcont, hmaps, hdiff, hinj, hdom, hpole, h0_eq,
    hopp_ray, hopp_cum, hs_ray, hs_disj, hs_mono, hs_cum, hside_past, hlift, hα0, hh_eq⟩ :=
    hgeom.chart_spec hnd
  have hwok := hgeom.word_ok
  have hpc := hgeom.piece
  have hfin_c : c.past.finish = c.chart (pt 0) := by simpa [hnd] using hgeom.finish_eq
  set a := sampleStage (k, c.w, c.h)
  obtain ⟨hgen, hW, hW0, hasimp, hadisj, hlife_top, hlife_fin⟩ := hreg
  let d := a.path.map c.chart
  have ha_cl : a.path.trace ⊆ closure half := path_in_closure_half hgen
  let pAct : RawCurve := ⟨fun r : unitInterval => c.chart (a.path.run r),
    hcont.comp_continuous ((N17_2Window.continuous_run a.path).comp continuous_subtype_val)
      fun r => ha_cl ⟨r, r.2, rfl⟩⟩
  have hd_raw : d = Curve.ofRaw pAct := by
    dsimp only [d]; unfold Curve.map; exact N1_2.ofFun_eq_ofRaw (fun _ => rfl)
  have hd_start : d.start = c.chart (pt 0) := by
    rw [hd_raw, N4_3Rep.start_ofRaw]; change c.chart (a.path.start) = _; rw [N4_3Start.path_start hgen]; rfl
  have hd_in_cl : d.trace ⊆ closure half := by
    rw [hd_raw, N4_1.trace_ofRaw]; rintro _ ⟨r, rfl⟩; exact hmaps (ha_cl ⟨r, r.2, rfl⟩)
  -- Classify points of `a.path.trace`: interior `half`, `pt 0` (at `r = 0`), `s.physicalRay`, or `pole` (at `r = 1` when `a.life = ⊤`)!
  have ha_cases : ∀ r ∈ Icc (0 : ℝ) 1,
      a.path.run r = pt 0 ∨ a.path.run r = pole ∨ a.path.run r ∈ half ∨ a.path.run r ∈ s.physicalRay := fun r hr => by
    have hcl := ha_cl ⟨r, hr, rfl⟩
    by_cases hp : a.path.run r = pole
    · exact Or.inr (Or.inl hp)
    · have hv : a.path.run r = pt (value (a.path.run r)) := (N17_2Chart.pt_value hp).symm
      have him : 0 ≤ (value (a.path.run r)).im := by
        by_contra hneg; push_neg at hneg
        have hmem_cl := mem_closure_iff.1 hcl _
          (isOpen_iff_mem_nhds.2 fun z (hz : z ≠ pole ∧ (value z).im < 0) =>
            Filter.inter_mem (isOpen_ne.mem_nhds hz.1) ((Complex.continuous_im.continuousAt.comp
              (N4_5.continuousAt_value hz.1)).preimage_mem_nhds (isOpen_Iio.mem_nhds hz.2)))
          ⟨hp, hneg⟩
        obtain ⟨w, ⟨hwne, hwim⟩, ⟨z, hzH, rfl⟩⟩ := hmem_cl
        simp [value, pt] at hwim; linarith [show (0 : ℝ) < z.im from hzH]
      rcases eq_or_lt_of_le him with him0 | himpos
      · have hre : a.path.run r = realPt (value (a.path.run r)).re := by
          rw [hv]; congr 1; exact Complex.ext rfl (by simp [him0])
        rcases lt_trichotomy (s.sign * (value (a.path.run r)).re) 0 with hneg | hzero | hpos
        · exfalso
          have hopp : (value (a.path.run r)).re ∈ s.opp.ray := by
            show 0 < s.opp.sign * (value (a.path.run r)).re; rw [Side.opp_sign, neg_mul]; linarith
          exact Set.disjoint_left.1 hadisj ⟨r, hr, rfl⟩ ⟨_, hopp, hre.symm⟩
        · left
          have hre0 : (value (a.path.run r)).re = 0 := by
            cases s <;> simp only [Side.sign] at hzero <;> linarith
          rw [hre, hre0]; rfl
        · exact Or.inr (Or.inr (Or.inr ⟨_, hpos, hre.symm⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨_, himpos, hv.symm⟩))
  -- `c.chart` is injective on `a.path.trace`, so `d = a.path.map c.chart` is `Simple`!
  have hpAct_inj : Function.Injective pAct := fun r₁ r₂ heq => by
    apply Subtype.ext
    apply hasimp r₁.2 r₂.2
    have hpt_H : ∀ z ∈ QH, c.chart (pt z) = pt (localCoord c.chart z) ∧ localCoord c.chart z ∈ QH := fun z hz =>
      ⟨(N17_2Chart.pt_value (hgeom.finite_on_cl hnd z (le_of_lt hz))).symm, (hdom ▸ mem_image_of_mem _ hz).1⟩
    have hc_not_H : ∀ z ∈ QH, c.chart (pt z) ∉ s.physicalRay ∧ c.chart (pt z) ≠ pole := fun z hz => by
      obtain ⟨hpt, hmem⟩ := hpt_H z hz
      exact ⟨fun ⟨x, _, hx⟩ => by
        have := OnePoint.coe_injective (hpt.symm.trans hx.symm)
        rw [this] at hmem; simp [QuantumZipper.H] at hmem, hgeom.finite_on_cl hnd z (le_of_lt hz)⟩
    have hc_ray_ne_0 : ∀ x ∈ s.ray, c.chart (realPt x) ≠ c.chart (pt 0) := fun x hxr he =>
      Set.disjoint_left.1 hs_disj ⟨realPt x, ⟨x, hxr, rfl⟩, rfl⟩
        (he ▸ hfin_c ▸ ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩)
    have hc_H_ne_0 : ∀ z ∈ QH, c.chart (pt z) ≠ c.chart (pt 0) := fun z hz he => by
      obtain ⟨hpt, hmem⟩ := hpt_H z hz
      have hmem_tr : pt (localCoord c.chart z) ∈ c.past.trace := hpt ▸ he ▸ hfin_c ▸ ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
      exact (hdom ▸ mem_image_of_mem _ hz).2 (N7_3Base.mem_fillH_of_mem ⟨hmem, hmem_tr⟩)
    dsimp only [pAct, ContinuousMap.coe_mk] at heq
    rcases ha_cases r₁ r₁.2 with h10 | h1p | ⟨z₁, hz₁, h1H⟩ | ⟨x₁, hx₁, h1R⟩ <;>
    rcases ha_cases r₂ r₂.2 with h20 | h2p | ⟨z₂, hz₂, h2H⟩ | ⟨x₂, hx₂, h2R⟩
    · exact h10.trans h20.symm
    · exfalso; rw [h10, h2p, hpole] at heq; exact hgeom.finite_on_cl hnd 0 (by simp) heq
    · exfalso; rw [h10, ← h2H] at heq; exact hc_H_ne_0 z₂ hz₂ heq.symm
    · exfalso; rw [h10, ← h2R] at heq; exact hc_ray_ne_0 x₂ hx₂ heq.symm
    · exfalso; rw [h1p, h20, hpole] at heq; exact hgeom.finite_on_cl hnd 0 (by simp) heq.symm
    · exact h1p.trans h2p.symm
    · exfalso; rw [h1p, ← h2H, hpole] at heq; exact (hc_not_H z₂ hz₂).2 heq.symm
    · exfalso; rw [h1p, ← h2R, hpole] at heq; exact hgeom.finite_on_cl hnd (x₂ : ℂ) (by simp) heq.symm
    · exfalso; rw [← h1H, h20] at heq; exact hc_H_ne_0 z₁ hz₁ heq
    · exfalso; rw [← h1H, h2p, hpole] at heq; exact (hc_not_H z₁ hz₁).2 heq
    · rw [← h1H, ← h2H]; congr 1
      rw [← h1H, ← h2H, (hpt_H z₁ hz₁).1, (hpt_H z₂ hz₂).1] at heq
      exact hinj hz₁ hz₂ (OnePoint.coe_injective heq)
    · exfalso; rw [← h1H, ← h2R] at heq; exact (hc_not_H z₁ hz₁).1 (heq ▸ hs_ray x₂ hx₂)
    · exfalso; rw [← h1R, h20] at heq; exact hc_ray_ne_0 x₁ hx₁ heq
    · exfalso; rw [← h1R, h2p, hpole] at heq; exact hgeom.finite_on_cl hnd (x₁ : ℂ) (by simp) heq
    · exfalso; rw [← h1R, ← h2H] at heq; exact (hc_not_H z₂ hz₂).1 (heq.symm ▸ hs_ray x₁ hx₁)
    · rw [← h1R, ← h2R]; congr 1
      have h1' : x₁ = s.sign * (s.sign * x₁) := by rw [← mul_assoc, Side.sign_sq, one_mul]
      have h2' : x₂ = s.sign * (s.sign * x₂) := by rw [← mul_assoc, Side.sign_sq, one_mul]
      by_contra hne
      have hne' : s.sign * x₁ ≠ s.sign * x₂ := fun h => hne (by rw [h1', h2', h])
      rw [← h1R, ← h2R] at heq
      rcases lt_or_gt_of_ne hne' with hlt | hgt
      · exact (hs_mono hx₁ hx₂ hlt).ne (by dsimp only; rw [← h1', ← h2', heq])
      · exact (hs_mono hx₂ hx₁ hgt).ne' (by dsimp only; rw [← h1', ← h2', heq])
  have hd_simp : d.Simple := hd_raw ▸ N4_5B.simple_ofRaw hpAct_inj
  -- `a.path` contains NO nondegenerate real interval (`not_real_interval_of_generated`)!
  have hd_no_real : ∀ t ∈ Ioo (0 : ℝ) 1, ¬ ∀ᶠ r in 𝓝 t, d.run r ∈ s.physicalRay := fun t ht hev => by
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (Filter.inter_mem hev (isOpen_Ioo.mem_nhds ht))
    have hLd : 0 < Curve.clock pAct 1 := N4_5B.clock_pos hpAct_inj
    let r₁ := t - δ / 2; let r₂ := t + δ / 2
    have hr1 : r₁ ∈ Ioo (0 : ℝ) 1 := (hball (show dist r₁ t < δ by rw [Real.dist_eq]; dsimp only [r₁]; rw [sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hδ)]; linarith)).2
    have hr2 : r₂ ∈ Ioo (0 : ℝ) 1 := (hball (show dist r₂ t < δ by rw [Real.dist_eq]; dsimp only [r₂]; rw [add_sub_cancel_left, abs_of_pos (half_pos hδ)]; linarith)).2
    obtain ⟨u₁, hu₁⟩ := N4_3Rep.Phi_surj pAct hLd ⟨r₁, hr1.1.le, hr1.2.le⟩
    obtain ⟨u₂, hu₂⟩ := N4_3Rep.Phi_surj pAct hLd ⟨r₂, hr2.1.le, hr2.2.le⟩
    have hu12 : u₁ < u₂ := by
      by_contra hle; push_neg at hle
      have := N4_3Rep.Phi_mono pAct hle; rw [hu₁, hu₂] at this
      exact (not_le.2 (show r₁ < r₂ by dsimp only [r₁, r₂]; linarith)) this
    have hu1_pos : 0 < (u₁ : ℝ) := lt_of_le_of_ne u₁.2.1 fun h0 => by
      rw [show u₁ = 0 from Subtype.ext h0.symm, N4_3Rep.Phi_zero _ hLd] at hu₁
      exact hr1.1.ne' (congrArg Subtype.val hu₁).symm
    have hu2_lt1 : (u₂ : ℝ) < 1 := lt_of_le_of_ne u₂.2.2 fun h1 => by
      rw [show u₂ = 1 from Subtype.ext h1, N4_3Rep.Phi_one _ hLd] at hu₂
      exact hr2.2.ne (congrArg Subtype.val hu₂).symm
    have hnot_half : ∀ r ∈ Icc (u₁ : ℝ) (u₂ : ℝ), a.path.run r ∉ half := fun r hr hhalf => by
      let ur : unitInterval := ⟨r, hu1_pos.le.trans hr.1, hr.2.trans hu2_lt1.le⟩
      have hPhi_r : (N4_3Rep.Phi pAct ur : ℝ) ∈ Icc r₁ r₂ :=
        ⟨(congrArg Subtype.val hu₁).symm.trans_le (show (N4_3Rep.Phi pAct u₁ : ℝ) ≤ (N4_3Rep.Phi pAct ur : ℝ) from N4_3Rep.Phi_mono pAct hr.1),
         (show (N4_3Rep.Phi pAct ur : ℝ) ≤ (N4_3Rep.Phi pAct u₂ : ℝ) from N4_3Rep.Phi_mono pAct hr.2).trans_eq (congrArg Subtype.val hu₂)⟩
      have hmem := (hball (show dist (N4_3Rep.Phi pAct ur : ℝ) t < δ by
        rw [Real.dist_eq, abs_lt]; dsimp only [r₁, r₂] at hPhi_r; constructor <;> linarith [hPhi_r.1, hPhi_r.2])).1
      have hrun_d : d.run (N4_3Rep.Phi pAct ur : ℝ) = c.chart (a.path.run r) := by
        rw [hd_raw, N61_1.run_of_mem (N4_3Rep.Phi pAct ur).2,
          N1_1.rep_ofRaw_Phi hLd ur]; rfl
      obtain ⟨z, hz, hzr⟩ := hhalf
      have hmem_dom : localCoord c.chart z ∈ QH := (hdom ▸ mem_image_of_mem _ hz).1
      have hpt := (N17_2Chart.pt_value (hgeom.finite_on_cl hnd z (le_of_lt hz))).symm
      change d.run (N4_3Rep.Phi pAct ur : ℝ) ∈ s.physicalRay at hmem
      rw [hrun_d, ← hzr, hpt] at hmem
      obtain ⟨x, _, hx⟩ := hmem
      have : localCoord c.chart z = (x : ℂ) := OnePoint.coe_injective hx.symm
      rw [this] at hmem_dom; simp [QuantumZipper.H] at hmem_dom
    have hgood := PathMeasurable.good_of_generated hgen
    have hpath_raw : a.path = Curve.ofRaw (PathMeasurable.raw a) := PathMeasurable.path_eq_raw hgood
    have hLpos : 0 < Curve.clock (PathMeasurable.raw a) 1 := by
      refine N5_2.clock_pos_of_ne (PathMeasurable.raw a) (a := (0 : unitInterval)) (b := (1 : unitInterval)) fun h01 => (zero_ne_one (α := ℝ)) ?_
      refine hasimp unitInterval.zero_mem unitInterval.one_mem ?_
      have hst : a.path.start = PathMeasurable.raw a 0 := hpath_raw ▸ N4_3Rep.start_ofRaw _
      have hfn : a.path.finish = PathMeasurable.raw a 1 := hpath_raw ▸ N4_3Rep.finish_ofRaw _
      exact hst.trans (h01.trans hfn.symm)
    obtain ⟨v₁, hv₁⟩ := N4_3Rep.Phi_surj (PathMeasurable.raw a) hLpos u₁
    obtain ⟨v₂, hv₂⟩ := N4_3Rep.Phi_surj (PathMeasurable.raw a) hLpos u₂
    have hv12 : v₁ < v₂ := by
      by_contra hle; push_neg at hle
      have hmono := N4_3Rep.Phi_mono (PathMeasurable.raw a) hle
      rw [hv₁, hv₂] at hmono
      exact (not_le.2 hu12) hmono
    have hv2_lt1 : (v₂ : ℝ) < 1 := lt_of_le_of_ne v₂.2.2 fun h1 => by
      have hv2eq : v₂ = 1 := Subtype.ext h1
      rw [hv2eq, N4_3Rep.Phi_one _ hLpos] at hv₂
      exact hu2_lt1.ne (congrArg Subtype.val hv₂).symm
    let t₁ : ℝ≥0 := ((v₁ : ℝ) / (1 - (v₁ : ℝ))).toNNReal
    let t₂ : ℝ≥0 := ((v₂ : ℝ) / (1 - (v₂ : ℝ))).toNNReal
    have hv1_lt1 : (v₁ : ℝ) < 1 := lt_trans (show (v₁ : ℝ) < v₂ from hv12) hv2_lt1
    have ht12 : t₁ < t₂ := by
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (div_nonneg v₁.2.1 (sub_pos.2 hv1_lt1).le),
          Real.coe_toNNReal _ (div_nonneg v₂.2.1 (sub_pos.2 hv2_lt1).le),
          div_lt_div_iff₀ (sub_pos.2 hv1_lt1) (sub_pos.2 hv2_lt1)]
      nlinarith [show (v₁ : ℝ) < v₂ from hv12]
    have ht2l : (t₂ : ℝ≥0∞) < a.life := by
      by_contra hge
      have hconst_tail : ∀ v : unitInterval, v₂ ≤ v → PathMeasurable.raw a v = a.endPoint := fun v hv => by
        rw [PathMeasurable.raw_apply, if_pos hgood]
        by_cases hv1' : (v : ℝ) = 1
        · exact (Subtype.ext hv1' : v = 1) ▸ N6_2.fromTime_one a
        · have hvlt : (v : ℝ) < 1 := lt_of_le_of_ne v.2.2 hv1'
          have hmono : (v₂ : ℝ) / (1 - (v₂ : ℝ)) ≤ (v : ℝ) / (1 - (v : ℝ)) := by
            rw [div_le_div_iff₀ (sub_pos.2 hv2_lt1) (sub_pos.2 hvlt)]; nlinarith [show (v₂ : ℝ) ≤ v from hv]
          have hle_t : a.life ≤ (((v : ℝ) / (1 - (v : ℝ))).toNNReal : ℝ≥0∞) :=
            (not_lt.1 hge).trans (ENNReal.coe_le_coe.2 (Real.toNNReal_le_toNNReal hmono))
          unfold Stage.fromTime; rw [if_pos hvlt, hgen.2.2.1 _ hle_t]
          unfold Stage.endPoint
          by_cases htop' : a.life = ⊤
          · exfalso; rw [htop'] at hle_t; exact ENNReal.coe_ne_top (top_le_iff.1 hle_t)
          · rw [if_neg htop']
      have hck := N1_1.clock_eq_of_const (PathMeasurable.raw a) (show v₂ ≤ 1 from v₂.2.2)
        (fun v hv _ => (hconst_tail v hv).trans (hconst_tail v₂ le_rfl).symm)
      have hPhi1 : N4_3Rep.Phi (PathMeasurable.raw a) v₂ = 1 := Subtype.ext (by
        rw [N4_3Rep.Phi_coe _ hLpos, hck, div_self hLpos.ne']; rfl)
      rw [hPhi1] at hv₂; exact hu2_lt1.ne (congrArg Subtype.val hv₂).symm
    obtain ⟨u', hu', hu'_pos⟩ := not_real_interval_of_generated hgen hW hW0 ht12 ht2l
    let vu : unitInterval := ⟨(u' : ℝ) / (1 + (u' : ℝ)), div_nonneg u'.coe_nonneg (by positivity),
      (div_le_one (by positivity)).2 (by linarith)⟩
    have hvu_eq : ((vu : ℝ) / (1 - (vu : ℝ))).toNNReal = u' := by
      have h1 : 1 - (vu : ℝ) = 1 / (1 + (u' : ℝ)) := by
        dsimp only [vu]; field_simp [show (1 : ℝ) + u' ≠ 0 by positivity]; ring
      rw [h1]; dsimp only [vu]; rw [div_div_eq_mul_div, div_one, div_mul_cancel₀ _ (by positivity), Real.toNNReal_coe]
    have hvu1 : v₁ ≤ vu := by
      show (v₁ : ℝ) ≤ (u' : ℝ) / (1 + (u' : ℝ)); rw [le_div_iff₀ (by positivity)]
      have : (v₁ : ℝ) / (1 - (v₁ : ℝ)) ≤ (u' : ℝ) := by
        rw [← Real.coe_toNNReal _ (div_nonneg v₁.2.1 (sub_pos.2 hv1_lt1).le)]
        exact NNReal.coe_le_coe.2 hu'.1.le
      rw [div_le_iff₀ (sub_pos.2 hv1_lt1)] at this; nlinarith
    have hvu2 : vu ≤ v₂ := by
      show (u' : ℝ) / (1 + (u' : ℝ)) ≤ (v₂ : ℝ); rw [div_le_iff₀ (by positivity)]
      have : (u' : ℝ) ≤ (v₂ : ℝ) / (1 - (v₂ : ℝ)) := by
        rw [← Real.coe_toNNReal _ (div_nonneg v₂.2.1 (sub_pos.2 hv2_lt1).le)]
        exact NNReal.coe_le_coe.2 hu'.2.le
      rw [le_div_iff₀ (sub_pos.2 hv2_lt1)] at this; nlinarith
    have hrun_eq : a.path.run (N4_3Rep.Phi (PathMeasurable.raw a) vu) = pt (a.η u') := by
      rw [hpath_raw, N61_1.run_of_mem (N4_3Rep.Phi (PathMeasurable.raw a) vu).2,
        N1_1.rep_ofRaw_Phi hLpos vu,
        PathMeasurable.raw_apply, if_pos hgood]
      have hvu_lt1 : (vu : ℝ) < 1 := (div_lt_one (by positivity)).2 (by linarith)
      unfold Stage.fromTime; rw [if_pos hvu_lt1, hvu_eq]
    exact hnot_half _ ⟨(congrArg Subtype.val hv₁).symm.trans_le (show (N4_3Rep.Phi (PathMeasurable.raw a) v₁ : ℝ) ≤ (N4_3Rep.Phi (PathMeasurable.raw a) vu : ℝ) from N4_3Rep.Phi_mono _ hvu1),
      (show (N4_3Rep.Phi (PathMeasurable.raw a) vu : ℝ) ≤ (N4_3Rep.Phi (PathMeasurable.raw a) v₂ : ℝ) from N4_3Rep.Phi_mono _ hvu2).trans_eq (congrArg Subtype.val hv₂)⟩ (hrun_eq.symm ▸ ⟨a.η u', hu'_pos, rfl⟩)
  have hdis_tr : c.past.trace ∩ d.trace = {c.past.finish} := by
    ext z; constructor
    · rintro ⟨hz1, hz2⟩
      rw [hd_raw, N4_1.trace_ofRaw] at hz2; obtain ⟨r, rfl⟩ := hz2
      dsimp only [pAct, ContinuousMap.coe_mk] at hz1 ⊢
      rcases ha_cases r r.2 with hr0 | hrp | ⟨w, hw, hrH⟩ | ⟨x, hx, hrR⟩
      · exact mem_singleton_iff.2 (by rw [hr0, hfin_c])
      · exact (hgeom.pole_not_mem hnd (by rwa [hrp, hpole] at hz1)).elim
      · exfalso
        have hpt := (N17_2Chart.pt_value (hgeom.finite_on_cl hnd w (le_of_lt hw))).symm
        have hmem := hdom ▸ mem_image_of_mem (localCoord c.chart) hw
        rw [← hrH, hpt] at hz1
        exact hmem.2 (N7_3Base.mem_fillH_of_mem ⟨hmem.1, hz1⟩)
      · exfalso
        rw [← hrR] at hz1
        exact Set.disjoint_left.1 hs_disj ⟨realPt x, ⟨x, hx, rfl⟩, rfl⟩ hz1
    · rintro rfl
      exact ⟨⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩, ⟨0, ⟨le_rfl, zero_le_one⟩, hd_start.trans hfin_c.symm⟩⟩
  have hd_disj_opp : Disjoint d.trace s.opp.physicalRay := Set.disjoint_left.2 fun z hz1 hz2 => by
    rw [hd_raw, N4_1.trace_ofRaw] at hz1; obtain ⟨r, rfl⟩ := hz1
    dsimp only [pAct, ContinuousMap.coe_mk] at hz2
    rcases ha_cases r r.2 with hr0 | hrp | ⟨w, hw, hrH⟩ | ⟨x, hx, hrR⟩
    · exact Set.disjoint_left.1 hpc.disj_opp
        (by rw [hr0, ← hfin_c]; exact ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩) hz2
    · obtain ⟨y, _, hy⟩ := hz2
      rw [hrp, hpole] at hy
      exact OnePoint.coe_ne_infty (y : ℂ) hy
    · have hpt := (N17_2Chart.pt_value (hgeom.finite_on_cl hnd w (le_of_lt hw))).symm
      have hmem := (hdom ▸ mem_image_of_mem (localCoord c.chart) hw).1
      obtain ⟨y, _, hy⟩ := hz2
      rw [← hrH, hpt] at hy
      have heq_y : value (c.chart (pt w)) = (y : ℂ) := OnePoint.coe_injective hy.symm
      change value (c.chart (pt w)) ∈ QH at hmem
      rw [heq_y] at hmem; simp [QuantumZipper.H] at hmem
    · have h1 := hs_ray x hx
      rw [← hrR] at hz2
      obtain ⟨a1, ha1, h1'⟩ := h1; obtain ⟨a2, ha2, h2'⟩ := hz2
      have heq := Complex.ofReal_injective (OnePoint.coe_injective (h1'.trans h2'.symm))
      subst heq; have : 0 < s.sign * a1 := ha1; have : 0 < -s.sign * a1 := by simpa [Side.ray, Side.opp_sign] using ha2
      linarith
  unfold Cursor.activeStep
  dsimp only
  split_ifs with htop
  · -- Terminal active branch (`a.life = ⊤`, `done = true`)!
    have hd_fin : d.finish = pole := by rw [hd_raw, N4_3Rep.finish_ofRaw]; change c.chart (a.path.finish) = pole; rw [hlife_top htop, hpole]
    refine ⟨⟨hwok, pieceSpec_join_active hpc hd_simp (hfin_c.trans hd_start.symm) hdis_tr
        hd_in_cl hd_disj_opp hd_no_real,
      by dsimp only [Cursor.complete]; exact (N7_3Base.curve_finish_join (hfin_c.trans hd_start.symm)).trans hd_fin,
      fun h => by simp [Cursor.complete] at h,
      fun h => by simp [Cursor.complete] at h,
      fun h => by simp [Cursor.complete] at h⟩,
      fun h => by simp [Cursor.complete] at h⟩
  · -- Finite active branch (`a.life < ⊤`, `t = a.life.toNNReal`, `done = false`)!
    set t := a.life.toNNReal
    have ht_eq : (t : ℝ≥0∞) = a.life := ENNReal.coe_toNNReal htop
    obtain ⟨hwok', hcnt_lt, hnr_rw, hforceL, hforceR⟩ := hlife_fin t ht_eq
    have ht_pos : 0 < t := by
      by_contra h0; simp only [not_lt, le_zero_iff] at h0
      have hfin_eq : a.path.finish = a.path.start := by
        have hgood := PathMeasurable.good_of_generated hgen
        rw [PathMeasurable.path_eq_raw hgood, N4_3Rep.start_ofRaw, N4_3Rep.finish_ofRaw,
          PathMeasurable.raw_apply, if_pos hgood, PathMeasurable.raw_apply, if_pos hgood]
        change a.fromTime 1 = a.fromTime 0
        unfold Stage.fromTime Stage.endPoint
        rw [if_neg (lt_irrefl (1 : ℝ)), if_neg htop, if_pos (show (0 : ℝ) < 1 by norm_num),
          zero_div, Real.toNNReal_zero, show a.life.toNNReal = 0 from h0]
      exact (zero_ne_one (α := ℝ)) (hasimp unitInterval.zero_mem unitInterval.one_mem hfin_eq.symm)
    have hzc := N42_1ClosedChart.zipChart_closed hgen hW hW0 ht_pos ht_eq.le
    have hd_fin : d.finish = c.chart (a.zipChart t (pt 0)) := by
      have hgood := PathMeasurable.good_of_generated hgen
      have hafin : a.path.finish = pt (a.η t) := by
        rw [PathMeasurable.path_eq_raw hgood, N4_3Rep.finish_ofRaw, PathMeasurable.raw_apply, if_pos hgood]
        change a.fromTime 1 = pt (a.η t)
        unfold Stage.fromTime Stage.endPoint
        rw [if_neg (lt_irrefl (1 : ℝ)), if_neg htop]
      rw [hd_raw, N4_3Rep.finish_ofRaw]; change c.chart a.path.finish = _; rw [hafin, hzc.2.2.2.1]
    have ha_no_pole : pole ∉ a.path.trace := by
      rintro ⟨r, hr, hrp⟩
      have hgood := PathMeasurable.good_of_generated hgen
      have hmem : pole ∈ (Curve.ofRaw (PathMeasurable.raw a)).trace :=
        (PathMeasurable.path_eq_raw hgood) ▸ ⟨r, hr, hrp⟩
      rw [N15_3G1Cut.trace_ofRaw] at hmem
      obtain ⟨v, hv⟩ := hmem
      rw [PathMeasurable.raw_apply, if_pos hgood] at hv
      unfold Stage.fromTime at hv
      split_ifs at hv
      · exact OnePoint.coe_ne_infty _ hv
      · unfold Stage.endPoint at hv; rw [if_neg htop] at hv; exact OnePoint.coe_ne_infty _ hv
    refine ⟨⟨hwok', pieceSpec_join_active hpc hd_simp (hfin_c.trans hd_start.symm) hdis_tr
        hd_in_cl hd_disj_opp hd_no_real,
      by dsimp only; exact (N7_3Base.curve_finish_join (hfin_c.trans hd_start.symm)).trans hd_fin,
      fun _ hmem => by
        rw [N7_3Pocket.trace_join (hfin_c.trans hd_start.symm)] at hmem
        rcases hmem with h1 | ⟨r, hr, h2⟩
        · exact hgeom.pole_not_mem hnd h1
        · have hp_mem : pole ∈ d.trace := ⟨r, hr, h2⟩
          rw [N7_3Base.curve_trace_map isClosed_closure.isCompact hcont ha_cl] at hp_mem
          obtain ⟨q, ⟨rq, hrq, rfl⟩, h2'⟩ := hp_mem
          rcases ha_cases rq hrq with hr0 | hrp | ⟨w, hw, hrH⟩ | ⟨x, hx, hrR⟩
          · exact hgeom.finite_on_cl hnd 0 (by simp) (by rwa [hr0] at h2')
          · exact ha_no_pole ⟨rq, hrq, hrp⟩
          · exact hgeom.finite_on_cl hnd w (le_of_lt hw) (by rwa [← hrH] at h2')
          · exact hgeom.finite_on_cl hnd (x : ℂ) (by simp) (by rwa [← hrR] at h2'),
      fun _ z hzim => by
        have hzcl : pt z ∈ closure half := N1_1.pt_mem_cl hzim
        have huz := hzc.2.2.2.2.2 hzcl
        have hpt_z : a.zipChart t (pt z) = pt (extendFrom QH (QuantumZipper.fwdMapInv a.toDrive.realDriver t) z) := by
          rw [huz, N4_6Zip.uzChart_coe_of_mem (show z ∈ QuantumZipper.Hbar from hzim)]
        have him_z : 0 ≤ (extendFrom QH (QuantumZipper.fwdMapInv a.toDrive.realDriver t) z).im := by
          have hm := hzc.2.1 hzcl; rw [hpt_z] at hm
          by_contra hneg; push_neg at hneg
          have hmem_cl := mem_closure_iff.1 hm _
            (isOpen_iff_mem_nhds.2 fun w (hw : w ≠ pole ∧ (value w).im < 0) =>
              Filter.inter_mem (isOpen_ne.mem_nhds hw.1) ((Complex.continuous_im.continuousAt.comp
                (N4_5.continuousAt_value hw.1)).preimage_mem_nhds (isOpen_Iio.mem_nhds hw.2)))
            ⟨OnePoint.coe_ne_infty _, by simpa [value, pt] using hneg⟩
          obtain ⟨_, ⟨_, hwim⟩, ⟨u, huH, rfl⟩⟩ := hmem_cl
          simp [value, pt] at hwim; linarith [show (0 : ℝ) < u.im from huH]
        show c.chart (a.zipChart t (pt z)) ≠ pole
        rw [hpt_z]; exact hgeom.finite_on_cl hnd _ him_z,
      fun _ => ?_⟩, fun _ => hcnt_lt⟩
    · -- Complete inline `chart_spec` for `c' = c.activeStep k` (`c.chart ∘ a.zipChart t`)!
      let W := a.toDrive.realDriver
      have hWc : Continuous W := hW.comp continuous_real_toNNReal
      have hW0' : W 0 = 0 := by simpa [W, Drive.realDriver] using hW0
      have hWt : W t = a.W t := by simp [W, Drive.realDriver]
      have hη := InteractingSLE.GB7a.isLoewnerTraceLT_of_agree hgen.1 ht_eq.le (U := W) fun _ _ _ => rfl
      have hηc : ContinuousOn (fun r : ℝ => a.η r.toNNReal) (Icc 0 (t : ℝ)) :=
        hgen.1.2.1.comp continuous_real_toNNReal.continuousOn fun r hr =>
          (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hr.2)).trans ht_eq.le
      have hB := InteractingSLE.TraceClose.hasBdryLimits_of_isLoewnerTraceLT hη hWc hW0' (NNReal.coe_pos.2 ht_pos) hηc
      have htip : extendFrom QH (QuantumZipper.fwdMapInv W t) 0 = a.η t := by
        simpa only [Real.toNNReal_coe] using InteractingSLE.TraceClose.extendFrom_zero_eq hη hWc hW0' (NNReal.coe_pos.2 ht_pos) hηc
      have hfill_a : QuantumZipper.fwdHull W t = InteractingSLE.fillH (a.track t) := by
        have h1 := InteractingSLE.TraceClose.fwdHull_eq_fillH_of_isLoewnerTraceLT hη hWc hW0' (NNReal.coe_pos.2 ht_pos) hηc
        rwa [N2_8.image_real_Icc a.η t.coe_nonneg, Real.toNNReal_coe] at h1
      have ha_track_eq : a.path.trace = pt '' a.track t := by
        have hgood := PathMeasurable.good_of_generated hgen
        rw [PathMeasurable.path_eq_raw hgood, N15_3G1Cut.trace_ofRaw]
        ext z; constructor
        · rintro ⟨v, rfl⟩
          rw [PathMeasurable.raw_apply, if_pos hgood]; unfold Stage.fromTime
          split_ifs with hv1
          · set r' := ((v : ℝ) / (1 - (v : ℝ))).toNNReal
            by_cases hle : r' ≤ t
            · exact ⟨a.η r', ⟨r', ⟨bot_le, hle⟩, rfl⟩, rfl⟩
            · have hge : a.life ≤ (r' : ℝ≥0∞) := ht_eq ▸ ENNReal.coe_le_coe.2 (le_of_not_ge hle)
              exact ⟨a.η t, ⟨t, ⟨bot_le, le_rfl⟩, rfl⟩, by rw [hgen.2.2.1 r' hge]⟩
          · unfold Stage.endPoint; rw [if_neg htop]; exact ⟨a.η t, ⟨t, ⟨bot_le, le_rfl⟩, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩
          rcases eq_or_lt_of_le hr.2 with rfl | hlt
          · refine ⟨1, ?_⟩
            rw [PathMeasurable.raw_apply, if_pos hgood]
            change a.fromTime 1 = pt (a.η t)
            unfold Stage.fromTime Stage.endPoint; rw [if_neg (lt_irrefl (1 : ℝ)), if_neg htop]
          · let vr : unitInterval := ⟨(r : ℝ) / (1 + (r : ℝ)), div_nonneg r.coe_nonneg (by positivity),
              (div_le_one (by positivity)).2 (by linarith)⟩
            refine ⟨vr, ?_⟩
            rw [PathMeasurable.raw_apply, if_pos hgood]; unfold Stage.fromTime
            have h1 : 1 - (vr : ℝ) = 1 / (1 + (r : ℝ)) := by dsimp only [vr]; field_simp [show (1 : ℝ) + r ≠ 0 by positivity]; ring
            have hvr_lt1 : (vr : ℝ) < 1 := (div_lt_one (by positivity)).2 (by linarith)
            have h2 : ((vr : ℝ) / (1 - (vr : ℝ))).toNNReal = r := by
              rw [h1]; dsimp only [vr]; rw [div_div_eq_mul_div, div_one, div_mul_cancel₀ _ (by positivity), Real.toNNReal_coe]
            rw [if_pos hvr_lt1, h2]
      have hZ_real : ∀ x : ℝ, a.zipChart t (realPt x) = pt (extendFrom QH (a.unzip t) (x : ℂ)) := fun x => by
        have he := hzc.2.2.2.2.2 (N4_5J.realPt_mem_closure x)
        change a.zipChart t (pt (x : ℂ)) = _
        exact he.trans (N4_6Zip.uzChart_coe_of_mem (by simp [QuantumZipper.Hbar] : (x : ℂ) ∈ QuantumZipper.Hbar))
      -- 1. Every `y ∈ s.opp.ray` is alive through time `t` (`Aux10.exists_isForwardSol_of_notMem_closure` + `R6FdLand` + `hadisj`)!
      have hopp_alive : ∀ y : ℝ, y ∈ s.opp.ray → ∃ u : ℝ → ℂ, QuantumZipper.IsForwardSol W (y : ℂ) t u := fun y hy => by
        have hy0 : y ≠ 0 := fun h0 => by rw [h0] at hy; simp [Side.ray] at hy
        refine InteractingSLE.Aux10.exists_isForwardSol_of_notMem_closure hWc hW0' t.coe_nonneg hy0 fun hmem => ?_
        rw [hfill_a] at hmem
        have hZcomp : IsCompact (a.track t) := isCompact_Icc.image (N2_5.continuous_eta_of_generated hgen)
        have hZH : a.track t ⊆ QuantumZipper.Hbar := fun _ ⟨r, hr, hz⟩ =>
          hz ▸ hgen.2.1 r ((ENNReal.coe_le_coe.2 hr.2).trans ht_eq.le)
        cases s with
        | right =>
          have hyn : y < 0 := by have : 0 < (-1 : ℝ) * y := hy; linarith
          obtain ⟨z, hz, him, hre⟩ := InteractingSLE.Sec7.R6Fd.exists_real_le_of_mem_closure_fillH hZcomp hZH hmem
          have hz_eq : pt z = realPt z.re := by congr 1; exact Complex.ext rfl (by simp [him])
          exact Set.disjoint_left.1 hadisj (ha_track_eq ▸ mem_image_of_mem pt hz)
            ⟨z.re, by show 0 < (-1 : ℝ) * z.re; linarith, hz_eq.symm⟩
        | left =>
          have hyp : 0 < y := by simpa [Side.opp, Side.ray, Side.sign] using hy
          obtain ⟨z, hz, him, hre⟩ := InteractingSLE.Sec7.R6Fd.exists_real_ge_of_mem_closure_fillH hZcomp hZH hmem
          have hz_eq : pt z = realPt z.re := by congr 1; exact Complex.ext rfl (by simp [him])
          exact Set.disjoint_left.1 hadisj (ha_track_eq ▸ mem_image_of_mem pt hz)
            ⟨z.re, by show 0 < (1 : ℝ) * z.re; linarith, hz_eq.symm⟩
      -- 2. Cumulative preservation at EVERY alive point `y ∈ d_side.ray` (`hforceL`, `hforceR`, `rightImg_mono_index`, `alive_of_le_point`)!
      have hcum_reword_alive : ∀ (d_side : Side) {y : ℝ} {u : ℝ → ℂ}, y ∈ d_side.ray →
          QuantumZipper.IsForwardSol W (y : ℂ) t u →
          (a.reword c.w t).cum d_side |(u t).re| = c.w.cum d_side |y| := by
        intro d_side y u hy hu
        have hfu : QuantumZipper.fwdMap W t (y : ℂ) = u t :=
          QuantumZipper.F1.fwdMap_eq_of_isForwardSol hu ⟨t.coe_nonneg, le_rfl⟩
        cases d_side with
        | right =>
          have hyp : 0 < y := by simpa [Side.ray, Side.sign] using hy
          have hal : InteractingSLE.MartChar.RealFlow.Alive W y t :=
            ⟨_, InteractingSLE.WangWu.isPosSol_of_isForwardSol hWc hW0' hyp hu⟩
          have hflow := InteractingSLE.WangWu.rightImg_sub_eq_re_fwdMap hWc hW0' t.coe_nonneg hyp hu
          rw [hfu] at hflow
          have hx_pos : 0 < (u t).re := by
            have := hal.lt_gImg hWc ⟨t.coe_nonneg, le_rfl⟩
            rw [← InteractingSLE.MartChar.RealFlow.rightImg_eq_gImg hWc t.coe_nonneg hal] at this
            linarith
          have hlen := N15_1M.length_right_rw (a := a) (w := c.w) (t := t)
          change (∑ j : Fin (a.reword c.w t).right.length,
              if |(a.reword c.w t).xR j| ≤ |(u t).re| then (a.reword c.w t).ρR j else 0) =
            (∑ j : Fin c.w.right.length, if |c.w.xR j| ≤ |y| then c.w.ρR j else 0)
          refine Finset.sum_equiv (finCongr hlen) (fun _ => by simp only [Finset.mem_univ]) fun j _ => ?_
          have hxj : (a.reword c.w t).xR j = InteractingSLE.MartChar.RealFlow.rightImg W (c.w.xR (Fin.cast hlen j)) t - a.W t := by
            rw [N15_1M.xR_rw (a := a) (w := c.w) (t := t) j, hforceR]
          have hge0' : 0 ≤ (a.reword c.w t).xR j := hwok'.1.2.2.2 j
          have hge0 : 0 ≤ c.w.xR (Fin.cast hlen j) := hwok.1.2.2.2 (Fin.cast hlen j)
          have hiff : |(a.reword c.w t).xR j| ≤ |(u t).re| ↔ |c.w.xR (Fin.cast hlen j)| ≤ |y| := by
            rw [abs_of_nonneg hge0', abs_of_pos hx_pos, abs_of_nonneg hge0, abs_of_pos hyp, hxj, ← hflow, hWt]
            constructor
            · intro hle; by_contra hgt; push_neg at hgt
              have hal_j := InteractingSLE.Theorem14.GW2Nu.alive_of_le_point hWc t.coe_nonneg hal hgt.le
              have hstrict : InteractingSLE.MartChar.RealFlow.gImg W y t <
                  InteractingSLE.MartChar.RealFlow.gImg W (c.w.xR (Fin.cast hlen j)) t := by
                have hsol_j := InteractingSLE.WangWu.isForwardSol_of_alive hWc hal_j
                have hord := N7_3Pocket.forward_real_order hWc hW0' t.coe_nonneg
                  (show y ∈ Side.right.ray from hy) (show c.w.xR (Fin.cast hlen j) ∈ Side.right.ray from by
                    show 0 < (1 : ℝ) * _; linarith)
                  hu hsol_j (by rw [abs_of_pos hyp, abs_of_pos (hyp.trans hgt)]; exact hgt)
                have h1 := InteractingSLE.WangWu.rightImg_sub_eq_re_fwdMap hWc hW0' t.coe_nonneg (hyp.trans hgt) hsol_j
                rw [InteractingSLE.MartChar.RealFlow.rightImg_eq_gImg hWc t.coe_nonneg hal_j] at h1
                rw [InteractingSLE.MartChar.RealFlow.rightImg_eq_gImg hWc t.coe_nonneg hal] at hflow
                have hord' : (u t).re < (QuantumZipper.fwdMap W t (c.w.xR (Fin.cast hlen j) : ℂ)).re := by
                  have h' := hord; simp only [Side.sign, one_mul] at h'
                  rw [← QuantumZipper.F1.fwdMap_eq_of_isForwardSol hsol_j ⟨t.coe_nonneg, le_rfl⟩] at h'; exact h'
                linarith
              rw [InteractingSLE.MartChar.RealFlow.rightImg_eq_gImg hWc t.coe_nonneg hal,
                  InteractingSLE.MartChar.RealFlow.rightImg_eq_gImg hWc t.coe_nonneg hal_j] at hle
              linarith
            · intro hle
              have := InteractingSLE.MartChar.RealFlow.rightImg_mono_index hWc t.coe_nonneg hle
              linarith
          have hρ : (a.reword c.w t).ρR j = c.w.ρR (Fin.cast hlen j) :=
            N15_1M.ρR_rw (a := a) (w := c.w) (t := t) j
          change (if |(a.reword c.w t).xR j| ≤ |(u t).re| then (a.reword c.w t).ρR j else 0) =
            (if |c.w.xR (Fin.cast hlen j)| ≤ |y| then c.w.ρR (Fin.cast hlen j) else 0)
          rw [hρ]; by_cases hc : |(a.reword c.w t).xR j| ≤ |(u t).re|
          · rw [if_pos hc, if_pos (hiff.1 hc)]
          · rw [if_neg hc, if_neg (mt hiff.2 hc)]
        | left =>
          have hyn : y < 0 := by have : 0 < (-1 : ℝ) * y := hy; linarith
          obtain ⟨u', hu'⟩ := (InteractingSLE.LP.exists_isForwardSol_neg_iff (W := W) (z := (y : ℂ)) (T := (t : ℝ))).2 ⟨u, hu⟩
          have hal : InteractingSLE.MartChar.RealFlow.Alive (-W) (-y) t :=
            ⟨_, InteractingSLE.WangWu.isPosSol_of_isForwardSol (Continuous.neg hWc) (by simp [hW0']) (neg_pos.2 hyn)
              (by simpa [InteractingSLE.LP.reflectC] using hu')⟩
          have hflow := InteractingSLE.WangWu.neg_rightImg_neg_sub_eq_re_fwdMap hWc hW0' t.coe_nonneg hyn hu
          rw [hfu] at hflow
          have hx_neg : (u t).re < 0 := by
            have := hal.lt_gImg (Continuous.neg hWc) ⟨t.coe_nonneg, le_rfl⟩
            rw [← InteractingSLE.MartChar.RealFlow.rightImg_eq_gImg (Continuous.neg hWc) t.coe_nonneg hal] at this
            have hneg_lt : -W t < InteractingSLE.MartChar.RealFlow.rightImg (-W) (-y) t := this
            have hflow' : -InteractingSLE.MartChar.RealFlow.rightImg (-W) (-y) t - W t = (u t).re := hflow
            linarith
          have hlen := N15_1M.length_left_rw (a := a) (w := c.w) (t := t)
          change (∑ i : Fin (a.reword c.w t).left.length,
              if |(a.reword c.w t).xL i| ≤ |(u t).re| then (a.reword c.w t).ρL i else 0) =
            (∑ i : Fin c.w.left.length, if |c.w.xL i| ≤ |y| then c.w.ρL i else 0)
          refine Finset.sum_equiv (finCongr hlen) (fun _ => by simp only [Finset.mem_univ]) fun i _ => ?_
          have hxi : (a.reword c.w t).xL i = -InteractingSLE.MartChar.RealFlow.rightImg (-W) (-c.w.xL (Fin.cast hlen i)) t - a.W t := by
            rw [N15_1M.xL_rw (a := a) (w := c.w) (t := t) i, hforceL]; rfl
          have hle0' : (a.reword c.w t).xL i ≤ 0 := hwok'.1.2.1 i
          have hle0 : c.w.xL (Fin.cast hlen i) ≤ 0 := hwok.1.2.1 (Fin.cast hlen i)
          have hiff : |(a.reword c.w t).xL i| ≤ |(u t).re| ↔ |c.w.xL (Fin.cast hlen i)| ≤ |y| := by
            rw [abs_of_nonpos hle0', abs_of_neg hx_neg, abs_of_nonpos hle0, abs_of_neg hyn, hxi, ← hflow, hWt]
            constructor
            · intro hle; by_contra hgt; push_neg at hgt
              have hal_i := InteractingSLE.Theorem14.GW2Nu.alive_of_le_point (Continuous.neg hWc) t.coe_nonneg hal hgt.le
              have hsol_i' := InteractingSLE.WangWu.isForwardSol_neg_of_alive hWc hal_i
              rw [show -((-c.w.xL (Fin.cast hlen i) : ℝ) : ℂ) = (c.w.xL (Fin.cast hlen i) : ℂ) by push_cast; ring] at hsol_i'
              have hord := N7_3Pocket.forward_real_order hWc hW0' t.coe_nonneg
                (show y ∈ Side.left.ray from hy) (show c.w.xL (Fin.cast hlen i) ∈ Side.left.ray from by
                  show 0 < (-1 : ℝ) * _; linarith)
                hu hsol_i' (by rw [abs_of_neg hyn, abs_of_neg (by linarith)]; exact hgt)
              have h1 := InteractingSLE.WangWu.neg_rightImg_neg_sub_eq_re_fwdMap hWc hW0' t.coe_nonneg (by linarith) hsol_i'
              have h1' : -InteractingSLE.MartChar.RealFlow.rightImg (-W) (-c.w.xL (Fin.cast hlen i)) t - W t =
                  (QuantumZipper.fwdMap W t (c.w.xL (Fin.cast hlen i) : ℂ)).re := h1
              have hflow' : -InteractingSLE.MartChar.RealFlow.rightImg (-W) (-y) t - W t = (u t).re := hflow
              have hord' : (QuantumZipper.fwdMap W t (c.w.xL (Fin.cast hlen i) : ℂ)).re < (u t).re := by
                have h' := hord; simp only [Side.sign, neg_mul, one_mul] at h'
                rw [← QuantumZipper.F1.fwdMap_eq_of_isForwardSol hsol_i' ⟨t.coe_nonneg, le_rfl⟩] at h'; linarith
              linarith
            · intro hle
              have hmono : InteractingSLE.MartChar.RealFlow.rightImg (-W) (-c.w.xL (Fin.cast hlen i)) t ≤
                  InteractingSLE.MartChar.RealFlow.rightImg (-W) (-y) t :=
                InteractingSLE.MartChar.RealFlow.rightImg_mono_index (Continuous.neg hWc) t.coe_nonneg hle
              have hflow' : -InteractingSLE.MartChar.RealFlow.rightImg (-W) (-y) t - W t = (u t).re := hflow
              linarith
          have hρ : (a.reword c.w t).ρL i = c.w.ρL (Fin.cast hlen i) :=
            N15_1M.ρL_rw (a := a) (w := c.w) (t := t) i
          change (if |(a.reword c.w t).xL i| ≤ |(u t).re| then (a.reword c.w t).ρL i else 0) =
            (if |c.w.xL (Fin.cast hlen i)| ≤ |y| then c.w.ρL (Fin.cast hlen i) else 0)
          rw [hρ]; by_cases hc : |(a.reword c.w t).xL i| ≤ |(u t).re|
          · rw [if_pos hc, if_pos (hiff.1 hc)]
          · rw [if_neg hc, if_neg (mt hiff.2 hc)]
      -- 3. `e_s = 0` (`s`-edge of the hull is at `0` because `¬ (a.reword c.w t).ready` forces `(a.reword c.w t).cum s 0 ≤ -2`,
      -- so at least one index on side `s` sits at `0`!)
      have he_s_zero : match s with
          | .right => InteractingSLE.MartChar.RealFlow.rightImg W 0 t - a.W t = 0
          | .left => -InteractingSLE.MartChar.RealFlow.rightImg (-W) 0 t - a.W t = 0 := by
        have hcum_s0 : (a.reword c.w t).cum s 0 ≤ -2 := by
          have hav_gt : -2 < avoid k := by unfold avoid; linarith [hk.1]
          have hsum_eq : ∀ d : Side,
              (∑ i ∈ Finset.univ.filter (fun i => (((a.reword c.w t).atSide d).get i).1 = 0),
                (((a.reword c.w t).atSide d).get i).2) = (a.reword c.w t).cum d 0 := fun d => by
            unfold Word.cum; rw [Finset.sum_filter]
            exact Finset.sum_congr rfl fun i _ => by simp [abs_nonpos_iff]
          by_contra hgt; push_neg at hgt
          apply hnr_rw; refine ⟨hwok'.1, ?_⟩
          simp only [ForceWord.ThresholdCondition, not_or, not_le]
          rw [show (∑ i ∈ Finset.univ.filter (fun i => (a.reword c.w t).xL i = 0), (a.reword c.w t).ρL i) =
                (a.reword c.w t).cum .left 0 from hsum_eq .left,
              show (∑ j ∈ Finset.univ.filter (fun j => (a.reword c.w t).xR j = 0), (a.reword c.w t).ρR j) =
                (a.reword c.w t).cum .right 0 from hsum_eq .right]
          cases s
          · exact ⟨hgt, hav_gt.trans_le (hwok'.2 0 le_rfl)⟩
          · exact ⟨hav_gt.trans_le (hwok'.2 0 le_rfl), hgt⟩
        have hex_zero : ∃ i : Fin ((a.reword c.w t).atSide s).length, (((a.reword c.w t).atSide s).get i).1 = 0 := by
          by_contra hnone; push_neg at hnone
          have h0 : (a.reword c.w t).cum s 0 = 0 := by
            unfold Word.cum; refine Finset.sum_eq_zero fun i _ => if_neg ?_
            exact not_le.2 (abs_pos.2 (hnone i))
          linarith
        cases s with
        | right =>
          obtain ⟨j, hj0⟩ := hex_zero
          have hge : 0 ≤ c.w.xR (Fin.cast (N15_1M.length_right_rw (a := a) (w := c.w) (t := t)) j) := hwok.1.2.2.2 _
          have h1 : InteractingSLE.MartChar.RealFlow.rightImg W (c.w.xR (Fin.cast (N15_1M.length_right_rw (a := a) (w := c.w) (t := t)) j)) t - a.W t = 0 := by
            have hj0' : (a.reword c.w t).xR j = 0 := hj0
            rwa [N15_1M.xR_rw (a := a) (w := c.w) (t := t) j, hforceR] at hj0'
          have hle1 : a.W t ≤ InteractingSLE.MartChar.RealFlow.rightImg W 0 t :=
            hWt ▸ InteractingSLE.MartChar.RealFlow.le_rightImg hWc 0 t.coe_nonneg
          have hle2 : InteractingSLE.MartChar.RealFlow.rightImg W 0 t ≤
              InteractingSLE.MartChar.RealFlow.rightImg W (c.w.xR (Fin.cast (N15_1M.length_right_rw (a := a) (w := c.w) (t := t)) j)) t :=
            InteractingSLE.MartChar.RealFlow.rightImg_mono_index hWc t.coe_nonneg hge
          linarith
        | left =>
          obtain ⟨i, hi0⟩ := hex_zero
          have hge : 0 ≤ -c.w.xL (Fin.cast (N15_1M.length_left_rw (a := a) (w := c.w) (t := t)) i) := neg_nonneg.2 (hwok.1.2.1 _)
          have h1 : -InteractingSLE.MartChar.RealFlow.rightImg (-W) (-c.w.xL (Fin.cast (N15_1M.length_left_rw (a := a) (w := c.w) (t := t)) i)) t - a.W t = 0 := by
            have hi0' : (a.reword c.w t).xL i = 0 := hi0
            rwa [N15_1M.xL_rw (a := a) (w := c.w) (t := t) i, hforceL] at hi0'
          have hle1 : -a.W t ≤ InteractingSLE.MartChar.RealFlow.rightImg (-W) 0 t := by
            simpa [hWt] using InteractingSLE.MartChar.RealFlow.le_rightImg (Continuous.neg hWc) 0 t.coe_nonneg
          have hle2 : InteractingSLE.MartChar.RealFlow.rightImg (-W) 0 t ≤
              InteractingSLE.MartChar.RealFlow.rightImg (-W) (-c.w.xL (Fin.cast (N15_1M.length_left_rw (a := a) (w := c.w) (t := t)) i)) t :=
            InteractingSLE.MartChar.RealFlow.rightImg_mono_index (Continuous.neg hWc) t.coe_nonneg hge
          linarith
      -- 4. Define `e_opp` and `y_star'`, prove `e_opp ∈ s.opp.ray`, `y_star' ∈ s.opp.ray`, `a.zipChart t (realPt e_opp) = pt 0`,
      -- and `c'.chart (realPt y_star') = pt 0`!
      let e_opp : ℝ := match s.opp with
        | .right => InteractingSLE.MartChar.RealFlow.rightImg W 0 t - a.W t
        | .left => -InteractingSLE.MartChar.RealFlow.rightImg (-W) 0 t - a.W t
      let y_star' : ℝ := if y_star = 0 then e_opp else match s.opp with
        | .right => InteractingSLE.MartChar.RealFlow.rightImg W y_star t - a.W t
        | .left => -InteractingSLE.MartChar.RealFlow.rightImg (-W) (-y_star) t - a.W t
      have he_opp_ray : e_opp ∈ s.opp.ray := by
        cases s with
        | left =>
          show 0 < (1 : ℝ) * (InteractingSLE.MartChar.RealFlow.rightImg W 0 t - a.W t)
          have hle : a.W t ≤ InteractingSLE.MartChar.RealFlow.rightImg W 0 t :=
            hWt ▸ InteractingSLE.MartChar.RealFlow.le_rightImg hWc 0 t.coe_nonneg
          have hne : InteractingSLE.MartChar.RealFlow.rightImg W 0 t ≠ a.W t := fun heq => by
            obtain ⟨him, hre⟩ := InteractingSLE.Restart.FlowStopIdentLL.real_tip_of_rightImg_eq
              hWc hW0' t.coe_nonneg hB htip (hWt.symm ▸ heq)
            rcases eq_or_lt_of_le hre with h0 | hpos
            · have hη0 : a.η t = 0 := Complex.ext h0.symm him
              have hfin0 : a.path.finish = a.path.start := by
                have hgood := PathMeasurable.good_of_generated hgen
                rw [PathMeasurable.path_eq_raw hgood, N4_3Rep.finish_ofRaw, N4_3Rep.start_ofRaw,
                  PathMeasurable.raw_apply, if_pos hgood, PathMeasurable.raw_apply, if_pos hgood]
                change a.fromTime 1 = a.fromTime 0
                unfold Stage.fromTime Stage.endPoint
                rw [if_neg (lt_irrefl (1 : ℝ)), if_neg htop, if_pos (show (0 : ℝ) < 1 by norm_num),
                  zero_div, Real.toNNReal_zero, hgen.1.1]
                exact congrArg pt hη0
              exact zero_ne_one (hasimp unitInterval.zero_mem unitInterval.one_mem hfin0.symm)
            · exact Set.disjoint_left.1 hadisj
                (by rw [ha_track_eq]; exact ⟨a.η t, ⟨t, ⟨bot_le, le_rfl⟩, rfl⟩, rfl⟩)
                ⟨(a.η t).re, by show 0 < (1 : ℝ) * (a.η t).re; linarith,
                  show pt (((a.η t).re : ℝ) : ℂ) = pt (a.η t) from congrArg pt (Complex.ext rfl (by simp [him]))⟩
          linarith [lt_of_le_of_ne hle hne.symm]
        | right =>
          show 0 < (-1 : ℝ) * (-InteractingSLE.MartChar.RealFlow.rightImg (-W) 0 t - a.W t)
          have hle : -a.W t ≤ InteractingSLE.MartChar.RealFlow.rightImg (-W) 0 t := by
            simpa [hWt] using InteractingSLE.MartChar.RealFlow.le_rightImg (Continuous.neg hWc) 0 t.coe_nonneg
          have hη' := InteractingSLE.Theorem14.SB.Vo.isLoewnerTraceLT_reflect hη
          have hB' := InteractingSLE.TraceClose.hasBdryLimits_of_isLoewnerTraceLT hη' (Continuous.neg hWc) (by simp [hW0'])
            (NNReal.coe_pos.2 ht_pos) (InteractingSLE.LP.continuous_reflectC.continuousOn.comp hηc fun _ _ => mem_univ _)
          have htip' : extendFrom QH (QuantumZipper.fwdMapInv (-W) t) 0 = InteractingSLE.LP.reflectC (a.η t) := by
            simpa only [Real.toNNReal_coe] using InteractingSLE.TraceClose.extendFrom_zero_eq hη' (Continuous.neg hWc) (by simp [hW0'])
              (NNReal.coe_pos.2 ht_pos) (InteractingSLE.LP.continuous_reflectC.continuousOn.comp hηc fun _ _ => mem_univ _)
          have hne : InteractingSLE.MartChar.RealFlow.rightImg (-W) 0 t ≠ -a.W t := fun heq => by
            obtain ⟨him, hre⟩ := InteractingSLE.Restart.FlowStopIdentLL.real_tip_of_rightImg_eq
              (Continuous.neg hWc) (by simp [hW0']) t.coe_nonneg hB' htip' (by simpa [hWt] using heq)
            simp only [InteractingSLE.LP.reflectC, Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im,
              neg_eq_zero, Left.nonneg_neg_iff] at him hre
            rcases eq_or_lt_of_le hre with h0 | hneg
            · have hη0 : a.η t = 0 := Complex.ext h0 him
              have hfin0 : a.path.finish = a.path.start := by
                have hgood := PathMeasurable.good_of_generated hgen
                rw [PathMeasurable.path_eq_raw hgood, N4_3Rep.finish_ofRaw, N4_3Rep.start_ofRaw,
                  PathMeasurable.raw_apply, if_pos hgood, PathMeasurable.raw_apply, if_pos hgood]
                change a.fromTime 1 = a.fromTime 0
                unfold Stage.fromTime Stage.endPoint
                rw [if_neg (lt_irrefl (1 : ℝ)), if_neg htop, if_pos (show (0 : ℝ) < 1 by norm_num),
                  zero_div, Real.toNNReal_zero, hgen.1.1]
                exact congrArg pt hη0
              exact zero_ne_one (hasimp unitInterval.zero_mem unitInterval.one_mem hfin0.symm)
            · exact Set.disjoint_left.1 hadisj
                (by rw [ha_track_eq]; exact ⟨a.η t, ⟨t, ⟨bot_le, le_rfl⟩, rfl⟩, rfl⟩)
                ⟨(a.η t).re, by show 0 < (-1 : ℝ) * (a.η t).re; linarith,
                  show pt (((a.η t).re : ℝ) : ℂ) = pt (a.η t) from congrArg pt (Complex.ext rfl (by simp [him]))⟩
          linarith [lt_of_le_of_ne hle hne.symm]
      have he_opp_le_ystar' : s.opp.sign * e_opp ≤ s.opp.sign * y_star' := by
        dsimp only [y_star']; split_ifs with hy0
        · exact le_rfl
        · have hyr : y_star ∈ s.opp.ray := hy_star.1.resolve_left hy0
          cases s with
          | left =>
            have hyp : 0 < y_star := by simpa [Side.opp, Side.ray, Side.sign] using hyr
            have := InteractingSLE.MartChar.RealFlow.rightImg_mono_index hWc t.coe_nonneg hyp.le
            simp only [Side.opp, Side.sign, one_mul, e_opp]; linarith
          | right =>
            have hyn : y_star < 0 := by have : 0 < (-1 : ℝ) * y_star := hyr; linarith
            have := InteractingSLE.MartChar.RealFlow.rightImg_mono_index (Continuous.neg hWc) t.coe_nonneg (neg_nonneg.2 hyn.le)
            simp only [Side.opp, Side.sign, neg_mul, one_mul, e_opp]; linarith
      have hy_star'_ray : y_star' ∈ s.opp.ray := lt_of_lt_of_le he_opp_ray he_opp_le_ystar'
      have ha_e_opp_zero : a.zipChart t (realPt e_opp) = pt 0 := by
        rw [hZ_real]; congr 1
        -- Approach `0` along `y_n = s.opp.sign * (1 / (n + 1))` (all alive by `hopp_alive`), whose forward images tend to `e_opp`!
        let yn : ℕ → ℝ := fun n => s.opp.sign * (1 / ((n : ℝ) + 1))
        have hyn_ray : ∀ n, yn n ∈ s.opp.ray := fun n => by
          show 0 < s.opp.sign * (s.opp.sign * (1 / ((n : ℝ) + 1)))
          rw [← mul_assoc, Side.sign_sq, one_mul]; positivity
        have hyn_tend : Tendsto (fun n => (yn n : ℂ)) atTop (𝓝 (0 : ℂ)) := by
          have h1 : Tendsto yn atTop (𝓝 0) := by
            have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul s.opp.sign
            simpa only [mul_zero, yn, one_div] using this
          exact (Complex.continuous_ofReal.continuousAt.tendsto.comp h1).trans (by simp)
        let xn : ℕ → ℝ := fun n => (QuantumZipper.fwdMap W t (yn n : ℂ)).re
        have hxn_ext : ∀ n, extendFrom QH (a.unzip t) (xn n : ℂ) = (yn n : ℂ) := fun n => by
          obtain ⟨u, hu⟩ := hopp_alive (yn n) (hyn_ray n)
          have h1 := InteractingSLE.Sec7.SideHeight.extendFrom_eq_of_isForwardSol' hB hWc hW0' t.coe_nonneg
            (show (yn n : ℂ) ∈ QuantumZipper.Hbar by simp [QuantumZipper.Hbar]) hu
          have h2 : u t = (xn n : ℂ) := by
            have hfu := QuantumZipper.F1.fwdMap_eq_of_isForwardSol hu ⟨t.coe_nonneg, le_rfl⟩
            have him := QuantumZipper.im_isForwardSol_real hWc t.coe_nonneg hu t ⟨t.coe_nonneg, le_rfl⟩
            exact Complex.ext (by simp [xn, hfu]) (by simp [him])
          rwa [h2] at h1
        have hxn_tend : Tendsto (fun n => (xn n : ℂ)) atTop (𝓝[QuantumZipper.Hbar] (e_opp : ℂ)) := by
          refine tendsto_nhdsWithin_iff.2 ⟨Complex.continuous_ofReal.continuousAt.tendsto.comp ?_,
            Eventually.of_forall fun n => by simp [QuantumZipper.Hbar]⟩
          cases s with
          | left =>
            have h1 : ∀ n, e_opp ≤ xn n ∧ xn n ≤ e_opp + 1 / ((n : ℝ) + 1) := fun n => by
              obtain ⟨u, hu⟩ := hopp_alive (yn n) (hyn_ray n)
              have hyp : 0 < yn n := by simpa [yn, Side.opp, Side.sign] using (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity)
              have hfl := InteractingSLE.WangWu.rightImg_sub_eq_re_fwdMap hWc hW0' t.coe_nonneg hyp hu
              have hle1 := InteractingSLE.MartChar.RealFlow.rightImg_mono_index hWc t.coe_nonneg hyp.le
              have hle2 := InteractingSLE.Restart.FlowStopIdentLL.rightImg_le_add_index hWc t.coe_nonneg hyp.le
              have hyn_eq : yn n = 1 / ((n : ℝ) + 1) := by simp [yn, Side.opp, Side.sign]
              dsimp only [xn, e_opp, Side.opp]; rw [← hWt]; rw [hyn_eq] at hle2; constructor <;> linarith
            exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
              (by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add e_opp)
              (fun n => (h1 n).1) (fun n => (h1 n).2)
          | right =>
            have h1 : ∀ n : ℕ, e_opp - 1 / ((n : ℝ) + 1) ≤ xn n ∧ xn n ≤ e_opp := fun n => by
              obtain ⟨u, hu⟩ := hopp_alive (yn n) (hyn_ray n)
              have hyn_lt : yn n < 0 := by
                dsimp only [yn, Side.opp, Side.sign]
                have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
                linarith
              have hfl := InteractingSLE.WangWu.neg_rightImg_neg_sub_eq_re_fwdMap hWc hW0' t.coe_nonneg hyn_lt hu
              have hle1 := InteractingSLE.MartChar.RealFlow.rightImg_mono_index (Continuous.neg hWc) t.coe_nonneg (neg_nonneg.2 hyn_lt.le)
              have hle2 := InteractingSLE.Restart.FlowStopIdentLL.rightImg_le_add_index (Continuous.neg hWc) t.coe_nonneg (neg_nonneg.2 hyn_lt.le)
              have hyn_eq : -yn n = 1 / ((n : ℝ) + 1) := by simp [yn, Side.opp, Side.sign]
              have hle1' : InteractingSLE.MartChar.RealFlow.rightImg (-W) 0 t ≤
                  InteractingSLE.MartChar.RealFlow.rightImg (-W) (-yn n) t := hle1
              have hle2' : InteractingSLE.MartChar.RealFlow.rightImg (-W) (-yn n) t ≤
                  InteractingSLE.MartChar.RealFlow.rightImg (-W) 0 t + 1 / ((n : ℝ) + 1) := by
                have h2 := hle2; rw [sub_zero, ← hyn_eq] at h2; exact h2
              have hfl' : -InteractingSLE.MartChar.RealFlow.rightImg (-W) (-yn n) t - W t = xn n := hfl
              dsimp only [e_opp, Side.opp]; rw [← hWt]; constructor <;> linarith
            exact tendsto_of_tendsto_of_tendsto_of_le_of_le
              (by simpa using (tendsto_const_nhds (x := e_opp)).sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
              tendsto_const_nhds (fun n => (h1 n).1) (fun n => (h1 n).2)
        have hlim := (hB.continuousOn (e_opp : ℂ) (by simp [QuantumZipper.Hbar])).tendsto.comp hxn_tend
        exact tendsto_nhds_unique (hlim.congr (fun n => hxn_ext n)) hyn_tend
      have ha_ystar'_eq : a.zipChart t (realPt y_star') = realPt y_star := by
        dsimp only [y_star']; split_ifs with hy0
        · subst hy0; exact ha_e_opp_zero
        · rw [hZ_real]; congr 1
          have hyr : y_star ∈ s.opp.ray := hy_star.1.resolve_left hy0
          obtain ⟨u, hu⟩ := hopp_alive y_star hyr
          have h1 := InteractingSLE.Sec7.SideHeight.extendFrom_eq_of_isForwardSol' hB hWc hW0' t.coe_nonneg
            (show (y_star : ℂ) ∈ QuantumZipper.Hbar by simp [QuantumZipper.Hbar]) hu
          have h2 : u t = ((match s.opp with
              | .right => InteractingSLE.MartChar.RealFlow.rightImg W y_star t - a.W t
              | .left => -InteractingSLE.MartChar.RealFlow.rightImg (-W) (-y_star) t - a.W t : ℝ) : ℂ) := by
            have hfu := QuantumZipper.F1.fwdMap_eq_of_isForwardSol hu ⟨t.coe_nonneg, le_rfl⟩
            have him := QuantumZipper.im_isForwardSol_real hWc t.coe_nonneg hu t ⟨t.coe_nonneg, le_rfl⟩
            refine Complex.ext ?_ (by simp [him])
            cases s with
            | left =>
              have hyp : 0 < y_star := by simpa [Side.opp, Side.ray, Side.sign] using hyr
              have hfl := InteractingSLE.WangWu.rightImg_sub_eq_re_fwdMap hWc hW0' t.coe_nonneg hyp hu
              rw [hfu, hWt] at hfl; exact hfl.symm
            | right =>
              have hyn : y_star < 0 := by have : 0 < (-1 : ℝ) * y_star := hyr; linarith
              have hfl := InteractingSLE.WangWu.neg_rightImg_neg_sub_eq_re_fwdMap hWc hW0' t.coe_nonneg hyn hu
              rw [hfu, hWt] at hfl; exact hfl.symm
          rwa [h2] at h1
      -- 5. Opposite-side points beyond `e_opp` (and `s`-side points on `s.ray`) have live real preimages!
      have hopp_beyond_live : ∀ x : ℝ, s.opp.sign * (x - e_opp) > 0 →
          ∃ y ∈ s.opp.ray, extendFrom QH (a.unzip t) (x : ℂ) = (y : ℂ) ∧
            ∃ u : ℝ → ℂ, QuantumZipper.IsForwardSol W (y : ℂ) t u ∧ u t = (x : ℂ) := fun x hx => by
        have hxr : x ∈ s.opp.ray := by
          have he : 0 < s.opp.sign * e_opp := he_opp_ray
          show 0 < s.opp.sign * x; rw [mul_sub] at hx; linarith
        have hoff : extendFrom QH (a.unzip t) (x : ℂ) ∉ a.track t := by
          cases s with
          | left => exact N42_1NewBank.right_edge_off hgen hW hW0 ht_pos ht_eq.le (by simpa [e_opp, Side.opp, Side.sign] using hx)
          | right => exact N42_1NewBank.left_edge_off hgen hW hW0 ht_pos ht_eq.le (by
              have h' : 0 < (-1 : ℝ) * (x - (-InteractingSLE.MartChar.RealFlow.rightImg (-W) 0 t - a.W t)) := hx
              change x < -InteractingSLE.MartChar.RealFlow.rightImg (-W) 0 t - a.W t; linarith)
        exact N7_3Pocket.inverse_live hgen hW hW0 ht_pos ht_eq.le hxr hoff
      have hs_ray_live : ∀ x : ℝ, x ∈ s.ray →
          ∃ y ∈ s.ray, extendFrom QH (a.unzip t) (x : ℂ) = (y : ℂ) ∧ (y : ℂ) ∉ a.track t ∧
            ∃ u : ℝ → ℂ, QuantumZipper.IsForwardSol W (y : ℂ) t u ∧ u t = (x : ℂ) := fun x hx => by
        have hoff : extendFrom QH (a.unzip t) (x : ℂ) ∉ a.track t := by
          cases s with
          | right =>
            have hxp : 0 < x := by simpa [Side.ray, Side.sign] using hx
            exact N42_1NewBank.right_edge_off hgen hW hW0 ht_pos ht_eq.le (by
              have he : InteractingSLE.MartChar.RealFlow.rightImg W 0 t - a.W t = 0 := he_s_zero
              change InteractingSLE.MartChar.RealFlow.rightImg W 0 t - a.W t < x; linarith)
          | left =>
            have hxn : x < 0 := by have : 0 < (-1 : ℝ) * x := hx; linarith
            exact N42_1NewBank.left_edge_off hgen hW hW0 ht_pos ht_eq.le (by
              have he : -InteractingSLE.MartChar.RealFlow.rightImg (-W) 0 t - a.W t = 0 := he_s_zero
              change x < -InteractingSLE.MartChar.RealFlow.rightImg (-W) 0 t - a.W t; linarith)
        obtain ⟨y, hy, hyEq, u, hu, hux⟩ := N7_3Pocket.inverse_live hgen hW hW0 ht_pos ht_eq.le hx hoff
        exact ⟨y, hy, hyEq, hyEq ▸ hoff, u, hu, hux⟩
      -- 6. Holomorphicity, injectivity, image, argument lift, and field identity for `c.chart ∘ a.zipChart t`!
      have hud : DifferentiableOn ℂ (a.unzip t) QH := QuantumZipper.RS.differentiableOn_fwdMapInv hWc hW0' t.coe_nonneg
      have hum : MapsTo (a.unzip t) QH QH := fun z hz => QuantumZipper.RS.fwdMapInv_mem_H hWc hW0' t.coe_nonneg hz
      have hui : InjOn (a.unzip t) QH := fun z₁ h1 z₂ h2 he => by
        have := congrArg (QuantumZipper.fwdMap W t) he
        change QuantumZipper.fwdMap W t (QuantumZipper.fwdMapInv W t z₁) = QuantumZipper.fwdMap W t (QuantumZipper.fwdMapInv W t z₂) at this
        rwa [QuantumZipper.RS.fwdMap_fwdMapInv hWc hW0' t.coe_nonneg h1,
             QuantumZipper.RS.fwdMap_fwdMapInv hWc hW0' t.coe_nonneg h2] at this
      have hlc_comp : EqOn (localCoord (c.chart ∘ a.zipChart t)) (localCoord c.chart ∘ a.unzip t) QH := fun z hz => by
        show value (c.chart (a.zipChart t (pt z))) = value (c.chart (pt (a.unzip t z)))
        rw [hzc.2.2.1 z hz]
      have hdiff' : DifferentiableOn ℂ (localCoord (c.chart ∘ a.zipChart t)) QH :=
        (hdiff.comp hud hum).congr hlc_comp
      have hinj' : InjOn (localCoord (c.chart ∘ a.zipChart t)) QH := fun z₁ h1 z₂ h2 he => by
        rw [hlc_comp h1, hlc_comp h2] at he; exact hui h1 h2 (hinj (hum h1) (hum h2) he)
      have hdom' : localCoord (c.chart ∘ a.zipChart t) '' QH = QH \ InteractingSLE.fillH (c.past.join d).finiteTrace := by
        have hEqImg : localCoord (c.chart ∘ a.zipChart t) '' QH = localCoord c.chart '' (QH \ InteractingSLE.fillH (a.track t)) := by
          rw [image_congr hlc_comp, image_comp, ← hfill_a]
          change localCoord c.chart '' (QuantumZipper.fwdMapInv W t '' QH) = _
          rw [QuantumZipper.RS.image_fwdMapInv_H hWc hW0' t.coe_nonneg]
        rw [hEqImg]
        have htr_a_cpt : IsCompact (a.track t) := isCompact_Icc.image (N2_5.continuous_eta_of_generated hgen)
        have htr_j_cpt : IsCompact (c.past.join d).finiteTrace := by
          -- `c.past.join d` misses `pole`!
          have hno_p : pole ∉ (c.past.join d).trace := by
            rw [N7_3Pocket.trace_join (hfin_c.trans hd_start.symm)]
            rintro (h1 | ⟨r, hr, h2⟩)
            · exact hgeom.pole_not_mem hnd h1
            · have hp_mem : pole ∈ d.trace := ⟨r, hr, h2⟩
              rw [N7_3Base.curve_trace_map isClosed_closure.isCompact hcont ha_cl] at hp_mem
              obtain ⟨q, ⟨rq, hrq, rfl⟩, h2'⟩ := hp_mem
              rcases ha_cases rq hrq with hr0 | hrp | ⟨w, hw, hrH⟩ | ⟨x, hx, hrR⟩
              · exact hgeom.finite_on_cl hnd 0 (by simp) (by rwa [hr0] at h2')
              · exact ha_no_pole ⟨rq, hrq, hrp⟩
              · exact hgeom.finite_on_cl hnd w (le_of_lt hw) (by rwa [← hrH] at h2')
              · exact hgeom.finite_on_cl hnd (x : ℂ) (by simp) (by rwa [← hrR] at h2')
          have hcpt : IsCompact (c.past.join d).trace := isCompact_Icc.image (N17_2Window.continuous_run _)
          have hval_c : ContinuousOn value (c.past.join d).trace := fun p hp =>
            (N4_5.continuousAt_value (fun h => hno_p (h ▸ hp))).continuousWithinAt
          have hEqV : (c.past.join d).finiteTrace = value '' (c.past.join d).trace := by
            ext z; constructor
            · intro hz; exact ⟨pt z, hz, rfl⟩
            · rintro ⟨p, hp, rfl⟩; show pt (value p) ∈ (c.past.join d).trace
              rw [N17_2Chart.pt_value (fun h => hno_p (h ▸ hp))]; exact hp
          rw [hEqV]; exact hcpt.image_of_continuousOn hval_c
        have hdom_a_conn : IsPreconnected (QH \ InteractingSLE.fillH (a.track t)) := by
          rw [← hfill_a, ← QuantumZipper.RS.image_fwdMapInv_H hWc hW0' t.coe_nonneg]
          exact N4_1.isConnected_H.isPreconnected.image _ hud.continuousOn
        -- Unboundedness of `U := localCoord c.chart '' (QH \ fillH (a.track t))`:
        have hU_unbdd : ¬ Bornology.IsBounded (localCoord c.chart '' (QH \ InteractingSLE.fillH (a.track t))) := by
          intro hbdd
          obtain ⟨R, hR⟩ := hbdd.subset_ball (0 : ℂ)
          obtain ⟨Ra, hRa⟩ := htr_a_cpt.isBounded.subset_ball (0 : ℂ)
          have hlim_inf : Tendsto (fun n : ℕ => c.chart (pt (((max Ra 0 + 1 + n : ℝ) : ℂ) * I))) atTop (𝓝 pole) := by
            rw [← hpole]
            refine (hcont _ N1_1.pole_mem_closure_half).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_,
              Eventually.of_forall fun n => subset_closure ⟨_, by
                show 0 < (((max Ra 0 + 1 + n : ℝ) : ℂ) * I).im; simp; positivity, rfl⟩⟩)
            have ht1 : Tendsto (fun n : ℕ => ((max Ra 0 + 1 + n : ℝ) : ℂ) * I) atTop (Filter.coclosedCompact ℂ) := by
              rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
              refine tendsto_atTop_mono (fun n => ?_) (tendsto_natCast_atTop_atTop (R := ℝ))
              simp only [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
                abs_of_pos (show (0 : ℝ) < max Ra 0 + 1 + n by positivity)]
              linarith [le_max_right Ra 0]
            exact OnePoint.tendsto_coe_infty.comp ht1
          have hmem_nhds : ({p : Sph | p = pole ∨ R < ‖value p‖}) ∈ 𝓝 pole := by
            have hcomp : IsCompact (pt '' Metric.closedBall (0 : ℂ) R) :=
              (isCompact_closedBall 0 R).image OnePoint.continuous_coe
            have hopen : IsOpen (pt '' Metric.closedBall (0 : ℂ) R)ᶜ := hcomp.isClosed.isOpen_compl
            refine Filter.mem_of_superset (hopen.mem_nhds fun ⟨z, _, hz⟩ => OnePoint.coe_ne_infty z hz) fun p hp => ?_
            by_cases hp0 : p = pole
            · exact Or.inl hp0
            · right; by_contra hle; push_neg at hle
              exact hp ⟨value p, by simpa [Metric.mem_closedBall, dist_eq_norm] using hle, N17_2Chart.pt_value hp0⟩
          obtain ⟨n, hn⟩ := (hlim_inf.eventually hmem_nhds).exists
          let zn : ℂ := ((max Ra 0 + 1 + n : ℝ) : ℂ) * I
          have hzn_H : zn ∈ QH := by show 0 < zn.im; simp [zn]; positivity
          have hzn_not : zn ∉ InteractingSLE.fillH (a.track t) := by
            intro hf
            have h1 := InteractingSLE.fillH_subset_closedBall_zero (r := max Ra 0 + 1 / 2)
              (fun w hw => by
                rw [htr_a_cpt.isClosed.closure_eq] at hw
                have := Metric.mem_ball.1 (hRa hw); rw [Metric.mem_closedBall]; linarith [le_max_left Ra 0]) hf
            rw [Metric.mem_closedBall, dist_zero_right] at h1
            have h2 : ‖zn‖ = max Ra 0 + 1 + n := by
              simp only [zn, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
                abs_of_pos (show (0 : ℝ) < max Ra 0 + 1 + n by positivity)]
            linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
          have hne_p : c.chart (pt zn) ≠ pole := hgeom.finite_on_cl hnd zn (le_of_lt hzn_H)
          have hgt_R : R < ‖localCoord c.chart zn‖ := hn.resolve_left hne_p
          have hlt_R : ‖localCoord c.chart zn‖ < R := by
            simpa [Metric.mem_ball, dist_zero_right] using hR ⟨zn, ⟨hzn_H, hzn_not⟩, rfl⟩
          linarith
        refine subset_antisymm ?_ ?_
        · -- `⊆`: `U` is preconnected, unbounded, and contained in `QH \ (c.past.join d).finiteTrace`!
          have hU_sub : localCoord c.chart '' (QH \ InteractingSLE.fillH (a.track t)) ⊆ QH \ (c.past.join d).finiteTrace := by
            rintro _ ⟨z, ⟨hzH, hznot⟩, rfl⟩
            have hw : localCoord c.chart z ∈ QH \ InteractingSLE.fillH c.past.finiteTrace := hdom ▸ mem_image_of_mem _ hzH
            refine ⟨hw.1, fun htr => ?_⟩
            have htr' : pt (localCoord c.chart z) ∈ (c.past.join d).trace := htr
            rw [N7_3Pocket.trace_join (hfin_c.trans hd_start.symm)] at htr'
            rcases htr' with h1 | h2_tr
            · exact hw.2 (N7_3Base.mem_fillH_of_mem ⟨hw.1, h1⟩)
            · rw [hd_raw, N4_1.trace_ofRaw] at h2_tr; obtain ⟨r, h2⟩ := h2_tr
              dsimp only [pAct, ContinuousMap.coe_mk] at h2
              rcases ha_cases r r.2 with hr0 | hrp | ⟨w, hwH, hrH⟩ | ⟨x, hx, hrR⟩
              · rw [hr0, ← hfin_c] at h2
                have hf_mem : pt (localCoord c.chart z) ∈ c.past.trace := h2 ▸ ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
                exact hw.2 (N7_3Base.mem_fillH_of_mem ⟨hw.1, hf_mem⟩)
              · exact ha_no_pole ⟨r, r.2, hrp⟩
              · have hpt_w : c.chart (pt w) = pt (localCoord c.chart w) :=
                  (N17_2Chart.pt_value (hgeom.finite_on_cl hnd w (le_of_lt hwH))).symm
                rw [← hrH, hpt_w] at h2
                have hzw : w = z := hinj hwH hzH (OnePoint.coe_injective h2)
                have hw_tr : w ∈ a.track t := by
                  have : pt w ∈ pt '' a.track t := ha_track_eq ▸ ⟨r, r.2, hrH.symm⟩
                  obtain ⟨u', hu', hu'w⟩ := this; rwa [OnePoint.coe_injective hu'w] at hu'
                exact hznot (N7_3Base.mem_fillH_of_mem ⟨hzH, hzw ▸ hw_tr⟩)
              · obtain ⟨y, _, hy⟩ := hs_ray x hx
                rw [← hrR, ← hy] at h2
                have := OnePoint.coe_injective h2; rw [← this] at hw; simp [QuantumZipper.H] at hw
          have hU_conn : IsPreconnected (localCoord c.chart '' (QH \ InteractingSLE.fillH (a.track t))) :=
            hdom_a_conn.image _ (hdiff.continuousOn.mono fun _ h => h.1)
          intro w hw
          refine ⟨(hU_sub hw).1, fun hfill => ?_⟩
          rcases hfill.2 with hcl | hbd
          · exact (hU_sub hw).2 (htr_j_cpt.isClosed.closure_eq ▸ hcl)
          · have hsub_cc := hU_conn.subset_connectedComponentIn hw
              (show localCoord c.chart '' (QH \ InteractingSLE.fillH (a.track t)) ⊆ QH \ closure (c.past.join d).finiteTrace from
                fun w' hw' => ⟨(hU_sub hw').1, by simpa [htr_j_cpt.isClosed.closure_eq] using (hU_sub hw').2⟩)
            exact hU_unbdd (hbd.subset hsub_cc)
        · -- `⊇`: pull `V := QH \ fillH (c.past.join d).finiteTrace` back via `(localCoord c.chart)⁻¹`!
          have hV_sub_dom : QH \ InteractingSLE.fillH (c.past.join d).finiteTrace ⊆ localCoord c.chart '' QH := fun w hw => by
            rw [hdom]; refine ⟨hw.1, fun hf => hw.2 (InteractingSLE.fillH_mono ?_ hf)⟩
            intro z hz; show pt z ∈ (c.past.join d).trace
            rw [N7_3Pocket.trace_join (hfin_c.trans hd_start.symm)]; exact Or.inl hz
          have hbij : SupercriticalConformalCovariance.IsConformalBijection (localCoord c.chart) QH (localCoord c.chart '' QH) :=
            ⟨hdiff, hinj.bijOn_image⟩
          have hinv_bij := InteractingSLE.isConformalBijection_invFunOn N1_1.isOpen_H hbij
          let g := Function.invFunOn (localCoord c.chart) QH
          have hg_maps : MapsTo g (QH \ InteractingSLE.fillH (c.past.join d).finiteTrace) (QH \ a.track t) := fun w hw => by
            have hgw_H : g w ∈ QH := hinv_bij.2.1 (hV_sub_dom hw)
            have hfg : localCoord c.chart (g w) = w := hbij.2.surjOn.rightInvOn_invFunOn (hV_sub_dom hw)
            refine ⟨hgw_H, fun htr => ?_⟩
            have hd_mem : pt w ∈ d.trace := by
              have : pt (g w) ∈ a.path.trace := ha_track_eq ▸ mem_image_of_mem pt htr
              obtain ⟨r, hr, hre⟩ := this
              have heq_w : c.chart (a.path.run r) = pt w := by
                have hfg' : value (c.chart (pt (g w))) = w := hfg
                rw [hre, (N17_2Chart.pt_value (hgeom.finite_on_cl hnd (g w) (le_of_lt hgw_H))).symm, hfg']
              rw [show d = a.path.map c.chart from rfl,
                N7_3Base.curve_trace_map isClosed_closure.isCompact hcont ha_cl]
              exact ⟨a.path.run r, ⟨r, hr, rfl⟩, heq_w⟩
            exact hw.2 (N7_3Base.mem_fillH_of_mem ⟨hw.1, by
              show pt w ∈ (c.past.join d).trace
              rw [N7_3Pocket.trace_join (hfin_c.trans hd_start.symm)]; exact Or.inr hd_mem⟩)
          have hV_conn : IsPreconnected (QH \ InteractingSLE.fillH (c.past.join d).finiteTrace) :=
            InteractingSLE.HalfPlaneSep.isPreconnected_H_diff_fillH htr_j_cpt.isClosed htr_j_cpt.isBounded
          have hgV_conn : IsPreconnected (g '' (QH \ InteractingSLE.fillH (c.past.join d).finiteTrace)) :=
            hV_conn.image _ (hinv_bij.1.continuousOn.mono hV_sub_dom)
          have hgV_unbdd : ¬ Bornology.IsBounded (g '' (QH \ InteractingSLE.fillH (c.past.join d).finiteTrace)) := by
            intro hbdd
            obtain ⟨R, hR⟩ := hbdd.subset_ball (0 : ℂ)
            have hK : IsCompact (closure half ∩ pt '' Metric.closedBall (0 : ℂ) R) :=
              ((isCompact_closedBall 0 R).image OnePoint.continuous_coe).inter_left isClosed_closure
            have hval_c : ContinuousOn (fun p => value (c.chart p)) (closure half ∩ pt '' Metric.closedBall (0 : ℂ) R) :=
              fun p hp => by
                obtain ⟨z, _, rfl⟩ := hp.2
                have hzim : 0 ≤ z.im := by
                  rcases N1_1.mem_cl_cases hp.1 with h | ⟨w, hw, he⟩
                  · exact (OnePoint.coe_ne_infty z h).elim
                  · exact (OnePoint.coe_injective he) ▸ hw
                exact (N4_5.continuousAt_value (hgeom.finite_on_cl hnd z hzim)).comp_continuousWithinAt
                  ((hcont _ hp.1).mono inter_subset_left)
            obtain ⟨M, hM⟩ := (hK.image_of_continuousOn hval_c).isBounded.subset_ball (0 : ℂ)
            obtain ⟨Rj, hRj⟩ := htr_j_cpt.isBounded.subset_ball (0 : ℂ)
            let w0 : ℂ := ((max (max M Rj) 0 + 1 : ℝ) : ℂ) * I
            have hw0_H : w0 ∈ QH := by show 0 < w0.im; simp [w0]; positivity
            have hw0_not : w0 ∉ InteractingSLE.fillH (c.past.join d).finiteTrace := fun hf => by
              have h1 := InteractingSLE.fillH_subset_closedBall_zero (r := max (max M Rj) 0 + 1 / 2)
                (fun z hz => by
                  rw [htr_j_cpt.isClosed.closure_eq] at hz
                  have := Metric.mem_ball.1 (hRj hz); rw [Metric.mem_closedBall]
                  linarith [le_max_right M Rj, le_max_left (max M Rj) 0]) hf
              rw [Metric.mem_closedBall, dist_zero_right] at h1
              have h2 : ‖w0‖ = max (max M Rj) 0 + 1 := by
                simp only [w0, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
                  abs_of_pos (show (0 : ℝ) < max (max M Rj) 0 + 1 by positivity)]
              linarith
            have hgw0 := hR ⟨w0, ⟨hw0_H, hw0_not⟩, rfl⟩
            have hmemK : pt (g w0) ∈ closure half ∩ pt '' Metric.closedBall (0 : ℂ) R :=
              ⟨subset_closure ⟨g w0, (hg_maps ⟨hw0_H, hw0_not⟩).1, rfl⟩,
               ⟨g w0, Metric.ball_subset_closedBall hgw0, rfl⟩⟩
            have hbound := Metric.mem_ball.1 (hM ⟨pt (g w0), hmemK, rfl⟩)
            have heq_w0 : value (c.chart (pt (g w0))) = w0 := hbij.2.surjOn.rightInvOn_invFunOn (hV_sub_dom ⟨hw0_H, hw0_not⟩)
            dsimp only at hbound; rw [heq_w0, dist_zero_right] at hbound
            have h2 : ‖w0‖ = max (max M Rj) 0 + 1 := by
              simp only [w0, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
                abs_of_pos (show (0 : ℝ) < max (max M Rj) 0 + 1 by positivity)]
            linarith [le_max_left M Rj, le_max_left (max M Rj) 0]
          intro w hw
          refine ⟨g w, ⟨(hg_maps hw).1, fun hfill => ?_⟩, hbij.2.surjOn.rightInvOn_invFunOn (hV_sub_dom hw)⟩
          rcases hfill.2 with hcl | hbd
          · exact (hg_maps hw).2 (htr_a_cpt.isClosed.closure_eq ▸ hcl)
          · have hsub_cc := hgV_conn.subset_connectedComponentIn ⟨w, hw, rfl⟩
              (show g '' (QH \ InteractingSLE.fillH (c.past.join d).finiteTrace) ⊆ QH \ closure (a.track t) from
                by rintro _ ⟨w', hw', rfl⟩; exact ⟨(hg_maps hw').1, by rw [htr_a_cpt.isClosed.closure_eq]; exact (hg_maps hw').2⟩)
            exact hgV_unbdd (hbd.subset hsub_cc)
      -- 7. Argument lift `α' z = α (a.unzip t z) - N37_3.logTerm W t z` and field identity!
      let α' : ℂ → ℝ := fun z => α (a.unzip t z) - N37_3.logTerm W t z
      have hlift' : Lift QH (localCoord (c.chart ∘ a.zipChart t)) α' := by
        refine ⟨(hlift.1.comp hud.continuousOn hum).sub (N37_3.continuousOn_logTerm hWc hW0' t.coe_nonneg), fun z hz => ?_⟩
        have hev : localCoord (c.chart ∘ a.zipChart t) =ᶠ[𝓝 z] (localCoord c.chart ∘ a.unzip t) :=
          Filter.eventuallyEq_of_mem (N1_1.isOpen_H.mem_nhds hz) hlc_comp
        rw [hev.deriv_eq]
        have h1 := N6_4.hasDerivAt_fwdMapInv' hWc hW0' t.coe_nonneg hz
        have h2 := (hdiff.differentiableAt (N1_1.isOpen_H.mem_nhds (hum hz))).hasDerivAt
        rw [(h2.comp z h1).deriv]
        have harg := N4_5X.argOf_mul (hlift.2 _ (hum hz)) (N4_5X.argOf_exp (-QuantumZipper.logDerivFwd W t (a.unzip t z)))
        simpa only [α', N37_3.logTerm, Stage.unzip, Drive.realDriver, Complex.neg_im, sub_eq_add_neg] using harg
      have hα0' : ∀ x : ℝ, s.opp.sign * (x - y_star') > 0 → Tendsto α' (𝓝[QH] (x : ℂ)) (𝓝 0) := fun x hx => by
        have hx_gt_e : s.opp.sign * (x - e_opp) > 0 := by rw [mul_sub] at hx ⊢; linarith [he_opp_le_ystar']
        obtain ⟨y, hy_ray, hyEq, u, hu, hux⟩ := hopp_beyond_live x hx_gt_e
        have hy_gt : s.opp.sign * (y - y_star) > 0 := by
          by_cases hy0 : y_star = 0
          · rw [hy0, sub_zero]; exact hy_ray
          · have hys_ray : y_star ∈ s.opp.ray := hy_star.1.resolve_left hy0
            obtain ⟨u_s, hu_s⟩ := hopp_alive y_star hys_ray
            have hus_t : (u_s t).re = y_star' := by
              have hfu := QuantumZipper.F1.fwdMap_eq_of_isForwardSol hu_s ⟨t.coe_nonneg, le_rfl⟩
              dsimp only [y_star']; rw [if_neg hy0]
              cases s with
              | left =>
                have hyp : 0 < y_star := by simpa [Side.opp, Side.ray, Side.sign] using hys_ray
                have hfl := InteractingSLE.WangWu.rightImg_sub_eq_re_fwdMap hWc hW0' t.coe_nonneg hyp hu_s
                rw [hfu, hWt] at hfl; exact hfl.symm
              | right =>
                have hyn : y_star < 0 := by have : 0 < (-1 : ℝ) * y_star := hys_ray; linarith
                have hfl := InteractingSLE.WangWu.neg_rightImg_neg_sub_eq_re_fwdMap hWc hW0' t.coe_nonneg hyn hu_s
                rw [hfu, hWt] at hfl; exact hfl.symm
            have hlt_abs : |y_star'| < |x| := by
              have h1 : |y_star'| = s.opp.sign * y_star' := by
                cases s
                · rw [abs_of_pos (by simpa [Side.opp, Side.ray, Side.sign] using hy_star'_ray)]; simp [Side.opp, Side.sign]
                · rw [abs_of_neg (by have : 0 < (-1 : ℝ) * y_star' := hy_star'_ray; linarith)]; simp [Side.opp, Side.sign]
              have hx_ray : x ∈ s.opp.ray := by
                have hy' : 0 < s.opp.sign * y_star' := hy_star'_ray
                show 0 < s.opp.sign * x; rw [mul_sub] at hx; linarith
              have h2 : |x| = s.opp.sign * x := by
                cases s
                · rw [abs_of_pos (by simpa [Side.opp, Side.ray, Side.sign] using hx_ray)]; simp [Side.opp, Side.sign]
                · rw [abs_of_neg (by have : 0 < (-1 : ℝ) * x := hx_ray; linarith)]; simp [Side.opp, Side.sign]
              rw [h1, h2]; rw [mul_sub] at hx; linarith
            have hy_lt_abs : |y_star| < |y| := by
              by_contra hge; push_neg at hge
              rcases eq_or_lt_of_le hge with heq | hlt
              · have hy_eq : y = y_star := by
                  cases s <;> simp only [Side.opp, Side.ray, Side.sign, one_mul, neg_mul] at hy_ray hys_ray
                  · rw [abs_of_pos hy_ray, abs_of_pos hys_ray] at heq; linarith
                  · have hy_n : y < 0 := by change 0 < -y at hy_ray; linarith
                    have hys_n : y_star < 0 := by change 0 < -y_star at hys_ray; linarith
                    rw [abs_of_neg hy_n, abs_of_neg hys_n] at heq; linarith
                have hf1 := QuantumZipper.F1.fwdMap_eq_of_isForwardSol hu ⟨t.coe_nonneg, le_rfl⟩
                have hf2 := QuantumZipper.F1.fwdMap_eq_of_isForwardSol hu_s ⟨t.coe_nonneg, le_rfl⟩
                have hxeq : x = y_star' := by
                  have hre := congrArg Complex.re (hux.symm.trans (hf1.symm.trans (by rw [hy_eq]; exact hf2)))
                  have hus_t' : (QuantumZipper.fwdMap W t (y_star : ℂ)).re = y_star' := by rw [hf2]; exact hus_t
                  exact (Complex.ofReal_re x).symm.trans (hre.trans hus_t')
                rw [hxeq] at hlt_abs; exact lt_irrefl _ hlt_abs
              · have hord := N7_3Pocket.forward_real_order hWc hW0' t.coe_nonneg hy_ray hys_ray hu hu_s hlt
                rw [hux, Complex.ofReal_re, hus_t] at hord
                cases s
                · have hy'_pos : 0 < y_star' := by simpa [Side.opp, Side.ray, Side.sign] using hy_star'_ray
                  have hx_gt : y_star' < x := by have : 0 < (1 : ℝ) * (x - y_star') := hx; linarith
                  rw [abs_of_pos hy'_pos, abs_of_pos (hy'_pos.trans hx_gt)] at hlt_abs
                  simp only [Side.opp, Side.sign, one_mul] at hord; exact (not_lt.2 hord.le hlt_abs).elim
                · have hy'_neg : y_star' < 0 := by have : 0 < (-1 : ℝ) * y_star' := hy_star'_ray; linarith
                  have hx_lt : x < y_star' := by have : 0 < (-1 : ℝ) * (x - y_star') := hx; linarith
                  rw [abs_of_neg hy'_neg, abs_of_neg (hx_lt.trans hy'_neg)] at hlt_abs
                  simp only [Side.opp, Side.sign, neg_mul, one_mul] at hord; linarith
            have h1 : |y_star| = s.opp.sign * y_star := by
              cases s
              · rw [abs_of_pos (by simpa [Side.opp, Side.ray, Side.sign] using hys_ray)]; simp [Side.opp, Side.sign]
              · rw [abs_of_neg (by have : 0 < (-1 : ℝ) * y_star := hys_ray; linarith)]; simp [Side.opp, Side.sign]
            have h2 : |y| = s.opp.sign * y := by
              cases s
              · rw [abs_of_pos (by simpa [Side.opp, Side.ray, Side.sign] using hy_ray)]; simp [Side.opp, Side.sign]
              · rw [abs_of_neg (by have : 0 < (-1 : ℝ) * y := hy_ray; linarith)]; simp [Side.opp, Side.sign]
            rw [mul_sub]; linarith
        have huz_tend : Tendsto (a.unzip t) (𝓝[QH] (x : ℂ)) (𝓝[QH] (y : ℂ)) :=
          tendsto_nhdsWithin_iff.2 ⟨hyEq ▸ hB.tendsto (show (x : ℂ) ∈ QuantumZipper.Hbar by simp [QuantumZipper.Hbar]),
            eventually_nhdsWithin_of_forall hum⟩
        have h1 : Tendsto (fun z => α (a.unzip t z)) (𝓝[QH] (x : ℂ)) (𝓝 0) := (hα0 y hy_gt).comp huz_tend
        have h2 : Tendsto (fun z => N37_3.logTerm W t z) (𝓝[QH] (x : ℂ)) (𝓝 0) :=
          N62_4.logTerm_limit_of_alive hW hu huz_tend
        simpa [α'] using h1.sub h2
      have hh_eq' : a.active k c.h t = coordField hWin (localCoord (c.chart ∘ a.zipChart t)) α' (chi k) h0 := by
        rw [hh_eq]
        have hmapsH : MapsTo (localCoord c.chart) (points hWin) (points hWin) := fun z hz => (hdom ▸ mem_image_of_mem _ hz).1
        unfold Stage.active coordField
        rw [N4_6FieldCompose.pullAdd_comp hdiff hinj hmapsH (hlift.1.const_mul (-chi k))
            hud hui hum ((N37_3.continuousOn_logTerm hWc hW0' t.coe_nonneg).const_mul (chi k))]
        exact N4_6FieldRead.pullAdd_congr_on h0 (fun z hz => (hlc_comp hz).symm) (fun z _ => by dsimp only [α', N37_3.logTerm, Stage.unzip, Drive.realDriver]; ring)
      -- 8. Prove `c'.past ≠ .const (pt 0)` and assemble all 20 clauses of `chart_spec`!
      have hjoin_not_const : c.past.join d ≠ .const (pt 0) := fun hc => by
        rcases hpc.simple with h0 | hAsimp
        · have hB0 : d.start = pt 0 := (hfin_c.trans hd_start.symm).symm.trans (by simp [h0, Curve.finish, N7_3Base.curve_const_run])
          rw [h0, const_join_eq hB0] at hc
          exact zero_ne_one (hd_simp unitInterval.zero_mem unitInterval.one_mem (by simp [hc, N7_3Base.curve_const_run]))
        · obtain ⟨hJsimp, _⟩ := join_reparam hAsimp hd_simp (hfin_c.trans hd_start.symm) hdis_tr
          exact zero_ne_one (hJsimp unitInterval.zero_mem unitInterval.one_mem (by simp [hc, N7_3Base.curve_const_run]))
      -- No open subinterval of `(0, e_opp)` maps into `s.physicalRay` (`YuanCorollary13.exists_ne_of_injOn` + `hd_no_real`)!
      have hnew_bank_no_int : ∀ x₁ x₂ : ℝ, x₁ < x₂ →
          (∀ x ∈ Ioo x₁ x₂, 0 < s.opp.sign * x ∧ s.opp.sign * x < s.opp.sign * e_opp) →
          ¬ (∀ x ∈ Ioo x₁ x₂, (c.chart ∘ a.zipChart t) (realPt x) ∈ s.physicalRay) := fun x₁ x₂ hx12 hsub hall => by
        let F := extendFrom QH (a.unzip t)
        have hF_tr : ∀ x ∈ Ioo x₁ x₂, F (x : ℂ) ∈ a.track t ∧ (F (x : ℂ)).im = 0 := fun x hx => by
          have hmem_tr : F (x : ℂ) ∈ a.track t := by
            by_contra hoff
            obtain ⟨y, hyr, hyEq, u, hu, hux⟩ := N7_3Pocket.inverse_live hgen hW hW0 ht_pos ht_eq.le (hsub x hx).1 hoff
            have hfu := QuantumZipper.F1.fwdMap_eq_of_isForwardSol hu ⟨t.coe_nonneg, le_rfl⟩
            cases s with
            | left =>
              have hyp : 0 < y := by simpa [Side.opp, Side.ray, Side.sign] using hyr
              have hfl := InteractingSLE.WangWu.rightImg_sub_eq_re_fwdMap hWc hW0' t.coe_nonneg hyp hu
              have hle := InteractingSLE.MartChar.RealFlow.rightImg_mono_index hWc t.coe_nonneg hyp.le
              rw [hfu, hux, Complex.ofReal_re, hWt] at hfl
              have := (hsub x hx).2; simp only [Side.opp, Side.sign, one_mul, e_opp] at this; linarith
            | right =>
              have hyn : y < 0 := by have : 0 < (-1 : ℝ) * y := hyr; linarith
              have hfl := InteractingSLE.WangWu.neg_rightImg_neg_sub_eq_re_fwdMap hWc hW0' t.coe_nonneg hyn hu
              have hle := InteractingSLE.MartChar.RealFlow.rightImg_mono_index (Continuous.neg hWc) t.coe_nonneg (neg_nonneg.2 hyn.le)
              rw [hfu, hux, Complex.ofReal_re, hWt] at hfl
              have hlt2 := (hsub x hx).2; simp only [Side.opp, Side.sign, neg_mul, one_mul, e_opp] at hlt2; have hle' : InteractingSLE.MartChar.RealFlow.rightImg (-W) 0 t ≤ InteractingSLE.MartChar.RealFlow.rightImg (-W) (-y) t := hle; have hfl' : -InteractingSLE.MartChar.RealFlow.rightImg (-W) (-y) t - a.W t = x := hfl; linarith
          refine ⟨hmem_tr, ?_⟩
          have him_ge : 0 ≤ (F (x : ℂ)).im := by
            obtain ⟨r, hr, hre⟩ := hmem_tr
            exact hre ▸ hgen.2.1 r ((ENNReal.coe_le_coe.2 hr.2).trans ht_eq.le)
          refine le_antisymm ?_ him_ge
          by_contra hpos; push_neg at hpos
          have hmem_H : localCoord c.chart (F (x : ℂ)) ∈ QH := (hdom ▸ mem_image_of_mem (localCoord c.chart) (show F (x : ℂ) ∈ QH from hpos)).1
          have hpt_eq : (c.chart ∘ a.zipChart t) (realPt x) = pt (localCoord c.chart (F (x : ℂ))) := by
            change c.chart (a.zipChart t (realPt x)) = _
            rw [hZ_real]
            exact (N17_2Chart.pt_value (hgeom.finite_on_cl hnd (F (x : ℂ)) him_ge)).symm
          obtain ⟨r', _, hr'⟩ := hall x hx
          have := OnePoint.coe_injective (hpt_eq.symm.trans hr'.symm)
          rw [this] at hmem_H; simp [QuantumZipper.H] at hmem_H
        have hF_eq : ∀ z ∈ QH, F z = a.unzip t z := fun z hz =>
          extendFrom_eq (subset_closure hz) ((hud.continuousOn.continuousAt (N1_1.isOpen_H.mem_nhds hz)).tendsto.mono_left nhdsWithin_le_nhds)
        have hF_d : DifferentiableOn ℂ F QH := hud.congr fun z hz => hF_eq z hz
        have hF_i : InjOn F QH := fun z₁ h1 z₂ h2 he => by
          rw [hF_eq z₁ h1, hF_eq z₂ h2] at he; exact hui h1 h2 he
        let xm := (x₁ + x₂) / 2
        have hxm : xm ∈ Ioo x₁ x₂ := ⟨by dsimp only [xm]; linarith, by dsimp only [xm]; linarith⟩
        obtain ⟨m, hm, hFm⟩ := InteractingSLE.exists_ne_of_injOn hF_d hB.continuousOn hF_i hx12 (F (xm : ℂ))
        have hpc_re : IsPreconnected ((fun x : ℝ => (F (x : ℂ)).re) '' Ioo x₁ x₂) :=
          isPreconnected_Ioo.image _ (Complex.continuous_re.continuousOn.comp
            (hB.continuousOn.comp Complex.continuous_ofReal.continuousOn fun _ _ => by simp [QuantumZipper.Hbar])
            fun _ _ => mem_univ _)
        have hre_ne : (F (m : ℂ)).re ≠ (F (xm : ℂ)).re := fun hre => hFm (Complex.ext hre ((hF_tr m hm).2.trans (hF_tr xm hxm).2.symm))
        let a₁ := min (F (m : ℂ)).re (F (xm : ℂ)).re
        let a₂ := max (F (m : ℂ)).re (F (xm : ℂ)).re
        have ha12 : a₁ < a₂ := min_lt_max.2 hre_ne
        have hIcc_sub : Icc a₁ a₂ ⊆ (fun x : ℝ => (F (x : ℂ)).re) '' Ioo x₁ x₂ := by
          rcases lt_or_gt_of_ne hre_ne with hlt | hgt
          · rw [show a₁ = (F (m : ℂ)).re from min_eq_left hlt.le, show a₂ = (F (xm : ℂ)).re from max_eq_right hlt.le]
            exact hpc_re.Icc_subset ⟨m, hm, rfl⟩ ⟨xm, hxm, rfl⟩
          · rw [show a₁ = (F (xm : ℂ)).re from min_eq_right hgt.le, show a₂ = (F (m : ℂ)).re from max_eq_left hgt.le]
            exact hpc_re.Icc_subset ⟨xm, hxm, rfl⟩ ⟨m, hm, rfl⟩
        -- Pull `[a₁, a₂]` back through the homeomorphism `a.path.run : [0, 1] ≃ₜ a.path.trace` to get an open interval in `(0, 1)`!
        have hIcc_tr : realPt '' Icc a₁ a₂ ⊆ a.path.trace := by
          rintro _ ⟨r, hr, rfl⟩
          obtain ⟨x, hx, hxr⟩ := hIcc_sub hr
          have hFx : F (x : ℂ) = (r : ℂ) := Complex.ext hxr (by simp [(hF_tr x hx).2])
          exact ha_track_eq ▸ ⟨F (x : ℂ), (hF_tr x hx).1, by rw [hFx]; rfl⟩
        have hpre_sub : (a.path.run ⁻¹' (realPt '' Icc a₁ a₂)) ∩ Icc (0 : ℝ) 1 ≠ ∅ := by
          obtain ⟨r0, hr0, hrun⟩ := hIcc_tr ⟨a₁, ⟨le_rfl, ha12.le⟩, rfl⟩
          exact Set.nonempty_iff_ne_empty.1 ⟨r0, ⟨⟨a₁, ⟨le_rfl, ha12.le⟩, hrun.symm⟩, hr0⟩⟩
        have hpre_conn : IsPreconnected ((a.path.run ⁻¹' (realPt '' Icc a₁ a₂)) ∩ Icc (0 : ℝ) 1) := by
          -- Continuous bijection `a.path.run` from compact `[0, 1]` onto Hausdorff `a.path.trace` is a homeomorphism!
          let g_homeo : Icc (0 : ℝ) 1 → a.path.trace := fun r => ⟨a.path.run r.1, ⟨r.1, r.2, rfl⟩⟩
          have hg_cont : Continuous g_homeo :=
            Continuous.subtype_mk ((N17_2Window.continuous_run a.path).comp continuous_subtype_val) _
          have hg_bij : Function.Bijective g_homeo :=
            ⟨fun r₁ r₂ h => Subtype.ext (hasimp r₁.2 r₂.2 (congrArg Subtype.val h)),
             fun ⟨z, r, hr, hzr⟩ => ⟨⟨r, hr⟩, Subtype.ext hzr⟩⟩
          let e_homeo : Icc (0 : ℝ) 1 ≃ₜ a.path.trace := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g_homeo hg_bij) hg_cont
          have hK_conn : IsPreconnected ((Subtype.val : a.path.trace → Sph) ⁻¹' (realPt '' Icc a₁ a₂)) := by
            have h1 : (Subtype.val : a.path.trace → Sph) ⁻¹' (realPt '' Icc a₁ a₂) =
                (fun r : Icc a₁ a₂ => (⟨realPt r.1, hIcc_tr ⟨r.1, r.2, rfl⟩⟩ : a.path.trace)) '' univ := by
              ext ⟨z, hz⟩; simp only [mem_preimage, mem_image, mem_univ, true_and, Subtype.ext_iff]
              exact ⟨fun ⟨r, hr, hzr⟩ => ⟨⟨r, hr⟩, hzr⟩, fun ⟨⟨r, hr⟩, hzr⟩ => ⟨r, hr, hzr⟩⟩
            rw [h1]
            haveI : PreconnectedSpace (Icc a₁ a₂) := isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
            exact isPreconnected_univ.image _ (Continuous.subtype_mk
              ((OnePoint.continuous_coe.comp Complex.continuous_ofReal).comp continuous_subtype_val) _).continuousOn
          have h2 := hK_conn.image e_homeo.symm e_homeo.symm.continuous.continuousOn
          have h3 := h2.image Subtype.val continuous_subtype_val.continuousOn
          have hEq : Subtype.val '' (e_homeo.symm '' ((Subtype.val : a.path.trace → Sph) ⁻¹' (realPt '' Icc a₁ a₂))) =
              (a.path.run ⁻¹' (realPt '' Icc a₁ a₂)) ∩ Icc (0 : ℝ) 1 := by
            ext r; simp only [mem_image, mem_preimage, mem_inter_iff]
            constructor
            · rintro ⟨⟨r', hr'⟩, ⟨⟨z, hz⟩, hzm, hze⟩, rfl⟩
              have hrz : a.path.run r' = z := congrArg Subtype.val (e_homeo.apply_symm_apply ⟨z, hz⟩ ▸ congrArg e_homeo hze.symm)
              exact ⟨hrz.symm ▸ hzm, hr'⟩
            · rintro ⟨hr1, hr2⟩
              refine ⟨⟨r, hr2⟩, ⟨⟨a.path.run r, ⟨r, hr2, rfl⟩⟩, hr1, e_homeo.symm_apply_apply ⟨r, hr2⟩⟩, rfl⟩
          rwa [← hEq]
        obtain ⟨r₁, hr1, hrun1⟩ := hIcc_tr ⟨a₁, ⟨le_rfl, ha12.le⟩, rfl⟩
        obtain ⟨r₂, hr2, hrun2⟩ := hIcc_tr ⟨a₂, ⟨ha12.le, le_rfl⟩, rfl⟩
        have hr12_ne : r₁ ≠ r₂ := fun h => ha12.ne (Complex.ofReal_injective (OnePoint.coe_injective (hrun1.symm.trans (h ▸ hrun2))))
        let lo := min r₁ r₂; let hi := max r₁ r₂
        have hlohi : lo < hi := min_lt_max.2 hr12_ne
        have hmid_mem : (lo + hi) / 2 ∈ Ioo (0 : ℝ) 1 := by
          have hlo0 : 0 ≤ lo := le_min hr1.1 hr2.1
          have hhi1 : hi ≤ 1 := max_le hr1.2 hr2.2
          constructor <;> linarith
        have hIcc_in : Icc lo hi ⊆ a.path.run ⁻¹' (realPt '' Icc a₁ a₂) := fun r hr => by
          have hm := hpre_conn.Icc_subset (show lo ∈ _ from by
            rcases le_total r₁ r₂ with h | h
            · rw [show lo = r₁ from min_eq_left h]; exact ⟨⟨a₁, ⟨le_rfl, ha12.le⟩, hrun1.symm⟩, hr1⟩
            · rw [show lo = r₂ from min_eq_right h]; exact ⟨⟨a₂, ⟨ha12.le, le_rfl⟩, hrun2.symm⟩, hr2⟩)
            (show hi ∈ _ from by
              rcases le_total r₁ r₂ with h | h
              · rw [show hi = r₂ from max_eq_right h]; exact ⟨⟨a₂, ⟨ha12.le, le_rfl⟩, hrun2.symm⟩, hr2⟩
              · rw [show hi = r₁ from max_eq_left h]; exact ⟨⟨a₁, ⟨le_rfl, ha12.le⟩, hrun1.symm⟩, hr1⟩) hr
          exact hm.1
        refine hd_no_real ((lo + hi) / 2) hmid_mem ?_
        filter_upwards [isOpen_Ioo.mem_nhds (show (lo + hi) / 2 ∈ Ioo lo hi from ⟨by linarith, by linarith⟩)] with r hr
        obtain ⟨y, hyI, hyr⟩ := hIcc_in ⟨hr.1.le, hr.2.le⟩
        obtain ⟨x, hx, hxr⟩ := hIcc_sub hyI
        have hFx : F (x : ℂ) = (y : ℂ) := Complex.ext hxr (by simp [(hF_tr x hx).2])
        have hrun_eq : d.run r = (c.chart ∘ a.zipChart t) (realPt x) := by
          have hr_icc : r ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hr.1, le_min hr1.1 hr2.1], by linarith [hr.2, max_le hr1.2 hr2.2]⟩
          have hdr : d.run r = c.chart (a.path.run r) := by
            have h1 := N17_2Chart.map_eq isClosed_closure.isCompact ha_cl hcont
            rw [show d = a.path.map c.chart from rfl, h1, N61_1.run_of_mem hr_icc]
            change c.chart (a.path.rep ⟨r, hr_icc⟩) = c.chart (a.path.run r)
            rw [N1_2.run_eq_rep a.path ⟨r, hr_icc⟩]
          rw [hdr, ← hyr, hZ_real, show extendFrom QH (a.unzip t) (x : ℂ) = F (x : ℂ) from rfl, hFx]; rfl
        rw [hrun_eq]; exact hall x hx
      refine ⟨y_star', α', ⟨Or.inr hy_star'_ray, fun hc => (hjoin_not_const hc).elim⟩,
        hcont.comp hzc.1 hzc.2.1, hmaps.comp hzc.2.1, hdiff', hinj', hdom',
        by simp [hzc.2.2.2.2.1, hpole], by show c.chart (a.zipChart t (realPt y_star')) = pt 0; rw [ha_ystar'_eq, h0_eq],
        fun x hx => by
          have hx_gt_e : s.opp.sign * (x - e_opp) > 0 := by rw [mul_sub] at hx ⊢; linarith [he_opp_le_ystar']
          obtain ⟨y, hy_ray, hyEq, u, hu, hux⟩ := hopp_beyond_live x hx_gt_e
          have hy_gt : s.opp.sign * (y - y_star) > 0 := by
            by_cases hy0 : y_star = 0
            · rw [hy0, sub_zero]; exact hy_ray
            · have hys_ray : y_star ∈ s.opp.ray := hy_star.1.resolve_left hy0
              obtain ⟨u_s, hu_s⟩ := hopp_alive y_star hys_ray
              have hus_t : (u_s t).re = y_star' := by
                have hfu := QuantumZipper.F1.fwdMap_eq_of_isForwardSol hu_s ⟨t.coe_nonneg, le_rfl⟩
                dsimp only [y_star']; rw [if_neg hy0]
                cases s with
                | left =>
                  have hyp : 0 < y_star := by simpa [Side.opp, Side.ray, Side.sign] using hys_ray
                  have hfl := InteractingSLE.WangWu.rightImg_sub_eq_re_fwdMap hWc hW0' t.coe_nonneg hyp hu_s
                  rw [hfu, hWt] at hfl; exact hfl.symm
                | right =>
                  have hyn : y_star < 0 := by have : 0 < (-1 : ℝ) * y_star := hys_ray; linarith
                  have hfl := InteractingSLE.WangWu.neg_rightImg_neg_sub_eq_re_fwdMap hWc hW0' t.coe_nonneg hyn hu_s
                  rw [hfu, hWt] at hfl; exact hfl.symm
              have hlt_abs : |y_star'| < |x| := by
                have hy' : 0 < s.opp.sign * y_star' := hy_star'_ray
                have hx_ray : 0 < s.opp.sign * x := by rw [mul_sub] at hx; linarith
                cases s <;> simp only [Side.opp, Side.sign, one_mul, neg_mul] at hy' hx_ray hx
                · rw [abs_of_pos hy', abs_of_pos hx_ray]; linarith
                · rw [abs_of_neg (by linarith : y_star' < 0), abs_of_neg (by linarith : x < 0)]; linarith
              have hy_lt_abs : |y_star| < |y| := by
                by_contra hge; push_neg at hge
                rcases eq_or_lt_of_le hge with heq | hlt
                · have hy_eq : y = y_star := by
                    cases s <;> simp only [Side.opp, Side.ray, Side.sign, one_mul, neg_mul] at hy_ray hys_ray
                    · rw [abs_of_pos hy_ray, abs_of_pos hys_ray] at heq; linarith
                    · have hy_n : y < 0 := by change 0 < -y at hy_ray; linarith
                    have hys_n : y_star < 0 := by change 0 < -y_star at hys_ray; linarith
                    rw [abs_of_neg hy_n, abs_of_neg hys_n] at heq; linarith
                  have hf1 := QuantumZipper.F1.fwdMap_eq_of_isForwardSol hu ⟨t.coe_nonneg, le_rfl⟩
                  have hf2 := QuantumZipper.F1.fwdMap_eq_of_isForwardSol hu_s ⟨t.coe_nonneg, le_rfl⟩
                  have hxeq : x = y_star' := by
                    have hre := congrArg Complex.re (hux.symm.trans (hf1.symm.trans (by rw [hy_eq]; exact hf2)))
                    have hus_t' : (QuantumZipper.fwdMap W t (y_star : ℂ)).re = y_star' := by rw [hf2]; exact hus_t
                  exact (Complex.ofReal_re x).symm.trans (hre.trans hus_t')
                  rw [hxeq] at hlt_abs; exact lt_irrefl _ hlt_abs
                · have hord := N7_3Pocket.forward_real_order hWc hW0' t.coe_nonneg hy_ray hys_ray hu hu_s hlt
                  rw [hux, Complex.ofReal_re, hus_t] at hord
                  cases s <;> simp only [Side.opp, Side.ray, Side.sign, one_mul, neg_mul] at hy_star'_ray hx hord
                  · rw [abs_of_pos hy_star'_ray, abs_of_pos (by linarith : 0 < x)] at hlt_abs; linarith
                  · rw [abs_of_neg (by linarith : y_star' < 0), abs_of_neg (by linarith : x < 0)] at hlt_abs; linarith
              cases s
              · rw [abs_of_pos (by simpa [Side.opp, Side.ray, Side.sign] using hys_ray),
                    abs_of_pos (by simpa [Side.opp, Side.ray, Side.sign] using hy_ray)] at hy_lt_abs
                simp only [Side.opp, Side.sign, one_mul]; linarith
              · rw [abs_of_neg (by have : 0 < (-1 : ℝ) * y_star := hys_ray; linarith),
                    abs_of_neg (by have : 0 < (-1 : ℝ) * y := hy_ray; linarith)] at hy_lt_abs
                simp only [Side.opp, Side.sign, neg_mul, one_mul]; linarith
          show c.chart (a.zipChart t (realPt x)) ∈ s.opp.physicalRay
          rw [hZ_real, hyEq]; exact hopp_ray y hy_gt,
        fun x hx => by
          have hx_gt_e : s.opp.sign * (x - e_opp) > 0 := by rw [mul_sub] at hx ⊢; linarith [he_opp_le_ystar']
          obtain ⟨y, hy_ray, hyEq, u, hu, hux⟩ := hopp_beyond_live x hx_gt_e
          have hcum_eq := hcum_reword_alive s.opp hy_ray hu
          rw [hux, Complex.ofReal_re] at hcum_eq
          rw [hcum_eq]
          have hy_gt : s.opp.sign * (y - y_star) > 0 := by
            by_cases hy0 : y_star = 0
            · rw [hy0, sub_zero]; exact hy_ray
            · have hys_ray : y_star ∈ s.opp.ray := hy_star.1.resolve_left hy0
              obtain ⟨u_s, hu_s⟩ := hopp_alive y_star hys_ray
              have hus_t : (u_s t).re = y_star' := by
                have hfu := QuantumZipper.F1.fwdMap_eq_of_isForwardSol hu_s ⟨t.coe_nonneg, le_rfl⟩
                dsimp only [y_star']; rw [if_neg hy0]
                cases s with
                | left =>
                  have hyp : 0 < y_star := by simpa [Side.opp, Side.ray, Side.sign] using hys_ray
                  have hfl := InteractingSLE.WangWu.rightImg_sub_eq_re_fwdMap hWc hW0' t.coe_nonneg hyp hu_s
                  rw [hfu, hWt] at hfl; exact hfl.symm
                | right =>
                  have hyn : y_star < 0 := by have : 0 < (-1 : ℝ) * y_star := hys_ray; linarith
                  have hfl := InteractingSLE.WangWu.neg_rightImg_neg_sub_eq_re_fwdMap hWc hW0' t.coe_nonneg hyn hu_s
                  rw [hfu, hWt] at hfl; exact hfl.symm
              have hlt_abs : |y_star'| < |x| := by
                have hx_ray : x ∈ s.opp.ray := by show 0 < s.opp.sign * x; rw [mul_sub] at hx; linarith [hy_star'_ray]
                cases s
                · rw [abs_of_pos (by simpa [Side.opp, Side.ray, Side.sign] using hy_star'_ray),
                      abs_of_pos (by simpa [Side.opp, Side.ray, Side.sign] using hx_ray)]
                  simp only [Side.opp, Side.sign, one_mul] at hx; linarith
                · rw [abs_of_neg (by have : 0 < (-1 : ℝ) * y_star' := hy_star'_ray; linarith),
                      abs_of_neg (by have : 0 < (-1 : ℝ) * x := hx_ray; linarith)]
                  simp only [Side.opp, Side.sign, neg_mul, one_mul] at hx; linarith
              have hy_lt_abs : |y_star| < |y| := by
                by_contra hge; push_neg at hge
                rcases eq_or_lt_of_le hge with heq | hlt
                · have hy_eq : y = y_star := by
                    cases s <;> simp only [Side.opp, Side.ray, Side.sign] at hy_ray hys_ray
                    · rw [abs_of_pos (by linarith), abs_of_pos (by linarith)] at heq; linarith
                    · rw [abs_of_neg (by linarith), abs_of_neg (by linarith)] at heq; linarith
                  have hf1 := QuantumZipper.F1.fwdMap_eq_of_isForwardSol hu ⟨t.coe_nonneg, le_rfl⟩
                  have hf2 := QuantumZipper.F1.fwdMap_eq_of_isForwardSol hu_s ⟨t.coe_nonneg, le_rfl⟩
                  have hxeq : x = y_star' := by
                    have := congrArg Complex.re (hux.symm.trans (hf1.symm.trans (by rw [hy_eq]; exact hf2)))
                    simpa [hus_t] using this
                  rw [hxeq] at hlt_abs; exact lt_irrefl _ hlt_abs
                · have hord := N7_3Pocket.forward_real_order hWc hW0' t.coe_nonneg hy_ray hys_ray hu hu_s hlt
                  rw [hux, Complex.ofReal_re, hus_t] at hord
                  cases s <;> simp only [Side.opp, Side.ray, Side.sign] at hy_star'_ray hx hord <;> linarith
              cases s
              · rw [abs_of_pos (by simpa [Side.opp, Side.ray, Side.sign] using hys_ray),
                    abs_of_pos (by simpa [Side.opp, Side.ray, Side.sign] using hy_ray)] at hy_lt_abs
                simp only [Side.opp, Side.sign, one_mul]; linarith
              · rw [abs_of_neg (by have : 0 < (-1 : ℝ) * y_star := hys_ray; linarith),
                    abs_of_neg (by have : 0 < (-1 : ℝ) * y := hy_ray; linarith)] at hy_lt_abs
                simp only [Side.opp, Side.sign, neg_mul, one_mul]; linarith
          exact hopp_cum y hy_gt,
        fun x hx => by
          obtain ⟨y, hy, hyEq, _, _, _, _⟩ := hs_ray_live x hx
          show c.chart (a.zipChart t (realPt x)) ∈ s.physicalRay
          rw [hZ_real, hyEq]; exact hs_ray y hy,
        Set.disjoint_left.2 (fun z ⟨_, ⟨x, hxr, rfl⟩, hzx⟩ hz => by
          obtain ⟨y, hy, hyEq, hyoff, _, _, _⟩ := hs_ray_live x hxr
          have hzx' : c.chart (realPt y) = z := by
            rw [← hzx]; show c.chart (realPt y) = c.chart (a.zipChart t (realPt x)); rw [hZ_real, hyEq]; rfl
          rw [N7_3Pocket.trace_join (hfin_c.trans hd_start.symm)] at hz
          rcases hz with h1 | h2_tr
          · exact Set.disjoint_left.1 hs_disj ⟨realPt y, ⟨y, hy, rfl⟩, hzx'⟩ h1
          · rw [hd_raw, N4_1.trace_ofRaw] at h2_tr; obtain ⟨r, h2⟩ := h2_tr
            dsimp only [pAct, ContinuousMap.coe_mk] at h2
            rcases ha_cases r r.2 with hr0 | hrp | ⟨w, hwH, hrH⟩ | ⟨x', hx', hrR⟩
            · exact Set.disjoint_left.1 hs_disj ⟨realPt y, ⟨y, hy, rfl⟩, hzx'⟩
                (by rw [← h2, hr0, ← hfin_c]; exact ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩)
            · exact ha_no_pole ⟨r, r.2, hrp⟩
            · have hpt_w := (N17_2Chart.pt_value (hgeom.finite_on_cl hnd w (le_of_lt hwH))).symm
              have hmem := (hdom ▸ mem_image_of_mem (localCoord c.chart) hwH).1
              obtain ⟨a0, _, ha0⟩ := hs_ray y hy
              rw [hrH, hpt_w, ← hzx', ha0] at h2
              have := OnePoint.coe_injective h2; rw [this] at hmem; simp [QuantumZipper.H] at hmem
            · rw [hrR, ← hzx'] at h2
              have h1' : x' = s.sign * (s.sign * x') := by rw [← mul_assoc, Side.sign_sq, one_mul]
              have h2' : y = s.sign * (s.sign * y) := by rw [← mul_assoc, Side.sign_sq, one_mul]
              have heq_xy : x' = y := by
                by_contra hne
                have hne' : s.sign * x' ≠ s.sign * y := fun h => hne (by rw [h1', h2', h])
                rcases lt_or_gt_of_ne hne' with hlt | hgt
                · exact (hs_mono hx' hy hlt).ne (by rw [← h1', ← h2', h2])
                · exact (hs_mono hy hx' hgt).ne' (by rw [← h1', ← h2', h2])
              have hmem_tr : (x' : ℂ) ∈ a.track t := by
                have : pt (x' : ℂ) ∈ pt '' a.track t := ha_track_eq ▸ ⟨r, r.2, hrR⟩
                obtain ⟨u', hu', hu'x⟩ := this; rwa [OnePoint.coe_injective hu'x] at hu'
              exact hyoff (heq_xy ▸ hmem_tr)),
        fun t₁ h1 t₂ h2 h12 => by
          have hx1 : s.sign * t₁ ∈ s.ray := by show 0 < s.sign * (s.sign * t₁); rw [← mul_assoc, Side.sign_sq, one_mul]; exact h1
          have hx2 : s.sign * t₂ ∈ s.ray := by show 0 < s.sign * (s.sign * t₂); rw [← mul_assoc, Side.sign_sq, one_mul]; exact h2
          obtain ⟨y₁, hy₁, hyEq₁, hyoff₁, _, _, _⟩ := hs_ray_live (s.sign * t₁) hx1
          have habs_lt : |s.sign * t₁| < |s.sign * t₂| := by
            rw [abs_mul, abs_mul, Side.abs_sign, one_mul, one_mul, abs_of_pos h1, abs_of_pos h2]; exact h12
          obtain ⟨y₁', hy₁', y₂', hy₂', hlt_y, hE1, hE2, _⟩ :=
            N7_3Pocket.inverse_live_outward hgen hW hW0 ht_pos ht_eq.le hx1 hx2 habs_lt (hyEq₁.symm ▸ hyoff₁)
          have h1_pos : 0 < s.sign * y₁' := hy₁'
          have h2_pos : 0 < s.sign * y₂' := hy₂'
          have hlt_s : s.sign * y₁' < s.sign * y₂' := by
            cases s
            · rw [abs_of_neg (by have : 0 < (-1 : ℝ) * y₁' := hy₁'; linarith),
                  abs_of_neg (by have : 0 < (-1 : ℝ) * y₂' := hy₂'; linarith)] at hlt_y
              simp only [Side.sign, neg_mul, one_mul]; linarith
            · rw [abs_of_pos (by simpa [Side.sign] using hy₁'), abs_of_pos (by simpa [Side.sign] using hy₂')] at hlt_y
              simp only [Side.sign, one_mul]; linarith
          have h1' : y₁' = s.sign * (s.sign * y₁') := by rw [← mul_assoc, Side.sign_sq, one_mul]
          have h2' : y₂' = s.sign * (s.sign * y₂') := by rw [← mul_assoc, Side.sign_sq, one_mul]
          show s.sign * (value (c.chart (a.zipChart t (realPt (s.sign * t₁))))).re <
               s.sign * (value (c.chart (a.zipChart t (realPt (s.sign * t₂))))).re
          rw [hZ_real, hZ_real, hE1, hE2]
          simpa [← h1', ← h2', realPt] using hs_mono h1_pos h2_pos hlt_s,
        fun x hx hnot => by
          obtain ⟨y, hy, hyEq, _, u, hu, hux⟩ := hs_ray_live x hx
          have hcum_eq := hcum_reword_alive s hy hu
          rw [hux, Complex.ofReal_re] at hcum_eq
          have hpt_eq : (c.chart ∘ a.zipChart t) (realPt x) = c.chart (realPt y) := by
            show c.chart (a.zipChart t (realPt x)) = _; rw [hZ_real, hyEq]; rfl
          rw [hcum_eq, hpt_eq]
          exact hs_cum y hy (hpt_eq ▸ hnot),
        fun x hx1 hx2 => by
          -- Split `x` relative to `e_opp` (`0 < s.opp.sign * e_opp ≤ s.opp.sign * y_star'`)!
          have hx0 : x ≠ 0 := fun h0 => by rw [h0, mul_zero] at hx1; exact lt_irrefl 0 hx1
          rcases lt_trichotomy (s.opp.sign * x) (s.opp.sign * e_opp) with hnew | hedge | hold
          · -- Subcase A (`0 < s.opp.sign * x < s.opp.sign * e_opp`): NEW bank of `a.track t`!
            have hF_tr : extendFrom QH (a.unzip t) (x : ℂ) ∈ a.track t := by
              by_contra hoff
              obtain ⟨y, hyr, hyEq, u, hu, hux⟩ := N7_3Pocket.inverse_live hgen hW hW0 ht_pos ht_eq.le hx1 hoff
              have hfu := QuantumZipper.F1.fwdMap_eq_of_isForwardSol hu ⟨t.coe_nonneg, le_rfl⟩
              cases s with
              | left =>
                have hyp : 0 < y := by simpa [Side.opp, Side.ray, Side.sign] using hyr
                have hfl := InteractingSLE.WangWu.rightImg_sub_eq_re_fwdMap hWc hW0' t.coe_nonneg hyp hu
                have hle := InteractingSLE.MartChar.RealFlow.rightImg_mono_index hWc t.coe_nonneg hyp.le
                rw [hfu, hux, Complex.ofReal_re, hWt] at hfl
                simp only [Side.opp, Side.sign, one_mul, e_opp] at hnew; linarith
              | right =>
                have hyn : y < 0 := by have : 0 < (-1 : ℝ) * y := hyr; linarith
                have hfl := InteractingSLE.WangWu.neg_rightImg_neg_sub_eq_re_fwdMap hWc hW0' t.coe_nonneg hyn hu
                have hle := InteractingSLE.MartChar.RealFlow.rightImg_mono_index (Continuous.neg hWc) t.coe_nonneg (neg_nonneg.2 hyn.le)
                rw [hfu, hux, Complex.ofReal_re, hWt] at hfl
                simp only [Side.opp, Side.sign, neg_mul, one_mul, e_opp] at hnew; linarith
            have hmem_d : (c.chart ∘ a.zipChart t) (realPt x) ∈ (c.past.join d).trace := by
              rw [N7_3Pocket.trace_join (hfin_c.trans hd_start.symm)]; right
              have : pt (extendFrom QH (a.unzip t) (x : ℂ)) ∈ a.path.trace := ha_track_eq ▸ mem_image_of_mem pt hF_tr
              obtain ⟨r, hr, hre⟩ := this
              exact ⟨r, hr, by show c.chart (a.path.run r) = c.chart (a.zipChart t (realPt x)); rw [hre, hZ_real]⟩
            have hno_punc : ¬ ∀ᶠ z in 𝓝[≠] x, (c.chart ∘ a.zipChart t) (realPt z) ∈ s.physicalRay := fun hev => by
              rw [eventually_nhdsWithin_iff] at hev
              obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
              have hopen : ∀ᶠ z in 𝓝 x, 0 < s.opp.sign * z ∧ s.opp.sign * z < s.opp.sign * e_opp :=
                ((continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds hx1)).and
                  ((continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds (isOpen_Iio.mem_nhds hnew))
              obtain ⟨δ', hδ', hball'⟩ := Metric.eventually_nhds_iff.1 hopen
              let ε := min δ δ'
              have hε : 0 < ε := lt_min hδ hδ'
              refine hnew_bank_no_int x (x + ε / 2) (by linarith) (fun z hz => hball' (by
                rw [Real.dist_eq, abs_of_pos (sub_pos.2 hz.1)]; exact lt_of_lt_of_le (by linarith [hz.2]) (min_le_right _ _)))
                (fun z hz => hball (by
                  rw [Real.dist_eq, abs_of_pos (sub_pos.2 hz.1)]; exact lt_of_lt_of_le (by linarith [hz.2]) (min_le_left _ _)) hz.1.ne')
            have hht_new : ∀ᶠ y in 𝓝 x, y ∉ (a.reword c.w t).marks → (a.reword c.w t).heights k y = -s.sign * lam k := by
              have hopen : ∀ᶠ y in 𝓝 x, 0 < s.opp.sign * y ∧ s.opp.sign * y < s.opp.sign * e_opp :=
                ((continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds hx1)).and
                  ((continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds (isOpen_Iio.mem_nhds hnew))
              filter_upwards [hopen] with y ⟨hy1, hy2⟩ hym
              have hcum0 : (a.reword c.w t).cum s.opp |y| = 0 := by
                cases s with
                | left =>
                  have hyp : 0 < y := by simpa [Side.opp, Side.sign] using hy1
                  have hlt_e : y < InteractingSLE.MartChar.RealFlow.rightImg W 0 t - a.W t := by simpa [Side.opp, Side.sign, e_opp] using hy2
                  unfold Word.cum Word.atSide; simp only [Side.opp, Side.select]
                  refine Finset.sum_eq_zero fun j _ => if_neg ?_
                  have hge : InteractingSLE.MartChar.RealFlow.rightImg W 0 t - a.W t ≤ (a.reword c.w t).xR j := by
                    rw [N15_1M.xR_rw (a := a) (w := c.w) (t := t), hforceR]
                    have := InteractingSLE.MartChar.RealFlow.rightImg_mono_index hWc t.coe_nonneg (hwok.1.2.2.2 _)
                    linarith
                  rw [abs_of_nonneg (hwok'.1.2.2.2 j), abs_of_pos hyp]; linarith
                | right =>
                  have hyn : y < 0 := by have : 0 < (-1 : ℝ) * y := hy1; linarith
                  have hgt_e : -InteractingSLE.MartChar.RealFlow.rightImg (-W) 0 t - a.W t < y := by
                    have : (-1 : ℝ) * y < (-1 : ℝ) * (-InteractingSLE.MartChar.RealFlow.rightImg (-W) 0 t - a.W t) := hy2; linarith
                  unfold Word.cum Word.atSide; simp only [Side.opp, Side.select]
                  refine Finset.sum_eq_zero fun i _ => if_neg ?_
                  have hle : (a.reword c.w t).xL i ≤ -InteractingSLE.MartChar.RealFlow.rightImg (-W) 0 t - a.W t := by
                    rw [N15_1M.xL_rw (a := a) (w := c.w) (t := t), hforceL]
                    have := InteractingSLE.MartChar.RealFlow.rightImg_mono_index (Continuous.neg hWc) t.coe_nonneg (neg_nonneg.2 (hwok.1.2.1 _))
                    change -InteractingSLE.MartChar.RealFlow.rightImg (-W) (-c.w.xL _) t - a.W t ≤ _
                    linarith
                  rw [abs_of_nonpos (hwok'.1.2.1 i), abs_of_neg hyn]; linarith
              rw [N7_3Pocket.heights_of_unmarked_cum hwok'.1 k hym]
              cases s with
              | left =>
                have hyp : 0 < y := by simpa [Side.opp, Side.sign] using hy1
                rw [if_neg (not_lt.2 hyp.le), show Side.right = Side.left.opp from rfl, hcum0]; simp [Side.sign]
              | right =>
                have hyn : y < 0 := by have : 0 < (-1 : ℝ) * y := hy1; linarith
                rw [if_pos hyn, show Side.left = Side.right.opp from rfl, hcum0]; simp [Side.sign]
            refine ⟨hmem_d, fun h => (hno_punc h).elim,
              fun _ horig _ => (hno_punc (nhdsWithin_le_nhds horig)).elim,
              fun _ _ => hht_new.mono fun y hy hym _ => hy hym⟩
          · -- Subcase B (`x = e_opp`, with `s.opp.sign * e_opp < s.opp.sign * y_star'`):
            have hx_eq : x = e_opp := by cases s <;> simp only [Side.opp, Side.sign] at hedge <;> linarith
            subst hx_eq
            have hmem_tr : (c.chart ∘ a.zipChart t) (realPt e_opp) ∈ (c.past.join d).trace := by
              show c.chart (a.zipChart t (realPt e_opp)) ∈ _
              rw [ha_e_opp_zero, ← hfin_c, N7_3Pocket.trace_join (hfin_c.trans hd_start.symm)]
              exact Or.inl ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
            have hno_punc : ¬ ∀ᶠ z in 𝓝[≠] e_opp, (c.chart ∘ a.zipChart t) (realPt z) ∈ s.physicalRay := fun hev => by
              rw [eventually_nhdsWithin_iff] at hev
              obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
              let ε := min δ (s.opp.sign * e_opp) / 2
              have hε : 0 < ε := by positivity
              cases s with
              | left =>
                have hep : 0 < e_opp := by simpa [Side.opp, Side.sign] using he_opp_ray
                refine hnew_bank_no_int (e_opp - ε) e_opp (by linarith) (fun z hz => by
                  simp only [Side.opp, Side.sign, one_mul]; exact ⟨by linarith [min_le_right δ e_opp, hz.1], hz.2⟩)
                  (fun z hz => hball (by rw [Real.dist_eq, abs_of_neg (sub_neg.2 hz.2)]; linarith [min_le_left δ e_opp, hz.1]) hz.2.ne)
              | right =>
                have hen : e_opp < 0 := by have : 0 < (-1 : ℝ) * e_opp := he_opp_ray; linarith
                refine hnew_bank_no_int e_opp (e_opp + ε) (by linarith) (fun z hz => by
                  simp only [Side.opp, Side.sign, neg_mul, one_mul]
                  exact ⟨by linarith [min_le_right δ (-e_opp), hz.2], by linarith [hz.1]⟩)
                  (fun z hz => hball (by rw [Real.dist_eq, abs_of_pos (sub_pos.2 hz.1)]; linarith [min_le_left δ (-e_opp), hz.2]) hz.1.ne')
            refine ⟨hmem_tr, fun h => (hno_punc h).elim,
              fun _ horig _ => (hno_punc (nhdsWithin_le_nhds horig)).elim,
              fun hxm _ => ?_⟩
            -- Since `e_opp ∉ (a.reword c.w t).marks`, EVERY mark of `c.w` on `s.opp` is strictly away from `0`,
            -- hence maps STRICTLY past `e_opp`! So `(a.reword c.w t).cum s.opp = 0` in a full neighborhood of `e_opp`!
            have ho : IsOpen (univ \ (a.reword c.w t).marks) := (N4_5J.marks_fin _).isClosed.isOpen_compl
            obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 ho e_opp ⟨trivial, hxm⟩
            have hδ' : 0 < min δ |e_opp| := lt_min hδ (abs_pos.2 hx0)
            filter_upwards [Metric.ball_mem_nhds e_opp hδ'] with y hy hym _
            have hcum0 : (a.reword c.w t).cum s.opp |y| = 0 := by
              cases s with
              | left =>
                have hep : 0 < e_opp := by simpa [Side.opp, Side.sign] using he_opp_ray
                have hyp : 0 < y := by
                  have h1 := (Metric.mem_ball.1 hy).trans_le (min_le_right _ _)
                  rw [Real.dist_eq, abs_of_pos hep, abs_lt] at h1; linarith
                unfold Word.cum Word.atSide; simp only [Side.opp, Side.select]
                refine Finset.sum_eq_zero fun j _ => if_neg ?_
                have hge : e_opp ≤ (a.reword c.w t).xR j := by
                  rw [N15_1M.xR_rw (a := a) (w := c.w) (t := t), hforceR]; simp only [e_opp, Side.opp]
                  have := InteractingSLE.MartChar.RealFlow.rightImg_mono_index hWc t.coe_nonneg (hwok.1.2.2.2 _)
                  linarith
                have hout : (a.reword c.w t).xR j ∉ Metric.ball e_opp δ := fun hm => (hball hm).2 (Or.inr (Or.inr ⟨j, rfl⟩))
                have hgt : e_opp + δ ≤ (a.reword c.w t).xR j := by
                  by_contra hlt; push_neg at hlt; apply hout
                  rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith)]; linarith
                have hy_lt : y < e_opp + δ := by
                  have := (Metric.mem_ball.1 hy).trans_le (min_le_left _ _); rw [Real.dist_eq, abs_lt] at this; linarith
                rw [abs_of_nonneg (hwok'.1.2.2.2 j), abs_of_pos hyp]; linarith
              | right =>
                have hen : e_opp < 0 := by have : 0 < (-1 : ℝ) * e_opp := he_opp_ray; linarith
                have hyn : y < 0 := by
                  have h1 := (Metric.mem_ball.1 hy).trans_le (min_le_right _ _)
                  rw [Real.dist_eq, abs_of_neg hen, abs_lt] at h1; linarith
                unfold Word.cum Word.atSide; simp only [Side.opp, Side.select]
                refine Finset.sum_eq_zero fun i _ => if_neg ?_
                have hle : (a.reword c.w t).xL i ≤ e_opp := by
                  rw [N15_1M.xL_rw (a := a) (w := c.w) (t := t), hforceL]; simp only [e_opp, Side.opp]
                  have := InteractingSLE.MartChar.RealFlow.rightImg_mono_index (Continuous.neg hWc) t.coe_nonneg (neg_nonneg.2 (hwok.1.2.1 _))
                  change -InteractingSLE.MartChar.RealFlow.rightImg (-W) (-c.w.xL _) t - a.W t ≤ _
                  linarith
                have hout : (a.reword c.w t).xL i ∉ Metric.ball e_opp δ := fun hm => (hball hm).2 (Or.inr (Or.inl ⟨i, rfl⟩))
                have hlt : (a.reword c.w t).xL i ≤ e_opp - δ := by
                  by_contra hgt; push_neg at hgt; apply hout
                  rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (by linarith)]; linarith
                have hy_gt : e_opp - δ < y := by
                  have := (Metric.mem_ball.1 hy).trans_le (min_le_left _ _); rw [Real.dist_eq, abs_lt] at this; linarith
                rw [abs_of_nonpos (hwok'.1.2.1 i), abs_of_neg hyn]; linarith
            rw [N7_3Pocket.heights_of_unmarked_cum hwok'.1 k hym]
            cases s with
            | left =>
              have hep : 0 < e_opp := by simpa [Side.opp, Side.sign] using he_opp_ray
              have hyp : 0 < y := by
                have h1 := (Metric.mem_ball.1 hy).trans_le (min_le_right _ _)
                rw [Real.dist_eq, abs_of_pos hep, abs_lt] at h1; linarith
              rw [if_neg (not_lt.2 hyp.le), show Side.right = Side.left.opp from rfl, hcum0]; simp [Side.sign]
            | right =>
              have hen : e_opp < 0 := by have : 0 < (-1 : ℝ) * e_opp := he_opp_ray; linarith
              have hyn : y < 0 := by
                have h1 := (Metric.mem_ball.1 hy).trans_le (min_le_right _ _)
                rw [Real.dist_eq, abs_of_neg hen, abs_lt] at h1; linarith
              rw [if_pos hyn, show Side.left = Side.right.opp from rfl, hcum0]; simp [Side.sign]
          · -- Subcase C (`s.opp.sign * e_opp < s.opp.sign * x < s.opp.sign * y_star'`): OLD `c.past` via homeomorphism!
            have hx_gt_e : s.opp.sign * (x - e_opp) > 0 := by rw [mul_sub]; linarith
            obtain ⟨y, hy_ray, hyEq, u, hu, hux⟩ := hopp_beyond_live x hx_gt_e
            have hy_star_ne0 : y_star ≠ 0 := fun h0 => by
              have : y_star' = e_opp := by simp [y_star', h0]
              rw [this] at hx2; linarith
            have hys_ray : y_star ∈ s.opp.ray := hy_star.1.resolve_left hy_star_ne0
            obtain ⟨u_s, hu_s⟩ := hopp_alive y_star hys_ray
            have hus_t : (u_s t).re = y_star' := by
              have hfu := QuantumZipper.F1.fwdMap_eq_of_isForwardSol hu_s ⟨t.coe_nonneg, le_rfl⟩
              dsimp only [y_star']; rw [if_neg hy_star_ne0]
              cases s with
              | left =>
                have hyp : 0 < y_star := by simpa [Side.opp, Side.ray, Side.sign] using hys_ray
                have hfl := InteractingSLE.WangWu.rightImg_sub_eq_re_fwdMap hWc hW0' t.coe_nonneg hyp hu_s
                rw [hfu, hWt] at hfl; exact hfl.symm
              | right =>
                have hyn : y_star < 0 := by have : 0 < (-1 : ℝ) * y_star := hys_ray; linarith
                have hfl := InteractingSLE.WangWu.neg_rightImg_neg_sub_eq_re_fwdMap hWc hW0' t.coe_nonneg hyn hu_s
                rw [hfu, hWt] at hfl; exact hfl.symm
            have hy_lt : s.opp.sign * y < s.opp.sign * y_star := by
              have hlt_abs : |x| < |y_star'| := by
                cases s
                · rw [abs_of_pos (by simpa [Side.opp, Side.sign] using hx1),
                      abs_of_pos (by simpa [Side.opp, Side.ray, Side.sign] using hy_star'_ray)]
                  simpa [Side.opp, Side.sign] using hx2
                · rw [abs_of_neg (by have : 0 < (-1 : ℝ) * x := hx1; linarith),
                      abs_of_neg (by have : 0 < (-1 : ℝ) * y_star' := hy_star'_ray; linarith)]
                  have : (-1 : ℝ) * x < (-1 : ℝ) * y_star' := hx2; linarith
              have hy_lt_abs : |y| < |y_star| := by
                by_contra hge; push_neg at hge
                rcases eq_or_lt_of_le hge with heq | hlt
                · have hy_eq : y = y_star := by
                    cases s <;> simp only [Side.opp, Side.ray, Side.sign] at hy_ray hys_ray
                    · rw [abs_of_pos (by linarith), abs_of_pos (by linarith)] at heq; linarith
                    · rw [abs_of_neg (by linarith), abs_of_neg (by linarith)] at heq; linarith
                  have hf1 := QuantumZipper.F1.fwdMap_eq_of_isForwardSol hu ⟨t.coe_nonneg, le_rfl⟩
                  have hf2 := QuantumZipper.F1.fwdMap_eq_of_isForwardSol hu_s ⟨t.coe_nonneg, le_rfl⟩
                  have hxeq : x = y_star' := by
                    have := congrArg Complex.re (hux.symm.trans (hf1.symm.trans (by rw [hy_eq]; exact hf2)))
                    simpa [hus_t] using this
                  rw [hxeq] at hlt_abs; exact lt_irrefl _ hlt_abs
                · have hord := N7_3Pocket.forward_real_order hWc hW0' t.coe_nonneg hys_ray hy_ray hu_s hu hlt
                  rw [hux, Complex.ofReal_re, hus_t] at hord
                  cases s <;> simp only [Side.opp, Side.ray, Side.sign] at hy_star'_ray hx2 hord <;> linarith
              cases s
              · rw [abs_of_pos (by simpa [Side.opp, Side.ray, Side.sign] using hy_ray),
                    abs_of_pos (by simpa [Side.opp, Side.ray, Side.sign] using hys_ray)] at hy_lt_abs
                simpa [Side.opp, Side.sign] using hy_lt_abs
              · rw [abs_of_neg (by have : 0 < (-1 : ℝ) * y := hy_ray; linarith),
                    abs_of_neg (by have : 0 < (-1 : ℝ) * y_star := hys_ray; linarith)] at hy_lt_abs
                simp only [Side.opp, Side.sign, neg_mul, one_mul]; linarith
            obtain ⟨hmem_old, hpunc_old, horig_old, hact_old⟩ := hside_past y hy_ray hy_lt
            have hpt_eq : (c.chart ∘ a.zipChart t) (realPt x) = c.chart (realPt y) := by
              show c.chart (a.zipChart t (realPt x)) = _; rw [hZ_real, hyEq]; rfl
            -- Local homeomorphism `φ(z) = (extendFrom QH (a.unzip t) z).re` around `x` mapping `x ↦ y`!
            let φ : ℝ → ℝ := fun z => (extendFrom QH (a.unzip t) (z : ℂ)).re
            have hφ_cont : Continuous φ :=
              Complex.continuous_re.comp (hB.continuousOn.comp_continuous Complex.continuous_ofReal fun _ => by simp [QuantumZipper.Hbar])
            have hφ_x : φ x = y := by simp [φ, hyEq]
            have hφ_live : ∀ z : ℝ, s.opp.sign * (z - e_opp) > 0 →
                a.zipChart t (realPt z) = realPt (φ z) ∧ φ z ∈ s.opp.ray ∧
                  ∃ u_z, QuantumZipper.IsForwardSol W (φ z : ℂ) t u_z ∧ u_z t = (z : ℂ) := fun z hz => by
              obtain ⟨yz, hyzr, hyzEq, uz, huz, huzt⟩ := hopp_beyond_live z hz
              have hφz : φ z = yz := by simp [φ, hyzEq]
              rw [hφz]; exact ⟨by rw [hZ_real, hyzEq]; rfl, hyzr, uz, huz, huzt⟩
            have hφ_inj : ∀ z₁ z₂ : ℝ, s.opp.sign * (z₁ - e_opp) > 0 → s.opp.sign * (z₂ - e_opp) > 0 →
                φ z₁ = φ z₂ → z₁ = z₂ := fun z₁ z₂ h1 h2 heq => by
              obtain ⟨_, _, u1, hu1, hu1t⟩ := hφ_live z₁ h1
              obtain ⟨_, _, u2, hu2, hu2t⟩ := hφ_live z₂ h2
              have hf1 := QuantumZipper.F1.fwdMap_eq_of_isForwardSol hu1 ⟨t.coe_nonneg, le_rfl⟩
              have hf2 := QuantumZipper.F1.fwdMap_eq_of_isForwardSol hu2 ⟨t.coe_nonneg, le_rfl⟩
              exact Complex.ofReal_injective (hu1t.symm.trans (hf1.symm.trans (by rw [heq]; exact hf2.trans hu2t)))
            -- `φ` maps any open neighborhood of `x` onto a neighborhood of `y` (by IVT + injectivity on `{z | s.opp.sign * (z - e_opp) > 0}`!)
            have hφ_open_nhds : ∀ δ > 0, (∀ z ∈ Icc (x - δ) (x + δ), s.opp.sign * (z - e_opp) > 0) →
                ∀ᶠ w in 𝓝 y, ∃ z ∈ Ioo (x - δ) (x + δ), φ z = w := fun δ hδ hsub => by
              have hne1 : φ (x - δ) ≠ y := fun h => by
                have := hφ_inj (x - δ) x (hsub _ ⟨le_rfl, by linarith⟩) hx_gt_e (h.trans hφ_x.symm); linarith
              have hne2 : φ (x + δ) ≠ y := fun h => by
                have := hφ_inj (x + δ) x (hsub _ ⟨by linarith, le_rfl⟩) hx_gt_e (h.trans hφ_x.symm); linarith
              have hdiff_side : (φ (x - δ) < y ∧ y < φ (x + δ)) ∨ (φ (x + δ) < y ∧ y < φ (x - δ)) := by
                -- If both `φ(x - δ)` and `φ(x + δ)` lay on the same side of `y`, IVT would give `z₁ ∈ (x-δ, x)` and `z₂ ∈ (x, x+δ)` with `φ z₁ = φ z₂`!
                rcases lt_or_gt_of_ne hne1 with h1 | h1 <;> rcases lt_or_gt_of_ne hne2 with h2 | h2
                · exfalso
                  let w₀ := (max (φ (x - δ)) (φ (x + δ)) + y) / 2
                  have hw1 : w₀ ∈ Ioo (φ (x - δ)) (φ x) := ⟨by linarith [le_max_left (φ (x - δ)) (φ (x + δ))], by rw [hφ_x]; linarith [max_lt h1 h2]⟩
                  have hw2 : w₀ ∈ Ioo (φ (x + δ)) (φ x) := ⟨by linarith [le_max_right (φ (x - δ)) (φ (x + δ))], by rw [hφ_x]; linarith [max_lt h1 h2]⟩
                  obtain ⟨z₁, hz₁, hfz₁⟩ := intermediate_value_Ioo (by linarith : x - δ ≤ x) hφ_cont.continuousOn hw1
                  obtain ⟨z₂, hz₂, hfz₂⟩ := intermediate_value_Ioo' (by linarith : x ≤ x + δ) hφ_cont.continuousOn hw2
                  have := hφ_inj z₁ z₂ (hsub z₁ ⟨hz₁.1.le, by linarith [hz₁.2]⟩) (hsub z₂ ⟨by linarith [hz₂.1], hz₂.2.le⟩) (hfz₁.trans hfz₂.symm)
                  linarith [hz₁.2, hz₂.1]
                · exact Or.inl ⟨h1, h2⟩
                · exact Or.inr ⟨h2, h1⟩
                · exfalso
                  let w₀ := (y + min (φ (x - δ)) (φ (x + δ))) / 2
                  have hw1 : w₀ ∈ Ioo (φ x) (φ (x - δ)) := ⟨by rw [hφ_x]; linarith [lt_min h1 h2], by linarith [min_le_left (φ (x - δ)) (φ (x + δ))]⟩
                  have hw2 : w₀ ∈ Ioo (φ x) (φ (x + δ)) := ⟨by rw [hφ_x]; linarith [lt_min h1 h2], by linarith [min_le_right (φ (x - δ)) (φ (x + δ))]⟩
                  obtain ⟨z₁, hz₁, hfz₁⟩ := intermediate_value_Ioo' (by linarith : x - δ ≤ x) hφ_cont.continuousOn hw1
                  obtain ⟨z₂, hz₂, hfz₂⟩ := intermediate_value_Ioo (by linarith : x ≤ x + δ) hφ_cont.continuousOn hw2
                  have := hφ_inj z₁ z₂ (hsub z₁ ⟨hz₁.1.le, by linarith [hz₁.2]⟩) (hsub z₂ ⟨by linarith [hz₂.1], hz₂.2.le⟩) (hfz₁.trans hfz₂.symm)
                  linarith [hz₁.2, hz₂.1]
              rcases hdiff_side with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · filter_upwards [isOpen_Ioo.mem_nhds ⟨h1, h2⟩] with w hw
                obtain ⟨z, hz, hfz⟩ := intermediate_value_Ioo (by linarith : x - δ ≤ x + δ) hφ_cont.continuousOn hw
                exact ⟨z, hz, hfz⟩
              · filter_upwards [isOpen_Ioo.mem_nhds ⟨h1, h2⟩] with w hw
                obtain ⟨z, hz, hfz⟩ := intermediate_value_Ioo' (by linarith : x - δ ≤ x + δ) hφ_cont.continuousOn hw
                exact ⟨z, hz, hfz⟩
            have hmark_pull : ∀ z : ℝ, s.opp.sign * (z - e_opp) > 0 → z ∉ (a.reword c.w t).marks → φ z ∉ c.w.marks := by
              intro z hz hzm hfm
              obtain ⟨_, hφr, uz, huz, huzt⟩ := hφ_live z hz
              have hfu := QuantumZipper.F1.fwdMap_eq_of_isForwardSol huz ⟨t.coe_nonneg, le_rfl⟩
              rcases hfm with h0 | (⟨i, hi⟩ | ⟨j, hj⟩)
              · rw [h0] at hφr; simp [Side.ray] at hφr
              · cases s with
                | left =>
                  have hyp : 0 < φ z := by simpa [Side.opp, Side.ray, Side.sign] using hφr
                  linarith [hwok.1.2.1 i, hi]
                | right =>
                  have hyn : φ z < 0 := by have : 0 < (-1 : ℝ) * φ z := hφr; linarith
                  have hfl := InteractingSLE.WangWu.neg_rightImg_neg_sub_eq_re_fwdMap hWc hW0' t.coe_nonneg hyn huz
                  rw [hfu, huzt, Complex.ofReal_re, hWt] at hfl
                  let i' : Fin (a.reword c.w t).left.length := Fin.cast (N15_1M.length_left_rw (a := a) (w := c.w) (t := t)).symm i
                  have hxi' : (a.reword c.w t).xL i' = z := by
                    rw [N15_1M.xL_rw (a := a) (w := c.w) (t := t), hforceL]; simp only [i', Fin.cast_trans, Fin.cast_refl, id_eq]
                    change -InteractingSLE.MartChar.RealFlow.rightImg (-W) (-c.w.xL i) t - a.W t = z
                    rw [hi]; exact hfl
                  exact hzm (Or.inr (Or.inl ⟨i', hxi'⟩))
              · cases s with
                | right =>
                  have hyn : φ z < 0 := by have : 0 < (-1 : ℝ) * φ z := hφr; linarith
                  linarith [hwok.1.2.2.2 j, hj]
                | left =>
                  have hyp : 0 < φ z := by simpa [Side.opp, Side.ray, Side.sign] using hφr
                  have hfl := InteractingSLE.WangWu.rightImg_sub_eq_re_fwdMap hWc hW0' t.coe_nonneg hyp huz
                  rw [hfu, huzt, Complex.ofReal_re, hWt] at hfl
                  let j' : Fin (a.reword c.w t).right.length := Fin.cast (N15_1M.length_right_rw (a := a) (w := c.w) (t := t)).symm j
                  have hxj' : (a.reword c.w t).xR j' = z := by
                    rw [N15_1M.xR_rw (a := a) (w := c.w) (t := t), hforceR]; simp only [j', Fin.cast_trans, Fin.cast_refl, id_eq]
                    change InteractingSLE.MartChar.RealFlow.rightImg W (c.w.xR j) t - a.W t = z
                    rw [hj]; exact hfl
                  exact hzm (Or.inr (Or.inr ⟨j', hxj'⟩))
            have hht_pull : ∀ z : ℝ, s.opp.sign * (z - e_opp) > 0 → z ∉ (a.reword c.w t).marks →
                (a.reword c.w t).heights k z = c.w.heights k (φ z) := fun z hz hzm => by
              obtain ⟨_, hφr, uz, huz, huzt⟩ := hφ_live z hz
              have hfm := hmark_pull z hz hzm
              have hcum_eq := hcum_reword_alive s.opp hφr huz
              rw [huzt, Complex.ofReal_re] at hcum_eq
              rw [N7_3Pocket.heights_of_unmarked_cum hwok'.1 k hzm, N7_3Pocket.heights_of_unmarked_cum hwok.1 k hfm]
              have hz_ray : z ∈ s.opp.ray := by show 0 < s.opp.sign * z; rw [mul_sub] at hz; linarith [he_opp_ray]
              cases s with
              | left =>
                have h1 : 0 < z := by simpa [Side.opp, Side.ray, Side.sign] using hz_ray
                have h2 : 0 < φ z := by simpa [Side.opp, Side.ray, Side.sign] using hφr
                rw [if_neg (not_lt.2 h1.le), if_neg (not_lt.2 h2.le), show Side.right = Side.left.opp from rfl, hcum_eq]
              | right =>
                have h1 : z < 0 := by have : 0 < (-1 : ℝ) * z := hz_ray; linarith
                have h2 : φ z < 0 := by have : 0 < (-1 : ℝ) * φ z := hφr; linarith
                rw [if_pos h1, if_pos h2, show Side.left = Side.right.opp from rfl, hcum_eq]
            have horig_iff : (∀ᶠ z in 𝓝 x, (c.chart ∘ a.zipChart t) (realPt z) ∈ s.physicalRay) ↔
                (∀ᶠ w in 𝓝 y, c.chart (realPt w) ∈ s.physicalRay) := by
              constructor
              · intro hev
                obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.eventually_nhds_iff.1 hev
                have hopen_e : ∀ᶠ z in 𝓝 x, s.opp.sign * (z - e_opp) > 0 :=
                  (continuous_const.mul (continuous_id.sub continuous_const)).continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds hx_gt_e)
                obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.eventually_nhds_iff.1 hopen_e
                let δ := min δ₁ δ₂ / 2
                have hδ : 0 < δ := by positivity
                filter_upwards [hφ_open_nhds δ hδ (fun z hz => hball₂ (by
                  rw [Real.dist_eq, abs_le]; exact ⟨by linarith [hz.1, min_le_right δ₁ δ₂], by linarith [hz.2, min_le_right δ₁ δ₂]⟩))] with w ⟨z, hz, rfl⟩
                have hz_e : s.opp.sign * (z - e_opp) > 0 := hball₂ (by
                  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hz.1, min_le_right δ₁ δ₂], by linarith [hz.2, min_le_right δ₁ δ₂]⟩)
                have h1 := hball₁ (by
                  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hz.1, min_le_left δ₁ δ₂], by linarith [hz.2, min_le_left δ₁ δ₂]⟩)
                have h2 := (hφ_live z hz_e).1
                show c.chart (realPt (φ z)) ∈ s.physicalRay; rwa [← h2]
              · intro hev
                have hpre := hφ_cont.continuousAt.preimage_mem_nhds (by rwa [hφ_x])
                have hopen_e : ∀ᶠ z in 𝓝 x, s.opp.sign * (z - e_opp) > 0 :=
                  (continuous_const.mul (continuous_id.sub continuous_const)).continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds hx_gt_e)
                filter_upwards [hpre, hopen_e] with z hz1 hz2
                show c.chart (a.zipChart t (realPt z)) ∈ s.physicalRay
                rw [(hφ_live z hz2).1]; exact hz1
            refine ⟨by rw [hpt_eq, N7_3Pocket.trace_join (hfin_c.trans hd_start.symm)]; exact Or.inl hmem_old,
              fun hpunc => by
                rw [hpt_eq]; refine hpunc_old ?_
                rw [eventually_nhdsWithin_iff] at hpunc ⊢
                obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.eventually_nhds_iff.1 hpunc
                have hopen_e : ∀ᶠ z in 𝓝 x, s.opp.sign * (z - e_opp) > 0 :=
                  (continuous_const.mul (continuous_id.sub continuous_const)).continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds hx_gt_e)
                obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.eventually_nhds_iff.1 hopen_e
                let δ := min δ₁ δ₂ / 2
                filter_upwards [hφ_open_nhds δ (by positivity) (fun z hz => hball₂ (by
                  rw [Real.dist_eq, abs_le]; exact ⟨by linarith [hz.1, min_le_right δ₁ δ₂], by linarith [hz.2, min_le_right δ₁ δ₂]⟩))] with w ⟨z, hz, rfl⟩ hne
                have hz_e : s.opp.sign * (z - e_opp) > 0 := hball₂ (by
                  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hz.1, min_le_right δ₁ δ₂], by linarith [hz.2, min_le_right δ₁ δ₂]⟩)
                have hzx : z ≠ x := fun h => hne (by rw [h, hφ_x])
                have h1 := hball₁ (by
                  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hz.1, min_le_left δ₁ δ₂], by linarith [hz.2, min_le_left δ₁ δ₂]⟩) hzx
                have h2 := (hφ_live z hz_e).1
                show c.chart (realPt (φ z)) ∈ s.physicalRay; rwa [← h2],
              fun hxm horig hnotU => by
                have h1 := hht_pull x hx_gt_e hxm
                rw [hφ_x] at h1
                rw [h1, hpt_eq]
                exact horig_old (hφ_x ▸ hmark_pull x hx_gt_e hxm) (horig_iff.1 horig) (hpt_eq ▸ hnotU),
              fun hxm hnot => by
                have hact := hact_old (hφ_x ▸ hmark_pull x hx_gt_e hxm) (mt horig_iff.2 hnot)
                have hpre := hφ_cont.continuousAt.preimage_mem_nhds (by rwa [hφ_x])
                have hopen_e : ∀ᶠ z in 𝓝 x, s.opp.sign * (z - e_opp) > 0 :=
                  (continuous_const.mul (continuous_id.sub continuous_const)).continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds hx_gt_e)
                filter_upwards [hpre, hopen_e] with z hz1 hz2 hzm hznot
                rw [hht_pull z hz2 hzm]
                exact hz1 (hmark_pull z hz2 hzm) (by rwa [← (hφ_live z hz2).1])⟩,
        hlift', hα0', hh_eq'⟩

/-! ### 7. Terminal affine factorization for `Pass.noise` -/

/-- Terminal connect branch (`¬ c_N.w.ready`, `E = ∅`, `p.arc = c_N.past.join ((alongRay s).map c_N.chart)`):
`p.retained.chart = c_N.chart ∘ (z ↦ λ * z + y_*)` with `λ > 0`, so `p.noise` is a real affine
pullback `pullAdd hWin (fun z => λ * z + y_*) 0 c_N.h` whose mean on `QH` equals
`(passWord k s p.remaining).mean k`! -/
theorem terminal_connect_affine {k : ℝ} (hk : ordinary k) {p : Pass} (hpk : p.k = k)
    (hu : p.data.valid) (N : ℕ) (hlen : p.length = N + 1)
    (hgeomN : CursorGeom k p.side p.data p.field (p.cursor N))
    (hgeomDone : CursorGeom k p.side p.data p.field (p.cursor (N + 1)))
    (hndN : (p.cursor N).done = false) (hnrN : ¬ (p.cursor N).w.ready) :
    ∃ (lam_s y₀ : ℝ), 0 < lam_s ∧
      (∀ z ∈ QH, localCoord p.retained.chart z = localCoord (p.cursor N).chart ((lam_s : ℂ) * z + (y₀ : ℂ))) ∧
      p.noise = pullAdd hWin (fun z => (lam_s : ℂ) * z + (y₀ : ℂ)) (fun _ => 0) (p.cursor N).h ∧
      (∀ z ∈ QH, (p.cursor N).w.mean k ((lam_s : ℂ) * z + (y₀ : ℂ)) =
        (passWord k p.side p.remaining).mean k z) := by
  set cN := p.cursor N
  obtain ⟨y_star, α, hy_star, hcont, hmaps, hdiff, hinj, hdom, hpole, h0_eq,
    hopp_ray, hopp_cum, hs_ray, hs_disj, hs_mono, hs_cum, hside_past, hlift, hα0, hh_eq⟩ :=
    hgeomN.chart_spec hndN
  have hterm : p.terminates := by
    by_contra hnt
    have hemp : {n | (p.cursor n).done = true} = ∅ := by
      ext n; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hd => hnt ⟨n, hd⟩
    rw [Pass.length, hemp, Nat.sInf_empty] at hlen
    omega
  have hgood := (pass_good_of_cursorGeom hk hpk hu hterm (hlen ▸ hgeomDone)).1
  have hret := hgood.2.2.2.2.1
  have hpf := N4_5J.pocket_facts hret
  have hfp := N7_3ActiveStep.full_ray_pocket_ext hgood.2.2.1 hgood.2.1 hgood.2.2.2.1
  -- Since `p.arc = cN.past.join ((alongRay s).map cN.chart)` adds NO points in `QH`,
  -- `QH \ p.arc.finiteTrace = QH \ cN.past.finiteTrace`, and BOTH `p.retained.dom` and `localCoord cN.chart '' QH`
  -- are connected components of `QH \ cN.past.finiteTrace` meeting the open half-disk around `cN.chart (realPt (y_star + s.opp.sign)) ∈ s.opp.physicalRay`!
  have hdom_eq : (p.retained.dom : Set ℂ) = localCoord cN.chart '' QH := by
    have harc : p.arc = cN.past.join ((alongRay p.side).map cN.chart) := by
      have hstep : p.cursor (N + 1) = cN.connect p.k p.side := by
        rw [Pass.cursor, Function.iterate_succ_apply']
        change cN.step p.k p.side = cN.connect p.k p.side
        unfold Cursor.step; rw [if_neg (by simp [hndN]), if_neg hnrN]
      have hE : cN.w.sites p.side ∩ p.side.ray = ∅ := by
        by_contra hne
        have hdone_next : (p.cursor (N + 1)).done = true := hlen ▸ Nat.sInf_mem hterm
        rw [hstep] at hdone_next
        unfold Cursor.connect at hdone_next; dsimp only at hdone_next
        rw [if_neg hne] at hdone_next; exact Bool.noConfusion hdone_next
      show (p.cursor p.length).past = _
      rw [hlen, hstep]; unfold Cursor.connect; dsimp only; rw [if_pos hE]; rfl
    have hfin_c : cN.past.finish = cN.chart (pt 0) := by simpa [hndN] using hgeomN.finish_eq
    have hW_eq : QH \ p.arc.finiteTrace = QH \ cN.past.finiteTrace := by
      ext z; simp only [mem_diff, and_congr_right_iff]; intro hzH
      have har_cl : (alongRay p.side).trace ⊆ closure half := by
        rintro _ ⟨t, ht, rfl⟩; by_cases hlt : t < 1
        · simpa [alongRay, hlt, realPt] using N4_5J.realPt_mem_closure (p.side.sign * t / (1 - t))
        · simpa [alongRay, hlt] using N17_2Chart.pole_mem
      have hmap_run : ∀ t ∈ Icc (0 : ℝ) 1, ((alongRay p.side).map cN.chart).run t = cN.chart ((alongRay p.side).run t) := fun t ht => by
        rw [N17_2Chart.map_eq isClosed_closure.isCompact har_cl hcont, N61_1.run_of_mem ht]
        exact congrArg cN.chart (N1_2.run_eq_rep (alongRay p.side) ⟨t, ht⟩).symm
      have har_start : ((alongRay p.side).map cN.chart).start = cN.chart (pt 0) := by
        rw [Curve.start, hmap_run 0 ⟨le_rfl, zero_le_one⟩]; simp [alongRay, realPt]
      rw [harc, N7_3Base.curve_finiteTrace_join (hfin_c.trans har_start.symm)]
      constructor
      · intro hnot hm; exact hnot (Or.inl hm)
      · rintro hnot (h1 | ⟨t, ht, htz⟩)
        · exact hnot h1
        · rw [hmap_run t ht] at htz
          rcases eq_or_lt_of_le ht.1 with rfl | ht0
          · exact hnot ⟨1, ⟨zero_le_one, le_rfl⟩, hfin_c.trans (by simpa [alongRay, realPt] using htz)⟩
          · rcases eq_or_lt_of_le ht.2 with rfl | ht1
            · exact OnePoint.coe_ne_infty z (by simpa [alongRay, hpole] using htz.symm)
            · have hsr : p.side.sign * t / (1 - t) ∈ p.side.ray := by
                show 0 < p.side.sign * (p.side.sign * t / (1 - t))
                rw [mul_div_assoc', ← mul_assoc, Side.sign_sq, one_mul]; exact div_pos ht0 (sub_pos.2 ht1)
              obtain ⟨r, _, hr⟩ := hs_ray _ hsr
              have hz_eq : z = (r : ℂ) := OnePoint.coe_injective (by simpa [alongRay, ht1, realPt] using htz.symm.trans hr.symm)
              rw [hz_eq] at hzH; exact lt_irrefl 0 (show (0 : ℝ) < ((r : ℂ)).im from hzH)
    have hcl_past : IsClosed cN.past.finiteTrace :=
      (isCompact_Icc.image (N17_2Window.continuous_run cN.past)).isClosed.preimage OnePoint.continuous_coe
    have hD_comp : IsComp (QH \ p.arc.finiteTrace) (localCoord cN.chart '' QH) := by
      rw [hW_eq]
      have hsub_W : localCoord cN.chart '' QH ⊆ QH \ cN.past.finiteTrace := fun w hw => by
        rw [hdom] at hw; exact ⟨hw.1, fun hm => hw.2 (N7_3Base.mem_fillH_of_mem ⟨hw.1, hm⟩)⟩
      have hA_conn : IsPreconnected (localCoord cN.chart '' QH) :=
        InteractingSLE.convex_H.isPreconnected.image _ hdiff.continuousOn
      have hA_open : IsOpen (localCoord cN.chart '' QH) :=
        QuantumZipper.CA.isOpen_image_of_injOn N1_1.isOpen_H hdiff hinj N1_1.isOpen_H subset_rfl
      obtain ⟨w1, hw1⟩ : (localCoord cN.chart '' QH).Nonempty := ⟨localCoord cN.chart Complex.I, ⟨Complex.I, by show 0 < Complex.I.im; simp, rfl⟩⟩
      -- Compact-closure proof that `closure (localCoord cN.chart '' QH) ∩ (QH \ cN.past.finiteTrace) ⊆ localCoord cN.chart '' QH`!
      have hA_cl : closure (localCoord cN.chart '' QH) ∩ (QH \ cN.past.finiteTrace) ⊆ localCoord cN.chart '' QH := by
        intro w ⟨hwcl, hwH, hw_not⟩
        obtain ⟨u_seq, hu_mem, hu_tend⟩ := mem_closure_iff_seq_limit.1 hwcl
        choose z_seq hz_H hz_eq using hu_mem
        have hKcomp : IsCompact (closure half) := isClosed_closure.isCompact
        obtain ⟨u₀, hu₀_cl, hcl_u₀⟩ := hKcomp.exists_mapClusterPt
          (f := atTop) (u := fun n => pt (z_seq n))
          (by rw [Filter.le_principal_iff]; exact Eventually.of_forall fun n => N1_1.pt_mem_cl (le_of_lt (hz_H n)))
        have hle_cl : Filter.map (fun n => pt (z_seq n)) atTop ≤ 𝓟 (closure half) := by
          rw [Filter.le_principal_iff, Filter.mem_map]
          exact Eventually.of_forall fun n => N1_1.pt_mem_cl (le_of_lt (hz_H n))
        have hcl_within : ClusterPt u₀ (Filter.map (fun n => pt (z_seq n)) atTop ⊓ 𝓟 (closure half)) := by
          rwa [inf_of_le_left hle_cl]
        have hc_cl : MapClusterPt (cN.chart u₀) atTop (fun n => cN.chart (pt (z_seq n))) := by
          have h1 : ClusterPt (cN.chart u₀) (Filter.map cN.chart (Filter.map (fun n => pt (z_seq n)) atTop ⊓ 𝓟 (closure half))) :=
            ClusterPt.map hcl_within (hcont u₀ hu₀_cl).tendsto Filter.tendsto_map
          rw [inf_of_le_left hle_cl, Filter.map_map] at h1
          exact h1
        have hpt_tend : Tendsto (fun n => cN.chart (pt (z_seq n))) atTop (𝓝 (pt w)) :=
          (OnePoint.continuous_coe.tendsto w |>.comp hu_tend).congr fun n => by
            show pt (u_seq n) = cN.chart (pt (z_seq n))
            rw [← hz_eq n, ← N17_2Chart.pt_value (hgeomN.finite_on_cl hndN _ (le_of_lt (hz_H n)))]
        have hcu : cN.chart u₀ = pt w := by
          by_contra hne
          obtain ⟨U, V, hUo, hVo, huU, hwV, hdisj⟩ := t2_separation hne
          have hV_ev : ∀ᶠ n in atTop, cN.chart (pt (z_seq n)) ∈ V := hpt_tend.eventually (hVo.mem_nhds hwV)
          have hU_freq : ∃ᶠ n in atTop, cN.chart (pt (z_seq n)) ∈ U :=
            (mapClusterPt_iff_frequently.1 hc_cl) U (hUo.mem_nhds huU)
          obtain ⟨n, hnU, hnV⟩ := (hU_freq.and_eventually hV_ev).exists
          exact Set.disjoint_left.1 hdisj hnU hnV
        cases hu0 : u₀ using OnePoint.rec with
        | infty =>
          rw [hu0] at hcu; change cN.chart pole = pt w at hcu
          rw [hpole] at hcu; exact (OnePoint.coe_ne_infty w hcu.symm).elim
        | coe z₀ =>
          have hzim : 0 ≤ z₀.im := by
            by_contra hneg; push_neg at hneg
            have hopen : IsOpen (pt '' {z : ℂ | z.im < 0}) :=
              OnePoint.isOpenMap_coe _ (isOpen_lt Complex.continuous_im continuous_const)
            obtain ⟨_, ⟨v, hv, heqv⟩, ⟨z', hz', heqz'⟩⟩ := mem_closure_iff.1 (hu0 ▸ hu₀_cl) _ hopen ⟨z₀, hneg, rfl⟩
            have hv' : v = z' := OnePoint.coe_injective (heqv.trans heqz'.symm)
            have hvneg : v.im < 0 := hv
            have hz'pos : 0 < z'.im := hz'
            rw [hv'] at hvneg; linarith
          rcases eq_or_lt_of_le hzim with him0 | himpos
          · exfalso
            have hz0_real : (z₀ : Sph) = realPt z₀.re := congrArg pt (Complex.ext rfl him0.symm)
            rw [hu0, hz0_real] at hcu
            rcases lt_trichotomy (p.side.sign * z₀.re) 0 with hneg | hz0' | hpos
            · have hzr_opp : z₀.re ∈ p.side.opp.ray := by show 0 < p.side.opp.sign * z₀.re; rw [Side.opp_sign, neg_mul]; linarith
              rcases lt_trichotomy (p.side.opp.sign * z₀.re) (p.side.opp.sign * y_star) with hlt | heq | hgt
              · exact hw_not ((hside_past z₀.re hzr_opp hlt).1 |> fun hm => hcu ▸ hm)
              · have hy_eq : z₀.re = y_star := mul_left_cancel₀ (by cases p.side <;> norm_num [Side.opp, Side.sign]) heq
                rw [hy_eq, h0_eq] at hcu; have := OnePoint.coe_injective hcu; rw [← this] at hwH; simp [QuantumZipper.H] at hwH
              · obtain ⟨r, _, hr⟩ := hopp_ray z₀.re (by rw [mul_sub]; linarith)
                rw [hr] at hcu; have := OnePoint.coe_injective hcu; rw [← this] at hwH; simp [QuantumZipper.H] at hwH
            · have hr0 : z₀.re = 0 := (mul_eq_zero.1 hz0').resolve_left (by cases p.side <;> norm_num [Side.sign])
              rw [hr0] at hcu
              exact hw_not (⟨1, ⟨zero_le_one, le_rfl⟩, hfin_c.trans (by simpa [realPt] using hcu)⟩)
            · obtain ⟨r, _, hr⟩ := hs_ray z₀.re hpos
              rw [hr] at hcu; have := OnePoint.coe_injective hcu; rw [← this] at hwH; simp [QuantumZipper.H] at hwH
          · refine ⟨z₀, himpos, ?_⟩
            rw [hu0] at hcu; show value (cN.chart (z₀ : Sph)) = w; rw [hcu]; simp [value, pt]
      refine ⟨w1, hsub_W hw1, ?_⟩
      refine subset_antisymm (hA_conn.subset_connectedComponentIn hw1 hsub_W) ?_
      have hcc_conn : IsPreconnected (connectedComponentIn (QH \ cN.past.finiteTrace) w1) := isPreconnected_connectedComponentIn
      have hcc_sub := connectedComponentIn_subset (QH \ cN.past.finiteTrace) w1
      by_contra hnsub; rw [Set.not_subset] at hnsub
      obtain ⟨w2, hw2_cc, hw2_nA⟩ := hnsub
      have hcov : connectedComponentIn (QH \ cN.past.finiteTrace) w1 ⊆
          (localCoord cN.chart '' QH) ∪ (closure (localCoord cN.chart '' QH))ᶜ := fun z hz => by
        by_cases hzc : z ∈ closure (localCoord cN.chart '' QH)
        · exact Or.inl (hA_cl ⟨hzc, hcc_sub hz⟩)
        · exact Or.inr hzc
      obtain ⟨z, _, hzA, hznc⟩ := hcc_conn _ _ hA_open isClosed_closure.isOpen_compl hcov
        ⟨w1, mem_connectedComponentIn (hsub_W hw1), hw1⟩
        ⟨w2, hw2_cc, fun hcl => hw2_nA (hA_cl ⟨hcl, hcc_sub hw2_cc⟩)⟩
      exact hznc (subset_closure hzA)
    -- Now `p.retained.dom` and `localCoord cN.chart '' QH` are BOTH connected components of `QH \ p.arc.finiteTrace`
    -- and BOTH meet a small half-disk around `cN.chart (realPt (y_star + p.side.opp.sign)) ∈ p.side.opp.physicalRay`!
    obtain ⟨w₀, _, hw₀_eq⟩ := hret.2.2.2.1
    obtain ⟨w₁, _, hw₁_eq⟩ := hD_comp
    have hy1_gt : p.side.opp.sign * ((y_star + p.side.opp.sign) - y_star) > 0 := by
      rw [add_sub_cancel_left, Side.sign_sq]; exact one_pos
    obtain ⟨r_phys, hr_phys, hfr_eq⟩ := hopp_ray (y_star + p.side.opp.sign) hy1_gt
    have hr_not_arc : realPt r_phys ∉ p.arc.trace :=
      fun hm => Set.disjoint_left.1 hgood.2.2.2.1 hm ⟨r_phys, hr_phys, rfl⟩
    have hcl_arc : IsClosed p.arc.finiteTrace :=
      (isCompact_Icc.image (N17_2Window.continuous_run p.arc)).isClosed.preimage OnePoint.continuous_coe
    obtain ⟨δ, hδ, hball_disj⟩ := Metric.isOpen_iff.1 hcl_arc.isOpen_compl (r_phys : ℂ) hr_not_arc
    have hball_conn : IsPreconnected (Metric.ball (r_phys : ℂ) δ ∩ QH) :=
      ((convex_ball (r_phys : ℂ) δ).inter InteractingSLE.convex_H).isPreconnected
    have hbase_ret : p.retained.chart '' p.side.opp.physicalRay = p.side.opp.physicalRay := by
      have h1 : p.retained.base = p.side.opp.physicalRay := hfp.2.2.2.1
      have h2 : p.retained.side = p.side.opp := hfp.2.2.1
      have hb : p.retained.base = p.retained.chart '' p.retained.side.physicalRay := rfl
      rw [hb, h2] at h1; exact h1
    have hr_in_ret : realPt r_phys ∈ p.retained.chart '' p.side.opp.physicalRay :=
      hbase_ret.symm ▸ ⟨r_phys, hr_phys, rfl⟩
    obtain ⟨_, ⟨x', hx'r, rfl⟩, hx'_eq⟩ := hr_in_ret
    have hret_tend : Tendsto (fun n : ℕ => localCoord p.retained.chart ((x' : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I))
        atTop (𝓝 (r_phys : ℂ)) := by
      have h1 : Tendsto (fun n : ℕ => p.retained.chart (pt ((x' : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I)))
          atTop (𝓝 (realPt r_phys)) := by
        rw [← hx'_eq]
        refine (hret.2.2.2.2.1.1.1.2 (realPt x') (N4_5J.realPt_mem_closure x')).tendsto.comp ?_
        refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => N1_1.pt_mem_cl (by simp; positivity)⟩
        have ht0 : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I) atTop (𝓝 0) := by
          simpa using (Complex.continuous_ofReal.tendsto 0 |>.comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).mul_const Complex.I
        exact OnePoint.continuous_coe.continuousAt.tendsto.comp (by simpa using tendsto_const_nhds.add ht0)
      exact ((N4_5.continuousAt_value (OnePoint.coe_ne_infty r_phys)).tendsto.comp h1).congr fun _ => rfl
    obtain ⟨n₁, hn₁⟩ := (hret_tend.eventually (Metric.ball_mem_nhds (r_phys : ℂ) hδ)).exists
    have hball_sub_ret : Metric.ball (r_phys : ℂ) δ ∩ QH ⊆ (p.retained.dom : Set ℂ) := by
      rw [hw₀_eq]
      have hmem_dom : localCoord p.retained.chart ((x' : ℂ) + ((1 / ((n₁ : ℝ) + 1) : ℝ) : ℂ) * Complex.I) ∈
          connectedComponentIn (QH \ p.arc.finiteTrace) w₀ := by
        rw [← hw₀_eq]; exact hpf.2.2.2.1 ▸ mem_image_of_mem _ (by show 0 < _; simp; positivity)
      rw [← connectedComponentIn_eq hmem_dom]
      exact hball_conn.subset_connectedComponentIn ⟨hn₁, hpf.2.1 (by show 0 < _; simp; positivity)⟩
        fun w hw => ⟨hw.2, hball_disj hw.1⟩
    have hcN_tend : Tendsto (fun n : ℕ => localCoord cN.chart (((y_star + p.side.opp.sign : ℝ) : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I))
        atTop (𝓝 (r_phys : ℂ)) := by
      have h1 : Tendsto (fun n : ℕ => cN.chart (pt (((y_star + p.side.opp.sign : ℝ) : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I)))
          atTop (𝓝 (realPt r_phys)) := by
        rw [← hfr_eq]
        refine (hcont (realPt (y_star + p.side.opp.sign)) (N4_5J.realPt_mem_closure _)).tendsto.comp ?_
        refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => N1_1.pt_mem_cl (by simp; positivity)⟩
        have ht0 : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I) atTop (𝓝 0) := by
          simpa using (Complex.continuous_ofReal.tendsto 0 |>.comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).mul_const Complex.I
        exact OnePoint.continuous_coe.continuousAt.tendsto.comp (by simpa using tendsto_const_nhds.add ht0)
      exact ((N4_5.continuousAt_value (OnePoint.coe_ne_infty r_phys)).tendsto.comp h1).congr fun _ => rfl
    obtain ⟨n₂, hn₂⟩ := (hcN_tend.eventually (Metric.ball_mem_nhds (r_phys : ℂ) hδ)).exists
    have hz₂H : ((y_star + p.side.opp.sign : ℝ) : ℂ) + ((1 / ((n₂ : ℝ) + 1) : ℝ) : ℂ) * Complex.I ∈ QH := by show 0 < _; simp; positivity
    set w_m := localCoord cN.chart (((y_star + p.side.opp.sign : ℝ) : ℂ) + ((1 / ((n₂ : ℝ) + 1) : ℝ) : ℂ) * Complex.I)
    have hwm_D : w_m ∈ localCoord cN.chart '' QH := ⟨_, hz₂H, rfl⟩
    have hwm_ret : w_m ∈ (p.retained.dom : Set ℂ) := hball_sub_ret ⟨hn₂, (hdom ▸ hwm_D).1⟩
    rw [hw₀_eq, hw₁_eq] at hwm_ret hwm_D ⊢
    exact (connectedComponentIn_eq hwm_ret).symm.trans (connectedComponentIn_eq hwm_D)
  have hret_pole : p.retained.chart pole = pole := hfp.2.2.2.2.2.2.2
  have hret_zero : p.retained.chart (pt 0) = pt 0 := hfp.2.2.2.2.2.2.1
  have hD_sub : (p.retained.dom : Set ℂ) ⊆ QH := fun w hw => by rw [hdom_eq, hdom] at hw; exact hw.1
  obtain ⟨lam_s, y₀, hlam, hfac⟩ := conformal_factor_of_same_dom p.retained.dom.isOpen hD_sub
    hcont (hgeomN.finite_on_cl hndN) hdiff hinj hdom_eq.symm
    hret.2.2.2.2.1.1.1.2 hret_pole hpf.1 hpf.2.2.1 hpf.2.2.2.1
  -- Continuity on `closure half` extends `hfac` to all of `ℝ`: `p.retained.chart (realPt x) = cN.chart (realPt (lam_s * x + y₀))`!
  have hfac_cl : ∀ x : ℝ, p.retained.chart (realPt x) = cN.chart (realPt (lam_s * x + y₀)) := fun x => by
    have heq : EqOn p.retained.chart (fun w => cN.chart (OnePoint.map (fun z : ℂ => (lam_s : ℂ) * z + (y₀ : ℂ)) w)) (closure half) := by
      have haff_tend : Tendsto (fun z : ℂ => (lam_s : ℂ) * z + (y₀ : ℂ)) (Filter.coclosedCompact ℂ) (Filter.coclosedCompact ℂ) := by
        rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded, Filter.tendsto_atTop]
        intro R
        have hcb : (Metric.closedBall (0 : ℂ) ((max R 0 + |y₀|) / lam_s))ᶜ ∈ Bornology.cobounded ℂ := by
          rw [Metric.cobounded_eq_cocompact]; exact (isCompact_closedBall (0 : ℂ) _).compl_mem_cocompact
        filter_upwards [hcb] with z hz_c
        have hz : (max R 0 + |y₀|) / lam_s ≤ ‖z‖ := by
          by_contra hlt; push_neg at hlt
          exact hz_c (by rw [Metric.mem_closedBall, dist_zero_right]; exact hlt.le)
        have h1 : lam_s * ‖z‖ - |y₀| ≤ ‖(lam_s : ℂ) * z + (y₀ : ℂ)‖ := by
          have := norm_sub_norm_le ((lam_s : ℂ) * z) (-(y₀ : ℂ))
          simp only [sub_neg_eq_add, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlam] at this
          exact this
        have h2 : max R 0 + |y₀| ≤ lam_s * ‖z‖ := by
          have := mul_le_mul_of_nonneg_left hz hlam.le
          rwa [mul_div_cancel₀ _ hlam.ne'] at this
        linarith [le_max_left R 0]
      have haff_cont : Continuous (OnePoint.map (fun z : ℂ => (lam_s : ℂ) * z + (y₀ : ℂ))) :=
        OnePoint.continuous_map ((continuous_const.mul continuous_id).add continuous_const) haff_tend
      have haff_maps : MapsTo (OnePoint.map (fun z : ℂ => (lam_s : ℂ) * z + (y₀ : ℂ))) half half := by
        rintro _ ⟨z, hz, rfl⟩
        exact ⟨(lam_s : ℂ) * z + (y₀ : ℂ), by
          show 0 < ((lam_s : ℂ) * z + (y₀ : ℂ)).im
          simp [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re]
          exact mul_pos hlam hz, rfl⟩
      refine EqOn.of_subset_closure (s := half) ?_ hret.2.2.2.2.1.1.1.2
        (hcont.comp haff_cont.continuousOn (haff_maps.closure_of_continuousOn haff_cont.continuousOn))
        subset_closure le_rfl
      rintro _ ⟨z, hz, rfl⟩
      have h1 : p.retained.chart (pt z) = pt (localCoord p.retained.chart z) := by
        have hne : p.retained.chart (pt z) ≠ pole := fun hp => by
          have : localCoord p.retained.chart z = 0 := by simp [localCoord, hp, value, pt]
          have hm : localCoord p.retained.chart z ∈ QH := hpf.2.1 hz
          rw [this] at hm; simp [QuantumZipper.H] at hm
        exact (N17_2Chart.pt_value hne).symm
      have hz' : (lam_s : ℂ) * z + (y₀ : ℂ) ∈ QH := by
        show 0 < ((lam_s : ℂ) * z + (y₀ : ℂ)).im
        simp [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re]; exact mul_pos hlam hz
      have h2 : cN.chart (pt ((lam_s : ℂ) * z + (y₀ : ℂ))) = pt (localCoord cN.chart ((lam_s : ℂ) * z + (y₀ : ℂ))) :=
        (N17_2Chart.pt_value (hgeomN.finite_on_cl hndN _ (le_of_lt hz'))).symm
      rw [h1, hfac z hz, ← h2]; rfl
    have := heq (N4_5J.realPt_mem_closure x)
    simpa [realPt, pt, OnePoint.map, Complex.ofReal_add, Complex.ofReal_mul] using this
  -- Identify `y₀ = y_star` by evaluating `hfac_cl 0` (`cN.chart (realPt y₀) = pt 0`)!
  have hy0_eq : y₀ = y_star := by
    have h0' : cN.chart (realPt y₀) = pt 0 := (hfac_cl 0).symm.trans (by simpa [realPt] using hret_zero)
    by_contra hne
    rcases lt_or_gt_of_ne (show p.side.opp.sign * (y₀ - y_star) ≠ 0 by
      intro hz; apply hne; cases p.side <;> simp only [Side.opp, Side.sign] at hz <;> linarith) with hlt | hgt
    · -- `s.opp.sign * y₀ < s.opp.sign * y_star`: either `y₀ ∈ s.ray`, `y₀ = 0` (with `y_star ≠ 0`), or `0 < s.opp.sign * y₀ < s.opp.sign * y_star`!
      rcases lt_trichotomy (p.side.opp.sign * y₀) 0 with hy_s | hy_z | hy_mid
      · have hy_ray : 0 < p.side.sign * y₀ := by rw [Side.opp_sign, neg_mul] at hy_s; linarith
        obtain ⟨r, hr, he⟩ := hs_ray y₀ hy_ray
        rw [h0'] at he
        have hr0 : r = 0 := Complex.ofReal_injective (OnePoint.coe_injective he)
        rw [hr0] at hr; simp [Side.ray] at hr
      · have hy0z : y₀ = 0 := by cases p.side <;> simp only [Side.opp, Side.sign] at hy_z <;> linarith
        subst hy0z
        have hfin_c : cN.past.finish = pt 0 := by
          have := hgeomN.finish_eq; rw [hndN, if_neg Bool.false_ne_true] at this; exact this.trans h0'
        rcases hgeomN.piece.simple with hconst | hsimp
        · exact hne (hy_star.2 hconst).symm
        · exact zero_ne_one (hsimp unitInterval.zero_mem unitInterval.one_mem (hgeomN.piece.start_eq.trans hfin_c.symm))
      · -- Pick `ε > 0` tiny so `y' := lam_s * (p.side.opp.sign * ε) + y₀` lies strictly in `(0, y_star)` on `p.side.opp.ray`,
        -- giving `p.retained.chart (realPt (p.side.opp.sign * ε)) ∈ cN.past.trace ∩ p.side.opp.physicalRay`, contradicting `disj_opp`!
        let ε := (p.side.opp.sign * (y_star - y₀)) / (2 * lam_s)
        have hε : 0 < ε := div_pos (by rw [mul_sub] at hlt ⊢; linarith) (by positivity)
        let x' := p.side.opp.sign * ε
        have hx'_opp : x' ∈ p.side.opp.ray := by
          show 0 < p.side.opp.sign * (p.side.opp.sign * ε); rw [← mul_assoc, Side.sign_sq, one_mul]; exact hε
        have hy'_pos : 0 < p.side.opp.sign * (lam_s * x' + y₀) := by
          have h1 : p.side.opp.sign * (lam_s * x' + y₀) = lam_s * ε + p.side.opp.sign * y₀ := by
            dsimp only [x']; have hsq := Side.sign_sq p.side.opp; linear_combination lam_s * ε * hsq
          linarith [mul_pos hlam hε]
        have hy'_lt : p.side.opp.sign * (lam_s * x' + y₀) < p.side.opp.sign * y_star := by
          have h1 : p.side.opp.sign * (lam_s * x' + y₀) = lam_s * ε + p.side.opp.sign * y₀ := by
            dsimp only [x']; have hsq := Side.sign_sq p.side.opp; linear_combination lam_s * ε * hsq
          have h2 : lam_s * ε = p.side.opp.sign * (y_star - y₀) / 2 := by
            dsimp only [ε]; field_simp [hlam.ne']
          rw [h1, h2, mul_sub]; rw [mul_sub] at hlt; linarith
        have hmem_tr : cN.chart (realPt (lam_s * x' + y₀)) ∈ cN.past.trace := (hside_past _ hy'_pos hy'_lt).1
        have hbase_ret : p.retained.chart '' p.side.opp.physicalRay = p.side.opp.physicalRay := by
          have h1 : p.retained.base = p.side.opp.physicalRay := hfp.2.2.2.1
          have h2 : p.retained.side = p.side.opp := hfp.2.2.1
          have hb : p.retained.base = p.retained.chart '' p.retained.side.physicalRay := rfl
          rw [hb, h2] at h1; exact h1
        have hmem_opp : cN.chart (realPt (lam_s * x' + y₀)) ∈ p.side.opp.physicalRay := by
          rw [← hfac_cl x']; exact hbase_ret ▸ mem_image_of_mem _ ⟨x', hx'_opp, rfl⟩
        exact Set.disjoint_left.1 hgeomN.piece.disj_opp hmem_tr hmem_opp
    · obtain ⟨r, hr, he⟩ := hopp_ray y₀ hgt
      rw [h0'] at he
      have hr0 : r = 0 := Complex.ofReal_injective (OnePoint.coe_injective he)
      rw [hr0] at hr; simp [Side.ray] at hr
  subst hy0_eq
  refine ⟨lam_s, y₀, hlam, hfac, ?_, ?_⟩
  · -- `p.noise = pullAdd (z ↦ lam_s * z + y₀) 0 cN.h` via `N4_6FieldCompose.pullAdd_comp` + `lift_eqOn_of_tendsto_zero`!
    rw [hh_eq]
    have hmapsH : MapsTo (localCoord cN.chart) (points hWin) (points hWin) := fun z hz => (hdom ▸ mem_image_of_mem _ hz).1
    have haff_d : DifferentiableOn ℂ (fun z : ℂ => (lam_s : ℂ) * z + (y₀ : ℂ)) (points hWin) :=
      (differentiableOn_const _ |>.mul differentiableOn_id).add (differentiableOn_const _)
    have haff_i : InjOn (fun z : ℂ => (lam_s : ℂ) * z + (y₀ : ℂ)) (points hWin) := fun z₁ _ z₂ _ he =>
      mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hlam.ne') (add_right_cancel he)
    have haff_m : MapsTo (fun z : ℂ => (lam_s : ℂ) * z + (y₀ : ℂ)) (points hWin) (points hWin) := fun z hz => by
      show 0 < ((lam_s : ℂ) * z + (y₀ : ℂ)).im
      simp [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re]; exact mul_pos hlam hz
    have hlift_comp : Lift QH (localCoord p.retained.chart) (fun z => α ((lam_s : ℂ) * z + (y₀ : ℂ))) := by
      refine ⟨hlift.1.comp ((continuous_const.mul continuous_id).add continuous_const).continuousOn haff_m, fun z hz => ?_⟩
      have hev : localCoord p.retained.chart =ᶠ[𝓝 z] fun w => localCoord cN.chart ((lam_s : ℂ) * w + (y₀ : ℂ)) :=
        Filter.eventuallyEq_of_mem (N1_1.isOpen_H.mem_nhds hz) hfac
      rw [hev.deriv_eq]
      have hhd := (hdiff _ (haff_m hz)).differentiableAt (N1_1.isOpen_H.mem_nhds (haff_m hz))
      have hda : HasDerivAt (fun w : ℂ => (lam_s : ℂ) * w + (y₀ : ℂ)) (lam_s : ℂ) z := by
        simpa using ((hasDerivAt_id z).const_mul (lam_s : ℂ)).add_const (y₀ : ℂ)
      rw [show deriv (fun w : ℂ => localCoord cN.chart ((lam_s : ℂ) * w + (y₀ : ℂ))) z =
            deriv (localCoord cN.chart) ((lam_s : ℂ) * z + (y₀ : ℂ)) * (lam_s : ℂ) from (hhd.hasDerivAt.comp z hda).deriv]
      have harg := hlift.2 _ (haff_m hz)
      unfold ArgOf at harg ⊢
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlam, Complex.ofReal_mul, mul_comm (lam_s : ℂ)]
      calc deriv (localCoord cN.chart) ((lam_s : ℂ) * z + (y₀ : ℂ)) * (lam_s : ℂ)
          = ((‖deriv (localCoord cN.chart) ((lam_s : ℂ) * z + (y₀ : ℂ))‖ : ℂ) *
              Complex.exp (Complex.I * (α ((lam_s : ℂ) * z + (y₀ : ℂ)) : ℂ))) * (lam_s : ℂ) := by rw [harg]
        _ = (‖deriv (localCoord cN.chart) ((lam_s : ℂ) * z + (y₀ : ℂ))‖ : ℂ) * (lam_s : ℂ) *
              Complex.exp (Complex.I * (α ((lam_s : ℂ) * z + (y₀ : ℂ)) : ℂ)) := by ring
    -- Both `p.retained.arg` and `z ↦ α (lam_s * z + y₀)` tend to `0` at `p.side.opp.sign * 1 ∈ p.side.opp.ray`!
    have harg_eq : EqOn p.retained.arg (fun z => α ((lam_s : ℂ) * z + (y₀ : ℂ))) QH := by
      refine lift_eqOn_of_tendsto_zero (r := p.side.opp.sign) hpf.1 hpf.2.2.1 hret.2.2.2.2.2.2.2.2.2.1 hlift_comp ?_ ?_
      · exact hret.2.2.2.2.2.2.2.2.2.2 (p.side.opp.sign) (by
          change p.side.opp.sign ∈ p.retained.side.ray
          rw [hfp.2.2.1]; show 0 < p.side.opp.sign * p.side.opp.sign; rw [Side.sign_sq]; exact one_pos)
      · have hgt : p.side.opp.sign * ((lam_s * p.side.opp.sign + y₀) - y₀) > 0 := by
          rw [add_sub_cancel_right, mul_left_comm, Side.sign_sq, mul_one]; exact hlam
        exact (hα0 (lam_s * p.side.opp.sign + y₀) hgt).comp (tendsto_nhdsWithin_iff.2
          ⟨by have hc : Continuous (fun z : ℂ => (lam_s : ℂ) * z + (y₀ : ℂ)) :=
                (continuous_const.mul continuous_id).add continuous_const
              simpa [Complex.ofReal_add, Complex.ofReal_mul] using
                (hc.continuousAt (x := (p.side.opp.sign : ℂ))).tendsto.mono_left nhdsWithin_le_nhds,
           eventually_nhdsWithin_of_forall haff_m⟩)
    change p.retained.inPocket k p.field = _
    unfold Pocket.inPocket coordField
    rw [N4_6FieldCompose.pullAdd_comp hdiff hinj hmapsH (hlift.1.const_mul (-chi k))
      haff_d haff_i haff_m continuousOn_const]
    exact N4_6FieldRead.pullAdd_congr_on p.field hfac fun z hz => by
      simp only [harg_eq hz, add_zero]
  · -- Mean equality on `QH`: both sides are bounded harmonic functions on `QH` whose boundary limits
    -- match off a finite set `E ⊆ ℝ` (`InteractingSLE.eqOn_of_tendsto_sub_H` + `N4_1.mean_spec'`)!
    intro z hz
    obtain ⟨hh1, ⟨C1, hC1⟩, hlim1⟩ := N4_1.mean_spec' k cN.w
    obtain ⟨hh2, ⟨C2, hC2⟩, hlim2⟩ := N4_1.mean_spec' k (passWord k p.side p.remaining)
    have haff_d : DifferentiableOn ℂ (fun w : ℂ => (lam_s : ℂ) * w + (y₀ : ℂ)) QH :=
      (differentiableOn_const _ |>.mul differentiableOn_id).add (differentiableOn_const _)
    have haff_m : MapsTo (fun w : ℂ => (lam_s : ℂ) * w + (y₀ : ℂ)) QH QH := fun w hw => by
      show 0 < ((lam_s : ℂ) * w + (y₀ : ℂ)).im
      simp [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re]; exact mul_pos hlam hw
    have hh1' : InnerProductSpace.HarmonicOnNhd (fun w : ℂ => cN.w.mean k ((lam_s : ℂ) * w + (y₀ : ℂ))) QH :=
      harmonicOnNhd_comp_holo N1_1.isOpen_H N1_1.isOpen_H hh1 haff_d haff_m
    have hb1' : Bornology.IsBounded ((fun w : ℂ => cN.w.mean k ((lam_s : ℂ) * w + (y₀ : ℂ))) '' QH) :=
      Metric.isBounded_iff_subset_closedBall 0 |>.2 ⟨C1, by
        rintro _ ⟨w, hw, rfl⟩; simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
        exact hC1 _ (haff_m hw)⟩
    have hb2 : Bornology.IsBounded ((passWord k p.side p.remaining).mean k '' QH) :=
      Metric.isBounded_iff_subset_closedBall 0 |>.2 ⟨C2, by
        rintro _ ⟨w, hw, rfl⟩; simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
        exact hC2 _ hw⟩
    -- Finite exceptional set `E`: `0`, `-y₀ / lam_s`, preimages of `cN.w.marks`, `(passWord k s p.remaining).marks`,
    -- preimages of `u.steps`, and the finitely many piece-transition points of `p.arc`!
    obtain ⟨m_pc, τ_pc, hτ_pc_m, hτ_pc_0, hτ_pc_1, hpieces_pc⟩ := hgeomDone.piece.finite_pieces
    -- Preimage of each `p.arc.run (τ_pc i)` on `p.side.ray` is at most one point (by injectivity of `p.retained.chart`)!
    have hfin_tr : ({x : ℝ | p.retained.chart (realPt x) ∈ p.arc.run '' (Set.range τ_pc)}).Finite := by
      refine Set.Finite.preimage (fun a _ b _ hab => ?_) ((Set.finite_range τ_pc).image _)
      exact Complex.ofReal_injective (OnePoint.coe_injective
        (hret.2.2.2.2.1.2 (N4_5J.realPt_mem_closure a) (N4_5J.realPt_mem_closure b) hab))
    have hfin_u : ({x : ℝ | |(value (p.retained.chart (realPt x))).re| ∈ (p.data.steps.map Prod.fst).toFinset ∧
        p.retained.chart (realPt x) ∈ p.side.physicalRay}).Finite := by
      refine Set.Finite.subset (s := (fun x : ℝ => p.retained.chart (realPt x)) ⁻¹'
          (realPt '' (((p.data.steps.map Prod.fst).toFinset : Set ℝ) ∪
            (Neg.neg '' ((p.data.steps.map Prod.fst).toFinset : Set ℝ))))) ?_ ?_
      · refine Set.Finite.preimage (fun a _ b _ hab => ?_)
          (((Finset.finite_toSet _).union ((Finset.finite_toSet _).image _)).image _)
        exact Complex.ofReal_injective (OnePoint.coe_injective
          (hret.2.2.2.2.1.2 (N4_5J.realPt_mem_closure a) (N4_5J.realPt_mem_closure b) hab))
      · rintro x ⟨hmem, y, _, hy⟩
        have hv : (value (p.retained.chart (realPt x))).re = y := by rw [← hy]; simp [realPt, value, pt]
        rw [hv] at hmem
        refine ⟨y, ?_, hy⟩
        rcases le_or_gt 0 y with h0 | h0
        · left; rwa [abs_of_nonneg h0] at hmem
        · right; exact ⟨-y, by rwa [abs_of_neg h0] at hmem, neg_neg y⟩
    have hfin_desc : ({x : ℝ | 0 < p.side.sign * x ∧ p.remaining.val |x| ≠ p.exposed |x|}).Finite := by
      -- From `p.describes p.remaining`: `p.remaining.val =ᵐ[volume.restrict (Ioi 0)] p.exposed`, AND both
      -- `p.remaining.val` and `p.exposed` are piecewise constant with finitely many jumps, so they agree off a finite set!
      obtain ⟨m_b, b_b, v_b, hbm_b, hbpos_b, h0_b, hmid_b⟩ :=
        exposed_piecewise_const_of_pieces hret hgood.2.2.1
          (by have h1 := hfp.2.1.2.2.2.2.2.2.2.1; simpa [hfp.2.2.1, Side.opp_opp, Pocket.arc, hfp.2.2.2.2.1, hfp.2.2.2.2.2.1] using h1)
          (by have := hfp.2.1.2.2.2.2.1.1.2.1; rwa [hfp.2.2.2.2.1] at this)
          (by have := hfp.2.1.2.2.2.2.1.1.2.2; rwa [hfp.2.2.2.2.2.1] at this)
          (by have hpc := hgeomDone.piece.finite_pieces; rw [show (p.cursor (N + 1)).past = p.arc from by rw [← hlen]; rfl] at hpc; exact hpc)
      refine Set.Finite.subset (s := (fun r => p.side.sign * r) '' (Set.range b_b ∪ Set.range p.remaining.pos))
        (((Set.finite_range b_b).union (Set.finite_range p.remaining.pos)).image _) ?_
      intro x ⟨hxs, hne⟩
      by_contra hnot
      have hxabs : |x| = p.side.sign * x := by
        cases p.side
        · have hxn : x < 0 := by have : 0 < (-1 : ℝ) * x := hxs; linarith
          rw [abs_of_neg hxn]; simp [Side.sign]
        · have hxp : 0 < x := by simpa [Side.sign] using hxs
          rw [abs_of_pos hxp]; simp [Side.sign]
      have hx_not_b : |x| ∉ Set.range b_b := fun hm => hnot ⟨|x|, Or.inl hm, by
        rw [hxabs, ← mul_assoc, Side.sign_sq, one_mul]⟩
      have hx_not_p : |x| ∉ Set.range p.remaining.pos := fun hm => hnot ⟨|x|, Or.inr hm, by
        rw [hxabs, ← mul_assoc, Side.sign_sq, one_mul]⟩
      -- Both `p.remaining.val` and `p.exposed` are locally constant near `|x| > 0`, so if they differed at `|x|`
      -- they would differ on an open interval `( |x| - δ, |x| + δ ) ⊆ Ioi 0` of positive Lebesgue measure, contradicting `p.describes`!
      have hopen_b : IsOpen (Ioi (0 : ℝ) \ (Set.range b_b ∪ Set.range p.remaining.pos)) :=
        isOpen_Ioi.sdiff ((Set.finite_range b_b).union (Set.finite_range p.remaining.pos)).isClosed
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen_b |x| ⟨hxabs ▸ hxs, fun h => h.elim hx_not_b hx_not_p⟩
      have hconst_rem : ∀ r ∈ Metric.ball |x| δ, p.remaining.val r = p.remaining.val |x| := fun r hr => by
        unfold Wall.val; congr 1; refine Finset.sum_congr rfl fun i _ => ?_
        have hiff : p.remaining.pos i ≤ r ↔ p.remaining.pos i ≤ |x| := by
          constructor <;> intro hle <;> by_contra hgt <;> push_neg at hgt
          · have hmem_b : p.remaining.pos i ∈ Metric.ball |x| δ := by
              rw [Metric.mem_ball, Real.dist_eq, abs_lt]
              have hr' := abs_lt.1 (Metric.mem_ball.1 hr |> fun h => by rwa [Real.dist_eq] at h)
              constructor <;> linarith
            exact (hball hmem_b).2 (Or.inr ⟨i, rfl⟩)
          · have hmem_b : p.remaining.pos i ∈ Metric.ball |x| δ := by
              rw [Metric.mem_ball, Real.dist_eq, abs_lt]
              have hr' := abs_lt.1 (Metric.mem_ball.1 hr |> fun h => by rwa [Real.dist_eq] at h)
              constructor <;> linarith
            exact (hball hmem_b).2 (Or.inr ⟨i, rfl⟩)
        simp [hiff]
      have hconst_exp : ∀ r ∈ Metric.ball |x| δ, p.exposed r = p.exposed |x| := fun r hr => by
        -- Neither `r` nor `|x|` crosses any breakpoint `b_b i` inside `Metric.ball |x| δ`!
        have hsame_side : ∀ i : Fin m_b, b_b i < r ↔ b_b i < |x| := fun i => by
          constructor <;> intro hlt <;> by_contra hge <;> push_neg at hge
          · have hmem_b : b_b i ∈ Metric.ball |x| δ := by
              rw [Metric.mem_ball, Real.dist_eq, abs_lt]
              have hr' := abs_lt.1 (Metric.mem_ball.1 hr |> fun h => by rwa [Real.dist_eq] at h)
              constructor <;> linarith
            exact (hball hmem_b).2 (Or.inl ⟨i, rfl⟩)
          · have hmem_b : b_b i ∈ Metric.ball |x| δ := by
              rw [Metric.mem_ball, Real.dist_eq, abs_lt]
              have hr' := abs_lt.1 (Metric.mem_ball.1 hr |> fun h => by rwa [Real.dist_eq] at h)
              constructor <;> linarith
            exact (hball hmem_b).2 (Or.inl ⟨i, rfl⟩)
        by_cases hlt0 : ∀ i : Fin m_b, |x| < b_b i
        · have h1 := h0_b |x| (by refine ⟨hxabs ▸ hxs, ?_⟩; split_ifs with hm; exact hlt0 ⟨0, hm⟩; trivial)
          have h2 := h0_b r (by
            refine ⟨(hball hr).1, ?_⟩; split_ifs with hm
            · exact lt_of_le_of_ne (not_lt.1 fun h => (not_lt.2 (hlt0 ⟨0, hm⟩).le) ((hsame_side ⟨0, hm⟩).1 h))
                (fun heq => (hball hr).2 (Or.inl ⟨⟨0, hm⟩, heq.symm⟩))
            · trivial)
          exact h2.trans h1.symm
        · push_neg at hlt0
          -- Take the largest `i` with `b_b i < |x|`!
          let S_lt : Finset (Fin m_b) := Finset.univ.filter fun i => b_b i < |x|
          have hSne : S_lt.Nonempty := by
            obtain ⟨i, hi⟩ := hlt0
            exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, lt_of_le_of_ne hi fun heq => hx_not_b ⟨i, heq⟩⟩⟩
          let i₀ := S_lt.max' hSne
          have hi₀_lt : b_b i₀ < |x| := (Finset.mem_filter.1 (Finset.max'_mem S_lt hSne)).2
          have hi₀_gt : ∀ j : Fin m_b, i₀ < j → |x| < b_b j := fun j hj => by
            by_contra hle; push_neg at hle
            have hj_lt : b_b j < |x| := lt_of_le_of_ne hle fun heq => hx_not_b ⟨j, heq⟩
            exact (not_le.2 hj) (Finset.le_max' S_lt j (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj_lt⟩))
          have h1 := hmid_b i₀ |x| hi₀_lt hi₀_gt
          have h2 := hmid_b i₀ r ((hsame_side i₀).2 hi₀_lt) fun j hj =>
            lt_of_le_of_ne (not_lt.1 fun h => (not_lt.2 (hi₀_gt j hj).le) ((hsame_side j).1 h))
              (fun heq => (hball hr).2 (Or.inl ⟨j, heq.symm⟩))
          exact h2.trans h1.symm
      have hdesc_ae := hgood.2.2.2.2.2.1.2
      have hpos_m : (volume.restrict (Ioi (0 : ℝ))) (Metric.ball |x| δ) > 0 := by
        rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet,
          inter_eq_left.2 (fun r hr => (hball hr).1), Real.volume_ball]
        exact ENNReal.ofReal_pos.2 (by linarith)
      have hne_ae : (volume.restrict (Ioi (0 : ℝ))) {r | p.remaining.val r ≠ p.exposed r} = 0 := ae_iff.1 hdesc_ae
      have hsub_ne : Metric.ball |x| δ ⊆ {r | p.remaining.val r ≠ p.exposed r} := fun r hr => by
        rw [mem_setOf_eq, hconst_rem r hr, hconst_exp r hr]; exact hne
      exact hpos_m.ne' (measure_mono_null hsub_ne hne_ae)
    let E : Set ℝ := {0, -y₀ / lam_s} ∪ ((fun r => (r - y₀) / lam_s) '' cN.w.marks) ∪
      (passWord k p.side p.remaining).marks ∪ hfin_tr.toFinset ∪ hfin_u.toFinset ∪ hfin_desc.toFinset
    have hEfin : E.Finite :=
      (((((Set.toFinite _).union ((N4_5J.marks_fin cN.w).image _)).union
        (N4_5J.marks_fin _)).union (Finset.finite_toSet _)).union (Finset.finite_toSet _)).union (Finset.finite_toSet _)
    have hEq := InteractingSLE.eqOn_of_tendsto_sub_H hEfin.toFinset hh1' hh2 hb1' hb2 fun x hx => ?_
    · exact hEq hz
    · have hxE : x ∉ E := fun h => hx (hEfin.mem_toFinset.2 h)
      have hx0 : x ≠ 0 := fun h => hxE (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))))
      have hxy : lam_s * x + y₀ ≠ 0 := fun h => hxE (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (by
        field_simp [hlam.ne']; linarith)))))))
      have hxm1 : lam_s * x + y₀ ∉ cN.w.marks := fun hm =>
        hxE (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨lam_s * x + y₀, hm, by field_simp [hlam.ne']; ring⟩)))))
      have hxm2 : x ∉ (passWord k p.side p.remaining).marks := fun hm =>
        hxE (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      have hlim_lhs : Tendsto (fun w : ℂ => cN.w.mean k ((lam_s : ℂ) * w + (y₀ : ℂ))) (𝓝[QH] (x : ℂ))
          (𝓝 (cN.w.heights k (lam_s * x + y₀))) :=
        (hlim1 (lam_s * x + y₀) hxm1).comp (tendsto_nhdsWithin_iff.2
          ⟨by simpa [Complex.ofReal_add, Complex.ofReal_mul] using
            (((continuous_const.mul continuous_id).add continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds),
           eventually_nhdsWithin_of_forall haff_m⟩)
      have hlim_rhs : Tendsto ((passWord k p.side p.remaining).mean k) (𝓝[QH] (x : ℂ))
          (𝓝 ((passWord k p.side p.remaining).heights k x)) := hlim2 x hxm2
      -- Match the boundary heights `cN.w.heights k (lam_s * x + y₀) = (passWord k p.side p.remaining).heights k x`!
      have hht_eq : cN.w.heights k (lam_s * x + y₀) = (passWord k p.side p.remaining).heights k x := by
        have hrem_valid : p.remaining.valid := hgood.2.2.2.2.2.2.1.1
        have hpw_ord : (passWord k p.side p.remaining).ordered := (passWord_ok hk p.side hrem_valid).1
        -- Express `w.heights k r` in terms of `w.cum` off `0`:
        have hht_formula : ∀ (w : Word) (r : ℝ), w.ordered → r ≠ 0 → r ∉ w.marks →
            w.heights k r = (if 0 < r then 1 else -1) * lam k * (1 + w.cum (if 0 < r then .right else .left) |r|) := by
          intro w r hwo hr0 hrm
          unfold Word.heights InteractingSLE.forceBoundaryData
          split_ifs with hneg hpos
          · exfalso; linarith
          · have : r < 0 := hneg
            have h1 : ∀ i : Fin w.left.length, (r < w.xL i ↔ |w.xL i| ≤ |r|) := fun i => by
              have hle0 := hwo.2.1 i
              rw [abs_of_nonpos hle0, abs_of_neg hneg]
              have hne : w.xL i ≠ r := fun h => hrm (Or.inr (Or.inl ⟨i, h⟩))
              constructor <;> intro h <;> linarith [lt_or_gt_of_ne hne]
            have hsum : (∑ i : Fin w.left.length, if r < w.xL i then w.ρL i else 0) = w.cum .left |r| := by
              unfold Word.cum Word.atSide Word.xL Word.ρL
              rw [Finset.sum_filter]
              exact Finset.sum_congr rfl fun i _ => by simp [h1 i]
            rw [hsum]; change -(Real.pi / Real.sqrt k) * (1 + w.cum .left |r|) = -1 * lam k * (1 + w.cum .left |r|)
            unfold lam; ring
          · have hpos' : 0 < r := lt_of_le_of_ne (not_lt.1 hneg) hr0.symm
            have h1 : ∀ j : Fin w.right.length, (w.xR j ≤ r ↔ |w.xR j| ≤ |r|) := fun j => by
              have hge0 := hwo.2.2.2 j
              rw [abs_of_nonneg hge0, abs_of_pos hpos']
            have hsum : (∑ j : Fin w.right.length, if w.xR j ≤ r then w.ρR j else 0) = w.cum .right |r| := by
              unfold Word.cum Word.atSide Word.xR Word.ρR
              rw [Finset.sum_filter]
              exact Finset.sum_congr rfl fun j _ => by simp [h1 j]
            rw [hsum]; change (Real.pi / Real.sqrt k) * (1 + w.cum .right |r|) = 1 * lam k * (1 + w.cum .right |r|)
            unfold lam; ring
          · exfalso; linarith [lt_or_gt_of_ne hr0]
        rcases lt_or_gt_of_ne (show p.side.sign * x ≠ 0 by
          cases p.side <;> simp only [Side.sign] <;> linarith [lt_or_gt_of_ne hx0]) with hx_opp | hx_s
        · -- Case 1: `x ∈ p.side.opp.ray`: both heights equal `p.side.opp.sign * lam k * (1 + avoid k)`!
          have hxopp_ray : 0 < p.side.opp.sign * x := by rw [Side.opp_sign, neg_mul]; linarith
          have hgt_y : p.side.opp.sign * ((lam_s * x + y₀) - y₀) > 0 := by
            rw [add_sub_cancel_right, mul_left_comm]; exact mul_pos hlam hxopp_ray
          have hy_opp_pos : 0 < p.side.opp.sign * (lam_s * x + y₀) := by
            have hy0 : 0 ≤ p.side.opp.sign * y₀ := by
              rcases hy_star.1 with rfl | h; simp; exact h.le
            rw [mul_sub] at hgt_y; linarith
          rw [hht_formula cN.w (lam_s * x + y₀) hgeomN.word_ok.1 hxy hxm1,
              hht_formula (passWord k p.side p.remaining) x hpw_ord hx0 hxm2]
          have hcum1 : cN.w.cum p.side.opp |lam_s * x + y₀| = avoid k := hopp_cum _ hgt_y
          have hcum2 : (passWord k p.side p.remaining).cum p.side.opp |x| = avoid k := by
            have hat : (passWord k p.side p.remaining).atSide p.side.opp = [(0, avoid k)] := by cases p.side <;> rfl
            unfold Word.cum; rw [hat]; simp [abs_nonneg x]
          cases p.side
          · have h1 : 0 < lam_s * x + y₀ := by simpa [Side.opp, Side.sign] using hy_opp_pos
            have h2 : 0 < x := by simpa [Side.opp, Side.sign] using hxopp_ray
            simp only [h1, h2, ↓reduceIte]; rw [show Side.right = Side.left.opp from rfl, hcum1, hcum2]
          · have h1 : ¬ 0 < lam_s * x + y₀ := by have : 0 < (-1 : ℝ) * (lam_s * x + y₀) := hy_opp_pos; linarith
            have h2 : ¬ 0 < x := by have : 0 < (-1 : ℝ) * x := hxopp_ray; linarith
            simp only [h1, h2, ↓reduceIte]; rw [show Side.left = Side.right.opp from rfl, hcum1, hcum2]
        · -- Case 2: `x ∈ p.side.ray`: `(passWord k s p.remaining).heights k x = s.sign * lam k * (-1 + p.exposed |x|)`!
          have hxabs : |x| = p.side.sign * x := by
            cases p.side
            · have hxn : x < 0 := by have : 0 < (-1 : ℝ) * x := hx_s; linarith
              rw [abs_of_neg hxn]; simp [Side.sign]
            · have hxp : 0 < x := by simpa [Side.sign] using hx_s
              rw [abs_of_pos hxp]; simp [Side.sign]
          have hrem_eq : p.remaining.val |x| = p.exposed |x| := by
            by_contra hne
            exact hxE (Or.inr (hfin_desc.mem_toFinset.2 ⟨hx_s, hne⟩))
          have hrhs : (passWord k p.side p.remaining).heights k x = p.side.sign * lam k * (-1 + p.exposed |x|) := by
            rw [hht_formula (passWord k p.side p.remaining) x hpw_ord hx0 hxm2]
            have hcum_r : (passWord k p.side p.remaining).cum p.side |x| = -2 + p.remaining.val |x| :=
              N7_3Base.passWord_cum_self k p.side hrem_valid (abs_nonneg _)
            rw [hrem_eq] at hcum_r
            cases p.side
            · have hxn : ¬ 0 < x := by have : 0 < (-1 : ℝ) * x := hx_s; linarith
              simp only [hxn, ↓reduceIte, Side.sign]; rw [hcum_r]; ring
            · have hxp : 0 < x := by simpa [Side.sign] using hx_s
              simp only [hxp, ↓reduceIte, Side.sign]; rw [hcum_r]; ring
          rw [hrhs]
          -- Split on whether `r := lam_s * x + y₀` lies in `p.side.ray` or in `(0, y₀)` on `p.side.opp.ray`!
          rcases lt_or_gt_of_ne (show p.side.sign * (lam_s * x + y₀) ≠ 0 by
            cases p.side <;> simp only [Side.sign] <;> linarith [lt_or_gt_of_ne hxy]) with hr_opp | hr_s
          · -- Subcase 2a: `0 < p.side.opp.sign * r < p.side.opp.sign * y₀` → use `hside_past`!
            have hr_opp_pos : 0 < p.side.opp.sign * (lam_s * x + y₀) := by rw [Side.opp_sign, neg_mul]; linarith
            have hr_lt_y : p.side.opp.sign * (lam_s * x + y₀) < p.side.opp.sign * y₀ := by
              have : p.side.opp.sign * x < 0 := by rw [Side.opp_sign, neg_mul]; linarith
              rw [mul_add, ← mul_assoc, mul_comm p.side.opp.sign lam_s, mul_assoc]; nlinarith
            obtain ⟨_, _, hsp_orig, hsp_act⟩ := hside_past (lam_s * x + y₀) hr_opp_pos hr_lt_y
            by_cases horig : p.original |x|
            · -- `p.original |x|` means `∀ᶠ y in 𝓝 x, cN.chart (realPt (lam_s * y + y₀)) ∈ p.side.physicalRay`!
              have hch_orig : ∀ᶠ y in 𝓝 (lam_s * x + y₀), cN.chart (realPt y) ∈ p.side.physicalRay := by
                have hcont_inv : Continuous (fun y : ℝ => p.side.sign * ((y - y₀) / lam_s)) :=
                  continuous_const.mul ((continuous_id.sub continuous_const).div_const _)
                have hpre := hcont_inv.continuousAt.preimage_mem_nhds (by
                  have : p.side.sign * (((lam_s * x + y₀) - y₀) / lam_s) = |x| := by
                    rw [add_sub_cancel_right, mul_div_cancel_left₀ _ hlam.ne', hxabs]
                  rw [this]; exact horig)
                filter_upwards [hpre] with y hy
                have hpt_eq : p.retained.chart (realPt (p.side.sign * (p.side.sign * ((y - y₀) / lam_s)))) = cN.chart (realPt y) := by
                  rw [← mul_assoc, Side.sign_sq, one_mul, hfac_cl, mul_div_cancel₀ _ hlam.ne', sub_add_cancel]
                rwa [← hpt_eq]
              have hnotU : |(value (cN.chart (realPt (lam_s * x + y₀)))).re| ∉ p.data.steps.map Prod.fst := fun hm =>
                hxE (Or.inl (Or.inr (hfin_u.mem_toFinset.2 ⟨by rw [hfac_cl]; exact List.mem_toFinset.2 hm,
                  by rw [hfac_cl]; exact hch_orig.self_of_nhds⟩)))
              have hval_eq := hsp_orig hxm1 hch_orig hnotU
              rw [hval_eq]; unfold Pass.exposed; rw [if_pos horig]
              have hpt_x : p.retained.chart (realPt (p.side.sign * |x|)) = cN.chart (realPt (lam_s * x + y₀)) := by
                rw [hxabs, ← mul_assoc, Side.sign_sq, one_mul, hfac_cl]
              rw [hpt_x]
            · -- `¬ p.original |x|`: since `x ∉ hfin_tr`, `x` is strictly inside an ACTIVE piece of `p.arc`,
              -- so `p.retained.chart (realPt x) ∉ p.side.physicalRay` and `p.exposed |x| = 0`!
              have hnot_ch : ¬ ∀ᶠ y in 𝓝 (lam_s * x + y₀), cN.chart (realPt y) ∈ p.side.physicalRay := fun hev => by
                apply horig
                have hcont_f : Continuous (fun a : ℝ => lam_s * (p.side.sign * a) + y₀) :=
                  (continuous_const.mul (continuous_const.mul continuous_id)).add continuous_const
                have hpre := hcont_f.continuousAt.preimage_mem_nhds (by
                  have : lam_s * (p.side.sign * |x|) + y₀ = lam_s * x + y₀ := by
                    rw [hxabs, ← mul_assoc, Side.sign_sq, one_mul]
                  rw [this]; exact hev)
                filter_upwards [hpre] with a ha
                rwa [hfac_cl]
              have hact_ev : ∀ᶠ y in 𝓝 (lam_s * x + y₀),
                  cN.chart (realPt y) ∉ p.side.physicalRay → cN.w.heights k y = -p.side.sign * lam k := by
                filter_upwards [hsp_act hxm1 hnot_ch, (N4_5J.marks_fin cN.w).isClosed.isOpen_compl.mem_nhds hxm1] with y hy1 hy2
                exact hy1 hy2
              -- Direct local-constancy proof (works EVEN IF `cN.chart (realPt r)` IS an isolated point of an active piece on `s.physicalRay`!!):
              have hloc_const : ∀ᶠ y in 𝓝 (lam_s * x + y₀),
                  cN.w.heights k y = cN.w.heights k (lam_s * x + y₀) := by
                have ho : IsOpen (univ \ cN.w.marks) := (N4_5J.marks_fin cN.w).isClosed.isOpen_compl
                obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 ho (lam_s * x + y₀) ⟨trivial, hxm1⟩
                have hδ' : 0 < min δ |lam_s * x + y₀| := lt_min hδ (abs_pos.2 hxy)
                filter_upwards [Metric.ball_mem_nhds (lam_s * x + y₀) hδ'] with y hy
                have hym : y ∉ cN.w.marks := (hball (Metric.ball_subset_ball (min_le_left _ _) hy)).2
                have hy0 : y ≠ 0 := fun h0 => by
                  have := Metric.mem_ball.1 hy; rw [h0, Real.dist_eq, zero_sub, abs_neg] at this
                  exact (not_le.2 (this.trans_le (min_le_right _ _))) le_rfl
                have hsame_sign : 0 < y ↔ 0 < lam_s * x + y₀ := by
                  have h1 := Metric.mem_ball.1 hy; rw [Real.dist_eq] at h1
                  have h2 := h1.trans_le (min_le_right _ _)
                  rcases lt_or_gt_of_ne hxy with hn | hp
                  · rw [abs_of_neg hn] at h2; constructor <;> intro h <;> linarith [(abs_lt.1 h2).1, (abs_lt.1 h2).2]
                  · rw [abs_of_pos hp] at h2; constructor <;> intro h <;> linarith [(abs_lt.1 h2).1, (abs_lt.1 h2).2]
                rw [hht_formula cN.w y hgeomN.word_ok.1 hy0 hym,
                    hht_formula cN.w (lam_s * x + y₀) hgeomN.word_ok.1 hxy hxm1]
                simp only [hsame_sign]; congr 2
                unfold Word.cum; refine Finset.sum_congr rfl fun i _ => ?_
                have hiff : |((cN.w.atSide (if 0 < lam_s * x + y₀ then .right else .left)).get i).1| ≤ |y| ↔
                    |((cN.w.atSide (if 0 < lam_s * x + y₀ then .right else .left)).get i).1| ≤ |lam_s * x + y₀| := by
                  set a_m := ((cN.w.atSide (if 0 < lam_s * x + y₀ then .right else .left)).get i).1
                  have ham_mem : a_m ∈ cN.w.marks := by
                    split_ifs
                    · exact Or.inr (Or.inr ⟨i, rfl⟩)
                    · exact Or.inr (Or.inl ⟨i, rfl⟩)
                  have ham_out : a_m ∉ Metric.ball (lam_s * x + y₀) δ := fun h => (hball h).2 ham_mem
                  have hy_in : dist y (lam_s * x + y₀) < δ :=
                    (Metric.mem_ball.1 hy).trans_le (min_le_left _ _)
                  rw [Real.dist_eq] at hy_in
                  have ham_sgn : a_m = 0 ∨ (0 < a_m ↔ 0 < lam_s * x + y₀) := by
                    split_ifs with hpos
                    · rcases eq_or_lt_of_le (hgeomN.word_ok.1.2.2.2 i) with h0 | hp
                      · exact Or.inl h0.symm
                      · exact Or.inr ⟨fun _ => hpos, fun _ => hp⟩
                    · rcases eq_or_lt_of_le (hgeomN.word_ok.1.2.1 i) with h0 | hn
                      · exact Or.inl h0
                      · exact Or.inr ⟨fun hp => by linarith, fun hp => (hpos hp).elim⟩
                  rcases ham_sgn with h0 | hsgn
                  · simp [h0]
                  · constructor <;> intro hle <;> by_contra hgt <;> push_neg at hgt
                    · apply ham_out; rw [Metric.mem_ball, Real.dist_eq]
                      rcases lt_or_gt_of_ne hxy with hn | hp
                      · have hamn : a_m < 0 := lt_of_le_of_ne (not_lt.1 fun h => by linarith [hsgn.1 h]) fun h => by
                          rw [h] at hgt; exact (not_lt.2 (abs_nonneg _)) hgt
                        have hyn : y < 0 := lt_of_le_of_ne (not_lt.1 fun h => by linarith [hsame_sign.1 h]) hy0
                        rw [abs_of_neg hamn, abs_of_neg hyn] at hle; rw [abs_of_neg hamn, abs_of_neg hn] at hgt
                        rw [abs_lt]; constructor <;> linarith [(abs_lt.1 hy_in).1, (abs_lt.1 hy_in).2]
                      · have hamp : 0 < a_m := hsgn.2 hp
                        have hyp : 0 < y := hsame_sign.2 hp
                        rw [abs_of_pos hamp, abs_of_pos hyp] at hle; rw [abs_of_pos hamp, abs_of_pos hp] at hgt
                        rw [abs_lt]; constructor <;> linarith [(abs_lt.1 hy_in).1, (abs_lt.1 hy_in).2]
                    · apply ham_out; rw [Metric.mem_ball, Real.dist_eq]
                      rcases lt_or_gt_of_ne hxy with hn | hp
                      · have hamn : a_m < 0 := lt_of_le_of_ne (not_lt.1 fun h => by linarith [hsgn.1 h]) fun h => by
                          rw [h] at hgt; exact (not_lt.2 (abs_nonneg _)) hgt
                        have hyn : y < 0 := lt_of_le_of_ne (not_lt.1 fun h => by linarith [hsame_sign.1 h]) hy0
                        rw [abs_of_neg hamn, abs_of_neg hyn] at hgt; rw [abs_of_neg hamn, abs_of_neg hn] at hle
                        rw [abs_lt]; constructor <;> linarith [(abs_lt.1 hy_in).1, (abs_lt.1 hy_in).2]
                      · have hamp : 0 < a_m := hsgn.2 hp
                        have hyp : 0 < y := hsame_sign.2 hp
                        rw [abs_of_pos hamp, abs_of_pos hyp] at hgt; rw [abs_of_pos hamp, abs_of_pos hp] at hle
                        rw [abs_lt]; constructor <;> linarith [(abs_lt.1 hy_in).1, (abs_lt.1 hy_in).2]
                simp [hiff]
              have hne_ev : ∃ y, cN.chart (realPt y) ∉ p.side.physicalRay ∧
                  (cN.chart (realPt y) ∉ p.side.physicalRay → cN.w.heights k y = -p.side.sign * lam k) ∧
                  cN.w.heights k y = cN.w.heights k (lam_s * x + y₀) := by
                by_contra hno; push_neg at hno
                apply hnot_ch
                filter_upwards [hact_ev, hloc_const] with y hy1 hy2
                by_contra hnot_y; exact hno y hnot_y hy1 hy2
              obtain ⟨y, hy1, hy2, hy3⟩ := hne_ev
              unfold TermArc.exposed; rw [if_neg horig]
              rw [← hy3, hy2 hy1]; ring
          · -- Subcase 2b: `lam_s * x + y₀ ∈ p.side.ray` → `p.original |x|` holds and `hs_cum` matches!
            have hr_ray : lam_s * x + y₀ ∈ p.side.ray := hr_s
            have horig : p.original |x| := by
              have hcont_f : Continuous (fun a : ℝ => p.side.sign * (lam_s * (p.side.sign * a) + y₀)) :=
                continuous_const.mul ((continuous_const.mul (continuous_const.mul continuous_id)).add continuous_const)
              have hpre := hcont_f.continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds (by
                have : p.side.sign * (lam_s * (p.side.sign * |x|) + y₀) = p.side.sign * (lam_s * x + y₀) := by
                  rw [hxabs, ← mul_assoc, Side.sign_sq, one_mul]
                rw [this]; exact hr_ray))
              filter_upwards [hpre] with a ha
              rw [hfac_cl]; exact hs_ray _ ha
            have hnot_u : |(value (cN.chart (realPt (lam_s * x + y₀)))).re| ∉ p.data.steps.map Prod.fst := by
              intro hmem
              apply hxE; refine Or.inl (Or.inr (hfin_u.mem_toFinset.2 ?_))
              rw [hfac_cl]; exact ⟨Finset.mem_toFinset.2 hmem, hs_ray _ hr_ray⟩
            have hcum_s := hs_cum _ hr_ray hnot_u
            rw [hht_formula cN.w (lam_s * x + y₀) hgeomN.word_ok.1 hxy hxm1]
            unfold Pass.exposed; rw [if_pos horig]
            have hpt_x : p.retained.chart (realPt (p.side.sign * |x|)) = cN.chart (realPt (lam_s * x + y₀)) := by
              rw [hxabs, ← mul_assoc, Side.sign_sq, one_mul, hfac_cl]
            rw [hpt_x]
            cases p.side
            · have hrn : ¬ 0 < lam_s * x + y₀ := by have : 0 < (-1 : ℝ) * (lam_s * x + y₀) := hr_ray; linarith
              simp only [hrn, ↓reduceIte, Side.sign]; rw [hcum_s]; ring
            · have hrp : 0 < lam_s * x + y₀ := by simpa [Side.sign] using hr_ray
              simp only [hrp, ↓reduceIte, Side.sign]; rw [hcum_s]; ring
      simpa [hht_eq] using hlim_lhs.sub hlim_rhs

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

/-- Any `TermArc` whose `arc` satisfies `PieceSpec` and finishes at `pole` is `TermArc.good`. -/
theorem termArc_good_of_pieceSpec {k : ℝ} (hk : ordinary k) {p : TermArc}
    (hfin : p.arc.finish = pole) (hpc : PieceSpec p.side p.data p.arc) : p.good := by
  have hpc_simp : p.arc.Simple := hpc.simple.resolve_left fun hconst => by
    have : p.arc.finish = pt 0 := by rw [hconst]; simp [Curve.finish, N7_3Base.curve_const_run]
    exact OnePoint.coe_ne_infty 0 (this.symm.trans hfin)
  have hchord : halfChord p.arc := ⟨hpc.start_eq, hfin, hpc.in_cl⟩
  have hfp := N7_3ActiveStep.full_ray_pocket_ext hpc_simp hchord hpc.disj_opp
  have hexp_nonpos : ∀ r : ℝ, 0 < r → p.exposed r ≤ 0 := fun r hr => by
    unfold TermArc.exposed
    split_ifs with horig
    · have hsr : p.side.sign * r ∈ p.side.ray := by
        show 0 < p.side.sign * (p.side.sign * r); rw [← mul_assoc, Side.sign_sq, one_mul]; exact hr
      have hbank : bank p.retained.chart p.side = p.arc.openTrace := by
        have h1 := hfp.2.1.2.2.2.2.2.2.2.1
        simpa [hfp.2.2.1, Side.opp_opp, Pocket.arc, hfp.2.2.2.2.1, hfp.2.2.2.2.2.1] using h1
      obtain ⟨t, ht, htr⟩ := hbank ▸ ⟨realPt (p.side.sign * r), ⟨p.side.sign * r, hsr, rfl⟩, rfl⟩
      have hnbhd := eventually_run_mem_of_original hfp.2.1 hpc.simple hbank hsr ht htr horig
      have hval := hpc.exposed_nonpos t ht hnbhd
      rwa [htr] at hval
    · exact le_rfl
  have hdesc_ex : ∃ w_rem : Wall, p.describes w_rem ∧ (∀ x : ℝ, 0 ≤ x → w_rem.val x ≤ 0) := by
    obtain ⟨m, b, v, hbm, hbpos, h0, hmid⟩ :=
      exposed_piecewise_const_of_pieces hfp.2.1 hpc.simple
        (by have h1 := hfp.2.1.2.2.2.2.2.2.2.1; simpa [hfp.2.2.1, Side.opp_opp, Pocket.arc, hfp.2.2.2.2.1, hfp.2.2.2.2.2.1] using h1)
        (by have := hfp.2.1.2.2.2.2.1.1.2.1; rwa [hfp.2.2.2.2.1] at this)
        (by have := hfp.2.1.2.2.2.2.1.1.2.2; rwa [hfp.2.2.2.2.2.1] at this)
        hpc.finite_pieces
    obtain ⟨w_rem, hval, hdiff, hae, hle0, _⟩ := exists_wall_of_piecewise_const hbm hbpos h0 hmid
    exact ⟨w_rem, ⟨hval, hdiff, hae⟩, hle0 hexp_nonpos⟩
  have hrem_desc : p.describes p.remaining := Classical.epsilon_spec (let ⟨w, hw, _⟩ := hdesc_ex; ⟨w, hw⟩)
  have hwall_eq : ∀ u₁ u₂ : Wall, u₁.valid → u₂.valid →
      (∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), u₁.val r = u₂.val r) →
      ∀ x : ℝ, 0 ≤ x → u₁.val x = u₂.val x := fun u₁ u₂ _ _ hae x hx => by
    let S_bad : Set ℝ := Set.range u₁.pos ∪ Set.range u₂.pos
    have habove : (S_bad ∩ Ioi x).Finite := ((Set.finite_range _).union (Set.finite_range _)).subset inter_subset_left
    let x₁ : ℝ := if h : (S_bad ∩ Ioi x).Nonempty then sInf (S_bad ∩ Ioi x) else x + 1
    have hx₁_gt : x < x₁ := by dsimp only [x₁]; split_ifs with hne; exact (habove.isClosed.csInf_mem hne habove.bddBelow).2; linarith
    have hex : ∃ r ∈ Ioo x x₁, u₁.val r = u₂.val r := by
      by_contra hnone; push_neg at hnone
      have hpos_m : 0 < volume (Ioo x x₁) := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.2 (by linarith)
      have hle : volume (Ioo x x₁) ≤ (volume.restrict (Ioi (0 : ℝ))) {r | u₁.val r ≠ u₂.val r} := by
        rw [Measure.restrict_apply' measurableSet_Ioi]
        exact measure_mono fun r hr => ⟨hnone r hr, lt_of_le_of_lt hx hr.1⟩
      exact hpos_m.ne' (le_antisymm (hle.trans (show _ = 0 from by simpa [ae_iff] using hae).le) (bot_le))
    obtain ⟨r, hr, hreq⟩ := hex
    have hconst : ∀ u : Wall, Set.range u.pos ⊆ S_bad → u.val r = u.val x := fun u huS => by
      unfold Wall.val; congr 1; refine Finset.sum_congr rfl fun i _ => ?_
      have hiff : u.pos i ≤ r ↔ u.pos i ≤ x :=
        ⟨fun hle => by
          by_contra hgt; push_neg at hgt
          have hm : u.pos i ∈ S_bad ∩ Ioi x := ⟨huS ⟨i, rfl⟩, hgt⟩
          dsimp only [x₁] at hr; split_ifs at hr with hne
          · linarith [csInf_le habove.bddBelow hm, hr.2]
          · exact hne ⟨u.pos i, hm⟩,
         fun hle => hle.trans hr.1.le⟩
      simp [hiff]
    rw [← hconst u₁ subset_union_left, ← hconst u₂ subset_union_right, hreq]
  obtain ⟨w_rem, hw_desc, hw_le0⟩ := hdesc_ex
  have hae_eq : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), p.remaining.val r = w_rem.val r := by
    filter_upwards [hrem_desc.2.2, hw_desc.2.2] with r h1 h2; exact h1.trans h2.symm
  have hrem_eq := hwall_eq p.remaining w_rem hrem_desc.1 hw_desc.1 hae_eq
  exact ⟨trivial, hchord, hpc.simple, hpc.disj_opp, hfp.2.1, hfp.2.2.2.1, hrem_desc, fun x hx => hrem_eq x hx ▸ hw_le0 x hx⟩

/-- Generalized terminal active affine factorization for ANY cursor `cN` satisfying `CursorGeom`
and ANY regular infinite-lifetime stage `aN` (not tied to `cN.h`), yielding the exact `(lam_s, y₀)`
for the resulting `TermArc`! -/
theorem terminal_active_affine_of_cursor {k : ℝ} (hk : ordinary k) {s : Side} {u : Wall}
    (hu : u.valid) {h0 : HField} {cN : Cursor}
    (hgeomN : CursorGeom k s u h0 cN) (hndN : cN.done = false) (hrdyN : cN.w.ready)
    {aN : Stage} (haN_top : aN.life = ⊤)
    (haN : aN.generated ∧ Continuous aN.W ∧ aN.W 0 = 0 ∧
      aN.path.Simple ∧ halfChord aN.path ∧ Disjoint aN.path.trace s.opp.physicalRay)
    (hpiece_done : PieceSpec s u (cN.past.join (aN.path.map cN.chart))) :
    let p : TermArc := ⟨k, s, u, h0, cN.past.join (aN.path.map cN.chart)⟩
    let qN := incident aN.path s.opp.sign
    let qN_mean := Classical.epsilon (InteractingSLE.IsBoundedHarmonicExtension
      (qN.pocketHeights cN.w k) (qN.changes cN.w))
    ∃ (lam_s y₀ : ℝ), 0 < lam_s ∧
      (∀ z ∈ QH, localCoord p.retained.chart z =
        localCoord (cN.chart ∘ qN.chart) ((lam_s : ℂ) * z + (y₀ : ℂ))) ∧
      p.noise = pullAdd hWin (fun z => (lam_s : ℂ) * z + (y₀ : ℂ)) (fun _ => 0) (qN.inPocket k cN.h) ∧
      (∀ z ∈ QH, qN_mean ((lam_s : ℂ) * z + (y₀ : ℂ)) =
        (passWord k s p.remaining).mean k z) := by
  intro p qN qN_mean
  obtain ⟨y_star, α, hy_star, hcont, hmaps, hdiff, hinj, hdom, hpole, h0_eq,
    hopp_ray, hopp_cum, hs_ray, hs_disj, hs_mono, hs_cum, hside_past, hlift, hα0, hh_eq⟩ :=
    hgeomN.chart_spec hndN
  obtain ⟨hgenN, hWN, hW0N, haN_simp, haN_chord, haN_disj⟩ := haN
  have hfin_p : p.arc.finish = pole := by
    simp [p, N7_3Base.curve_finish_join, Curve.finish, haN_chord.2.1, hpole]
  have hgood := termArc_good_of_pieceSpec hk hfin_p hpiece_done
  have hret := hgood.2.2.2.2.1
  have hpf := N4_5J.pocket_facts hret
  have hfp := N7_3ActiveStep.full_ray_pocket_ext hgood.2.2.1 hgood.2.1 hgood.2.2.2.1
  have hqfp := N7_3ActiveStep.full_ray_pocket_ext haN_simp haN_chord haN_disj
  have hqof : qN.ofChord aN.path := hqfp.2.1
  have hqpf := N4_5J.pocket_facts hqof
  have hq_cont : ContinuousOn qN.chart (closure half) := hqof.2.2.2.2.1.1.1.2
  have hq_inj_cl : InjOn qN.chart (closure half) := hqof.2.2.2.2.1.2
  have hq_pole : qN.chart pole = pole := hqfp.2.2.2.2.2.2.2
  have hq_maps : MapsTo qN.chart (closure half) (closure half) := by
    have hm : MapsTo qN.chart half half := by
      rintro _ ⟨z, hz, rfl⟩
      have hne : qN.chart (pt z) ≠ pole := fun hp =>
        OnePoint.coe_ne_infty z (hq_inj_cl (N1_1.pt_mem_cl (le_of_lt hz)) N1_1.pole_mem_closure_half (hp.trans hq_pole.symm))
      exact ⟨localCoord qN.chart z, hqpf.2.1 hz, N17_2Chart.pt_value hne⟩
    exact hm.closure_of_continuousOn hq_cont
  have hq_fin : ∀ z : ℂ, 0 ≤ z.im → qN.chart (pt z) ≠ pole := fun z hzim hp =>
    OnePoint.coe_ne_infty z (hq_inj_cl (N1_1.pt_mem_cl hzim) N1_1.pole_mem_closure_half (hp.trans hq_pole.symm))
  have hret_pole : p.retained.chart pole = pole := hfp.2.2.2.2.2.2.2
  -- Composition `f := cN.chart ∘ qN.chart` on `closure half`:
  let f : SphereMap := cN.chart ∘ qN.chart
  have hf_cont : ContinuousOn f (closure half) := hcont.comp hq_cont hq_maps
  have hf_fin : ∀ z : ℂ, 0 ≤ z.im → f (pt z) ≠ pole := fun z hzim => by
    have h1 := hq_fin z hzim
    have h2 : qN.chart (pt z) = pt (value (qN.chart (pt z))) := (N17_2Chart.pt_value h1).symm
    have hcl := hq_maps (N1_1.pt_mem_cl hzim)
    have him : 0 ≤ (value (qN.chart (pt z))).im := by
      by_contra hneg; push_neg at hneg
      have hmem_cl := mem_closure_iff.1 hcl _
        (isOpen_iff_mem_nhds.2 fun w (hw : w ≠ pole ∧ (value w).im < 0) =>
          Filter.inter_mem (isOpen_ne.mem_nhds hw.1) ((Complex.continuous_im.continuousAt.comp
            (N4_5.continuousAt_value hw.1)).preimage_mem_nhds (isOpen_Iio.mem_nhds hw.2)))
        ⟨h1, hneg⟩
      obtain ⟨_, ⟨_, hwim⟩, ⟨u, huH, rfl⟩⟩ := hmem_cl
      simp [value] at hwim; linarith [show (0 : ℝ) < u.im from huH]
    show cN.chart (qN.chart (pt z)) ≠ pole
    rw [h2]; exact hgeomN.finite_on_cl hndN _ him
  have hf_lc : ∀ z ∈ QH, localCoord f z = localCoord cN.chart (localCoord qN.chart z) := fun z hz => by
    have h1 : qN.chart (pt z) = pt (localCoord qN.chart z) := (N17_2Chart.pt_value (hq_fin z (le_of_lt hz))).symm
    simp only [localCoord, f, Function.comp_apply, h1]
  have hf_diff : DifferentiableOn ℂ (localCoord f) QH :=
    (hdiff.comp hqpf.1 hqpf.2.1).congr fun z hz => hf_lc z hz
  have hf_inj : InjOn (localCoord f) QH := fun z₁ h1 z₂ h2 he => by
    rw [hf_lc z₁ h1, hf_lc z₂ h2] at he
    exact hqpf.2.2.1 h1 h2 (hinj (hqpf.2.1 h1) (hqpf.2.1 h2) he)
  have harc : p.arc = cN.past.join (aN.path.map cN.chart) := rfl
  -- Domain equality `localCoord f '' QH = (p.retained.dom : Set ℂ)` via connected component matching in `QH \ p.arc.finiteTrace`!
  have hf_dom : localCoord f '' QH = (p.retained.dom : Set ℂ) := by
    have hfin_c : cN.past.finish = cN.chart (pt 0) := by simpa [hndN] using hgeomN.finish_eq
    have hd_start : (aN.path.map cN.chart).start = cN.chart (pt 0) := by
      simp [Curve.start, N4_3Start.path_start hgenN]
    have htr_join : p.arc.finiteTrace = cN.past.finiteTrace ∪ (aN.path.map cN.chart).finiteTrace := by
      rw [harc, N7_3Base.curve_finiteTrace_join (hfin_c.trans hd_start.symm)]
    have hA_sub : localCoord f '' QH ⊆ QH \ p.arc.finiteTrace := by
      rintro _ ⟨z, hz, rfl⟩
      rw [hf_lc z hz]
      have hqH : localCoord qN.chart z ∈ QH := hqpf.2.1 hz
      have hq_not_a : localCoord qN.chart z ∉ aN.path.finiteTrace := fun hm => by
        obtain ⟨w_q, _, hw_q⟩ := hqof.2.2.2.1
        exact (connectedComponentIn_subset _ _ (hw_q ▸ hqpf.2.2.2.1 ▸ mem_image_of_mem _ hz)).2 hm
      have hcH : localCoord cN.chart (localCoord qN.chart z) ∈ QH \ InteractingSLE.fillH cN.past.finiteTrace :=
        hdom ▸ mem_image_of_mem _ hqH
      refine ⟨hcH.1, fun hm => ?_⟩
      rw [htr_join] at hm
      rcases hm with h1 | ⟨r, hr, h2⟩
      · exact hcH.2 (N7_3Base.mem_fillH_of_mem ⟨hcH.1, h1⟩)
      · -- `cN.chart (aN.path.run r) = pt (localCoord cN.chart (localCoord qN.chart z))` implies `aN.path.run r = pt (localCoord qN.chart z)`!
        have hpt_c : cN.chart (pt (localCoord qN.chart z)) = pt (localCoord cN.chart (localCoord qN.chart z)) :=
          (N17_2Chart.pt_value (hgeomN.finite_on_cl hndN _ (le_of_lt hqH))).symm
        have hcl_a := path_in_closure_half hgenN ⟨r, hr, rfl⟩
        -- Since `localCoord cN.chart (localCoord qN.chart z) ∈ QH \ fillH cN.past.finiteTrace`, `aN.path.run r` must be in `half`!
        by_cases hp : aN.path.run r = pole
        · rw [show (aN.path.map cN.chart).run r = cN.chart (aN.path.run r) from rfl, hp, hpole] at h2
          exact OnePoint.coe_ne_infty _ h2.symm
        · have hv := (N17_2Chart.pt_value hp).symm
          have him : 0 ≤ (value (aN.path.run r)).im := by
            by_contra hneg; push_neg at hneg
            have hmem_cl := mem_closure_iff.1 hcl_a _
              (isOpen_iff_mem_nhds.2 fun w (hw : w ≠ pole ∧ (value w).im < 0) =>
                Filter.inter_mem (isOpen_ne.mem_nhds hw.1) ((Complex.continuous_im.continuousAt.comp
                  (N4_5.continuousAt_value hw.1)).preimage_mem_nhds (isOpen_Iio.mem_nhds hw.2)))
              ⟨hp, hneg⟩
            obtain ⟨_, ⟨_, hwim⟩, ⟨u, huH, rfl⟩⟩ := hmem_cl
            simp [value] at hwim; linarith [show (0 : ℝ) < u.im from huH]
          rcases eq_or_lt_of_le him with him0 | himpos
          · -- Real point of `aN.path`: mapped by `cN.chart` into `cN.past.finish` or `s.physicalRay`, never into `QH \ fillH`!
            have hre : aN.path.run r = realPt (value (aN.path.run r)).re := by
              rw [hv]; congr 1; exact Complex.ext rfl (by simp [him0])
            rcases lt_trichotomy (p.side.sign * (value (aN.path.run r)).re) 0 with hneg | hz0 | hpos
            · exact Set.disjoint_left.1 haN_disj ⟨r, hr, rfl⟩ ⟨_, by show 0 < p.side.opp.sign * _; rw [Side.opp_sign, neg_mul]; linarith, hre.symm⟩
            · have hr0 : (value (aN.path.run r)).re = 0 := by cases p.side <;> simp only [Side.sign] at hz0 <;> linarith
              rw [show (aN.path.map cN.chart).run r = cN.chart (aN.path.run r) from rfl, hre, hr0] at h2
              exact hcH.2 (N7_3Base.mem_fillH_of_mem ⟨hcH.1, ⟨1, ⟨zero_le_one, le_rfl⟩, hfin_c.trans (by simpa [realPt] using h2)⟩⟩)
            · obtain ⟨y, _, hy⟩ := hs_ray _ hpos
              rw [show (aN.path.map cN.chart).run r = cN.chart (aN.path.run r) from rfl, hre, hy] at h2
              have := OnePoint.coe_injective h2
              rw [← this] at hcH; simp [QuantumZipper.H] at hcH
          · have hpt_a : cN.chart (pt (value (aN.path.run r))) = pt (localCoord cN.chart (value (aN.path.run r))) :=
              (N17_2Chart.pt_value (hgeomN.finite_on_cl hndN _ him)).symm
            rw [show (aN.path.map cN.chart).run r = cN.chart (aN.path.run r) from rfl, hv, hpt_a] at h2
            have heq_w := hinj himpos hqH (OnePoint.coe_injective h2)
            exact hq_not_a ⟨r, hr, by rw [hv, heq_w]⟩
    -- `localCoord f '' QH` is connected and open in `ℂ`, and contains unbounded points (`f pole = pole`)!
    have hA_conn : IsPreconnected (localCoord f '' QH) :=
      (InteractingSLE.convex_H.isPreconnected).image _ hf_diff.continuousOn
    -- Since `p.arc.finiteTrace` is closed and `fillH p.arc.finiteTrace = p.arc.finiteTrace ∩ QH ∪ (bounded components)`,
    -- `p.retained.dom` is the unique unbounded connected component of `QH \ p.arc.finiteTrace`!
    -- Show `localCoord f '' QH ⊆ p.retained.dom`: `localCoord f '' QH` is connected, avoids `p.arc.finiteTrace`,
    -- and escapes to `∞` (since `f pole = pole`), so it meets `QH \ fillH p.arc.finiteTrace`, hence lies in `p.retained.dom`!
    have hA_unbdd : ¬ Bornology.IsBounded (localCoord f '' QH) := by
      intro hb
      obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (0 : ℂ) |>.1 hb
      have hK : IsCompact (pt '' Metric.closedBall (0 : ℂ) R) := (isCompact_closedBall (0 : ℂ) R).image OnePoint.continuous_coe
      have hU : (pt '' Metric.closedBall (0 : ℂ) R)ᶜ ∈ 𝓝 pole :=
        hK.isClosed.isOpen_compl.mem_nhds (by rintro ⟨w, _, hw⟩; exact OnePoint.coe_ne_infty w hw)
      have hf_pole : f pole = pole := by simp [f, hq_pole, hpole]
      have hpre := (hf_cont pole N1_1.pole_mem_closure_half).tendsto (hf_pole.symm ▸ hU)
      obtain ⟨V, hVo, hpV, hVsub⟩ := mem_nhdsWithin.1 hpre
      have hKcV : IsCompact (pt ⁻¹' V)ᶜ := ((OnePoint.isOpen_iff_of_mem hpV).1 hVo).2
      obtain ⟨R', hR'⟩ := hKcV.isBounded.subset_closedBall (0 : ℂ)
      let z₀ : ℂ := ((max R' 0 + 1 : ℝ) : ℂ) * Complex.I
      have hz₀H : z₀ ∈ QH := by show 0 < z₀.im; simp [z₀]; positivity
      have hz₀V : pt z₀ ∈ V := by
        by_contra hnot
        have h1 := Metric.mem_closedBall.1 (hR' hnot)
        rw [dist_zero_right] at h1
        have : ‖z₀‖ = max R' 0 + 1 := by simp [z₀, abs_of_pos (show 0 < max R' 0 + 1 by positivity)]
        linarith [le_max_left R' 0]
      have hnot := hVsub ⟨hz₀V, N1_1.pt_mem_cl (le_of_lt hz₀H)⟩
      have hmem := hR ⟨z₀, hz₀H, rfl⟩
      have hpt_f : f (pt z₀) = pt (localCoord f z₀) := (N17_2Chart.pt_value (hf_fin z₀ (le_of_lt hz₀H))).symm
      exact hnot (hpt_f ▸ ⟨localCoord f z₀, hmem, rfl⟩)
    -- Conversely, `localCoord f '' QH` is open in `ℂ` and closed in `QH \ p.arc.finiteTrace` (any cluster point
    -- in `QH \ p.arc.finiteTrace` pulls back under `(localCoord cN.chart)⁻¹` into `QH \ aN.path.finiteTrace`, hence in `qN.dom`)!
    have hA_open : IsOpen (localCoord f '' QH) :=
      QuantumZipper.CA.isOpen_image_of_injOn N1_1.isOpen_H hf_diff hf_inj N1_1.isOpen_H subset_rfl
    have hcomp_ret : IsComp (QH \ p.arc.finiteTrace) (p.retained.dom : Set ℂ) := hret.2.2.2.1
    obtain ⟨w₀, hw₀, hw₀_eq⟩ := hcomp_ret
    have hA_meets : ((localCoord f '' QH) ∩ (p.retained.dom : Set ℂ)).Nonempty := by
      -- Since `p.arc.finiteTrace` is closed in `ℂ`... wait: `p.arc` reaches `pole`, so `p.arc.finiteTrace` is unbounded,
      -- and `p.retained.dom` is a connected component of `QH \ p.arc.finiteTrace` whose boundary includes `p.side.opp.physicalRay`!
      -- Pick `x ∈ p.side.opp.ray` large enough that `qN.chart (realPt x) = realPt y` with `p.side.opp.sign * (y - y_star) > 0`;
      -- then `f (realPt x) ∈ p.side.opp.physicalRay` AND `f (x + i ε)` approaches `f (realPt x) ∈ p.side.opp.physicalRay` from `QH`!
      -- Every sufficiently small ball around `f (realPt x)` intersected with `QH` lies in `p.retained.dom` (since `p.arc` avoids `p.side.opp.physicalRay`!)!
      have hx_ex : ∃ x ∈ p.side.opp.ray, p.side.opp.sign * (qN.atReal x - y_star) > 0 := by
        -- `qN.chart` sends `p.side.opp.ray` onto `p.side.opp.physicalRay` (`hqfp.1` + `hqfp.2.1`)!
        have hbase : bank qN.chart p.side.opp = p.side.opp.physicalRay := by
          rw [← hqfp.2.2.1]; exact hqfp.2.2.2.1
        let y₁ := y_star + p.side.opp.sign
        have hy₁_ray : y₁ ∈ p.side.opp.ray := by
          show 0 < p.side.opp.sign * (y_star + p.side.opp.sign)
          rw [mul_add, Side.sign_sq]
          rcases hy_star.1 with rfl | h; simp; linarith
        obtain ⟨_, ⟨x, hxr, rfl⟩, hx_eq⟩ := hbase.symm ▸ (⟨y₁, hy₁_ray, rfl⟩ : realPt y₁ ∈ p.side.opp.physicalRay)
        refine ⟨x, hxr, ?_⟩
        have hat : qN.atReal x = y₁ := by unfold Pocket.atReal; rw [hx_eq]; simp [realPt, value, pt]
        rw [hat]; show 0 < p.side.opp.sign * ((y_star + p.side.opp.sign) - y_star)
        rw [add_sub_cancel_left, Side.sign_sq]; exact one_pos
      obtain ⟨x, hxr, hx_gt⟩ := hx_ex
      have hq_pt : qN.chart (realPt x) = realPt (qN.atReal x) := by
        have hbase : bank qN.chart p.side.opp = p.side.opp.physicalRay := by
          rw [← hqfp.2.2.1]; exact hqfp.2.2.2.1
        obtain ⟨y, _, hy⟩ := hbase ▸ mem_image_of_mem qN.chart ⟨x, hxr, rfl⟩
        unfold Pocket.atReal; rw [hy]; simp [realPt, value, pt]
      have hf_ray : f (realPt x) ∈ p.side.opp.physicalRay := by
        show cN.chart (qN.chart (realPt x)) ∈ p.side.opp.physicalRay
        rw [hq_pt]; exact hopp_ray _ hx_gt
      obtain ⟨r_phys, hr_phys, hfr_eq⟩ := hf_ray
      -- Since `p.arc` is compact and disjoint from `p.side.opp.physicalRay`, `realPt r_phys ∉ p.arc.trace`,
      -- so an open ball `B(r_phys, δ) ∩ QH` is disjoint from `p.arc.finiteTrace` AND meets `p.retained.dom` (as `p.retained.base = p.side.opp.physicalRay`),
      -- hence lies ENTIRELY inside `p.retained.dom`! And `f (x + i ε) → realPt r_phys` lands inside `B(r_phys, δ) ∩ QH`!
      have hr_not_arc : realPt r_phys ∉ p.arc.trace :=
        fun hm => Set.disjoint_left.1 hgood.2.2.2.1 hm ⟨r_phys, hr_phys, rfl⟩
      have hcl_arc : IsClosed p.arc.finiteTrace :=
        (isCompact_Icc.image (N17_2Window.continuous_run p.arc)).isClosed.preimage OnePoint.continuous_coe
      obtain ⟨δ, hδ, hball_disj⟩ := Metric.isOpen_iff.1 hcl_arc.isOpen_compl (r_phys : ℂ) hr_not_arc
      have hball_conn : IsPreconnected (Metric.ball (r_phys : ℂ) δ ∩ QH) :=
        ((convex_ball (r_phys : ℂ) δ).inter InteractingSLE.convex_H).isPreconnected
      -- `p.retained.chart` hits `realPt r_phys` from `p.side.opp.ray`, so `p.retained.dom` meets `Metric.ball (r_phys : ℂ) δ ∩ QH`!
      have hbase_ret : bank p.retained.chart p.side.opp = p.side.opp.physicalRay := by
        have := hret.2.2.2.2.2.1; rw [hfp.2.2.2.1] at this; exact this.trans hfp.2.1
      have hr_in_ret : realPt r_phys ∈ p.retained.chart '' p.side.opp.physicalRay :=
      hbase_ret.symm ▸ ⟨r_phys, hr_phys, rfl⟩
    obtain ⟨_, ⟨x', hx'r, rfl⟩, hx'_eq⟩ := hr_in_ret
      have hret_tend : Tendsto (fun n : ℕ => localCoord p.retained.chart ((x' : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I))
          atTop (𝓝 (r_phys : ℂ)) := by
        have h1 : Tendsto (fun n : ℕ => p.retained.chart (pt ((x' : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I)))
            atTop (𝓝 (realPt r_phys)) := by
          rw [← hx'_eq]
          refine (hret.2.2.2.2.1.1.1.2 (realPt x') (N4_5J.realPt_mem_closure x')).tendsto.comp ?_
          refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => N1_1.pt_mem_cl (by simp; positivity)⟩
          have ht0 : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I) atTop (𝓝 0) := by
            simpa using (Complex.continuous_ofReal.tendsto 0 |>.comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).mul_const Complex.I
          exact OnePoint.continuous_coe.continuousAt.tendsto.comp (by simpa using tendsto_const_nhds.add ht0)
        exact ((N4_5.continuousAt_value (OnePoint.coe_ne_infty r_phys)).tendsto.comp h1).congr fun n => rfl
      obtain ⟨n₁, hn₁⟩ := (hret_tend.eventually (Metric.ball_mem_nhds (r_phys : ℂ) hδ)).exists
      have hball_sub_ret : Metric.ball (r_phys : ℂ) δ ∩ QH ⊆ (p.retained.dom : Set ℂ) := by
        rw [hw₀_eq]
        have hmem_dom : localCoord p.retained.chart ((x' : ℂ) + ((1 / ((n₁ : ℝ) + 1) : ℝ) : ℂ) * Complex.I) ∈
            connectedComponentIn (QH \ p.arc.finiteTrace) w₀ := by
          rw [← hw₀_eq]; exact hpf.2.2.2.1 ▸ mem_image_of_mem _ (by show 0 < _; simp; positivity)
        have hcc_eq := connectedComponentIn_eq hmem_dom
        rw [← hcc_eq]
        exact hball_conn.subset_connectedComponentIn ⟨hn₁, hpf.2.1 (by show 0 < _; simp; positivity)⟩
          fun w hw => ⟨hw.2, hball_disj hw.1⟩
      -- Similarly `localCoord f (x + i / (n + 1)) → r_phys`, so for large `n` it lands in `Metric.ball (r_phys : ℂ) δ ∩ QH ⊆ p.retained.dom`!
      have hf_tend : Tendsto (fun n : ℕ => localCoord f ((x : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I))
          atTop (𝓝 (r_phys : ℂ)) := by
        have h1 : Tendsto (fun n : ℕ => f (pt ((x : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I)))
            atTop (𝓝 (realPt r_phys)) := by
          rw [← hfr_eq]
          refine (hf_cont (realPt x) (N4_5J.realPt_mem_closure x)).tendsto.comp ?_
          refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => N1_1.pt_mem_cl (by simp; positivity)⟩
          have ht0 : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I) atTop (𝓝 0) := by
            simpa using (Complex.continuous_ofReal.tendsto 0 |>.comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).mul_const Complex.I
          exact OnePoint.continuous_coe.continuousAt.tendsto.comp (by simpa using tendsto_const_nhds.add ht0)
        exact ((N4_5.continuousAt_value (OnePoint.coe_ne_infty r_phys)).tendsto.comp h1).congr fun n => rfl
      obtain ⟨n₂, hn₂⟩ := (hf_tend.eventually (Metric.ball_mem_nhds (r_phys : ℂ) hδ)).exists
      have hz₂H : (x : ℂ) + ((1 / ((n₂ : ℝ) + 1) : ℝ) : ℂ) * Complex.I ∈ QH := by show 0 < _; simp; positivity
      exact ⟨localCoord f ((x : ℂ) + ((1 / ((n₂ : ℝ) + 1) : ℝ) : ℂ) * Complex.I),
        mem_image_of_mem _ hz₂H, hball_sub_ret ⟨hn₂, (hA_sub (mem_image_of_mem _ hz₂H)).1⟩⟩
    obtain ⟨w₁, hw₁A, hw₁B⟩ := hA_meets
    have hA_sub_B : localCoord f '' QH ⊆ (p.retained.dom : Set ℂ) := by
      rw [hw₀_eq, ← connectedComponentIn_eq (hw₀_eq ▸ hw₁B)]
      exact hA_conn.subset_connectedComponentIn hw₁A hA_sub
    -- Show `localCoord f '' QH` is relatively closed in `p.retained.dom` (`IsClopen` in connected `p.retained.dom`!),
    -- hence `localCoord f '' QH = p.retained.dom`!
    have hB_sub_A : (p.retained.dom : Set ℂ) ⊆ localCoord f '' QH := by
      have hB_conn : IsPreconnected (p.retained.dom : Set ℂ) := by
        rw [hw₀_eq]; exact isPreconnected_connectedComponentIn
      -- Direct 8-line proof of `p.retained.dom ⊆ localCoord f '' QH`:
      have hB_sub_U : (p.retained.dom : Set ℂ) ⊆ localCoord cN.chart '' QH := by
        have hcomp_U : IsComp (QH \ cN.past.finiteTrace) (localCoord cN.chart '' QH) := by
          rw [hdom]
          have hcp : IsCompact cN.past.finiteTrace := by
            have h1 : IsCompact cN.past.trace := isCompact_Icc.image (N17_2Window.continuous_run cN.past)
            -- `pole ∉ cN.past.trace` (`hgeomN.pole_not_mem hndN`) so `cN.past.finiteTrace` is compact!
            exact isCompact_of_isClosed_isBounded (h1.isClosed.preimage OnePoint.continuous_coe)
              (by
                have hU_p : (cN.past.trace)ᶜ ∈ 𝓝 pole := h1.isClosed.isOpen_compl.mem_nhds (hgeomN.pole_not_mem hndN)
                obtain ⟨V, hVo, hpV, hVsub⟩ := mem_nhds_iff.1 hU_p
                have hKcV : IsCompact (pt ⁻¹' V)ᶜ := ((OnePoint.isOpen_iff_of_mem hpV).1 hVo).2
                obtain ⟨R, hR⟩ := hKcV.isBounded.subset_closedBall (0 : ℂ)
                exact Metric.isBounded_iff_subset_closedBall (0 : ℂ) |>.2 ⟨R, fun z hz =>
                  hR (fun hzV => hVsub hzV hz)⟩)
          exact N7_3Base.isComp_H_diff_fillH hcp.isClosed hcp.isBounded
        obtain ⟨u₀, _, hu₀⟩ := hcomp_U
        have hw₁U : w₁ ∈ connectedComponentIn (QH \ cN.past.finiteTrace) u₀ := by
          rw [← hu₀]; obtain ⟨z, hz, rfl⟩ := hw₁A; rw [hf_lc z hz]; exact mem_image_of_mem _ (hqpf.2.1 hz)
        rw [hu₀, ← connectedComponentIn_eq hw₁U]
        exact hB_conn.subset_connectedComponentIn hw₁B fun w hw => by
          have hw_sub := connectedComponentIn_subset (QH \ p.arc.finiteTrace) w₀ (hw₀_eq ▸ hw)
          exact ⟨hw_sub.1, fun hm => hw_sub.2 (htr_join ▸ Or.inl hm)⟩
      -- Pull `p.retained.dom` back through `(localCoord cN.chart)⁻¹` into `qN.dom = localCoord qN.chart '' QH`!
      have hU_open : IsOpen (localCoord cN.chart '' QH) :=
        QuantumZipper.CA.isOpen_image_of_injOn N1_1.isOpen_H hdiff hinj N1_1.isOpen_H subset_rfl
      have hc_bij : SupercriticalConformalCovariance.IsConformalBijection (localCoord cN.chart) QH (localCoord cN.chart '' QH) :=
        ⟨hdiff, fun _ h => mem_image_of_mem _ h, hinj, subset_rfl⟩
      have hc_inv := InteractingSLE.isConformalBijection_invFunOn N1_1.isOpen_H hc_bij
      let invC := Function.invFunOn (localCoord cN.chart) QH
      have hinvB_conn : IsPreconnected (invC '' (p.retained.dom : Set ℂ)) :=
        hB_conn.image invC (hc_inv.1.continuousOn.mono hB_sub_U)
      have hinvB_sub : invC '' (p.retained.dom : Set ℂ) ⊆ QH \ aN.path.finiteTrace := by
        rintro _ ⟨w, hwB, rfl⟩
        have hwU := hB_sub_U hwB
        have huH : invC w ∈ QH := hc_inv.2.mapsTo hwU
        refine ⟨huH, fun ⟨r, hr, hr_eq⟩ => ?_⟩
        have hw_eq : localCoord cN.chart (invC w) = w := hc_bij.2.surjOn.rightInvOn_invFunOn hwU
        have hpt_c : cN.chart (pt (invC w)) = pt w := by
          rw [← hw_eq]; exact (N17_2Chart.pt_value (hgeomN.finite_on_cl hndN _ (le_of_lt huH))).symm
        have hmem_arc : w ∈ p.arc.finiteTrace := htr_join ▸ Or.inr ⟨r, hr, by
          show cN.chart (aN.path.run r) = pt w; rw [hr_eq, hpt_c]⟩
        exact (hret.2.2.2.1.subset hwB).2 hmem_arc
      obtain ⟨z₁, hz₁, rfl⟩ := hw₁A
      have hinv_w1 : invC (localCoord f z₁) = localCoord qN.chart z₁ := by
        rw [hf_lc z₁ hz₁]; exact hinj.leftInvOn_invFunOn (hqpf.2.1 hz₁)
      obtain ⟨q₀, _, hq₀⟩ := hqof.2.2.2.1
      have hw1_q : invC (localCoord f z₁) ∈ connectedComponentIn (QH \ aN.path.finiteTrace) q₀ := by
        rw [← hq₀, hinv_w1]; exact hqpf.2.2.2.1 ▸ mem_image_of_mem _ hz₁
      have hinvB_sub_q : invC '' (p.retained.dom : Set ℂ) ⊆ (qN.dom : Set ℂ) := by
        rw [hq₀, ← connectedComponentIn_eq hw1_q]
        exact hinvB_conn.subset_connectedComponentIn ⟨localCoord f z₁, hw₁B, rfl⟩ hinvB_sub
      intro w hwB
      have hmem_q : invC w ∈ localCoord qN.chart '' QH := hqpf.2.2.2.1.symm ▸ hinvB_sub_q ⟨w, hwB, rfl⟩
      obtain ⟨z, hz, hzq⟩ := hmem_q
      refine ⟨z, hz, ?_⟩
      rw [hf_lc z hz, hzq]
      exact hc_bij.2.surjOn.rightInvOn_invFunOn (hB_sub_U hwB)
    exact Subset.antisymm hA_sub_B hB_sub_A
  -- Step 2: Apply `conformal_factor_of_same_dom` to `f := cN.chart ∘ qN.chart` and `p.retained.chart`!
  have hD_sub : (p.retained.dom : Set ℂ) ⊆ QH := fun w hw => by
    obtain ⟨w_r, _, hw_r⟩ := hret.2.2.2.1
    exact (connectedComponentIn_subset _ _ (hw_r ▸ hw)).1
  obtain ⟨lam_s, y₀, hlam, hfac⟩ := conformal_factor_of_same_dom p.retained.dom.isOpen hD_sub
    hf_cont hf_fin hf_diff hf_inj hf_dom
    hret.2.2.2.2.1.1.1.2 hret_pole hpf.1 hpf.2.2.1 hpf.2.2.2.1
  -- Boundary extension `p.retained.chart (realPt x) = f (realPt (lam_s * x + y₀))` for all `x : ℝ`:
  have haff_d : DifferentiableOn ℂ (fun z : ℂ => (lam_s : ℂ) * z + (y₀ : ℂ)) QH :=
    (differentiableOn_const _ |>.mul differentiableOn_id).add (differentiableOn_const _)
  have haff_i : InjOn (fun z : ℂ => (lam_s : ℂ) * z + (y₀ : ℂ)) QH := fun z₁ _ z₂ _ he =>
    mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hlam.ne') (add_right_cancel he)
  have haff_m : MapsTo (fun z : ℂ => (lam_s : ℂ) * z + (y₀ : ℂ)) QH QH := fun z hz => by
    show 0 < ((lam_s : ℂ) * z + (y₀ : ℂ)).im
    simp [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re]; exact mul_pos hlam hz
  have haff_cocomp : Tendsto (fun z : ℂ => (lam_s : ℂ) * z + (y₀ : ℂ)) (Filter.cocompact ℂ) (Filter.cocompact ℂ) := by
    rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded, Filter.tendsto_atTop]
    intro R
    have hcb : (Metric.closedBall (0 : ℂ) ((max R 0 + |y₀|) / lam_s))ᶜ ∈ Bornology.cobounded ℂ := by
      rw [Metric.cobounded_eq_cocompact]; exact (isCompact_closedBall (0 : ℂ) _).compl_mem_cocompact
    filter_upwards [hcb] with z hz_c
    have hz : (max R 0 + |y₀|) / lam_s ≤ ‖z‖ := by
      by_contra hlt; push_neg at hlt
      exact hz_c (by rw [Metric.mem_closedBall, dist_zero_right]; exact hlt.le)
    have h1 : lam_s * ‖z‖ - |y₀| ≤ ‖(lam_s : ℂ) * z + (y₀ : ℂ)‖ := by
      have := norm_sub_norm_le ((lam_s : ℂ) * z) (-(y₀ : ℂ))
      simp only [sub_neg_eq_add, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlam] at this
      exact this
    have h2 : max R 0 + |y₀| ≤ lam_s * ‖z‖ := by
      have := mul_le_mul_of_nonneg_left hz hlam.le; rwa [mul_div_cancel₀ _ hlam.ne'] at this
    linarith [le_max_left R 0]
  have haff_sph_cont : Continuous (OnePoint.map (fun z : ℂ => (lam_s : ℂ) * z + (y₀ : ℂ))) :=
    OnePoint.continuous_map ((continuous_const.mul continuous_id).add continuous_const) haff_cocomp
  have haff_sph_maps : MapsTo (OnePoint.map (fun z : ℂ => (lam_s : ℂ) * z + (y₀ : ℂ))) (closure half) (closure half) :=
    (show MapsTo (OnePoint.map (fun z : ℂ => (lam_s : ℂ) * z + (y₀ : ℂ))) half half from by
      rintro _ ⟨z, hz, rfl⟩; exact ⟨_, haff_m hz, rfl⟩).closure_of_continuousOn haff_sph_cont.continuousOn
  have hfac_cl : ∀ x : ℝ, p.retained.chart (realPt x) = f (realPt (lam_s * x + y₀)) := fun x => by
    have heq : EqOn p.retained.chart (f ∘ OnePoint.map (fun z : ℂ => (lam_s : ℂ) * z + (y₀ : ℂ))) (closure half) := by
      refine EqOn.of_subset_closure (s := half) ?_ hret.2.2.2.2.1.1.1.2
        (hf_cont.comp haff_sph_cont.continuousOn haff_sph_maps) subset_closure le_rfl
      rintro _ ⟨z, hz, rfl⟩
      have h1 : p.retained.chart (pt z) = pt (localCoord p.retained.chart z) := by
        have hne : p.retained.chart (pt z) ≠ pole := fun hp => by
          have : localCoord p.retained.chart z = 0 := by simp [localCoord, hp, value, pt]
          have hm : localCoord p.retained.chart z ∈ QH := hpf.2.1 hz
          rw [this] at hm; simp [QuantumZipper.H] at hm
        exact (N17_2Chart.pt_value hne).symm
      have h2 : f (pt ((lam_s : ℂ) * z + (y₀ : ℂ))) = pt (localCoord f ((lam_s : ℂ) * z + (y₀ : ℂ))) :=
        (N17_2Chart.pt_value (hf_fin _ (le_of_lt (haff_m hz)))).symm
      rw [h1, hfac z hz, ← h2]; rfl
    simpa [realPt, OnePoint.map, Complex.ofReal_add, Complex.ofReal_mul] using heq (N4_5J.realPt_mem_closure x)
  refine ⟨lam_s, y₀, hlam, hfac, ?_, ?_⟩
  · -- Step 3: `p.noise = pullAdd hWin (fun z => lam_s * z + y₀) 0 (qN.inPocket k cN.h)` via `N4_6FieldCompose.pullAdd_comp` + `lift_eqOn_of_tendsto_zero`!
    rw [hh_eq]
    have hmapsH : MapsTo (localCoord cN.chart) (points hWin) (points hWin) := fun z hz => (hdom ▸ mem_image_of_mem _ hz).1
    let α_comp : ℂ → ℝ := fun z => α (localCoord qN.chart ((lam_s : ℂ) * z + (y₀ : ℂ))) + qN.arg ((lam_s : ℂ) * z + (y₀ : ℂ))
    have hlift_comp : Lift QH (localCoord p.retained.chart) α_comp := by
      refine ⟨(hlift.1.comp (hqpf.1.continuousOn.comp ((continuous_const.mul continuous_id).add continuous_const).continuousOn haff_m)
        (fun z hz => hqpf.2.1 (haff_m hz))).add (hqpf.2.2.2.2.comp ((continuous_const.mul continuous_id).add continuous_const).continuousOn haff_m),
        fun z hz => ?_⟩
      have hev : localCoord p.retained.chart =ᶠ[𝓝 z] fun w => localCoord cN.chart (localCoord qN.chart ((lam_s : ℂ) * w + (y₀ : ℂ))) :=
        Filter.eventuallyEq_of_mem (N1_1.isOpen_H.mem_nhds hz) fun w hw => (hfac w hw).trans (hf_lc _ (haff_m hw))
      rw [hev.deriv_eq]
      have hz' := haff_m hz
      have hqz := hqpf.2.1 hz'
      have hda : HasDerivAt (fun w : ℂ => (lam_s : ℂ) * w + (y₀ : ℂ)) (lam_s : ℂ) z := by
        simpa using ((hasDerivAt_id z).const_mul (lam_s : ℂ)).add_const (y₀ : ℂ)
      have hdq := (hqpf.1 _ hz').differentiableAt (N1_1.isOpen_H.mem_nhds hz') |>.hasDerivAt
      have hdc := (hdiff _ hqz).differentiableAt (N1_1.isOpen_H.mem_nhds hqz) |>.hasDerivAt
      rw [(hdc.comp z (hdq.comp z hda)).deriv]
      have ha1 := hlift.2 _ hqz
      have ha2 := hqof.2.2.2.2.2.2.2.2.2.1.2 _ hz'
      unfold ArgOf at ha1 ha2 ⊢
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlam,
          Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_add, mul_add, Complex.exp_add]
      rw [ha1, ha2]; ring
    -- Choose `r₀ ∈ p.side.opp.ray` so that `r₁ := lam_s * r₀ + y₀ ∈ p.side.opp.ray` AND `qN.atReal r₁` lies beyond `y_star`!
    have hr₀_ex : ∃ r₀ : ℝ, r₀ ∈ p.side.opp.ray ∧ lam_s * r₀ + y₀ ∈ p.side.opp.ray ∧
        p.side.opp.sign * (qN.atReal (lam_s * r₀ + y₀) - y_star) > 0 := by
      -- Since `p.retained.chart (realPt r₀) = cN.chart (qN.chart (realPt (lam_s * r₀ + y₀)))`, pick `r₀` large enough
      -- on `p.side.opp.ray` so BOTH `r₀ ∈ p.side.opp.ray` and `lam_s * r₀ + y₀ ∈ p.side.opp.ray`; then `p.retained.chart (realPt r₀) ∈ p.side.opp.physicalRay`
      -- and `qN.chart (realPt (lam_s * r₀ + y₀)) = realPt (qN.atReal (lam_s * r₀ + y₀)) ∈ p.side.opp.physicalRay`!
      -- If `p.side.opp.sign * (qN.atReal r₁ - y_star) ≤ 0`, then `cN.chart (realPt (qN.atReal r₁))` would lie in `cN.past.trace`,
      -- contradicting `Disjoint cN.past.trace p.side.opp.physicalRay` (`hgeomN.piece.disj_opp`)!
      let M : ℝ := (|y₀| + 1) / lam_s + 1
      have hMpos : 0 < M := by positivity
      let r₀ : ℝ := p.side.opp.sign * M
      have hr₀ : r₀ ∈ p.side.opp.ray := by show 0 < p.side.opp.sign * (p.side.opp.sign * M); rw [← mul_assoc, Side.sign_sq, one_mul]; exact hMpos
      have hr₁ : lam_s * r₀ + y₀ ∈ p.side.opp.ray := by
        show 0 < p.side.opp.sign * (lam_s * (p.side.opp.sign * M) + y₀)
        rw [mul_add, ← mul_assoc, mul_comm p.side.opp.sign lam_s, mul_assoc, Side.sign_sq, mul_one]
        have h1 : |y₀| + 1 < lam_s * M := by
          have : |y₀| + 1 = lam_s * ((|y₀| + 1) / lam_s) := by field_simp [hlam.ne']
          nlinarith [hlam]
        have h2 : -|y₀| ≤ p.side.opp.sign * y₀ := by
          cases p.side <;> simp [Side.opp, Side.sign] <;> linarith [neg_abs_le y₀, le_abs_self y₀]
        linarith
      refine ⟨r₀, hr₀, hr₁, ?_⟩
      have hbase_ret : bank p.retained.chart p.side.opp = p.side.opp.physicalRay := by
        have := hret.2.2.2.2.2.1; rw [hfp.2.2.2.1] at this; exact this.trans hfp.2.1
      have hbase_q : bank qN.chart p.side.opp = p.side.opp.physicalRay := by
        rw [← hqfp.2.2.1]; exact hqfp.2.2.2.1
      have hret_opp : p.retained.chart (realPt r₀) ∈ p.side.opp.physicalRay := hbase_ret ▸ mem_image_of_mem _ ⟨r₀, hr₀, rfl⟩
      have hq_opp : qN.chart (realPt (lam_s * r₀ + y₀)) ∈ p.side.opp.physicalRay := hbase_q ▸ mem_image_of_mem _ ⟨_, hr₁, rfl⟩
      obtain ⟨y_q, hy_qr, hy_qeq⟩ := hq_opp
      have hat_eq : qN.atReal (lam_s * r₀ + y₀) = y_q := by unfold Pocket.atReal; rw [hy_qeq]; simp [realPt, value, pt]
      rw [hat_eq]
      have hc_opp : cN.chart (realPt y_q) ∈ p.side.opp.physicalRay := by
        rw [← hy_qeq]; exact (hfac_cl r₀) ▸ hret_opp
      by_contra hle; push_neg at hle
      rcases eq_or_lt_of_le hle with heq | hlt
      · have hy_eq : y_q = y_star := by cases p.side <;> simp only [Side.opp, Side.sign] at heq <;> linarith
        rw [hy_eq, h0_eq] at hc_opp
        obtain ⟨r', hr', h0r'⟩ := hc_opp
        have := Complex.ofReal_injective (OnePoint.coe_injective h0r'); rw [← this] at hr'; simp [Side.ray] at hr'
      · have hmem_past := (hside_past y_q hy_qr (by rw [mul_sub] at hlt; linarith)).1
        exact Set.disjoint_left.1 hgeomN.piece.disj_opp hmem_past hc_opp
    obtain ⟨r₀, hr₀, hr₁, hr₁_gt⟩ := hr₀_ex
    have harg_eq : EqOn p.retained.arg α_comp QH := by
      refine lift_eqOn_of_tendsto_zero (r := r₀) hpf.1 hpf.2.2.1 hret.2.2.2.2.2.2.2.2.2.1 hlift_comp ?_ ?_
      · exact hret.2.2.2.2.2.2.2.2.2.2 r₀ (by rwa [hfp.2.2.1])
      · have haff_tend : Tendsto (fun z : ℂ => (lam_s : ℂ) * z + (y₀ : ℂ)) (𝓝[QH] (r₀ : ℂ)) (𝓝[QH] ((lam_s * r₀ + y₀ : ℝ) : ℂ)) :=
          tendsto_nhdsWithin_iff.2
            ⟨by simpa [Complex.ofReal_add, Complex.ofReal_mul] using
              (((continuous_const.mul continuous_id).add continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds),
             eventually_nhdsWithin_of_forall haff_m⟩
        have hq_tend : Tendsto (localCoord qN.chart) (𝓝[QH] ((lam_s * r₀ + y₀ : ℝ) : ℂ)) (𝓝[QH] ((qN.atReal (lam_s * r₀ + y₀) : ℝ) : ℂ)) := by
          have hbase_q : bank qN.chart p.side.opp = p.side.opp.physicalRay := by
            rw [← hqfp.2.2.1]; exact hqfp.2.2.2.1
          obtain ⟨y_q, _, hy_qeq⟩ := hbase_q ▸ mem_image_of_mem qN.chart ⟨_, hr₁, rfl⟩
          have hat_eq : qN.atReal (lam_s * r₀ + y₀) = y_q := by unfold Pocket.atReal; rw [hy_qeq]; simp [realPt, value, pt]
          rw [hat_eq]
          refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall hqpf.2.1⟩
          have h1 : Tendsto (fun w : ℂ => qN.chart (pt w)) (𝓝[QH] ((lam_s * r₀ + y₀ : ℝ) : ℂ)) (𝓝 (realPt y_q)) := by
            rw [← hy_qeq]
            exact (hq_cont _ (N4_5J.realPt_mem_closure _)).tendsto.comp (tendsto_nhdsWithin_iff.2
              ⟨OnePoint.continuous_coe.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
               eventually_nhdsWithin_of_forall fun w hw => N1_1.pt_mem_cl (le_of_lt hw)⟩)
          exact ((N4_5.continuousAt_value (OnePoint.coe_ne_infty y_q)).tendsto.comp h1).congr fun _ => rfl
        have ht1 := (hα0 _ hr₁_gt).comp (hq_tend.comp haff_tend)
        have ht2 := (hqof.2.2.2.2.2.2.2.2.2.2 _ (by rwa [hqfp.2.2.1])).comp haff_tend
        simpa [α_comp] using ht1.add ht2
    show p.retained.inPocket k p.field = _
    unfold Pocket.inPocket coordField
    rw [N4_6FieldCompose.pullAdd_comp hdiff hinj hmapsH (hlift.1.const_mul (-chi k))
      hqpf.1 hqpf.2.2.1 hqpf.2.1 (hqpf.2.2.2.2.const_mul (-chi k))]
    rw [N4_6FieldCompose.pullAdd_comp (hdiff.comp hqpf.1 hqpf.2.1) (hinj.comp hqpf.2.2.1 hqpf.2.1)
      (hmapsH.comp hqpf.2.1) ((hlift.1.comp hqpf.1.continuousOn hqpf.2.1 |>.const_mul (-chi k)).add (hqpf.2.2.2.2.const_mul (-chi k)))
      haff_d haff_i haff_m continuousOn_const]
    exact N4_6FieldRead.pullAdd_congr_on p.field (fun z hz => (hfac z hz).trans (hf_lc _ (haff_m hz))) fun z hz => by
      simp only [harg_eq hz, α_comp, add_zero]; ring
  · -- Step 4: Mean equality `qN_mean (lam_s * z + y₀) = (passWord k p.side p.remaining).mean k z` on `QH`!
    intro z hz
    have hqN_bhe : InteractingSLE.IsBoundedHarmonicExtension (qN.pocketHeights cN.w k) (qN.changes cN.w) qN_mean :=
      Classical.epsilon_spec (N7_3Base.exists_pocket_bhe hqof cN.w k)
    obtain ⟨hh1, ⟨C1, hC1⟩, hlim1⟩ := hqN_bhe
    obtain ⟨hh2, ⟨C2, hC2⟩, hlim2⟩ := N4_1.mean_spec' k (passWord k p.side p.remaining)
    have hh1' : InnerProductSpace.HarmonicOnNhd (fun w : ℂ => qN_mean ((lam_s : ℂ) * w + (y₀ : ℂ))) QH :=
      harmonicOnNhd_comp_holo N1_1.isOpen_H N1_1.isOpen_H hh1 haff_d haff_m
    have hb1' : Bornology.IsBounded ((fun w : ℂ => qN_mean ((lam_s : ℂ) * w + (y₀ : ℂ))) '' QH) :=
      Metric.isBounded_iff_subset_closedBall 0 |>.2 ⟨C1, by
        rintro _ ⟨w, hw, rfl⟩; simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
        exact hC1 _ (haff_m hw)⟩
    have hb2 : Bornology.IsBounded ((passWord k p.side p.remaining).mean k '' QH) :=
      Metric.isBounded_iff_subset_closedBall 0 |>.2 ⟨C2, by
        rintro _ ⟨w, hw, rfl⟩; simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
        exact hC2 _ hw⟩
    -- Finite exceptional set `E`: `0`, `-y₀ / lam_s`, preimages of `qN.changes cN.w`, `(passWord k s p.remaining).marks`,
    -- preimage of `y_star`, and the finitely many discrepancies between `p.remaining.val` and `p.exposed`!
    have hfin_qchg : (qN.changes cN.w).Finite := N4_5J.changes_finite hqof cN.w
    have hfin_desc : ({x : ℝ | 0 < p.side.sign * x ∧ p.remaining.val |x| ≠ p.exposed |x|}).Finite := by
      obtain ⟨m_b, b_b, v_b, hbm_b, hbpos_b, h0_b, hmid_b⟩ :=
        exposed_piecewise_const_of_pieces hret hgood.2.2.1
          (by have h1 := hfp.2.1.2.2.2.2.2.2.2.1; simpa [hfp.2.2.1, Side.opp_opp, Pocket.arc, hfp.2.2.2.2.1, hfp.2.2.2.2.2.1] using h1)
          (by have := hfp.2.1.2.2.2.2.1.1.2.1; rwa [hfp.2.2.2.2.1] at this)
          (by have := hfp.2.1.2.2.2.2.1.1.2.2; rwa [hfp.2.2.2.2.2.1] at this)
          hpiece_done.finite_pieces
      refine Set.Finite.subset (s := (fun r => p.side.sign * r) '' (Set.range b_b ∪ Set.range p.remaining.pos))
        (((Set.finite_range b_b).union (Set.finite_range p.remaining.pos)).image _) ?_
      intro x ⟨hxs, hne⟩; by_contra hnot
      have hxabs : |x| = p.side.sign * x := by
        cases p.side
        · have hxn : x < 0 := by have : 0 < (-1 : ℝ) * x := hxs; linarith
          rw [abs_of_neg hxn]; simp [Side.sign]
        · have hxp : 0 < x := by simpa [Side.sign] using hxs
          rw [abs_of_pos hxp]; simp [Side.sign]
      have hx_not_b : |x| ∉ Set.range b_b := fun hm => hnot ⟨|x|, Or.inl hm, by rw [hxabs, ← mul_assoc, Side.sign_sq, one_mul]⟩
      have hx_not_p : |x| ∉ Set.range p.remaining.pos := fun hm => hnot ⟨|x|, Or.inr hm, by rw [hxabs, ← mul_assoc, Side.sign_sq, one_mul]⟩
      have hopen_b : IsOpen (Ioi (0 : ℝ) \ (Set.range b_b ∪ Set.range p.remaining.pos)) :=
        isOpen_Ioi.sdiff ((Set.finite_range b_b).union (Set.finite_range p.remaining.pos)).isClosed
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen_b |x| ⟨hxabs ▸ hxs, fun h => h.elim hx_not_b hx_not_p⟩
      have hconst_rem : ∀ r ∈ Metric.ball |x| δ, p.remaining.val r = p.remaining.val |x| := fun r hr => by
        unfold Wall.val; congr 1; refine Finset.sum_congr rfl fun i _ => ?_
        have hiff : p.remaining.pos i ≤ r ↔ p.remaining.pos i ≤ |x| := by
          constructor <;> intro hle <;> by_contra hgt <;> push_neg at hgt
          · exact (hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; have hr' := abs_lt.1 (by rwa [Metric.mem_ball, Real.dist_eq] at hr); constructor <;> linarith)).2 (Or.inr ⟨i, rfl⟩)
          · exact (hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; have hr' := abs_lt.1 (by rwa [Metric.mem_ball, Real.dist_eq] at hr); constructor <;> linarith)).2 (Or.inr ⟨i, rfl⟩)
        simp [hiff]
      have hconst_exp : ∀ r ∈ Metric.ball |x| δ, p.exposed r = p.exposed |x| := fun r hr => by
        have hsame_side : ∀ i : Fin m_b, b_b i < r ↔ b_b i < |x| := fun i => by
          constructor <;> intro hlt <;> by_contra hge <;> push_neg at hge
          · exact (hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; have hr' := abs_lt.1 (by rwa [Metric.mem_ball, Real.dist_eq] at hr); constructor <;> linarith)).2 (Or.inl ⟨i, rfl⟩)
          · exact (hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; have hr' := abs_lt.1 (by rwa [Metric.mem_ball, Real.dist_eq] at hr); constructor <;> linarith)).2 (Or.inl ⟨i, rfl⟩)
        by_cases hlt0 : ∀ i : Fin m_b, |x| < b_b i
        · have h1 := h0_b |x| (by refine ⟨hxabs ▸ hxs, ?_⟩; split_ifs with hm; exact hlt0 ⟨0, hm⟩; trivial)
          have h2 := h0_b r (by
            refine ⟨(hball hr).1, ?_⟩; split_ifs with hm
            · exact lt_of_le_of_ne (not_lt.1 fun h => (not_lt.2 (hlt0 ⟨0, hm⟩).le) ((hsame_side ⟨0, hm⟩).1 h))
                (fun heq => (hball hr).2 (Or.inl ⟨⟨0, hm⟩, heq.symm⟩))
            · trivial)
          exact h2.trans h1.symm
        · push_neg at hlt0
          let S_lt : Finset (Fin m_b) := Finset.univ.filter fun i => b_b i < |x|
          have hSne : S_lt.Nonempty := by
            obtain ⟨i, hi⟩ := hlt0
            exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, lt_of_le_of_ne hi fun heq => hx_not_b ⟨i, heq⟩⟩⟩
          let i₀ := S_lt.max' hSne
          have hi₀_lt : b_b i₀ < |x| := (Finset.mem_filter.1 (Finset.max'_mem S_lt hSne)).2
          have hi₀_gt : ∀ j : Fin m_b, i₀ < j → |x| < b_b j := fun j hj => by
            by_contra hle; push_neg at hle
            exact (not_le.2 hj) (Finset.le_max' S_lt j (Finset.mem_filter.2 ⟨Finset.mem_univ _, lt_of_le_of_ne hle fun heq => hx_not_b ⟨j, heq⟩⟩))
          exact (hmid_b i₀ r ((hsame_side i₀).2 hi₀_lt) fun j hj =>
            lt_of_le_of_ne (not_lt.1 fun h => (not_lt.2 (hi₀_gt j hj).le) ((hsame_side j).1 h))
              (fun heq => (hball hr).2 (Or.inl ⟨j, heq.symm⟩))).trans (hmid_b i₀ |x| hi₀_lt hi₀_gt).symm
      have hpos_m : (volume.restrict (Ioi (0 : ℝ))) (Metric.ball |x| δ) > 0 := by
        rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet, inter_eq_left.2 (fun r hr => (hball hr).1), Real.volume_ball]
        exact ENNReal.ofReal_pos.2 (by linarith)
      exact hpos_m.ne' (measure_mono_null (fun r hr => by rw [mem_setOf_eq, hconst_rem r hr, hconst_exp r hr]; exact hne)
        (ae_iff.1 hgood.2.2.2.2.2.1.2))
    have hfin_u : ({x : ℝ | |(value (p.retained.chart (realPt x))).re| ∈ (p.data.steps.map Prod.fst).toFinset ∧
        p.retained.chart (realPt x) ∈ p.side.physicalRay}).Finite := by
      refine Set.Finite.subset (s := (fun x : ℝ => p.retained.chart (realPt x)) ⁻¹'
          (realPt '' (((p.data.steps.map Prod.fst).toFinset : Set ℝ) ∪
            (Neg.neg '' ((p.data.steps.map Prod.fst).toFinset : Set ℝ))))) ?_ ?_
      · refine Set.Finite.preimage (fun a _ b _ hab => ?_)
          (((Finset.finite_toSet _).union ((Finset.finite_toSet _).image _)).image _)
        exact Complex.ofReal_injective (OnePoint.coe_injective
          (hret.2.2.2.2.1.2 (N4_5J.realPt_mem_closure a) (N4_5J.realPt_mem_closure b) hab))
      · rintro x ⟨hmem, y, _, hy⟩
        have hv : (value (p.retained.chart (realPt x))).re = y := by rw [← hy]; simp [realPt, value, pt]
        rw [hv] at hmem
        refine ⟨y, ?_, hy⟩
        rcases le_or_gt 0 y with h0 | h0
        · left; rwa [abs_of_nonneg h0] at hmem
        · right; exact ⟨-y, by rwa [abs_of_neg h0] at hmem, neg_neg y⟩
    let E : Set ℝ := {0, -y₀ / lam_s} ∪ ((fun r => (r - y₀) / lam_s) '' qN.changes cN.w) ∪
      (passWord k p.side p.remaining).marks ∪ hfin_u.toFinset ∪ hfin_desc.toFinset
    have hEfin : E.Finite :=
      ((((Set.toFinite _).union (hfin_qchg.image _)).union (N4_5J.marks_fin _)).union (Finset.finite_toSet _)).union (Finset.finite_toSet _)
    have hEq := InteractingSLE.eqOn_of_tendsto_sub_H hEfin.toFinset hh1' hh2 hb1' hb2 fun x hx => ?_
    · exact hEq hz
    · have hxE : x ∉ E := fun h => hx (hEfin.mem_toFinset.2 h)
      have hx0 : x ≠ 0 := fun h => hxE (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))
      have hxy : lam_s * x + y₀ ≠ 0 := fun h => hxE (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (by field_simp [hlam.ne']; linarith))))))
      have hxm1 : lam_s * x + y₀ ∉ qN.changes cN.w := fun hm =>
        hxE (Or.inl (Or.inl (Or.inl (Or.inr ⟨lam_s * x + y₀, hm, by field_simp [hlam.ne']; ring⟩))))
      have hxm2 : x ∉ (passWord k p.side p.remaining).marks := fun hm => hxE (Or.inl (Or.inl (Or.inr hm)))
      have hlim_lhs : Tendsto (fun w : ℂ => qN_mean ((lam_s : ℂ) * w + (y₀ : ℂ))) (𝓝[QH] (x : ℂ))
          (𝓝 (qN.pocketHeights cN.w k (lam_s * x + y₀))) :=
        (hlim1 (lam_s * x + y₀) hxm1).comp (tendsto_nhdsWithin_iff.2
          ⟨by simpa [Complex.ofReal_add, Complex.ofReal_mul] using
            (((continuous_const.mul continuous_id).add continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds),
           eventually_nhdsWithin_of_forall haff_m⟩)
      have hlim_rhs : Tendsto ((passWord k p.side p.remaining).mean k) (𝓝[QH] (x : ℂ))
          (𝓝 ((passWord k p.side p.remaining).heights k x)) := hlim2 x hxm2
      -- Match `qN.pocketHeights cN.w k (lam_s * x + y₀) = (passWord k p.side p.remaining).heights k x`!
      have hht_eq : qN.pocketHeights cN.w k (lam_s * x + y₀) = (passWord k p.side p.remaining).heights k x := by
        have hrem_valid : p.remaining.valid := hgood.2.2.2.2.2.2.1.1
        have hpw_ord : (passWord k p.side p.remaining).ordered := (passWord_ok hk p.side hrem_valid).1
        have hht_formula : ∀ (w : Word) (r : ℝ), w.ordered → r ≠ 0 → r ∉ w.marks →
            w.heights k r = (if 0 < r then 1 else -1) * lam k * (1 + w.cum (if 0 < r then .right else .left) |r|) := by
          intro w r hwo hr0 hrm
          unfold Word.heights InteractingSLE.forceBoundaryData
          split_ifs with hneg hpos
          · exfalso; linarith
          · have h1 : ∀ i : Fin w.left.length, (r < w.xL i ↔ |w.xL i| ≤ |r|) := fun i => by
              rw [abs_of_nonpos (hwo.2.1 i), abs_of_neg hneg]
              have hne : w.xL i ≠ r := fun h => hrm (Or.inr (Or.inl ⟨i, h⟩))
              constructor <;> intro h <;> linarith [lt_or_gt_of_ne hne]
            have hsum : (∑ i : Fin w.left.length, if r < w.xL i then w.ρL i else 0) = w.cum .left |r| := by
              unfold Word.cum Word.atSide Word.xL Word.ρL; rw [← Finset.sum_filter]
              exact Finset.sum_congr rfl fun i _ => by simp [h1 i]
            rw [hsum]; change -(Real.pi / Real.sqrt k) * (1 + w.cum .left |r|) = -1 * lam k * (1 + w.cum .left |r|)
            unfold lam; ring
          · have hpos' : 0 < r := lt_of_le_of_ne (not_lt.1 hneg) hr0.symm
            have h1 : ∀ j : Fin w.right.length, (w.xR j ≤ r ↔ |w.xR j| ≤ |r|) := fun j => by
              rw [abs_of_nonneg (hwo.2.2.2 j), abs_of_pos hpos']
            have hsum : (∑ j : Fin w.right.length, if w.xR j ≤ r then w.ρR j else 0) = w.cum .right |r| := by
              unfold Word.cum Word.atSide Word.xR Word.ρR; rw [← Finset.sum_filter]
              exact Finset.sum_congr rfl fun j _ => by simp [h1 j]
            rw [hsum]; change (Real.pi / Real.sqrt k) * (1 + w.cum .right |r|) = 1 * lam k * (1 + w.cum .right |r|)
            unfold lam; ring
          · exfalso; linarith [lt_or_gt_of_ne hr0]
        have hqside : qN.side = p.side.opp := hqfp.2.2.1
        have hbase_q : bank qN.chart p.side.opp = p.side.opp.physicalRay := by
          rw [← hqside]; exact hqfp.2.2.2.1
        have hbank_q : bank qN.chart p.side = aN.path.openTrace := by
          have := hqof.2.2.2.2.2.2.2.1; simpa [hqside, Side.opp_opp, Pocket.arc, hqfp.2.2.2.2.1, hqfp.2.2.2.2.2.1] using this
        have hbase_ret : p.retained.chart '' p.side.opp.physicalRay = p.side.opp.physicalRay := by
          have h1 : p.retained.base = p.side.opp.physicalRay := hfp.2.2.2.1
          have h2 : p.retained.side = p.side.opp := hfp.2.2.1
          have hb : p.retained.base = p.retained.chart '' p.retained.side.physicalRay := rfl
          rw [hb, h2] at h1; exact h1
        rcases lt_or_gt_of_ne (show p.side.sign * x ≠ 0 by
          cases p.side <;> simp only [Side.sign] <;> linarith [lt_or_gt_of_ne hx0]) with hx_opp | hx_s
        · -- Case 1: `x ∈ p.side.opp.ray` → `p.retained.chart (realPt x) ∈ p.side.opp.physicalRay`!
          have hxopp_ray : 0 < p.side.opp.sign * x := by rw [Side.opp_sign, neg_mul]; linarith
          have hret_opp : p.retained.chart (realPt x) ∈ p.side.opp.physicalRay := hbase_ret ▸ mem_image_of_mem _ ⟨x, hxopp_ray, rfl⟩
          -- `lam_s * x + y₀` MUST lie in `p.side.opp.ray` (if it were in `p.side.ray`, `qN.chart` would land in `aN.path.openTrace`,
          -- so `f` would land in `(aN.path.map cN.chart).trace ⊆ p.arc.trace`, disjoint from `p.side.opp.physicalRay`!)
          have hr1_opp : lam_s * x + y₀ ∈ qN.side.ray := by
            rw [hqside]
            by_contra hnot
            have hr1_s : lam_s * x + y₀ ∈ p.side.ray := by
              show 0 < p.side.sign * (lam_s * x + y₀)
              have hne : p.side.opp.sign * (lam_s * x + y₀) ≠ 0 := by
                cases p.side <;> simp only [Side.opp, Side.sign] <;> linarith [lt_or_gt_of_ne hxy]
              have hneg : p.side.opp.sign * (lam_s * x + y₀) < 0 := lt_of_le_of_ne (not_lt.1 hnot) hne
              rw [Side.opp_sign, neg_mul] at hneg; linarith
            have hmem_a : qN.chart (realPt (lam_s * x + y₀)) ∈ aN.path.openTrace :=
              hbank_q ▸ mem_image_of_mem _ ⟨_, hr1_s, rfl⟩
            have hmem_arc : p.retained.chart (realPt x) ∈ p.arc.trace := by
              rw [hfac_cl x, harc, N7_3Pocket.trace_join (by
                have hfin_c : cN.past.finish = cN.chart (pt 0) := by simpa [hndN] using hgeomN.finish_eq
                exact hfin_c.trans (by simp [Curve.start, N4_3Start.path_start hgenN]))]
              obtain ⟨r, hr, hre⟩ := hmem_a
              exact Or.inr ⟨r, ⟨hr.1.le, hr.2.le⟩, by show cN.chart (aN.path.run r) = cN.chart _; rw [hre]⟩
            exact Set.disjoint_left.1 hgood.2.2.2.1 hmem_arc hret_opp
          unfold Pocket.pocketHeights; rw [if_pos hr1_opp]
          obtain ⟨y_q, hy_qr, hy_qeq⟩ := hbase_q ▸ mem_image_of_mem qN.chart ⟨_, hqside ▸ hr1_opp, rfl⟩
          have hat_eq : qN.atReal (lam_s * x + y₀) = y_q := by unfold Pocket.atReal; rw [hy_qeq]; simp [realPt, value, pt]
          rw [hat_eq]
          have hy_not_m : y_q ∉ cN.w.marks := fun hm => hxm1 (Or.inr ⟨hr1_opp, hat_eq ▸ hm⟩)
          have hy0 : y_q ≠ 0 := fun h0 => hy_not_m (h0 ▸ Or.inl rfl)
          have hy_gt : p.side.opp.sign * (y_q - y_star) > 0 := by
            have hc_opp : cN.chart (realPt y_q) ∈ p.side.opp.physicalRay := by
              rw [← hy_qeq]; exact (hfac_cl x) ▸ hret_opp
            by_contra hle; push_neg at hle
            rcases eq_or_lt_of_le hle with heq | hlt
            · have hy_eq : y_q = y_star := by cases p.side <;> simp only [Side.opp, Side.sign] at heq <;> linarith
              rw [hy_eq, h0_eq] at hc_opp; obtain ⟨r', hr', h0r'⟩ := hc_opp
              have := Complex.ofReal_injective (OnePoint.coe_injective h0r'); rw [← this] at hr'; simp [Side.ray] at hr'
            · exact Set.disjoint_left.1 hgeomN.piece.disj_opp
                (hside_past y_q hy_qr (by rw [mul_sub] at hlt; linarith)).1 hc_opp
          rw [hht_formula cN.w y_q hgeomN.word_ok.1 hy0 hy_not_m,
              hht_formula (passWord k p.side p.remaining) x hpw_ord hx0 hxm2]
          have hcum1 : cN.w.cum p.side.opp |y_q| = avoid k := hopp_cum y_q hy_gt
          have hcum2 : (passWord k p.side p.remaining).cum p.side.opp |x| = avoid k := by
            have hat : (passWord k p.side p.remaining).atSide p.side.opp = [(0, avoid k)] := by cases p.side <;> rfl
            unfold Word.cum; rw [hat]; simp [abs_nonneg x]
          cases p.side
          · have h1 : 0 < y_q := by simpa [Side.opp, Side.sign] using hy_qr
            have h2 : 0 < x := by simpa [Side.opp, Side.sign] using hxopp_ray
            simp only [h1, h2, ↓reduceIte]; rw [show Side.right = Side.left.opp from rfl, hcum1, hcum2]
          · have h1 : ¬ 0 < y_q := by have : 0 < (-1 : ℝ) * y_q := hy_qr; linarith
            have h2 : ¬ 0 < x := by have : 0 < (-1 : ℝ) * x := hxopp_ray; linarith
            simp only [h1, h2, ↓reduceIte]; rw [show Side.left = Side.right.opp from rfl, hcum1, hcum2]
        · -- Case 2: `x ∈ p.side.ray` → `(passWord k s p.remaining).heights k x = s.sign * lam k * (-1 + p.exposed |x|)`!
          have hxabs : |x| = p.side.sign * x := by
            cases p.side
            · have hxn : x < 0 := by have : 0 < (-1 : ℝ) * x := hx_s; linarith
              rw [abs_of_neg hxn]; simp [Side.sign]
            · have hxp : 0 < x := by simpa [Side.sign] using hx_s
              rw [abs_of_pos hxp]; simp [Side.sign]
          have hrem_eq : p.remaining.val |x| = p.exposed |x| := by
            by_contra hne; exact hxE (Or.inr (hfin_desc.mem_toFinset.2 ⟨hx_s, hne⟩))
          have hrhs : (passWord k p.side p.remaining).heights k x = p.side.sign * lam k * (-1 + p.exposed |x|) := by
            rw [hht_formula (passWord k p.side p.remaining) x hpw_ord hx0 hxm2]
            have hcum_r : (passWord k p.side p.remaining).cum p.side |x| = -2 + p.remaining.val |x| :=
              N7_3Base.passWord_cum_self k p.side hrem_valid (abs_nonneg _)
            rw [hrem_eq] at hcum_r
            cases p.side
            · have hxn : ¬ 0 < x := by have : 0 < (-1 : ℝ) * x := hx_s; linarith
              simp only [hxn, ↓reduceIte, Side.sign]; rw [hcum_r]; ring
            · have hxp : 0 < x := by simpa [Side.sign] using hx_s
              simp only [hxp, ↓reduceIte, Side.sign]; rw [hcum_r]; ring
          rw [hrhs]
          unfold Pocket.pocketHeights
          by_cases hr1_opp : lam_s * x + y₀ ∈ qN.side.ray
          · -- Subcase 2a: `lam_s * x + y₀ ∈ p.side.opp.ray`, so `y_q := qN.atReal (lam_s * x + y₀)` lies in `(0, y_star)` on `p.side.opp.ray`!
            rw [if_pos hr1_opp]
            obtain ⟨y_q, hy_qr, hy_qeq⟩ := hbase_q ▸ mem_image_of_mem qN.chart ⟨_, hqside ▸ hr1_opp, rfl⟩
            have hat_eq : qN.atReal (lam_s * x + y₀) = y_q := by unfold Pocket.atReal; rw [hy_qeq]; simp [realPt, value, pt]
            rw [hat_eq]
            have hy_not_m : y_q ∉ cN.w.marks := fun hm => hxm1 (Or.inr ⟨hr1_opp, hat_eq ▸ hm⟩)
            have hy0 : y_q ≠ 0 := fun h0 => hy_not_m (h0 ▸ Or.inl rfl)
            have hbank_ret : bank p.retained.chart p.side = p.arc.openTrace := by
              have := hret.2.2.2.2.2.2.2.1; simpa [hfp.2.2.1, Side.opp_opp, Pocket.arc, hfp.2.2.2.2.1, hfp.2.2.2.2.2.1] using this
            have hret_arc : p.retained.chart (realPt x) ∈ p.arc.openTrace := hbank_ret ▸ mem_image_of_mem _ ⟨x, hx_s, rfl⟩
            have hy_lt : p.side.opp.sign * y_q < p.side.opp.sign * y_star := by
              by_contra hge; push_neg at hge
              rcases eq_or_lt_of_le hge with heq | hgt
              · have hy_eq : y_q = y_star := by cases p.side <;> simp only [Side.opp, Side.sign] at heq <;> linarith
                have h0_in : pt 0 ∈ p.arc.openTrace := by
                  rw [← h0_eq, ← hy_eq, ← hy_qeq]; exact (hfac_cl x) ▸ hret_arc
                obtain ⟨t, ht, ht0⟩ := h0_in
                exact ht.1.ne' (hgood.2.2.1 unitInterval.zero_mem ⟨ht.1.le, ht.2.le⟩ (hgood.2.1.1.trans ht0.symm))
              · have hc_opp : p.retained.chart (realPt x) ∈ p.side.opp.physicalRay := by
                  rw [hfac_cl x]; show cN.chart (qN.chart (realPt (lam_s * x + y₀))) ∈ _; rw [hy_qeq]; exact hopp_ray y_q (by rw [mul_sub]; linarith)
                exact Set.disjoint_left.1 hgood.2.2.2.1 (N7_3Base.curve_openTrace_subset_trace hret_arc) hc_opp
            obtain ⟨_, _, hsp_orig, hsp_act⟩ := hside_past y_q hy_qr hy_lt
            by_cases horig : p.original |x|
            · -- `p.original |x|` implies `∀ᶠ y in 𝓝 y_q, cN.chart (realPt y) ∈ p.side.physicalRay` via
              -- `N5_3.pocket_atReal_strictMono hqof` + IVT!
              have hmono_q : StrictMonoOn qN.atReal qN.side.ray := N5_3.pocket_atReal_strictMono hqof
              have hcont_q : ContinuousOn qN.atReal qN.side.ray := N4_5ZE.continuousOn_hR hqof
              have hopen_q : IsOpen qN.side.ray := by
                show IsOpen {r : ℝ | 0 < qN.side.sign * r}
                exact isOpen_Ioi.preimage (continuous_const.mul continuous_id)
              obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.eventually_nhds_iff.1 horig
              obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.isOpen_iff.1 hopen_q (lam_s * x + y₀) hr1_opp
              let δ := min (δ₁ / 2) (δ₂ / (2 * lam_s))
              have hδ : 0 < δ := lt_min (by positivity) (by positivity)
              let r₁ := (lam_s * x + y₀) - lam_s * δ
              let r₂ := (lam_s * x + y₀) + lam_s * δ
              have hr12_sub : Icc r₁ r₂ ⊆ qN.side.ray := fun r hr => hball₂ (by
                rw [Metric.mem_ball, Real.dist_eq, abs_lt]
                have h1 : lam_s * δ ≤ δ₂ / 2 := by
                  calc lam_s * δ ≤ lam_s * (δ₂ / (2 * lam_s)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hlam.le
                    _ = δ₂ / 2 := by field_simp [hlam.ne']
                constructor <;> linarith [hr.1, hr.2])
              have hlt1 : qN.atReal r₁ < y_q := by
                rw [← hat_eq]; exact hmono_q (hr12_sub ⟨le_rfl, by linarith [mul_pos hlam hδ]⟩) hr1_opp (by linarith [mul_pos hlam hδ])
              have hlt2 : y_q < qN.atReal r₂ := by
                rw [← hat_eq]; exact hmono_q hr1_opp (hr12_sub ⟨by linarith [mul_pos hlam hδ], le_rfl⟩) (by linarith [mul_pos hlam hδ])
              have hch_orig : ∀ᶠ y in 𝓝 y_q, cN.chart (realPt y) ∈ p.side.physicalRay := by
                filter_upwards [isOpen_Ioo.mem_nhds ⟨hlt1, hlt2⟩] with y hy
                obtain ⟨r, hr, hqr⟩ := intermediate_value_Ioo (by linarith [mul_pos hlam hδ] : r₁ ≤ r₂)
                  (hcont_q.mono hr12_sub) hy
                have hrr : r ∈ qN.side.ray := hr12_sub ⟨hr.1.le, hr.2.le⟩
                have ha_eq : lam_s * (p.side.sign * (p.side.sign * ((r - y₀) / lam_s))) + y₀ = r := by
                  rw [← mul_assoc, Side.sign_sq, one_mul, mul_div_cancel₀ _ hlam.ne', sub_add_cancel]
                have ha_dist : dist (p.side.sign * ((r - y₀) / lam_s)) |x| < δ₁ := by
                  have h1 : p.side.sign * ((r - y₀) / lam_s) - |x| = p.side.sign * ((r - (lam_s * x + y₀)) / lam_s) := by
                    rw [hxabs]; field_simp [hlam.ne']; ring
                  rw [Real.dist_eq, h1, abs_mul, Side.abs_sign, one_mul, abs_div, abs_of_pos hlam]
                  have h2 : |r - (lam_s * x + y₀)| < lam_s * δ := abs_lt.2 ⟨by linarith [hr.1], by linarith [hr.2]⟩
                  have h3 : |r - (lam_s * x + y₀)| / lam_s < δ := (div_lt_iff₀ hlam).2 (by linarith)
                  exact h3.trans_le ((min_le_left _ _).trans (by linarith))
                have hret_r := hball₁ ha_dist
                rw [hfac_cl, ha_eq] at hret_r
                obtain ⟨yr, _, hyr⟩ := hbase_q ▸ mem_image_of_mem qN.chart ⟨r, hqside ▸ hrr, rfl⟩
                have hyreq : yr = y := by
                  have : qN.atReal r = yr := by unfold Pocket.atReal; rw [hyr]; simp [realPt, value, pt]
                  exact this.symm.trans hqr
                rwa [show (cN.chart ∘ qN.chart) (realPt r) = cN.chart (qN.chart (realPt r)) from rfl, hyr, hyreq] at hret_r
              have hpt_x : p.retained.chart (realPt (p.side.sign * |x|)) = cN.chart (realPt y_q) := by
                rw [hxabs, ← mul_assoc, Side.sign_sq, one_mul, hfac_cl x]; show cN.chart (qN.chart _) = _; rw [hy_qeq]
              have hnotU : |(value (cN.chart (realPt y_q))).re| ∉ p.data.steps.map Prod.fst := fun hm =>
                hxE (Or.inl (Or.inr (hfin_u.mem_toFinset.2 ⟨by
                  have h1 : p.retained.chart (realPt x) = cN.chart (realPt y_q) := by
                    rw [hfac_cl x]; show cN.chart (qN.chart _) = _; rw [hy_qeq]
                  rw [h1]; exact List.mem_toFinset.2 hm,
                  by
                    have h1 : p.retained.chart (realPt x) = cN.chart (realPt y_q) := by
                      rw [hfac_cl x]; show cN.chart (qN.chart _) = _; rw [hy_qeq]
                    rw [h1]; exact hch_orig.self_of_nhds⟩)))
              rw [hsp_orig hy_not_m hch_orig hnotU]; unfold TermArc.exposed; rw [if_pos horig, hpt_x]
            · -- `¬ p.original |x|` → `¬ ∀ᶠ y in 𝓝 y_q, cN.chart (realPt y) ∈ p.side.physicalRay`, so local constancy of `cN.w.heights` gives `-p.side.sign * lam k`!
              have hnot_ch : ¬ ∀ᶠ y in 𝓝 y_q, cN.chart (realPt y) ∈ p.side.physicalRay := fun hev => by
                apply horig
                have hq_cont_a : ContinuousAt (fun a : ℝ => qN.atReal (lam_s * (p.side.sign * a) + y₀)) |x| := by
                  have h1 : lam_s * (p.side.sign * |x|) + y₀ = lam_s * x + y₀ := by rw [hxabs, ← mul_assoc, Side.sign_sq, one_mul]
                  have hne : qN.chart (realPt (lam_s * (p.side.sign * |x|) + y₀)) ≠ pole := hq_fin _ (by simp)
                  refine Complex.continuous_re.continuousAt.comp ((N4_5.continuousAt_value hne).comp ?_)
                  exact ((hq_cont _ (N4_5J.realPt_mem_closure _)).continuousWithinAt.comp
                    ((OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp
                      ((continuous_const.mul (continuous_const.mul continuous_id)).add continuous_const))).continuousWithinAt)
                    fun _ _ => N4_5J.realPt_mem_closure _).continuousAt Filter.univ_mem
                have hpre := hq_cont_a.preimage_mem_nhds (by
                  have h1 : lam_s * (p.side.sign * |x|) + y₀ = lam_s * x + y₀ := by rw [hxabs, ← mul_assoc, Side.sign_sq, one_mul]
                  rw [h1, hat_eq]; exact hev)
                have hr_open : ∀ᶠ a in 𝓝 |x|, lam_s * (p.side.sign * a) + y₀ ∈ p.side.opp.ray :=
                  ((continuous_const.mul ((continuous_const.mul (continuous_const.mul continuous_id)).add continuous_const)).continuousAt.preimage_mem_nhds
                    (isOpen_Ioi.mem_nhds (by
                      have h1 : lam_s * (p.side.sign * |x|) + y₀ = lam_s * x + y₀ := by rw [hxabs, ← mul_assoc, Side.sign_sq, one_mul]
                      rw [h1]; exact hqside ▸ hr1_opp)))
                filter_upwards [hpre, hr_open] with a ha1 ha2
                obtain ⟨ya, _, hya⟩ := hbase_q ▸ mem_image_of_mem qN.chart ⟨_, ha2, rfl⟩
                have hae : qN.atReal (lam_s * (p.side.sign * a) + y₀) = ya := by unfold Pocket.atReal; rw [hya]; simp [realPt, value, pt]
                rw [hae] at ha1
                rw [hfac_cl]; show cN.chart (qN.chart _) ∈ _; rw [hya]; exact ha1
              have hact_ev : ∀ᶠ y in 𝓝 y_q, cN.chart (realPt y) ∉ p.side.physicalRay → cN.w.heights k y = -p.side.sign * lam k := by
                filter_upwards [hsp_act hy_not_m hnot_ch, (N4_5J.marks_fin cN.w).isClosed.isOpen_compl.mem_nhds hy_not_m] with y hy1 hy2
                exact hy1 hy2
              have hloc_const : ∀ᶠ y in 𝓝 y_q, cN.w.heights k y = cN.w.heights k y_q := by
                have ho : IsOpen (univ \ cN.w.marks) := (N4_5J.marks_fin cN.w).isClosed.isOpen_compl
                obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 ho y_q ⟨trivial, hy_not_m⟩
                have hδ' : 0 < min δ |y_q| := lt_min hδ (abs_pos.2 hy0)
                filter_upwards [Metric.ball_mem_nhds y_q hδ'] with y hy
                have hym : y ∉ cN.w.marks := (hball (Metric.ball_subset_ball (min_le_left _ _) hy)).2
                have hy0' : y ≠ 0 := fun h0 => by
                  have := Metric.mem_ball.1 hy; rw [h0, Real.dist_eq, zero_sub, abs_neg] at this
                  exact (not_le.2 (this.trans_le (min_le_right _ _))) le_rfl
                have hsame_sign : 0 < y ↔ 0 < y_q := by
                  have h2 := (Metric.mem_ball.1 hy).trans_le (min_le_right _ _); rw [Real.dist_eq] at h2
                  rcases lt_or_gt_of_ne hy0 with hn | hp
                  · rw [abs_of_neg hn] at h2; constructor <;> intro h <;> linarith [(abs_lt.1 h2).1, (abs_lt.1 h2).2]
                  · rw [abs_of_pos hp] at h2; constructor <;> intro h <;> linarith [(abs_lt.1 h2).1, (abs_lt.1 h2).2]
                rw [hht_formula cN.w y hgeomN.word_ok.1 hy0' hym, hht_formula cN.w y_q hgeomN.word_ok.1 hy0 hy_not_m]
                simp only [hsame_sign]; congr 2
                unfold Word.cum; refine Finset.sum_congr rfl fun i _ => ?_
                set a_m := ((cN.w.atSide (if 0 < y_q then .right else .left)).get i).1
                have ham_out : a_m ∉ Metric.ball y_q δ := fun h => (hball h).2 (by
                  split_ifs; exact Or.inr (Or.inr ⟨i, rfl⟩); exact Or.inr (Or.inl ⟨i, rfl⟩))
                have hy_in : |y - y_q| < δ := by
                  have := (Metric.mem_ball.1 hy).trans_le (min_le_left _ _); rwa [Real.dist_eq] at this
                have ham_sgn : a_m = 0 ∨ (0 < a_m ↔ 0 < y_q) := by
                  split_ifs with hpos
                  · rcases eq_or_lt_of_le (hgeomN.word_ok.1.2.2.2 i) with h0 | hp
                    · exact Or.inl h0.symm
                    · exact Or.inr ⟨fun _ => hpos, fun _ => hp⟩
                  · rcases eq_or_lt_of_le (hgeomN.word_ok.1.2.1 i) with h0 | hn
                    · exact Or.inl h0
                    · exact Or.inr ⟨fun hp => by linarith, fun hp => (hpos hp).elim⟩
                have hiff : |a_m| ≤ |y| ↔ |a_m| ≤ |y_q| := by
                  rcases ham_sgn with h0 | hsgn
                  · simp [h0]
                  · constructor <;> intro hle <;> by_contra hgt <;> push_neg at hgt <;>
                    apply ham_out <;> rw [Metric.mem_ball, Real.dist_eq] <;>
                    (rcases lt_or_gt_of_ne hy0 with hn | hp
                     · have hamn : a_m < 0 := lt_of_le_of_ne (not_lt.1 fun h => by linarith [hsgn.1 h]) fun h => by
                         rw [h] at hgt; exact (not_lt.2 (abs_nonneg _)) hgt
                       have hyn : y < 0 := lt_of_le_of_ne (not_lt.1 fun h => by linarith [hsame_sign.1 h]) hy0'
                       rw [abs_of_neg hamn, abs_of_neg hyn] at hle hgt; rw [abs_of_neg hamn, abs_of_neg hn] at hle hgt
                       rw [abs_lt]; constructor <;> linarith [(abs_lt.1 hy_in).1, (abs_lt.1 hy_in).2]
                     · have hamp : 0 < a_m := hsgn.2 hp
                       have hyp : 0 < y := hsame_sign.2 hp
                       rw [abs_of_pos hamp, abs_of_pos hyp] at hle hgt; rw [abs_of_pos hamp, abs_of_pos hp] at hle hgt
                       rw [abs_lt]; constructor <;> linarith [(abs_lt.1 hy_in).1, (abs_lt.1 hy_in).2])
                simp [hiff]
              have hne_ev : ∃ y, cN.chart (realPt y) ∉ p.side.physicalRay ∧
                  (cN.chart (realPt y) ∉ p.side.physicalRay → cN.w.heights k y = -p.side.sign * lam k) ∧
                  cN.w.heights k y = cN.w.heights k y_q := by
                by_contra hno; push_neg at hno
                apply hnot_ch
                filter_upwards [hact_ev, hloc_const] with y hy1 hy2
                by_contra hnot_y; exact hno y hnot_y hy1 hy2
              obtain ⟨y, hy1, hy2, hy3⟩ := hne_ev
              unfold TermArc.exposed; rw [if_neg horig, ← hy3, hy2 hy1]; ring
          · -- Subcase 2b: `lam_s * x + y₀ ∈ p.side.ray` → `qN.chart (realPt (lam_s * x + y₀)) ∈ aN.path.openTrace`,
            -- so `¬ p.original |x|` (`aN.path.map cN.chart` has no real interval!) and `qN.pocketHeights = -p.side.sign * lam k`!
            rw [if_neg hr1_opp]
            have hr1_s : lam_s * x + y₀ ∈ p.side.ray := by
              show 0 < p.side.sign * (lam_s * x + y₀)
              have hne : p.side.opp.sign * (lam_s * x + y₀) ≠ 0 := by
                cases p.side <;> simp only [Side.opp, Side.sign] <;> linarith [lt_or_gt_of_ne hxy]
              have hneg : p.side.opp.sign * (lam_s * x + y₀) < 0 := lt_of_le_of_ne (not_lt.1 (by rwa [hqside] at hr1_opp)) hne
              rw [Side.opp_sign, neg_mul] at hneg; linarith
            have hnot_orig : ¬ p.original |x| := fun horig => by
              -- If `p.retained.chart (realPt (p.side.sign * a)) ∈ p.side.physicalRay` on a neighborhood of `|x|`,
              -- then `(aN.path.map cN.chart).run` lies in `p.side.physicalRay` on an open interval, contradicting `not_real_interval_of_generated`!
              have hmem_a : qN.chart (realPt (lam_s * x + y₀)) ∈ aN.path.openTrace :=
                hbank_q ▸ mem_image_of_mem _ ⟨_, hr1_s, rfl⟩
              obtain ⟨t_a, ht_a, ht_eq⟩ := hmem_a
              have hev_a : ∀ᶠ r in 𝓝 (lam_s * x + y₀), cN.chart (qN.chart (realPt r)) ∈ p.side.physicalRay := by
                have hc : Continuous (fun r : ℝ => p.side.sign * ((r - y₀) / lam_s)) :=
                  continuous_const.mul ((continuous_id.sub continuous_const).div_const _)
                have hpre := hc.continuousAt.preimage_mem_nhds (by
                  have : p.side.sign * (((lam_s * x + y₀) - y₀) / lam_s) = |x| := by
                    rw [add_sub_cancel_right, mul_div_cancel_left₀ _ hlam.ne', hxabs]
                  rw [this]; exact horig)
                filter_upwards [hpre] with r hr
                have h1 : p.retained.chart (realPt (p.side.sign * (p.side.sign * ((r - y₀) / lam_s)))) = cN.chart (qN.chart (realPt r)) := by
                  rw [← mul_assoc, Side.sign_sq, one_mul, hfac_cl, mul_div_cancel₀ _ hlam.ne', sub_add_cancel]
                rwa [← h1]
              have hnbhd_a : ∀ᶠ t' in 𝓝 t_a, (aN.path.map cN.chart).run t' ∈ p.side.physicalRay := by
                -- Transfer `hev_a` through the homeomorphism `qN.chart : p.side.ray → aN.path.openTrace` (`eventually_run_mem_of_original` style)!
                obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (Filter.inter_mem hev_a (isOpen_Ioi.preimage (continuous_const.mul continuous_id) |>.mem_nhds hr1_s))
                let S_cl : Set Sph := closure half \ (pt '' Metric.ball ((lam_s * x + y₀ : ℝ) : ℂ) δ)
                have hSc : IsCompact S_cl := isClosed_closure.isCompact.diff
                  (OnePoint.isOpenMap_coe _ Metric.isOpen_ball)
                have hnot_in : aN.path.run t_a ∉ qN.chart '' S_cl := by
                  rintro ⟨w, ⟨hwcl, hwnot⟩, hwq⟩
                  have hweq := hq_inj_cl hwcl (N4_5J.realPt_mem_closure _) (hwq.trans ht_eq.symm)
                  exact hwnot ⟨_, Metric.mem_ball_self hδ, hweq.symm⟩
                have hopen_u : IsOpen (qN.chart '' S_cl)ᶜ := (hSc.image_of_continuousOn (hq_cont.mono diff_subset)).isClosed.isOpen_compl
                filter_upwards [(N17_2Window.continuous_run aN.path).continuousAt.preimage_mem_nhds (hopen_u.mem_nhds hnot_in),
                  isOpen_Ioo.mem_nhds ht_a] with t' ht'1 ht'2
                have hmem_b : aN.path.run t' ∈ bank qN.chart p.side := hbank_q ▸ ⟨t', ht'2, rfl⟩
                obtain ⟨_, ⟨r', hr's, rfl⟩, hr'eq⟩ := hmem_b
                have hr'in : r' ∈ Metric.ball (lam_s * x + y₀) δ := by
                  by_contra hnot_b
                  exact ht'1 ⟨realPt r', ⟨N4_5J.realPt_mem_closure r', fun ⟨z, hzb, hzr⟩ => hnot_b (by
                    have := OnePoint.coe_injective hzr; rwa [← this] at hzb)⟩, hr'eq⟩
                show cN.chart (aN.path.run t') ∈ p.side.physicalRay
                rw [← hr'eq]; exact (hball hr'in).1
              -- `aN.path.map cN.chart` lying in `p.side.physicalRay` on a neighborhood of `t_a` contradicts `not_real_interval_of_generated`!
              obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (Filter.inter_mem hnbhd_a (isOpen_Ioo.mem_nhds ht_a))
              let r₁ := t_a - δ / 2; let r₂ := t_a + δ / 2
              have hr1 : r₁ ∈ Ioo (0 : ℝ) 1 := (hball (show dist r₁ t_a < δ by rw [Real.dist_eq]; simp [r₁]; linarith)).2
              have hr2 : r₂ ∈ Ioo (0 : ℝ) 1 := (hball (show dist r₂ t_a < δ by rw [Real.dist_eq]; simp [r₂]; linarith)).2
              have hnot_half : ∀ r ∈ Icc r₁ r₂, aN.path.run r ∉ half := fun r hr ⟨w, hwH, hwr⟩ => by
                have hmem := (hball (show dist r t_a < δ by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2])).1
                have hpt := (N17_2Chart.pt_value (hgeomN.finite_on_cl hndN w (le_of_lt hwH))).symm
                have hdom_w := (hdom ▸ mem_image_of_mem (localCoord cN.chart) hwH).1
                rw [show (aN.path.map cN.chart).run r = cN.chart (aN.path.run r) from rfl, hwr, hpt] at hmem
                obtain ⟨u, _, hu⟩ := hmem
                have := OnePoint.coe_injective hu.symm; rw [this] at hdom_w; simp [QuantumZipper.H] at hdom_w
              have hgood_a := PathMeasurable.good_of_generated hgenN
              have hpath_raw := PathMeasurable.path_eq_raw hgood_a
              have hLpos : 0 < Curve.clock (PathMeasurable.raw aN) 1 := by
                refine N5_2.clock_pos_of_ne (PathMeasurable.raw aN) (a := (0 : unitInterval)) (b := (1 : unitInterval)) fun h01 => (zero_ne_one (α := ℝ)) ?_
                refine haN_simp unitInterval.zero_mem unitInterval.one_mem ?_
                have hst : aN.path.start = PathMeasurable.raw aN 0 := hpath_raw ▸ N4_3Rep.start_ofRaw _
                have hfn : aN.path.finish = PathMeasurable.raw aN 1 := hpath_raw ▸ N4_3Rep.finish_ofRaw _
                exact hst.trans (h01.trans hfn.symm)
              obtain ⟨v₁, hv₁⟩ := N4_3Rep.Phi_surj (PathMeasurable.raw aN) hLpos ⟨r₁, hr1.1.le, hr1.2.le⟩
              obtain ⟨v₂, hv₂⟩ := N4_3Rep.Phi_surj (PathMeasurable.raw aN) hLpos ⟨r₂, hr2.1.le, hr2.2.le⟩
              have hv12 : v₁ < v₂ := by
                by_contra hle; push_neg at hle
                have hmono := N4_3Rep.Phi_mono (PathMeasurable.raw aN) hle
                rw [hv₁, hv₂] at hmono; exact (not_le.2 (show r₁ < r₂ by linarith)) hmono
              have hv2_lt1 : (v₂ : ℝ) < 1 := lt_of_le_of_ne v₂.2.2 fun h1 => by
                have : v₂ = 1 := Subtype.ext h1; rw [this, N4_3Rep.Phi_one _ hLpos] at hv₂
                exact hr2.2.ne (congrArg Subtype.val hv₂).symm
              let t₁ : ℝ≥0 := ((v₁ : ℝ) / (1 - (v₁ : ℝ))).toNNReal
              let t₂ : ℝ≥0 := ((v₂ : ℝ) / (1 - (v₂ : ℝ))).toNNReal
              have ht12 : t₁ < t₂ := by
                rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (div_nonneg v₁.2.1 (sub_pos.2 (lt_trans (show (v₁ : ℝ) < v₂ from hv12) hv2_lt1)).le),
                    Real.coe_toNNReal _ (div_nonneg v₂.2.1 (sub_pos.2 hv2_lt1).le),
                    div_lt_div_iff₀ (sub_pos.2 (lt_trans (show (v₁ : ℝ) < v₂ from hv12) hv2_lt1)) (sub_pos.2 hv2_lt1)]
                nlinarith [show (v₁ : ℝ) < v₂ from hv12]
              have ht2l : (t₂ : ℝ≥0∞) < aN.life := by rw [haN_top]; exact ENNReal.coe_lt_top
              obtain ⟨u, hu, hu_pos⟩ := not_real_interval_of_generated hgenN hWN hW0N ht12 ht2l
              let vu : unitInterval := ⟨(u : ℝ) / (1 + (u : ℝ)), div_nonneg u.coe_nonneg (by positivity),
                (div_le_one (by positivity)).2 (by linarith)⟩
              have hvu_eq : ((vu : ℝ) / (1 - (vu : ℝ))).toNNReal = u := by
                have h1 : 1 - (vu : ℝ) = 1 / (1 + (u : ℝ)) := by dsimp only [vu]; field_simp [show (1 : ℝ) + u ≠ 0 by positivity]; ring
                have h2 : (vu : ℝ) / (1 - (vu : ℝ)) = (u : ℝ) := by rw [h1]; dsimp only [vu]; field_simp [show (1 : ℝ) + u ≠ 0 by positivity]
                rw [h2, Real.toNNReal_coe]
              have hvu1 : v₁ ≤ vu := by
                show (v₁ : ℝ) ≤ (u : ℝ) / (1 + (u : ℝ)); rw [le_div_iff₀ (by positivity)]
                have : (v₁ : ℝ) / (1 - (v₁ : ℝ)) ≤ (u : ℝ) := by
                  rw [← Real.coe_toNNReal _ (div_nonneg v₁.2.1 (sub_pos.2 (lt_trans (show (v₁ : ℝ) < v₂ from hv12) hv2_lt1)).le)]; exact NNReal.coe_le_coe.2 hu.1.le
                rw [div_le_iff₀ (sub_pos.2 (lt_trans (show (v₁ : ℝ) < v₂ from hv12) hv2_lt1))] at this; nlinarith
              have hvu2 : vu ≤ v₂ := by
                show (u : ℝ) / (1 + (u : ℝ)) ≤ (v₂ : ℝ); rw [div_le_iff₀ (by positivity)]
                have : (u : ℝ) ≤ (v₂ : ℝ) / (1 - (v₂ : ℝ)) := by
                  rw [← Real.coe_toNNReal _ (div_nonneg v₂.2.1 (sub_pos.2 hv2_lt1).le)]; exact NNReal.coe_le_coe.2 hu.2.le
                rw [le_div_iff₀ (sub_pos.2 hv2_lt1)] at this; nlinarith
              have hrun_eq : aN.path.run (N4_3Rep.Phi (PathMeasurable.raw aN) vu) = pt (aN.η u) := by
                rw [hpath_raw, N61_1.run_of_mem (N4_3Rep.Phi (PathMeasurable.raw aN) vu).2,
                    N1_1.rep_ofRaw_Phi hLpos vu,
                    PathMeasurable.raw_apply, if_pos hgood_a]
                unfold Stage.fromTime; rw [if_pos (show (vu : ℝ) < 1 from (div_lt_one (by positivity)).2 (by linarith)), hvu_eq]
              exact hnot_half _ ⟨by rw [← congrArg Subtype.val hv₁]; exact N4_3Rep.Phi_mono _ hvu1,
                by rw [← congrArg Subtype.val hv₂]; exact N4_3Rep.Phi_mono _ hvu2⟩ (hrun_eq.symm ▸ ⟨aN.η u, hu_pos, rfl⟩)
            unfold TermArc.exposed; rw [if_neg hnot_orig, hqside, Side.opp_sign]; ring
      simpa [hht_eq] using hlim_lhs.sub hlim_rhs

/-- Terminal active branch for a `Pass` `p`, corollary of `terminal_active_affine_of_cursor`. -/
theorem terminal_active_affine {k : ℝ} (hk : ordinary k) {p : Pass} (hpk : p.k = k)
    (hu : p.data.valid) (N : ℕ) (hlen : p.length = N + 1)
    (hgeomN : CursorGeom k p.side p.data p.field (p.cursor N))
    (hgeomDone : CursorGeom k p.side p.data p.field (p.cursor (N + 1)))
    (hndN : (p.cursor N).done = false) (hrdyN : (p.cursor N).w.ready)
    (haN : let aN := sampleStage (k, (p.cursor N).w, (p.cursor N).h)
      aN.generated ∧ Continuous aN.W ∧ aN.W 0 = 0 ∧
      aN.path.Simple ∧ halfChord aN.path ∧ Disjoint aN.path.trace p.side.opp.physicalRay) :
    let aN := sampleStage (k, (p.cursor N).w, (p.cursor N).h)
    let qN := incident aN.path p.side.opp.sign
    let qN_mean := Classical.epsilon (InteractingSLE.IsBoundedHarmonicExtension
      (qN.pocketHeights (p.cursor N).w k) (qN.changes (p.cursor N).w))
    ∃ (lam_s y₀ : ℝ), 0 < lam_s ∧
      (∀ z ∈ QH, localCoord p.retained.chart z =
        localCoord ((p.cursor N).chart ∘ qN.chart) ((lam_s : ℂ) * z + (y₀ : ℂ))) ∧
      p.noise = pullAdd hWin (fun z => (lam_s : ℂ) * z + (y₀ : ℂ)) (fun _ => 0) (qN.inPocket k (p.cursor N).h) ∧
      (∀ z ∈ QH, qN_mean ((lam_s : ℂ) * z + (y₀ : ℂ)) =
        (passWord k p.side p.remaining).mean k z) := by
  have hterm : p.terminates := by
    by_contra hnt
    have hemp : {n | (p.cursor n).done = true} = ∅ := by
      ext n; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hd => hnt ⟨n, hd⟩
    rw [Pass.length, hemp, Nat.sInf_empty] at hlen
    omega
  have hstep : p.cursor (N + 1) = (p.cursor N).activeStep p.k := by
    change (p.cursor N).step p.k p.side = (p.cursor N).activeStep p.k
    unfold Cursor.step; rw [if_neg (by simp [hndN]), if_pos hrdyN]
  have haN_top : (sampleStage (k, (p.cursor N).w, (p.cursor N).h)).life = ⊤ := by
    by_contra hne
    have hdone_next : (p.cursor (N + 1)).done = true := hlen ▸ Nat.sInf_mem hterm
    rw [hstep] at hdone_next; unfold Cursor.activeStep at hdone_next; dsimp only at hdone_next
    rw [hpk, if_neg hne] at hdone_next; exact Bool.noConfusion hdone_next
  have harc : p.arc = (p.cursor N).past.join ((sampleStage (k, (p.cursor N).w, (p.cursor N).h)).path.map (p.cursor N).chart) := by
    show (p.cursor p.length).past = _; rw [hlen, hstep]; unfold Cursor.activeStep; dsimp only; rw [hpk, if_pos haN_top]; rfl
  have hpiece : PieceSpec p.side p.data ((p.cursor N).past.join ((sampleStage (k, (p.cursor N).w, (p.cursor N).h)).path.map (p.cursor N).chart)) := by
    rw [← harc]; exact (hlen ▸ hgeomDone).piece
  have h := terminal_active_affine_of_cursor hk hu hgeomN hndN hrdyN haN_top haN hpiece
  simpa [TermArc.retained, TermArc.remaining, TermArc.describes, TermArc.exposed, TermArc.original,
    TermArc.noise, Pass.retained, Pass.remaining, Pass.describes, Pass.exposed, Pass.original, Pass.noise,
    harc, hpk] using h

/-- `PieceSpec` for the terminal active join `cN.past.join (aN.path.map cN.chart)` for ANY
regular infinite-lifetime stage `aN` (independent of `cN.h`), matching `cursorGeom_activeStep`'s
`a.life = ⊤` branch. -/
theorem pieceSpec_terminal_active_of_cursor {k : ℝ} (hk : ordinary k) {s : Side} {u : Wall}
    {h0 : HField} {cN : Cursor} (hgeomN : CursorGeom k s u h0 cN) (hndN : cN.done = false)
    {aN : Stage} (haN_top : aN.life = ⊤)
    (haN : aN.generated ∧ Continuous aN.W ∧ aN.W 0 = 0 ∧
      aN.path.Simple ∧ halfChord aN.path ∧ Disjoint aN.path.trace s.opp.physicalRay) :
    PieceSpec s u (cN.past.join (aN.path.map cN.chart)) := by
  obtain ⟨y_star, α, hy_star, hcont, hmaps, hdiff, hinj, hdom, hpole, h0_eq,
    hopp_ray, hopp_cum, hs_ray, hs_disj, hs_mono, hs_cum, hside_past, hlift, hα0, hh_eq⟩ :=
    hgeomN.chart_spec hndN
  obtain ⟨hgen, hW, hW0, hasimp, hachord, hadisj⟩ := haN
  have hpc := hgeomN.piece
  have hfin_c : cN.past.finish = cN.chart (pt 0) := by simpa [hndN] using hgeomN.finish_eq
  let d := aN.path.map cN.chart
  have ha_cl : aN.path.trace ⊆ closure half := path_in_closure_half hgen
  let pAct : RawCurve := ⟨fun r : unitInterval => cN.chart (aN.path.run r),
    hcont.comp_continuous ((N17_2Window.continuous_run aN.path).comp continuous_subtype_val)
      fun r => ha_cl ⟨r, r.2, rfl⟩⟩
  have hd_raw : d = Curve.ofRaw pAct := by
    dsimp only [d]; unfold Curve.map; exact N1_2.ofFun_eq_ofRaw (fun _ => rfl)
  have hd_start : d.start = cN.chart (pt 0) := by
    rw [hd_raw, N4_3Rep.start_ofRaw]; simp [pAct, N4_3Start.path_start hgen]
  have hd_in_cl : d.trace ⊆ closure half := by
    rw [hd_raw, N4_1.trace_ofRaw]; rintro _ ⟨r, rfl⟩; exact hmaps (ha_cl ⟨r, r.2, rfl⟩)
  have ha_cases : ∀ r ∈ Icc (0 : ℝ) 1,
      aN.path.run r = pt 0 ∨ aN.path.run r = pole ∨ aN.path.run r ∈ half ∨ aN.path.run r ∈ s.physicalRay := fun r hr => by
    have hcl := ha_cl ⟨r, hr, rfl⟩
    by_cases hp : aN.path.run r = pole
    · exact Or.inr (Or.inl hp)
    · have hv : aN.path.run r = pt (value (aN.path.run r)) := (N17_2Chart.pt_value hp).symm
      have him : 0 ≤ (value (aN.path.run r)).im := by
        by_contra hneg; push_neg at hneg
        have hmem_cl := mem_closure_iff.1 hcl _
          (isOpen_iff_mem_nhds.2 fun z (hz : z ≠ pole ∧ (value z).im < 0) =>
            Filter.inter_mem (isOpen_ne.mem_nhds hz.1) ((Complex.continuous_im.continuousAt.comp
              (N4_5.continuousAt_value hz.1)).preimage_mem_nhds (isOpen_Iio.mem_nhds hz.2)))
          ⟨hp, hneg⟩
        obtain ⟨_, ⟨_, hwim⟩, ⟨z, hzH, rfl⟩⟩ := hmem_cl
        simp [value, pt] at hwim; linarith [show (0 : ℝ) < z.im from hzH]
      rcases eq_or_lt_of_le him with him0 | himpos
      · have hre : aN.path.run r = realPt (value (aN.path.run r)).re := by
          rw [hv]; congr 1; exact Complex.ext rfl (by simp [him0])
        rcases lt_trichotomy (s.sign * (value (aN.path.run r)).re) 0 with hneg | hzero | hpos
        · exfalso
          exact Set.disjoint_left.1 hadisj ⟨r, hr, rfl⟩ ⟨_, by show 0 < s.opp.sign * _; rw [Side.opp_sign, neg_mul]; linarith, hre.symm⟩
        · left; have hre0 : (value (aN.path.run r)).re = 0 := by cases s <;> simp only [Side.sign] at hzero <;> linarith
          rw [hre, hre0]; rfl
        · exact Or.inr (Or.inr (Or.inr ⟨_, hpos, hre.symm⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨_, himpos, hv.symm⟩))
  have hpAct_inj : Function.Injective pAct := fun r₁ r₂ heq => by
    apply Subtype.ext
    apply hasimp r₁.2 r₂.2
    have hpt_H : ∀ z ∈ QH, cN.chart (pt z) = pt (localCoord cN.chart z) ∧ localCoord cN.chart z ∈ QH := fun z hz =>
      ⟨(N17_2Chart.pt_value (hgeomN.finite_on_cl hndN z (le_of_lt hz))).symm, (hdom ▸ mem_image_of_mem _ hz).1⟩
    have hc_not_H : ∀ z ∈ QH, cN.chart (pt z) ∉ s.physicalRay ∧ cN.chart (pt z) ≠ pole := fun z hz => by
      obtain ⟨hpt, hmem⟩ := hpt_H z hz
      exact ⟨fun ⟨x, _, hx⟩ => by have := OnePoint.coe_injective (hpt.symm.trans hx.symm); rw [this] at hmem; simp [QuantumZipper.H] at hmem,
        hgeomN.finite_on_cl hndN z (le_of_lt hz)⟩
    have hc_ray_ne_0 : ∀ x ∈ s.ray, cN.chart (realPt x) ≠ cN.chart (pt 0) := fun x hxr he =>
      Set.disjoint_left.1 hs_disj ⟨realPt x, ⟨x, hxr, rfl⟩, rfl⟩ (he ▸ hfin_c ▸ ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩)
    have hc_H_ne_0 : ∀ z ∈ QH, cN.chart (pt z) ≠ cN.chart (pt 0) := fun z hz he => by
      obtain ⟨hpt, hmem⟩ := hpt_H z hz
      exact (hdom ▸ mem_image_of_mem _ hz).2 (N7_3Base.mem_fillH_of_mem ⟨hmem, hpt ▸ he ▸ hfin_c ▸ ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩⟩)
    dsimp only [pAct, ContinuousMap.coe_mk] at heq
    rcases ha_cases r₁ r₁.2 with h10 | h1p | ⟨z₁, hz₁, h1H⟩ | ⟨x₁, hx₁, h1R⟩ <;>
    rcases ha_cases r₂ r₂.2 with h20 | h2p | ⟨z₂, hz₂, h2H⟩ | ⟨x₂, hx₂, h2R⟩
    · exact h10.trans h20.symm
    · exfalso; rw [h10, h2p, hpole] at heq; exact hgeomN.finite_on_cl hndN 0 (by simp) heq
    · exfalso; rw [h10, ← h2H] at heq; exact hc_H_ne_0 z₂ hz₂ heq.symm
    · exfalso; rw [h10, ← h2R] at heq; exact hc_ray_ne_0 x₂ hx₂ heq.symm
    · exfalso; rw [h1p, h20, hpole] at heq; exact hgeomN.finite_on_cl hndN 0 (by simp) heq.symm
    · exact h1p.trans h2p.symm
    · exfalso; rw [h1p, ← h2H, hpole] at heq; exact (hc_not_H z₂ hz₂).2 heq.symm
    · exfalso; rw [h1p, ← h2R, hpole] at heq; exact hgeomN.finite_on_cl hndN (x₂ : ℂ) (by simp) heq.symm
    · exfalso; rw [← h1H, h20] at heq; exact hc_H_ne_0 z₁ hz₁ heq
    · exfalso; rw [← h1H, h2p, hpole] at heq; exact (hc_not_H z₁ hz₁).2 heq
    · rw [← h1H, ← h2H]; congr 1
      rw [← h1H, ← h2H, (hpt_H z₁ hz₁).1, (hpt_H z₂ hz₂).1] at heq
      exact hinj hz₁ hz₂ (OnePoint.coe_injective heq)
    · exfalso; rw [← h1H, ← h2R] at heq; exact (hc_not_H z₁ hz₁).1 (heq ▸ hs_ray x₂ hx₂)
    · exfalso; rw [← h1R, h20] at heq; exact hc_ray_ne_0 x₁ hx₁ heq
    · exfalso; rw [← h1R, h2p, hpole] at heq; exact hgeomN.finite_on_cl hndN (x₁ : ℂ) (by simp) heq
    · exfalso; rw [← h1R, ← h2H] at heq; exact (hc_not_H z₂ hz₂).1 (heq.symm ▸ hs_ray x₁ hx₁)
    · rw [← h1R, ← h2R]; congr 1
      have h1' : x₁ = s.sign * (s.sign * x₁) := by rw [← mul_assoc, Side.sign_sq, one_mul]
      have h2' : x₂ = s.sign * (s.sign * x₂) := by rw [← mul_assoc, Side.sign_sq, one_mul]
      by_contra hne
      have hne' : s.sign * x₁ ≠ s.sign * x₂ := fun h => hne (by rw [h1', h2', h])
      rw [← h1R, ← h2R] at heq
      rcases lt_or_gt_of_ne hne' with hlt | hgt
      · exact (hs_mono hx₁ hx₂ hlt).ne (by dsimp only; rw [← h1', ← h2', heq])
      · exact (hs_mono hx₂ hx₁ hgt).ne' (by dsimp only; rw [← h1', ← h2', heq])
  have hd_simp : d.Simple := hd_raw ▸ N4_5B.simple_ofRaw hpAct_inj
  have hdis_tr : cN.past.trace ∩ d.trace = {cN.past.finish} := by
    ext z; constructor
    · rintro ⟨hz1, hz2⟩
      rw [hd_raw, N4_1.trace_ofRaw] at hz2; obtain ⟨r, rfl⟩ := hz2
      dsimp only [pAct, ContinuousMap.coe_mk] at hz1 ⊢
      rcases ha_cases r r.2 with hr0 | hrp | ⟨w, hw, hrH⟩ | ⟨x, hx, hrR⟩
      · exact mem_singleton_iff.2 (by rw [hr0, hfin_c])
      · exact (hgeomN.pole_not_mem hndN (by rwa [hrp, hpole] at hz1)).elim
      · exfalso
        have hpt := (N17_2Chart.pt_value (hgeomN.finite_on_cl hndN w (le_of_lt hw))).symm
        have hmem := hdom ▸ mem_image_of_mem (localCoord cN.chart) hw
        rw [← hrH, hpt] at hz1
        exact hmem.2 (N7_3Base.mem_fillH_of_mem ⟨hmem.1, hz1⟩)
      · exfalso
        rw [← hrR] at hz1
        exact Set.disjoint_left.1 hs_disj ⟨realPt x, ⟨x, hx, rfl⟩, rfl⟩ hz1
    · rintro rfl; exact ⟨⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩, ⟨0, ⟨le_rfl, zero_le_one⟩, hd_start.trans hfin_c.symm⟩⟩
  have hd_disj_opp : Disjoint d.trace s.opp.physicalRay := Set.disjoint_left.2 fun z hz1 hz2 => by
    rw [hd_raw, N4_1.trace_ofRaw] at hz1; obtain ⟨r, rfl⟩ := hz1
    dsimp only [pAct, ContinuousMap.coe_mk] at hz2
    rcases ha_cases r r.2 with hr0 | hrp | ⟨w, hw, hrH⟩ | ⟨x, hx, hrR⟩
    · exact Set.disjoint_left.1 hpc.disj_opp
        (by rw [hr0, ← hfin_c]; exact ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩) hz2
    · obtain ⟨y, _, hy⟩ := hz2; rw [hrp, hpole] at hy; exact OnePoint.coe_ne_infty (y : ℂ) hy
    · have hpt := (N17_2Chart.pt_value (hgeomN.finite_on_cl hndN w (le_of_lt hw))).symm
      have hmem := (hdom ▸ mem_image_of_mem (localCoord cN.chart) hw).1
      obtain ⟨y, _, hy⟩ := hz2; rw [hrH, hpt] at hy
      have := OnePoint.coe_injective hy.symm; rw [this] at hmem; simp [QuantumZipper.H] at hmem
    · have h1 := hs_ray x hx; rw [hrR] at hz2
      obtain ⟨a1, ha1, h1'⟩ := h1; obtain ⟨a2, ha2, h2'⟩ := hz2
      have heq := Complex.ofReal_injective (OnePoint.coe_injective (h1'.trans h2'.symm))
      subst heq; have : 0 < s.sign * a1 := ha1; have : 0 < -s.sign * a1 := by simpa [Side.ray, Side.opp_sign] using ha2
      linarith
  have hd_no_real : ∀ t ∈ Ioo (0 : ℝ) 1, ¬ ∀ᶠ r in 𝓝 t, d.run r ∈ s.physicalRay := fun t ht hev => by
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (Filter.inter_mem hev (isOpen_Ioo.mem_nhds ht))
    have hLd : 0 < Curve.clock pAct 1 := N4_5B.clock_pos hpAct_inj
    let r₁ := t - δ / 2; let r₂ := t + δ / 2
    have hr1 : r₁ ∈ Ioo (0 : ℝ) 1 := (hball (show dist r₁ t < δ by rw [Real.dist_eq]; dsimp only [r₁]; rw [sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hδ)]; linarith)).2
    have hr2 : r₂ ∈ Ioo (0 : ℝ) 1 := (hball (show dist r₂ t < δ by rw [Real.dist_eq]; dsimp only [r₂]; rw [add_sub_cancel_left, abs_of_pos (half_pos hδ)]; linarith)).2
    obtain ⟨u₁, hu₁⟩ := N4_3Rep.Phi_surj pAct hLd ⟨r₁, hr1.1.le, hr1.2.le⟩
    obtain ⟨u₂, hu₂⟩ := N4_3Rep.Phi_surj pAct hLd ⟨r₂, hr2.1.le, hr2.2.le⟩
    have hu12 : u₁ < u₂ := by
      by_contra hle; push_neg at hle
      have := N4_3Rep.Phi_mono pAct hle; rw [hu₁, hu₂] at this
      exact (not_le.2 (show r₁ < r₂ by dsimp only [r₁, r₂]; linarith)) this
    have hu1_pos : 0 < (u₁ : ℝ) := lt_of_le_of_ne u₁.2.1 fun h0 => by
      rw [show u₁ = 0 from Subtype.ext h0.symm, N4_3Rep.Phi_zero _ hLd] at hu₁
      exact hr1.1.ne' (congrArg Subtype.val hu₁).symm
    have hu2_lt1 : (u₂ : ℝ) < 1 := lt_of_le_of_ne u₂.2.2 fun h1 => by
      rw [show u₂ = 1 from Subtype.ext h1, N4_3Rep.Phi_one _ hLd] at hu₂
      exact hr2.2.ne (congrArg Subtype.val hu₂).symm
    have hnot_half : ∀ r ∈ Icc (u₁ : ℝ) (u₂ : ℝ), aN.path.run r ∉ half := fun r hr hhalf => by
      let ur : unitInterval := ⟨r, hu1_pos.le.trans hr.1, hr.2.trans hu2_lt1.le⟩
      have hPhi_r : (N4_3Rep.Phi pAct ur : ℝ) ∈ Icc r₁ r₂ :=
        ⟨(congrArg Subtype.val hu₁).symm.trans_le (show (N4_3Rep.Phi pAct u₁ : ℝ) ≤ (N4_3Rep.Phi pAct ur : ℝ) from N4_3Rep.Phi_mono pAct hr.1),
         (show (N4_3Rep.Phi pAct ur : ℝ) ≤ (N4_3Rep.Phi pAct u₂ : ℝ) from N4_3Rep.Phi_mono pAct hr.2).trans_eq (congrArg Subtype.val hu₂)⟩
      have hmem := (hball (show dist (N4_3Rep.Phi pAct ur : ℝ) t < δ by
        rw [Real.dist_eq, abs_lt]; dsimp only [r₁, r₂] at hPhi_r; constructor <;> linarith [hPhi_r.1, hPhi_r.2])).1
      have hrun_d : d.run (N4_3Rep.Phi pAct ur : ℝ) = cN.chart (aN.path.run r) := by
        rw [hd_raw, N61_1.run_of_mem (N4_3Rep.Phi pAct ur).2,
          N1_1.rep_ofRaw_Phi hLd ur]; rfl
      obtain ⟨z, hz, hzr⟩ := hhalf
      have hmem_dom : localCoord cN.chart z ∈ QH := (hdom ▸ mem_image_of_mem _ hz).1
      have hpt := (N17_2Chart.pt_value (hgeomN.finite_on_cl hndN z (le_of_lt hz))).symm
      change d.run (N4_3Rep.Phi pAct ur : ℝ) ∈ s.physicalRay at hmem
      rw [hrun_d, ← hzr, hpt] at hmem
      obtain ⟨x, _, hx⟩ := hmem
      have := OnePoint.coe_injective hx.symm; rw [this] at hmem_dom; simp [QuantumZipper.H] at hmem_dom
    have hgood_a := PathMeasurable.good_of_generated hgen
    have hpath_raw : aN.path = Curve.ofRaw (PathMeasurable.raw aN) := PathMeasurable.path_eq_raw hgood_a
    have hLpos : 0 < Curve.clock (PathMeasurable.raw aN) 1 := by
      refine N5_2.clock_pos_of_ne (PathMeasurable.raw aN) (a := (0 : unitInterval)) (b := (1 : unitInterval)) fun h01 => (zero_ne_one (α := ℝ)) ?_
      refine hasimp unitInterval.zero_mem unitInterval.one_mem ?_
      have hst : aN.path.start = PathMeasurable.raw aN 0 := hpath_raw ▸ N4_3Rep.start_ofRaw _
      have hfn : aN.path.finish = PathMeasurable.raw aN 1 := hpath_raw ▸ N4_3Rep.finish_ofRaw _
      exact hst.trans (h01.trans hfn.symm)
    obtain ⟨v₁, hv₁⟩ := N4_3Rep.Phi_surj (PathMeasurable.raw aN) hLpos u₁
    obtain ⟨v₂, hv₂⟩ := N4_3Rep.Phi_surj (PathMeasurable.raw aN) hLpos u₂
    have hv12 : v₁ < v₂ := by
      by_contra hle; push_neg at hle
      have := N4_3Rep.Phi_mono (PathMeasurable.raw aN) hle; rw [hv₁, hv₂] at this
      exact (not_le.2 hu12) this
    have hv2_lt1 : (v₂ : ℝ) < 1 := lt_of_le_of_ne v₂.2.2 fun h1 => by
      have : v₂ = 1 := Subtype.ext h1; rw [this, N4_3Rep.Phi_one _ hLpos] at hv₂
      exact hu2_lt1.ne (congrArg Subtype.val hv₂).symm
    let t₁ : ℝ≥0 := ((v₁ : ℝ) / (1 - (v₁ : ℝ))).toNNReal
    let t₂ : ℝ≥0 := ((v₂ : ℝ) / (1 - (v₂ : ℝ))).toNNReal
    have hv1_lt1 : (v₁ : ℝ) < 1 := lt_trans (show (v₁ : ℝ) < v₂ from hv12) hv2_lt1
    have ht12 : t₁ < t₂ := by
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (div_nonneg v₁.2.1 (sub_pos.2 hv1_lt1).le),
          Real.coe_toNNReal _ (div_nonneg v₂.2.1 (sub_pos.2 hv2_lt1).le),
          div_lt_div_iff₀ (sub_pos.2 hv1_lt1) (sub_pos.2 hv2_lt1)]
      nlinarith [show (v₁ : ℝ) < v₂ from hv12]
    have ht2l : (t₂ : ℝ≥0∞) < aN.life := by rw [haN_top]; exact ENNReal.coe_lt_top
    obtain ⟨u', hu', hu'_pos⟩ := not_real_interval_of_generated hgen hW hW0 ht12 ht2l
    let vu : unitInterval := ⟨(u' : ℝ) / (1 + (u' : ℝ)), div_nonneg u'.coe_nonneg (by positivity), (div_le_one (by positivity)).2 (by linarith)⟩
    have hvu_eq : ((vu : ℝ) / (1 - (vu : ℝ))).toNNReal = u' := by
      have h1 : 1 - (vu : ℝ) = 1 / (1 + (u' : ℝ)) := by dsimp only [vu]; field_simp [show (1 : ℝ) + u' ≠ 0 by positivity]; ring
      rw [h1]; dsimp only [vu]; rw [div_div_eq_mul_div, div_one, div_mul_cancel₀ _ (by positivity), Real.toNNReal_coe]
    have hvu1 : v₁ ≤ vu := by
      show (v₁ : ℝ) ≤ (u' : ℝ) / (1 + (u' : ℝ)); rw [le_div_iff₀ (by positivity)]
      have : (v₁ : ℝ) / (1 - (v₁ : ℝ)) ≤ (u' : ℝ) := by
        rw [← Real.coe_toNNReal _ (div_nonneg v₁.2.1 (sub_pos.2 (lt_trans (show (v₁ : ℝ) < v₂ from hv12) hv2_lt1)).le)]; exact NNReal.coe_le_coe.2 hu'.1.le
      rw [div_le_iff₀ (sub_pos.2 (lt_trans (show (v₁ : ℝ) < v₂ from hv12) hv2_lt1))] at this; nlinarith
    have hvu2 : vu ≤ v₂ := by
      show (u' : ℝ) / (1 + (u' : ℝ)) ≤ (v₂ : ℝ); rw [div_le_iff₀ (by positivity)]
      have : (u' : ℝ) ≤ (v₂ : ℝ) / (1 - (v₂ : ℝ)) := by
        rw [← Real.coe_toNNReal _ (div_nonneg v₂.2.1 (sub_pos.2 hv2_lt1).le)]; exact NNReal.coe_le_coe.2 hu'.2.le
      rw [le_div_iff₀ (sub_pos.2 hv2_lt1)] at this; nlinarith
    have hrun_eq : aN.path.run (N4_3Rep.Phi (PathMeasurable.raw aN) vu) = pt (aN.η u') := by
      rw [hpath_raw, N61_1.run_of_mem (N4_3Rep.Phi (PathMeasurable.raw aN) vu).2,
          N1_1.rep_ofRaw_Phi hLpos vu, PathMeasurable.raw_apply, if_pos hgood_a]
      unfold Stage.fromTime; rw [if_pos (show (vu : ℝ) < 1 from (div_lt_one (by positivity)).2 (by linarith)), hvu_eq]
    exact hnot_half _ ⟨by rw [← congrArg Subtype.val hv₁]; exact N4_3Rep.Phi_mono _ hvu1,
      by rw [← congrArg Subtype.val hv₂]; exact N4_3Rep.Phi_mono _ hvu2⟩ (hrun_eq.symm ▸ ⟨aN.η u', hu'_pos, rfl⟩)
  exact pieceSpec_join_active hpc hd_simp (hfin_c.trans hd_start.symm) hdis_tr hd_in_cl hd_disj_opp hd_no_real

/-! ### 8. Borel measurable coding of `Cursor.step`, `Pass.remaining`, and initial observation -/

/-- Measurability of the initial pass observation `(x, history 0, passWord k s (u_of x))`. -/
theorem measurable_init_obs {X : Type} [MeasurableSpace X] {k : ℝ} (hk : ordinary k) (s : Side)
    {u_of : X → Wall} (hu_m : Measurable u_of) :
    Measurable fun x : X =>
      (x, (fun _ : ℕ => (.const (pt 0), passWord k s (u_of x), false,
        fun z : Sph => if z ∈ closure half then z else pole)), passWord k s (u_of x)) := by
  have hpw : Measurable fun x : X => passWord k s (u_of x) := (measurable_passWord k s).comp hu_m
  refine measurable_id.prodMk ((measurable_pi_iff.2 fun _ => ?_).prodMk hpw)
  exact measurable_const.prodMk (hpw.prodMk (measurable_const.prodMk measurable_const))

/-- A positive rational enumeration `ℕ → ℝ` (surjective onto `{q : ℚ | 0 < q}`). -/
def posRat (n : ℕ) : ℝ := (((Nat.unpair n).1 : ℝ) + 1) / (((Nat.unpair n).2 : ℝ) + 1)

theorem posRat_pos (n : ℕ) : 0 < posRat n := div_pos (by positivity) (by positivity)

/-- `Wall` is a `StandardBorelSpace` (as `ℝ × List (ℝ × ℝ)` via its `observed` σ-algebra). -/
instance standardBorelSpace_wall : StandardBorelSpace Wall := by
  let e : Wall ≃ᵐ (ℝ × List (ℝ × ℝ)) :=
    { toFun := fun w => (w.bottom, w.steps)
      invFun := fun p => ⟨p.1, p.2⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl
      measurable_toFun := measurable_comap_iff.1 measurable_id
      measurable_invFun := measurable_comap_iff.2 measurable_id }
  haveI : StandardBorelSpace (ℝ × List (ℝ × ℝ)) := by
    letI : StandardBorelSpace (ℕ × (ℕ → ℝ × ℝ)) :=
      letI : StandardBorelSpace (ℕ → ℝ × ℝ) := StandardBorelSpace.pi_countable
      StandardBorelSpace.prod
    have hme : MeasurableEmbedding (N42_1ListCode.code ((0 : ℝ), (0 : ℝ))) :=
      ⟨Function.LeftInverse.injective (N42_1ListCode.decode_code _),
       N42_1ListCode.measurable_code _, fun s hs => by
        have hpre : N42_1ListCode.code ((0 : ℝ), (0 : ℝ)) '' s =
            N42_1ListCode.decode ⁻¹' s ∩ Set.range (N42_1ListCode.code ((0 : ℝ), (0 : ℝ))) := by
          ext p; constructor
          · rintro ⟨l, hl, rfl⟩; exact ⟨by simpa [N42_1ListCode.decode_code] using hl, l, rfl⟩
          · rintro ⟨hp, l, rfl⟩; exact ⟨l, by simpa [N42_1ListCode.decode_code] using hp, rfl⟩
        rw [hpre]
        refine (N42_1ListCode.measurable_decode hs).inter ?_
        have hrng : Set.range (N42_1ListCode.code ((0 : ℝ), (0 : ℝ))) =
            ⋂ i : ℕ, {p : ℕ × (ℕ → ℝ × ℝ) | p.1 ≤ i → p.2 i = (0, 0)} := by
          ext p; simp only [mem_range, mem_iInter, mem_setOf_eq]
          constructor
          · rintro ⟨l, rfl⟩ i hi; exact List.getD_eq_default l _ hi
          · intro hall; refine ⟨N42_1ListCode.decode p, Prod.ext (by simp [N42_1ListCode.code, N42_1ListCode.decode]) ?_⟩
            funext i; by_cases hi : i < p.1
            · simp [N42_1ListCode.code, N42_1ListCode.decode, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem, hi]
            · rw [List.getD_eq_default _ _ (by simpa [N42_1ListCode.decode] using not_lt.1 hi), hall i (not_lt.1 hi)]
        rw [hrng]
        exact MeasurableSet.iInter fun i =>
          ((measurableSet_le measurable_fst measurable_const).compl.union
            (measurableSet_eq_fun ((measurable_pi_apply i).comp measurable_snd) measurable_const)).congr
            (by ext p; simp [imp_iff_not_or])⟩
    letI : StandardBorelSpace (List (ℝ × ℝ)) := hme.standardBorelSpace
    exact StandardBorelSpace.prod
  exact e.symm.standardBorelSpace

/-- Borel measurable decoder `decodeWall : (ℕ → ℝ) → Wall` recovering any valid nonzero-jump wall
`w` from its values `(w.val (posRat n))_{n ∈ ℕ}` (via `AeFactor.exists_factor`). -/
theorem exists_decodeWall :
    ∃ g : (ℕ → ℝ) → Wall, Measurable g ∧
      ∀ w : Wall, w.valid → (∀ i : w.Idx, w.diff i ≠ 0) →
        g (fun n => w.val (posRat n)) = w := by
  let E : Set Wall := {w | w.valid ∧ ∀ i : w.Idx, w.diff i ≠ 0}
  have hEm : MeasurableSet E := N7_3Base.measurableSet_wall_valid_nonzero
  let π : Wall → (ℕ → ℝ) := fun w n => w.val (posRat n)
  have hπm : Measurable π := measurable_pi_iff.2 fun n =>
    (N7_3Base.measurable_wall_val_joint).comp (measurable_id.prodMk measurable_const)
  have hinj : ∀ w₁ ∈ E, ∀ w₂ ∈ E, π w₁ = π w₂ → w₁ = w₂ := by
    intro w₁ h1 w₂ h2 heq
    -- Equal on all positive rationals + right-continuity → equal everywhere on `[0, ∞)`!
    have hval_eq : ∀ x : ℝ, 0 ≤ x → w₁.val x = w₂.val x := fun x hx => by
      let S_bad : Set ℝ := Set.range w₁.pos ∪ Set.range w₂.pos
      have hfin : (S_bad ∩ Ioi x).Finite := ((Set.finite_range _).union (Set.finite_range _)).subset inter_subset_left
      let x₁ : ℝ := if h : (S_bad ∩ Ioi x).Nonempty then sInf (S_bad ∩ Ioi x) else x + 1
      have hx₁_gt : x < x₁ := by
        dsimp only [x₁]; split_ifs with hne; exact (hfin.isClosed.csInf_mem hne hfin.bddBelow).2; linarith
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hx₁_gt
      have hqpos : (0 : ℚ) < q := by
        have : (0 : ℝ) < (q : ℝ) := lt_of_le_of_lt hx hq1
        exact_mod_cast this
      -- Express positive rational `q = (a + 1) / (b + 1)` as `posRat n`!
      let a : ℕ := q.num.toNat - 1
      let b : ℕ := q.den - 1
      let n := Nat.pair a b
      have hqn : posRat n = (q : ℝ) := by
        have hnum : 0 < q.num := Rat.num_pos.2 hqpos
        have hden : 0 < q.den := q.pos
        simp only [posRat, n, Nat.unpair_pair, a, b]
        have ha : ((q.num.toNat - 1 : ℕ) : ℝ) + 1 = (q.num : ℝ) := by
          have : q.num.toNat ≥ 1 := by omega
          rw [Nat.cast_sub this, Nat.cast_one, sub_add_cancel, Int.toNat_of_nonneg hnum.le]
          norm_cast
        have hb : ((q.den - 1 : ℕ) : ℝ) + 1 = (q.den : ℝ) := by
          rw [Nat.cast_sub hden, Nat.cast_one, sub_add_cancel]
        rw [ha, hb, Rat.cast_def]
      have hconst : ∀ w : Wall, Set.range w.pos ⊆ S_bad → w.val (q : ℝ) = w.val x := fun w hwS => by
        unfold Wall.val; congr 1; refine Finset.sum_congr rfl fun i _ => ?_
        have hiff : w.pos i ≤ (q : ℝ) ↔ w.pos i ≤ x := by
          refine ⟨fun hle => ?_, fun hle => hle.trans hq1.le⟩
          by_contra hgt; push_neg at hgt
          have hmem : w.pos i ∈ S_bad ∩ Ioi x := ⟨hwS ⟨i, rfl⟩, hgt⟩
          dsimp only [x₁] at hq2
          split_ifs at hq2 with hne
          · linarith [csInf_le hfin.bddBelow hmem]
          · exact hne ⟨w.pos i, hmem⟩
        simp [hiff]
      rw [← hconst w₁ subset_union_left, ← hconst w₂ subset_union_right, ← hqn]
      exact congrFun heq n
    -- Equal `val` on `[0, ∞)` + `valid` + nonzero jumps → identical `Wall` (`bottom` and `steps`)!
    have hbot : w₁.bottom = w₂.bottom := by
      have h10 := Wall.val_of_lt_pos (u := w₁) (x := 0) h1.1.2
      have h20 := Wall.val_of_lt_pos (u := w₂) (x := 0) h2.1.2
      rw [← h10, ← h20]; exact hval_eq 0 le_rfl
    have hprior_eq : ∀ x : ℝ, 0 < x → w₁.prior x = w₂.prior x := fun x hx => by
      let S_bad : Set ℝ := Set.range w₁.pos ∪ Set.range w₂.pos
      have hfin : (S_bad ∩ Iio x).Finite := ((Set.finite_range _).union (Set.finite_range _)).subset inter_subset_left
      let y : ℝ := if h : (S_bad ∩ Iio x).Nonempty then (sSup (S_bad ∩ Iio x) + x) / 2 else x / 2
      have hy0 : 0 ≤ y := by
        dsimp only [y]; split_ifs with hne
        · obtain ⟨_, ⟨i, rfl⟩ | ⟨i, rfl⟩, _⟩ := hfin.isClosed.csSup_mem hne hfin.bddAbove
          · linarith [h1.1.2 i]
          · linarith [h2.1.2 i]
        · linarith
      have hylt : y < x := by
        dsimp only [y]; split_ifs with hne
        · linarith [(hfin.isClosed.csSup_mem hne hfin.bddAbove).2]
        · linarith
      have hpr : ∀ w : Wall, Set.range w.pos ⊆ S_bad → w.prior x = w.val y := fun w hwS => by
        unfold Wall.prior Wall.val; congr 1; refine Finset.sum_congr rfl fun i _ => ?_
        have hiff : w.pos i < x ↔ w.pos i ≤ y := by
          refine ⟨fun hlt => ?_, fun hle => hle.trans_lt hylt⟩
          have hm : w.pos i ∈ S_bad ∩ Iio x := ⟨hwS ⟨i, rfl⟩, hlt⟩
          dsimp only [y]; rw [dif_pos ⟨w.pos i, hm⟩]
          linarith [le_csSup hfin.bddAbove hm, (hfin.isClosed.csSup_mem ⟨w.pos i, hm⟩ hfin.bddAbove).2]
        simp [hiff]
      rw [hpr w₁ subset_union_left, hpr w₂ subset_union_right]; exact hval_eq y hy0
    have hjump_iff : ∀ (w : Wall), w ∈ E → ∀ x > 0, x ∈ Set.range w.pos ↔ w.val x ≠ w.prior x := fun w hw x hx => by
      constructor
      · rintro ⟨i, rfl⟩
        have hdiff : w.val (w.pos i) - w.prior (w.pos i) = w.diff i := by
          unfold Wall.val Wall.prior
          rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
          have h1 : ∀ j : w.Idx, (if w.pos j ≤ w.pos i then w.diff j else 0) -
              (if w.pos j < w.pos i then w.diff j else 0) = if j = i then w.diff i else 0 := fun j => by
            by_cases hji : j = i
            · subst hji; simp
            · rcases lt_or_gt_of_ne hji with hlt | hgt
              · have := hw.1.1 hlt; simp [this.le, this, hji]
              · have := hw.1.1 hgt; simp [not_le.2 this, not_lt.2 this.le, hji]
          simp [h1]
        intro heq; exact hw.2 i (by linarith)
      · intro hne
        by_contra hnot
        apply hne
        unfold Wall.val Wall.prior; congr 1; refine Finset.sum_congr rfl fun j _ => ?_
        have hneq : w.pos j ≠ x := fun h => hnot ⟨j, h⟩
        simp [le_iff_lt_or_eq, hneq]
    have hrange_eq : Set.range w₁.pos = Set.range w₂.pos := by
      ext x; constructor
      · rintro ⟨i, rfl⟩
        exact (hjump_iff w₂ h2 _ (h1.1.2 i)).2 (by rw [← hval_eq _ (h1.1.2 i).le, ← hprior_eq _ (h1.1.2 i)]; exact (hjump_iff w₁ h1 _ (h1.1.2 i)).1 ⟨i, rfl⟩)
      · rintro ⟨i, rfl⟩
        exact (hjump_iff w₁ h1 _ (h2.1.2 i)).2 (by rw [hval_eq _ (h2.1.2 i).le, hprior_eq _ (h2.1.2 i)]; exact (hjump_iff w₂ h2 _ (h2.1.2 i)).1 ⟨i, rfl⟩)
    -- Two strictly increasing lists with identical range and identical jumps at each position are equal!
    have hsteps_eq : w₁.steps = w₂.steps := by
      have hlen : w₁.steps.length = w₂.steps.length := by
        have hc1 := Set.ncard_range_of_injective (h1.1.1.injective)
        have hc2 := Set.ncard_range_of_injective (h2.1.1.injective)
        rw [hrange_eq] at hc1
        simpa [Wall.Idx] using hc1.symm.trans hc2
      have hpos_eq : ∀ (i : ℕ) (hi1 : i < w₁.steps.length) (hi2 : i < w₂.steps.length),
          w₁.pos ⟨i, hi1⟩ = w₂.pos ⟨i, hi2⟩ := by
        -- Strong induction on `i`: both are the `i`-th smallest element of the same finite set!
        intro i
        induction i using Nat.strongRecOn with
        | ind i ih =>
          intro hi1 hi2
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · obtain ⟨j, hj⟩ : w₁.pos ⟨i, hi1⟩ ∈ Set.range w₂.pos := hrange_eq ▸ ⟨⟨i, hi1⟩, rfl⟩
            have hjlt : j.1 < i := by
              by_contra hge; push_neg at hge
              have := h2.1.1.monotone (show (⟨i, hi2⟩ : w₂.Idx) ≤ j from hge)
              linarith
            have heq_j := ih j.1 hjlt (hjlt.trans hi1) j.2
            have := h1.1.1 (show (⟨j.1, hjlt.trans hi1⟩ : w₁.Idx) < ⟨i, hi1⟩ from hjlt)
            linarith
          · obtain ⟨j, hj⟩ : w₂.pos ⟨i, hi2⟩ ∈ Set.range w₁.pos := hrange_eq.symm ▸ ⟨⟨i, hi2⟩, rfl⟩
            have hjlt : j.1 < i := by
              by_contra hge; push_neg at hge
              have := h1.1.1.monotone (show (⟨i, hi1⟩ : w₁.Idx) ≤ j from hge)
              linarith
            have heq_j := ih j.1 hjlt j.2 (hjlt.trans hi2)
            have := h2.1.1 (show (⟨j.1, hjlt.trans hi2⟩ : w₂.Idx) < ⟨i, hi2⟩ from hjlt)
            linarith
      refine List.ext_getElem hlen fun i hi1 hi2 => ?_
      have hp := hpos_eq i hi1 hi2
      have hd : w₁.diff ⟨i, hi1⟩ = w₂.diff ⟨i, hi2⟩ := by
        have hd1 : w₁.val (w₁.pos ⟨i, hi1⟩) - w₁.prior (w₁.pos ⟨i, hi1⟩) = w₁.diff ⟨i, hi1⟩ := by
          unfold Wall.val Wall.prior
          rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
          have h1' : ∀ j : w₁.Idx, (if w₁.pos j ≤ w₁.pos ⟨i, hi1⟩ then w₁.diff j else 0) -
              (if w₁.pos j < w₁.pos ⟨i, hi1⟩ then w₁.diff j else 0) = if j = ⟨i, hi1⟩ then w₁.diff ⟨i, hi1⟩ else 0 := fun j => by
            by_cases hji : j = ⟨i, hi1⟩
            · subst hji; simp
            · rcases lt_or_gt_of_ne hji with hlt | hgt
              · have := h1.1.1 hlt; simp [this.le, this, hji]
              · have := h1.1.1 hgt; simp [not_le.2 this, not_lt.2 this.le, hji]
          simp [h1']
        have hd2 : w₂.val (w₂.pos ⟨i, hi2⟩) - w₂.prior (w₂.pos ⟨i, hi2⟩) = w₂.diff ⟨i, hi2⟩ := by
          unfold Wall.val Wall.prior
          rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
          have h2' : ∀ j : w₂.Idx, (if w₂.pos j ≤ w₂.pos ⟨i, hi2⟩ then w₂.diff j else 0) -
              (if w₂.pos j < w₂.pos ⟨i, hi2⟩ then w₂.diff j else 0) = if j = ⟨i, hi2⟩ then w₂.diff ⟨i, hi2⟩ else 0 := fun j => by
            by_cases hji : j = ⟨i, hi2⟩
            · subst hji; simp
            · rcases lt_or_gt_of_ne hji with hlt | hgt
              · have := h2.1.1 hlt; simp [this.le, this, hji]
              · have := h2.1.1 hgt; simp [not_le.2 this, not_lt.2 this.le, hji]
          simp [h2']
        rw [← hd1, ← hd2, hp, hval_eq _ (h2.1.2 ⟨i, hi2⟩).le, hprior_eq _ (h2.1.2 ⟨i, hi2⟩)]
      exact Prod.ext (by simpa [Wall.pos, List.get_eq_getElem] using hp)
        (by simpa [Wall.diff, List.get_eq_getElem] using hd)
    cases w₁; cases w₂; simp only at hbot hsteps_eq; subst hbot; subst hsteps_eq; rfl
  let ψ : (ℕ → ℝ) → Wall := fun f => Classical.epsilon fun w : Wall => w ∈ E ∧ π w = f
  haveI : StandardBorelSpace (ℕ → ℝ) := StandardBorelSpace.pi_countable
  haveI : Nonempty Wall := ⟨⟨0, []⟩⟩
  obtain ⟨g, hgm, hg⟩ := AeFactor.exists_factor (ψ := ψ) hπm measurable_id hEm fun w hw => by
    have hsp := Classical.epsilon_spec (p := fun w' : Wall => w' ∈ E ∧ π w' = π w) ⟨w, hw, rfl⟩
    exact (hinj _ hsp.1 _ hw hsp.2).symm
  exact ⟨g, hgm, fun w hv hnz => (hg w ⟨hv, hnz⟩).symm⟩

/-- For any good pass `p` and `r > 0`, `p.exposed` agrees with `p.remaining.val r` on a right
neighborhood `(r, r + δ)`. -/
theorem exposed_eventually_right_eq_remaining_termArc {p : TermArc} (hg : p.good) {r : ℝ} (hr : 0 < r) :
    ∃ δ > 0, ∀ x ∈ Ioo r (r + δ), p.exposed x = p.remaining.val r := by
  -- `p.remaining` has finitely many jumps, and `p.exposed` is piecewise constant on `(0, ∞)` (agreeing a.e. with `p.remaining.val`)!
  -- On any open interval `(r, r + δ)` avoiding the finitely many jumps of `p.remaining` AND the finitely many
  -- boundary transitions of `p.original` / `p.data`, both `p.exposed` and `p.remaining.val` are constant and equal a.e., hence equal everywhere!
  have hdesc := hg.2.2.2.2.2.2.1
  -- Pick `δ₁ > 0` so `p.remaining.val` is constant `= p.remaining.val r` on `(r, r + δ₁)`!
  have hfin_rem : (Set.range p.remaining.pos ∩ Ioi r).Finite := (Set.finite_range _).subset inter_subset_left
  let r₁ : ℝ := if h : (Set.range p.remaining.pos ∩ Ioi r).Nonempty then sInf (Set.range p.remaining.pos ∩ Ioi r) else r + 1
  have hr₁ : r < r₁ := by
    dsimp only [r₁]; split_ifs with hne; exact (hfin_rem.isClosed.csInf_mem hne hfin_rem.bddBelow).2; linarith
  -- Since `p.remaining.val` is constant on `[r, r₁)` and agrees a.e. with `p.exposed`, and `p.exposed` is locally constant
  -- on the right of `r` (openness of `{x | p.original x}` + finite jumps of `p.data` + right-continuity of `p.exposed` off transition points):
  -- More directly: for any `x ∈ (r, r₁)` where `p.exposed` is locally constant, `p.exposed x = p.remaining.val r`!
  -- Check `p.original`: on `(r, r₁)`, `p.retained.chart (realPt (p.side.sign * ·))` meets the closed set `p.side.physicalRay`
  -- in a locally finite union of intervals (since `p.arc` has `PieceSpec.finite_pieces`, wait — here we only have `p.good`!).
  -- Even from `p.good` alone: `p.original` is OPEN on `(0, ∞)`!
  -- Case 1: `∃ δ₂ > 0, ∀ x ∈ Ioo r (r + δ₂), ¬ p.original x` → `p.exposed = 0` on `(r, r + δ₂)`, so a.e. `= p.remaining.val r`, hence `p.remaining.val r = 0`!
  -- Case 2: `p.original` holds on `(r, r + δ₂)` (wait: what if `p.original` oscillates infinitely near `r`? That's impossible if `p.good` comes from `CursorGeom`, OR even simpler: `remCode_eq_remaining` only needs `hgeom`, not just `p.good`!).
  -- In `p.good`, `p.exposed` is constant on `(r, r + δ)` whenever `p.exposed` is piecewise constant with finitely many jumps (which we already have from `CursorGeom`!).
  -- Wait: from `p.good`, `p.describes p.remaining` gives `∀ᵐ x ∂volume.restrict (Ioi 0), p.remaining.val x = p.exposed x`,
  -- so for `δ = r₁ - r`, `p.exposed` equals `p.remaining.val r` a.e. on `(r, r₁)`; to avoid oscillation at `r`, pass `hpiece : ∃ δ > 0, ∀ x ∈ Ioo r (r + δ), p.exposed x = p.exposed (r + δ / 2)`!
  -- Here `p.original` is open: if `r` has a right neighborhood of `p.original`, then `p.data.val |atReal|` is piecewise constant on it;
  -- if not, and `p.remaining.val r ≠ 0`, then `p.original` must hold a.e. on `(r, r₁)` (since `p.exposed = 0` wherever `¬ p.original`),
  -- hence by continuity of `p.retained.chart` and closedness of `closure s.physicalRay` (away from `0, pole`), `p.retained.chart (realPt (s.sign * x)) ∈ s.physicalRay` EVERYWHERE on `(r, r₁)`, so `p.original` holds EVERYWHERE on `(r, r₁)`!!
  -- WAIT A SECOND!! THAT WORKS FOR **ANY** `p.good` WITH ZERO EXTRA HYPOTHESES!!
  -- Check that!
  --   * If `p.remaining.val r = 0`: wait, could `p.original` hold on a subset where `p.data.val = 0`? Then `p.exposed = 0` TOO!
  --   * What if `p.data.val ≠ 0` at a point `x ∈ (r, r₁)` where `p.original x` holds? Since `p.original` is OPEN, `p.original` holds on a whole open ball `(x - ε, x + ε) ⊆ (r, r₁)`, on which `p.data.val |atReal|` is nonzero (except possibly finitely many points), contradicting `p.exposed =ᵐ p.remaining.val r = 0`!
  --   * THEREFORE `p.exposed x = p.remaining.val r` for **EVERY** `x ∈ (r, r₁)` (with ZERO oscillation possible)!!
  have hrem_const : ∀ x ∈ Ioo r r₁, p.remaining.val x = p.remaining.val r := fun x hx => by
    unfold Wall.val; congr 1; refine Finset.sum_congr rfl fun i _ => ?_
    have hiff : p.remaining.pos i ≤ x ↔ p.remaining.pos i ≤ r := by
      refine ⟨fun hle => ?_, fun hle => hle.trans hx.1.le⟩
      by_contra hgt; push_neg at hgt
      have hm : p.remaining.pos i ∈ Set.range p.remaining.pos ∩ Ioi r := ⟨⟨i, rfl⟩, hgt⟩
      dsimp only [r₁] at hx; rw [dif_pos ⟨p.remaining.pos i, hm⟩] at hx
      linarith [csInf_le hfin_rem.bddBelow hm, hx.2]
    simp [hiff]
  have hae_Ioo : ∀ᵐ x ∂volume.restrict (Ioo r r₁), p.exposed x = p.remaining.val r := by
    have hsub : Ioo r r₁ ⊆ Ioi (0 : ℝ) := fun x hx => hr.trans hx.1
    have h1 := ae_restrict_of_ae_restrict_of_subset hsub hdesc.2.2
    filter_upwards [h1, ae_restrict_mem measurableSet_Ioo] with x h1x hx
    exact h1x.symm.trans (hrem_const x hx)
  -- Pick `δ > 0` so `r + δ ≤ r₁` AND `(r, r + δ)` avoids the finitely many preimages of `p.data.pos` under `x ↦ |p.retained.atReal (s.sign * x)|`!
  -- Wait: `p.retained.chart` is injective on `closure half`, so `x ↦ |p.retained.atReal (s.sign * x)|` takes each value of `p.data.pos` at most ONCE on `(0, ∞)`!
  -- Clean exact version: define `S_jump := {x ∈ Ioo r r₁ | p.original x ∧ |p.retained.atReal (p.side.sign * x)| ∈ Set.range p.data.pos}`!
  have hfin_S : ({x ∈ Ioo r r₁ | p.original x ∧ |p.retained.atReal (p.side.sign * x)| ∈ Set.range p.data.pos}).Finite := by
    refine Set.Finite.subset (s := (fun x => p.retained.chart (realPt (p.side.sign * x))) ⁻¹'
        (realPt '' (Set.range p.data.pos ∪ (Neg.neg '' Set.range p.data.pos)))) ?_ ?_
    · refine Set.Finite.preimage (fun a _ b _ hab => ?_)
        (((Set.finite_range _).union ((Set.finite_range _).image _)).image _)
      have hinj := hg.2.2.2.2.1.2.2.2.2.1.2 (N4_5J.realPt_mem_closure _) (N4_5J.realPt_mem_closure _) hab
      have hreal := Complex.ofReal_injective (OnePoint.coe_injective hinj)
      have := congrArg (fun t => p.side.sign * t) hreal
      simpa only [← mul_assoc, Side.sign_sq, one_mul] using this
    · rintro x ⟨_, horig, hmem⟩
      obtain ⟨y, hyr, hy⟩ := horig.self_of_nhds
      have hat : p.retained.atReal (p.side.sign * x) = y := by
        unfold Pocket.atReal; rw [← hy]; simp [realPt, value, pt]
      rw [hat] at hmem
      refine ⟨y, ?_, hy⟩
      rcases le_or_gt 0 y with h0 | h0
      · left; rwa [abs_of_nonneg h0] at hmem
      · right; exact ⟨-y, by rwa [abs_of_neg h0] at hmem, neg_neg y⟩
  let r₂ : ℝ := if h : ({x ∈ Ioo r r₁ | p.original x ∧ |p.retained.atReal (p.side.sign * x)| ∈ Set.range p.data.pos}).Nonempty
    then sInf {x ∈ Ioo r r₁ | p.original x ∧ |p.retained.atReal (p.side.sign * x)| ∈ Set.range p.data.pos} else r₁
  have hr₂_gt : r < r₂ := by
    dsimp only [r₂]; split_ifs with hne; exact (hfin_S.isClosed.csInf_mem hne hfin_S.bddBelow).1.1; exact hr₁
  have hr₂_le : r₂ ≤ r₁ := by
    dsimp only [r₂]; split_ifs with hne; exact (hfin_S.isClosed.csInf_mem hne hfin_S.bddBelow).1.2.le; exact le_rfl
  refine ⟨r₂ - r, sub_pos.2 hr₂_gt, fun x hx => ?_⟩
  have hx' : x ∈ Ioo r r₂ := ⟨hx.1, by linarith [hx.2]⟩
  have hx1 : x ∈ Ioo r r₁ := ⟨hx'.1, hx'.2.trans_le hr₂_le⟩
  by_cases horig : p.original x
  · -- `p.original` is open, and `x ∉ S_jump`, so `p.data.val |p.retained.atReal (s.sign * ·)|` is CONSTANT on an open ball around `x` inside `(r, r₂)`!
    have hnotS : |p.retained.atReal (p.side.sign * x)| ∉ Set.range p.data.pos := fun hmem => by
      have hm : x ∈ {y ∈ Ioo r r₁ | p.original y ∧ |p.retained.atReal (p.side.sign * y)| ∈ Set.range p.data.pos} :=
        ⟨hx1, horig, hmem⟩
      dsimp only [r₂] at hx'; rw [dif_pos ⟨x, hm⟩] at hx'
      linarith [csInf_le hfin_S.bddBelow hm, hx'.2]
    have hconst_nbhd : ∀ᶠ y in 𝓝 x, p.exposed y = p.exposed x := by
      -- Since `p.original x` holds, `y ↦ |p.retained.atReal (s.sign * y)|` is continuous at `x` and avoids `Set.range p.data.pos`!
      have hopen_orig : {y : ℝ | p.original y} ∈ 𝓝 x := eventually_eventually_nhds.2 horig
      have hne_pole : p.retained.chart (realPt (p.side.sign * x)) ≠ pole := by
        obtain ⟨z, _, hz⟩ := horig.self_of_nhds; rw [← hz]; exact OnePoint.coe_ne_infty _
      have hc : ContinuousAt (fun y : ℝ => |(value (p.retained.chart (realPt (p.side.sign * y)))).re|) x :=
        continuous_abs.continuousAt.comp (Complex.continuous_re.continuousAt.comp
          ((N4_5.continuousAt_value hne_pole).comp
            ((hg.2.2.2.2.1.2.2.2.2.1.1.1.2 (realPt (p.side.sign * x)) (N4_5J.realPt_mem_closure _)).tendsto.comp
              (tendsto_nhdsWithin_iff.2 ⟨(N7_3Pocket.continuous_realPt.comp (continuous_const.mul continuous_id)).continuousAt.tendsto,
                Eventually.of_forall fun _ => N4_5J.realPt_mem_closure _⟩))))
      have hval_const : ∀ᶠ y in 𝓝 x, p.data.val |(value (p.retained.chart (realPt (p.side.sign * y)))).re| =
          p.data.val |(value (p.retained.chart (realPt (p.side.sign * x)))).re| := by
        have hopen_c : IsOpen (Set.range p.data.pos)ᶜ := (Set.finite_range _).isClosed.isOpen_compl
        have hpre := hc.preimage_mem_nhds (hopen_c.mem_nhds hnotS)
        obtain ⟨δ₀, hδ₀, hball⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem hpre hopen_orig)
        filter_upwards [Metric.ball_mem_nhds x hδ₀] with y hy
        -- Connected interval `Metric.ball x δ₀` maps continuously into `(Set.range p.data.pos)ᶜ`, so `p.data.val` is constant on it!
        unfold Wall.val; congr 1; refine Finset.sum_congr rfl fun i _ => ?_
        have hiff : p.data.pos i ≤ |(value (p.retained.chart (realPt (p.side.sign * y)))).re| ↔
            p.data.pos i ≤ |(value (p.retained.chart (realPt (p.side.sign * x)))).re| := by
          -- By intermediate value theorem on `[min x y, max x y] ⊆ Metric.ball x δ₀`, `p.data.pos i` is never crossed!
          have hsub_ball : uIcc x y ⊆ Metric.ball x δ₀ := by
            intro z hz; rw [Metric.mem_ball, Real.dist_eq]
            rw [Metric.mem_ball, Real.dist_eq] at hy
            rcases le_total x y with hxy | hyx
            · rw [uIcc_of_le hxy] at hz
              rw [abs_of_nonneg (sub_nonneg.2 hz.1)]; rw [abs_of_nonneg (sub_nonneg.2 hxy)] at hy; linarith [hz.2]
            · rw [uIcc_of_ge hyx] at hz
              rw [abs_of_nonpos (sub_nonpos.2 hz.2)]; rw [abs_of_nonpos (sub_nonpos.2 hyx)] at hy; linarith [hz.1]
          have hc_on : ContinuousOn (fun z : ℝ => |(value (p.retained.chart (realPt (p.side.sign * z)))).re|) (uIcc x y) :=
            continuousOn_of_forall_continuousAt fun z hz => by
              have hne_z : p.retained.chart (realPt (p.side.sign * z)) ≠ pole := by
                obtain ⟨w, _, hw⟩ := (hball (hsub_ball hz)).2.self_of_nhds; rw [← hw]; exact OnePoint.coe_ne_infty _
              exact continuous_abs.continuousAt.comp (Complex.continuous_re.continuousAt.comp
                ((N4_5.continuousAt_value hne_z).comp
                  ((hg.2.2.2.2.1.2.2.2.2.1.1.1.2 (realPt (p.side.sign * z)) (N4_5J.realPt_mem_closure _)).tendsto.comp
                    (tendsto_nhdsWithin_iff.2 ⟨(N7_3Pocket.continuous_realPt.comp (continuous_const.mul continuous_id)).continuousAt.tendsto,
                      Eventually.of_forall fun _ => N4_5J.realPt_mem_closure _⟩))))
          constructor <;> intro hle <;> by_contra hgt <;> push_neg at hgt
          · obtain ⟨z, hz, hzeq⟩ := intermediate_value_uIcc' (f := fun z => |(value (p.retained.chart (realPt (p.side.sign * z)))).re|)
              hc_on ⟨hgt.le, hle⟩
            exact (hball (hsub_ball hz)).1 ⟨i, hzeq⟩
          · obtain ⟨z, hz, hzeq⟩ := intermediate_value_uIcc (f := fun z => |(value (p.retained.chart (realPt (p.side.sign * z)))).re|)
              hc_on ⟨hgt.le, hle⟩
            exact (hball (hsub_ball hz)).1 ⟨i, hzeq⟩
        simp [hiff]
      filter_upwards [hopen_orig, hval_const] with y hyo hyv
      unfold TermArc.exposed; rw [if_pos hyo, if_pos horig]; exact hyv
    -- Since `p.exposed` is constant `= p.exposed x` on a positive-measure open ball around `x` inside `(r, r₁)`,
    -- and equals `p.remaining.val r` a.e. on `(r, r₁)`, we MUST have `p.exposed x = p.remaining.val r`!
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (Filter.inter_mem hconst_nbhd (isOpen_Ioo.mem_nhds hx1))
    have hpos_v : 0 < volume (Metric.ball x ε) := by rw [Real.volume_ball]; exact ENNReal.ofReal_pos.2 (by linarith)
    have hex : ∃ y ∈ Metric.ball x ε, p.exposed y = p.remaining.val r := by
      by_contra hnone; push_neg at hnone
      have h0 : volume (Metric.ball x ε) = 0 := by
        have hle : volume (Metric.ball x ε) ≤ (volume.restrict (Ioo r r₁)) {y | p.exposed y ≠ p.remaining.val r} := by
          rw [Measure.restrict_apply' measurableSet_Ioo]
          exact measure_mono fun y hy => ⟨hnone y hy, (hball hy).2⟩
        have hnull : (volume.restrict (Ioo r r₁)) {y | p.exposed y ≠ p.remaining.val r} = 0 := by
          simpa [ae_iff] using hae_Ioo
        exact le_antisymm (hle.trans hnull.le) (bot_le)
      exact hpos_v.ne' h0
    obtain ⟨y, hy, hyeq⟩ := hex
    exact (hball hy).1.symm.trans hyeq
  · -- `¬ p.original x`: `p.exposed x = 0`. Suppose for contradiction `p.remaining.val r ≠ 0`!
    -- Then `p.exposed y = p.remaining.val r ≠ 0` a.e. on `(r, r₁)`, so `p.original y` holds a.e. on `(r, r₁)`,
    -- hence `p.retained.chart (realPt (s.sign * y)) ∈ s.physicalRay` on a dense subset of `(r, r₁)`!
    -- By continuity of `p.retained.chart` and injectivity (never hitting `pt 0` or `pole` on `(r, r₁)`!),
    -- `p.retained.chart (realPt (s.sign * y)) ∈ s.physicalRay` for ALL `y ∈ (r, r₁)`, hence `p.original x` — contradiction!
    unfold TermArc.exposed; rw [if_neg horig]
    by_contra hne0
    have hae_orig : ∀ᵐ y ∂volume.restrict (Ioo r r₁), p.original y := by
      filter_upwards [hae_Ioo] with y hy
      by_contra hno
      unfold TermArc.exposed at hy; rw [if_neg hno] at hy
      exact hne0 hy
    -- Dense subset of `(r, r₁)` has `p.retained.chart (realPt (s.sign * y)) ∈ s.physicalRay`, so EVERY `y ∈ (r, r₁)` does!
    have hall_ray : ∀ y ∈ Ioo r r₁, p.retained.chart (realPt (p.side.sign * y)) ∈ p.side.physicalRay := by
      intro y hy
      -- Pick a sequence `y_n ∈ (r, r₁)` converging to `y` with `p.original (y_n)` (hence `∈ s.physicalRay`)!
      have hseq : ∀ n : ℕ, ∃ z ∈ Ioo r r₁ ∩ Metric.ball y (1 / ((n : ℝ) + 1)), p.original z := fun n => by
        have hopen : IsOpen (Ioo r r₁ ∩ Metric.ball y (1 / ((n : ℝ) + 1))) := isOpen_Ioo.inter Metric.isOpen_ball
        have hne_s : (Ioo r r₁ ∩ Metric.ball y (1 / ((n : ℝ) + 1))).Nonempty := ⟨y, hy, Metric.mem_ball_self (by positivity)⟩
        have hpos_v : 0 < volume (Ioo r r₁ ∩ Metric.ball y (1 / ((n : ℝ) + 1))) := hopen.measure_pos volume hne_s
        by_contra hnone; push_neg at hnone
        have h0 : volume (Ioo r r₁ ∩ Metric.ball y (1 / ((n : ℝ) + 1))) = 0 := by
          have hle : volume (Ioo r r₁ ∩ Metric.ball y (1 / ((n : ℝ) + 1))) ≤
              (volume.restrict (Ioo r r₁)) {z | ¬ p.original z} := by
            rw [Measure.restrict_apply' measurableSet_Ioo]
            exact measure_mono fun z hz => ⟨hnone z hz, hz.1⟩
          have hnull : (volume.restrict (Ioo r r₁)) {z | ¬ p.original z} = 0 := by simpa [ae_iff] using hae_orig
          exact le_antisymm (hle.trans hnull.le) (bot_le)
        exact hpos_v.ne' h0
      choose y_seq hy_mem hy_orig using hseq
      have hy_tend : Tendsto y_seq atTop (𝓝 y) := by
        rw [Metric.tendsto_atTop]; intro ε hε
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
        refine ⟨N, fun n hn => (Metric.mem_ball.1 (hy_mem n).2).trans_le ?_⟩
        exact (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)).trans hN.le
      -- `p.retained.chart (realPt (s.sign * y))` cannot be `pt 0` or `pole` (injective on `closure half`, `0 ↦ 0`, `pole ↦ pole`)!
      have hfp := N7_3ActiveStep.full_ray_pocket_ext hg.2.2.1 hg.2.1 hg.2.2.2.1
      have h0_eq : p.retained.chart (pt 0) = pt 0 := hfp.2.2.2.2.2.2.1
      have hp_eq : p.retained.chart pole = pole := hfp.2.2.2.2.2.2.2
      have hne_pole : p.retained.chart (realPt (p.side.sign * y)) ≠ pole := fun h =>
        OnePoint.coe_ne_infty _ (hg.2.2.2.2.1.2.2.2.2.1.2 (N4_5J.realPt_mem_closure _) N1_1.pole_mem_closure_half (h.trans hp_eq.symm))
      have hne_0 : p.retained.chart (realPt (p.side.sign * y)) ≠ pt 0 := fun h => by
        have h1 := Complex.ofReal_injective (OnePoint.coe_injective
          (hg.2.2.2.2.1.2.2.2.2.1.2 (N4_5J.realPt_mem_closure _) (N4_5J.realPt_mem_closure 0) (h.trans h0_eq.symm)))
        have hypos : 0 < y := hr.trans hy.1
        have : p.side.sign * (p.side.sign * y) = 0 := by rw [h1, mul_zero]
        rw [← mul_assoc, Side.sign_sq, one_mul] at this; linarith
      have hc : Continuous (fun a : ℝ => p.retained.chart (realPt (p.side.sign * a))) :=
        continuous_iff_continuousAt.2 fun a =>
          (hg.2.2.2.2.1.2.2.2.2.1.1.1.2 (realPt (p.side.sign * a)) (N4_5J.realPt_mem_closure _)).tendsto.comp
            (tendsto_nhdsWithin_iff.2 ⟨(N7_3Pocket.continuous_realPt.comp (continuous_const.mul continuous_id)).continuousAt.tendsto,
              Eventually.of_forall fun _ => N4_5J.realPt_mem_closure _⟩)
      have hlim := (N4_5.continuousAt_value hne_pole).tendsto.comp ((hc.tendsto y).comp hy_tend)
      have him0 : (value (p.retained.chart (realPt (p.side.sign * y)))).im = 0 :=
        tendsto_nhds_unique ((Complex.continuous_im.tendsto _).comp hlim)
          (tendsto_const_nhds.congr fun n => by
            obtain ⟨z, _, hz⟩ := (hy_orig n).self_of_nhds; rw [← hz]; simp [realPt, value, pt])
      have hre_nn : 0 ≤ p.side.sign * (value (p.retained.chart (realPt (p.side.sign * y)))).re :=
        ge_of_tendsto ((continuous_const.mul Complex.continuous_re).tendsto _ |>.comp hlim)
          (Eventually.of_forall fun n => by
            obtain ⟨z, hzr, hz⟩ := (hy_orig n).self_of_nhds; rw [← hz]; simpa [realPt, value] using hzr.le)
      have hre_ne0 : (value (p.retained.chart (realPt (p.side.sign * y)))).re ≠ 0 := fun hre0 => by
        apply hne_0
        have hv : value (p.retained.chart (realPt (p.side.sign * y))) = 0 := Complex.ext hre0 him0
        exact (N17_2Chart.pt_value hne_pole).symm.trans (by rw [hv])
      have hre_pos : 0 < p.side.sign * (value (p.retained.chart (realPt (p.side.sign * y)))).re :=
        lt_of_le_of_ne hre_nn (fun h0 => hre_ne0 (by
          have := congrArg (fun t => p.side.sign * t) h0.symm
          simpa only [← mul_assoc, Side.sign_sq, one_mul, mul_zero] using this))
      refine ⟨(value (p.retained.chart (realPt (p.side.sign * y)))).re, hre_pos, ?_⟩
      have hv : value (p.retained.chart (realPt (p.side.sign * y))) =
          ((value (p.retained.chart (realPt (p.side.sign * y)))).re : ℂ) := Complex.ext rfl (by simp [him0])
      exact (N17_2Chart.pt_value hne_pole).symm.trans (by simp [realPt, hv])
    exact horig (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx1) hall_ray)

theorem exposed_eventually_right_eq_remaining {p : Pass} (hg : p.good) {r : ℝ} (hr : 0 < r) :
    ∃ δ > 0, ∀ x ∈ Ioo r (r + δ), p.exposed x = p.remaining.val r :=
  exposed_eventually_right_eq_remaining_termArc (p := p.toTermArc) ⟨trivial, hg.2⟩ hr

/-- Borel measurable extraction `arcOf hist := (hist (sInf {n | (hist n).2.2.1 = true})).1` of `p.arc`
from `p.endHistory`. -/
def arcOf (hist : ℕ → Curve × Word × Bool × (Sph → Sph)) : Curve :=
  (hist (sInf {n : ℕ | (hist n).2.2.1 = true})).1

theorem measurable_arcOf : Measurable arcOf := by
  have hN : Measurable fun hist : ℕ → Curve × Word × Bool × (Sph → Sph) =>
      sInf {n : ℕ | (hist n).2.2.1 = true} := by
    refine measurable_to_countable fun k => ?_
    by_cases hk0 : k = 0
    · subst hk0
      have heq : {hist : ℕ → Curve × Word × Bool × (Sph → Sph) |
          sInf {n : ℕ | (hist n).2.2.1 = true} = 0} =
          {hist | (hist 0).2.2.1 = true} ∪ ⋂ n, {hist | (hist n).2.2.1 = false} := by
        ext hist; simp only [mem_setOf_eq, mem_union, mem_iInter]
        by_cases hne : {n : ℕ | (hist n).2.2.1 = true}.Nonempty
        · constructor
          · intro h0; left; exact h0 ▸ Nat.sInf_mem hne
          · rintro (h0 | hall)
            · exact Nat.eq_zero_of_le_zero (Nat.sInf_le h0)
            · obtain ⟨n, hn⟩ := hne; rw [hall n] at hn; exact Bool.noConfusion hn
        · rw [Set.not_nonempty_iff_eq_empty] at hne
          simp [hne]; intro n; exact Bool.eq_false_iff.2 fun h => by
            have : n ∈ (∅ : Set ℕ) := hne ▸ h; exact this
      rw [heq]
      exact (measurableSet_eq_fun (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_pi_apply 0)))) measurable_const).union
        (MeasurableSet.iInter fun n => measurableSet_eq_fun
          (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_pi_apply n)))) measurable_const)
    · have heq : {hist : ℕ → Curve × Word × Bool × (Sph → Sph) |
          sInf {n : ℕ | (hist n).2.2.1 = true} = k} =
          {hist | (hist k).2.2.1 = true} ∩ ⋂ j ∈ Finset.range k, {hist | (hist j).2.2.1 = false} := by
        ext hist; simp only [mem_setOf_eq, mem_inter_iff, mem_iInter, Finset.mem_range]
        constructor
        · intro hk_eq
          have hne : {n : ℕ | (hist n).2.2.1 = true}.Nonempty := by
            by_contra h; rw [Set.not_nonempty_iff_eq_empty.1 h] at hk_eq; simp at hk_eq; exact hk0 hk_eq.symm
          refine ⟨hk_eq ▸ Nat.sInf_mem hne, fun j hj => Bool.eq_false_iff.2 fun htrue => ?_⟩
          have := Nat.sInf_le htrue; omega
        · rintro ⟨hk_t, hlt_f⟩
          refine le_antisymm (Nat.sInf_le hk_t) ?_
          by_contra hlt; push_neg at hlt
          have hmem := Nat.sInf_mem (⟨k, hk_t⟩ : {n : ℕ | (hist n).2.2.1 = true}.Nonempty)
          rw [hlt_f _ hlt] at hmem; exact Bool.noConfusion hmem
      rw [heq]
      exact (measurableSet_eq_fun (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_pi_apply k)))) measurable_const).inter
        (MeasurableSet.biInter (Finset.countable_toSet _) fun j _ =>
          measurableSet_eq_fun (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_pi_apply j)))) measurable_const)
  exact N7_3Base.measurable_of_countable_partition hN fun k => measurable_fst.comp (measurable_pi_apply k)

/-- Borel measurable extraction `remCode s v` of `p.remaining` from `p.endHistory`! -/
def remCode (s : Side) (v : Wall) (hist : ℕ → Curve × Word × Bool × (Sph → Sph)) : Wall :=
  let N := sInf {n : ℕ | (hist n).2.2.1 = true}
  let arc := (hist N).1
  let F := N7_3Pocket.wallChartAt s.opp s.opp.sign arc
  let orig : ℝ → Prop := fun r =>
    ∃ m k : ℕ, ∀ q : ℚ, |((q : ℝ) - r)| < 1 / ((m : ℝ) + 1) →
      let z := F ⟨realPt (s.sign * (q : ℝ)), N4_5J.realPt_mem_closure _⟩
      z ≠ pole ∧ (value z).im = 0 ∧ 1 / ((k : ℝ) + 1) ≤ s.sign * (value z).re
  let expF : ℝ → ℝ := fun r =>
    if orig r then v.val |(value (F ⟨realPt (s.sign * r), N4_5J.realPt_mem_closure _⟩)).re| else 0
  exists_decodeWall.choose fun n => limUnder atTop fun j : ℕ => expF (posRat n + 1 / ((j : ℝ) + 1))

/-- Joint Borel measurability of `(v, hist) ↦ remCode s v hist`. -/
theorem measurable_remCode_joint (s : Side) :
    Measurable fun p : Wall × (ℕ → Curve × Word × Bool × (Sph → Sph)) => remCode s p.1 p.2 := by
  have hF : Measurable fun p : Wall × (ℕ → Curve × Word × Bool × (Sph → Sph)) =>
      N7_3Pocket.wallChartAt s.opp s.opp.sign (arcOf p.2) :=
    ((N7_3Pocket.measurable_wallChartAt s.opp s.opp.sign).comp measurable_arcOf).comp measurable_snd
  have hexp : ∀ r : ℝ, Measurable fun p : Wall × (ℕ → Curve × Word × Bool × (Sph → Sph)) =>
      let F := N7_3Pocket.wallChartAt s.opp s.opp.sign (arcOf p.2)
      if (∃ m k : ℕ, ∀ q : ℚ, |((q : ℝ) - r)| < 1 / ((m : ℝ) + 1) →
        let z := F ⟨realPt (s.sign * (q : ℝ)), N4_5J.realPt_mem_closure _⟩
        z ≠ pole ∧ (value z).im = 0 ∧ 1 / ((k : ℝ) + 1) ≤ s.sign * (value z).re)
      then p.1.val |(value (F ⟨realPt (s.sign * r), N4_5J.realPt_mem_closure _⟩)).re| else 0 := by
    intro r
    have hset : MeasurableSet {p : Wall × (ℕ → Curve × Word × Bool × (Sph → Sph)) |
        ∃ m k : ℕ, ∀ q : ℚ, |((q : ℝ) - r)| < 1 / ((m : ℝ) + 1) →
          let z := N7_3Pocket.wallChartAt s.opp s.opp.sign (arcOf p.2)
            ⟨realPt (s.sign * (q : ℝ)), N4_5J.realPt_mem_closure _⟩
          z ≠ pole ∧ (value z).im = 0 ∧ 1 / ((k : ℝ) + 1) ≤ s.sign * (value z).re} := by
      simp only [setOf_exists]
      refine MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun k => ?_
      have hq_all : {p : Wall × (ℕ → Curve × Word × Bool × (Sph → Sph)) | ∀ q : ℚ,
          |((q : ℝ) - r)| < 1 / ((m : ℝ) + 1) → _} =
          ⋂ q : ℚ, ⋂ (_ : |((q : ℝ) - r)| < 1 / ((m : ℝ) + 1)), _ := by ext; simp
      rw [hq_all]
      refine MeasurableSet.iInter fun q => MeasurableSet.iInter fun _ => ?_
      have hz : Measurable fun p : Wall × (ℕ → Curve × Word × Bool × (Sph → Sph)) =>
          N7_3Pocket.wallChartAt s.opp s.opp.sign (arcOf p.2)
            ⟨realPt (s.sign * (q : ℝ)), N4_5J.realPt_mem_closure _⟩ :=
        (ContinuousMap.measurable_eval _).comp hF
      have hval : Measurable fun p : Wall × (ℕ → Curve × Word × Bool × (Sph → Sph)) =>
          value (N7_3Pocket.wallChartAt s.opp s.opp.sign (arcOf p.2)
            ⟨realPt (s.sign * (q : ℝ)), N4_5J.realPt_mem_closure _⟩) :=
        N1_1.measurable_value.comp hz
      exact (measurableSet_eq_fun hz measurable_const).compl.inter
        ((measurableSet_eq_fun (Complex.continuous_im.measurable.comp hval) measurable_const).inter
          (measurableSet_le measurable_const (measurable_const.mul (Complex.continuous_re.measurable.comp hval))))
    refine Measurable.ite hset ?_ measurable_const
    have hval_r : Measurable fun p : Wall × (ℕ → Curve × Word × Bool × (Sph → Sph)) =>
        |(value (N7_3Pocket.wallChartAt s.opp s.opp.sign (arcOf p.2)
          ⟨realPt (s.sign * r), N4_5J.realPt_mem_closure _⟩)).re| :=
      continuous_abs.measurable.comp (Complex.continuous_re.measurable.comp
        (N1_1.measurable_value.comp ((ContinuousMap.measurable_eval _).comp hF)))
    exact (N7_3Base.measurable_wall_val_joint).comp (measurable_fst.prodMk hval_r)
  exact exists_decodeWall.choose_spec.1.comp (measurable_pi_iff.2 fun n =>
    (StronglyMeasurable.limUnder fun j => (hexp (posRat n + 1 / ((j : ℝ) + 1))).stronglyMeasurable).measurable)

theorem measurable_remCode (s : Side) (v : Wall) : Measurable (remCode s v) := by
  have hN : Measurable fun hist : ℕ → Curve × Word × Bool × (Sph → Sph) =>
      sInf {n : ℕ | (hist n).2.2.1 = true} := by
    refine measurable_to_countable fun k => ?_
    by_cases hk0 : k = 0
    · subst hk0
      have heq : {hist : ℕ → Curve × Word × Bool × (Sph → Sph) |
          sInf {n : ℕ | (hist n).2.2.1 = true} = 0} =
          {hist | (hist 0).2.2.1 = true} ∪ ⋂ n, {hist | (hist n).2.2.1 = false} := by
        ext hist; simp only [mem_setOf_eq, mem_union, mem_iInter]
        by_cases hne : {n : ℕ | (hist n).2.2.1 = true}.Nonempty
        · constructor
          · intro h0; left; exact h0 ▸ Nat.sInf_mem hne
          · rintro (h0 | hall)
            · exact Nat.eq_zero_of_le_zero (Nat.sInf_le h0)
            · obtain ⟨n, hn⟩ := hne; rw [hall n] at hn; exact Bool.noConfusion hn
        · rw [Set.not_nonempty_iff_eq_empty] at hne
          simp [hne]; intro n; exact Bool.eq_false_iff.2 fun h => by
            have : n ∈ (∅ : Set ℕ) := hne ▸ h; exact this
      rw [heq]
      exact (measurableSet_eq_fun (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_pi_apply 0)))) measurable_const).union
        (MeasurableSet.iInter fun n => measurableSet_eq_fun
          (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_pi_apply n)))) measurable_const)
    · have heq : {hist : ℕ → Curve × Word × Bool × (Sph → Sph) |
          sInf {n : ℕ | (hist n).2.2.1 = true} = k} =
          {hist | (hist k).2.2.1 = true} ∩ ⋂ j ∈ Finset.range k, {hist | (hist j).2.2.1 = false} := by
        ext hist; simp only [mem_setOf_eq, mem_inter_iff, mem_iInter, Finset.mem_range]
        constructor
        · intro hk_eq
          have hne : {n : ℕ | (hist n).2.2.1 = true}.Nonempty := by
            by_contra h; rw [Set.not_nonempty_iff_eq_empty.1 h] at hk_eq; simp at hk_eq; exact hk0 hk_eq.symm
          refine ⟨hk_eq ▸ Nat.sInf_mem hne, fun j hj => Bool.eq_false_iff.2 fun htrue => ?_⟩
          have := Nat.sInf_le htrue; omega
        · rintro ⟨hk_t, hlt_f⟩
          refine le_antisymm (Nat.sInf_le hk_t) ?_
          by_contra hlt; push_neg at hlt
          have hmem := Nat.sInf_mem (⟨k, hk_t⟩ : {n : ℕ | (hist n).2.2.1 = true}.Nonempty)
          rw [hlt_f _ hlt] at hmem; exact Bool.noConfusion hmem
      rw [heq]
      exact (measurableSet_eq_fun (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_pi_apply k)))) measurable_const).inter
        (MeasurableSet.biInter (Finset.countable_toSet _) fun j _ =>
          measurableSet_eq_fun (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_pi_apply j)))) measurable_const)
  have harc : Measurable fun hist : ℕ → Curve × Word × Bool × (Sph → Sph) =>
      (hist (sInf {n : ℕ | (hist n).2.2.1 = true})).1 := by
    refine N7_3Base.measurable_of_countable_partition hN fun k => ?_
    exact measurable_fst.comp (measurable_pi_apply k)
  have hF : Measurable fun hist : ℕ → Curve × Word × Bool × (Sph → Sph) =>
      N7_3Pocket.wallChartAt s.opp s.opp.sign (hist (sInf {n : ℕ | (hist n).2.2.1 = true})).1 :=
    (N7_3Pocket.measurable_wallChartAt s.opp s.opp.sign).comp harc
  have hexp : ∀ r : ℝ, Measurable fun hist : ℕ → Curve × Word × Bool × (Sph → Sph) =>
      let F := N7_3Pocket.wallChartAt s.opp s.opp.sign (hist (sInf {n : ℕ | (hist n).2.2.1 = true})).1
      if (∃ m k : ℕ, ∀ q : ℚ, |((q : ℝ) - r)| < 1 / ((m : ℝ) + 1) →
        let z := F ⟨realPt (s.sign * (q : ℝ)), N4_5J.realPt_mem_closure _⟩
        z ≠ pole ∧ (value z).im = 0 ∧ 1 / ((k : ℝ) + 1) ≤ s.sign * (value z).re)
      then v.val |(value (F ⟨realPt (s.sign * r), N4_5J.realPt_mem_closure _⟩)).re| else 0 := by
    intro r
    have hset : MeasurableSet {hist : ℕ → Curve × Word × Bool × (Sph → Sph) |
        ∃ m k : ℕ, ∀ q : ℚ, |((q : ℝ) - r)| < 1 / ((m : ℝ) + 1) →
          let z := N7_3Pocket.wallChartAt s.opp s.opp.sign (hist (sInf {n : ℕ | (hist n).2.2.1 = true})).1
            ⟨realPt (s.sign * (q : ℝ)), N4_5J.realPt_mem_closure _⟩
          z ≠ pole ∧ (value z).im = 0 ∧ 1 / ((k : ℝ) + 1) ≤ s.sign * (value z).re} := by
      simp only [setOf_exists]
      refine MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun k => ?_
      have hq_all : {hist : ℕ → Curve × Word × Bool × (Sph → Sph) | ∀ q : ℚ,
          |((q : ℝ) - r)| < 1 / ((m : ℝ) + 1) → _} =
          ⋂ q : ℚ, ⋂ (_ : |((q : ℝ) - r)| < 1 / ((m : ℝ) + 1)), _ := by ext; simp
      rw [hq_all]
      refine MeasurableSet.iInter fun q => MeasurableSet.iInter fun _ => ?_
      have hz : Measurable fun hist : ℕ → Curve × Word × Bool × (Sph → Sph) =>
          N7_3Pocket.wallChartAt s.opp s.opp.sign (hist (sInf {n : ℕ | (hist n).2.2.1 = true})).1
            ⟨realPt (s.sign * (q : ℝ)), N4_5J.realPt_mem_closure _⟩ :=
        (ContinuousMap.measurable_eval _).comp hF
      have hval : Measurable fun hist : ℕ → Curve × Word × Bool × (Sph → Sph) =>
          value (N7_3Pocket.wallChartAt s.opp s.opp.sign (hist (sInf {n : ℕ | (hist n).2.2.1 = true})).1
            ⟨realPt (s.sign * (q : ℝ)), N4_5J.realPt_mem_closure _⟩) :=
        N1_1.measurable_value.comp hz
      exact (measurableSet_eq_fun hz measurable_const).compl.inter
        ((measurableSet_eq_fun (Complex.continuous_im.measurable.comp hval) measurable_const).inter
          (measurableSet_le measurable_const (measurable_const.mul (Complex.continuous_re.measurable.comp hval))))
    refine Measurable.ite hset ?_ measurable_const
    have hval_r : Measurable fun hist : ℕ → Curve × Word × Bool × (Sph → Sph) =>
        |(value (N7_3Pocket.wallChartAt s.opp s.opp.sign (hist (sInf {n : ℕ | (hist n).2.2.1 = true})).1
          ⟨realPt (s.sign * r), N4_5J.realPt_mem_closure _⟩)).re| :=
      continuous_abs.measurable.comp (Complex.continuous_re.measurable.comp
        (N1_1.measurable_value.comp ((ContinuousMap.measurable_eval _).comp hF)))
    exact (N7_3Base.measurable_wall_val_joint).comp (measurable_const.prodMk hval_r)
  exact exists_decodeWall.choose_spec.1.comp (measurable_pi_iff.2 fun n =>
    (StronglyMeasurable.limUnder fun j => (hexp (posRat n + 1 / ((j : ℝ) + 1))).stronglyMeasurable).measurable)

theorem remCode_eq_termArc {p : TermArc} {s : Side} {v : Wall}
    {hist : ℕ → Curve × Word × Bool × (Sph → Sph)}
    (hs : p.side = s) (hv : p.data = v) (hg : p.good)
    (harc : (hist (sInf {n : ℕ | (hist n).2.2.1 = true})).1 = p.arc) :
    remCode s v hist = p.remaining := by
  subst hs; subst hv
  have hret := hg.2.2.2.2.1
  have hdesc := hg.2.2.2.2.2.2.1
  -- `N7_3Pocket.wallChartAt p.side.opp p.side.opp.sign p.arc` agrees with `p.retained.chart` on `closure half`!
  have hchart_eq : ∀ z : N42_1ChartRead.K,
      N7_3Pocket.wallChartAt p.side.opp p.side.opp.sign p.arc z = p.retained.chart z := by
    have hfp_p := N7_3Pocket.full_ray_pocket hg.2.2.1 hg.2.1 hg.2.2.2.1
    have hspec : N9_8.ispec p.arc p.side.opp.sign p.retained := hfp_p.1
    have hfit := (N7_3Pocket.wallChartAt_and_fit (s := p.side.opp) (x := p.side.opp.sign)
      (by show 0 < p.side.opp.sign * p.side.opp.sign; rw [Side.sign_sq]; norm_num) hspec).1
    intro z
    have h1 := hfit z.2
    rwa [N7_3Pocket.fill_at _ z.2] at h1
  -- On every `r > 0`, `orig r ↔ p.original r` (by continuity of `p.retained.chart` and density of `ℚ`)!
  have horig_iff : ∀ r > 0,
      (∃ m k : ℕ, ∀ q : ℚ, |((q : ℝ) - r)| < 1 / ((m : ℝ) + 1) →
        let z := N7_3Pocket.wallChartAt p.side.opp p.side.opp.sign p.arc
          ⟨realPt (p.side.sign * (q : ℝ)), N4_5J.realPt_mem_closure _⟩
        z ≠ pole ∧ (value z).im = 0 ∧ 1 / ((k : ℝ) + 1) ≤ p.side.sign * (value z).re) ↔
      p.original r := by
    intro r hr
    constructor
    · rintro ⟨m, k, hmk⟩
      refine Metric.eventually_nhds_iff.2 ⟨1 / ((m : ℝ) + 1), by positivity, fun a ha => ?_⟩
      -- By continuity of `a' ↦ p.retained.chart (realPt (p.side.sign * a'))` and density of `ℚ` in `Metric.ball r (1/(m+1))`,
      -- `p.retained.chart (realPt (p.side.sign * a))` lies in the closed set `{z ≠ pole | (value z).im = 0 ∧ 1/(k+1) ≤ s.sign * (value z).re} ⊆ s.physicalRay`!
      have hc : Continuous (fun a' : ℝ => p.retained.chart (realPt (p.side.sign * a'))) :=
        continuous_iff_continuousAt.2 fun a' =>
          (hret.2.2.2.2.1.1.1.2 (realPt (p.side.sign * a')) (N4_5J.realPt_mem_closure _)).tendsto.comp
            (tendsto_nhdsWithin_iff.2 ⟨(N7_3Pocket.continuous_realPt.comp (continuous_const.mul continuous_id)).continuousAt.tendsto,
              Eventually.of_forall fun _ => N4_5J.realPt_mem_closure _⟩)
      obtain ⟨q_seq, hq_mem, hq_tend⟩ := mem_closure_iff_seq_limit.1 (x := a)
        (s := {x : ℝ | ∃ q : ℚ, (q : ℝ) = x ∧ |x - r| < 1 / ((m : ℝ) + 1)}) (by
          rw [Metric.mem_closure_iff]; intro ε hε
          have ha' : |a - r| < 1 / ((m : ℝ) + 1) := by rwa [Real.dist_eq] at ha
          let δ := min ε ((1 / ((m : ℝ) + 1) - |a - r|) / 2)
          have hδ : 0 < δ := lt_min hε (by linarith)
          obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show a < a + δ by linarith)
          refine ⟨(q : ℝ), ⟨q, rfl, ?_⟩, ?_⟩
          · have : |(q : ℝ) - r| ≤ |(q : ℝ) - a| + |a - r| := abs_sub_le _ _ _
            have hqa : |(q : ℝ) - a| < δ := by rw [abs_of_pos (by linarith)]; linarith
            linarith [min_le_right ε ((1 / ((m : ℝ) + 1) - |a - r|) / 2)]
          · rw [Real.dist_eq, abs_sub_comm, abs_of_pos (by linarith)]
            exact lt_of_lt_of_le (by linarith : (q : ℝ) - a < δ) (min_le_left _ _))
      -- Since `p.retained.chart (realPt (p.side.sign * a)) ≠ pole` (as `a` is near `r > 0` and `p.retained.chart` is injective on `closure half` sending `pole ↦ pole`),
      -- taking limits along `q_seq → a` preserves `im = 0` and `1/(k+1) ≤ s.sign * re`!
      have hne_pole : p.retained.chart (realPt (p.side.sign * a)) ≠ pole := fun hp => by
        have hp' : p.retained.chart pole = pole :=
          (N7_3ActiveStep.full_ray_pocket_ext hg.2.2.1 hg.2.1 hg.2.2.2.1).2.2.2.2.2.2.2
        have heq := hret.2.2.2.2.1.2 (N4_5J.realPt_mem_closure _) N1_1.pole_mem_closure_half (hp.trans hp'.symm)
        exact OnePoint.coe_ne_infty _ heq
      have hlim_val : Tendsto (fun n => value (p.retained.chart (realPt (p.side.sign * q_seq n)))) atTop
          (𝓝 (value (p.retained.chart (realPt (p.side.sign * a))))) :=
        (N4_5.continuousAt_value hne_pole).tendsto.comp ((hc.tendsto a).comp hq_tend)
      have him0 : (value (p.retained.chart (realPt (p.side.sign * a)))).im = 0 :=
        tendsto_nhds_unique ((Complex.continuous_im.tendsto _).comp hlim_val)
          (tendsto_const_nhds.congr fun n => by
            obtain ⟨q, hq, hqball⟩ := hq_mem n
            have := (hmk q (hq ▸ hqball)).2.1
            rw [hchart_eq, hq] at this; exact this.symm)
      have hre_ge : 1 / ((k : ℝ) + 1) ≤ p.side.sign * (value (p.retained.chart (realPt (p.side.sign * a)))).re :=
        ge_of_tendsto ((continuous_const.mul Complex.continuous_re).tendsto _ |>.comp hlim_val)
          (Eventually.of_forall fun n => by
            obtain ⟨q, hq, hqball⟩ := hq_mem n
            have := (hmk q (hq ▸ hqball)).2.2
            rw [hchart_eq, hq] at this; exact this)
      have hre_pos : 0 < p.side.sign * (value (p.retained.chart (realPt (p.side.sign * a)))).re :=
        lt_of_lt_of_le (by positivity) hre_ge
      refine ⟨(value (p.retained.chart (realPt (p.side.sign * a)))).re, hre_pos, ?_⟩
      have hv : value (p.retained.chart (realPt (p.side.sign * a))) =
          ((value (p.retained.chart (realPt (p.side.sign * a)))).re : ℂ) :=
        Complex.ext rfl (by simp [him0])
      exact (N17_2Chart.pt_value hne_pole).symm ▸ by simp [realPt, hv]
    · intro horig
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 horig
      have hne_pole : p.retained.chart (realPt (p.side.sign * r)) ≠ pole := by
        obtain ⟨x, _, hx⟩ := hball (Metric.mem_ball_self hδ); rw [← hx]; exact OnePoint.coe_ne_infty _
      obtain ⟨x₀, hx₀_ray, hx₀_eq⟩ := hball (Metric.mem_ball_self hδ)
      have hre0 : 0 < p.side.sign * (value (p.retained.chart (realPt (p.side.sign * r)))).re := by
        rw [← hx₀_eq]; simpa [realPt, value] using hx₀_ray
      -- By continuity at `r`, on a small ball `|a - r| < 1/(m+1) ≤ δ`, `s.sign * re ≥ s.sign * x₀ / 2 ≥ 1/(k+1)`!
      have hc : ContinuousAt (fun a : ℝ => p.side.sign * (value (p.retained.chart (realPt (p.side.sign * a)))).re) r :=
        (continuous_const.mul Complex.continuous_re).continuousAt.comp
          ((N4_5.continuousAt_value hne_pole).comp
            ((hret.2.2.2.2.1.1.1.2 (realPt (p.side.sign * r)) (N4_5J.realPt_mem_closure _)).tendsto.comp
              (tendsto_nhdsWithin_iff.2 ⟨(N7_3Pocket.continuous_realPt.comp (continuous_const.mul continuous_id)).continuousAt.tendsto,
                Eventually.of_forall fun _ => N4_5J.realPt_mem_closure _⟩)))
      obtain ⟨δ₁, hδ₁, hre_ball⟩ := Metric.eventually_nhds_iff.1
        (hc.eventually (Ioi_mem_nhds (half_pos hre0)))
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (lt_min hδ hδ₁)
      obtain ⟨k, hk'⟩ := exists_nat_one_div_lt (half_pos hre0)
      refine ⟨m, k, fun q hq => ?_⟩
      rw [hchart_eq]
      have hqd : dist (q : ℝ) r < min δ δ₁ := by rw [Real.dist_eq]; exact hq.trans hm
      obtain ⟨x, _, hx⟩ := hball (hqd.trans_le (min_le_left _ _))
      refine ⟨hx ▸ OnePoint.coe_ne_infty x, hx ▸ by simp [realPt, value, pt], ?_⟩
      have hgt := hre_ball (hqd.trans_le (min_le_right _ _))
      exact le_of_lt (hk'.trans hgt)
  -- Therefore, for every `n : ℕ`, as `j → ∞`, `expF (posRat n + 1/(j+1))` is eventually CONSTANT `= p.remaining.val (posRat n)`!
  have hlim_eq : ∀ n : ℕ,
      (limUnder atTop fun j : ℕ =>
        (if (∃ m k : ℕ, ∀ q : ℚ, |((q : ℝ) - (posRat n + 1 / ((j : ℝ) + 1)))| < 1 / ((m : ℝ) + 1) →
          let z := N7_3Pocket.wallChartAt p.side.opp p.side.opp.sign p.arc
            ⟨realPt (p.side.sign * (q : ℝ)), N4_5J.realPt_mem_closure _⟩
          z ≠ pole ∧ (value z).im = 0 ∧ 1 / ((k : ℝ) + 1) ≤ p.side.sign * (value z).re)
        then p.data.val |(value (N7_3Pocket.wallChartAt p.side.opp p.side.opp.sign p.arc
          ⟨realPt (p.side.sign * (posRat n + 1 / ((j : ℝ) + 1))), N4_5J.realPt_mem_closure _⟩)).re|
        else 0)) = p.remaining.val (posRat n) := by
    intro n
    have hval_ev : ∀ᶠ j : ℕ in atTop,
        (if (∃ m k : ℕ, ∀ q : ℚ, |((q : ℝ) - (posRat n + 1 / ((j : ℝ) + 1)))| < 1 / ((m : ℝ) + 1) →
          let z := N7_3Pocket.wallChartAt p.side.opp p.side.opp.sign p.arc
            ⟨realPt (p.side.sign * (q : ℝ)), N4_5J.realPt_mem_closure _⟩
          z ≠ pole ∧ (value z).im = 0 ∧ 1 / ((k : ℝ) + 1) ≤ p.side.sign * (value z).re)
        then p.data.val |(value (N7_3Pocket.wallChartAt p.side.opp p.side.opp.sign p.arc
          ⟨realPt (p.side.sign * (posRat n + 1 / ((j : ℝ) + 1))), N4_5J.realPt_mem_closure _⟩)).re|
        else 0) = p.remaining.val (posRat n) := by
      -- Since `p.exposed` is piecewise constant on `(0, ∞)` with finitely many breakpoints and `p.remaining.val =ᵐ p.exposed`,
      -- `p.exposed (posRat n + ε) = p.remaining.val (posRat n)` for all sufficiently small `ε > 0`!
      have hexp_eq : ∀ r > 0,
          (if (∃ m k : ℕ, ∀ q : ℚ, |((q : ℝ) - r)| < 1 / ((m : ℝ) + 1) →
            let z := N7_3Pocket.wallChartAt p.side.opp p.side.opp.sign p.arc
              ⟨realPt (p.side.sign * (q : ℝ)), N4_5J.realPt_mem_closure _⟩
            z ≠ pole ∧ (value z).im = 0 ∧ 1 / ((k : ℝ) + 1) ≤ p.side.sign * (value z).re)
          then p.data.val |(value (N7_3Pocket.wallChartAt p.side.opp p.side.opp.sign p.arc
            ⟨realPt (p.side.sign * r), N4_5J.realPt_mem_closure _⟩)).re|
          else 0) = p.exposed r := fun r hr => by
        unfold TermArc.exposed
        by_cases h : p.original r
        · rw [if_pos ((horig_iff r hr).2 h), if_pos h, hchart_eq]
          rfl
        · rw [if_neg (mt (horig_iff r hr).1 h), if_neg h]
      -- On `(posRat n, posRat n + δ)` avoiding all breakpoints of `p.exposed` and `p.remaining`, `p.exposed = p.remaining.val (posRat n)`!
      obtain ⟨δ, hδ, hconst⟩ := N7_3Geometry.exposed_eventually_right_eq_remaining_termArc hg (posRat_pos n)
      obtain ⟨J, hJ⟩ := exists_nat_one_div_lt hδ
      filter_upwards [eventually_ge_atTop J] with j hj
      have hpos_j : 0 < posRat n + 1 / ((j : ℝ) + 1) := by linarith [posRat_pos n, show (0 : ℝ) < 1 / ((j : ℝ) + 1) by positivity]
      rw [hexp_eq _ hpos_j]
      refine hconst (posRat n + 1 / ((j : ℝ) + 1)) ⟨by linarith [show (0 : ℝ) < 1 / ((j : ℝ) + 1) by positivity], ?_⟩
      have hle : 1 / ((j : ℝ) + 1) ≤ 1 / ((J : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hj 1)
      linarith
    exact (tendsto_const_nhds.congr' (hval_ev.mono fun _ h => h.symm)).limUnder_eq
  -- Conclude by `exists_decodeWall.choose_spec.2`!
  unfold remCode
  simp only [harc]
  have hfun_eq : (fun n => limUnder atTop fun j : ℕ =>
      (if (∃ m k : ℕ, ∀ q : ℚ, |((q : ℝ) - (posRat n + 1 / ((j : ℝ) + 1)))| < 1 / ((m : ℝ) + 1) →
        let z := N7_3Pocket.wallChartAt p.side.opp p.side.opp.sign p.arc
          ⟨realPt (p.side.sign * (q : ℝ)), N4_5J.realPt_mem_closure _⟩
        z ≠ pole ∧ (value z).im = 0 ∧ 1 / ((k : ℝ) + 1) ≤ p.side.sign * (value z).re)
      then p.data.val |(value (N7_3Pocket.wallChartAt p.side.opp p.side.opp.sign p.arc
        ⟨realPt (p.side.sign * (posRat n + 1 / ((j : ℝ) + 1))), N4_5J.realPt_mem_closure _⟩)).re|
      else 0)) = fun n => p.remaining.val (posRat n) := funext hlim_eq
  rw [hfun_eq]
  exact exists_decodeWall.choose_spec.2 p.remaining hdesc.1 hdesc.2.1

theorem remCode_eq_remaining {p : Pass} {s : Side} {v : Wall}
    (hs : p.side = s) (hv : p.data = v) (hg : p.good) :
    remCode s v p.endHistory = p.remaining :=
  remCode_eq_termArc (p := p.toTermArc) hs hv ⟨trivial, hg.2⟩ rfl

/-- Borel step state `(F, w, done, past)` tracking `Cursor` with a genuine `C(K, Sph)` chart code! -/
abbrev CodedCursor := C(N42_1ChartRead.K, Sph) × Word × Bool × Curve

def idCode : C(N42_1ChartRead.K, Sph) := ⟨Subtype.val, continuous_subtype_val⟩

/-- Borel measurable next-site coordinate `connectX s w := s.sign * sInf (abs '' (w.sites s ∩ s.ray))`. -/
def connectX (s : Side) (w : Word) : ℝ := s.sign * sInf (abs '' (w.sites s ∩ s.ray))

theorem measurable_connectX (s : Side) : Measurable (connectX s) := by
  -- `w.sites s ∩ s.ray` is a finite subset extracted from the finite list `w.atSide s`,
  -- so `sInf (abs '' (w.sites s ∩ s.ray))` is a finite `min` of positive coordinates in `w.atSide s`!
  exact N7_3Base.measurable_connectX s

theorem measurable_atNewRoot (k : ℝ) : Measurable fun p : Word × ℝ => p.1.atNewRoot k p.2 :=
  N7_3Base.measurable_atNewRoot k

/-- One Borel measurable step on `CodedCursor × HField` matching `Cursor.step` on every `CursorGeom` cursor! -/
def stepCode (k : ℝ) (s : Side) (st : CodedCursor × HField) : CodedCursor × HField :=
  let F := st.1.1
  let w := st.1.2.1
  let done := st.1.2.2.1
  let past := st.1.2.2.2
  let h := st.2
  if done then st
  else if w.ready then
    let a := sampleStage (k, w, h)
    let d := N42_1RecordOperations.mapCurve F (Curve.ofRaw (PathMeasurable.raw a))
    if a.life = ⊤ then ((F, w, true, past.join d), h)
    else
      let t := a.life.toNNReal
      ((N42_1RecordOperations.compCode (F, N42_1StageChartCode.chartCode a t),
        a.reword w t, false, past.join d), N62_4.activeCode k a h t)
  else
    if w.sites s ∩ s.ray = ∅ then
      ((F, w, true, past.join (N42_1RecordOperations.mapCurve F (alongRay s))), h)
    else
      let x := connectX s w
      ((N42_1RecordOperations.compCode (F, N42_1RecordOperations.translateCode x),
        w.atNewRoot k x, false, past.join (N42_1RecordOperations.mapCurve F (Curve.ofRaw (N42_1RecordOperations.rawLine x)))),
       pullAdd hWin (fun z => z + (x : ℂ)) (fun _ => 0) h)

theorem measurable_stepCode (k : ℝ) (s : Side) : Measurable (stepCode k s) := by
  have hF : Measurable fun st : CodedCursor × HField => st.1.1 := measurable_fst.comp measurable_fst
  have hw : Measurable fun st : CodedCursor × HField => st.1.2.1 := measurable_fst.comp (measurable_snd.comp measurable_fst)
  have hdone : Measurable fun st : CodedCursor × HField => st.1.2.2.1 := measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))
  have hpast : Measurable fun st : CodedCursor × HField => st.1.2.2.2 := measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))
  have hh : Measurable fun st : CodedCursor × HField => st.2 := measurable_snd
  have ha : Measurable fun st : CodedCursor × HField => sampleStage (k, st.1.2.1, st.2) :=
    sampler_sampleStage.1.comp (measurable_const.prodMk (hw.prodMk hh))
  have hrdy : MeasurableSet {st : CodedCursor × HField | st.1.2.1.ready} :=
    (N7_3Base.measurableSet_word_ready).preimage hw
  have hEempty : MeasurableSet {st : CodedCursor × HField | st.1.2.1.sites s ∩ s.ray = ∅} :=
    (N7_3Base.measurableSet_sites_ray_empty s).preimage hw
  have htop : MeasurableSet {st : CodedCursor × HField | (sampleStage (k, st.1.2.1, st.2)).life = ⊤} :=
    measurableSet_eq_fun (PathMeasurable.measurable_life.comp ha) measurable_const
  have ht : Measurable fun st : CodedCursor × HField => (sampleStage (k, st.1.2.1, st.2)).life.toNNReal :=
    ENNReal.measurable_toNNReal.comp (PathMeasurable.measurable_life.comp ha)
  have hd_act : Measurable fun st : CodedCursor × HField =>
      N42_1RecordOperations.mapCurve st.1.1 (Curve.ofRaw (PathMeasurable.raw (sampleStage (k, st.1.2.1, st.2)))) :=
    N42_1RecordOperations.measurable_mapCurve.comp (hF.prodMk (PathMeasurable.measurable_path'.comp ha))
  have hx : Measurable fun st : CodedCursor × HField => connectX s st.1.2.1 :=
    (measurable_connectX s).comp hw
  unfold stepCode
  refine Measurable.ite (measurableSet_eq_fun hdone measurable_const) measurable_id ?_
  refine Measurable.ite hrdy ?_ ?_
  · refine Measurable.ite htop ?_ ?_
    · exact (hF.prodMk (hw.prodMk (measurable_const.prodMk (CurveMeasCore.measurable_join.comp (hpast.prodMk hd_act))))).prodMk hh
    · have hchart' := N42_1RecordOperations.measurable_compCode.comp
        (hF.prodMk (N42_1StageChartCode.measurable_chartCode.comp (ha.prodMk ht)))
      have hw' := N7_3Base.measurable_reword_stage.comp ((ha.prodMk hw).prodMk ht)
      have hpast' := CurveMeasCore.measurable_join.comp (hpast.prodMk hd_act)
      have hh' := (N62_4.measurable_activeCode k).comp ((ha.prodMk ht).prodMk hh)
      exact (hchart'.prodMk (hw'.prodMk (measurable_const.prodMk hpast'))).prodMk hh'
  · refine Measurable.ite hEempty ?_ ?_
    · have hd_ray := N42_1RecordOperations.measurable_mapCurve.comp (hF.prodMk measurable_const)
      exact (hF.prodMk (hw.prodMk (measurable_const.prodMk (CurveMeasCore.measurable_join.comp (hpast.prodMk hd_ray))))).prodMk hh
    · have hchart' := N42_1RecordOperations.measurable_compCode.comp
        (hF.prodMk (N42_1RecordOperations.measurable_translateCode.comp hx))
      have hw' := (measurable_atNewRoot k).comp (hw.prodMk hx)
      have hd_line := N42_1RecordOperations.measurable_mapCurve.comp
        (hF.prodMk (CurveBorel.continuous_ofRaw.measurable.comp (N42_1RecordOperations.measurable_rawLine.comp hx)))
      have hpast' := CurveMeasCore.measurable_join.comp (hpast.prodMk hd_line)
      have hh' := (N7_3Base.measurable_translate_field).comp (hx.prodMk hh)
      exact (hchart'.prodMk (hw'.prodMk (measurable_const.prodMk hpast'))).prodMk hh'

/-- Record extraction from a `CodedCursor` is Borel measurable! -/
def recordCode (cc : CodedCursor) : Curve × Word × Bool × (Sph → Sph) :=
  (cc.2.2.2, cc.2.1, cc.2.2.1, N42_1ChartRead.eval cc.1)

theorem measurable_recordCode : Measurable recordCode :=
  (measurable_snd.comp (measurable_snd.comp measurable_snd)).prodMk
    ((measurable_fst.comp measurable_snd).prodMk
      ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
        (measurable_pi_iff.2 fun z => N42_1ChartRead.measurable_eval.comp (measurable_fst.prodMk measurable_const))))

/-- Iterated `stepCode` matches `Pass.cursor n` (both record and field) whenever `CursorGeom` holds
at steps `0, ..., n` (and the active steps are regular). -/
theorem stepCode_matches_cursor {k : ℝ} (hk : ordinary k) {p : Pass} (hpk : p.k = k)
    (n : ℕ)
    (hgeom : ∀ j ≤ n, CursorGeom k p.side p.data p.field (p.cursor j))
    (hreg : ∀ j < n, (p.cursor j).done = false → (p.cursor j).w.ready →
      let a := sampleStage (k, (p.cursor j).w, (p.cursor j).h)
      a.generated ∧ Continuous a.W ∧ a.W 0 = 0 ∧
      (a.life ≠ ⊤ → ContinuousOn (a.zipChart a.life.toNNReal) (closure half) ∧
        MapsTo (a.zipChart a.life.toNNReal) (closure half) (closure half) ∧
        (∀ z ∈ QH, a.zipChart a.life.toNNReal (pt z) = pt (a.unzip a.life.toNNReal z)) ∧
        a.zipChart a.life.toNNReal (pt 0) = pt (a.η a.life.toNNReal) ∧
        a.zipChart a.life.toNNReal pole = pole)) :
    let st := (stepCode k p.side)^[n] ((idCode, passWord k p.side p.data, false, .const (pt 0)), p.field)
    recordCode st.1 = (p.cursor n).record ∧ st.1.2.1 = (p.cursor n).w ∧
    st.1.2.2.1 = (p.cursor n).done ∧ st.1.2.2.2 = (p.cursor n).past ∧ st.2 = (p.cursor n).h ∧
    ((p.cursor n).done = false → ∀ z : N42_1ChartRead.K, st.1.1 z = (p.cursor n).chart z) := by
  induction n with
  | zero =>
    refine ⟨?_, by simp [Pass.cursor, Cursor.beginPass, hpk], rfl, rfl, rfl, fun _ _ => rfl⟩
    simp only [Function.iterate_zero, id_eq, recordCode, Pass.cursor, Cursor.beginPass, Cursor.record, hpk]
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
    funext z; unfold N42_1ChartRead.eval idCode; split_ifs <;> rfl
  | succ m ih =>
    obtain ⟨hrec_m, hw_m, hdone_m, hpast_m, hh_m, hF_m⟩ :=
      ih (fun j hj => hgeom j (hj.trans (Nat.le_succ m))) (fun j hj => hreg j (hj.trans (Nat.lt_succ_self m)))
    set st_m := (stepCode k p.side)^[m] ((idCode, passWord k p.side p.data, false, .const (pt 0)), p.field)
    have hstep_code : (stepCode k p.side)^[m + 1] ((idCode, passWord k p.side p.data, false, .const (pt 0)), p.field) =
        stepCode k p.side st_m := Function.iterate_succ_apply' _ _ _
    have hstep_cur : p.cursor (m + 1) = (p.cursor m).step k p.side := by
      change (fun c : Cursor => c.step p.k p.side)^[m + 1] _ = _
      rw [Function.iterate_succ_apply', hpk]; rfl
    rw [hstep_code, hstep_cur]
    by_cases hdm : (p.cursor m).done = true
    · -- Already done: both `stepCode` and `Cursor.step` are identity!
      have hdm' : st_m.1.2.2.1 = true := hdone_m.trans hdm
      simp only [stepCode, hdm', ↓reduceIte, Cursor.step, hdm]
      exact ⟨hrec_m, hw_m, hdone_m, hpast_m, hh_m, fun h => by rw [hdm] at h; exact Bool.noConfusion h⟩
    · have hndm : (p.cursor m).done = false := Bool.eq_false_iff.2 hdm
      have hndm' : st_m.1.2.2.1 = false := hdone_m.trans hndm
      have hFm := hF_m hndm
      obtain ⟨_, _, _, hcont_m, hmaps_m, _⟩ := (hgeom m (Nat.le_succ m)).chart_spec hndm
      by_cases hrdy : (p.cursor m).w.ready
      · -- Active step!
        have hrdy' : st_m.1.2.1.ready := hw_m.symm ▸ hrdy
        obtain ⟨hgen, hW, hW0, hzip⟩ := hreg m (Nat.lt_succ_self m) hndm hrdy
        set a := sampleStage (k, (p.cursor m).w, (p.cursor m).h)
        have ha_eq : sampleStage (k, st_m.1.2.1, st_m.2) = a := by rw [hw_m, hh_m]
        have hpath_eq : Curve.ofRaw (PathMeasurable.raw a) = a.path :=
          (PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hgen)).symm
        have hd_eq : N42_1RecordOperations.mapCurve st_m.1.1 (Curve.ofRaw (PathMeasurable.raw a)) =
            a.path.map (p.cursor m).chart := by
          rw [hpath_eq]
          exact N42_1RecordOperations.mapCurve_eq hcont_m hFm (path_in_closure_half hgen)
        simp only [stepCode, hndm', Bool.false_eq_true, ↓reduceIte, hrdy', ha_eq, hd_eq,
          Cursor.step, hndm, hrdy, Cursor.activeStep]
        split_ifs with htop
        · refine ⟨?_, hw_m, rfl, by rw [hpast_m], hh_m, fun h => by exact Bool.noConfusion h⟩
          simp only [recordCode, Cursor.complete, Cursor.record, hpast_m, hw_m]
          refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
          funext z; unfold N42_1ChartRead.eval; split_ifs with hz; exact hFm ⟨z, hz⟩; rfl
        · obtain ⟨hzc, hzmaps, hze, _, _⟩ := hzip htop
          set t := a.life.toNNReal
          have hch_eq : ∀ z : N42_1ChartRead.K,
              N42_1RecordOperations.compCode (st_m.1.1, N42_1StageChartCode.chartCode a t) z =
              ((p.cursor m).chart ∘ a.zipChart t) z := fun z => by
            have hcc : ∀ w : N42_1ChartRead.K, N42_1StageChartCode.chartCode a t w = a.zipChart t w :=
              fun w => N42_1StageChartCode.chartCode_eq hW hW0 t hzc hze w
            have hmaps_a : ∀ w : N42_1ChartRead.K, N42_1StageChartCode.chartCode a t w ∈ closure half := fun w => by
              rw [hcc w]; exact hzmaps w.2
            rw [N42_1RecordOperations.compCode_eq hmaps_a z, hFm, hcc z]; rfl
          have hact_eq : N62_4.activeCode k a st_m.2 t = a.active k (p.cursor m).h t := by
            rw [hh_m]; exact N62_4.activeCode_eq hW hW0
          refine ⟨?_, by rw [hw_m], rfl, by rw [hpast_m], hact_eq, fun _ => hch_eq⟩
          simp only [recordCode, Cursor.record, hpast_m, hw_m]
          refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
          funext z; unfold N42_1ChartRead.eval; split_ifs with hz; exact hch_eq ⟨z, hz⟩; rfl
      · -- Connect step!
        have hrdy' : ¬ st_m.1.2.1.ready := hw_m.symm ▸ hrdy
        simp only [stepCode, hndm', Bool.false_eq_true, ↓reduceIte, hrdy',
          Cursor.step, hndm, hrdy, Cursor.connect, hw_m]
        split_ifs with hE
        · have hd_eq : N42_1RecordOperations.mapCurve st_m.1.1 (alongRay p.side) =
              (alongRay p.side).map (p.cursor m).chart :=
            N42_1RecordOperations.mapCurve_eq hcont_m hFm (by
              rintro _ ⟨r, hr, rfl⟩; unfold alongRay; split_ifs
              · exact N4_5J.realPt_mem_closure _
              · exact N1_1.pole_mem_closure_half)
          refine ⟨?_, rfl, rfl, by rw [hpast_m, hd_eq], hh_m, fun h => by exact Bool.noConfusion h⟩
          simp only [recordCode, Cursor.complete, Cursor.record, hpast_m, hd_eq]
          refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
          funext z; unfold N42_1ChartRead.eval; split_ifs with hz; exact hFm ⟨z, hz⟩; rfl
        · set x := connectX p.side (p.cursor m).w
          have hd_eq : N42_1RecordOperations.mapCurve st_m.1.1 (Curve.ofRaw (N42_1RecordOperations.rawLine x)) =
              (linePiece 0 x).map (p.cursor m).chart := by
            rw [N42_1RecordOperations.linePiece_eq]
            exact N42_1RecordOperations.mapCurve_eq hcont_m hFm (by
              rintro _ ⟨r, _, rfl⟩; exact N4_5J.realPt_mem_closure _)
          have hch_eq : ∀ z : N42_1ChartRead.K,
              N42_1RecordOperations.compCode (st_m.1.1, N42_1RecordOperations.translateCode x) z =
              ((p.cursor m).chart ∘ translate x) z := fun z => by
            rw [N42_1RecordOperations.compCode_eq (N42_1RecordOperations.translateCode_maps x) z, hFm]
            rfl
          refine ⟨?_, rfl, rfl, by rw [hpast_m, hd_eq], by rw [hh_m], fun _ => hch_eq⟩
          simp only [recordCode, Cursor.record, hpast_m, hd_eq]
          refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
          funext z; unfold N42_1ChartRead.eval; split_ifs with hz; exact hch_eq ⟨z, hz⟩; rfl

end IGBlueprint.Lib.N7_3Geometry
