# N1 Board-Only Verified Interface Summary (Nodes 7.2, 7.3, 8.1)

**Status (2026-12-21T09:45Z)**: Board-only drafts only; ZERO live repo / `.lake` / git mutations while `PID 3933257` (`task-4576`, 76.1 Checkpoint 1 + 7.2) waits in `lq`.

## 1. Transitive Import Acyclicity (`S07`/`S08`-free for C1's `8.2` & N1's `8.1`)
- Decoupled all `IGBlueprint.S08`-reaching `Lib` imports (`N15_6`, `N37_3Kernel`/`Kern0`/`Opening`, `N5_3ChartAt`/`RandomPocketField`/`RandomPocketWord`, `N42_1JoinGeometry`/`InverseOrder`/`UpdateExact`, `ChartChoice`, `N7_2Pocket`) via new self-contained foundation module `IGBlueprint/Lib/N7_3Pocket.lean`.
- Verified by full transitive import graph traversal:
  - **All 6 modules in `board2/n1/n7_3_drafts/`** (`N7_3Pocket`, `N7_3Base`, `N7_3ActiveStep`, `N7_3Geometry`, `N7_3OnePass`, `N7_3`): **`IGBlueprint.S07 ∉ closure` AND `IGBlueprint.S08 ∉ closure`**.
  - **All 5 modules in `board2/n1/n8_1_drafts/`** (`N8_1StageAlign`, `N8_1PassScale`, `N8_1PassKer`, `N8_1PassLimit`, `N8_1`): **`IGBlueprint.S07 ∉ closure` AND `IGBlueprint.S08 ∉ closure`**.
  - **All 17 draft modules across `n7_2_drafts/`, `n7_3_drafts/`, `n8_1_drafts/`**: `0 sorry`, `0 admit`, `0 axiom`, `0` nonexistent imports, `0` missing `N*_*.*` / Domain / External cross-references, `0` unbalanced parens/brackets, and Mathlib 4.29 API audited.

## 2. Exact Public Exports Preserved Verbatim

### For C1 (`8.2`, per `LEAD-C1-PASSMEAS-0805.md` and Lead `06:39Z`)
```lean
-- In IGBlueprint.Lib.N7_3OnePass (S07-free, S08-free):
theorem IGBlueprint.Lib.N7_3OnePass.aemeasurable_bothPasses
    {k : ℝ} {s : Side} {u : Wall} (hk : ordinary k) (hu : u.valid) :
    AEMeasurable (bothPasses k s u) ((passWord k s u).field k)

-- In IGBlueprint.Lib.N7_3 (S07-free, S08-free, 100% strict):
theorem IGBlueprint.Lib.N7_3.n7_3_strict
    (k : ℝ) (s : Side) (u : Wall) (hk : ordinary k) (hu : u.valid) :
    let P := (passWord k s u).field k
    let A := upPass k s u
    Sampler sampleStage ∧ IsProbabilityMeasure P ∧
    (∀ᵐ h ∂P, (A h).good ∧ (A h).down.good ∧
      (∀ x : ℝ, 0 ≤ x → (A h).down.remaining.val x = 0)) ∧
    Pass.fresh P k (fun _ => ()) A ∧
    Pass.fresh P k (fun h => (A h).endHistory) (fun h => (A h).down) ∧
    ∀ M, Middle M →
      IsProbabilityMeasure (bufferedWalks k s u M) ∧
      (∀ᵐ W ∂bufferedWalks k s u M, SafeWalks s M W)

-- In IGBlueprint.Lib.N8_1 (S07-free, S08-free, 100% strict; defeq to IGBlueprint.n8_1):
theorem IGBlueprint.Lib.N8_1.n8_1_strict (k : ℝ) (hk : ordinary k) :
    (∀ (w : Word) (v : ℕ → Word), Moving w v → AllowedSplits k w v →
      ∃ (J : ℕ → Measure (Stage × Stage)) (ε : ℕ → ℝ),
        JoinedStages k w v J ∧ Tendsto ε atTop (𝓝 0) ∧
        HighProb J (fun n p => Align (ε n) p.1 p.2)) ∧
    (∀ (u : Wall) (v : ℕ → Wall) (s : Side), WallMoving u v →
      WeakFor Curve.fd atTop (fun n => (directWalkLaw k s (v n)).map shield)
        ((directWalkLaw k s u).map shield) ∧
      ∀ c, Middle c → ShieldLimit u v k s c)
```

### For N2 (`7.4`, per Lead `07:00Z`)
```lean
-- In IGBlueprint.Lib.N7_2 (100% strict; S07-free):
theorem IGBlueprint.Lib.N7_2.n7_2_of_reversal
    (k : ℝ) (p : Profile) (hk : ordinary k) (hp : p.valid)
    (hrev : ∀ w : Word, w.legal → w.atMostOne → ReversalByPowers k w) :
    IsProbabilityMeasure (p.reference k) ∧
    (∀ᵐ c ∂p.reference k, p.isMiddle c ∧ 0 < p.density k c) ∧
    0 < p.weighted k univ ∧
    proportional (reverseLaw (p.weighted k)) (p.turned.weighted k) ∧
    (p.endsOK → p.weighted k univ < ⊤ ∧ 0 < p.mass k ∧
      proportional (p.weighted k) (p.restricted k))
```

## 3. Exact Planned Root Wiring (To Apply Only At Safe-Idle Verification Boundaries)

### `IGBlueprint/S07.lean` (additive leading imports + ONLY `n7_2` and `n7_3` bodies; `n7_1` & `n7_4` untouched)
```lean
-- Additive leading imports (only when each lane is verified):
import IGBlueprint.Lib.N7_2
import IGBlueprint.Lib.N7_3

-- `n7_2` body (exact conditional inputs `n6_5` for `k < 4` and `n7_1` for `k = 4`):
  exact IGBlueprint.Lib.N7_2.n7_2_of_reversal k p hk hp fun w hw ha => by
    rcases lt_or_eq_of_le hk.2 with hlt | rfl
    · exact (n6_5 k ⟨hk.1, hlt⟩ w hw ha).1
    · exact (n7_1.2.1 w hw ha).1

-- `n7_3` body (100% strict):
  exact IGBlueprint.Lib.N7_3.n7_3_strict k s u hk hu
```

### `IGBlueprint/S08.lean` (additive leading import + ONLY `n8_1` body; `n8_2`/`n8_3`/`n8_4` untouched)
```lean
import IGBlueprint.Lib.N8_1

-- `n8_1` body (100% strict):
  exact IGBlueprint.Lib.N8_1.n8_1_strict k hk
```
