# Board-Only Additive Patch for `IGBlueprint/S09.lean` (`n9_3`)

- **Frozen statement**: UNCHANGED (`IGBlueprint.n9_3`).
- **Additive leading import** (at top of `IGBlueprint/S09.lean`):
  ```lean
  import IGBlueprint.Lib.N9_3
  ```
- **Body replacement for `n9_3` ONLY**:
  ```lean
  /-- 9.3. Uniformity extends over the *entire* class of invariant inputs. -/
  theorem n9_3 (k : ℝ) (hk : ordinary k) (n : ℕ) (B : ℝ) (hB : 0 ≤ B)
      (ε : ℝ) (hε : 0 < ε) :
      ∃ δ M : ℝ, 0 < δ ∧ 0 < M ∧
      ∀ p : Profile, p.valid → p.one = none → p.bounded n B →
        ∀ μ, p.stationary k μ → ∀ x : ℝ, x ≠ 0 →
          (∀ h ∈ Ioo 0 δ, μ.real (approaches x h) < ε) ∧
          μ.real {c | M < sideD c x} < ε := by
    exact Lib.N9_3.n9_3_strict k hk n B hB ε hε
  ```
- **Transitive closure**: `N9_3` -> `{N9_3SideDBound, N9_3UpdateBound}` -> `{N9_3StripCrossing, N9_3Between, N7_3, N10_1, N10_2, N10_2Ext}` — **100% `S07`/`S08`/`S09`-free** and **100% STRICT** (`[propext, Classical.choice, Quot.sound]`).
