# 7.4/22 · Root

File `IGBlueprint/Lib/N7_4Root.lean` (42 lines). Requires: 7.4/21.

**State.** The only error is repaired (`IGBlueprint.n3_2 q l r hq hl hr` is the whole `AdjacentReversal`; the `.1` was wrong). Not compiled since.

## Statements (exact, copied from the file)

```lean
theorem n7_4_root (k : ℝ) (p : Profile) (hk : ordinary k) (hp : p.valid) (he : p.endsOK)
    (h72 : N7_2At k) (h73 : N7_3At k) :
    0 < p.mass k ∧ p.balanced k (p.ordinaryLaw k) ∧ p.stationary k (p.ordinaryLaw k) := by

```

## Route

1. Compile Root and accept it.
2. Merge 7.3 at safe idle: `git fetch github`; if `github/main` already contains `Lib.N7_3.n7_3_strict`, merge `github/main`, else merge `7bb2a99e` (branch team/c1-73). Merge, never rebase. Rebuild, rerun the gates.
3. `N7_2At k` and `N7_3At k` are the frozen statements of 7.2 and 7.3 word for word. Compose for the probe: `n7_4_root k p hk hp he (fun q hq => <7.2>) (fun s u hu => <7.3>)`.
4. The S07 patch is NOT applied by us (`IGBlueprint/S07.lean` belongs to N1): add `import IGBlueprint.Lib.N7_4Root`, and replace the `sorry` of `n7_4` by
```lean
  exact IGBlueprint.Lib.N7_4.n7_4_root k p hk hp he
    (fun q hq => n7_2 k q hk hq) (fun s u hu => n7_3 k s u hk hu)
```
Quote it in the READY entry. If 7.2 is still a `sorry` on main, say so: then 7.4 is proved relative to the frozen 7.2.

## Useful lemmas

- `n7_4_of_exchange hk hp he h72 hEx h32 h71` (Assembly).

## Traps

- `IGBlueprint.Lib.N7_1.n7_1_of` and `core_reversal_four`: check that the axioms of `n7_4_root` are the three standard ones.

## Done when

`n7_4_root` accepted with the three standard axioms, pushed to team/c6, READY FOR LEAD REVIEW on the board with SHA, log and patch, one line to ig-general. Then stop.
