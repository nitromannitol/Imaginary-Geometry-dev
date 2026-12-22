# 7.4/17 · PocketCursor

File `IGBlueprint/Lib/N7_4PocketCursor.lean` (658 lines). Requires: 7.4/09, 7.4/10.

**State.** One reported error hides the rest of a 540-line proof. The first half should be REPLACED, not repaired.

## Statements (exact, copied from the file)

```lean
def pocCodeN (k : ℝ) (p : Profile) (s : Side) (R_inp_s : Curve × HField → HField)
    (n : ℕ) (z : Curve × HField) : CursorCode × HField :=

def pocHistCode (k : ℝ) (p : Profile) (s : Side) (R_inp_s : Curve × HField → HField)
    (n : ℕ) (z : Curve × HField) : Fin (n + 1) → CursorCode :=

theorem pocStep_fresh_and_terminates {k : ℝ} {p : Profile} {s : Side}
    (hk : ordinary k) (hp : p.valid) (hend : p.endsOK) (hreq : p.required s)
    (h72 : N7_2At k) (h73 : N7_3At k)
    {R_inp_s : Curve × HField → HField} (hRm : Measurable R_inp_s)
    (hReq : ∀ M h, M.Simple → halfChord M → Disjoint M.realTrace s.ray →
      R_inp_s (M, h) = (incident M s.sign).inPocket k h) :
    let μ := restrictedPaired p k
    let H_poc : Curve × HField → HField := fun z => shift (R_inp_s z) (-s.sign * (2 * lp k))
    (∀ n : ℕ,
      let S_n : Set (Curve × HField) := {z | (pocCodeN k p s R_inp_s n z).1.2.2.1 = false}
      Given (μ.restrict S_n) (fun z => (z.1, pocHistCode k p s R_inp_s n z))
        (fun z => (pocCodeN k p s R_inp_s n z).2)
        (fun x => (x.2 (Fin.last n)).2.1.field k) ∧
      (∀ᵐ z ∂μ, z ∈ S_n → (pocCodeN k p s R_inp_s n z).1.2.1.ordered)) ∧
    (∀ᵐ z ∂μ,
      let q_M := incident z.1 s.sign
      let u_M := (p.wall s).inSide q_M
      let c_P : ℕ → Cursor := fun n => (Cursor.step k s)^[n] (Cursor.beginPass k s u_M (H_poc z))
      z.1.Simple ∧ halfChord z.1 ∧ Disjoint z.1.realTrace s.ray ∧ u_M.valid ∧
      (∀ n : ℕ,
        (pocCodeN k p s R_inp_s n z).1.2.2.1 = (c_P n).done ∧
        (pocCodeN k p s R_inp_s n z).1.2.1 = (c_P n).w ∧
        (pocCodeN k p s R_inp_s n z).2 = (c_P n).h ∧
        (pocCodeN k p s R_inp_s n z).1.2.2.2 = (c_P n).past ∧
        (c_P n).w.ordered ∧
        (∀ r : ℝ, 0 ≤ r → avoid k ≤ (c_P n).w.cum s.opp r) ∧
        ((c_P n).done = false → cardSitesSide (c_P n).w s + n ≤ (p.wall s).steps.length) ∧
        ContinuousOn (c_P n).chart (closure half) ∧
        MapsTo (c_P n).chart (closure half) (closure half) ∧
        (∀ ζ : N42_1ChartRead.K, (pocCodeN k p s R_inp_s n z).1.1 ζ = (c_P n).chart ζ) ∧
        ((c_P n).done = false → (c_P n).past.finish = (c_P n).chart (pt 0)) ∧
        ((c_P n).done = false → (c_P n).w.ready →
          let b := sampleStage (k, (c_P n).w, (c_P n).h)
          b ∈ N4_6Gen.Gen ∧ b ∈ N2_8Transfer.G8 ∧ 0 < b.life ∧
          Disjoint b.path.realTrace s.opp.ray ∧
          (b.life ≠ ⊤ →
            let T := b.life.toNNReal
            let w := (c_P n).w
            ¬ (b.reword w T).ready ∧
            (∀ i : Fin w.left.length,
              b.toDrive.left w i T = -InteractingSLE.MartChar.RealFlow.rightImg
                (fun r => -b.toDrive.realDriver r) (-w.xL i) T) ∧
            (∀ j : Fin w.right.length,
              b.toDrive.right w j T = InteractingSLE.MartChar.RealFlow.rightImg
                b.toDrive.realDriver (w.xR j) T)))) ∧
      (c_P (ambTermBound p s)).done = true ∧
      (pocCodeN k p s R_inp_s (ambTermBound p s) z).1.2.2.2 =
        upArcCode k s (inSideCode s (p.wall s, z.1), H_poc z)) := by

```

## Route

Freshness (first conjunct): use the accepted `iterate_fresh hk s hsamp hZ hX hd hord hK hG n` (AmbientFresh) with `Z := Prod.fst`, `X z := ((idCode, passWordCode k s (inSideCode s (p.wall s, z.1)), false, .const (pt 0)), H_poc z)`; the kernel `K` comes from the base law `hG0_base` (`Given μ Prod.fst H_poc (fun M => (passWord k s ((p.wall s).inSide (incident M s.sign))).field k)`), which n2's proof already derives. This replaces the induction `hfresh_all` (about 180 lines).
Deterministic part: copy the proof of `ambCursor_terminates` (AmbientFresh): `codeMatch_step hm hg` for one step, `ambStep_word hk hd hwo hopp hg` for the word, `ambGood_active` for the 5 facts of an active step.

Outline of `pocStep_fresh_and_terminates` (comments of the proof; line numbers of today):

- l.177: Step 0 freshness on `μ`: `Given μ Prod.fst H_poc (fun M => (passWord k s ((p.wall s).inSide (incident M s.sign))).field k)`
- l.186: Induction on `n` using `stepCode_one_fresh` (mirroring `ambStep_fresh`)
- l.209: Map `Prod.fst` deterministically to `(z.1, pocHistCode 0 z)`
- l.286: Map `((z.1, pocHistCode n z), (pocCodeN (n+1) z).1)` bijectively to `(z.1, pocHistCode (n+1) z)`
- l.369: Push `ae_ambGoodStep` through `hfresh_all n` at every `n`
- l.391: Now run the deterministic step-by-step induction (mirroring `ambCursor_terminates`) on each good `z`
- l.399: Exact card bound: `cardSitesSide (passWord k s u_M) s ≤ (p.wall s).steps.length`
- l.402: `Wall.inSide` keeps the exact same `Idx` type `(p.wall s).Idx`
- l.406: Actually `cardSitesSide` counts ONLY strictly positive sites (`0 < s.sign * x`), excluding `0`
- l.407: Every nonzero mark of `passWord k s u_M` comes from `u_M.pos i` (`i : (p.wall s).Idx`), so `cardSitesSide ≤ Fintype.card (p.wall s).Idx = (p.wall s).steps.length`
- l.432: Deterministic induction on `n` (EXACT parallel of `ambCursor_terminates`)

## Useful lemmas

- `ambHistCode`, `ambCursor_terminates` and `ambStep_fresh` in AmbientFresh are the templates.
- `passWord_ordered hv_v` takes no `k s`.
- `pocket_shifted_fieldLaw_eq_passWord` (SideFieldLaw) for the base law.

## Traps

- `measurable_pocHistCode`: 2 small errors, copy `measurable_ambHistCode`.
- General traps are in PLAN.md, section "Recurring errors". Read them once before the first repair.

## Done when

`errs.py PocketCursor` shows 0 errors after `dev.sh PocketCursor`, no `sorry`, then the acceptance steps of PLAN.md.
