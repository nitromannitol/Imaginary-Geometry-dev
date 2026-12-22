# 7.4/20 · StepMatch

File `IGBlueprint/Lib/N7_4StepMatch.lean` (1068 lines). Requires: 7.4/14, 7.4/15, 7.4/19.

**State.** 5 errors reported, more hidden. 990 lines in one theorem.

## Statements (exact, copied from the file)

```lean
theorem ae_match_step_of_tower_disintegrate {k : ℝ} {p : Profile} {s : Side}
    (hk : ordinary k) (hp : p.valid) (hend : p.endsOK) (hreq : p.required s)
    (hopp : ∀ r : ℝ, 0 ≤ r → avoid k < (ambientWord p k s).cum s.opp r)
    (hsamp : Sampler sampleStage) {R_inp_s : Curve × HField → HField} (hRm : Measurable R_inp_s)
    (hReq : ∀ M h, M.Simple → halfChord M → Disjoint M.realTrace s.ray →
      R_inp_s (M, h) = (incident M s.sign).inPocket k h)
    {n : ℕ}
    (hμ_prob : IsProbabilityMeasure (restrictedPaired p k))
    (hμ_ac : restrictedPaired p k ≪ paired k (p.actual k))
    (hAmb_term_μ : ∀ᵐ z ∂restrictedPaired p k,
      (∀ m : ℕ,
        (ambCodeN p k s m z.2).1.2.2.1 = (ambCursor p k s z.2 m).done ∧
        (ambCodeN p k s m z.2).1.2.1 = (ambCursor p k s z.2 m).w ∧
        (ambCodeN p k s m z.2).2 = (ambCursor p k s z.2 m).h ∧
        (ambCodeN p k s m z.2).1.2.2.2 = (ambCursor p k s z.2 m).past ∧
        (ambCursor p k s z.2 m).w.ordered ∧
        (∀ r : ℝ, 0 ≤ r → avoid k ≤ (ambCursor p k s z.2 m).w.cum s.opp r) ∧
        ((ambCursor p k s z.2 m).done = false →
          cardSitesSide (ambCursor p k s z.2 m).w s + m ≤ (p.wall s).steps.length) ∧
        ContinuousOn (ambCursor p k s z.2 m).chart (closure half) ∧
        MapsTo (ambCursor p k s z.2 m).chart (closure half) (closure half) ∧
        (∀ ζ : N42_1ChartRead.K, (ambCodeN p k s m z.2).1.1 ζ = (ambCursor p k s z.2 m).chart ζ) ∧
        ((ambCursor p k s z.2 m).done = false →
          (ambCursor p k s z.2 m).past.finish = (ambCursor p k s z.2 m).chart (pt 0)) ∧
        ((ambCursor p k s z.2 m).done = false → (ambCursor p k s z.2 m).w.ready →
          let a := sampleStage (k, (ambCursor p k s z.2 m).w, (ambCursor p k s z.2 m).h)
          a ∈ N4_6Gen.Gen ∧ a ∈ N2_8Transfer.G8 ∧ 0 < a.life ∧
          Disjoint a.path.realTrace s.opp.ray ∧
          (a.life ≠ ⊤ →
            let T := a.life.toNNReal
            let w := (ambCursor p k s z.2 m).w
            ¬ (a.reword w T).ready ∧
            (∀ i : Fin w.left.length,
              a.toDrive.left w i T = -InteractingSLE.MartChar.RealFlow.rightImg
                (fun r => -a.toDrive.realDriver r) (-w.xL i) T) ∧
            (∀ j : Fin w.right.length,
              a.toDrive.right w j T = InteractingSLE.MartChar.RealFlow.rightImg
                a.toDrive.realDriver (w.xR j) T)))) ∧
      (ambCursor p k s z.2 (ambTermBound p s)).done = true ∧
      ambArc p k s z.2 = ambArcCode p k s z.2)
    (hPoc_term : ∀ᵐ z ∂restrictedPaired p k,
      let q_M := incident z.1 s.sign
      let u_M := (p.wall s).inSide q_M
      let c_P : ℕ → Cursor := fun m => (Cursor.step k s)^[m] (Cursor.beginPass k s u_M (shift (R_inp_s z) (-s.sign * (2 * lp k))))
      z.1.Simple ∧ halfChord z.1 ∧ Disjoint z.1.realTrace s.ray ∧ u_M.valid ∧
      (∀ m : ℕ,
        (pocCodeN k p s R_inp_s m z).1.2.2.1 = (c_P m).done ∧
        (pocCodeN k p s R_inp_s m z).1.2.1 = (c_P m).w ∧
        (pocCodeN k p s R_inp_s m z).2 = (c_P m).h ∧
        (pocCodeN k p s R_inp_s m z).1.2.2.2 = (c_P m).past ∧
        (c_P m).w.ordered ∧
        (∀ r : ℝ, 0 ≤ r → avoid k ≤ (c_P m).w.cum s.opp r) ∧
        ((c_P m).done = false → cardSitesSide (c_P m).w s + m ≤ (p.wall s).steps.length) ∧
        ContinuousOn (c_P m).chart (closure half) ∧
        MapsTo (c_P m).chart (closure half) (closure half) ∧
        (∀ ζ : N42_1ChartRead.K, (pocCodeN k p s R_inp_s m z).1.1 ζ = (c_P m).chart ζ) ∧
        ((c_P m).done = false → (c_P m).past.finish = (c_P m).chart (pt 0)) ∧
        ((c_P m).done = false → (c_P m).w.ready →
          let b := sampleStage (k, (c_P m).w, (c_P m).h)
          b ∈ N4_6Gen.Gen ∧ b ∈ N2_8Transfer.G8 ∧ 0 < b.life ∧
          Disjoint b.path.realTrace s.opp.ray ∧
          (b.life ≠ ⊤ →
            let T := b.life.toNNReal
            let w := (c_P m).w
            ¬ (b.reword w T).ready ∧
            (∀ i : Fin w.left.length,
              b.toDrive.left w i T = -InteractingSLE.MartChar.RealFlow.rightImg
                (fun r => -b.toDrive.realDriver r) (-w.xL i) T) ∧
            (∀ j : Fin w.right.length,
              b.toDrive.right w j T = InteractingSLE.MartChar.RealFlow.rightImg
                b.toDrive.realDriver (w.xR j) T)))) ∧
      (c_P (ambTermBound p s)).done = true ∧
      (pocCodeN k p s R_inp_s (ambTermBound p s) z).1.2.2.2 =
        upArcCode k s (inSideCode s (p.wall s, z.1), shift (R_inp_s z) (-s.sign * (2 * lp k))))
    (hcp_n : ∀ᵐ z ∂restrictedPaired p k,
      StepPocketCoupling k s z.1 n (ambCursor p k s z.2 n)
        ((Cursor.step k s)^[n] (Cursor.beginPass k s ((p.wall s).inSide (incident z.1 s.sign))
          (shift (R_inp_s z) (-s.sign * (2 * lp k))))))
    {Φ_n : Curve × (Fin (n + 1) → CursorCodeSB) → (Fin (n + 1) → CursorCodeSB)}
    (hΦn_m : Measurable Φ_n)
    (hdet_r : (fun z : Curve × HField => fun i => encodeCursorCode (ambHistCode p k s n z.2 i)) =ᵐ[
      (restrictedPaired p k).restrict ({z | (ambCodeN p k s n z.2).1.2.2.1 = false} ∩ {z | (ambCodeN p k s n z.2).1.2.1.ready})]
      Φ_n ∘ (fun z : Curve × HField => (z.1, fun i => encodeCursorCode (pocHistCode k p s R_inp_s n z i))))
    (hmapZ_ac : ((restrictedPaired p k).restrict ({z | (ambCodeN p k s n z.2).1.2.2.1 = false} ∩ {z | (ambCodeN p k s n z.2).1.2.1.ready})).map
        (fun z : Curve × HField => fun i => encodeCursorCode (ambHistCode p k s n z.2 i)) ≪
      ((paired k (p.actual k)).restrict {z | (ambCodeN p k s n z.2).1.2.2.1 = false}).map
        (fun z : Curve × HField => fun i => encodeCursorCode (ambHistCode p k s n z.2 i)))
    (hκZ_ac : ∀ᵐ z_c ∂((restrictedPaired p k).restrict ({z | (ambCodeN p k s n z.2).1.2.2.1 = false} ∩ {z | (ambCodeN p k s n z.2).1.2.1.ready})).map
        (fun z : Curve × HField => fun i => encodeCursorCode (ambHistCode p k s n z.2 i)),
      ((((restrictedPaired p k).restrict ({z | (ambCodeN p k s n z.2).1.2.2.1 = false} ∩ {z | (ambCodeN p k s n z.2).1.2.1.ready})).map
          (fun ω => ((fun i => encodeCursorCode (ambHistCode p k s n ω.2 i)), ω))).condKernel z_c) ≪
      ((((paired k (p.actual k)).restrict {z | (ambCodeN p k s n z.2).1.2.2.1 = false}).map
          (fun ω => ((fun i => encodeCursorCode (ambHistCode p k s n ω.2 i)), ω))).condKernel z_c))
    (hκZ_law_ν : ∀ᵐ z_c ∂((paired k (p.actual k)).restrict {z | (ambCodeN p k s n z.2).1.2.2.1 = false}).map
        (fun z : Curve × HField => fun i => encodeCursorCode (ambHistCode p k s n z.2 i)),
      (((((paired k (p.actual k)).restrict {z | (ambCodeN p k s n z.2).1.2.2.1 = false}).map
          (fun ω => ((fun i => encodeCursorCode (ambHistCode p k s n ω.2 i)), ω))).condKernel z_c).map
          (fun ω => (ambCodeN p k s n ω.2).2)) =
        (decodeCursorCode (z_c (Fin.last n))).2.1.field k)
    (hκX_ac_poc : ∀ᵐ x_c ∂((restrictedPaired p k).restrict ({z | (ambCodeN p k s n z.2).1.2.2.1 = false} ∩ {z | (ambCodeN p k s n z.2).1.2.1.ready})).map
        (fun z : Curve × HField => (z.1, fun i => encodeCursorCode (pocHistCode k p s R_inp_s n z i))),
      ((((restrictedPaired p k).restrict ({z | (ambCodeN p k s n z.2).1.2.2.1 = false} ∩ {z | (ambCodeN p k s n z.2).1.2.1.ready})).map
          (fun ω => ((ω.1, fun i => encodeCursorCode (pocHistCode k p s R_inp_s n ω i)), ω))).condKernel x_c) ≪
      ((((restrictedPaired p k).restrict {z | (pocCodeN k p s R_inp_s n z).1.2.2.1 = false}).map
          (fun ω => ((ω.1, fun i => encodeCursorCode (pocHistCode k p s R_inp_s n ω i)), ω))).condKernel x_c))
    (hκX_law_poc : ∀ᵐ x_c ∂((restrictedPaired p k).restrict {z | (pocCodeN k p s R_inp_s n z).1.2.2.1 = false}).map
        (fun z : Curve × HField => (z.1, fun i => encodeCursorCode (pocHistCode k p s R_inp_s n z i))),
      (((((restrictedPaired p k).restrict {z | (pocCodeN k p s R_inp_s n z).1.2.2.1 = false}).map
          (fun ω => ((ω.1, fun i => encodeCursorCode (pocHistCode k p s R_inp_s n ω i)), ω))).condKernel x_c).map
          (fun ω => (pocCodeN k p s R_inp_s n ω).2)) =
        (decodeCursorCode (x_c.2 (Fin.last n))).2.1.field k)
    (h41 : N4_6.Launch41 k)
    (G_int : N4_6ReceiverSample.ReferenceGraphs)
    (hGint_m : ∀ c, Measurable (G_int c))
    (hGint : ∀ (c : N4_6ReceiverIndex.FlaredIndex × ℤ) (L : Launch),
      L.valid (N4_6ReceiverIndex.nest c.1) →
      (N4_6TurnGraph.turnLaunch (Word.one s 0 0) c.2).matchesOn (N4_6ReceiverIndex.nest c.1) k L →
      ∀ᵐ z ∂paired k L.word, G_int c (L.localField (N4_6ReceiverIndex.nest c.1) k z.2) =
        L.segment (N4_6ReceiverIndex.nest c.1) z.1) :
    ∀ᵐ z ∂(restrictedPaired p k).restrict ({z | (ambCodeN p k s n z.2).1.2.2.1 = false} ∩ {z | (ambCodeN p k s n z.2).1.2.1.ready}),
      (ambCodeN p k s (n + 1) z.2).1.2.2.2 =
        N42_1RecordOperations.mapCurve (wallChart s z.1) (pocCodeN k p s R_inp_s (n + 1) z).1.2.2.2 := by

```

## Route

n2's proof is kept; it was drafted without a compiler, so the errors are elaboration errors, not gaps in the mathematics, unless noted here.
Cut first at the case split n = 0 / n = m + 1 into two lemmas with the same hypotheses; then the choice of the fiberwise carriers into a third.

Outline of `ae_match_step_of_tower_disintegrate` (comments of the proof; line numbers of today):

- l.222: Apply `ae_of_tower_disintegrate` on `(μ_r, Z_enc, X_enc)`
- l.224: Build fiberwise `B_Z z_c` (for fixed `w_A`) and `B_X x_c` (for fixed `(M, w_P)`):
- l.225: For EVERY fixed `z_c` with `w_A := (decodeCursorCode (z_c (Fin.last n))).2.1` ready:
- l.226: choose fixed `G_real_A`, `D_poly_A`, `R_poly_A`, `D_real_A`, `R_real_A`, and `G_id_A` (for `n ≥ 1`) or `G_1, G_2, G₀, GoodR` (for `n = 0`)
- l.227: First note `hmapX_ac : μ_r.map X_enc ≪ ((restrictedPaired p k).restrict S_nP).map X_enc`
- l.241: Push all `μ_r`-a.e. global invariants into `κ_Z z_c` and `κ_X x_c`
- l.260: On `μ_r`, `Z_enc ω = z_c` (`κ_Z z_c`-a.s.), `X_enc ω = x_c` (`κ_X x_c`-a.s.), AND `ω ∈ S_rdy` (`μ_r`-a.s.)
- l.277: Case split on `n = 0` (`opening_two_angle_trace_sub`, `sd = s`) vs `n = m + 1` (`opening_prefix_match_at_zero_inv`)
- l.280: At `n = 0`, `w_A = ambientWord p k s` is CONSTANT, and `S_rdy` is nonempty ONLY when `0 < (p.wall s).bottom`
- l.293: Build the two-angle opening graphs `G_1, G_2, G₀, GoodR` for `sd = s` (`w_A_open = p.actual k`, `w_B_open = ambientWord p k s`)
- l.341: Fixed `ambientWord p k s` continuation charts for `sd = s`:
- l.353: Define `B_Z z_c` (constant `ambientWord p k s` full-measure event on `κ_Z z_c`, transferring from `paired k (p.actual k)`)
- l.354: and `B_X x_c` (fixed `(M, w_P)` full-measure event on `κ_X x_c`, transferring from `w_P.field k`)
- l.382: Both `B_Z` (on `κ_Z z_c`) and `B_X` (on `κ_X x_c`) hold a.s., and on `B_Z ∩ B_X` + global invariants, `pocket_prefix_continue (sd := s)` gives `E_match`
- l.591: At `n = m + 1 ≥ 1`: on EVERY fixed `(z_c, x_c)`-fiber, `q_n` is conformal at `0` with `∀ d, w_P.cum d 0 = w_A.cum d 0`
- l.592: Build fiberwise `G_id`, `G_real`, `D_poly`, `R_poly`, `D_real`, `R_real` for EACH fixed `w_A` (on `κ_Z z_c`),
- l.593: and apply `opening_prefix_match_at_zero_inv` + `pocket_prefix_continue (sd := s)` on EACH fixed `x_c`-fiber
- l.696: On each fixed `x_c`-fiber (which fixes `M`, `ch_P`, `w_P`, AND `z_c = Φ_n x_c`, hence `ch_A`, `w_A`, hence `q_n` via `hcomm`):
- l.697: choose the canonical fiber pocket `(q_x, M_x)` when one exists with `StepPocketCoupling`, and put `PocketPolySamples + G_id + ae_trace_ne_bad_and_marks` into `B_X x_c`
- l.744: Existence of a fiber-canonical conformal-at-`0` pocket `(q_x, M_x)` matching `(chA, wA, chP, wP)`

## Useful lemmas

- `ae_of_tower_disintegrate`, `pocket_prefix_continue (sd := s)`, `ae_fixedPolySamples`, `ae_pocketPolySamples`, `ae_trace_ne_bad_and_marks`, `finite_life_endpoint_on_side`.

## Traps

- `polyBankA_good … cs.2.1` → `cs.2.choose_spec` (4 places).
- General traps are in PLAN.md, section "Recurring errors". Read them once before the first repair.

## Done when

`errs.py StepMatch` shows 0 errors after `dev.sh StepMatch`, no `sorry`, then the acceptance steps of PLAN.md.
