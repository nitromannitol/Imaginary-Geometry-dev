# 7.4/19 · StepCoupling

File `IGBlueprint/Lib/N7_4StepCoupling.lean` (1361 lines). Requires: 7.4/17, 7.4/18.

**State.** About 60 errors in the old census (35 in `stepCoupling_connect`; `stepCoupling_active` hides more).

## Statements (exact, copied from the file)

```lean
theorem condKernel_map_eq_of_ambStep_fresh {k : ℝ} {p : Profile} {s : Side}
    (hk : ordinary k) (hp : p.valid) (hend : p.endsOK) (hreq : p.required s)
    (hsamp : Sampler sampleStage) (n : ℕ)
    (hG_amb : Given (((p.actual k).field k).restrict {h | (ambCodeN p k s n h).1.2.2.1 = false})
      (ambHistCode p k s n) (fun h => (ambCodeN p k s n h).2) (fun z => (z (Fin.last n)).2.1.field k)) :
    let ν_r := (paired k (p.actual k)).restrict {z : Curve × HField | (ambCodeN p k s n z.2).1.2.2.1 = false}
    let Z_enc : Curve × HField → (Fin (n + 1) → CursorCodeSB) :=
      fun z i => encodeCursorCode (ambHistCode p k s n z.2 i)
    ∀ᵐ z_c ∂ν_r.map Z_enc,
      let w_A := (decodeCursorCode (z_c (Fin.last n))).2.1
      (((ν_r.map (fun ω => (Z_enc ω, ω))).condKernel z_c).map (fun ω => (ambCodeN p k s n ω.2).2)) =
        w_A.field k := by

theorem condKernel_map_eq_of_pocStep_fresh {k : ℝ} {p : Profile} {s : Side}
    (hk : ordinary k) (hp : p.valid) (hend : p.endsOK) (hreq : p.required s)
    (hsamp : Sampler sampleStage) {R_inp_s : Curve × HField → HField} (hRm : Measurable R_inp_s) (n : ℕ)
    (hG_poc : Given ((restrictedPaired p k).restrict {z | (pocCodeN k p s R_inp_s n z).1.2.2.1 = false})
      (fun z => (z.1, pocHistCode k p s R_inp_s n z))
      (fun z => (pocCodeN k p s R_inp_s n z).2) (fun x => (x.2 (Fin.last n)).2.1.field k)) :
    let μ_P := (restrictedPaired p k).restrict {z | (pocCodeN k p s R_inp_s n z).1.2.2.1 = false}
    let X_enc : Curve × HField → Curve × (Fin (n + 1) → CursorCodeSB) :=
      fun z => (z.1, fun i => encodeCursorCode (pocHistCode k p s R_inp_s n z i))
    ∀ᵐ x_c ∂μ_P.map X_enc,
      let w_P := (decodeCursorCode (x_c.2 (Fin.last n))).2.1
      (((μ_P.map (fun ω => (X_enc ω, ω))).condKernel x_c).map (fun ω => (pocCodeN k p s R_inp_s n ω).2)) =
        w_P.field k := by

structure StepPocketCoupling (k : ℝ) (s : Side) (M : Curve) (n : ℕ) (c_A c_P : Cursor) : Prop where
  done_eq : c_A.done = c_P.done
  past_eq : c_A.past = c_P.past.map (incident M s.sign).chart
  past_trace_sub_P : c_P.past.trace ⊆ closure half
  active_conj : c_A.done = false →
    ∃ (q_n : Pocket) (M_n : Curve),
      M_n.Simple ∧ halfChord M_n ∧ Disjoint M_n.realTrace s.ray ∧
      q_n.ofChord M_n ∧ q_n.side = s ∧ q_n.base = s.physicalRay ∧
      q_n.chart (pt 0) = pt 0 ∧ q_n.chart pole = pole ∧
      EqOn (c_A.chart ∘ q_n.chart) ((incident M s.sign).chart ∘ c_P.chart) (closure half) ∧
      q_n.inPocket k c_A.h = c_P.h ∧
      (∀ x ∈ s.ray, x ∈ c_P.w.marks ↔ q_n.atReal x ∈ c_A.w.marks) ∧
      (∀ x ∈ s.ray, c_P.w.cum s |x| = c_A.w.cum s |q_n.atReal x|) ∧
      c_P.w.cum s 0 = c_A.w.cum s 0 ∧
      (0 < n →
        (∀ d : Side, c_P.w.cum d 0 = c_A.w.cum d 0) ∧
        ∃ r₀ > 0,
          (∀ x ∈ Ioo (-r₀) r₀, ∃ y : ℝ, q_n.chart (realPt x) = realPt y ∧ (x < 0 → y < 0) ∧ (0 < x → 0 < y)) ∧
          (∀ x ∈ Ioo (-r₀) r₀, Tendsto q_n.arg (𝓝[H] (x : ℂ)) (𝓝 0)))

theorem stepCoupling_connect {k : ℝ} {s : Side} {M : Curve} {n : ℕ} {c_A c_P : Cursor}
    (hk : ordinary k)
    (hMs : M.Simple) (hMh : halfChord M) (hMf : Disjoint M.realTrace s.ray)
    (hordA : c_A.w.ordered) (hordP : c_P.w.ordered)
    (hoppA : ∀ r : ℝ, 0 ≤ r → avoid k ≤ c_A.w.cum s.opp r)
    (hoppP : ∀ r : ℝ, 0 ≤ r → avoid k ≤ c_P.w.cum s.opp r)
    (hchA_c : ContinuousOn c_A.chart (closure half)) (hchA_m : MapsTo c_A.chart (closure half) (closure half))
    (hchP_c : ContinuousOn c_P.chart (closure half)) (hchP_m : MapsTo c_P.chart (closure half) (closure half))
    (hfinA : c_A.past.finish = c_A.chart (pt 0)) (hfinP : c_P.past.finish = c_P.chart (pt 0))
    (hcp : StepPocketCoupling k s M n c_A c_P)
    (hdfA : c_A.done = false) (hnrA : ¬ c_A.w.ready) :
    ¬ c_P.w.ready ∧ StepPocketCoupling k s M (n + 1) (c_A.step k s) (c_P.step k s) := by

theorem stepCoupling_active {k : ℝ} {s : Side} {M : Curve} {n : ℕ} {c_A c_P : Cursor}
    (hk : ordinary k)
    (hMs : M.Simple) (hMh : halfChord M) (hMf : Disjoint M.realTrace s.ray)
    (hordA : c_A.w.ordered) (hordP : c_P.w.ordered)
    (hoppA : ∀ r : ℝ, 0 ≤ r → avoid k ≤ c_A.w.cum s.opp r)
    (hoppP : ∀ r : ℝ, 0 ≤ r → avoid k ≤ c_P.w.cum s.opp r)
    (hchA_c : ContinuousOn c_A.chart (closure half)) (hchA_m : MapsTo c_A.chart (closure half) (closure half))
    (hchP_c : ContinuousOn c_P.chart (closure half)) (hchP_m : MapsTo c_P.chart (closure half) (closure half))
    (hfinA : c_A.past.finish = c_A.chart (pt 0)) (hfinP : c_P.past.finish = c_P.chart (pt 0))
    (hcp : StepPocketCoupling k s M n c_A c_P)
    (hdfA : c_A.done = false) (hrdyA : c_A.w.ready) (hrdyP : c_P.w.ready)
    (hga : (sampleStage (k, c_A.w, c_A.h)) ∈ N4_6Gen.Gen)
    (hsa : sampleStage (k, c_A.w, c_A.h) ∈ N2_8Transfer.G8)
    (hposa : 0 < (sampleStage (k, c_A.w, c_A.h)).life)
    (hopp_a : Disjoint (sampleStage (k, c_A.w, c_A.h)).path.realTrace s.opp.ray)
    (hfin_a_ok : (sampleStage (k, c_A.w, c_A.h)).life ≠ ⊤ →
      let a := sampleStage (k, c_A.w, c_A.h)
      let T := a.life.toNNReal
      ¬ (a.reword c_A.w T).ready ∧ (a.reword c_A.w T).ordered ∧
      (∀ i : Fin c_A.w.left.length,
        a.toDrive.left c_A.w i T = -InteractingSLE.MartChar.RealFlow.rightImg
          (fun r => -a.toDrive.realDriver r) (-c_A.w.xL i) T) ∧
      (∀ j : Fin c_A.w.right.length,
        a.toDrive.right c_A.w j T = InteractingSLE.MartChar.RealFlow.rightImg
          a.toDrive.realDriver (c_A.w.xR j) T))
    (hgb : (sampleStage (k, c_P.w, c_P.h)) ∈ N4_6Gen.Gen)
    (hsb : sampleStage (k, c_P.w, c_P.h) ∈ N2_8Transfer.G8)
    (hposb : 0 < (sampleStage (k, c_P.w, c_P.h)).life)
    (hopp_b : Disjoint (sampleStage (k, c_P.w, c_P.h)).path.realTrace s.opp.ray)
    (hfin_b_ok : (sampleStage (k, c_P.w, c_P.h)).life ≠ ⊤ →
      let b := sampleStage (k, c_P.w, c_P.h)
      let T := b.life.toNNReal
      ¬ (b.reword c_P.w T).ready ∧ (b.reword c_P.w T).ordered ∧
      (∀ i : Fin c_P.w.left.length,
        b.toDrive.left c_P.w i T = -InteractingSLE.MartChar.RealFlow.rightImg
          (fun r => -b.toDrive.realDriver r) (-c_P.w.xL i) T) ∧
      (∀ j : Fin c_P.w.right.length,
        b.toDrive.right c_P.w j T = InteractingSLE.MartChar.RealFlow.rightImg
          b.toDrive.realDriver (c_P.w.xR j) T))
    (hmatch_ab : ∀ q_n : Pocket, ∀ M_n : Curve,
      M_n.Simple → halfChord M_n → Disjoint M_n.realTrace s.ray →
      q_n.ofChord M_n → q_n.side = s → q_n.base = s.physicalRay →
      q_n.chart (pt 0) = pt 0 → q_n.chart pole = pole →
      EqOn (c_A.chart ∘ q_n.chart) ((incident M s.sign).chart ∘ c_P.chart) (closure half) →
      (sampleStage (k, c_P.w, c_P.h)).path.map q_n.chart = (sampleStage (k, c_A.w, c_A.h)).path) :
    StepPocketCoupling k s M (n + 1) (c_A.step k s) (c_P.step k s) := by

theorem stepCoupling_det_next {k : ℝ} {p : Profile} {s : Side} {R_inp_s : Curve × HField → HField}
    {n : ℕ} {z₁ z₂ : Curve × HField}
    (hM1 : z₁.1.Simple ∧ halfChord z₁.1 ∧ Disjoint z₁.1.realTrace s.ray)
    (hprev : ambHistCode p k s n z₁.2 = ambHistCode p k s n z₂.2)
    (hinv1_n : (ambCodeN p k s n z₁.2).1.2.2.1 = (ambCursor p k s z₁.2 n).done ∧
      (ambCodeN p k s n z₁.2).1.2.1 = (ambCursor p k s z₁.2 n).w ∧
      (ambCodeN p k s n z₁.2).2 = (ambCursor p k s z₁.2 n).h ∧
      (ambCodeN p k s n z₁.2).1.2.2.2 = (ambCursor p k s z₁.2 n).past ∧
      ContinuousOn (ambCursor p k s z₁.2 n).chart (closure half) ∧
      InjOn (ambCursor p k s z₁.2 n).chart (closure half) ∧
      (∀ ζ : N42_1ChartRead.K, (ambCodeN p k s n z₁.2).1.1 ζ = (ambCursor p k s z₁.2 n).chart ζ) ∧
      ((ambCursor p k s z₁.2 n).done = false → (ambCursor p k s z₁.2 n).w.ready →
        (sampleStage (k, (ambCursor p k s z₁.2 n).w, (ambCursor p k s z₁.2 n).h)) ∈ N4_6Gen.Gen))
    (hinv2_n : (ambCodeN p k s n z₂.2).1.2.2.1 = (ambCursor p k s z₂.2 n).done ∧
      (ambCodeN p k s n z₂.2).1.2.1 = (ambCursor p k s z₂.2 n).w ∧
      (ambCodeN p k s n z₂.2).2 = (ambCursor p k s z₂.2 n).h ∧
      (ambCodeN p k s n z₂.2).1.2.2.2 = (ambCursor p k s z₂.2 n).past ∧
      ContinuousOn (ambCursor p k s z₂.2 n).chart (closure half) ∧
      InjOn (ambCursor p k s z₂.2 n).chart (closure half) ∧
      (∀ ζ : N42_1ChartRead.K, (ambCodeN p k s n z₂.2).1.1 ζ = (ambCursor p k s z₂.2 n).chart ζ) ∧
      ((ambCursor p k s z₂.2 n).done = false → (ambCursor p k s z₂.2 n).w.ready →
        (sampleStage (k, (ambCursor p k s z₂.2 n).w, (ambCursor p k s z₂.2 n).h)) ∈ N4_6Gen.Gen))
    (hpast1 : (ambCodeN p k s (n + 1) z₁.2).1.2.2.2 =
      ((pocCodeN k p s R_inp_s (n + 1) z₁).1.2.2.2).map (incident z₁.1 s.sign).chart)
    (hpast2 : (ambCodeN p k s (n + 1) z₂.2).1.2.2.2 =
      ((pocCodeN k p s R_inp_s (n + 1) z₂).1.2.2.2).map (incident z₂.1 s.sign).chart)
    (hjoin1 : (ambCodeN p k s n z₁.2).1.2.2.1 = false → (ambCodeN p k s n z₁.2).1.2.1.ready →
      (ambCodeN p k s (n + 1) z₁.2).1.2.2.2 =
        (ambCursor p k s z₁.2 n).past.join
          ((sampleStage (k, (ambCursor p k s z₁.2 n).w, (ambCursor p k s z₁.2 n).h)).path.map (ambCursor p k s z₁.2 n).chart))
    (hjoin2 : (ambCodeN p k s n z₂.2).1.2.2.1 = false → (ambCodeN p k s n z₂.2).1.2.1.ready →
      (ambCodeN p k s (n + 1) z₂.2).1.2.2.2 =
        (ambCursor p k s z₂.2 n).past.join
          ((sampleStage (k, (ambCursor p k s z₂.2 n).w, (ambCursor p k s z₂.2 n).h)).path.map (ambCursor p k s z₂.2 n).chart))
    (hEqX : (z₁.1, pocHistCode k p s R_inp_s (n + 1) z₁) = (z₂.1, pocHistCode k p s R_inp_s (n + 1) z₂)) :
    ambHistCode p k s (n + 1) z₁.2 = ambHistCode p k s (n + 1) z₂.2 := by

```

## Route

The two `condKernel` lemmas: `Given` with a kernel K determines the disintegration, so `given_unique_of_fst_eq` applied to `μ.map (Z, X)` gives `condKernel = K` a.e. Prove ONE general lemma `condKernel_map_of_given (hF hG : Measurable _) (h : Given μ F G K) : ∀ᵐ z ∂μ.map F, ((μ.map fun ω => (F ω, ω)).condKernel z).map G = K z` and use it twice.
`stepCoupling_connect`: both words have their first site at x_P and x_A = q_n.atReal x_P; both cursors translate; the new pocket is `pocket_ofChord_translate_conj`; marks and weights by RootMarks.
`stepCoupling_active`: both lives are finite or both infinite (the paths correspond, `life_top_of_finish_pole`). Infinite: both cursors are done, only the past clause. Finite: `ZipConj.recStage_of_gen` for each stage gives `RecStage`, and the accepted `ZipConj.exists_conj_pocket hq hqs hqb hq0 hq1 ha hb hab` gives the whole new pocket: curve, chart commutation, field identity, the boundary correspondence (exactly the hypothesis `hreal_step` of the `reword_*` lemmas of 7.4/18) and conformality near 0. What remains is the past clause (`join_map_on`) and the word clauses.

Outline of `stepCoupling_connect` (comments of the proof; line numbers of today):

- l.237: Since `c_A.w.cum s.opp 0 ≥ avoid k > -2` and `¬ c_A.w.ready`, we have `c_A.w.cum s 0 ≤ -2`, hence `c_P.w.cum s 0 ≤ -2`, hence `¬ c_P.w.ready`
- l.256: On `s.ray`, `x ∈ w.sites s ↔ x ∈ w.marks` for any ordered word
- l.332: Because `q_n.atReal` is strictly monotone on `s.ray` matching `sites s ∩ s.ray`, `q_n.atReal x_P = x_A`
- l.389: Build `q_{n+1}` = `translate (-x_A) ∘ q_n ∘ translate x_P` and `M_{n+1} = join (linePiece 0 (-x_A)) (M_n.map (translate (-x_A)))`
- l.396: Prove `linePiece 0 x_P` maps to `linePiece 0 x_A` under `q_n.chart`
- l.486: Verify all properties of `q_next` and `M_next`
- l.601: Word marks & cumulative match for `atNewRoot`:
- l.614: A point `z ∈ s.ray` is in `jumpSet (w.heights k) (marksF w)` iff `w.cum s` jumps at `|z|`
- l.615: Since `q_n.atReal` is a homeomorphism `s.ray ≃ₜ s.ray` with `c_P.w.cum s |u| = c_A.w.cum s |q_n.atReal u|`,
- l.616: `x + x_P` is a genuine jump of `c_P.w` iff `q_n.atReal (x + x_P)` is a genuine jump of `c_A.w`
- l.927: Transfer via continuity of `q_n.atReal` and `q_n.realInv` on `s.ray`
- l.996: Immediately on the `s.opp`-side of `x_P` / `x_A` (between `0` and `x_P` / `x_A`), there are NO marks of `c_P.w` / `c_A.w`,
- l.997: so the height is `c_P.w.cum s 0 = c_A.w.cum s 0`
- l.1003: Conformal at `0` on `(-|x_P|/2, |x_P|/2)`

Outline of `stepCoupling_active` (comments of the proof; line numbers of today):

- l.1138: Past equality `c_A.past.join (a.path.map c_A.chart) = (c_P.past.join (b.path.map c_P.chart)).map q_M.chart`:
- l.1154: `a.life = ⊤ ↔ b.life = ⊤` (via `a.path.finish = pole ↔ b.path.finish = pole`)
- l.1213: Construct the post-cut pocket `q_next` and curve `M_next` via `a.zipChart T_a` and `b.zipChart T_b`
- l.1217: Chart commutation: `(c_A.chart ∘ a.zipChart T_a) ∘ q_next.chart = q_M.chart ∘ (c_P.chart ∘ b.zipChart T_b)`
- l.1222: Field identity: `q_next.inPocket k (a.active k c_A.h T_a) = b.active k c_P.h T_b`
- l.1225: Word correspondence on `s.ray` via `reword_readings_of_force_eq` + `hreal_step`
- l.1234: Exact `cum` equality at `0` on BOTH sides `s` (by `reword_cum_at_newRecord`) and `s.opp` (both `= 0` on the new active flank)

## Useful lemmas

- `N14_1.lift_comp_on`, `ends_map_on`, `join_map_on`, `N14_1.given_map hmeas hF hG h`, `given_transport`.
- `N4_5CapacityRead.stage_eq_of_path_eq` for `stepCoupling_det_next`.

## Traps

- `active_path_simple_finite` does not exist: use `injOn_of_G8`.
- The encoding `CursorCodeSB` is there only to have a standard Borel space.
- General traps are in PLAN.md, section "Recurring errors". Read them once before the first repair.

## Done when

`errs.py StepCoupling` shows 0 errors after `dev.sh StepCoupling`, no `sorry`, then the acceptance steps of PLAN.md.
