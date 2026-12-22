# 7.4/18 · PocketConj

File `IGBlueprint/Lib/N7_4PocketConj.lean` (843 lines). Requires: 7.4/09, 7.4/10.

**State.** About 65 errors in the old census (28 in `pocket_ofChord_translate_conj`).

## Statements (exact, copied from the file)

```lean
theorem pocket_ofChord_translate_conj {s : Side} {M_n M_next : Curve} {q_n : Pocket} {x_P x_A : ℝ}
    (hqn : q_n.ofChord M_n) (hqn_s : q_n.side = s) (hqn_b : q_n.base = s.physicalRay)
    (hqn0 : q_n.chart (pt 0) = pt 0) (hqn1 : q_n.chart pole = pole)
    (hxP : x_P ∈ s.ray) (hxA : x_A ∈ s.ray) (hq_xP : q_n.chart (realPt x_P) = realPt x_A)
    (hMns : M_n.Simple) (hMnh : halfChord M_n) (hMnf : Disjoint M_n.realTrace s.ray)
    (hMnext_def : M_next = (linePiece 0 (-x_A)).join (M_n.map (translate (-x_A : ℂ))))
    (hMnext_s : M_next.Simple) (hMnext_h : halfChord M_next) (hMnext_f : Disjoint M_next.realTrace s.ray) :
    let dom_next : Window := ⟨(fun z : ℂ => z - (x_A : ℂ)) '' points q_n.dom,
      (Homeomorph.subRight (x_A : ℂ)).isOpenMap _ q_n.dom.isOpen⟩
    let q_next : Pocket :=
      ⟨s, 0, 1, dom_next, translate (-x_A : ℂ) ∘ q_n.chart ∘ translate (x_P : ℂ),
        fun z => q_n.arg (z + (x_P : ℂ))⟩
    q_next.ofChord M_next := by

theorem ambCursor_chart_injOn_all {k : ℝ} {p : Profile} {s : Side} {h : HField} (hk : ordinary k)
    (hinv : ∀ n : ℕ, (ambCursor p k s h n).w.ordered ∧
      (∀ r : ℝ, 0 ≤ r → avoid k ≤ (ambCursor p k s h n).w.cum s.opp r) ∧
      ((ambCursor p k s h n).done = false → (ambCursor p k s h n).w.ready →
        let a := sampleStage (k, (ambCursor p k s h n).w, (ambCursor p k s h n).h)
        a ∈ N4_6Gen.Gen ∧ a ∈ N2_8Transfer.G8 ∧ 0 < a.life ∧ Disjoint a.path.realTrace s.opp.ray ∧
          ZipConj.Lands a (ambCursor p k s h n).w)) :
    ∀ n : ℕ, InjOn (ambCursor p k s h n).chart (closure half) := by

theorem reword_cum_opp_zero_of_newRecord {w : Word} {s : Side} {a : Stage} {T : ℝ≥0}
    (hw : w.ordered) (hord : (a.reword w T).ordered)
    (hg : a.generated) (hW : Continuous a.W) (hW0 : a.W 0 = 0)
    (hT : 0 < T) (hTl : (T : ℝ≥0∞) ≤ a.life)
    (hL : ∀ i : Fin w.left.length,
      a.toDrive.left w i T = -InteractingSLE.MartChar.RealFlow.rightImg
        (fun r => -a.toDrive.realDriver r) (-w.xL i) T)
    (hR : ∀ j : Fin w.right.length,
      a.toDrive.right w j T = InteractingSLE.MartChar.RealFlow.rightImg
        a.toDrive.realDriver (w.xR j) T)
    (hrec : N2_8.NewRecord a s T) :
    (a.reword w T).cum s.opp 0 = 0 := by

theorem reword_marks_iff_of_zip_conj {w_A w_P : Word} {s : Side} {a b : Stage} {T_a T_b : ℝ≥0}
    {q_n q_next : Pocket} {M_n M_next : Curve}
    (hordA : w_A.ordered) (hordA' : (a.reword w_A T_a).ordered)
    (hordP : w_P.ordered) (hordP' : (b.reword w_P T_b).ordered)
    (hga : a.generated) (hWa : Continuous a.W) (hWa0 : a.W 0 = 0) (hTa : 0 < T_a) (hTal : (T_a : ℝ≥0∞) ≤ a.life)
    (hLa : ∀ i : Fin w_A.left.length, a.toDrive.left w_A i T_a = -InteractingSLE.MartChar.RealFlow.rightImg (fun r => -a.toDrive.realDriver r) (-w_A.xL i) T_a)
    (hRa : ∀ j : Fin w_A.right.length, a.toDrive.right w_A j T_a = InteractingSLE.MartChar.RealFlow.rightImg a.toDrive.realDriver (w_A.xR j) T_a)
    (hgb : b.generated) (hWb : Continuous b.W) (hWb0 : b.W 0 = 0) (hTb : 0 < T_b) (hTbl : (T_b : ℝ≥0∞) ≤ b.life)
    (hLb : ∀ i : Fin w_P.left.length, b.toDrive.left w_P i T_b = -InteractingSLE.MartChar.RealFlow.rightImg (fun r => -b.toDrive.realDriver r) (-w_P.xL i) T_b)
    (hRb : ∀ j : Fin w_P.right.length, b.toDrive.right w_P j T_b = InteractingSLE.MartChar.RealFlow.rightImg b.toDrive.realDriver (w_P.xR j) T_b)
    (hqn : q_n.ofChord M_n) (hqn_s : q_n.side = s) (hqn_b : q_n.base = s.physicalRay) (hqn0 : q_n.chart (pt 0) = pt 0) (hqn1 : q_n.chart pole = pole)
    (hqn' : q_next.ofChord M_next) (hqn'_s : q_next.side = s) (hqn'_b : q_next.base = s.physicalRay) (hqn'0 : q_next.chart (pt 0) = pt 0) (hqn'1 : q_next.chart pole = pole)
    (hmk : ∀ y ∈ s.ray, y ∈ w_P.marks ↔ q_n.atReal y ∈ w_A.marks)
    (hreal_step : ∀ x ∈ s.ray, ∃ y_b ∈ s.ray,
      extendFrom H (b.unzip T_b) (x : ℂ) = (y_b : ℂ) ∧ (y_b : ℂ) ∉ b.track T_b ∧
      extendFrom H (a.unzip T_a) ((q_next.atReal x : ℝ) : ℂ) = ((q_n.atReal y_b : ℝ) : ℂ) ∧
      ((q_n.atReal y_b : ℝ) : ℂ) ∉ a.track T_a ∧
      (∀ y ∈ s.ray, (y : ℂ) ∉ b.track T_b →
        ((∃ u, IsForwardSol b.toDrive.realDriver (y : ℂ) T_b u ∧ u T_b = (x : ℂ)) ↔ y = y_b)) ∧
      (∀ y ∈ s.ray, (y : ℂ) ∉ a.track T_a →
        ((∃ u, IsForwardSol a.toDrive.realDriver (y : ℂ) T_a u ∧ u T_a = ((q_next.atReal x : ℝ) : ℂ)) ↔ y = q_n.atReal y_b)))
    (x : ℝ) (hx : x ∈ s.ray) :
    x ∈ (b.reword w_P T_b).marks ↔ q_next.atReal x ∈ (a.reword w_A T_a).marks := by

theorem reword_cum_eq_of_zip_conj {w_A w_P : Word} {s : Side} {a b : Stage} {T_a T_b : ℝ≥0}
    {q_n q_next : Pocket} {M_n M_next : Curve}
    (hordA : w_A.ordered) (hordA' : (a.reword w_A T_a).ordered)
    (hordP : w_P.ordered) (hordP' : (b.reword w_P T_b).ordered)
    (hga : a.generated) (hWa : Continuous a.W) (hWa0 : a.W 0 = 0) (hTa : 0 < T_a) (hTal : (T_a : ℝ≥0∞) ≤ a.life)
    (hLa : ∀ i : Fin w_A.left.length, a.toDrive.left w_A i T_a = -InteractingSLE.MartChar.RealFlow.rightImg (fun r => -a.toDrive.realDriver r) (-w_A.xL i) T_a)
    (hRa : ∀ j : Fin w_A.right.length, a.toDrive.right w_A j T_a = InteractingSLE.MartChar.RealFlow.rightImg a.toDrive.realDriver (w_A.xR j) T_a)
    (hgb : b.generated) (hWb : Continuous b.W) (hWb0 : b.W 0 = 0) (hTb : 0 < T_b) (hTbl : (T_b : ℝ≥0∞) ≤ b.life)
    (hLb : ∀ i : Fin w_P.left.length, b.toDrive.left w_P i T_b = -InteractingSLE.MartChar.RealFlow.rightImg (fun r => -b.toDrive.realDriver r) (-w_P.xL i) T_b)
    (hRb : ∀ j : Fin w_P.right.length, b.toDrive.right w_P j T_b = InteractingSLE.MartChar.RealFlow.rightImg b.toDrive.realDriver (w_P.xR j) T_b)
    (hqn : q_n.ofChord M_n) (hqn_s : q_n.side = s) (hqn_b : q_n.base = s.physicalRay) (hqn0 : q_n.chart (pt 0) = pt 0) (hqn1 : q_n.chart pole = pole)
    (hqn' : q_next.ofChord M_next) (hqn'_s : q_next.side = s) (hqn'_b : q_next.base = s.physicalRay) (hqn'0 : q_next.chart (pt 0) = pt 0) (hqn'1 : q_next.chart pole = pole)
    (hmk : ∀ y ∈ s.ray, y ∈ w_P.marks ↔ q_n.atReal y ∈ w_A.marks)
    (hcum : ∀ y ∈ s.ray, w_P.cum s |y| = w_A.cum s |q_n.atReal y|)
    (hreal_step : ∀ x ∈ s.ray, ∃ y_b ∈ s.ray,
      extendFrom H (b.unzip T_b) (x : ℂ) = (y_b : ℂ) ∧ (y_b : ℂ) ∉ b.track T_b ∧
      extendFrom H (a.unzip T_a) ((q_next.atReal x : ℝ) : ℂ) = ((q_n.atReal y_b : ℝ) : ℂ) ∧
      ((q_n.atReal y_b : ℝ) : ℂ) ∉ a.track T_a ∧
      (∀ y ∈ s.ray, (y : ℂ) ∉ b.track T_b →
        ((∃ u, IsForwardSol b.toDrive.realDriver (y : ℂ) T_b u ∧ u T_b = (x : ℂ)) ↔ y = y_b)) ∧
      (∀ y ∈ s.ray, (y : ℂ) ∉ a.track T_a →
        ((∃ u, IsForwardSol a.toDrive.realDriver (y : ℂ) T_a u ∧ u T_a = ((q_next.atReal x : ℝ) : ℂ)) ↔ y = q_n.atReal y_b)))
    (x : ℝ) (hx : x ∈ s.ray) :
    (b.reword w_P T_b).cum s |x| = (a.reword w_A T_a).cum s |q_next.atReal x| := by

theorem passWord_inSide_marks_iff_ambientWord {k : ℝ} {p : Profile} {s : Side} {M : Curve}
    (hp : p.valid) (hreq : p.required s)
    (hMs : M.Simple) (hMh : halfChord M) (hMf : Disjoint M.realTrace s.ray) :
    let q_M := incident M s.sign
    ∀ x ∈ s.ray, x ∈ (passWord k s ((p.wall s).inSide q_M)).marks ↔ q_M.atReal x ∈ (ambientWord p k s).marks := by

```

## Route

n2's proof is kept; it was drafted without a compiler, so the errors are elaboration errors, not gaps in the mathematics, unless noted here.
`pocket_ofChord_translate_conj`: `q_next` is `q_n` conjugated by two translations; every clause of `ofChord` transports along the homeomorphism `translate`. Use `pocketTransport`-type lemmas of Assembly if they fit, else clause by clause.
The three `reword_*` lemmas: ZipConj proves the same statements for the step it needs (`Lands`, the `frontImg` lemmas, `factor_of_component`). Compare the statements first; if ZipConj gives them, call it.

## Useful lemmas

- ZipConj: `alongRay_trace_cases`, `openTrace_of_simple`; `N42_1InverseOrder.inverse_live(_outward)`.
- `Wall.val_change_eq`, `passWord_cum_side/opp`, `ambientWord_cum_side hp k s hr`, `ambientWord_cum_opp hp k s hr`.

## Traps

- General traps are in PLAN.md, section "Recurring errors". Read them once before the first repair.

## Done when

`errs.py PocketConj` shows 0 errors after `dev.sh PocketConj`, no `sorry`, then the acceptance steps of PLAN.md.
