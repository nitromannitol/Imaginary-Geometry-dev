# 7.4/04 · RandomLocality-prefix

File `IGBlueprint/Lib/N7_4RandomLocality.lean` (2585 lines). Requires: 7.4/03.

**State.** One error left at 01:04 UTC (the name `WangWu.exists_ratPt_dist_lt`, repaired since with the full namespace and `import InteractingSLE.WangWu.Prop420Ext`). `given_unique_of_fst_eq` has the proof of `joint_eq_of_fst_and_given` (Assembly) and must work for finite measures.

## Statements (exact, copied from the file)

```lean
theorem tail_above {X Y : Curve} {Φ : SphereMap} {K : Set Sph} (hK : IsCompact K)
    (hXK : X.trace ⊆ K) (hΦ : ContinuousOn Φ K) (hΦi : InjOn Φ K) (hX : X.Simple)
    (hY : Y.Simple) {t s r : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hs : 0 < s) (hs1 : s ≤ 1)
    (hr : 0 ≤ r) (hrs : r < s) (hpre : (X.part 0 t).map Φ = Y.part 0 s) :
    ∃ u r', 0 ≤ u ∧ u < t ∧ r ≤ r' ∧ r' < s ∧ Y.part r' s = (X.part u t).map Φ := by

theorem piece_of_physical {A B : BankView} {C : Cap} {v : ℝ} {s : Side}
    (hA : A.good C v s) (hB : B.good C v s) {F : SphereMap}
    (hF : ContinuousOn F (B.neighborhood C))
    (hAB : EqOn A.f (F ∘ B.f) (closure (onSphere C.inside)))
    {c d : Curve} {u t r q : ℝ} (hr : 0 ≤ r) (hrq : r ≤ q) (hq : q ≤ 1)
    (hd : d.run '' Icc r q ⊆ B.neighborhood C) (he : c.part u t = (d.part r q).map F) :
    A.piece C c u t = B.piece C d r q := by

theorem pocket_prefix_continue {sd : Side} {k : ℝ} {w₀ v₀ : Word} {U : Curve} {q : Pocket}
    {a b : Stage} {h : HField}
    (hw₀ : w₀.ready) (hv₀ : v₀.ready)
    (hUs : U.Simple) (hUh : halfChord U) (hUopp : Disjoint U.realTrace sd.ray)
    (hq_of : q.ofChord U) (hq_s : q.side = sd) (hq_b : q.base = sd.physicalRay)
    (hmk : ∀ x ∈ sd.ray, x ∉ v₀.marks ↔ q.atReal x ∉ w₀.marks)
    (hcum : ∀ x ∈ sd.ray, v₀.cum sd |x| = w₀.cum sd |q.atReal x|)
    (hcum_gt : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ z ∈ sd.ray, a.path.run s = realPt z → -2 < w₀.cum sd |z|)
    {G_int : N4_6ReceiverSample.ReferenceGraphs}
    {G_real : SideRealCapIndex w₀ sd → N4_6ReceiverSample.ReferenceGraphs}
    {D_poly : ∀ cs : GoodPolyIndex w₀ sd, ∀ i : N6_4.IntDiskIndex N6_4.stdCap,
      N6_4.IntDiskCharts N6_4.stdCap (polyBankA w₀ cs.1) i}
    {R_poly : ∀ cs : GoodPolyIndex w₀ sd, ∀ i : N6_4.IntChartIndex N6_4.stdCap,
      N6_4.IntReceiverCharts N6_4.stdCap (polyBankA w₀ cs.1) w₀ i (D_poly cs i.1)}
    {D_real : ∀ qr : SideRealCapIndex w₀ sd, ∀ i : N4_6ReceiverIndex.DiskIndex N6_4.stdCap,
      N4_6ReceiverCharts.DiskCharts N6_4.stdCap (N6_4.bankA w₀ qr.1.1 qr.1.2) i}
    {R_real : ∀ qr : SideRealCapIndex w₀ sd, ∀ i : N4_6ReceiverIndex.ChartIndex N6_4.stdCap,
      N4_6ReceiverCharts.ReceiverCharts N6_4.stdCap (N6_4.bankA w₀ qr.1.1 qr.1.2) w₀ i (D_real qr i.1)}
    {D_polyB : ∀ (cs : GoodPolyIndex w₀ sd), (polyBankB v₀ q cs.1).good N6_4.stdCap (polyBankVal w₀ sd cs.1) sd →
      ∀ i : N6_4.IntDiskIndex N6_4.stdCap, N6_4.IntDiskCharts N6_4.stdCap (polyBankB v₀ q cs.1) i}
    {R_polyB : ∀ (cs : GoodPolyIndex w₀ sd) (hg : (polyBankB v₀ q cs.1).good N6_4.stdCap (polyBankVal w₀ sd cs.1) sd),
      ∀ i : N6_4.IntChartIndex N6_4.stdCap,
        N6_4.IntReceiverCharts N6_4.stdCap (polyBankB v₀ q cs.1) v₀ i (D_polyB cs hg i.1)}
    {D_realB : ∀ (qr : SideRealCapIndex w₀ sd),
      (bankB_inv v₀ q qr.1.1 qr.1.2).good N6_4.stdCap (w₀.cum sd |(qr.1.1 : ℝ) - qr.1.2|) sd →
      ∀ i : N4_6ReceiverIndex.DiskIndex N6_4.stdCap,
        N4_6ReceiverCharts.DiskCharts N6_4.stdCap (bankB_inv v₀ q qr.1.1 qr.1.2) i}
    {R_realB : ∀ (qr : SideRealCapIndex w₀ sd)
      (hg : (bankB_inv v₀ q qr.1.1 qr.1.2).good N6_4.stdCap (w₀.cum sd |(qr.1.1 : ℝ) - qr.1.2|) sd),
      ∀ i : N4_6ReceiverIndex.ChartIndex N6_4.stdCap,
        N4_6ReceiverCharts.ReceiverCharts N6_4.stdCap (bankB_inv v₀ q qr.1.1 qr.1.2) v₀ i (D_realB qr hg i.1)}
    (hsa : FixedPolySamples k w₀ sd G_int G_real D_poly R_poly D_real R_real a h)
    (hsb : PocketPolySamples k w₀ v₀ sd q G_int G_real D_polyB R_polyB D_realB R_realB b (q.inPocket k h))
    (ha_s : a.path.Simple) (hb_s : b.path.Simple)
    (ha_tr : a.path.trace ⊆ closure half) (hb_tr : b.path.trace ⊆ closure half)
    (ha_0 : a.path.start = pt 0) (hb_0 : b.path.start = pt 0)
    (hb_mk : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ s ∈ Ioo (0 : ℝ) 1, q.chart (b.path.run t) = a.path.run s →
      ∀ x ∈ v₀.marks, x ∈ sd.ray → b.path.run t ≠ realPt x)
    (hstart : ∃ t₀ ∈ Ioo (0 : ℝ) 1, ∃ s₀ ∈ Ioo (0 : ℝ) 1, (b.path.part 0 t₀).map q.chart = a.path.part 0 s₀) :
    (b.path.map q.chart = a.path) ∨
    (∃ t ∈ Ioo (0 : ℝ) 1, ∃ s ∈ Ioo (0 : ℝ) 1,
      (b.path.part 0 t).map q.chart = a.path.part 0 s ∧
      b.path.run t ∈ sd.opp.physicalRay ∧ a.path.run s = q.chart (b.path.run t)) ∨
    (∃ s ∈ Ioo (0 : ℝ) 1, b.path.map q.chart = a.path.part 0 s ∧ q.chart b.path.finish = a.path.run s) ∨
    (∃ t ∈ Ioo (0 : ℝ) 1, (b.path.part 0 t).map q.chart = a.path ∧ q.chart (b.path.run t) = a.path.finish) := by

theorem given_unique_of_fst_eq {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {J₁ J₂ : Measure (X × Y)} [IsFiniteMeasure J₁] [IsFiniteMeasure J₂]
    {K : X → Measure Y}
    (hfst : J₁.map Prod.fst = J₂.map Prod.fst)
    (hG₁ : Given J₁ Prod.fst Prod.snd K) (hG₂ : Given J₂ Prod.fst Prod.snd K) :
    J₁ = J₂ := by

```

## Route

`pocket_prefix_continue`: take the longest common prefix of `b.path.map q.chart` and `a.path`. If it is proper, its tip is either interior (use `N6_4.compare_interior_pieces` with the polynomial bank through `exists_ratPoly_bank`), or real on `sd.ray` (use the capped affine bank `bankB_inv`, the lemma `tail_above`, and `piece_of_physical`), or one of the excluded cases of the conclusion.
Both lemmas before it are proved. Only recheck; repair what the compiler still reports.

## Useful lemmas

- `exists_ratPoly_bank hq_of hq_s hM_fin hz₀` (RatPoly), `polyBankA_good`, `polyBankB_good`, `polyBank_read_eq`, `bankB_inv_good_and_read` (PocketBank).
- `N6_4.exists_map_clock`, `N6_4.int_visit_of_not_alive`, `int_visit_of_not_alive_left` (this file).

## Traps

- `rw` with an equality of subtypes such as `φ t = ⟨u, _⟩` fails: use `congrArg Subtype.val`.
- General traps are in PLAN.md, section "Recurring errors". Read them once before the first repair.

## Done when

`errs.py RandomLocality` shows 0 errors after `dev.sh RandomLocality`, no `sorry`, then the acceptance steps of PLAN.md.
