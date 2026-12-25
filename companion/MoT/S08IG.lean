import MoT.S07E
import MoT.S08FF
import MoT.S08ID
import MoT.S08IE

/-!
# Piece 8i1, part G: from the reverse driver to the chord

`chP a`: the marked path of the chord read backwards from the end `T` of the block (`chordTip`, `chordForce`); `chord_path_law`: with 7.5
(`S07E.reversed_block`) the pair `(T, path)` has the law of the reverse block. `chord_law` moves `block_law` to the chord.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint IGBlueprint.Lib
open QuantumZipper (fwdMap fwdMapInv fwdHull)
open scoped Real NNReal ENNReal Classical

namespace MoT.S08I
open Anc6 S05M6 Anc8 Sk08

/-- A block: its end and its marked path. -/
abbrev Blk : Type := ℝ≥0 × C(ℝ≥0, ℝ × ℝ)

/-- A marked path read backwards from the time `T`, centered at the driving point at `T`. -/
def rvs (p : C(ℝ≥0, ℝ × ℝ)) (T : ℝ≥0) : C(ℝ≥0, ℝ × ℝ) :=
  ⟨fun s => ((p (T - s)).1 - (p T).1, (p (T - s)).2 - (p T).1), by
    have h : Continuous fun s => p (T - s) := p.continuous.comp (continuous_const.sub continuous_id)
    exact ((continuous_fst.comp h).sub continuous_const).prodMk ((continuous_snd.comp h).sub continuous_const)⟩

theorem measurable_path_at {X : Type*} [MeasurableSpace X] {p : X → C(ℝ≥0, ℝ × ℝ)} (hp : Measurable p) {t : X → ℝ≥0} (ht : Measurable t) :
    Measurable fun x => p x (t x) :=
  S08F.measurable_at (fun s => (S08F.measurable_ev s).comp hp) ht

theorem measurable_rvs : Measurable fun x : Blk => ((x.1, rvs x.2 x.1) : Blk) := by
  refine measurable_fst.prodMk (ContinuousMap.measurable_iff_eval.2 fun s => ?_)
  have h1 := measurable_path_at (X := Blk) measurable_snd (measurable_fst.sub_const s)
  have h2 := measurable_path_at (X := Blk) measurable_snd measurable_fst
  exact ((measurable_fst.comp h1).sub (measurable_fst.comp h2)).prodMk ((measurable_snd.comp h1).sub (measurable_fst.comp h2))

/-- The driver and the force point of a chord as one continuous path. -/
def mrk (a : Stage) : C(ℝ≥0, ℝ × ℝ) := if h : Cts a then ⟨fun t => (a.W t, a.V .right 0 t), h.1.prodMk (h.2 _ _)⟩ else 0

theorem mrk_apply {a : Stage} (h : Cts a) (t : ℝ≥0) : mrk a t = (a.W t, a.V .right 0 t) := by rw [mrk, dite_eq_left h]; rfl

theorem measurable_mrk : Measurable mrk := by
  refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
  have e : (fun a => mrk a t) = fun a => if Cts a then (a.W t, a.V .right 0 t) else 0 := by
    funext a
    by_cases h : Cts a
    · rw [mrk_apply h, ite_eq_left h]
    · rw [ite_eq_right h, mrk, dite_eq_right h]; rfl
  rw [e]
  exact Measurable.ite measurableSet_cts ((measurable_W t).prodMk (measurable_V t)) measurable_const

/-- The block of the chord. -/
def chB (β : ℝ) (u : ℝ≥0) (a : Stage) : Blk := (endT β u a, rvs (mrk a) (endT β u a))

theorem measurable_chB (β : ℝ) (u : ℝ≥0) : Measurable (chB β u) :=
  measurable_rvs.comp ((measurable_endT β u).prodMk measurable_mrk)

theorem chB_path {β : ℝ} {u : ℝ≥0} {a : Stage} (h : Cts a) (s : ℝ≥0) :
    (chB β u a).2 s = (chordTip a (endT β u a) s, chordForce a (endT β u a) s) := by
  show ((mrk a (endT β u a - s)).1 - (mrk a (endT β u a)).1, (mrk a (endT β u a - s)).2 - (mrk a (endT β u a)).1) = _
  rw [mrk_apply h, mrk_apply h]; rfl

/-- The record of the chord is a Borel function of the chord, also on the paths which are not continuous. -/
theorem measurable_rec (β : ℝ) (u s : ℝ≥0) : Measurable fun a : Stage => (chordTip a (endT β u a) s, chordForce a (endT β u a) s) := by
  have e : (fun a : Stage => (chordTip a (endT β u a) s, chordForce a (endT β u a) s)) =
      fun a => if Cts a then (chB β u a).2 s else (0, a.V .right 0 0 - a.W 0) := by
    funext a
    by_cases h : Cts a
    · rw [ite_eq_left h, chB_path h]
    · rw [ite_eq_right h]
      have h0 : endT β u a = 0 := ite_eq_right h
      rw [h0, chordTip, chordForce, zero_tsub, sub_self]
  rw [e]
  exact Measurable.ite measurableSet_cts ((S08F.measurable_ev s).comp (measurable_snd.comp (measurable_chB β u)))
    (measurable_const.prodMk ((measurable_V 0).sub (measurable_W 0)))

/-- The chart from the frame at the reverse time `t` into the terminal frame. -/
theorem chordChart_eq {β : ℝ} {u : ℝ≥0} {a : Stage} (h : Good a) {t : ℝ≥0} (ht : t ≤ endT β u a) :
    EqOn (chordChart a (endT β u a) t) (tr (chB β u a).2 t (endT β u a)) (points hWin) := by
  intro z hz
  unfold chordChart tr
  rw [← NNReal.coe_sub ht]
  refine InteractingSLE.LP.fwdMapInv_eq_of_eqOn_Icc (S08B.cW h.ch) (continuous_bk' _ _) (S08B.W0 h.ch) (bk_zero' _ _) (NNReal.coe_nonneg _)
    (fun r hr => ?_) hz
  show a.W r.toNNReal = bk _ _ r.toNNReal
  have h1 : r.toNNReal ≤ endT β u a := (Real.toNNReal_le_iff_le_coe.2 hr.2).trans tsub_le_self
  unfold bk
  rw [chB_path h.cts, chB_path h.cts]
  simp only [chordTip, tsub_self, tsub_tsub_cancel_of_le h1, h.W_zero]
  ring

section Law

variable {γ w : ℝ} {u : ℝ≥0} {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
  {B U V : ℝ≥0 → Ω → ℝ} {ℓ : Ω → ℝ≥0 → ℝ≥0} {T : Ω → ℝ≥0} {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} {a : Ω' → Stage}
  {ℓ' : Ω' → ℝ≥0 → ℝ≥0}

/-- **The law of the block of the chord** (7.5). -/
theorem chord_path_law (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) (hu : 0 < u) (h : Sk07.Block γ w u P 𝓕 B U V ℓ T) (ha : Measurable a)
    (hP' : P'.map a = stageLaw (γ ^ 2) (.one .right 0 (w - 2)))
    (hℓ' : ∀ᵐ ω ∂P', Lev.IsClock (zeros (a ω)) (ℓ' ω) ∧ Lev.GapClock (1 / 2 - w / γ ^ 2) (zeros (a ω)) (ℓ' ω)) (hgood : ∀ᵐ ω ∂P', Good (a ω))
    {G : Set Ω} (hG : ∀ ω ∈ G, GoodRev U V T ω) (hG1 : ∀ᵐ ω ∂P, ω ∈ G) :
    IdentDistrib (fun ω => ((T ω, stp (two G U V ω) (T ω)) : Blk)) (fun ω => chB (1 / 2 - w / γ ^ 2) u (a ω)) P P' := by
  have h1 := (MoT.S07E.reversed_block hγ hw hw' hu h ha hP' hℓ').2
  have hΨ : Measurable fun x : ℝ≥0 × (ℝ≥0 → ℝ × ℝ) => ((x.1, rvs (mk2 x.2) x.1) : Blk) :=
    measurable_rvs.comp (measurable_fst.prodMk (measurable_mk2.comp measurable_snd))
  have h2 := h1.comp hΨ
  have e1 : (fun x : ℝ≥0 × (ℝ≥0 → ℝ × ℝ) => ((x.1, rvs (mk2 x.2) x.1) : Blk)) ∘ (fun ω => (T ω, Sk07.revPath (U · ω) (V · ω) (T ω))) =ᵐ[P]
      fun ω => ((T ω, stp (two G U V ω) (T ω)) : Blk) := by
    filter_upwards [hG1] with ω hω
    have g := hG ω hω
    have hc : Continuous (Sk07.revPath (U · ω) (V · ω) (T ω)) := by
      have h3 : Continuous fun t => T ω - min t (T ω) := continuous_const.sub (continuous_id.min continuous_const)
      exact ((g.contU.comp h3).sub continuous_const).prodMk ((g.contV.comp h3).sub continuous_const)
    refine Prod.ext rfl (ContinuousMap.ext fun s => ?_)
    show ((mk2 _ (T ω - s)).1 - (mk2 _ (T ω)).1, (mk2 _ (T ω - s)).2 - (mk2 _ (T ω)).1) = _
    rw [mk2_eq hc, mk2_eq hc, stp_two hω g]
    have h4 : T ω - min (T ω - s) (T ω) = min s (T ω) := by rw [min_eq_left tsub_le_self, tsub_tsub_eq_min, min_comm]
    simp only [Sk07.revPath, h4, min_self, tsub_self, g.zeroU]
    refine Prod.ext ?_ ?_ <;> simp
  have e2 : (fun x : ℝ≥0 × (ℝ≥0 → ℝ × ℝ) => ((x.1, rvs (mk2 x.2) x.1) : Blk)) ∘
      (fun ω => (Lev.invR (ℓ' ω) u, Sk07.fwdPath .right (a ω) (Lev.invR (ℓ' ω) u))) =ᵐ[P'] fun ω => chB (1 / 2 - w / γ ^ 2) u (a ω) := by
    filter_upwards [hℓ', hgood] with ω h3 h4
    have h5 := endT_eq (β := 1 / 2 - w / γ ^ 2) (u := u) h4.cts h3.1 h3.2
    have hc : Continuous (Sk07.fwdPath .right (a ω) (Lev.invR (ℓ' ω) u)) := by
      have h3 : Continuous fun t => min t (Lev.invR (ℓ' ω) u) := continuous_id.min continuous_const
      exact (h4.cts.1.comp h3).prodMk ((h4.cts.2 _ _).comp h3)
    refine Prod.ext h5.symm (ContinuousMap.ext fun s => ?_)
    rw [chB_path h4.cts, h5]
    show ((mk2 _ (Lev.invR (ℓ' ω) u - s)).1 - (mk2 _ (Lev.invR (ℓ' ω) u)).1, (mk2 _ (Lev.invR (ℓ' ω) u - s)).2 - (mk2 _ (Lev.invR (ℓ' ω) u)).1) = _
    rw [mk2_eq hc, mk2_eq hc]
    simp only [Sk07.fwdPath, min_self, min_eq_left (tsub_le_self : Lev.invR (ℓ' ω) u - s ≤ _)]
    rfl
  exact ((IdentDistrib.of_ae_eq h2.aemeasurable_fst e1).symm.trans h2).trans (IdentDistrib.of_ae_eq h2.aemeasurable_snd e2)

/-- What is seen at the reverse time `t`: the record and the field in the current frame. -/
def seeAt (γ : ℝ) (t : ℝ≥0) (x : HField × Blk) : Rec t × HField := (fun s => x.2.2 s, chg γ hWin (tr x.2.2 t x.2.1) x.1)

theorem measurable_tr_blk (γ : ℝ) (t : ℝ≥0) : Measurable fun q : HField × Blk => chg γ hWin (tr q.2.2 t q.2.1) q.1 :=
  S05M6.measurable_chg_family (Ω := Blk) γ (U := hWin) (V := hWin) (F := fun x => tr x.2 t x.1) (fun x => conf_tr _ _ _) fun z hz =>
    measurable_tr (X := Blk) (s := fun _ => t) (t := fun x => x.1) (q := fun x => x.2) measurable_const measurable_fst
      (fun r => measurable_path_at (X := Blk) (p := fun x => x.2) (t := fun x => x.1 - r) measurable_snd (measurable_fst.sub_const r)) hz

theorem measurable_seeAt (γ : ℝ) (t : ℝ≥0) : Measurable (seeAt γ t) := by
  have h0 : Measurable fun x : HField × Blk => x.2.2 := measurable_snd.comp measurable_snd
  have h1 : Measurable fun x : HField × Blk => (fun s => x.2.2 s : Rec t) :=
    measurable_pi_iff.2 fun s : Iic t => (S08F.measurable_ev (s : ℝ≥0)).comp h0
  unfold seeAt
  exact h1.prodMk (measurable_tr_blk γ t)

/-- Two independent pairs with the same marginals have the same joint law. -/
theorem ident_prod {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] [IsProbabilityMeasure P'] {f : Ω → X} {g : Ω → Y} {f' : Ω' → X} {g' : Ω' → Y}
    (h1 : IdentDistrib f f' P P') (h2 : IdentDistrib g g' P P') (i : IndepFun f g P) (i' : IndepFun f' g' P') :
    IdentDistrib (fun ω => (f ω, g ω)) (fun ω => (f' ω, g' ω)) P P' := by
  refine ⟨h1.aemeasurable_fst.prodMk h2.aemeasurable_fst, h1.aemeasurable_snd.prodMk h2.aemeasurable_snd, ?_⟩
  rw [(indepFun_iff_map_prod_eq_prod_map_map h1.aemeasurable_fst h2.aemeasurable_fst).1 i,
    (indepFun_iff_map_prod_eq_prod_map_map h1.aemeasurable_snd h2.aemeasurable_snd).1 i', h1.map_eq, h2.map_eq]

end Law

end MoT.S08I
