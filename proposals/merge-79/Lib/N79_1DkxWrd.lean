import IGBlueprint.Lib.N72_8FinTlaLow
import IGBlueprint.Lib.N14_4FinStkOrd

/-!
# Node 79.1, second line: the pocket at a rational mark, on either side

The constructions of `N72_8FinTlaWrd`, for a pocket on the side `e`. `exists_fld`: the field in the marked chart, Borel in the curve and the field.
`pocW e r w b c`: a word read by the pocket of `c` at the mark `e·r`, from the word `w`, with the constant `b` on the other side; Borel in `c`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Dkx.Pok

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_3Fin IGBlueprint.Lib.N4_5J IGBlueprint.Lib.N3_2
open IGBlueprint.Lib.N27_4Fin (Clear measurableSet_clear)

variable {k b r : ℝ} {w : Word} {c : Curve} {p : Pocket} {e : Side}

/-! ### The chart -/

/-- `p` is the pocket on the side `e` of `c` which contains the mark `e·r`, and its chart is the marked chart. -/
def At (e : Side) (r : ℝ) (c : Curve) (p : Pocket) : Prop :=
  p.ofChord c ∧ p.side = e ∧ realPt (e.sign * r) ∈ p.base ∧ EqOn (fillChart (markChart e r c)) p.chart (closure half)

theorem at_ex (hc : c ∈ Clear e) {r : ℚ} (hr : 0 < r) : ∃ p : Pocket, At e r c p := by
  obtain ⟨p, h1, h2, h4, h3⟩ := mark_pocket hc.1 hc.2 hr
  exact ⟨p, h1, h2, h4, h3⟩

def crd (e : Side) (r : ℝ) (c : Curve) (z : ℂ) : ℂ := coordOf (markChart e r c) z
def agm (e : Side) (r : ℝ) (c : Curve) (z : ℂ) : ℝ := argObs e (markChart e r c) z

theorem crd_eq (h : At e r c p) {z : ℂ} (hz : 0 ≤ z.im) : crd e r c z = localCoord p.chart z := by
  unfold crd
  rw [coordOf_eq _ hz]
  show value (fillChart (markChart e r c) (pt z)) = value (p.chart (pt z))
  rw [h.2.2.2 (N6_1.pt_mem_closure_half' hz)]

theorem agm_eq (h : At e r c p) {z : ℂ} (hz : z ∈ QuantumZipper.H) : agm e r c z = p.arg z := by
  have := argObs_eq h.1 h.2.2.2 hz
  rwa [h.2.1] at this

theorem meas_crd (e : Side) (r : ℝ) (z : ℂ) : Measurable fun c => crd e r c z := measurable_mark_coord e r measurable_id measurable_const
theorem meas_agm (e : Side) (r : ℝ) (z : ℂ) : Measurable fun c => agm e r c z := measurable_mark_arg e r measurable_id measurable_const

def crdF (e : Side) (r : ℝ) (c : Curve) (z : ℂ) : ℂ := if c ∈ Clear e then crd e r c z else z
def agmF (e : Side) (k r : ℝ) (c : Curve) (z : ℂ) : ℝ := if c ∈ Clear e then -chi k * agm e r c z else 0

section Meas

attribute [local irreducible] crd agm pullAdd

theorem meas_crdF (e : Side) (r : ℝ) (z : ℂ) : Measurable fun c => crdF e r c z := by
  unfold crdF
  exact Measurable.ite (p := fun c => c ∈ Clear e) (measurableSet_clear e) (meas_crd e r z) measurable_const

theorem meas_agmF (e : Side) (k r : ℝ) (z : ℂ) : Measurable fun c => agmF e k r c z := by
  unfold agmF
  exact Measurable.ite (p := fun c => c ∈ Clear e) (measurableSet_clear e) ((meas_agm e r z).const_mul _) measurable_const

theorem facts (e : Side) (k : ℝ) {r : ℚ} (hr : 0 < r) (c : Curve) :
    DifferentiableOn ℂ (crdF e r c) (points hWin) ∧ InjOn (crdF e r c) (points hWin) ∧
      MapsTo (crdF e r c) (points hWin) (points hWin) ∧ ContinuousOn (agmF e k r c) (points hWin) := by
  by_cases hc : c ∈ Clear e
  · obtain ⟨p, hp⟩ := at_ex hc hr
    obtain ⟨h1, h2, h3, -, h5⟩ := pocket_facts hp.1
    have key : EqOn (crdF e r c) (localCoord p.chart) QuantumZipper.H := fun z hz =>
      (ite_eq_left hc).trans (crd_eq hp (show (0 : ℝ) < z.im from hz).le)
    exact ⟨h1.congr key, h3.congr key.symm, h2.congr key.symm,
      (continuousOn_const.mul h5).congr fun z hz => (ite_eq_left hc).trans (congrArg (-chi k * ·) (agm_eq hp hz))⟩
  · have e1 : crdF e r c = id := funext fun _ => ite_eq_right hc
    have e2 : agmF e k r c = fun _ => 0 := funext fun _ => ite_eq_right hc
    rw [e1, e2]
    exact ⟨differentiableOn_id, injOn_id _, mapsTo_id _, continuousOn_const⟩

/-- **The field in the marked chart**, Borel in the curve and the field. -/
theorem exists_fld (e : Side) (k : ℝ) {r : ℚ} (hr : 0 < r) : ∃ Φ : Curve × HField → HField, Measurable Φ ∧
    ∀ c ∈ Clear e, ∀ p, At e r c p → ∀ h, Φ (c, h) = p.inPocket k h := by
  have hm : Measurable fun p : HField × Curve => pullAdd hWin (crdF e r p.2) (agmF e k r p.2) p.1 :=
    N29_2.measurable_pullAdd_chartFamily (U := hWin) (V := hWin) (crdF e r) (agmF e k r)
      (fun c => (facts e k hr c).1) (fun c => (facts e k hr c).2.1) (fun c => (facts e k hr c).2.2.1) (fun z _ => meas_crdF e r z)
      (fun c => (facts e k hr c).2.2.2) (fun z _ => meas_agmF e k r z)
  refine ⟨(fun p : HField × Curve => pullAdd hWin (crdF e r p.2) (agmF e k r p.2) p.1) ∘ Prod.swap, hm.comp measurable_swap, fun c hc p hp h => ?_⟩
  show pullAdd hWin (crdF e r c) (agmF e k r c) h = _
  rw [inPocket_eq]
  refine N4_6FieldRead.pullAdd_congr_on h (fun z hz => ?_) fun z hz => ?_
  · exact (ite_eq_left hc).trans (crd_eq hp (show (0 : ℝ) < z.im from hz).le)
  · exact (ite_eq_left hc).trans (congrArg (-chi k * ·) (agm_eq hp hz))

end Meas

/-! ### The distance at which a mark is read -/

/-- The distance from `0` of the image of the point `e·t` of the ray. -/
def rch (e : Side) (r : ℝ) (c : Curve) (t : ℝ) : ℝ := |(crd e r c ((e.sign * t : ℝ) : ℂ)).re|

theorem rch_eq (h : At e r c p) (t : ℝ) : rch e r c t = reach p t := by
  unfold rch reach
  rw [crd_eq h (by simp), h.2.1]
  rfl

theorem meas_rch (e : Side) (r t : ℝ) : Measurable fun c => rch e r c t :=
  (continuous_abs.comp Complex.continuous_re).measurable.comp (meas_crd e r (e.sign * t : ℝ))

def ent (e : Side) (r a : ℝ) (c : Curve) : ℝ≥0∞ := ⨅ q : {q : ℚ // 0 < q}, if a ≤ rch e r c q.1 then ENNReal.ofReal q.1 else ⊤

theorem meas_ent (e : Side) (r a : ℝ) : Measurable (ent e r a) :=
  Measurable.iInf fun q => Measurable.ite (measurableSet_le measurable_const (meas_rch e r q.1)) measurable_const measurable_const

theorem ent_mono (e : Side) (r : ℝ) (c : Curve) {a a' : ℝ} (h : a ≤ a') : ent e r a c ≤ ent e r a' c := by
  refine iInf_mono fun q => ?_
  by_cases h' : a' ≤ rch e r c q.1
  · rw [ite_eq_left h', ite_eq_left (h.trans h')]
  · rw [ite_eq_right h']; exact le_top

theorem ent_le (h : At e r c p) {a t : ℝ} (ht : 0 < t) : ent e r a c ≤ ENNReal.ofReal t ↔ a ≤ reach p t := by
  constructor
  · intro hle
    by_contra hn
    rw [not_le] at hn
    have h1 : ∀ᶠ s in 𝓝[>] t, reach p s < a :=
      (((reach_cont h.1).continuousAt (Ioi_mem_nhds ht)).tendsto.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hn)
    obtain ⟨s, hs, hts⟩ := (h1.and self_mem_nhdsWithin).exists
    have hts' : t < s := hts
    have h2 : ENNReal.ofReal s ≤ ent e r a c := by
      refine le_iInf fun q => ?_
      split_ifs with hq
      · refine ENNReal.ofReal_le_ofReal ?_
        by_contra hqs
        rw [not_le] at hqs
        rw [rch_eq h] at hq
        have hq0 : (0:ℝ) < q.1 := by exact_mod_cast q.2
        exact absurd (reach_mono h.1 hq0 (ht.trans hts') hqs) (not_lt.2 (hs.le.trans hq))
      · exact le_top
    exact absurd (h2.trans hle) (not_le.2 ((ENNReal.ofReal_lt_ofReal_iff (ht.trans hts')).2 hts'))
  · intro hle
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn (lt_add_of_pos_right t (NNReal.coe_pos.2 hε))
    have hq0 : (0:ℝ) < q := ht.trans h1
    have hq : (0:ℚ) < q := by exact_mod_cast hq0
    refine (iInf_le _ ⟨q, hq⟩).trans ?_
    rw [ite_eq_left (by rw [rch_eq h]; exact hle.trans (reach_mono h.1 ht hq0 h1).le)]
    refine (ENNReal.ofReal_le_ofReal h2.le).trans ?_
    rw [ENNReal.ofReal_add ht.le (NNReal.coe_nonneg ε), ENNReal.ofReal_coe_nnreal]

/-! ### The word -/

/-- The mark `i` of the side `e`. -/
def mk (e : Side) (w : Word) (i : Fin (w.atSide e).length) : ℝ := |((w.atSide e).get i).1|

/-- Distance and weight of the mark `i`. -/
def pos (e : Side) (r : ℝ) (w : Word) (c : Curve) (i : Fin (w.atSide e).length) : ℝ :=
  if ent e r (mk e w i) c = ⊤ then ∑ j, (ent e r (mk e w j) c).toReal else (ent e r (mk e w i) c).toReal
def wgt (e : Side) (r : ℝ) (w : Word) (c : Curve) (i : Fin (w.atSide e).length) : ℝ :=
  if ent e r (mk e w i) c = ⊤ then 0 else ((w.atSide e).get i).2

theorem pos_nonneg (i : Fin (w.atSide e).length) : 0 ≤ pos e r w c i := by
  unfold pos
  split_ifs
  exacts [Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg, ENNReal.toReal_nonneg]

theorem mk_mono (hw : w.ordered) {i j : Fin (w.atSide e).length} (hij : i ≤ j) : mk e w i ≤ mk e w j := by
  cases e
  · have h1 : w.xL j ≤ w.xL i := hw.1 hij
    show |w.xL i| ≤ |w.xL j|
    rw [abs_of_nonpos (hw.2.1 i), abs_of_nonpos (hw.2.1 j)]
    exact neg_le_neg h1
  · show |w.xR i| ≤ |w.xR j|
    rw [abs_of_nonneg (hw.2.2.2 i), abs_of_nonneg (hw.2.2.2 j)]
    exact hw.2.2.1 hij

theorem pos_mono (hw : w.ordered) {i j : Fin (w.atSide e).length} (hij : i ≤ j) : pos e r w c i ≤ pos e r w c j := by
  have h0 : ent e r (mk e w i) c ≤ ent e r (mk e w j) c := ent_mono e r c (mk_mono hw hij)
  unfold pos
  by_cases hj : ent e r (mk e w j) c = ⊤
  · rw [ite_eq_left hj]
    split_ifs
    · exact le_rfl
    · exact Finset.single_le_sum (f := fun j => (ent e r (mk e w j) c).toReal) (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ i)
  · rw [ite_eq_right hj, ite_eq_right fun h : ent e r (mk e w i) c = ⊤ => hj (top_le_iff.1 (h ▸ h0))]
    exact ENNReal.toReal_mono hj h0

/-- The word read by the pocket at the mark `e·r`. -/
def pocW : (e : Side) → ℝ → Word → ℝ → Curve → Word
  | .left, r, w, b, c => N2_3KK.wordOf (nL := (w.atSide .left).length) (nR := 1)
      ((fun i => -pos .left r w c i, fun _ => 0), (fun i => wgt .left r w c i, fun _ => b))
  | .right, r, w, b, c => N2_3KK.wordOf (nL := 1) (nR := (w.atSide .right).length)
      ((fun _ => 0, fun i => pos .right r w c i), (fun _ => b, fun i => wgt .right r w c i))

theorem meas_pos (e : Side) (r : ℝ) (w : Word) (i : Fin (w.atSide e).length) : Measurable fun c => pos e r w c i :=
  Measurable.ite (meas_ent e _ _ (measurableSet_singleton _)) (Finset.measurable_fun_sum _ fun j _ => (meas_ent e _ _).ennreal_toReal)
    (meas_ent e _ _).ennreal_toReal

theorem meas_wgt (e : Side) (r : ℝ) (w : Word) (i : Fin (w.atSide e).length) : Measurable fun c => wgt e r w c i :=
  Measurable.ite (meas_ent e _ _ (measurableSet_singleton _)) measurable_const measurable_const

theorem measurable_pocW (e : Side) (r : ℝ) (w : Word) (b : ℝ) : Measurable (pocW e r w b) := by
  cases e
  · exact N4_6.measurable_wordOf.comp (((measurable_pi_iff.2 fun i => (meas_pos .left r w i).neg).prodMk measurable_const).prodMk
      ((measurable_pi_iff.2 fun i => meas_wgt .left r w i).prodMk measurable_const))
  · exact N4_6.measurable_wordOf.comp ((measurable_const.prodMk (measurable_pi_iff.2 fun i => meas_pos .right r w i)).prodMk
      (measurable_const.prodMk (measurable_pi_iff.2 fun i => meas_wgt .right r w i)))

theorem pocW_ordered (hw : w.ordered) : (pocW e r w b c).ordered := by
  cases e
  · exact FlowLineLaw.ordered_wordOf (xL := fun i => -pos .left r w c i) (xR := fun _ : Fin 1 => (0:ℝ)) (ρL := fun i => wgt .left r w c i) (ρR := fun _ => b)
      ⟨fun _ _ h => neg_le_neg (pos_mono hw h), fun i => neg_nonpos.2 (pos_nonneg i), fun _ _ _ => le_rfl, fun _ => le_rfl⟩
  · exact FlowLineLaw.ordered_wordOf (xL := fun _ : Fin 1 => (0:ℝ)) (xR := fun i => pos .right r w c i) (ρL := fun _ => b) (ρR := fun i => wgt .right r w c i)
      ⟨fun _ _ _ => le_rfl, fun _ => le_rfl, fun _ _ h => pos_mono hw h, fun i => pos_nonneg i⟩

theorem pocW_other {t : ℝ} (ht : 0 ≤ t) : (pocW e r w b c).cum e.opp t = b := by
  rw [cum_list]
  cases e <;>
  · show ((List.ofFn fun i : Fin 1 => ((0:ℝ), b)).map _).sum = b
    simp [ht]

theorem pocW_same (h : At e r c p) {t : ℝ} (ht : 0 < t) : (pocW e r w b c).cum e t = w.cum e (reach p t) := by
  have key : ∀ i : Fin (w.atSide e).length, (if pos e r w c i ≤ t then wgt e r w c i else 0) =
      if mk e w i ≤ reach p t then ((w.atSide e).get i).2 else 0 := fun i => by
    have h1 := ent_le h (a := mk e w i) ht
    unfold pos wgt
    by_cases hi : ent e r (mk e w i) c = ⊤
    · rw [ite_eq_left hi, ite_eq_left hi, ite_self, ite_eq_right fun h2 => ENNReal.ofReal_ne_top (top_le_iff.1 (hi ▸ h1.2 h2))]
    · rw [ite_eq_right hi, ite_eq_right hi]
      exact if_congr (by rw [← h1, ENNReal.le_ofReal_iff_toReal_le hi ht.le]) rfl rfl
  rw [cum_list]
  cases e
  · show ((List.ofFn fun i => (-pos .left r w c i, wgt .left r w c i)).map _).sum = _
    rw [List.map_ofFn, List.sum_ofFn]
    refine Finset.sum_congr rfl fun i _ => ?_
    show (if |-pos .left r w c i| ≤ t then wgt .left r w c i else 0) = _
    rw [abs_neg, abs_of_nonneg (pos_nonneg i)]
    exact key i
  · show ((List.ofFn fun i => (pos .right r w c i, wgt .right r w c i)).map _).sum = _
    rw [List.map_ofFn, List.sum_ofFn]
    refine Finset.sum_congr rfl fun i _ => ?_
    show (if |pos .right r w c i| ≤ t then wgt .right r w c i else 0) = _
    rw [abs_of_nonneg (pos_nonneg i)]
    exact key i

/-- **The word is read by the pocket.** -/
theorem pocW_reads (h : At e r c p) (hw : w.ordered) : p.readsWord w (pocW e r w b c) b := by
  refine ⟨pocW_ordered hw, fun t ht => ?_, fun x hx => ?_⟩
  · rw [h.2.1]; exact pocW_other ht
  · obtain ⟨he, h0⟩ := ray_eq _ hx
    unfold Pocket.read
    rw [h.2.1, pocW_same h h0, reach, ← he]

end IGBlueprint.Lib.N79_1Dkx.Pok
