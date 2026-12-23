import IGBlueprint.Lib.N72_8FinTlaLow

/-!
# Node 72.8, `TurnLaw`: the pocket at a rational mark, chosen measurably

`exists_fld`: the field in the marked chart at the mark `r`, Borel in the curve and the field.
`pocW r w b c`: a word read by the pocket of `c` at `r`, on the right, from the word `w`, with the constant `b` on the left; Borel in `c`.
A mark `a` of `w` is read at the distance `ent r a c`, the infimum of the rationals which the chart sends beyond `a`; a mark which is not
reached gets the weight zero.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Tsn.Tla

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_3Fin IGBlueprint.Lib.N4_5J IGBlueprint.Lib.N3_2
open IGBlueprint.Lib.N27_4Fin (Clear measurableSet_clear)

variable {k b r : ℝ} {w : Word} {c : Curve} {p : Pocket}

/-! ### The chart -/

/-- `p` is the pocket on the right of `c` whose chart is the marked chart at `r`. -/
def At (r : ℝ) (c : Curve) (p : Pocket) : Prop :=
  p.ofChord c ∧ p.side = .right ∧ EqOn (fillChart (markChart .right r c)) p.chart (closure half)

theorem at_ex (hc : c ∈ Clear .right) {r : ℚ} (hr : 0 < r) : ∃ p : Pocket, At r c p := by
  obtain ⟨p, h1, h2, -, h3⟩ := mark_pocket hc.1 hc.2 hr
  exact ⟨p, h1, h2, h3⟩

def crd (r : ℝ) (c : Curve) (z : ℂ) : ℂ := coordOf (markChart .right r c) z
def agm (r : ℝ) (c : Curve) (z : ℂ) : ℝ := argObs .right (markChart .right r c) z

theorem crd_eq (h : At r c p) {z : ℂ} (hz : 0 ≤ z.im) : crd r c z = localCoord p.chart z := by
  unfold crd
  rw [coordOf_eq _ hz]
  show value (fillChart (markChart .right r c) (pt z)) = value (p.chart (pt z))
  rw [h.2.2 (N6_1.pt_mem_closure_half' hz)]

theorem agm_eq (h : At r c p) {z : ℂ} (hz : z ∈ QuantumZipper.H) : agm r c z = p.arg z := by
  have := argObs_eq h.1 h.2.2 hz
  rwa [h.2.1] at this

theorem meas_crd (r : ℝ) (z : ℂ) : Measurable fun c => crd r c z := measurable_mark_coord .right r measurable_id measurable_const
theorem meas_agm (r : ℝ) (z : ℂ) : Measurable fun c => agm r c z := measurable_mark_arg .right r measurable_id measurable_const

def crdF (r : ℝ) (c : Curve) (z : ℂ) : ℂ := if c ∈ Clear .right then crd r c z else z
def agmF (k r : ℝ) (c : Curve) (z : ℂ) : ℝ := if c ∈ Clear .right then -chi k * agm r c z else 0

section Meas

attribute [local irreducible] crd agm pullAdd

theorem meas_crdF (r : ℝ) (z : ℂ) : Measurable fun c => crdF r c z := by
  unfold crdF
  exact Measurable.ite (p := fun c => c ∈ Clear .right) (measurableSet_clear .right) (meas_crd r z) measurable_const

theorem meas_agmF (k r : ℝ) (z : ℂ) : Measurable fun c => agmF k r c z := by
  unfold agmF
  exact Measurable.ite (p := fun c => c ∈ Clear .right) (measurableSet_clear .right) ((meas_agm r z).const_mul _) measurable_const

theorem facts (k : ℝ) {r : ℚ} (hr : 0 < r) (c : Curve) :
    DifferentiableOn ℂ (crdF r c) (points hWin) ∧ InjOn (crdF r c) (points hWin) ∧
      MapsTo (crdF r c) (points hWin) (points hWin) ∧ ContinuousOn (agmF k r c) (points hWin) := by
  by_cases hc : c ∈ Clear .right
  · obtain ⟨p, hp⟩ := at_ex hc hr
    obtain ⟨h1, h2, h3, -, h5⟩ := pocket_facts hp.1
    have key : EqOn (crdF r c) (localCoord p.chart) QuantumZipper.H := fun z hz =>
      (ite_eq_left hc).trans (crd_eq hp (show (0 : ℝ) < z.im from hz).le)
    exact ⟨h1.congr key, h3.congr key.symm, h2.congr key.symm,
      (continuousOn_const.mul h5).congr fun z hz => (ite_eq_left hc).trans (congrArg (-chi k * ·) (agm_eq hp hz))⟩
  · have e1 : crdF r c = id := funext fun _ => ite_eq_right hc
    have e2 : agmF k r c = fun _ => 0 := funext fun _ => ite_eq_right hc
    rw [e1, e2]
    exact ⟨differentiableOn_id, injOn_id _, mapsTo_id _, continuousOn_const⟩

/-- **The field in the marked chart**, Borel in the curve and the field. -/
theorem exists_fld (k : ℝ) {r : ℚ} (hr : 0 < r) : ∃ Φ : Curve × HField → HField, Measurable Φ ∧
    ∀ c ∈ Clear .right, ∀ p, At r c p → ∀ h, Φ (c, h) = p.inPocket k h := by
  have hm : Measurable fun p : HField × Curve => pullAdd hWin (crdF r p.2) (agmF k r p.2) p.1 :=
    N29_2.measurable_pullAdd_chartFamily (U := hWin) (V := hWin) (crdF r) (agmF k r)
      (fun c => (facts k hr c).1) (fun c => (facts k hr c).2.1) (fun c => (facts k hr c).2.2.1) (fun z _ => meas_crdF r z)
      (fun c => (facts k hr c).2.2.2) (fun z _ => meas_agmF k r z)
  refine ⟨(fun p : HField × Curve => pullAdd hWin (crdF r p.2) (agmF k r p.2) p.1) ∘ Prod.swap, hm.comp measurable_swap, fun c hc p hp h => ?_⟩
  show pullAdd hWin (crdF r c) (agmF k r c) h = _
  rw [inPocket_eq]
  refine N4_6FieldRead.pullAdd_congr_on h (fun z hz => ?_) fun z hz => ?_
  · exact (ite_eq_left hc).trans (crd_eq hp (show (0 : ℝ) < z.im from hz).le)
  · exact (ite_eq_left hc).trans (congrArg (-chi k * ·) (agm_eq hp hz))

end Meas

/-! ### The distance at which a mark is read -/

/-- The distance from `0` of the image of the point `t` of the right ray. -/
def rch (r : ℝ) (c : Curve) (t : ℝ) : ℝ := |(crd r c (t : ℂ)).re|

theorem rch_eq (h : At r c p) (t : ℝ) : rch r c t = reach p t := by
  unfold rch reach
  have e : p.side.sign * t = t := by rw [h.2.1]; exact one_mul t
  rw [crd_eq h (by simp), e]
  rfl

theorem meas_rch (r t : ℝ) : Measurable fun c => rch r c t :=
  (continuous_abs.comp Complex.continuous_re).measurable.comp (meas_crd r t)

def ent (r a : ℝ) (c : Curve) : ℝ≥0∞ := ⨅ q : {q : ℚ // 0 < q}, if a ≤ rch r c q.1 then ENNReal.ofReal q.1 else ⊤

theorem meas_ent (r a : ℝ) : Measurable (ent r a) :=
  Measurable.iInf fun q => Measurable.ite (measurableSet_le measurable_const (meas_rch r q.1)) measurable_const measurable_const

theorem ent_mono (r : ℝ) (c : Curve) {a a' : ℝ} (h : a ≤ a') : ent r a c ≤ ent r a' c := by
  refine iInf_mono fun q => ?_
  by_cases h' : a' ≤ rch r c q.1
  · rw [ite_eq_left h', ite_eq_left (h.trans h')]
  · rw [ite_eq_right h']; exact le_top

theorem ent_le (h : At r c p) {a t : ℝ} (ht : 0 < t) : ent r a c ≤ ENNReal.ofReal t ↔ a ≤ reach p t := by
  constructor
  · intro hle
    by_contra hn
    rw [not_le] at hn
    have h1 : ∀ᶠ s in 𝓝[>] t, reach p s < a :=
      (((reach_cont h.1).continuousAt (Ioi_mem_nhds ht)).tendsto.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hn)
    obtain ⟨s, hs, hts⟩ := (h1.and self_mem_nhdsWithin).exists
    have hts' : t < s := hts
    have h2 : ENNReal.ofReal s ≤ ent r a c := by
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

/-- Distance and weight of the mark `i`. -/
def pos (r : ℝ) (w : Word) (c : Curve) (i : Fin w.right.length) : ℝ :=
  if ent r |w.xR i| c = ⊤ then ∑ j, (ent r |w.xR j| c).toReal else (ent r |w.xR i| c).toReal
def wgt (r : ℝ) (w : Word) (c : Curve) (i : Fin w.right.length) : ℝ := if ent r |w.xR i| c = ⊤ then 0 else w.ρR i

theorem pos_nonneg (i : Fin w.right.length) : 0 ≤ pos r w c i := by
  unfold pos
  split_ifs
  exacts [Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg, ENNReal.toReal_nonneg]

theorem pos_mono (hw : w.ordered) {i j : Fin w.right.length} (hij : i ≤ j) : pos r w c i ≤ pos r w c j := by
  have h0 : ent r |w.xR i| c ≤ ent r |w.xR j| c := by
    refine ent_mono r c ?_
    rw [abs_of_nonneg (hw.2.2.2 i), abs_of_nonneg (hw.2.2.2 j)]
    exact hw.2.2.1 hij
  unfold pos
  by_cases hj : ent r |w.xR j| c = ⊤
  · rw [ite_eq_left hj]
    split_ifs
    · exact le_rfl
    · exact Finset.single_le_sum (f := fun j => (ent r |w.xR j| c).toReal) (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ i)
  · rw [ite_eq_right hj, ite_eq_right fun h : ent r |w.xR i| c = ⊤ => hj (top_le_iff.1 (h ▸ h0))]
    exact ENNReal.toReal_mono hj h0

def pocD (r : ℝ) (w : Word) (b : ℝ) (c : Curve) : InteractingSLE.Exist.Staged.WordData 1 w.right.length :=
  ((fun _ => 0, pos r w c), (fun _ => b, wgt r w c))

/-- The word read by the pocket at the mark `r`. -/
def pocW (r : ℝ) (w : Word) (b : ℝ) (c : Curve) : Word := N2_3KK.wordOf (pocD r w b c)

theorem measurable_pocW (r : ℝ) (w : Word) (b : ℝ) : Measurable (pocW r w b) := by
  have ht (i : Fin w.right.length) : MeasurableSet {c : Curve | ent r |w.xR i| c = ⊤} := meas_ent _ _ (measurableSet_singleton _)
  refine N4_6.measurable_wordOf.comp ((measurable_const.prodMk (measurable_pi_iff.2 fun i => ?_)).prodMk
    (measurable_const.prodMk (measurable_pi_iff.2 fun i => ?_)))
  · exact Measurable.ite (ht i) (Finset.measurable_fun_sum _ fun j _ => (meas_ent _ _).ennreal_toReal) (meas_ent _ _).ennreal_toReal
  · exact Measurable.ite (ht i) measurable_const measurable_const

theorem pocW_ordered (hw : w.ordered) : (pocW r w b c).ordered :=
  FlowLineLaw.ordered_wordOf (xL := fun _ : Fin 1 => (0:ℝ)) (xR := pos r w c) (ρL := fun _ => b) (ρR := wgt r w c)
    ⟨fun _ _ _ => le_rfl, fun _ => le_rfl, fun _ _ h => pos_mono hw h, fun i => pos_nonneg i⟩

theorem pocW_left {t : ℝ} (ht : 0 ≤ t) : (pocW r w b c).cum .left t = b := by
  rw [cum_list]
  show ((List.ofFn fun i : Fin 1 => ((0:ℝ), b)).map _).sum = b
  simp [ht]

theorem pocW_right (h : At r c p) {t : ℝ} (ht : 0 < t) : (pocW r w b c).cum .right t = w.cum .right (reach p t) := by
  rw [cum_list]
  show ((List.ofFn fun i => (pos r w c i, wgt r w c i)).map _).sum = _
  rw [List.map_ofFn, List.sum_ofFn]
  refine Finset.sum_congr rfl fun i _ => ?_
  show (if |pos r w c i| ≤ t then wgt r w c i else 0) = if |w.xR i| ≤ reach p t then w.ρR i else 0
  rw [abs_of_nonneg (pos_nonneg i)]
  have h1 := ent_le h (a := |w.xR i|) ht
  unfold pos wgt
  by_cases hi : ent r |w.xR i| c = ⊤
  · rw [ite_eq_left hi, ite_eq_left hi, ite_self, ite_eq_right fun h2 => ENNReal.ofReal_ne_top (top_le_iff.1 (hi ▸ h1.2 h2))]
  · rw [ite_eq_right hi, ite_eq_right hi]
    exact if_congr (by rw [← h1, ENNReal.le_ofReal_iff_toReal_le hi ht.le]) rfl rfl

/-- **The word is read by the pocket.** -/
theorem pocW_reads (h : At r c p) (hw : w.ordered) : p.readsWord w (pocW r w b c) b := by
  refine ⟨pocW_ordered hw, fun t ht => ?_, fun x hx => ?_⟩
  · rw [h.2.1]; exact pocW_left ht
  · obtain ⟨he, h0⟩ := ray_eq _ hx
    unfold Pocket.read
    rw [h.2.1, pocW_right h h0, reach, ← he]

end IGBlueprint.Lib.N72_8Fin.Tsn.Tla
