import IGBlueprint.Lib.N11_4SqeEqv
import IGBlueprint.Lib.N11_4RgdLaw

/-! # Node 11.4, the strokes: Borel families

`fam_arcL`: for a Borel family of chords and of antichains the laws of the arcs are a kernel. `fam_cmp`: for a Borel family of comparisons the laws of the
records are kernels, and record and arc are Borel functions of each other. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N11_4Sqe
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4
open IGBlueprint.Lib.N11_4Gate (inner_closed)
open IGBlueprint.Lib.N11_4Scw (withStop)
open IGBlueprint.Lib.N11_4Rdd2 (Ana)
open IGBlueprint.Lib.N11_4Rdm2 (Fam)
open IGBlueprint.Lib.N11_4Rgd (ChordFam meas_bk)
open IGBlueprint.Lib.N8_1Fin (imgB measurable_imgB bk fill_bk bk_congr)

variable {Z : Type} [MeasurableSpace Z] [StandardBorelSpace Z] {V : Set Z} {W : Set (Z × Curve)}

/-- The antichain at `q`. -/
def Wq (W : Set (Z × Curve)) (q : Z) : Set Curve := {σ | (q, σ) ∈ W}

/-- The curves which begin with an arc. -/
def hitW (W : Set (Z × Curve)) : Set (Z × Curve) := {x | x.2 ∈ (stopOf (Wq W x.1)).hits}

omit [StandardBorelSpace Z] in
theorem meas_graphW (mW : MeasurableSet W) : MeasurableSet {p : (Z × Curve) × Curve | (p.1.1, p.2) ∈ W ∧ p.2.Prefix p.1.2} :=
  ((measurable_fst.fst.prodMk measurable_snd) mW).inter ((measurable_snd.prodMk measurable_fst.snd) N11_4Strokes.measurableSet_prefix)

theorem meas_hitW (mW : MeasurableSet W) (hW : ∀ q, Anti (Wq W q)) : MeasurableSet (hitW W) := by
  have := N56_3Fin.borel_curve
  have e : hitW W = Prod.fst '' {p : (Z × Curve) × Curve | (p.1.1, p.2) ∈ W ∧ p.2.Prefix p.1.2} := by
    ext x
    exact ⟨fun ⟨y, h1, h2⟩ => ⟨(x, y), ⟨h1, h2⟩, rfl⟩, fun ⟨p, ⟨h1, h2⟩, h3⟩ => h3 ▸ ⟨p.2, h1, h2⟩⟩
  rw [e]
  refine (meas_graphW mW).image_of_measurable_injOn measurable_fst ?_
  rintro ⟨x, y⟩ ⟨h1, h2⟩ ⟨x', y'⟩ ⟨h3, h4⟩ (rfl : x = x')
  exact Prod.ext rfl ((hW x.1).eq h1 h3 h2 h4)

theorem meas_cutW (mW : MeasurableSet W) (hW : ∀ q, Anti (Wq W q)) : Measurable fun x : Z × Curve => (stopOf (Wq W x.1)).cut x.2 := by
  have := N56_3Fin.borel_curve
  have mH := meas_hitW mW hW
  refine measurable_of_restrict_of_restrict_compl mH ?_ ?_
  · refine N11_4Rfc.meas_graph mH.ana (R := {p | ((p.1 : Z × Curve).1, p.2) ∈ W ∧ p.2.Prefix (p.1 : Z × Curve).2}) ?_ ?_
    · exact MeasurableSet.ana (((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd) (meas_graphW mW))
    · rintro ⟨x, hx⟩ y
      refine ⟨fun h => (cut_eq (hW x.1) h.1 h.2).symm, fun h => ?_⟩
      rw [h]; exact cut_spec hx
  · have e2 : ((hitW W)ᶜ.domRestrict fun x : Z × Curve => (stopOf (Wq W x.1)).cut x.2) = fun x : ((hitW W)ᶜ : Set (Z × Curve)) => (x : Z × Curve).2 := funext fun x => dite_eq_right x.2
    rw [e2]; exact measurable_snd.comp measurable_subtype_coe

/-- **The laws of the arcs of a Borel family are a kernel.** -/
theorem fam_arcL {k : ℝ} (hk : ordinary k) {g : Z → ChordData} (F : ChordFam V g) (mW : MeasurableSet W) (hW : ∀ q, Anti (Wq W q)) :
    ∃ K : Kernel Z Curve, IsFiniteKernel K ∧ ∀ q ∈ V, arcL k (g q) (Wq W q) = K q := by
  obtain ⟨K, _, hK⟩ := N11_4Rgd.lawStep k hk Z V g F
  have mH := meas_hitW mW hW
  have mc := meas_cutW mW hW
  refine ⟨((Kernel.id ×ₖ K).restrict mH).map fun x : Z × Curve => (stopOf (Wq W x.1)).cut x.2, inferInstance, fun q hq => ?_⟩
  rw [Kernel.map_apply _ mc, Kernel.restrict_apply, Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod]
  have m1 : Measurable (Prod.mk q : Curve → Z × Curve) := measurable_prodMk_left
  rw [Measure.restrict_map m1 mH, Measure.map_map mc m1, ← hK q hq]
  rfl

/-- **Record and arc of a Borel family of comparisons.** -/
theorem fam_cmp {k δ B : ℝ} {N : ℕ} (hk : ordinary k) (hδ : 0 < δ) (hV : Ana V) {E : Z → Comparison 1} (F : Fam V E)
    (hE : ∀ q ∈ V, Comparison.validW (E q) N B δ) (mW : MeasurableSet W) (hW : ∀ q, Anti (Wq W q)) (hQ : ∀ q ∈ V, Arr (E q) (Wq W q)) :
    (∃ Lw : Bool → Kernel Z Curve, (∀ t, IsFiniteKernel (Lw t)) ∧ ∀ q ∈ V, ∀ t, (atArcs (E q) (Wq W q)).law k t = Lw t q) ∧
      ∃ ph rd : Z × Curve → Curve, Measurable ph ∧ Measurable rd ∧ ∀ q ∈ V,
        (∀ e : Curve, e.trace ⊆ closure half → ph (q, e) = (E q).before.physical e) ∧
        ∀ t, ∀ᵐ e ∂(atArcs (E q) (Wq W q)).law k t, rd (q, ph (q, e)) = e := by
  have := N56_3Fin.borel_curve
  obtain ⟨φ, mφ, eφ⟩ := F.common
  obtain ⟨w, mw, ew⟩ := F.words
  obtain ⟨f, mf, ef⟩ := F.charts
  -- the picture
  let ph : Z × Curve → Curve := fun x => imgB (bk fun p => φ (x.1, p), x.2)
  have mb : Measurable fun q => bk fun p => φ (q, p) := meas_bk fun p _ => mφ.comp (measurable_id.prodMk measurable_const)
  have mph : Measurable ph := measurable_imgB.comp ((mb.comp measurable_fst).prodMk measurable_snd)
  have hph : ∀ q ∈ V, ∀ e : Curve, e.trace ⊆ closure half → ph (q, e) = (E q).before.physical e := fun q hq e he => by
    have hP := valid_of hδ ((hE q hq).2.2.2.1 false)
    have e1 : (bk fun p => φ (q, p)) = bk ((E q).before.d.f ∘ (E q).before.core) := (bk_congr (eφ q hq false)).symm
    show imgB (bk fun p => φ (q, p), e) = _
    rw [e1]
    unfold imgB
    dsimp only
    rw [ite_eq_left he]
    exact N17_2Chart.map_congr he (fill_bk (N11_3Fin.phys_cont hP))
  -- the record from the picture
  let V' : Set (Z × Curve) := {x | ∃ e, x.1 ∈ V ∧ e ∈ N11_4Gate.Inner ∧ x.2 = ph (x.1, e)}
  have aR : Ana {p : (Z × Curve) × Curve | p.1.1 ∈ V ∧ p.2 ∈ N11_4Gate.Inner ∧ p.1.2 = ph (p.1.1, p.2)} := by
    refine (hV.preimage measurable_fst.fst).inter (MeasurableSet.ana ((measurable_snd meas_inner).inter ?_))
    exact measurableSet_curve_eq measurable_fst.snd (mph.comp (measurable_fst.fst.prodMk measurable_snd))
  have hV' : Ana V' := aR.proj
  have inj : ∀ q ∈ V, ∀ e ∈ N11_4Gate.Inner, ∀ e' ∈ N11_4Gate.Inner, ph (q, e) = ph (q, e') → e = e' := fun q hq e he e' he' h => by
    rw [hph q hq e (inner_closed he), hph q hq e' (inner_closed he')] at h
    exact phys_inj (valid_of hδ ((hE q hq).2.2.2.1 false)) he he' h
  let r : V' → Curve := fun x => x.2.choose
  have hr : ∀ x : V', (x : Z × Curve).1 ∈ V ∧ r x ∈ N11_4Gate.Inner ∧ (x : Z × Curve).2 = ph ((x : Z × Curve).1, r x) := fun x => x.2.choose_spec
  have mr : Measurable r := by
    refine N11_4Rfc.meas_graph hV' (R := {p | ((p.1 : Z × Curve), p.2) ∈ {p : (Z × Curve) × Curve | p.1.1 ∈ V ∧ p.2 ∈ N11_4Gate.Inner ∧ p.1.2 = ph (p.1.1, p.2)}}) ?_ ?_
    · exact aR.preimage ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd)
    · intro x y
      refine ⟨fun h => ?_, fun h => h ▸ hr x⟩
      exact inj _ h.1 _ h.2.1 _ (hr x).2.1 (h.2.2.symm.trans (hr x).2.2)
  obtain ⟨rd, mrd, erd⟩ : ∃ rd : Z × Curve → Curve, Measurable rd ∧ r = rd ∘ Subtype.val := Measurable.exists_eq_measurable_comp mr
  have back : ∀ q ∈ V, ∀ e ∈ N11_4Gate.Inner, rd (q, ph (q, e)) = e := fun q hq e he => by
    have hx : (q, ph (q, e)) ∈ V' := ⟨e, hq, he, rfl⟩
    have h1 : r ⟨_, hx⟩ = rd (q, ph (q, e)) := congrFun erd ⟨_, hx⟩
    rw [← h1]
    exact (inj q hq _ he _ (hr ⟨_, hx⟩).2.1 (hr ⟨_, hx⟩).2.2).symm
  have hback : ∀ q ∈ V, ∀ t, ∀ᵐ e ∂(atArcs (E q) (Wq W q)).law k t, rd (q, ph (q, e)) = e := fun q hq t => by
    filter_upwards [ae_restrict_mem (atArcs_valid hδ (hE q hq) (hQ q hq)).2.1] with e he
    exact back q hq e he.1
  refine ⟨?_, ph, rd, mph, mrd, fun q hq => ⟨hph q hq, hback q hq⟩⟩
  -- the kernels
  have hc : ∀ t, ChordFam V fun q => ((E q).A t).d := fun t =>
    ⟨hV, fun q hq => ((hE q hq).2.2.2.1 t).1, ⟨w t, mw t, fun q hq => ew q hq t⟩, ⟨f t, mf t, fun q hq => ef q hq t⟩⟩
  choose L hL eL using fun t => fam_arcL hk (hc t) mW hW
  refine ⟨fun t => (Kernel.id ×ₖ L t).map rd, fun t => inferInstance, fun q hq t => ?_⟩
  have m1 : Measurable (Prod.mk q : Curve → Z × Curve) := measurable_prodMk_left
  have hP := valid_of hδ ((hE q hq).2.2.2.1 false)
  have hK := (atArcs_valid hδ (hE q hq) (hQ q hq)).2.1
  rw [Kernel.map_apply _ mrd, Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod, Measure.map_map mrd m1, ← eL t q hq,
    ← arc_law_cmp hk hδ (hE q hq) (hQ q hq) t]
  have e1 : ((atArcs (E q) (Wq W q)).law k t).map (E q).before.physical = ((atArcs (E q) (Wq W q)).law k t).map fun e => ph (q, e) := by
    refine Measure.map_congr ?_
    filter_upwards [ae_restrict_mem hK] with e he
    exact (hph q hq e (inner_closed he.1)).symm
  have m2 : Measurable fun e : Curve => ph (q, e) := mph.comp m1
  rw [e1, Measure.map_map (mrd.comp m1) m2]
  conv_lhs => rw [← Measure.map_id (μ := (atArcs (E q) (Wq W q)).law k t)]
  refine Measure.map_congr ?_
  filter_upwards [hback q hq t] with e he
  exact he.symm

end IGBlueprint.Lib.N11_4Sqe
