import IGBlueprint.S11FactorData
import IGBlueprint.Lib.S2_N11_4Models
import IGBlueprint.Lib.S2_N11_4TransitionW
import IGBlueprint.Lib.S2_N11_4Frames
import IGBlueprint.Lib.N11_3FinArr

/-! # 11.4: `protected_longer`, the comparison with the middle reference of lem:stripfactor

Given the record between the two cuts, the chance that the two ends follow the longer tubes is bounded below.  The
protected chord is one stroke: it departs from a box at one end (11.3, departures), crosses the slit domain (11.1) and
arrives at the other end (11.3, arrivals).  The broad and the longer test are two readings of the SAME stroke: only the
tubes of the two boxes and the test on the last part are narrowed, so both laws are compared with one reference.

Named statements this file rests on (nothing is assumed beyond them):
* `SingleW`: the single transition of `N11_4TransitionW` for boxes with the closed crossing clause `boxValid`.
* `ProtectedStrokeStmt`: the protected chord IS such a stroke, with finitely many boxes chosen before the copy.

`Admissible` asks more than the labels being valid and modelled: every active shield label of a declared triple is
used by some chord.  Without it the longer tube of a middle label need not be followable.

Proved here: `validW_narrow` (the stroke read through narrower tubes is again a valid stroke), `one_box`,
`protected_longer`. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Protected
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_3Fin

/-- Every active shield label of a declared triple is used by some chord. -/
def ShieldsUsed (A : Labels) (p : Profile) (e : End) : Prop :=
  ∀ i h j a b, A.fits i h j a b → ∀ s, e.wallValue (p.wall s) ≠ 0 → ∃ c, Uses (A.edge h s) e c

def Admissible (p : Profile) (L : ℝ) (A : Scheme) : Prop :=
  (∀ e, (A e).valid p e L) ∧ (∀ e, Modelled (A e) p e L) ∧ ∀ e, ShieldsUsed (A e) p e

/-- The hypotheses of `single_transitionW` on one box. -/
def BoxOK (F : BoxData) (N : ℕ) (H : ℝ) : Prop :=
  N11_4R.boxValid F N H ∧ F.fixed.launch ∈ F.box.F '' {z ∈ EndBox.frame | 2 < z.re}

/-! ### Narrower tubes -/

theorem compProd_restrict_fst {α β : Type} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α) [SFinite μ]
    (κ : Kernel α β) [IsSFiniteKernel κ] {A : Set α} (hA : MeasurableSet A) :
    (μ.restrict A) ⊗ₘ κ = (μ ⊗ₘ κ).restrict (A ×ˢ univ) := by
  ext s hs
  rw [Measure.restrict_apply hs, Measure.compProd_apply hs, Measure.compProd_apply (hs.inter (hA.prod .univ)),
    ← lintegral_indicator hA]
  refine lintegral_congr fun a => ?_
  by_cases ha : a ∈ A
  · rw [indicator_of_mem ha]
    congr 1
    ext b
    simp [ha]
  · rw [indicator_of_notMem ha]
    have : Prod.mk a ⁻¹' (s ∩ A ×ˢ univ) = ∅ := by
      ext b
      simp [ha]
    rw [this, measure_empty]

/-- The tube `X` is finer than the outer tube of `F`, and may replace it. -/
structure Narrower (F : BoxData) (X : Tube) (N : ℕ) : Prop where
  valid : X.valid
  le : X.n ≤ N
  follows : ∀ c, X.follows c → F.outer.follows c

def narrowBox (F : BoxData) (X : Tube) : BoxData := { F with outer := X }

/-- The same stroke with the last part also asked to follow `Y`. -/
def narrowStroke {n : ℕ} (T : Stroke n) (Y : Tube) : Stroke n :=
  { T with E := fun u => T.E u ∩ {c | Y.follows c} }

theorem valid_narrow {F : BoxData} {X : Tube} {N : ℕ} {H : ℝ} (hF : N11_4R.boxValid F N H)
    (hX : Narrower F X N) : N11_4R.boxValid (narrowBox F X) N H := by
  obtain ⟨h1, h2, -, -, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := hF
  exact ⟨h1, h2, hX.valid, hX.le, h5, h6, h7, h8, h9, h10, h11,
    fun c hc => h12 c (hX.follows c hc), fun c hc => h13 c (hX.follows c hc), h14⟩

theorem front_narrow {F : BoxData} {X : Tube} {N : ℕ} (hX : Narrower F X N) {c : Curve}
    (h : (narrowBox F X).front c) : F.front c :=
  ⟨h.1, h.2.1, h.2.2.1, hX.follows _ h.2.2.2.1, h.2.2.2.2⟩

theorem boxOK_narrow {F : BoxData} {X : Tube} {N : ℕ} {H : ℝ} (h : BoxOK F N H) (hX : Narrower F X N) :
    BoxOK (narrowBox F X) N H := ⟨valid_narrow h.1 hX, h.2⟩

theorem departureW_narrow {F : BoxData} {X : Tube} {N : ℕ} (hX : Narrower F X N) {A : Comparison 1}
    {r : Side → ℝ} {N' : ℕ} {B δ H : ℝ} (h : departureW F A r N' B δ H) :
    departureW (narrowBox F X) A r N' B δ H := by
  obtain ⟨h1, h2, h3, h4, ⟨g, b, hb, hbox⟩, h6, h7⟩ := h
  refine ⟨h1, h2, fun t c cs c0 ct cu => h3 t c cs c0 ct (front_narrow hX cu), h4, ⟨g, b, hb, ?_⟩,
    fun c hc => h6 c (front_narrow hX hc), h7⟩
  intro c hc hs z hz hf
  exact hbox c hc hs (front_narrow hX hz) hf

theorem arrivalW_narrow {G : BoxData} {Y : Tube} {N : ℕ} (hY : Narrower G Y N) {A : Comparison 2}
    {r : Side → ℝ} {N' : ℕ} {B δ H : ℝ} (h : arrivalW G A r N' B δ H) :
    arrivalW (narrowBox G Y) A r N' B δ H := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨h1, h2, fun t c cs c0 ct cu => h3 t c cs c0 ct ⟨cu.1, hY.follows _ cu.2⟩, h4⟩

/-- `N11_3Fin.front_arcs` uses no clause of `BoxData.valid` which the closed clause changes. -/
theorem front_arcsR {D : BoxData} {N : ℕ} {H : ℝ} (hD : N11_4R.boxValid D N H) :
    Arcs D.box.w {c | D.front c} := by
  have hE := hD.1
  have hK : MeasurableSet D.K := hD.2.2.2.2.2.2.1.1
  refine ⟨w_closed hE, ?_, fun x h => h.1.symm, fun x h => h.2.1, fun x h => ?_⟩
  · have h1 : MeasurableSet {c : Curve | c = D.box.toW c} := measurableSet_eq_fun measurable_id (meas_toW hE)
    exact h1.inter ((meas_finish (w_closed hE)).inter (((meas_crossing hE) hK).inter
      (((meas_rev.comp (meas_toV hE)) (meas_follows hD.2.2.1)).inter ((meas_toV hE) (meas_exterior hE)))))
  · have h1 := disjoint_left.1 (hD.2.2.2.2.2.2.2.2.2.2.2.1 _ h.2.2.2.1)
    obtain ⟨T, σ, c, -, -⟩ := exists_cut hE x
    have hσ : σ ∈ unitInterval := ⟨c.σ_mem.1, c.σ_mem.2.trans c.T_mem.2⟩
    rw [c.toV, seg_rev (run_cont x) I0 hσ] at h1
    exact h1 (mem_seg (run_cont x) I0 hσ ⟨le_rfl, hσ.1⟩).2

/-- Restricting a completed law to a finer tube gives the completed law of the finer tube. -/
theorem complete_narrow {k : ℝ} (hk : ordinary k) {d : ChordData} (hd : d.good) {T Y : Tube} (hY : Y.valid)
    (h : ∀ c, Y.follows c → T.follows c) :
    (T.complete d k).restrict {c | Y.follows c} = Y.complete d k := by
  have hw : d.w.ready := hd.1
  have hfm : AEMeasurable (fun c : Curve => c.map d.f) (chordal k d.w) :=
    N17_2Chart.aemeasurable_map N11_1FinFin.half_compact hd.2.1.2 (N11_3Fin.ae_trace_half hk hw)
  have hQ : MeasurableSet {c : Curve | Y.follows c} := N11_3Fin.meas_follows hY
  unfold Tube.complete inChart
  rw [Measure.restrict_map_of_aemeasurable (hfm.mono_measure Measure.restrict_le_self) hQ,
    Measure.restrict_restrict₀]
  · congr 2
    ext c
    exact ⟨fun ⟨a, b, _⟩ => ⟨b, a⟩, fun ⟨a, b⟩ => ⟨b, a, h _ b⟩⟩
  · exact (hfm.mono_measure Measure.restrict_le_self).nullMeasurableSet_preimage hQ

theorem validW_narrow {n : ℕ} {T : Stroke n} {F G : BoxData} {X Y : Tube} {k : ℝ} {r r' : Side → ℝ} {N : ℕ}
    {B δ H : ℝ} (hk : ordinary k) (h : T.ValidW F G k r r' N B δ H) (hF : N11_4R.boxValid F N H)
    (hX : Narrower F X N)
    (hY : Narrower G Y N) :
    (narrowStroke T Y).ValidW (narrowBox F X) (narrowBox G Y) k r r' N B δ H := by
  have hE : F.box.valid := hF.1
  have hF' := valid_narrow hF hX
  set A' : Set Curve := {c | (narrowBox F X).front c} with hA'
  have mA : MeasurableSet A' := (front_arcsR hF').meas
  have mW : Measurable F.box.toW := N11_3Fin.meas_toW hE
  have mG : Measurable fun c : Curve => (F.box.toW c, F.box.fromW c) := mW.prodMk (N11_3Fin.meas_fromW hE)
  have hsub : (narrowBox F X).startEvent ⊆ F.startEvent := fun c hc => front_narrow hX hc
  have hrest : (T.d.law k).restrict (narrowBox F X).startEvent =
      ((T.d.law k).restrict F.startEvent).restrict (F.box.toW ⁻¹' A') := by
    rw [Measure.restrict_restrict (mA.preimage mW)]
    congr 1
    exact (inter_eq_left.2 hsub).symm
  have hfront : T.front (narrowBox F X) k = (T.front F k).restrict A' := by
    show ((T.d.law k).restrict (narrowBox F X).startEvent).map F.box.toW = _
    rw [hrest, Stroke.front, Measure.restrict_map mW mA]
  have hle : T.front (narrowBox F X) k ≤ T.front F k := hfront ▸ Measure.restrict_le_self
  have : SFinite (T.d.law k) := h.sfin_d
  have : SFinite (T.front F k) := by unfold Stroke.front; infer_instance
  refine
    { dep := departureW_narrow hX h.dep
      dom := h.dom
      sfin_d := h.sfin_d
      sfin_mid := h.sfin_mid
      meas_rec := h.meas_rec
      meas_rest := h.meas_rest
      meas_keep := h.meas_keep
      meas_E := h.meas_E.inter ((N11_3Fin.meas_follows hY.valid).preimage measurable_snd)
      mid := h.mid.filter_mono (ae_mono hle)
      far := ?_
      markov₁ := ?_
      markov₂ := h.markov₂.filter_mono (ae_mono hle) }
  · refine (h.far.filter_mono (ae_mono hle)).mono fun u hu => hu.mono fun m hm => ?_
    obtain ⟨a, b, c⟩ := hm
    refine ⟨arrivalW_narrow hY a, b, ?_⟩
    show (T.L₂ (u, m)).restrict (T.E (u, m) ∩ {c | Y.follows c}) = Y.complete (T.far u m).before.d k
    have good : (T.far u m).before.d.good := (a.1.2.2.2.1 false).1
    rw [inter_comm, ← Measure.restrict_restrict (N11_3Fin.meas_follows hY.valid), c]
    exact complete_narrow hk good hY.valid hY.follows
  · show ((T.d.law k).restrict (narrowBox F X).startEvent).map (fun c => (F.box.toW c, F.box.fromW c)) =
      T.front (narrowBox F X) k ⊗ₘ T.L₁
    have e : F.box.toW ⁻¹' A' = (fun c => (F.box.toW c, F.box.fromW c)) ⁻¹' (A' ×ˢ univ) := by
      ext c; simp
    rw [hfront, hrest, e, ← Measure.restrict_map mG (mA.prod MeasurableSet.univ), h.markov₁,
      compProd_restrict_fst _ _ mA]

/-- What the protected chord has to supply, for one chord event pair. `Pc` is the protected chord law, `R` the record
between the cuts, `E` the broad and `E'` the longer chord test, `X` and `Y` the longer tubes at the two ends. -/
def Carried (Pc : Measure Curve) (R : Curve → Curve) (E E' : Set Curve) (F G : BoxData) (X Y : Tube) (k : ℝ)
    (r r' : Side → ℝ) (N n : ℕ) (B δ H : ℝ) : Prop :=
  ∃ T : Stroke n, T.ValidW F G k r r' N B δ H ∧
    ∀ S : Set Curve, MeasurableSet S → ∃ Z : Set (Curve × Curve), MeasurableSet Z ∧
      (narrowStroke T Y).Supported (narrowBox F X) (narrowBox G Y) k r r' δ Z ∧
      Pc (E ∩ R ⁻¹' S) ≤ T.law F k Z ∧ (narrowStroke T Y).law (narrowBox F X) k Z ≤ Pc (E' ∩ R ⁻¹' S)

/-- NAMED STATEMENT (open).  Finitely many boxes (one for each choice of labels and end), chosen before the copy and
the level, so that the constant does not depend on them. -/
def ProtectedStrokeStmt (k : ℝ) (p : Profile) : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, Admissible p L A →
    ∃ (ι : Type) (_ : Finite ι) (F G : ι → BoxData) (X Y : ι → Tube) (N n : ℕ) (B δ H D₀ : ℝ) (r r' : Side → ℝ),
      0 < B ∧ 0 < δ ∧ 0 < H ∧ 40*L < D₀ ∧ (∀ s, -2 < r s) ∧ (∀ s, -2 < r' s) ∧
      (∀ x, BoxOK (F x) N H ∧ BoxOK (G x) N H ∧ Narrower (F x) (X x) N ∧ Narrower (G x) (Y x) N) ∧
      ∀ C : Copy A, C.compatible → ∀ D : ℝ, D₀ ≤ D → p.clearEnds (D-40*L) → ∀ out,
        (C.mTest L D out false).Nonempty →
          ∃ x : ι, Carried (p.reference k) (C.middle L D out) (C.mTest L D out false) (C.mTest L D out true)
            (F x) (G x) (X x) (Y x) k r r' N n B δ H

/-- NAMED STATEMENT.  `single_transitionW` with the closed crossing clause in the box data. -/
def SingleW : Prop :=
  ∀ (k δ B H : ℝ), ordinary k → 0 < δ → 0 < B → 0 < H →
    ∀ (N n : ℕ) (r r' : Side → ℝ), (∀ s, -2 < r s) → (∀ s, -2 < r' s) → ∀ (F G : BoxData), N11_4R.boxValid F N H →
      N11_4R.boxValid G N H → F.fixed.launch ∈ F.box.F '' {z ∈ EndBox.frame | 2 < z.re} →
      G.fixed.launch ∈ G.box.F '' {z ∈ EndBox.frame | 2 < z.re} →
      ∃ M : ℝ, 0 < M ∧ ∀ T : Stroke n, T.ValidW F G k r r' N B δ H →
        IsFiniteMeasure (T.reference F k) ∧
        T.law F k ≤ ENNReal.ofReal M • T.reference F k ∧
        ∀ Z : Set (Curve × Curve), MeasurableSet Z → T.Supported F G k r r' δ Z →
          (T.reference F k).restrict Z ≤ ENNReal.ofReal M • T.law F k

/-- One member of the family: the constant depends on the boxes, the tubes and the bounds only. -/
theorem one_box (hS : SingleW) (k δ B H : ℝ) (hk : ordinary k) (hd : 0 < δ) (hB : 0 < B)
    (hH : 0 < H) (N n : ℕ) (r r' : Side → ℝ) (hr : ∀ s, -2 < r s) (hr' : ∀ s, -2 < r' s) (F G : BoxData) (X Y : Tube) (hF : BoxOK F N H)
    (hG : BoxOK G N H) (hX : Narrower F X N) (hY : Narrower G Y N) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (Pc : Measure Curve) (R : Curve → Curve) (E E' : Set Curve),
      Carried Pc R E E' F G X Y k r r' N n B δ H → ∀ S : Set Curve, MeasurableSet S →
        Pc (E ∩ R ⁻¹' S) ≤ ENNReal.ofReal M * Pc (E' ∩ R ⁻¹' S) := by
  have hF' := boxOK_narrow hF hX
  have hG' := boxOK_narrow hG hY
  obtain ⟨M, hM, h⟩ := hS k δ B H hk hd hB hH N n r r' hr hr' F G hF.1 hG.1 hF.2 hG.2
  obtain ⟨M', hM', h'⟩ := hS k δ B H hk hd hB hH N n r r' hr hr' _ _ hF'.1 hG'.1 hF'.2 hG'.2
  refine ⟨M * M', (mul_pos hM hM').le, fun Pc R E E' ⟨T, hT, hZ⟩ S hS => ?_⟩
  obtain ⟨Z, Zm, Zr, up, low⟩ := hZ S hS
  have hT' := validW_narrow hk hT hF.1 hX hY
  have a : T.law F k Z ≤ ENNReal.ofReal M * T.reference F k Z := by
    have := (h T hT).2.1 Z
    rwa [Measure.smul_apply, smul_eq_mul] at this
  have b : (narrowStroke T Y).reference (narrowBox F X) k Z ≤
      ENNReal.ofReal M' * (narrowStroke T Y).law (narrowBox F X) k Z := by
    have := (h' _ hT').2.2 Z Zm Zr Z
    rwa [Measure.restrict_apply Zm, inter_self, Measure.smul_apply, smul_eq_mul] at this
  have href : T.reference F k = (narrowStroke T Y).reference (narrowBox F X) k := rfl
  calc Pc (E ∩ R ⁻¹' S) ≤ T.law F k Z := up
    _ ≤ ENNReal.ofReal M * T.reference F k Z := a
    _ ≤ ENNReal.ofReal M * (ENNReal.ofReal M' * (narrowStroke T Y).law (narrowBox F X) k Z) := by
        rw [href]; exact mul_le_mul_right b _
    _ ≤ ENNReal.ofReal (M * M') * Pc (E' ∩ R ⁻¹' S) := by
        rw [ENNReal.ofReal_mul hM.le, mul_assoc]
        exact mul_le_mul_right (mul_le_mul_right low _) _

/-- The comparison with the middle reference. -/
theorem protected_longer (hS : SingleW) (k : ℝ) (hk : ordinary k) (p : Profile) (hstroke : ProtectedStrokeStmt k p) :
    ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, Admissible p L A →
      ∃ M D₀ : ℝ, 0 < M ∧ 40*L < D₀ ∧
        ∀ C : Copy A, C.compatible → ∀ D : ℝ, D₀ ≤ D → p.clearEnds (D-40*L) → ∀ out,
          ∀ S : Set Curve, MeasurableSet S →
            p.reference k (C.mTest L D out false ∩ C.middle L D out ⁻¹' S) ≤
              ENNReal.ofReal M * p.reference k (C.mTest L D out true ∩ C.middle L D out ⁻¹' S) := by
  filter_upwards [hstroke] with L hL A hA
  obtain ⟨ι, hι, F, G, X, Y, N, n, B, δ, H, D₀, r, r', hB, hd, hH, hD, hr, hr', hbox, hC⟩ := hL A hA
  have one := fun x => one_box hS k δ B H hk hd hB hH N n r r' hr hr' (F x) (G x) (X x) (Y x)
    (hbox x).1 (hbox x).2.1 (hbox x).2.2.1 (hbox x).2.2.2
  choose M hM0 hM using one
  have := Fintype.ofFinite ι
  have tot : ∀ x, M x ≤ ∑ y, M y := fun x => Finset.single_le_sum (fun y _ => hM0 y) (Finset.mem_univ x)
  refine ⟨(∑ y, M y) + 1, D₀, add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun y _ => hM0 y) one_pos, hD,
    fun C hc D hD' hclear out S hS => ?_⟩
  rcases (C.mTest L D out false).eq_empty_or_nonempty with he | hne
  · simp [he]
  obtain ⟨x, hx⟩ := hC C hc D hD' hclear out hne
  refine (hM x _ _ _ _ hx S hS).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
  exact (tot x).trans (le_add_of_nonneg_right zero_le_one)

end IGBlueprint.Lib.N11_4Protected

#print axioms IGBlueprint.Lib.N11_4Protected.one_box
#print axioms IGBlueprint.Lib.N11_4Protected.protected_longer
#print axioms IGBlueprint.Lib.N11_4Protected.validW_narrow
