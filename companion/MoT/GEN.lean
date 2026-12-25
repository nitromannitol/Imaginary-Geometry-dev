import MoT.GENA
import MoT.Sk04JoinB
import MoT.Sk04JoinC
import MoT.S04C3
import MoT.SRO4

/-!
# The general facts of `SrfOpen.lean`, from finished theorems

None of the files imported here uses a statement of
`SrfOpen.lean`, and none of them is a file which uses these facts; so in the users the name `X` can be replaced by `GEN.X`.
`GEN.cut_eq` is in `GENC.lean`, `GEN.coneCut_eq` in `GENK.lean` (it loads library files which cannot stand beside those of Section 13), the facts of
`ForOpen.lean` are in `GENF.lean`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.GEN

open MoT.Sk04

variable {γ : ℝ}

/-! ## Proved elsewhere under another name -/

theorem exists_latH : ∃ P, IsGaussField hWin latH P := S03F3.exists_latH
theorem exists_latC : ∃ P, IsGaussField ⊤ latC P := S03F3.exists_latC
theorem isPoisson_poissonSeq : ∀ {X : Type} [MeasurableSpace X] [Inhabited X] (μ : Measure X)
    [SigmaFinite μ], Lev.IsPoisson pointMeasure μ (poissonSeq μ) := @S04J0.isPoisson_poissonSeq
theorem sigmaFinite_beadMeasure : ∀ {γ c : ℝ} (hγ : γ ∈ Ioo 0 2) (hc : 0 < c),
    SigmaFinite (beadMeasure γ c) := @SRO3.sigmaFinite_beadMeasure
theorem aemeasurable_thick : ∀ {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : γ ^ 2 / 2 ≤ W),
    AEMeasurable (fun p : TwoSided × HField => radField γ (firstHit 2 (wedgeDrift γ W) p.1) p.2)
      (fieldSample hWin latH) := @SRO3.aemeasurable_thick
theorem aemeasurable_cone : ∀ {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : 0 < W),
    AEMeasurable (fun p : TwoSided × PlaneField => radField γ (firstHit 1 (coneDrift γ W) p.1) p.2)
      (fieldSample ⊤ latC) := @SRO3.aemeasurable_cone
theorem aemeasurable_bead : ∀ {γ c : ℝ} (hγ : γ ∈ Ioo 0 2) (hc : 0 < c),
    AEMeasurable (beadOf γ c (U := hWin) 2) ((fieldSample hWin latH).prod (maxInt 2 c)) := @SRO3.aemeasurable_bead
theorem aemeasurable_sphere : ∀ {γ c : ℝ} (hγ : γ ∈ Ioo 0 2) (hc : 0 < c),
    AEMeasurable (beadOf γ c (U := ⊤) 1) ((fieldSample ⊤ latC).prod (maxInt 1 c)) := @SRO3.aemeasurable_sphere
theorem fanLaw_spec : ∀ {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {n : ℕ} (w : Fin (n + 1) → ℝ) (hw : ∀ i, 0 < w i),
    (fanData γ (∑ i, w i)).valid ∧ IsProbabilityMeasure (fanLaw γ w) ∧
      ∀ θ, AEMeasurable ((fanData γ (∑ i, w i)).line (γ ^ 2) 0 θ) (fanData γ (∑ i, w i)).law := @SRO4.fanLaw_spec
theorem fanLaw_one : ∀ {γ W₁ W₂ : ℝ} (hγ : γ ∈ Ioo 0 2) (h₁ : 0 < W₁) (h₂ : 0 < W₂),
    fanLaw γ ![W₁, W₂] = oneCurve (adjLaw (γ ^ 2) (W₁ - 2) (W₂ - 2)) := @SRO4.fanLaw_one
theorem cone_shift : ∀ {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) (c : ℝ),
    HasLawOn (coneField γ W) (fun h => DSphere.mk γ (shift h c, (Fin.elim0 : Fin 0 → Curve)))
      (cone γ W) := @S04L4.cone_shift

/-! ## Row 4.S1: area and length of wedges and cones -/

/-- A property of almost every thick wedge and of almost every bead holds for all beads of a wedge. -/
theorem ae_wedge {W : ℝ} (hγ : γ ∈ Ioo 0 2) {p : HField → Prop} (h1 : γ ^ 2 / 2 ≤ W → ∀ᵐ h ∂thickField γ W, p h)
    (h2 : ∀ c, 0 < c → ∀ᵐ h ∂beadMeasure γ c, p h) : ∀ᵐ r ∂rawWedge γ W, ∀ i l h, r i = some (l, h) → p h := by
  unfold rawWedge
  split_ifs with hW
  · exact ae_single (h1 hW)
  · exact S08L.ae_thin hγ (not_le.1 hW) h2

theorem ae_wedge_area_length : ∀ {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : 0 < W),
    ∀ᵐ r ∂rawWedge γ W, ∀ i l h, r i = Option.some (l, h) → AreaReadings γ h ∧ LengthReadings γ h ∧
      (∀ x, qArea γ h (Metric.ball 0 x) < ⊤) ∧ ∀ s x, bankLen γ h s (Ioc 0 x) < ⊤ := by
  intro γ W hγ hW
  obtain ⟨-, -, -, -, -, T, B, -⟩ := S03S2.fields hγ
  refine ae_wedge hγ (fun hW => ?_) fun c hc => ?_
  · filter_upwards [area_rule hγ (T W hW).1, edge_rule hγ flatEdge_zero (T W hW).2, (S04L5.two_ends hγ).1 W hW] with h h1 h2 h3
    exact ⟨areaReadings h1, lengthReadings h2, h3.1.fin, fun s => (h3.2 s).fin⟩
  · filter_upwards [area_rule hγ (B c hc).1, edge_rule hγ flatEdge_zero (B c hc).2, ((S04C1.tails hγ).2.1 c hc).1] with h h1 h2 h3
    exact ⟨areaReadings h1, lengthReadings h2, fun x => (measure_mono (subset_univ _)).trans_lt h3.2.1,
      fun s x => (measure_mono (subset_univ _)).trans_lt (h3.2.2 s).2⟩

theorem ae_cone_area : ∀ {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : 0 < W),
    ∀ᵐ h ∂coneField γ W, AreaReadings γ (restrictField deletedPlane h) ∧
      (∀ x, planeArea γ h (Metric.ball 0 x) < ⊤) ∧ planeArea γ h univ = ⊤ := by
  intro γ W hγ hW
  have h1 := ((S03S2.fields hγ).2.2.2.2.2.2.2 W hW).1.1
  rw [offMarks_zero] at h1
  have h2 := ae_of_ae_map (Lib.N2_3R.measurable_restrictField le_top).aemeasurable (area_rule hγ h1)
  filter_upwards [h2, (S04L5.two_ends hγ).2 W hW] with h h3 h4
  exact ⟨areaReadings h3, h4.fin, top_le_iff.1 (le_of_tendsto' h4.top fun x => measure_mono (subset_univ _))⟩

theorem ae_qArea_eq_areaLimit : ∀ {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : 0 < W),
    ∀ᵐ r ∂rawWedge γ W, ∀ i l h, r i = Option.some (l, h) → qArea γ h = areaLimit γ h := by
  intro γ W hγ hW
  have A : ∀ μ : Measure HField, Anc.LocGFF hWin μ → ∀ᵐ h ∂μ, qArea γ h = areaLimit γ h := fun μ hμ =>
    (S03A2.area_class hγ hWin μ hμ).mono fun h H => H.self.circles
  obtain ⟨-, -, -, -, -, T, B, -⟩ := S03S2.fields hγ
  exact ae_wedge hγ (fun hW => A _ (T W hW).1) fun c hc => A _ (B c hc).1

theorem ae_thick_bank : ∀ {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : γ ^ 2 / 2 ≤ W),
    ∀ᵐ h ∂thickField γ W, qArea γ h univ = ⊤ ∧ ∀ s, bankTotal γ h s = ⊤ := by
  intro γ W hγ hW
  filter_upwards [(S04L5.two_ends hγ).1 W hW] with h h4
  exact ⟨top_le_iff.1 (le_of_tendsto' h4.1.top fun x => measure_mono (subset_univ _)),
    fun s => top_le_iff.1 (le_of_tendsto' (h4.2 s).top fun x => measure_mono (subset_univ _))⟩

theorem ae_thin : ∀ {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) (hW' : W < γ ^ 2 / 2),
    ∀ᵐ r ∂thinRaw γ W,
      (∀ i, (r i).isSome → 0 < lab r i ∧ qArea γ (fieldAt r i) univ < ⊤ ∧
        ∀ s, 0 < bankTotal γ (fieldAt r i) s ∧ bankTotal γ (fieldAt r i) s < ⊤) ∧
      (∀ i j, (r i).isSome → (r j).isSome → lab r i = lab r j → i = j) ∧
      (∀ a b : ℝ, 0 ≤ a → a < b → ∃ i, (r i).isSome ∧ lab r i ∈ Ioo a b) ∧
      ∀ s, (∀ T, (∑' i, if (r i).isSome ∧ lab r i ≤ T then bankTotal γ (fieldAt r i) s else 0) < ⊤) ∧
        (∑' i, if (r i).isSome then bankTotal γ (fieldAt r i) s else 0) = ⊤ := by
  intro γ W hγ hW hW'
  filter_upwards [S04J0.labels_sizes_sums_of @S03A2M.choice_borel @S04C1.tails hγ hW hW'] with r hr
  exact ⟨fun i hi => ⟨(hr.1 i hi).1, ((hr.1 i hi).2 .area).2, fun s => (hr.1 i hi).2 (.len s)⟩, hr.2.1, hr.2.2.1, fun s => hr.2.2.2 (.len s)⟩

/-! ## Row 4.S2: adding a constant -/

/-- The intensity of the thin wedge is kept when the labels are multiplied by `e^{cb}` and `b` is added to the fields. -/
theorem inten_map (hγ : γ ∈ Ioo 0 2) {w : ℝ} (hw' : w < γ ^ 2 / 2) (b : ℝ) :
    (S04C2B.inten γ w).map (fun p => (Real.exp (-wedgeDrift γ w * b) * p.1, shift p.2 b)) = S04C2B.inten γ w := by
  have := S04C2B.sigmaFinite_bead hγ hw'
  set a := Real.exp (-wedgeDrift γ w * b) with ha
  have ha0 : 0 < a := Real.exp_pos _
  unfold S04C2B.inten
  have h1 := Measure.map_prod_map (volume.restrict (Ioi (0 : ℝ))) (beadMeasure γ (-wedgeDrift γ w)) (measurable_const_mul a)
    (S04L4.measurable_shift b)
  rw [S04C2B.map_mul_vol ha0, (S04C1.beadSymm hγ (S04C2B.drift_pos hγ hw')).2.2.1 b, ← ha] at h1
  refine Eq.trans h1.symm ?_
  rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, ← ENNReal.ofReal_mul (inv_pos.2 ha0).le,
    inv_mul_cancel₀ ha0.ne', ENNReal.ofReal_one, one_smul]

theorem thin_shift (hγ : γ ∈ Ioo 0 2) {w : ℝ} (hw' : w < γ ^ 2 / 2) (b : ℝ) :
    HasLawOn (thinRaw γ w) (fun r => plainBeads γ (r.map fun h => shift h b)) ((thinRaw γ w).map (plainBeads γ)) := by
  have := S04C2B.sigmaFinite_inten hγ hw'
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hf : Measurable fun p : ℝ × HField => (Real.exp (-wedgeDrift γ w * b) * p.1, shift p.2 b) :=
    (measurable_fst.const_mul _).prodMk ((S04L4.measurable_shift b).comp measurable_snd)
  have hr : Measurable fun (r : RawChain HField) n => (r n).map fun p => (Real.exp (-wedgeDrift γ w * b) * p.1, shift p.2 b) :=
    measurable_pi_iff.2 fun n => (measurable_option_map hf).comp (measurable_pi_apply n)
  have h1 : Lev.IsPoisson (fun r : RawChain HField => pointMeasure fun n => (r n).map fun p => (Real.exp (-wedgeDrift γ w * b) * p.1, shift p.2 b))
      (S04C2B.inten γ w) (thinRaw γ w) := by
    have h := POIA.isPoisson_map (S04C2B.poisson hγ hw') hf
    rw [inten_map hγ hw' b] at h
    have e : (fun r : RawChain HField => pointMeasure fun n => (r n).map fun p => (Real.exp (-wedgeDrift γ w * b) * p.1, shift p.2 b)) =
        fun r => (pointMeasure r).map fun p => (Real.exp (-wedgeDrift γ w * b) * p.1, shift p.2 b) :=
      funext fun r => S04C2B.pointMeasure_map r hf
    rw [e]; exact h
  have h2 := S04J1.law_of_samePoints hr.aemeasurable h1 (measurable_plainBeads γ) (plainBeads_inv γ)
  simp only [plainBeads_relabel γ (Real.exp_pos _) b] at h2
  exact h2

/-- As in `Sk04JoinC` (repeated: the compiled `Sk04JoinC` is older than the proof of `S04L4.thick_shift` and still lists `sorryAx`). -/
theorem thick_shift (hγ : γ ∈ Ioo 0 2) {W : ℝ} (hW : γ ^ 2 / 2 ≤ W) (b : ℝ) :
    HasLawOn ((thickField γ W).map RawChain.single) (fun r => plainBeads γ (r.map fun h => shift h b))
      (((thickField γ W).map RawChain.single).map (plainBeads γ)) := by
  have hm : Measurable fun r : RawChain HField => plainBeads γ (r.map fun h => shift h b) :=
    (measurable_plainBeads γ).comp (RawChain.measurable_map (measurable_shift b))
  refine ⟨hm.aemeasurable, ?_⟩
  have hs := S04L4.thick_shift hγ hW b
  have hc : Measurable fun x : Bead γ => Chain.mk (RawChain.single x) := Chain.measurable_mk.comp RawChain.measurable_single
  rw [Measure.map_map hm RawChain.measurable_single, Measure.map_map (measurable_plainBeads γ) RawChain.measurable_single]
  have e1 : (fun r : RawChain HField => plainBeads γ (r.map fun h => shift h b)) ∘ RawChain.single =
      (fun x : Bead γ => Chain.mk (RawChain.single x)) ∘ fun h => Bead.of γ (shift h b) :=
    funext fun h => by simp only [Function.comp, single_map, plainBeads_single]
  have e2 : plainBeads γ ∘ RawChain.single = (fun x : Bead γ => Chain.mk (RawChain.single x)) ∘ Bead.of γ :=
    funext fun h => plainBeads_single γ h
  have hb : Measurable fun h => Bead.of γ (shift h b) := (Bead.measurable_of γ).comp (measurable_shift b)
  rw [e1, e2, ← Measure.map_map hc hb, ← Measure.map_map hc (Bead.measurable_of γ)]
  exact congrArg _ hs.2

theorem wedge_shift : ∀ {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) (c : ℝ),
    HasLawOn (rawWedge γ W) (fun r => plainBeads γ (r.map fun h => shift h c)) (wedge γ W) := by
  intro γ W hγ hW c
  unfold wedge rawWedge
  split_ifs with h
  · exact thick_shift hγ h c
  · exact thin_shift hγ (not_le.1 h) c

/-! ## Row 4.C3: disks and spheres of given size -/

theorem perimeter_moment (hγ : γ ∈ Ioo 0 2) {c : ℝ} (hc : 0 < c) {q : ℝ} (hq : 0 < q) (hq' : q < 4 / γ ^ 2) :
    0 < ∫⁻ h, ENNReal.ofReal (perimeter γ h) ^ q ∂Anc.maxZero γ c ∧ ∫⁻ h, ENNReal.ofReal (perimeter γ h) ^ q ∂Anc.maxZero γ c < ⊤ := by
  have e : ∫⁻ h, ENNReal.ofReal (perimeter γ h) ^ q ∂Anc.maxZero γ c =
      ∫⁻ h, (bankTotal γ h .left + bankTotal γ h .right) ^ q ∂Anc.maxZero γ c := by
    refine lintegral_congr_ae ?_
    filter_upwards [((S04C1.tails hγ).2.1 c hc).2.1] with h hh
    have : ENNReal.ofReal (perimeter γ h) = bankTotal γ h .left + bankTotal γ h .right :=
      ENNReal.ofReal_toReal (ENNReal.add_lt_top.2 ⟨(hh.2.2 _).2, (hh.2.2 _).2⟩).ne
    rw [this]
  rw [e]
  rcases le_or_gt q 1 with h1 | h1
  · exact ((S04C1.tails hγ).2.2 c hc).2.1 q ⟨hq, h1⟩
  · exact (S04C3.moments hγ hc h1 hq').2.1

theorem sphere_moment (hγ : γ ∈ Ioo 0 2) {W : ℝ} (hW : 0 < W) {q : ℝ} (hq : 0 < q) (hq' : q < 4 / γ ^ 2) :
    0 < ∫⁻ h, ENNReal.ofReal (sphereArea γ h) ^ q ∂Anc.maxZeroC γ (coneDrift γ W) ∧
      ∫⁻ h, ENNReal.ofReal (sphereArea γ h) ^ q ∂Anc.maxZeroC γ (coneDrift γ W) < ⊤ := by
  rcases le_or_gt q 1 with h1 | h1
  · exact (S04C3.sphere hγ hW).2.2.1 q ⟨hq, h1⟩
  · exact (S04C3.moments hγ (sphere_drift hγ hW) h1 hq').2.2

theorem diskAt_spec : ∀ {γ W l : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : γ ^ 2 / 2 < W) (hW' : W < 2 + γ ^ 2 / 2) (hl : 0 < l),
    IsProbabilityMeasure (diskAt γ W l) ∧ ∀ᵐ h ∂diskAt γ W l, perimeter γ h = l := by
  intro γ W l hγ hW hW' hl
  have hd := disk_drift hγ hW
  exact ((S04C3.disk hγ hW).1 (perimeter_moment hγ hd (by have := hγ.1; positivity) (disk_exp hγ hW')).2).1 l hl

theorem sphereAt_spec : ∀ {γ W A : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) (hW' : W < 4) (hA : 0 < A),
    IsProbabilityMeasure (sphereAt γ W A) ∧ ∀ᵐ h ∂sphereAt γ W A, sphereArea γ h = A := by
  intro γ W A hγ hW hW' hA
  have hd := sphere_drift hγ hW
  exact ((S04C3.sphere hγ hW).2.2.2.1 (sphere_moment hγ hW (by have := hγ.1; positivity) (sphere_exp hγ hW')).2).1 A hA

theorem diskField_disintegration : ∀ {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : γ ^ 2 / 2 < W) (hW' : W < 2 + γ ^ 2 / 2),
    ∃ C : ℝ, 0 < C ∧ AEMeasurable (diskAt γ W) (volume.restrict (Ioi 0)) ∧ diskField γ W =
      ((volume.restrict (Ioi 0)).withDensity fun l =>
        ENNReal.ofReal (C * l ^ (-1 - 2 * wedgeDrift γ W / γ))).bind (diskAt γ W) := by
  intro γ W hγ hW hW'
  have hd := disk_drift hγ hW
  have ha : 0 < 2 * wedgeDrift γ W / γ := by have := hγ.1; positivity
  have hm := perimeter_moment hγ hd ha (disk_exp hγ hW')
  obtain ⟨-, h2, h3⟩ := (S04C3.disk hγ hW).1 hm.2
  refine ⟨_, mul_pos (ENNReal.toReal_pos hm.1.ne' hm.2.ne) ha, h2, ?_⟩
  rw [density_eq hm.2] at h3
  exact h3

theorem sphereField_disintegration : ∀ {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) (hW' : W < 4),
    ∃ C : ℝ, 0 < C ∧ AEMeasurable (sphereAt γ W) (volume.restrict (Ioi 0)) ∧ sphereField γ W =
      ((volume.restrict (Ioi 0)).withDensity fun A =>
        ENNReal.ofReal (C * A ^ (-1 - 2 * coneDrift γ W / γ))).bind (sphereAt γ W) := by
  intro γ W hγ hW hW'
  have hd := sphere_drift hγ hW
  have ha : 0 < 2 * coneDrift γ W / γ := by have := hγ.1; positivity
  have hm := sphere_moment hγ hW ha (sphere_exp hγ hW')
  obtain ⟨-, h2, h3⟩ := (S04C3.sphere hγ hW).2.2.2.1 hm.2
  refine ⟨_, mul_pos (ENNReal.toReal_pos hm.1.ne' hm.2.ne) ha, h2, ?_⟩
  rw [density_eq hm.2] at h3
  exact h3

end MoT.GEN
