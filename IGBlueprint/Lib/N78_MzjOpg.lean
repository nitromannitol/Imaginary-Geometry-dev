import IGBlueprint.Lib.N78_MzjOpf

/-! Node 78.1, `opening`: the ribbons (`Lib/N78_1Opening.lean` of the other group, team/x2, 85702cb5, l. 5024 to 5585, text and names unchanged) -/

section
/-!
# `ribbon_supply` (node 78.1), root

`ribbon_supply_of_parts` gives `RibbonSupply p P u` from seven named parts. Sections:

* the words of 77.5 (`keepsStubs`, `ribbonPair`, `pairSupport`), which the 78.1 files do not import;
* the parts, each a `def ... : Prop`;
* what is proved here: a path close to the model of the second ribbon leaves the inner fill for good before it meets
  the outer one; under one conditional law of the pair the ribbon event has positive probability; the retained data
  are then integrated back.
-/


set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

attribute [-instance] IGBlueprint.curveTopology

namespace IGBlueprint.E3
open IGBlueprint IGBlueprint.Lib

/-! ## The words of 77.5 -/

def sectorFull (B : Ribbon) (R : Region) : Prop :=
  IsOpen B.inner ∧ B.endFlanks ⊆ R ∧ ∃ ε > 0,
    (∀ᶠ t in 𝓝[>] (0 : ℝ), connectedComponentIn (sBall B.entry ε \ R) (B.model.run t) ⊆ B.inner) ∧
    (∀ᶠ t in 𝓝[<] (1 : ℝ), connectedComponentIn (sBall B.exit ε \ R) (B.model.run t) ⊆ B.inner)

def flankFull (B : Ribbon) (R : Region) : Prop :=
  ∀ u ∈ closure half \ half, B.chart u ∈ B.endFlanks → ∃ δ > 0, ∀ᶠ x in 𝓝[half] u,
    connectedComponentIn (sBall (B.chart u) δ \ R) (B.chart x) ⊆ B.outer

def ribbonFull (B : Ribbon) (R : Region) : Prop := endsFull B ∧ sectorFull B R ∧ flankFull B R

def keepsStubs (A D : Curve) (j : ℤ) (x : DirectedPair) : Prop :=
  A.Prefix x.1 ∧ D.rev.Prefix x.1.rev ∧ x.1.visits A.finish = 1 ∧ x.1.visits D.start = 1 ∧
    A.finish ∉ x.2.trace ∧ D.start ∉ x.2.trace ∧
    middleTurns x.1 (x.1.firstTime {A.finish}) (x.1.firstTime {D.start}) = j ∧
    orderedLifts (heldLift x.1) (relativeLift (heldLift x.1) x.2) x

def pocketPart (c : Curve) (x y : Sph) : Curve × Curve :=
  (c.part 0 (lastTime c x), c.part (c.firstTime {y}) 1)

def inStubRibbons (B C : Ribbon) (x : DirectedPair) : Prop :=
  B.confined (x.1.between B.entry B.exit) ∧ C.confined (outerPart x.2 C.entry C.exit)

def ribbonPair (B C : Ribbon) (A D : Curve) (j : ℤ) : Prop :=
  let R := A.trace ∪ D.trace
  B.valid ∧ C.valid ∧ ribbonFull B R ∧ ribbonFull C R ∧
    Disjoint B.outer C.outer ∧ Disjoint (B.outer ∪ C.outer) R ∧
    B.entry = A.finish ∧ B.exit = D.start ∧
    ∃ E F : Curve, E.trace ⊆ innerFill A ∧ F.trace ⊆ outerFill D ∧ E.finish = C.entry ∧ F.start = C.exit ∧
      keepsStubs A D j ((A.join B.model).join D, (E.join C.model).join F)

def pairSupport (P : Measure DirectedPair) (A D : Curve) (j : ℤ) (p : PairParameters) : Prop :=
  Conditional P Prod.snd Prod.fst (fun Y M => ∀ X, keepsStubs A D j (X,Y) → supportAt M X) ∧
  Conditional P Prod.fst Prod.snd (fun X M => ∀ Y, keepsStubs A D j (X,Y) → supportAt M Y) ∧
  ∃ Z : Sph → Sph → Measure (Curve × Curve), (∀ a b, IsFiniteMeasure (Z a b)) ∧
    ∀ B C, ribbonPair B C A D j → Positive P {x | inStubRibbons B C x} →
      Equivalent ((P.restrict {x | inStubRibbons B C x}).map fun x =>
          (x.1.between B.entry B.exit, outerPart x.2 C.entry C.exit, pocketPart x.2 C.entry C.exit))
        ((B.reference p.q .bare).prod ((C.reference p.q p.word).prod (Z C.entry C.exit)))

/-! ## The parts -/

/-- Part 4 (77.4: a ribbon pair from the deformation, and the positivity of its cell with the pockets). -/
def CellPositive (p : PairParameters) : Prop :=
  ∀ μ : Measure DirectedPair, IsProbabilityMeasure μ → ∀ (A D : Curve) (j : ℤ),
    Disjoint (innerFill A) (outerFill D) → (∀ᵐ x ∂μ, keepsStubs A D j x) → pairSupport μ A D j p →
    ∃ B C : Ribbon, ribbonPair B C A D j ∧
      Positive μ {x | inStubRibbons B C x ∧
        (x.2.part 0 (lastTime x.2 C.entry)).trace ⊆ innerFill A ∧
        (x.2.part (x.2.firstTime {C.exit}) 1).trace ⊆ outerFill D}

/-- Part 5: the two reference chords of a ribbon with open inner region are finite measures on confined chords; the
bare one stays off the boundary. -/
def RefPaths (p : PairParameters) : Prop :=
  ∀ B : Ribbon, B.valid → IsOpen B.inner →
    IsFiniteMeasure (B.reference p.q .bare) ∧ IsFiniteMeasure (B.reference p.q p.word) ∧
    (∀ᵐ m ∂B.reference p.q .bare, B.confined m ∧ m.openTrace ⊆ B.outer) ∧
    (∀ᵐ m ∂B.reference p.q p.word, B.confined m)

/-- Part 6: the model of a full ribbon is in the support of its reference chord. -/
def RefSupport (p : PairParameters) : Prop :=
  ∀ (C : Ribbon) (R : Region), C.valid → ribbonFull C R → supportAt (C.reference p.q p.word) C.model

/-- Part 7 (77.4, `measurable_record`). -/
def RecordMeasurable : Prop :=
  ∀ a b c d : Sph, Measurable fun x : DirectedPair => (x.1.between a b, outerPart x.2 c d, pocketPart x.2 c d)

/-! ## Proved here -/

lemma meas_in {K : Set Sph} (hK : IsClosed K) : MeasurableSet {c : Curve | c.trace ⊆ K} :=
  (Lib.N17_2Chart.isClosed_traceIn hK).measurableSet

/-- A part of a curve on whose times the path is injective is simple. -/
lemma simple_part_inj {c : Curve} {a b : ℝ} (hab : a < b) (hc : InjOn c.run (Icc a b)) : (c.part a b).Simple := by
  obtain ⟨g, hg, hgu⟩ := part_eq_ofRaw c a b
  rw [hg]
  refine Lib.N4_5B.simple_ofRaw fun u v huv => ?_
  have hmem : ∀ w : unitInterval, a + (b - a) * (w : ℝ) ∈ Icc a b := fun w => by
    obtain ⟨w0, w1⟩ := w.2
    constructor <;> nlinarith
  rw [hgu, hgu] at huv
  have h := hc (hmem u) (hmem v) huv
  exact Subtype.ext (mul_left_cancel₀ (sub_pos.2 hab).ne' (add_left_cancel h))

lemma firstTime_mem (c : Curve) (A : Set Sph) : c.firstTime A ∈ unitInterval := by
  have hmem : ∀ t ∈ insert (1 : ℝ) {s ∈ unitInterval | c.run s ∈ A}, t ∈ unitInterval := by
    rintro t (rfl | ht)
    exacts [⟨zero_le_one, le_rfl⟩, ht.1]
  exact ⟨le_csInf (insert_nonempty _ _) fun t ht => (hmem t ht).1,
    csInf_le ⟨0, fun t ht => (hmem t ht).1⟩ (mem_insert _ _)⟩

/-- A part of `c` which is close to the model of `C`, and ends at the exit, leaves `K` for good before it meets `L`. -/
lemma order_of_near (C : Ribbon) (K L : Set Sph) (hK : IsClosed K) (hL : IsClosed L) (hKL : Disjoint K L)
    (hv : C.valid) (hen : C.entry ∈ K) (hex : C.exit ∈ L) (hSK : Disjoint C.model.openTrace K)
    (hSL : Disjoint C.model.openTrace L) :
    ∃ δ > 0, ∀ (c : Curve) (lo hi : ℝ), lo < hi → (c.part lo hi).finish = C.exit →
      C.model.fd (c.part lo hi) < δ →
      ∃ a b : ℝ, lo ≤ a ∧ a < b ∧ b ≤ hi ∧ Disjoint (c.run '' Icc a hi) K ∧ Disjoint (c.run '' Icc lo b) L := by
  letI : MetricSpace Sph := Lib.CurveBorel.sphMetric
  obtain ⟨-, -, -, -, -, hstart, hfinish, -⟩ := hv
  set r : RawCurve := C.model.rep with hr
  have hrun : ∀ u : unitInterval, C.model.run u = r u := fun u => Lib.N17_2Chart.run_coe _ u
  set half' : unitInterval := ⟨1/2, by norm_num, by norm_num⟩ with hhalf
  have hH1 : IsCompact (r '' Iic half') := (isClosed_Iic.isCompact).image r.continuous
  have hH2 : IsCompact (r '' Ici half') := (isClosed_Ici.isCompact).image r.continuous
  have h1 : r '' Iic half' ⊆ Lᶜ := by
    rintro _ ⟨u, hu, rfl⟩ hyL
    have hu2 : (u : ℝ) ≤ 1/2 := hu
    rcases u.2.1.eq_or_lt with h0 | h0
    · have : r u = C.entry := by
        rw [← hrun u, ← h0]; exact hstart
      exact Set.disjoint_left.1 hKL hen (this ▸ hyL)
    · exact Set.disjoint_left.1 hSL ⟨u, ⟨h0, by linarith⟩, hrun u⟩ hyL
  have h2 : r '' Ici half' ⊆ Kᶜ := by
    rintro _ ⟨u, hu, rfl⟩ hyK
    have hu2 : (1/2 : ℝ) ≤ u := hu
    rcases u.2.2.eq_or_lt with h0 | h0
    · have : r u = C.exit := by
        rw [← hrun u, h0]; exact hfinish
      exact Set.disjoint_left.1 hKL (this ▸ hyK) hex
    · exact Set.disjoint_left.1 hSK ⟨u, ⟨by linarith, h0⟩, hrun u⟩ hyK
  obtain ⟨δ1, hδ1, hs1⟩ := hH1.exists_thickening_subset_open hL.isOpen_compl h1
  obtain ⟨δ2, hδ2, hs2⟩ := hH2.exists_thickening_subset_open hK.isOpen_compl h2
  refine ⟨min δ1 δ2, lt_min hδ1 hδ2, fun c lo hi hlh hfin hfd => ?_⟩
  obtain ⟨g, hg, hgv⟩ := part_eq_ofRaw c lo hi
  have hmod : C.model = Curve.ofRaw r := (Lib.N17_2Chart.ofRaw_rep _).symm
  rw [hmod, hg, Lib.CurveBorel.fd_ofRaw] at hfd
  obtain ⟨e, he⟩ := Lib.CurveBorel.exists_mc_lt hfd
  have hclose : ∀ u, dist (g (e u)) (r u) < min δ1 δ2 := fun u => by
    rw [dist_comm]
    exact (Lib.CurveBorel.dist_le_sdist _ _).trans_lt ((Lib.CurveBorel.le_mc r g e u).trans_lt he)
  set τ : unitInterval := e half' with hτ
  have hbefore : ∀ v : unitInterval, v ≤ τ → g v ∉ L := by
    intro v hvτ
    have hu : e.symm v ≤ half' := by
      rw [← e.symm_apply_apply half']
      exact e.symm.monotone hvτ
    refine hs1 (Metric.mem_thickening_iff.2 ⟨r (e.symm v), ⟨_, hu, rfl⟩, ?_⟩)
    have := hclose (e.symm v)
    rw [e.apply_symm_apply] at this
    exact this.trans_le (min_le_left _ _)
  have hafter : ∀ v : unitInterval, τ ≤ v → g v ∉ K := by
    intro v hvτ
    have hu : half' ≤ e.symm v := by
      rw [← e.symm_apply_apply half']
      exact e.symm.monotone hvτ
    refine hs2 (Metric.mem_thickening_iff.2 ⟨r (e.symm v), ⟨_, hu, rfl⟩, ?_⟩)
    have := hclose (e.symm v)
    rw [e.apply_symm_apply] at this
    exact this.trans_le (min_le_right _ _)
  have hτ1 : (τ : ℝ) < 1 := by
    have h : half' < (1 : unitInterval) := by
      change (1/2 : ℝ) < 1
      norm_num
    have h' : e half' < e 1 := e.strictMono h
    exact lt_of_lt_of_le (show (τ : ℝ) < (e 1 : ℝ) from h') (e 1).2.2
  -- a little after `τ` the path is still off `L`
  obtain ⟨η, hη, hηL⟩ : ∃ η > 0, ∀ v : unitInterval, τ ≤ v → (v : ℝ) ≤ τ + η → g v ∉ L := by
    have hopen : IsOpen (g ⁻¹' Lᶜ) := hL.isOpen_compl.preimage g.continuous
    obtain ⟨η, hη, hb⟩ := Metric.isOpen_iff.1 hopen τ (hbefore τ le_rfl)
    refine ⟨η / 2, half_pos hη, fun v h1 h2 => hb ?_⟩
    have h1' : (τ : ℝ) ≤ v := h1
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (by linarith)]
    linarith
  set t' : ℝ := min 1 (τ + η) with ht'
  have hτt : (τ : ℝ) < t' := lt_min hτ1 (by linarith)
  have hd : 0 < hi - lo := sub_pos.2 hlh
  set a : ℝ := lo + (hi - lo) * τ with ha
  set b : ℝ := lo + (hi - lo) * t' with hb
  have hback : ∀ x ∈ Icc lo hi, ∃ v : unitInterval, c.run x = g v ∧ lo + (hi - lo) * v = x := by
    intro x hx
    have hv : (x - lo) / (hi - lo) ∈ unitInterval :=
      ⟨div_nonneg (sub_nonneg.2 hx.1) hd.le, (div_le_one hd).2 (by linarith [hx.2])⟩
    have hx' : lo + (hi - lo) * ((x - lo) / (hi - lo)) = x := by
      field_simp
      ring
    exact ⟨⟨_, hv⟩, by rw [hgv]; exact (congrArg c.run hx').symm, hx'⟩
  have hτ0 : (0 : ℝ) ≤ τ := τ.2.1
  refine ⟨a, b, le_add_of_nonneg_right (mul_nonneg hd.le hτ0), ?_, ?_, ?_, ?_⟩
  · linarith [mul_lt_mul_of_pos_left hτt hd]
  · have : (hi - lo) * t' ≤ (hi - lo) * 1 := mul_le_mul_of_nonneg_left (min_le_left _ _) hd.le
    linarith
  · rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ hxK
    have hax : lo ≤ x := le_trans (le_add_of_nonneg_right (mul_nonneg hd.le hτ0)) hx.1
    obtain ⟨v, hcv, hvx⟩ := hback x ⟨hax, hx.2⟩
    have hle : (hi - lo) * τ ≤ (hi - lo) * v := by linarith [hx.1]
    exact hafter v (show (τ : ℝ) ≤ v from le_of_mul_le_mul_left hle hd) (hcv ▸ hxK)
  · rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ hxL
    have hbhi : b ≤ hi := by
      have : (hi - lo) * t' ≤ (hi - lo) * 1 := mul_le_mul_of_nonneg_left (min_le_left _ _) hd.le
      linarith
    obtain ⟨v, hcv, hvx⟩ := hback x ⟨hx.1, hx.2.trans hbhi⟩
    have hle : (hi - lo) * v ≤ (hi - lo) * t' := by linarith [hx.2]
    have hvt : (v : ℝ) ≤ t' := le_of_mul_le_mul_left hle hd
    rcases le_total v τ with h | h
    · exact hbefore v h (hcv ▸ hxL)
    · exact hηL v h (hvt.trans (min_le_right _ _)) (hcv ▸ hxL)

/-- The measurable conull part of a set which holds almost everywhere. -/
lemma conull_part {α : Type*} [MeasurableSpace α] (μ : Measure α) (G : Set α) (h : ∀ᵐ a ∂μ, a ∈ G) :
    ∃ M : Set α, MeasurableSet M ∧ M ⊆ G ∧ μ Mᶜ = 0 := by
  refine ⟨(toMeasurable μ Gᶜ)ᶜ, (measurableSet_toMeasurable _ _).compl, ?_, ?_⟩
  · intro a ha
    by_contra hc
    exact ha (subset_toMeasurable _ _ hc)
  · rw [compl_compl, measure_toMeasurable]
    exact h

/-- One law of the pair with the two stubs retained: the ribbon event has positive probability. -/
lemma reached (p : PairParameters) (h4 : CellPositive p) (h5 : RefPaths p) (h6 : RefSupport p)
    (h7 : RecordMeasurable) (μ : Measure DirectedPair) [IsProbabilityMeasure μ] (A D : Curve) (j : ℤ)
    (hdis : Disjoint (innerFill A) (outerFill D)) (hk : ∀ᵐ x ∂μ, keepsStubs A D j x)
    (hps : pairSupport μ A D j p) : 0 < μ {x | ribbonEvent x} := by
  obtain ⟨B, C, hr, hpos⟩ := h4 μ inferInstance A D j hdis hk hps
  have hr0 := hr
  obtain ⟨hBv, hCv, hBf, hCf, hBC, hR, hBe, hBx, E, F, hE, hF, hEf, hFs, -⟩ := hr
  obtain ⟨W, hWm, hWs, hW0⟩ := hpos
  have hT : Positive μ {x | inStubRibbons B C x} := ⟨W, hWm, fun x hx => (hWs hx).1, hW0⟩
  obtain ⟨-, -, Z, hZ, hEq⟩ := hps
  have heq := hEq B C hr0 hT
  set T : Set DirectedPair := {x | inStubRibbons B C x} with hTd
  set Φ : DirectedPair → Curve × Curve × (Curve × Curve) := fun x =>
    (x.1.between B.entry B.exit, outerPart x.2 C.entry C.exit, pocketPart x.2 C.entry C.exit) with hΦ
  have hΦm : Measurable Φ := h7 _ _ _ _
  set K := innerFill A with hKd
  set L := outerFill D with hLd
  have hAc : IsClosed A.trace := (Lib.N37_3.isCompact_trace A).isClosed
  have hDc : IsClosed D.trace := (Lib.N37_3.isCompact_trace D).isClosed
  have hKc : IsClosed K := isClosed_fill _ hAc _
  have hLc : IsClosed L := isClosed_fill _ hDc _
  obtain ⟨hβf, -, hβae, -⟩ := h5 B hBv hBf.1.1
  obtain ⟨-, hγf, -, hγae⟩ := h5 C hCv hCf.1.1
  haveI := hβf
  haveI := hγf
  haveI := hZ C.entry C.exit
  set β := B.reference p.q .bare with hβ
  set γ := C.reference p.q p.word with hγ
  set ζ := Z C.entry C.exit with hζ
  -- the model of `C` misses the two fills
  have hCR : Disjoint C.outer (A.trace ∪ D.trace) := hR.mono_left subset_union_right
  have hentry : C.entry ∈ K := by
    rw [← hEf]; exact hE ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  have hexit : C.exit ∈ L := by
    rw [← hFs]; exact hF ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have hCv' := hCv
  obtain ⟨-, hio, -, -, -, hms, hmf, hmo⟩ := hCv'
  have hS : IsPreconnected C.model.openTrace :=
    isPreconnected_Ioo.image _ (Lib.N17_2Window.continuous_run _).continuousOn
  have hSR : Disjoint C.model.openTrace (A.trace ∪ D.trace) := hCR.mono_left (hmo.trans hio)
  have hcl : ∀ t ∈ Icc (0 : ℝ) 1, C.model.run t ∈ closure C.model.openTrace := by
    intro t ht
    rw [← closure_Ioo (zero_ne_one : (0 : ℝ) ≠ 1)] at ht
    exact (Lib.N17_2Window.continuous_run C.model).continuousOn.image_closure ⟨t, ht, rfl⟩
  have hSK : Disjoint C.model.openTrace K := by
    refine disjoint_fill hAc hS (hSR.mono_right subset_union_left) (hcl 1 ⟨zero_le_one, le_rfl⟩) ?_
    by_contra h
    exact Set.disjoint_left.1 hdis (show C.model.run 1 ∈ K from h) (hmf ▸ hexit : C.model.finish ∈ L)
  have hSL : Disjoint C.model.openTrace L := by
    refine disjoint_fill hDc hS (hSR.mono_right subset_union_right) (hcl 0 ⟨le_rfl, zero_le_one⟩) ?_
    by_contra h
    exact Set.disjoint_left.1 hdis (hms ▸ hentry : C.model.start ∈ K) (show C.model.run 0 ∈ L from h)
  obtain ⟨δ, hδ, horder⟩ := order_of_near C K L hKc hLc hdis hCv hentry hexit hSK hSL
  -- the cell in the three coordinates
  set Qπ : Set (Curve × Curve) := {z | z.1.trace ⊆ K ∧ z.2.trace ⊆ L} with hQ
  have hQm : MeasurableSet Qπ :=
    ((meas_in hKc).preimage measurable_fst).inter ((meas_in hLc).preimage measurable_snd)
  have hνQ : (μ.restrict T).map Φ (univ ×ˢ (univ ×ˢ Qπ)) ≠ 0 := by
    rw [Measure.map_apply hΦm (MeasurableSet.univ.prod (MeasurableSet.univ.prod hQm))]
    have hsub : W ⊆ Φ ⁻¹' (univ ×ˢ (univ ×ˢ Qπ)) := fun x hx =>
      ⟨mem_univ _, mem_univ _, (hWs hx).2⟩
    have hWT : W ⊆ T := fun x hx => (hWs hx).1
    have : (μ.restrict T) W = μ W := by
      rw [Measure.restrict_apply hWm, inter_eq_left.2 hWT]
    exact (lt_of_lt_of_le (this ▸ hW0) (measure_mono hsub)).ne'
  have hπQ : (β.prod (γ.prod ζ)) (univ ×ˢ (univ ×ˢ Qπ)) ≠ 0 := fun h => hνQ (heq.1 h)
  rw [Measure.prod_prod, Measure.prod_prod] at hπQ
  have hβ0 : β univ ≠ 0 := left_ne_zero_of_mul hπQ
  have hζ0 : ζ Qπ ≠ 0 := right_ne_zero_of_mul (right_ne_zero_of_mul hπQ)
  -- the two chords
  obtain ⟨M, hMm, hMs, hM0⟩ := conull_part β {m | B.confined m ∧ m.openTrace ⊆ B.outer} hβae
  have hβM : β M ≠ 0 := by
    have := measure_inter_conull (μ := β) (s := univ) hM0
    rw [univ_inter] at this
    rw [this]; exact hβ0
  obtain ⟨N1, hN1m, hN1s, hN10⟩ := conull_part γ {m | C.confined m} hγae
  obtain ⟨N0, hN0m, hN0s, hN00⟩ := h6 C _ hCv hCf δ hδ
  have hγN : γ (N0 ∩ N1) ≠ 0 := by
    rw [measure_inter_conull hN10]; exact hN00.ne'
  have hπG : (β.prod (γ.prod ζ)) (M ×ˢ ((N0 ∩ N1) ×ˢ Qπ)) ≠ 0 := by
    rw [Measure.prod_prod, Measure.prod_prod]
    exact mul_ne_zero hβM (mul_ne_zero hγN hζ0)
  have hνG : (μ.restrict T).map Φ (M ×ˢ ((N0 ∩ N1) ×ˢ Qπ)) ≠ 0 := fun h => hπG (heq.2 h)
  have hGm : MeasurableSet (M ×ˢ ((N0 ∩ N1) ×ˢ Qπ)) := hMm.prod ((hN0m.inter hN1m).prod hQm)
  rw [Measure.map_apply hΦm hGm, Measure.restrict_apply (hΦm hGm)] at hνG
  set S := Φ ⁻¹' (M ×ˢ ((N0 ∩ N1) ×ˢ Qπ)) ∩ T with hSd
  have hkeep0 : μ {x | keepsStubs A D j x}ᶜ = 0 := hk
  rw [← measure_inter_conull hkeep0] at hνG
  refine lt_of_lt_of_le (pos_iff_ne_zero.2 hνG) (measure_mono ?_)
  rintro x ⟨⟨hx, -⟩, hkx⟩
  obtain ⟨hxM, ⟨hxN0, hxN1⟩, hxQ⟩ := hx
  obtain ⟨hmc, hmO⟩ := hMs hxM
  have hnc := hN1s hxN1
  have hnd : C.model.fd (outerPart x.2 C.entry C.exit) < δ := hN0s hxN0
  obtain ⟨hns, hnf, hno⟩ := hnc
  change (x.2.part 0 (lastTime x.2 C.entry)).trace ⊆ K ∧ (x.2.part (x.2.firstTime {C.exit}) 1).trace ⊆ L at hxQ
  set lo := lastTime x.2 C.entry with hlod
  set hi := x.2.firstTime {C.exit} with hhid
  have hlo : lo ∈ unitInterval :=
    ⟨Real.sSup_nonneg fun t ht => ht.1.1, Real.sSup_le (fun t ht => ht.1.2) zero_le_one⟩
  have hhi : hi ∈ unitInterval := by
    have hmem : ∀ t ∈ insert (1 : ℝ) {s ∈ unitInterval | x.2.run s ∈ ({C.exit} : Set Sph)},
        t ∈ unitInterval := by
      rintro t (rfl | ht)
      exacts [⟨zero_le_one, le_rfl⟩, ht.1]
    exact ⟨le_csInf (insert_nonempty _ _) fun t ht => (hmem t ht).1,
      csInf_le ⟨0, fun t ht => (hmem t ht).1⟩ (mem_insert _ _)⟩
  have hout : outerPart x.2 C.entry C.exit = x.2.part lo hi := rfl
  have hrunhi : x.2.run hi = C.exit := by
    rw [← finish_part' x.2 lo hi, ← hout]; exact hnf
  have hlohi : lo < hi := by
    by_contra h
    have : x.2.run hi ∈ (x.2.part 0 lo).trace := by
      rw [Lib.N15_1.trace_part x.2 le_rfl hlo.1 hlo.2]
      exact ⟨hi, ⟨hhi.1, not_lt.1 h⟩, rfl⟩
    have hK' : C.exit ∈ K := hrunhi ▸ hxQ.1 this
    exact Set.disjoint_left.1 hdis hK' hexit
  obtain ⟨a, b, hla, hab, hbh, haK, hbL⟩ := horder x.2 lo hi hlohi (hout ▸ hnf) (hout ▸ hnd)
  have hCend : C.endFlanks ⊆ A.trace ∪ D.trace := hCf.2.1.2.1
  have hopen : (outerPart x.2 C.entry C.exit).openTrace ⊆ C.outer ∪ A.trace ∪ D.trace := by
    refine hno.trans (union_subset ?_ ?_)
    · exact hio.trans (subset_union_left.trans subset_union_left)
    · rw [union_assoc]; exact hCend.trans subset_union_right
  -- the two paths lift; the middle of the first one is in one disk, the second one is between two ordered lifts
  have hol := hkx.2.2.2.2.2.2.2
  obtain ⟨-, -, -, -, -, ha0, ha1⟩ := lift_run hol.1
  have h0A : pt 0 ∈ A.trace := by
    obtain ⟨τ, -, e⟩ := hkx.1
    refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    show A.start = pt 0
    rw [← e, start_part']
    exact ha0
  have h1D : pole ∈ D.trace := by
    obtain ⟨τ, -, e⟩ := hkx.2.1
    refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
    have h1 : D.rev.start = D.run 1 := start_part' _ _ _
    have h2 : x.1.rev.start = x.1.run 1 := start_part' _ _ _
    rw [← h1, ← e, start_part']
    exact h2.trans ha1
  obtain ⟨ht1, he1, htrA⟩ := stub_first hkx.1 hkx.2.2.1
  obtain ⟨ht2, he2, htrD⟩ := stub_last hkx.2.1 hkx.2.2.2.1
  set t1 := x.1.firstTime {A.finish} with ht1d
  set t2 := x.1.firstTime {D.start} with ht2d
  have hAK : A.trace ⊆ K := fun q hq => not_mem_fill_of_mem hq
  have hDL : D.trace ⊆ L := fun q hq => not_mem_fill_of_mem hq
  have ht12 : t1 < t2 := by
    by_contra h
    have : x.1.run t2 ∈ A.trace := htrA ▸ ⟨t2, ⟨ht2.1, not_lt.1 h⟩, rfl⟩
    rw [he2] at this
    exact Set.disjoint_left.1 hdis (hAK this) (hDL ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩)
  have hsub : Icc t1 t2 ⊆ unitInterval := Icc_subset_Icc ht1.1 ht2.2
  have hbet : x.1.between B.entry B.exit = x.1.part t1 t2 := by
    rw [Curve.between, hBe, hBx]
  have hu1 : ∀ t ∈ unitInterval, x.1.run t = A.finish → t = t1 := fun t ht h =>
    (firstTime_of_visits hkx.2.2.1 ht h).symm
  have hu2 : ∀ t ∈ unitInterval, x.1.run t = D.start → t = t2 := fun t ht h =>
    (firstTime_of_visits hkx.2.2.2.1 ht h).symm
  have hmid : ∀ t ∈ Ioo t1 t2, x.1.run t ∈ B.outer := by
    intro t ht
    have htI : t ∈ unitInterval := hsub (Ioo_subset_Icc_self ht)
    have : x.1.run t ∈ (x.1.part t1 t2).trace := by
      rw [Lib.N15_1.trace_part x.1 ht1.1 ht12.le ht2.2]
      exact ⟨t, Ioo_subset_Icc_self ht, rfl⟩
    obtain ⟨v, hv, hve⟩ := this
    by_cases hv0 : v = 0
    · have h : (x.1.part t1 t2).run v = x.1.run t1 := by rw [hv0]; exact start_part' _ _ _
      exact absurd (hu1 t htI (hve.symm.trans (h.trans he1))) ht.1.ne'
    by_cases hv1 : v = 1
    · have h : (x.1.part t1 t2).run v = x.1.run t2 := by rw [hv1]; exact finish_part' _ _ _
      exact absurd (hu2 t htI (hve.symm.trans (h.trans he2))) ht.2.ne
    rw [← hve]
    refine hmO ?_
    show (x.1.part t1 t2).run v ∈ (x.1.between B.entry B.exit).openTrace
    rw [hbet]
    exact ⟨v, ⟨lt_of_le_of_ne hv.1 (Ne.symm hv0), lt_of_le_of_ne hv.2 hv1⟩, rfl⟩
  have hBR : Disjoint B.outer (A.trace ∪ D.trace) := hR.mono_left subset_union_left
  have hinj : InjOn x.1.run (Ioo t1 t2) :=
    inj_window hol.1 hBv.1.1.1 (fun h => Set.disjoint_left.1 hBR h (Or.inl h0A))
      (fun h => Set.disjoint_left.1 hBR h (Or.inr h1D)) ht1.1 ht2.2 hmid
  have hinj' : InjOn x.1.run (Icc t1 t2) := by
    intro s hs t ht h
    by_cases hs1 : s = t1
    · rw [hs1] at h ⊢
      exact (hu1 t (hsub ht) (h.symm.trans he1)).symm
    by_cases ht1' : t = t1
    · rw [ht1'] at h ⊢
      exact hu1 s (hsub hs) (h.trans he1)
    by_cases hs2 : s = t2
    · rw [hs2] at h ⊢
      exact (hu2 t (hsub ht) (h.symm.trans he2)).symm
    by_cases ht2' : t = t2
    · rw [ht2'] at h ⊢
      exact hu2 s (hsub hs) (h.trans he2)
    exact hinj ⟨lt_of_le_of_ne hs.1 (Ne.symm hs1), lt_of_le_of_ne hs.2 hs2⟩
      ⟨lt_of_le_of_ne ht.1 (Ne.symm ht1'), lt_of_le_of_ne ht.2 ht2'⟩ h
  have hmS : (x.1.between B.entry B.exit).Simple := hbet ▸ simple_part_inj ht12 hinj'
  -- the second path off the two fills is off the trace of the first one
  have hnS : ∀ s ∈ Icc lo hi, ∀ t ∈ Icc lo hi, x.2.run s = x.2.run t → x.2.run s ∉ K → x.2.run s ∉ L → s = t := by
    intro s hs t ht he hsK hsL
    have hI : ∀ r ∈ Icc lo hi, r ∈ unitInterval := fun r hr => ⟨hlo.1.trans hr.1, hr.2.trans hhi.2⟩
    have hrunlo : x.2.run lo = C.entry := by
      rw [← start_part' x.2 lo hi, ← hout]; exact hns
    have hslo : s ≠ lo := fun h => hsK (by rw [h, hrunlo]; exact hentry)
    have hshi : s ≠ hi := fun h => hsL (by rw [h, hrunhi]; exact hexit)
    have hsC : x.2.run s ∈ C.outer := by
      have : x.2.run s ∈ (x.2.part lo hi).trace := by
        rw [Lib.N15_1.trace_part x.2 hlo.1 hlohi.le hhi.2]
        exact ⟨s, hs, rfl⟩
      obtain ⟨v, hv, hve⟩ := this
      by_cases hv0 : v = 0
      · have h : (x.2.part lo hi).run v = x.2.run lo := by rw [hv0]; exact start_part' _ _ _
        exact absurd (hve.symm.trans (h.trans hrunlo) ▸ hentry) hsK
      by_cases hv1 : v = 1
      · have h : (x.2.part lo hi).run v = x.2.run hi := by rw [hv1]; exact finish_part' _ _ _
        exact absurd (hve.symm.trans (h.trans hrunhi) ▸ hexit) hsL
      have hm : x.2.run s ∈ (outerPart x.2 C.entry C.exit).openTrace := by
        rw [hout, ← hve]
        exact ⟨v, ⟨lt_of_le_of_ne hv.1 (Ne.symm hv0), lt_of_le_of_ne hv.2 hv1⟩, rfl⟩
      rcases hopen hm with (h | h) | h
      exacts [h, absurd (hAK h) hsK, absurd (hDL h) hsL]
    refine inj_gap hol (hI s hs) (hI t ht) he ?_
    rintro ⟨u, hu, hue⟩
    rcases le_or_gt u t1 with h1 | h1
    · have : x.1.run u ∈ A.trace := htrA ▸ ⟨u, ⟨hu.1, h1⟩, rfl⟩
      exact Set.disjoint_left.1 hCR hsC (Or.inl (hue ▸ this))
    rcases le_or_gt t2 u with h2 | h2
    · have : x.1.run u ∈ D.trace := htrD ⟨u, ⟨h2, hu.2⟩, rfl⟩
      exact Set.disjoint_left.1 hCR hsC (Or.inr (hue ▸ this))
    exact Set.disjoint_left.1 hBC (hue ▸ hmid u ⟨h1, h2⟩) hsC
  refine ⟨A, D, B, C, hdis, ⟨hkx.1, hkx.2.1, hkx.2.2.1, hkx.2.2.2.1⟩, ⟨hBe, hBx⟩, ⟨hBC, hR⟩, ⟨hmS, hmO⟩,
    ⟨hnS, hopen, hns, hnf⟩, hxQ, a, b, hla, hab, hbh, haK, hbL⟩

/-- **`ribbon_supply` from the parts.** The words of `ribbon_supply` are those of the theorem; `hp`, `hP`, `hu` are for
the suppliers of the parts. -/
theorem ribbon_supply_of_parts (p : PairParameters) (P : Measure DirectedPair) (hp : p.good)
    (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u)
    (h1 : RetainedMeasurable P u) (h2 : StubsAE P u) (h3 : PairSupportAE p P u) (h4 : CellPositive p)
    (h5 : RefPaths p) (h6 : RefSupport p) (h7 : RecordMeasurable) :
    RibbonSupply p P u := by
  haveI : IsProbabilityMeasure P := hP.1
  obtain ⟨N0, hst⟩ := h2
  refine ⟨N0, fun s t hs ht B hB hpos => ?_⟩
  set σ : ℝ := u + (s : ℝ) with hσ
  set θ : ℝ := u + (t : ℝ) with hθ
  set R := P.restrict {x : DirectedPair | singleEnds x.1 σ θ} with hRd
  set W : DirectedPair → Curve × Curve × ℤ := fun x => retainedPair x.1 σ θ with hWd
  have hWR : AEMeasurable W R := (h1 s t).2
  obtain ⟨W', hW'm, hWW⟩ : ∃ W' : DirectedPair → Curve × Curve × ℤ, Measurable W' ∧ W =ᵐ[R] W' :=
    ⟨hWR.mk W, hWR.measurable_mk, hWR.ae_eq_mk⟩
  haveI : Nonempty DirectedPair := ⟨(Classical.choice inferInstance, Classical.choice inferInstance)⟩
  obtain ⟨K, hKdef⟩ : ∃ K : Kernel (Curve × Curve × ℤ) DirectedPair, K = condDistrib id W' R := ⟨_, rfl⟩
  haveI : IsMarkovKernel K := by
    rw [hKdef]
    infer_instance
  have hmap : R.map W = R.map W' := Measure.map_congr hWW
  have hpairs : (R.map fun x => (W x, x)) = R.map fun x => (W' x, x) := by
    refine Measure.map_congr ?_
    filter_upwards [hWW] with x hx
    rw [hx]
  have hK : (R.map W) ⊗ₘ K = R.map fun x => (W x, x) := by
    rw [hmap, hpairs, hKdef]
    exact compProd_map_condDistrib (μ := R) (X := W') (Y := id) hW'm.aemeasurable aemeasurable_id
  have hS := h3 s t K inferInstance hK
  have hQ := hst s t hs ht
  -- what holds almost surely holds under the conditional laws, with the value of the retained data
  have hfib : ∀ᵐ w ∂ R.map W, ∀ᵐ x ∂K w, W x = w ∧
      (keepsStubs w.1 (stubD w) w.2.2 x ∧ Disjoint (innerFill w.1) (outerFill (stubD w))) := by
    have h' : ∀ᵐ x ∂ R, W' x = W x ∧ (keepsStubs (W x).1 (stubD (W x)) (W x).2.2 x ∧
        Disjoint (innerFill (W x).1) (outerFill (stubD (W x)))) := by
      filter_upwards [hWW, hQ] with x a b
      exact ⟨a.symm, b⟩
    obtain ⟨M, hMm, hMs, hM0⟩ := conull_part R _ h'
    set G : Set ((Curve × Curve × ℤ) × DirectedPair) := {z | W' z.2 = z.1 ∧ z.2 ∈ M} with hG
    have hGm : MeasurableSet G :=
      (measurableSet_eq_fun (hW'm.comp measurable_snd) measurable_fst).inter (measurable_snd hMm)
    have hae : ∀ᵐ z ∂(R.map W) ⊗ₘ K, z ∈ G := by
      rw [hK, hpairs]
      refine (ae_map_iff (hW'm.prodMk measurable_id).aemeasurable hGm).2 ?_
      have : ∀ᵐ x ∂ R, x ∈ M := hM0
      filter_upwards [this] with x hx
      exact ⟨rfl, hx⟩
    filter_upwards [Measure.ae_ae_of_ae_compProd hae] with w hw
    filter_upwards [hw] with x hx
    obtain ⟨e1, e2⟩ := hMs hx.2
    have e : W x = w := e1.symm.trans hx.1
    exact ⟨e, e ▸ e2⟩
  -- the event has positive probability under almost every conditional law
  have hgood : ∀ᵐ w ∂ R.map W, 0 < K w {x | W x = w ∧ ribbonEvent x} := by
    filter_upwards [hfib, hS] with w h1' h2'
    have hdis : Disjoint (innerFill w.1) (outerFill (stubD w)) := h1'.exists.choose_spec.2.2
    have hr := reached p h4 h5 h6 h7 (K w) w.1 (stubD w) w.2.2 hdis (h1'.mono fun x hx => hx.2.1) (h2' hdis)
    have h0 : K w {x | W x = w}ᶜ = 0 := h1'.mono fun x hx => hx.1
    rw [← measure_inter_conull h0, inter_comm] at hr
    exact hr
  -- back to the pair law
  rw [pos_iff_ne_zero]
  intro h0
  set V := toMeasurable R (W ⁻¹' B ∩ {x | ribbonEvent x}) with hV
  have hVm : MeasurableSet V := measurableSet_toMeasurable _ _
  have hV0 : R V = 0 := by rw [hV, measure_toMeasurable]; exact h0
  have hzero : ((R.map W) ⊗ₘ K) (B ×ˢ V) = 0 := by
    rw [hK, Measure.map_apply_of_aemeasurable (show AEMeasurable (fun x => (W x, x)) R from hWR.prodMk aemeasurable_id) (hB.prod hVm)]
    exact measure_mono_null (fun x hx => hx.2) hV0
  rw [Measure.compProd_apply_prod hB hVm,
    lintegral_eq_zero_iff (Kernel.measurable_coe K hVm)] at hzero
  have : ∀ᵐ w ∂(R.map W).restrict B, False := by
    filter_upwards [hzero, ae_restrict_of_ae hgood, ae_restrict_mem hB] with w hw hg hwB
    have hle : K w {x | W x = w ∧ ribbonEvent x} ≤ K w V := by
      refine measure_mono fun x hx => subset_toMeasurable _ _ ⟨?_, hx.2⟩
      show W x ∈ B
      rw [hx.1]; exact hwB
    exact (hg.trans_le hle).ne' hw
  have hBz : (R.map W) B = 0 := by
    rw [eventually_false_iff_eq_bot, ae_eq_bot, Measure.restrict_eq_zero] at this
    exact this
  exact hpos.ne' hBz


end IGBlueprint.E3

end
end
