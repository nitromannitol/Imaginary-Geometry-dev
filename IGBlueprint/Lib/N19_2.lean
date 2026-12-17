import IGBlueprint.Lib.N19_2Ker
import IGBlueprint.Lib.N3_2
import IGBlueprint.Lib.N6_3Zip
import IGBlueprint.Lib.N6_3Init
import IGBlueprint.Lib.N1_1LiftMeas
import IGBlueprint.Lib.N4_3Rep
import IGBlueprint.Lib.N4_3Start

/-!
# Node 19.2: filling of the closed Jordan domain

The refinement of 17.2 with the cuts of 19.1 (IG.tex 8335-8344). Fix `ε > 0`. For every
filling word `v` and every strip chart `g` onto a region `W ⊆ half`, almost every curve of
`chordIn g K v` either moves `m` times by `ε/64` or has an `ε`-dense trace over `closure W`
(`Good`). This holds for `m = 0`, and `step` passes from `m` to `m + 1`:

* a region of diameter below `ε` is covered by any curve in it;
* otherwise a far real cut point off the marks (`exists_far_real`) is cut by 19.1, given here as
  the hypothesis `SplitHyp` over an abstract space of cuts. At almost every cut `y`, the
  conditional law charges only curves whose cut has the chambers of `y` (`ae_coord`,
  `eq_of_code`); the pieces in those chambers satisfy the induction hypothesis in the composite
  charts, and the deterministic step `step_det` concludes.

A continuous curve moves by `ε/64` only finitely often, so the trace is `ε`-dense for every
`ε`: it is all of `closure half` (`ae_trace_eq_root`), and its image is `closure U`
(`fill_closure`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N19_2

open IGBlueprint IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.N17_2Chart

/-- The cuts of 19.1 over an abstract space of cuts, with what the refinement uses. -/
def SplitHyp (K : ℝ) {Λ : Type} [MeasurableSpace Λ] (arcOf : Λ → Curve) (ordOf : Λ → Layout)
    (Filling : Word → Prop) : Prop :=
  ∀ v, Filling v → ∀ (s : Side) (x : ℝ), x ∈ s.ray → x ∉ v.marks →
    ∃ A : Curve → Λ, AEMeasurable A (chordal K v) ∧
      (∀ᵐ c ∂chordal K v, Facts (arcOf (A c)) (ordOf (A c)) x c) ∧
      Conditional (chordal K v) A id (fun a P => ∀ i ∈ (ordOf a).used,
        ∃ v', Filling v' ∧
          HasLawOn P ((ordOf a).disk i).piece (chordIn ((ordOf a).disk i).chart K v'))

/-- Movement `m` times by `ε/64`, or `ε`-density over `closure W`. -/
def Good (ε : ℝ) (m : ℕ) (W : Region) (e : Curve) : Prop :=
  N17_2Moves.Moves e (ε / 64) m ∨ Cov e.trace (closure W) ε

theorem measurableSet_good (ε : ℝ) (m : ℕ) (W : Region) :
    MeasurableSet {e : Curve | Good ε m W e} :=
  ((N17_2Moves.isClosed_moves _ _).union (isClosed_cov _ _)).measurableSet

/-- A property of almost every curve of almost every kernel holds almost surely. -/
theorem ae_of_kernel {Λ : Type} [MeasurableSpace Λ] {P : Measure Curve} {F : Curve → Λ}
    {K : Λ → Measure Curve} (hF : Measurable F) (hK : Measurable K) (h : Given P F id K)
    {p : Curve → Prop} (hp : MeasurableSet {c | p c}) (H : ∀ᵐ x ∂P.map F, ∀ᵐ c ∂K x, p c) :
    ∀ᵐ c ∂P, p c := by
  rw [ae_iff]
  have hS : MeasurableSet {c | ¬p c} := hp.compl
  have e := h.2.2.2.2 univ {c | ¬p c} MeasurableSet.univ hS
  have hs : {ω | F ω ∈ univ ∧ id ω ∈ {c | ¬p c}} = {c | ¬p c} := by
    ext ω
    simp
  have hKS : Measurable fun x => K x {c | ¬p c} := (Measure.measurable_coe hS).comp hK
  rw [hs, preimage_univ, Measure.restrict_univ, ← lintegral_map hKS hF] at e
  rw [e]
  refine lintegral_eq_zero_of_ae_eq_zero ?_
  filter_upwards [H] with x hx
  exact ae_iff.1 hx

theorem measurable_active (i : ℕ) : Measurable fun L : Layout => L.active i :=
  (measurable_pi_apply i).comp (measurable_fst.comp (comap_measurable _))

theorem measurable_disk (i : ℕ) : Measurable fun L : Layout => L.disk i :=
  (measurable_pi_apply i).comp (measurable_fst.comp (measurable_snd.comp (comap_measurable _)))

theorem bool_inj {b b' : Bool} (h : (if b then (1 : ℝ) else 0) = if b' then 1 else 0) :
    b = b' := by
  cases b <;> cases b' <;> simp_all

theorem marks_finite (v : Word) : v.marks.Finite := by
  unfold Word.marks InteractingSLE.forceJumpSet
  exact ((finite_range _).union (finite_range _)).insert 0

theorem exists_side {x : ℝ} (hx : x ≠ 0) : ∃ s : Side, x ∈ s.ray := by
  rcases lt_or_gt_of_ne hx with h | h
  · refine ⟨.left, ?_⟩
    show (0 : ℝ) < Side.left.sign * x
    simp only [Side.sign]
    linarith
  · refine ⟨.right, ?_⟩
    show (0 : ℝ) < Side.right.sign * x
    simp only [Side.sign]
    linarith

theorem trace_map_eq {f : SphereMap} {c : Curve} (hc : c.trace ⊆ closure half)
    (hf : ContinuousOn f (closure half)) : (c.map f).trace = f '' c.trace := by
  rw [map_eq isClosed_closure.isCompact hc hf, trace_ofRaw, trace_eq_range]
  ext p
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨c.rep u, ⟨u, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
    exact ⟨u, rfl⟩

theorem measurableSet_finish_pole : MeasurableSet {c : Curve | c.finish = pole} :=
  haveI := PathMeasurable.sph_borel
  N1_1.measurable_run 1 (isClosed_singleton (x := pole)).measurableSet

theorem finish_of_life {a : Stage} (hg : a.generated) (hl : a.life = ⊤) :
    (Curve.ofRaw (PathMeasurable.raw a)).finish = pole := by
  have hgood := PathMeasurable.good_of_generated hg
  rw [N4_3Rep.finish_ofRaw, PathMeasurable.raw_apply, if_pos hgood]
  simp [Stage.fromTime, Stage.endPoint, hl]

/-- A chord of a legal word ends at `pole`. -/
theorem ae_finish_legal {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.legal) :
    ∀ᵐ c ∂chordal k w, c.finish = pole := by
  obtain ⟨e, X, hR, hXa, hlaw₀⟩ := Classical.epsilon_spec (StageLaw.exists_isStageLaw hk hw.1)
  have hch := N6_3.chordal_eq_raw hk hw.1 hR
  have hlife := N6_3.life_eq_top_of_legal hw hR
  obtain ⟨hXm, -, hae⟩ := hR
  have hmeas : Measurable fun ω => Curve.ofRaw (PathMeasurable.raw (X ω)) :=
    PathMeasurable.measurable_path'.comp hXm
  rw [hch]
  refine (ae_map_iff hmeas.aemeasurable measurableSet_finish_pole).2 ?_
  filter_upwards [hlife, hae] with ω hl hfg
  exact finish_of_life hfg.2 hl

/-! ### The step -/

section Step

variable {K : ℝ} {Λ : Type} [MeasurableSpace Λ] {arcOf : Λ → Curve} {ordOf : Λ → Layout}
  {Filling : Word → Prop}

/-- **The induction step.** -/
theorem step (hK : 0 < K) (hord : Measurable ordOf) (hFL : ∀ v, Filling v → v.legal)
    (hsplit : SplitHyp K arcOf ordOf Filling) {ε : ℝ} (hε : 0 < ε) (m : ℕ)
    (ih : ∀ v, Filling v → ∀ (g : SphereMap) (W : Region) (a b : Sph), StripChart g W a b →
      W ⊆ half → ∀ᵐ e ∂chordIn g K v, Good ε m W e) :
    ∀ v, Filling v → ∀ (g : SphereMap) (W : Region) (a b : Sph), StripChart g W a b →
      W ⊆ half → ∀ᵐ e ∂chordIn g K v, Good ε (m + 1) W e := by
  intro v hv g W a b hg hW
  have hl := hFL v hv
  haveI : IsProbabilityMeasure (chordal K v) := StageLaw.isProbabilityMeasure_chordal hK hl.1
  have htr : ∀ᵐ c ∂chordal K v, c.trace ⊆ closure half := N3_2.ae_trace hK hl.1
  have hst : ∀ᵐ c ∂chordal K v, c.start = realPt 0 :=
    N4_3Start.ae_start hK hl.1 (PathMeasurable.aemeasurable_path hK hl.1)
  have hfin : ∀ᵐ c ∂chordal K v, c.finish = pole := ae_finish_legal hK hl
  have hK2 : IsCompact (closure half) := isClosed_closure.isCompact
  have hgc : ContinuousOn g (closure half) := hg.1.1.2
  have hgm : Measurable (N17_2Layout.mapK g) := N17_2Layout.measurable_mapK hgc
  show ∀ᵐ e ∂inChart g (chordal K v), Good ε (m + 1) W e
  rw [N17_2Layout.inChart_eq htr, ae_map_iff hgm.aemeasurable (measurableSet_good _ _ _)]
  have hmapsW : MapsTo g (closure half) (closure W) := fun z hz =>
    image_closure_subset hg ⟨z, hz, rfl⟩
  by_cases hsmall : sDiam (closure W) < ε
  · filter_upwards [htr] with c hc
    right
    rw [N17_2Layout.mapK_of hc]
    intro z hz η hη
    have hsub : (c.map g).trace ⊆ closure W :=
      N17_2Comp.trace_map_subset hK2 hc hgc hmapsW isClosed_closure
    have hne : (c.map g).trace.Nonempty := by
      rw [map_eq hK2 hc hgc, trace_ofRaw]
      exact range_nonempty _
    obtain ⟨p, hp⟩ := hne
    refine ⟨p, hp, ?_⟩
    have := N17_2Far.sdist_le_sDiam hz (hsub hp)
    linarith
  push Not at hsmall
  obtain ⟨x, hx0, hxM, hfa, hfb⟩ := exists_far_real hg hW (r := ε / 32) (r' := ε / 64) (by positivity) (by linarith)
    (by linarith) hsmall (marks_finite v)
  obtain ⟨s, hxs⟩ := exists_side hx0
  obtain ⟨A, hA, hF, hC⟩ := hsplit v hv s x hxs hxM
  obtain ⟨κ, hκm, hG, hR⟩ := N17_2Mix.conditional_of_ae hC hA.measurable_mk hA.ae_eq_mk
  set A' := hA.mk A with hA'
  have hA'm : Measurable A' := hA.measurable_mk
  have hF' : ∀ᵐ c ∂chordal K v, Facts (arcOf (A' c)) (ordOf (A' c)) x c ∧
      c.trace ⊆ closure half ∧ c.start = realPt 0 ∧ c.finish = pole := by
    filter_upwards [hF, hA.ae_eq_mk, htr, hst, hfin] with c h e h1 h2 h3
    rw [show A' c = A c from e.symm]
    exact ⟨h, h1, h2, h3⟩
  refine ae_of_kernel hA'm hκm hG (hgm (measurableSet_good ε (m + 1) W)) ?_
  have hact := ae_coord hA'm hκm hG (fun y (i : ℕ) => if (ordOf y).active i then (1 : ℝ) else 0)
    fun i => (measurable_from_top (f := fun b : Bool => if b then (1 : ℝ) else 0)).comp
      ((measurable_active i).comp hord)
  have hcode := ae_coord hA'm hκm hG (fun y (p : ℕ × (ℕ × ℕ)) => code ((ordOf y).disk p.1) p.2)
    fun p => (measurable_code p.2).comp ((measurable_disk p.1).comp hord)
  filter_upwards [N17_2Layout.ae_kernel hA'm hκm hG hF', hact, hcode, hR, hG.2.2.2.1]
    with y hfy hay hcy hRy hpy
  haveI := hpy
  have hall : ∀ᵐ c ∂κ y, (Facts (arcOf (A' c)) (ordOf (A' c)) x c ∧
      c.trace ⊆ closure half ∧ c.start = realPt 0 ∧ c.finish = pole) ∧
      (∀ i, (ordOf (A' c)).active i = (ordOf y).active i) ∧
      ∀ i, i ∈ (ordOf (A' c)).used → (ordOf (A' c)).disk i = (ordOf y).disk i := by
    filter_upwards [hfy, hay, hcy] with c h1 h2 h3
    refine ⟨h1, fun i => bool_inj (h2 i), fun i hi => ?_⟩
    have hval := (h1.1.2.2.1.1 i hi).1
    have hS : StripChart ((ordOf (A' c)).disk i).chart ((ordOf (A' c)).disk i).U
        ((ordOf (A' c)).disk i).enter ((ordOf (A' c)).disk i).leave := Classical.epsilon_spec hval
    exact eq_of_code hS.1.1.1.2.1.1 fun jk => h3 (i, jk)
  -- the chambers of `y` are marked chambers inside `half`
  have hchamber : ∀ i ∈ (ordOf y).used, ((ordOf y).disk i).marked ∧ ((ordOf y).disk i).U ⊆ half := by
    intro i hi
    obtain ⟨c, h1, h2, h3⟩ := hall.exists
    have hi' : i ∈ (ordOf (A' c)).used := by
      show (ordOf (A' c)).active i = true
      rw [h2 i]
      exact hi
    rw [← h3 i hi']
    exact h1.1.2.2.1.1 i hi'
  -- the induction hypothesis for the pieces in the chambers of `y`
  have hpieces : ∀ i ∈ (ordOf y).used, ∀ᵐ c ∂κ y,
      Good ε m (g '' ((ordOf y).disk i).U) ((((ordOf y).disk i).piece c).map g) := by
    intro i hi
    set C := (ordOf y).disk i with hCdef
    obtain ⟨hCm, hCh⟩ := hchamber i hi
    obtain ⟨v', hv', hlaw⟩ := hRy i hi
    have hl' := hFL v' hv'
    have hCc : StripChart C.chart C.U C.enter C.leave := Classical.epsilon_spec hCm
    have hWp : pole ∉ W := fun h => N17_2Comp.pole_not_mem_half (hW h)
    have hcomp := N17_2Comp.stripChart_comp hWp hg hCc hCh
    have hsubW : g '' C.U ⊆ half :=
      ((image_mono hCh).trans hg.1.1.1.2.2.1.mapsTo.image_subset).trans hW
    have hih := ih v' hv' _ _ _ _ hcomp hsubW
    have htr' : ∀ᵐ c ∂chordal K v', c.trace ⊆ closure half := N3_2.ae_trace hK hl'.1
    have e1 : chordIn (g ∘ C.chart) K v' = inChart g (chordIn C.chart K v') :=
      (N17_2Comp.inChart_inChart htr' hgc hCc.1.1.2 (N17_2Comp.chart_mapsTo hCc hCh)).symm
    rw [e1, ← hlaw.2] at hih
    have htrC : ∀ᵐ d ∂(κ y).map C.piece, d.trace ⊆ closure half := by
      rw [hlaw.2]
      exact N17_2Cut.ae_trace_inChart hCm hCh htr'
    have hmg : AEMeasurable (fun d : Curve => d.map g) ((κ y).map C.piece) :=
      aemeasurable_map hK2 hgc htrC
    exact ae_of_ae_map hlaw.1 (ae_of_ae_map hmg hih)
  have hpieces' : ∀ᵐ c ∂κ y, ∀ i, i ∈ (ordOf y).used →
      Good ε m (g '' ((ordOf y).disk i).U) ((((ordOf y).disk i).piece c).map g) := by
    rw [ae_all_iff]
    intro i
    by_cases hi : i ∈ (ordOf y).used
    · exact (hpieces i hi).mono fun c h _ => h
    · exact Eventually.of_forall fun c h => absurd h hi
  filter_upwards [hall, hpieces'] with c ⟨⟨hfc, htc, h0c, h1c⟩, hac, hdc⟩ hpc
  show Good ε (m + 1) W (N17_2Layout.mapK g c)
  rw [N17_2Layout.mapK_of htc]
  refine step_det hg hfc htc h0c h1c hfa hfb fun i hi => ?_
  have hi' : i ∈ (ordOf y).used := by
    show (ordOf y).active i = true
    rw [← hac i]
    exact hi
  rw [hdc i hi]
  exact hpc i hi'

end Step

/-! ### The conclusion -/

theorem moves_zero_curve (e : Curve) (δ : ℝ) : N17_2Moves.Moves e δ 0 :=
  N17_2Moves.moves_zero _ δ

/-- **Filling of the closed Jordan domain**, from the cuts of 19.1. -/
theorem fill_closure {K : ℝ} (hK : 0 < K) {Λ : Type} [MeasurableSpace Λ] {arcOf : Λ → Curve}
    {ordOf : Λ → Layout} (hord : Measurable ordOf) {Filling : Word → Prop}
    (hFL : ∀ v, Filling v → v.legal) (hsplit : SplitHyp K arcOf ordOf Filling) {w : Word}
    (hw : Filling w) {U : Region} {x y : Sph} {f : SphereMap} (hf : StripChart f U x y) :
    ∀ᵐ c ∂chordIn f K w, c.trace = closure U := by
  have hl := hFL w hw
  have hall : ∀ n : ℕ, ∀ m : ℕ, ∀ v, Filling v → ∀ (g : SphereMap) (W : Region) (a b : Sph),
      StripChart g W a b → W ⊆ half → ∀ᵐ e ∂chordIn g K v, Good (1 / ((n : ℝ) + 1)) m W e := by
    intro n m
    induction m with
    | zero =>
      intro v _ g W a b _ _
      exact Eventually.of_forall fun e => Or.inl (moves_zero_curve e _)
    | succ m ih => exact step hK hord hFL hsplit (by positivity) m ih
  have hid : chordIn id K w = chordal K w := by
    show (chordal K w).map (fun c : Curve => c.map id) = chordal K w
    simp only [N1_1.map_id, Measure.map_id']
  have htr : ∀ᵐ c ∂chordal K w, c.trace ⊆ closure half := N3_2.ae_trace hK hl.1
  have hroot : ∀ᵐ c ∂chordal K w, c.trace = closure half := by
    have hcov : ∀ᵐ c ∂chordal K w, ∀ n : ℕ, Cov c.trace (closure half) (1 / ((n : ℝ) + 1)) := by
      rw [ae_all_iff]
      intro n
      have h := ae_all_iff.2 fun m => hall n m w hw id half (pt 0) pole
        N17_2Close.stripChart_id subset_rfl
      rw [hid] at h
      filter_upwards [h] with c hc
      obtain ⟨m, hm⟩ := N17_2Moves.exists_not_Moves c
        (show (0 : ℝ) < 1 / ((n : ℝ) + 1) / 64 by positivity)
      exact (hc m).resolve_left hm
    filter_upwards [hcov, htr] with c h1 h2
    exact Subset.antisymm h2 (subset_of_cov (isCompact_trace c).isClosed h1)
  have hfc : ContinuousOn f (closure half) := hf.1.1.2
  have hmK : Measurable (N17_2Layout.mapK f) := N17_2Layout.measurable_mapK hfc
  have hS : MeasurableSet ({e : Curve | e.trace ⊆ closure U} ∩
      ⋂ n : ℕ, {e : Curve | Cov e.trace (closure U) (1 / ((n : ℝ) + 1))}) :=
    (isClosed_traceIn isClosed_closure).measurableSet.inter
      (MeasurableSet.iInter fun n => (isClosed_cov _ _).measurableSet)
  have h2 : ∀ᵐ e ∂chordIn f K w, e ∈ ({e : Curve | e.trace ⊆ closure U} ∩
      ⋂ n : ℕ, {e : Curve | Cov e.trace (closure U) (1 / ((n : ℝ) + 1))}) := by
    show ∀ᵐ e ∂inChart f (chordal K w), _
    rw [N17_2Layout.inChart_eq htr, ae_map_iff (p := fun e => e ∈ ({e : Curve | e.trace ⊆ closure U} ∩
      ⋂ n : ℕ, {e : Curve | Cov e.trace (closure U) (1 / ((n : ℝ) + 1))})) hmK.aemeasurable hS]
    filter_upwards [hroot] with c hc
    have hc' : c.trace ⊆ closure half := hc.subset
    rw [N17_2Layout.mapK_of hc']
    have ht : (c.map f).trace = f '' closure half := by rw [trace_map_eq hc' hfc, hc]
    refine ⟨?_, mem_iInter.2 fun n z hz η hη => ?_⟩
    · show (c.map f).trace ⊆ closure U
      rw [ht]
      exact image_closure_subset hf
    show ∃ p ∈ (c.map f).trace, sdist z p < 1 / ((n : ℝ) + 1) + η
    rw [ht]
    refine ⟨z, closure_subset_image hf hz, ?_⟩
    rw [sdist_self]
    positivity
  filter_upwards [h2] with e he
  obtain ⟨h3, h4⟩ := he
  exact Subset.antisymm h3 (subset_of_cov (isCompact_trace e).isClosed (mem_iInter.1 h4))

end IGBlueprint.Lib.N19_2
