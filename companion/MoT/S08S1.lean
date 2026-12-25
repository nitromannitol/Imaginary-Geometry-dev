import MoT.S08S1A
import MoT.S08S1C
import MoT.S08S1D
import MoT.S05M6
import MoT.S13C0

/-!
# Piece 8.S1: the pieces of the slit plane, and `coneCut` as a random variable

Row 8.S1 of the table; `SrfOpen.coneCut_eq`; text `paper/parts/12-inward.tex`, lines 1 to 13 ("Cut along the curve and order the marked
components from zero to infinity"). Main theorem: `slit_pieces`; for the inward curve of 9.1: `slit_pieces_oriented`.

Proof. Deterministic part: 13.C0 (`coneCut_chain`), if points visited once are dense in time along the curve (`OnceDense`); this holds almost surely
(part A). Measurability: the piece in the component of a rational point, with the chart normalized by dilation, is the only point of a Borel set of
codes over the curve (parts B, C, D). So by Lusin and Souslin it is a Borel function of the curve.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped Real Classical

namespace MoT.S08S1

open MoT.S13C0 MoT.S05M2

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

/-- A function which is given by two measurable functions on a measurable set and off it. -/
theorem meas_ite {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {A : Set X} (hA : MeasurableSet A) {f g u : X → Y} (hf : Measurable f)
    (hg : Measurable g) (h1 : ∀ x ∈ A, u x = f x) (h0 : ∀ x ∉ A, u x = g x) : Measurable u := by
  have e : u = fun x => if x ∈ A then f x else g x := funext fun x => by
    by_cases h : x ∈ A
    · rw [h1 x h]; exact (ite_eq_left h).symm
    · rw [h0 x h]; exact (ite_eq_right h).symm
  rw [e]; exact Measurable.ite hA hf hg

/-- Almost surely every interval of time of whole-plane `SLE_k(w-2)` contains the time of a point visited once. -/
theorem ae_onceDense {k w : ℝ} (hk0 : 0 < k) (hk : k < 4) (hw : 0 < w) : ∀ᵐ c ∂wpTrace k (w - 2) 0, OnceDense c :=
  onceDense_wp hk0 hk hw

/-- The same for the inward curve read backwards, the curve of Theorem 9.1. -/
theorem ae_onceDense_oriented {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) : ∀ᵐ c ∂zipperOrientedLaw γ w, OnceDense c :=
  onceDense_oriented hγ hw

/-- The code of the piece in the component of `e n` is a Borel function of the curve, on the Borel set `A` of the curves for which there is one. -/
theorem exists_reader (e : ℕ → ℂ) (n : ℕ) {S : Set Curve} (hS : MeasurableSet S) (hO : ∀ c ∈ S, OnceDense c) :
    ∃ (A : Set Curve) (g : Curve → Code), MeasurableSet A ∧ Measurable g ∧ (∀ c ∈ A, c ∈ S ∧ Codes e n c (g c)) ∧
      ∀ c ∈ S, ∀ d, Codes e n c d → c ∈ A := by
  let G : Set (Curve × Code) := {x | x.1 ∈ S} ∩ {x | Codes e n x.1 x.2}
  have hG : MeasurableSet G := (measurable_fst hS).inter (meas_codes e n)
  have : StandardBorelSpace G := hG.standardBorel
  let f : G → Curve := fun x => x.1.1
  have hf : MeasurableEmbedding f := Measurable.measurableEmbedding (measurable_fst.comp measurable_subtype_coe) fun x y hxy => by
    have h1 : x.1.1 = y.1.1 := hxy
    refine Subtype.ext (Prod.ext h1 (code_unique (hO _ x.2.1) x.2.2 ?_))
    rw [h1]; exact y.2.2
  obtain ⟨g, hg, hgf⟩ := hf.exists_measurable_extend (g := fun x : G => x.1.2) (measurable_snd.comp measurable_subtype_coe)
    fun _ => (inferInstance : Nonempty Code)
  refine ⟨range f, g, hf.measurableSet_range, hg, ?_, fun c hc d hd => ⟨⟨(c, d), hc, hd⟩, rfl⟩⟩
  rintro _ ⟨x, rfl⟩
  have h1 : g (f x) = x.1.2 := congrFun hgf x
  exact ⟨x.2.1, by rw [h1]; exact x.2.2⟩

/-- **A list of the pieces which is measurable in the curve**, for any law of the curve for which points visited once are dense in time.
`E c m` is the label and the piece of the entry `m`; the label is the time at which the left bank opens. -/
theorem exists_measurable_list (γ : ℝ) {ν : Measure Curve} (h : ∀ᵐ c ∂ν, OnceDense c) :
    ∃ E : Curve → ℕ → Option (ℝ × Piece),
      (∀ m, MeasurableSet {c | (E c m).isSome}) ∧
      (∀ m, Measurable fun c => ((E c m).map Prod.fst).getD 0) ∧
      (∀ m x, Measurable fun c => (((E c m).map Prod.snd).getD default).F x) ∧
      (Measurable fun q : PlaneField × Curve => fun m => (E q.2 m).map fun x => (x.1, chg γ hWin (localCoord x.2.F) q.1)) ∧
      ∀ᵐ c ∂ν, ∀ h : PlaneField, CutData.Of
        ⟨fun _ => 0, fun m => ((E c m).map Prod.snd).getD default, fun m => (E c m).map fun x => (x.1, chg γ hWin (localCoord x.2.F) h)⟩
        γ planeRegion slitWalls (RawChain.single ((h, fun _ => c) : Dec ⊤ 1)) := by
  let S : Set Curve := (toMeasurable ν {c | ¬ OnceDense c})ᶜ
  have hS : MeasurableSet S := (measurableSet_toMeasurable _ _).compl
  have hO : ∀ c ∈ S, OnceDense c := fun c hc => by_contra fun h1 => hc (subset_toMeasurable _ _ h1)
  have hSν : ∀ᵐ c ∂ν, c ∈ S := by
    rw [ae_iff]
    have e1 : {c | c ∉ S} = toMeasurable ν {c | ¬ OnceDense c} := by ext c; simp [S]
    rw [e1, measure_toMeasurable]; exact h
  let e : ℕ → ℂ := TopologicalSpace.denseSeq ℂ
  have he : DenseRange e := TopologicalSpace.denseRange_denseSeq ℂ
  choose A g hA hg h1 h2 using fun n => exists_reader e n hS hO
  let E : Curve → ℕ → Option (ℝ × Piece) := fun c m => if c ∈ A m then some ((g m c).2.2 .left 0, mkPiece c (e m) (g m c)) else none
  have E1 : ∀ {c m}, c ∈ A m → E c m = some ((g m c).2.2 .left 0, mkPiece c (e m) (g m c)) := fun h => ite_eq_left h
  have E0 : ∀ {c m}, c ∉ A m → E c m = none := fun h => ite_eq_right h
  have hsome : ∀ {c m}, (E c m).isSome → c ∈ A m := fun {c m} h3 => by
    by_contra h4; rw [E0 h4] at h3; exact absurd h3 (by simp)
  have mv : ∀ m s t, Measurable fun c => (g m c).2.2 s t := fun m s t => (meas_v s t).comp (hg m)
  refine ⟨E, fun m => ?_, fun m => ?_, fun m x => ?_, measurable_pi_iff.2 fun m => ?_, ?_⟩
  · convert hA m using 1
    ext c
    exact ⟨fun h3 => hsome h3, fun h3 => by show (E c m).isSome; rw [E1 h3]; rfl⟩
  · exact meas_ite (hA m) (mv m .left 0) (measurable_const (a := (0 : ℝ))) (fun c h3 => by rw [E1 h3]; rfl) fun c h3 => by rw [E0 h3]; rfl
  · have m1 : Measurable fun c => ext (g m c).2.1 x := by
      by_cases hx : x ∈ closure half
      · have e1 : (fun c => ext (g m c).2.1 x) = fun c => (g m c).2.1 ⟨x, hx⟩ := funext fun c => ext_eq _ ⟨x, hx⟩
        rw [e1]; exact (meas_g ⟨x, hx⟩).comp (hg m)
      · have e1 : (fun c => ext (g m c).2.1 x) = fun _ => pole := funext fun c => by unfold ext; exact dite_eq_right hx
        rw [e1]; exact measurable_const
    exact meas_ite (hA m) m1 (measurable_const (a := x)) (fun c h3 => by rw [E1 h3]; rfl) fun c h3 => by rw [E0 h3]; rfl
  · -- the chart, continued by the identity where there is no piece
    let F : Curve → ℂ → ℂ := fun c => if c ∈ A m then localCoord (ext (g m c).2.1) else id
    have hF : ∀ c, Conf (F c) hWin ⊤ := fun c => by
      by_cases h3 : c ∈ A m
      · have hp := (h1 m c h3).2.isPiece
        have hU : pole ∉ (mkPiece c (e m) (g m c)).U := by rintro ⟨z, -, h⟩; exact OnePoint.coe_ne_infty z h
        obtain ⟨-, d1, b1⟩ := chart_fin (hp.2 .left).1 hU
        have e1 : F c = localCoord (ext (g m c).2.1) := ite_eq_left h3
        rw [e1]
        exact ⟨d1, b1.injOn, fun _ _ => trivial⟩
      · have e1 : F c = id := ite_eq_right h3
        rw [e1]
        exact ⟨differentiableOn_id, injOn_id _, fun _ _ => trivial⟩
    have mF : ∀ z ∈ points hWin, Measurable fun c => F c z := fun z hz => by
      have hx : pt z ∈ closure half := subset_closure ⟨z, hz, rfl⟩
      refine meas_ite (hA m) (N34_4.OfChordMeas.measurable_value.comp ((meas_g ⟨pt z, hx⟩).comp (hg m))) (measurable_const (a := z))
        (fun c h3 => ?_) fun c h3 => ?_
      · have e1 : F c = localCoord (ext (g m c).2.1) := ite_eq_left h3
        rw [e1]; exact congrArg value (ext_eq _ ⟨pt z, hx⟩)
      · have e1 : F c = id := ite_eq_right h3
        rw [e1]; rfl
    have m1 := S05M6.measurable_chg_family γ hF mF
    refine meas_ite (measurable_snd (hA m)) (measurable_some.comp (((mv m .left 0).comp measurable_snd).prodMk m1))
      (measurable_const (a := none)) (fun q h3 => ?_) fun q h3 => ?_
    · have h4 : q.2 ∈ A m := h3
      have e1 : F q.2 = localCoord (ext (g m q.2).2.1) := ite_eq_left h4
      rw [E1 h4, Function.comp_apply, e1]; rfl
    · have h4 : q.2 ∉ A m := h3
      rw [E0 h4]; rfl
  · filter_upwards [hSν] with c hc h
    have hout : ∀ {m}, ((E c m).map fun x => (x.1, chg γ hWin (localCoord x.2.F) h)).isSome → c ∈ A m := fun {m} h3 =>
      hsome (by simpa using h3)
    have hpc : ∀ {m}, c ∈ A m → ((E c m).map Prod.snd).getD default = mkPiece c (e m) (g m c) := fun h3 => by rw [E1 h3]; rfl
    refine ⟨fun m l' g' h3 => ?_, fun m m' h3 h4 _ hU => ?_, fun i l h' c' h3 p hp => ?_, fun m m' h3 h4 => ?_⟩
    · have h4 : c ∈ A m := hout (m := m) (by show Option.isSome _; rw [show (E c m).map _ = _ from h3]; rfl)
      refine ⟨0, h, fun _ => c, rfl, ?_, ?_⟩
      · show IsPiece planeRegion _ (((E c m).map Prod.snd).getD default)
        rw [hpc h4]; exact (h1 m c h4).2.isPiece
      · show g' = chg γ hWin (localCoord (((E c m).map Prod.snd).getD default).F) h
        have h5 : (E c m).map (fun x => (x.1, chg γ hWin (localCoord x.2.F) h)) = some (l', g') := h3
        rw [E1 h4, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h5
        rw [hpc h4, ← h5.2]
    · have a3 := hout h3
      have a4 := hout h4
      have hU' : (((E c m).map Prod.snd).getD default).U = (((E c m').map Prod.snd).getD default).U := hU
      rw [hpc a3, hpc a4] at hU'
      have h5 : points (cpt (off c) (e m)) = points (cpt (off c) (e m')) := image_injective.2 OnePoint.coe_injective hU'
      have k3 := (h1 m c a3).2.lead
      have k4 := (h1 m' c a4).2.lead
      exact (existsUnique_lead he k3.1).unique ⟨k3, mem_cpt k3.1⟩ ⟨k4, h5 ▸ mem_cpt k3.1⟩
    · obtain ⟨rfl, h4⟩ := single_eq h3
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h4
      obtain ⟨z, hz, hU⟩ := (isComp_iff (c := c)).1 hp.1
      obtain ⟨m, ⟨hm, hzm⟩, -⟩ := existsUnique_lead he hz
      have h5 : p.U = pt '' points (cpt (off c) (e m)) := by
        rw [cpt_eq hzm]; exact hU
      obtain ⟨d, hd⟩ := exists_code (hO c hc) hp hm h5
      have h6 := h2 m c hc d hd
      refine ⟨m, ?_, rfl, ?_⟩
      · show ((E c m).map _).isSome
        rw [E1 h6]; rfl
      · show (((E c m).map Prod.snd).getD default).U = _
        rw [hpc h6, h5]; rfl
    · have a3 := hout h3
      have a4 := hout h4
      have hlab : ∀ {m}, c ∈ A m → lab (fun m => (E c m).map fun x => (x.1, chg γ hWin (localCoord x.2.F) h)) m =
          (((E c m).map Prod.snd).getD default).a .left := fun {m} h5 => by
        rw [hpc h5]; simp only [lab, E1 h5]; rfl
      show lab _ m < lab _ m' ↔ lab _ 0 < lab _ 0 ∨ ((0 : ℕ) = 0 ∧ _ < _)
      rw [hlab a3, hlab a4]
      simp

/-- The curve of a sample. -/
theorem meas_curve : Measurable fun q : Dec ⊤ 1 => q.2 0 := (measurable_pi_apply 0).comp measurable_snd

theorem eta (q : Dec ⊤ 1) : (q.1, fun _ => q.2 0) = q := Prod.ext rfl (funext fun i => by rw [Subsingleton.elim i 0])

/-- **`coneCut` is measurable** for every law of field and curve for which points visited once are dense in time along the curve. The field
and the curve need not be independent. -/
theorem aemeasurable_coneCut (γ : ℝ) {P : Measure (Dec ⊤ 1)} (h : ∀ᵐ c ∂P.map (fun q => q.2 0), OnceDense c) :
    AEMeasurable (coneCut γ) P := by
  obtain ⟨E, -, -, -, h1, h2⟩ := exists_measurable_list γ h
  refine ⟨_, (measurable_plainBeads γ).comp (h1.comp (measurable_fst.prodMk meas_curve)), ?_⟩
  filter_upwards [ae_of_ae_map meas_curve.aemeasurable h, ae_of_ae_map meas_curve.aemeasurable h2] with q a b
  have h3 := b q.1
  rw [eta] at h3
  exact (coneCut_chain q a).2 _ h3

/-- The same with all statements about the list, for a law of field and curve. -/
theorem pieces_of_onceDense (γ : ℝ) {P : Measure (Dec ⊤ 1)} (h : ∀ᵐ c ∂P.map (fun q => q.2 0), OnceDense c) :
    (∀ᵐ q ∂P, (∃ d : CutData, d.Of γ planeRegion slitWalls (RawChain.single q)) ∧
      ∀ d : CutData, d.Of γ planeRegion slitWalls (RawChain.single q) → coneCut γ q = plainBeads γ d.out) ∧
    AEMeasurable (coneCut γ) P := by
  refine ⟨?_, aemeasurable_coneCut γ h⟩
  filter_upwards [ae_of_ae_map meas_curve.aemeasurable h] with q a using coneCut_chain q a

/-- An independent curve: what holds almost surely for the curve holds for the curve of the sample. -/
theorem ae_curve {μ : Measure PlaneField} {ν : Measure Curve} [SFinite ν] {p : Curve → Prop} (h : ∀ᵐ c ∂ν, p c) :
    ∀ᵐ c ∂(μ.prod (oneCurve ν)).map (fun q : Dec ⊤ 1 => q.2 0), p c := by
  have m1 : Measurable fun (c : Curve) (_ : Fin 1) => c := measurable_pi_iff.2 fun _ => measurable_id
  have : SFinite (oneCurve ν) := by unfold oneCurve; infer_instance
  have h1 : (oneCurve ν).map (fun c => c 0) = ν := by
    unfold oneCurve
    rw [Measure.map_map (measurable_pi_apply 0) m1]
    exact Measure.map_id
  have h2 : Measure.QuasiMeasurePreserving (fun q : Dec ⊤ 1 => q.2 0) (μ.prod (oneCurve ν)) ν := by
    refine Measure.QuasiMeasurePreserving.comp ⟨measurable_pi_apply 0, ?_⟩ Measure.quasiMeasurePreserving_snd
    exact h1.le.absolutelyContinuous
  exact h2.absolutelyContinuous.ae_le h

/-- **8.S1.** For all `γ ∈ (0,2)` and `W > 0`, for the cone of weight `W` with an independent whole-plane `SLE_{γ²}(W-2)` from `0` to `∞`:
almost surely the pieces of the slit plane can be listed, the ordered chain `coneCut` is that of every list, and `coneCut` is measurable. -/
theorem slit_pieces {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) :
    (∀ᵐ q ∂coneSlit γ W, (∃ d : CutData, d.Of γ planeRegion slitWalls (RawChain.single q)) ∧
      ∀ d : CutData, d.Of γ planeRegion slitWalls (RawChain.single q) → coneCut γ q = plainBeads γ d.out) ∧
    AEMeasurable (coneCut γ) (coneSlit γ W) := by
  have hk : 0 < γ ^ 2 := by have := hγ.1; positivity
  have hs : IsProbabilityMeasure (wpTrace (γ ^ 2) (W - 2) 0) := by
    have := (N73_1Fin.wp_law (ρ := W - 2) 0 hk (by linarith)).1
    unfold wpTrace; infer_instance
  exact pieces_of_onceDense γ (ae_curve (ae_onceDense hk (by nlinarith [hγ.1, hγ.2]) hW))

/-- The same for the inward curve, read from `0` to `∞` (for 9.1). -/
theorem slit_pieces_oriented {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) :
    (∀ᵐ q ∂(coneField γ W).prod (oneCurve (zipperOrientedLaw γ W)),
      (∃ d : CutData, d.Of γ planeRegion slitWalls (RawChain.single q)) ∧
      ∀ d : CutData, d.Of γ planeRegion slitWalls (RawChain.single q) → coneCut γ q = plainBeads γ d.out) ∧
    AEMeasurable (coneCut γ) ((coneField γ W).prod (oneCurve (zipperOrientedLaw γ W))) := by
  have hk : 0 < γ ^ 2 := by have := hγ.1; positivity
  have hs : SFinite (zipperOrientedLaw γ W) := by
    have := (N73_1Fin.wp_law (ρ := W - 2) 0 hk (by linarith)).1
    unfold zipperOrientedLaw thinInwardLaw wpTrace; infer_instance
  exact pieces_of_onceDense γ (ae_curve (ae_onceDense_oriented hγ hW))

end MoT.S08S1
