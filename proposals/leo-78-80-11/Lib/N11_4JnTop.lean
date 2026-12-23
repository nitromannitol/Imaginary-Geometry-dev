import IGBlueprint.Lib.N11_4JnRec
import IGBlueprint.Lib.N11_4JnTie
import IGBlueprint.Lib.N11_4Glue
import IGBlueprint.Lib.S2_N11_4WalkRoot
import IGBlueprint.Lib.S2_RedrawRoot
import IGBlueprint.S11FactorData
import IGBlueprint.Lib.N11_4CardM
import IGBlueprint.Lib.N11_4CardMRestore
import IGBlueprint.Lib.N14_1RecordRead
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.N13_4FinWeak

/-! # Node 11.4: the join up to the root

`n11_4_of`: the words of node 11.4 from the statements which are left. The condition on the labels is a parameter `Adm`,
of which only `Adm p L A → N11_4Protected.Admissible p L A` is used; so the join stays valid when a clause is added to it.

* `SchemeFor Adm`: there are labels which satisfy `Adm` and cover the test (`SchemeStmt`, from `geom_labels`).
* `WalkFor Adm`, `RedrawFor Adm`: `WalkStmtW` and `RedrawStmt` with `Adm` for `Admissible` (`walkFor`, `redrawFor`: the two agree).
* `DensityRecord`: `density_record` of `Steps114`.
* `RedrawPiecesT` (`N11_4JnTie`): `RedrawPieces` with the junctions tied to the copy; the text without the ties is too strong.

The section "derivation" is that of `Steps114` with its text unchanged; that file has open theorems and cannot be imported. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.R11w.Jn
open IGBlueprint IGBlueprint.Lib.N11_4

/-! ### The derivation of the comparison, from `Steps114` -/

section
variable {A : Scheme} {p : Profile} {k L D : ℝ}

theorem longer_sub (hA : ∀ e, (A e).valid p e L) (C : Copy A) (out : Bool) :
    C.mTest L D out true ⊆ C.mTest L D out false := by
  intro x hx
  refine ⟨hx.1, fun e => ?_⟩
  have v := (hA e).1 (if out then C.j e else C.i e)
  exact (v.2.2.2.2.2.2 rfl).2.2.2 _ (hx.2 e)

/-- The record, read measurably. -/
def read (C : Copy A) (L D : ℝ) (out : Bool) : Curve → Curve :=
  Lib.N14_1.centralRecordRead (C.mCut L D out)

theorem read_meas (hA : ∀ e, (A e).valid p e L) (C : Copy A) (out : Bool) :
    Measurable (read C L D out) := by
  refine Lib.N14_1.measurable_centralRecordRead _ fun e => ?_
  have v := (hA e).1 (if out then C.j e else C.i e)
  exact gate_closed v.1 e _

theorem read_eq (C : Copy A) (out : Bool) {x : Curve} (hx : x ∈ C.mTest L D out false) :
    C.middle L D out x = read C L D out x := by
  have hs : x.Simple := hx.1.2.1
  unfold read Lib.N14_1.centralRecordRead
  rw [Lib.N14_1.cutToRead_eq .bottom _ hs, Lib.N14_1.cutToRead_eq .top _ hs]
  rfl

theorem inter_read (C : Copy A) (out : Bool) {E : Set Curve} (hE : E ⊆ C.mTest L D out false)
    (S : Set Curve) : E ∩ C.middle L D out ⁻¹' S = E ∩ read C L D out ⁻¹' S := by
  ext x
  refine and_congr_right fun hx => ?_
  simp only [mem_preimage, read_eq C out (hE hx)]

theorem Q_apply {E : Set Curve} (hE : MeasurableSet E) :
    p.Q k E = (p.weighted k univ)⁻¹ * ∫⁻ x in E, ENNReal.ofReal (p.density k x) ∂p.reference k := by
  unfold Profile.Q normalize
  rw [Measure.smul_apply, smul_eq_mul]
  congr 1
  exact withDensity_apply _ hE

instance Q_finite : IsFiniteMeasure (p.Q k) := by
  refine ⟨lt_of_le_of_lt ?_ ENNReal.one_lt_top⟩
  unfold Profile.Q normalize
  rw [Measure.smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_le_one _

/-- One position `out`: the two clauses from the three facts. -/
theorem one_out (hA : ∀ e, (A e).valid p e L) (C : Copy A) (out : Bool) (hZ : p.weighted k univ ≠ ⊤)
    {M1 M2 : ℝ} (h1 : 0 < M1) (h2 : 0 < M2)
    (longer : ∀ S : Set Curve, MeasurableSet S →
      p.reference k (C.mTest L D out false ∩ C.middle L D out ⁻¹' S) ≤
        ENNReal.ofReal M1 * p.reference k (C.mTest L D out true ∩ C.middle L D out ⁻¹' S))
    {g : Curve → ℝ≥0∞} (hg : Measurable g) (g0 : ∀ X, g X ≠ 0 ∧ g X ≠ ⊤)
    (dens : ∀ᵐ x ∂p.reference k, x ∈ C.mTest L D out false →
      ENNReal.ofReal (p.density k x) ≤ ENNReal.ofReal M2 * g (C.middle L D out x) ∧
      g (C.middle L D out x) ≤ ENNReal.ofReal M2 * ENNReal.ofReal (p.density k x))
    {M : ℝ} (hM : M2 * M1 * M2 ≤ M) (M0 : 0 < M) :
    let broad := C.mTest L D out false
    let recd := C.middle L D out
    let μ := (p.Q k).restrict broad
    Conditional μ recd id (fun _ ν => 1/M ≤ ν.real (C.mTest L D out true)) ∧
    ∀ w ∈ C.wTest p L D,
      (∀ S : Set Curve, MeasurableSet S →
        p.reference k (broad ∩ recd ⁻¹' S) = 0 → p.redraw k (shields w) (broad ∩ recd ⁻¹' S) = 0) →
      ((p.redraw k (shields w)).restrict broad).map recd ≪ μ.map recd := by
  intro B recd μ
  set B' := C.mTest L D out true with hB'
  set R := read C L D out with hR
  set ref := p.reference k with href
  set T : Curve → ℝ≥0∞ := fun x => ENNReal.ofReal (p.density k x) with hT
  have Bm : MeasurableSet B := measurableSet_mTest hA C out false
  have B'm : MeasurableSet B' := measurableSet_mTest hA C out true
  have Rm : Measurable R := read_meas hA C out
  have sub : B' ⊆ B := longer_sub hA C out
  have eqB : EqOn recd R B := fun x hx => read_eq C out hx
  have aeB : ∀ ν : Measure Curve, recd =ᵐ[ν.restrict B] R := fun ν =>
    (ae_restrict_mem Bm).mono fun x hx => eqB hx
  -- the density on a set of the record
  have up : ∀ E : Set Curve, MeasurableSet E → E ⊆ B → ∀ S : Set Curve, MeasurableSet S →
      ∫⁻ x in E ∩ R ⁻¹' S, T x ∂ref ≤ ENNReal.ofReal M2 * ∫⁻ x in E ∩ R ⁻¹' S, g (R x) ∂ref ∧
      ∫⁻ x in E ∩ R ⁻¹' S, g (R x) ∂ref ≤ ENNReal.ofReal M2 * ∫⁻ x in E ∩ R ⁻¹' S, T x ∂ref := by
    intro E Em hE S Sm
    have ae : ∀ᵐ x ∂ref.restrict (E ∩ R ⁻¹' S),
        T x ≤ ENNReal.ofReal M2 * g (R x) ∧ g (R x) ≤ ENNReal.ofReal M2 * T x := by
      filter_upwards [ae_restrict_mem (Em.inter (Rm Sm)), ae_restrict_of_ae dens] with x hx h
      have := h (hE hx.1)
      rwa [show C.middle L D out x = R x from eqB (hE hx.1)] at this
    constructor
    · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact lintegral_mono_ae (ae.mono fun _ h => h.1)
    · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact lintegral_mono_ae (ae.mono fun _ h => h.2)
  have pull : ∀ E : Set Curve, ∀ S : Set Curve, MeasurableSet S →
      ∫⁻ x in E ∩ R ⁻¹' S, g (R x) ∂ref = ∫⁻ y in S, g y ∂(ref.restrict E).map R := by
    intro E S Sm
    rw [setLIntegral_map Sm hg Rm, Measure.restrict_restrict (Rm Sm), inter_comm]
  have maps : (ref.restrict B).map R ≤ ENNReal.ofReal M1 • (ref.restrict B').map R := by
    refine Measure.le_iff.2 fun S Sm => ?_
    rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply Rm Sm, Measure.map_apply Rm Sm,
      Measure.restrict_apply (Rm Sm), Measure.restrict_apply (Rm Sm), inter_comm, inter_comm (R ⁻¹' S),
      ← inter_read C out subset_rfl, ← inter_read C out sub]
    exact longer S Sm
  have cmp : ∀ S : Set Curve, MeasurableSet S →
      ∫⁻ x in B ∩ R ⁻¹' S, T x ∂ref ≤
        ENNReal.ofReal M * ∫⁻ x in B' ∩ R ⁻¹' S, T x ∂ref := by
    intro S Sm
    have step : ∫⁻ x in B ∩ R ⁻¹' S, g (R x) ∂ref ≤
        ENNReal.ofReal M1 * ∫⁻ x in B' ∩ R ⁻¹' S, g (R x) ∂ref := by
      rw [pull B S Sm, pull B' S Sm]
      refine (lintegral_mono' (Measure.restrict_mono subset_rfl maps) le_rfl).trans_eq ?_
      rw [Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]
    calc ∫⁻ x in B ∩ R ⁻¹' S, T x ∂ref
        ≤ ENNReal.ofReal M2 * ∫⁻ x in B ∩ R ⁻¹' S, g (R x) ∂ref := (up B Bm subset_rfl S Sm).1
      _ ≤ ENNReal.ofReal M2 * (ENNReal.ofReal M1 *
          (ENNReal.ofReal M2 * ∫⁻ x in B' ∩ R ⁻¹' S, T x ∂ref)) := by
        gcongr
        exact step.trans (by gcongr; exact (up B' B'm sub S Sm).2)
      _ = ENNReal.ofReal (M2 * M1 * M2) * ∫⁻ x in B' ∩ R ⁻¹' S, T x ∂ref := by
        rw [ENNReal.ofReal_mul (mul_nonneg h2.le h1.le), ENNReal.ofReal_mul h2.le]
        ring
      _ ≤ _ := by gcongr
  have μapp : ∀ E : Set Curve, MeasurableSet E →
      μ E = (p.weighted k univ)⁻¹ * ∫⁻ x in B ∩ E, T x ∂ref := by
    intro E Em
    show (p.Q k).restrict B E = _
    rw [Measure.restrict_apply Em, Q_apply (Em.inter Bm), inter_comm]
  have maeq : recd =ᵐ[μ] R := aeB _
  constructor
  · set κ := condDistrib (id : Curve → Curve) R μ with hκ
    have Rae : AEMeasurable R μ := Rm.aemeasurable
    have joint : ∀ X Y : Set Curve, MeasurableSet X → MeasurableSet Y →
        μ (R ⁻¹' X ∩ Y) = ∫⁻ a in X, κ a Y ∂μ.map R := by
      intro X Y Xm Ym
      have h := compProd_map_condDistrib (μ := μ) (X := R) (Y := (id : Curve → Curve)) Rm.aemeasurable aemeasurable_id
      have h' := congrArg (fun ν : Measure (Curve × Curve) => ν (X ×ˢ Y)) h
      rw [Measure.compProd_apply_prod Xm Ym, Measure.map_apply (Rm.prodMk measurable_id) (Xm.prod Ym)] at h'
      rw [← hκ] at h'
      exact h'.symm
    refine ⟨κ, ⟨Rae.congr maeq.symm, aemeasurable_id, ?_, ?_, fun X Y Xm Ym => ?_⟩, ?_⟩
    · rw [Measure.map_congr maeq]
      exact κ.measurable.aemeasurable
    · exact Eventually.of_forall fun a => inferInstance
    · have e1 : {ω | recd ω ∈ X ∧ id ω ∈ Y} =ᵐ[μ] (R ⁻¹' X ∩ Y : Set Curve) := by
        filter_upwards [maeq] with ω h
        show (recd ω ∈ X ∧ ω ∈ Y) = (R ω ∈ X ∧ ω ∈ Y)
        rw [h]
      have e2 : (recd ⁻¹' X : Set Curve) =ᵐ[μ] (R ⁻¹' X : Set Curve) := by
        filter_upwards [maeq] with ω h
        show (recd ω ∈ X) = (R ω ∈ X)
        rw [h]
      rw [measure_congr e1, joint X Y Xm Ym, setLIntegral_map Xm (κ.measurable_coe Ym) Rm,
        setLIntegral_congr e2]
      exact lintegral_congr_ae (ae_restrict_of_ae (maeq.mono fun ω h => by
        show κ (R ω) Y = κ (recd ω) Y
        rw [h]))
    · rw [Measure.map_congr maeq]
      have low : (fun _ => (1 : ℝ≥0∞)) ≤ᵐ[μ.map R] fun a => ENNReal.ofReal M * κ a B' := by
        refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite measurable_const fun S Sm _ => ?_
        rw [setLIntegral_one, Measure.map_apply Rm Sm,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← joint S B' Sm B'm,
          μapp _ (Rm Sm), μapp _ ((Rm Sm).inter B'm),
          show B ∩ (R ⁻¹' S ∩ B') = B' ∩ R ⁻¹' S by
            rw [inter_comm (R ⁻¹' S), ← inter_assoc, inter_eq_right.2 sub],
          mul_left_comm]
        gcongr
        exact cmp S Sm
      filter_upwards [low] with a ha
      have fin : κ a B' ≠ ⊤ := measure_ne_top _ _
      have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top fin) ha
      rw [ENNReal.toReal_one, ENNReal.toReal_mul, ENNReal.toReal_ofReal M0.le] at h
      rw [div_le_iff₀ M0, mul_comm]
      exact h
  · intro w _ red
    rw [Measure.map_congr (aeB _), Measure.map_congr maeq]
    refine Measure.AbsolutelyContinuous.mk fun S Sm h => ?_
    rw [Measure.map_apply Rm Sm, μapp _ (Rm Sm), mul_eq_zero] at h
    have c0 : (p.weighted k univ)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 hZ
    have z : ∫⁻ x in B ∩ R ⁻¹' S, g (R x) ∂ref = 0 := by
      refine le_antisymm ((up B Bm subset_rfl S Sm).2.trans ?_) zero_le
      rw [h.resolve_left c0, mul_zero]
    have null : ref (B ∩ R ⁻¹' S) = 0 := by
      replace z := (setLIntegral_eq_zero_iff (Bm.inter (Rm Sm)) (hg.comp Rm)).1 z
      refine measure_mono_null (fun x hx => ?_) (ae_iff.1 z)
      exact fun imp => (g0 (R x)).1 (imp hx)
    rw [Measure.map_apply Rm Sm, Measure.restrict_apply (Rm Sm), inter_comm,
      ← inter_read C out subset_rfl]
    refine red S Sm ?_
    rwa [inter_read C out subset_rfl]

end

/-! ### The statements which are left -/

/-- `density_record` of `Steps114`. OPEN. -/
def DensityRecord : Prop :=
  ∀ (k : ℝ), ordinary k → ∀ (p : Profile), p.valid → p.one = none →
    ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, Lib.N11_4.Admissible p L A →
      ∃ M D₀ : ℝ, 0 < M ∧ 40*L < D₀ ∧
        ∀ C : Copy A, C.compatible → ∀ D : ℝ, D₀ ≤ D → p.clearEnds (D-40*L) → ∀ out,
          ∃ g : Curve → ℝ≥0∞, Measurable g ∧ (∀ X, g X ≠ 0 ∧ g X ≠ ⊤) ∧
            ∀ᵐ x ∂p.reference k, x ∈ C.mTest L D out false →
              ENNReal.ofReal (p.density k x) ≤ ENNReal.ofReal M * g (C.middle L D out x) ∧
              g (C.middle L D out x) ≤ ENNReal.ofReal M * ENNReal.ofReal (p.density k x)

/-- `SchemeStmt` with the condition `Adm` on the labels. OPEN. -/
def SchemeFor (Adm : Profile → ℝ → Scheme → Prop) : Prop :=
  ∀ (k : ℝ), ordinary k → ∀ (p : Profile), p.valid → p.one = none →
    ∃ (n : ℕ) (a : Fin n → ℝ), coversGates a ∧
      ∀ᶠ L : ℝ in atTop, ∀ T : End → BandTests,
        (∀ e, (T e).valid p e 40 L (fun i => a i * L)) →
        ∃ A : Scheme, Adm p L A ∧ ∀ e, (A e).covers p e L (T e)

/-- `WalkStmtW` with the condition `Adm` on the labels. OPEN. -/
def WalkFor (Adm : Profile → ℝ → Scheme → Prop) : Prop :=
  N11_1W → N11_3W →
  ∀ (k : ℝ), ordinary k → ∀ (p : Profile), p.valid → p.one = none →
    ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, Adm p L A →
      ∃ (M D₀ : ℝ) (G : Copy A → ℝ → Data), 0 < M ∧ 40*L < D₀ ∧
        (∀ C : Copy A, C.compatible → ∀ D : ℝ, D₀ ≤ D → p.clearEnds (D-40*L) →
          WalkFactor C p k L D M (G C D)) ∧
        ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop, ∀ C : Copy A, C.compatible →
          ∀ D : ℝ, D₀ ≤ D → p.clearEnds (D-2*R) →
          ∀ x ∈ C.mTest L D false false, ∀ z t : Output,
            z.1 ∈ (G C D).T1 (C.middle L D false x) (C.missing L D false x) →
            t.1 ∈ (G C D).T1 (C.middle L D false x) (C.missing L D false x) →
            C.matchEnds p L D R z t →
            tv ((G C D).L1 ((C.middle L D false x, C.missing L D false x), z.1))
              ((G C D).L1 ((C.middle L D false x, C.missing L D false x), t.1)) < ε

/-- `RedrawStmt` with the condition `Adm` on the labels. OPEN. -/
def RedrawFor (Adm : Profile → ℝ → Scheme → Prop) : Prop :=
  N11_1W → N11_3W →
  ∀ (k : ℝ), ordinary k → ∀ (p : Profile), p.valid → p.one = none →
    ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, Adm p L A →
      ∃ (M D₀ : ℝ) (G : Copy A → ℝ → Data), 0 < M ∧ 40*L < D₀ ∧
        (∀ C : Copy A, C.compatible → ∀ D : ℝ, D₀ ≤ D → p.clearEnds (D-40*L) →
          RedrawFactor C p k L D M (G C D)) ∧
        ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop, ∀ C : Copy A, C.compatible →
          ∀ D : ℝ, D₀ ≤ D → p.clearEnds (D-2*R) →
          ∀ (z t : Output) (b : WalkEnds),
            ((z.1, b), z.2) ∈ (G C D).T2 → ((t.1, b), t.2) ∈ (G C D).T2 →
            C.matchEnds p L D R z t →
            tv ((G C D).L2 ((z.1, b), z.2)) ((G C D).L2 ((t.1, b), t.2)) < ε

theorem walkFor : WalkFor Lib.N11_4.Admissible ↔ WalkStmtW := Iff.rfl

theorem redrawFor : RedrawFor Root11_4R.Admissible ↔ Root11_4R.RedrawStmt := Iff.rfl

/-! ### The join -/

section
variable {A : Scheme} {p : Profile} {k L D M M' : ℝ}

theorem walk_mono {C : Copy A} {G H : Data} (h : WalkFactor C p k L D M G) (m : 0 < M) (hM : M ≤ M') :
    WalkFactor C p k L D M' ⟨G.B1, H.B2, G.L1, H.L2, G.T1, H.T2, G.finB1, H.finB2, G.finL1, H.finL2⟩ where
  finK := h.finK
  redraw_meas := h.redraw_meas
  obs_meas := h.obs_meas
  rec_meas := h.rec_meas
  law := h.law
  typ_meas := h.typ_meas
  typ := h.typ
  good x hx S hS :=
    let ⟨a, b, c⟩ := h.good x hx S hS
    ⟨a.trans hM, fun y => (one_div_le_one_div_of_le m hM).trans (b y), c⟩

theorem redraw_mono {C : Copy A} {G H : Data} (h : RedrawFactor C p k L D M H) (m : 0 < M) (hM : M ≤ M') :
    RedrawFactor C p k L D M' ⟨G.B1, H.B2, G.L1, H.L2, G.T1, H.T2, G.finB1, H.finB2, G.finL1, H.finL2⟩ where
  law := h.law
  meas := h.meas
  bound t ht := ⟨(h.bound t ht).1.trans hM, (one_div_le_one_div_of_le m hM).trans (h.bound t ht).2⟩

end

/-- `redraw_record_left` from the tied statement. -/
theorem redraw_record_leftT (hdep : DepartureStmt) (harr : ArrivalLocalStmt) (hmid : MiddleStmt)
    (k : ℝ) (hk : ordinary k) (p : Profile) (hp : p.valid) (hw : p.one = none)
    (hP : RedrawPiecesT k p) (hU : Lib.N11_4ProtectedStroke.ReadingsUp k p) :
    ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, R11w.Redrawn.Admissible0 p L A →
      ∃ D₀ : ℝ, 40*L < D₀ ∧
        ∀ C : Copy A, C.compatible → ∀ D : ℝ, D₀ ≤ D → p.clearEnds (D-40*L) → ∀ out,
          ∀ w ∈ C.wTest p L D, ∀ S : Set Curve, MeasurableSet S →
            p.reference k (C.mTest L D out false ∩ C.middle L D out ⁻¹' S) = 0 →
            p.redraw k (shields w) (C.mTest L D out false ∩ C.middle L D out ⁻¹' S) = 0 :=
  redraw_record_of_wallsT hdep harr hmid Lib.N11_3Rmu.n11_1W Lib.N11_3Rmu.n11_3WR k hk p hp hw hP
    (R11w.Wall.pastOk hk hp hw (Lib.N11_4ProtectedStroke.pieces_ok hp hk)) (readPieces0_left hk hp hw hU)
    R11w.Wall.wallChange

/-- **Node 11.4 from the statements which are left**, for any condition `Adm` on the labels. -/
theorem n11_4_of {Adm : Profile → ℝ → Scheme → Prop}
    (hAdm : ∀ {p L A}, Adm p L A → Lib.N11_4Protected.Admissible p L A)
    (hS : SchemeFor Adm) (hWalk : WalkFor Adm) (hRedraw : RedrawFor Adm) (hDens : DensityRecord)
    (hdep : DepartureStmt) (harr : ArrivalLocalStmt) (hmid : MiddleStmt)
    (hP : ∀ k p, ordinary k → p.valid → p.one = none → RedrawPiecesT k p)
    (hU : ∀ k p, ordinary k → p.valid → p.one = none → Lib.N11_4ProtectedStroke.ReadingsUp k p)
    (k : ℝ) (hk : ordinary k) (p : Profile) (hp : p.valid) (hw : p.one = none) :
    ∃ (n : ℕ) (a : Fin n → ℝ), coversGates a ∧
      ∀ᶠ L : ℝ in atTop, ∀ T : End → BandTests,
        (∀ e, (T e).valid p e 40 L (fun i => a i * L)) →
        ∃ A : Scheme,
          (∀ e, (A e).valid p e L ∧ (A e).covers p e L (T e)) ∧
          Factorization A p k L := by
  obtain ⟨n, a, ha, hT⟩ := hS k hk p hp hw
  refine ⟨n, a, ha, ?_⟩
  filter_upwards [hT, eventually_gt_atTop (0:ℝ), hWalk Lib.N11_3Rmu.n11_1W Lib.N11_3Rmu.n11_3W k hk p hp hw,
    hRedraw Lib.N11_3Rmu.n11_1W Lib.N11_3Rmu.n11_3W k hk p hp hw, hDens k hk p hp hw,
    protected_longer_left hdep harr hmid k hk p hp hw (hU k p hk hp hw),
    redraw_record_leftT hdep harr hmid k hk p hp hw (hP k p hk hp hw) (hU k p hk hp hw)]
    with L hT L0 hW hR hd hl hr T Tv
  obtain ⟨A, hA, hcov⟩ := hT T Tv
  have hA' := hAdm hA
  refine ⟨A, fun e => ⟨hA'.1 e, hcov e⟩, factorization_of L0 ?_⟩
  obtain ⟨Mw, Dw, Gw, mw, dw, fw, lw⟩ := hW A hA
  obtain ⟨Mr, Dr, Gr, mr, dr, fr, lr⟩ := hR A hA
  obtain ⟨M1, D1, m1, d1, f1⟩ := hl A hA'
  obtain ⟨M2, D2, m2, d2, f2⟩ := hd A ⟨hA'.1, hA'.2.1⟩
  obtain ⟨D3, d3, f3⟩ := hr A ⟨hA'.1, hA'.2.1⟩
  have m0 : 0 < M2 * M1 * M2 := mul_pos (mul_pos m2 m1) m2
  set M := 1 + Mw + Mr + M2 * M1 * M2 with hM
  have M1' : 1 ≤ M := by linarith
  have eM : M2 * M1 * M2 ≤ M * M := by nlinarith
  refine ⟨M, max (max Dw Dr) (max D1 (max D2 D3)), fun C D =>
    ⟨(Gw C D).B1, (Gr C D).B2, (Gw C D).L1, (Gr C D).L2, (Gw C D).T1, (Gr C D).T2, (Gw C D).finB1, (Gr C D).finB2,
      (Gw C D).finL1, (Gr C D).finL2⟩, by linarith,
    dw.trans_le ((le_max_left _ _).trans (le_max_left _ _)), fun C hC D hD hc => ?_, fun ε hε => ?_⟩
  · simp only [max_le_iff] at hD
    obtain ⟨⟨ew, er⟩, e1, e2, e3⟩ := hD
    refine ⟨card_M L0 hA'.1 C (dw.trans_le ew), walk_mono (fw C hC D ew hc) mw (by linarith),
      redraw_mono (fr C hC D er hc) mr (by linarith), fun out => ?_⟩
    obtain ⟨g, hg, g0, dens⟩ := f2 C hC D e2 hc out
    have hZ : p.weighted k univ ≠ ⊤ := (Lib.N13_4Fin.weight_fin hk hp hw).ne
    have main := one_out hA'.1 C out hZ m1 m2 (f1 C hC D e1 hc out) hg g0 dens eM (by nlinarith)
    exact ⟨main.1, fun w hwT => main.2 w hwT (f3 C hC D e3 hc out w hwT)⟩
  · obtain ⟨R, h1, h2, h3⟩ := ((lw ε hε).and ((lr ε hε).and (eventually_gt_atTop (40*L)))).exists
    refine ⟨R, h3, fun C hC D hD hc => ?_⟩
    simp only [max_le_iff] at hD
    exact ⟨fun x hx z t => h1 C hC D hD.1.1 hc x hx z t, fun z t b => h2 C hC D hD.1.2 hc z t b⟩

end IGBlueprint.R11w.Jn
