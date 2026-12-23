import IGBlueprint.S11Factor
import IGBlueprint.Lib.N11_4Models
import IGBlueprint.Lib.N11_4CardM
import IGBlueprint.Lib.N11_4CardMRestore
import IGBlueprint.Lib.N14_1RecordRead
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.N13_4FinWeak

/-! 11.4: comparison with the middle reference (the paragraph of that name in the proof of
`lem:stripfactor`). `compare_stmt` derives `CompareStmt` below from three statements left as `sorry`;
everything else in the file is proved. None of the three depends on the range of `k`.

Notation: `Π = p.reference k`, the law of the protected chord (no walks); `B` / `B'` =
`C.mTest L D out false / true`, the chords passing the tube test with the broad / longer tubes;
`R = C.middle L D out`, the recorded middle of the chord between the two cuts.

1. `protected_longer` (NOT part of the present request; it waits for the stroke comparisons).
   Says: on every set of records, the `Π`-mass of `B` is at most `M` times that of `B'`.
   Idea: only the tube test outside the last cut differs; compare the departure at the first cut and the
   arrival at the terminal cut, two-sided mass bounds, the lower one with the room given by the longer tube.
   Paper: first paragraph ("For Π use the same record kernel for both lengths ...").

2. `density_record`
   Says: on `B`, `Π`-almost surely, the density `p.density k x` is within a factor `M` of a measurable,
   finite, positive function `g` of the record `R x`.
   Idea: completions of one record differ only outside a fixed half-annulus that brackets all marks. The
   two probabilities of exit through the chord then differ by at most the probability of reaching a
   bounding semicircle before the real line, so the `D`'s (all at least 1) have bounded differences; the
   ordered-ratio terms are bounded above and away from zero.
   Paper: second paragraph ("For Q the ratios of T on completions of one record are uniformly bounded"),
   which uses `prop:signedavoidlaw`.

3. `redraw_record`
   Says: a set of records that is `Π`-null on `B` is also null for the redrawn chord `p.redraw k (shields w)`
   on `B`, for every `w` in `C.wTest p L D`. Only absolute continuity is asked, no uniform bound.
   Idea: given compatible shields, both chords start the recorded middle with the same box law; the rest
   of the record stays strictly between the shields, away from all changed boundaries and marks. In the
   slit chart take tubes with a common initial cap and a buffered crosscut beyond this stroke, and on a
   countable exhaustion by such tubes compare through the terminal cut.
   Paper: last paragraph ("Given compatible shields ..."), which uses `lem:separatingGaussian`. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Root11_4Compare
open IGBlueprint IGBlueprint.Lib.N11_4

def Admissible (p : Profile) (L : ℝ) (A : Scheme) : Prop :=
  (∀ e, (A e).valid p e L) ∧ ∀ e, Modelled (A e) p e L

def CompareStmt : Prop :=
  N11_1W → N11_3W →
  ∀ (k : ℝ), ordinary k → ∀ (p : Profile), p.valid → p.one = none →
    ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, Admissible p L A →
      ∃ (M D₀ : ℝ), 0 < M ∧ 40*L < D₀ ∧
        ∀ C : Copy A, C.compatible → ∀ D : ℝ, D₀ ≤ D → p.clearEnds (D-40*L) →
          C.compare p k L D M

/-! ### Pieces -/

theorem protected_longer (h1 : N11_1W) (h3 : N11_3W) (k : ℝ) (hk : ordinary k) (p : Profile)
    (hp : p.valid) (hw : p.one = none) :
    ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, Admissible p L A →
      ∃ M D₀ : ℝ, 0 < M ∧ 40*L < D₀ ∧
        ∀ C : Copy A, C.compatible → ∀ D : ℝ, D₀ ≤ D → p.clearEnds (D-40*L) → ∀ out,
          ∀ S : Set Curve, MeasurableSet S →
            p.reference k (C.mTest L D out false ∩ C.middle L D out ⁻¹' S) ≤
              ENNReal.ofReal M * p.reference k (C.mTest L D out true ∩ C.middle L D out ⁻¹' S) := by
  sorry

theorem density_record (k : ℝ) (hk : ordinary k) (p : Profile) (hp : p.valid) (hw : p.one = none) :
    ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, Admissible p L A →
      ∃ M D₀ : ℝ, 0 < M ∧ 40*L < D₀ ∧
        ∀ C : Copy A, C.compatible → ∀ D : ℝ, D₀ ≤ D → p.clearEnds (D-40*L) → ∀ out,
          ∃ g : Curve → ℝ≥0∞, Measurable g ∧ (∀ X, g X ≠ 0 ∧ g X ≠ ⊤) ∧
            ∀ᵐ x ∂p.reference k, x ∈ C.mTest L D out false →
              ENNReal.ofReal (p.density k x) ≤ ENNReal.ofReal M * g (C.middle L D out x) ∧
              g (C.middle L D out x) ≤ ENNReal.ofReal M * ENNReal.ofReal (p.density k x) := by
  sorry

theorem redraw_record (h1 : N11_1W) (h3 : N11_3W) (k : ℝ) (hk : ordinary k) (p : Profile)
    (hp : p.valid) (hw : p.one = none) :
    ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, Admissible p L A →
      ∃ D₀ : ℝ, 40*L < D₀ ∧
        ∀ C : Copy A, C.compatible → ∀ D : ℝ, D₀ ≤ D → p.clearEnds (D-40*L) → ∀ out,
          ∀ w ∈ C.wTest p L D, ∀ S : Set Curve, MeasurableSet S →
            p.reference k (C.mTest L D out false ∩ C.middle L D out ⁻¹' S) = 0 →
            p.redraw k (shields w) (C.mTest L D out false ∩ C.middle L D out ⁻¹' S) = 0 := by
  sorry

/-! ### The derivation -/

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

theorem compare_stmt : CompareStmt := by
  intro h1 h3 k hk p hp hw
  filter_upwards [protected_longer h1 h3 k hk p hp hw, density_record k hk p hp hw,
    redraw_record h1 h3 k hk p hp hw] with L hl hd hr
  intro A hA
  obtain ⟨M1, D1, m1, d1, f1⟩ := hl A hA
  obtain ⟨M2, D2, m2, d2, f2⟩ := hd A hA
  obtain ⟨D3, d3, f3⟩ := hr A hA
  have M0 : 0 < M2 * M1 * M2 := mul_pos (mul_pos m2 m1) m2
  refine ⟨M2 * M1 * M2, max D1 (max D2 D3), M0, d1.trans_le (le_max_left _ _),
    fun C hC D hD hc out => ?_⟩
  have e1 : D1 ≤ D := (le_max_left _ _).trans hD
  have e2 : D2 ≤ D := ((le_max_left _ _).trans (le_max_right _ _)).trans hD
  have e3 : D3 ≤ D := ((le_max_right _ _).trans (le_max_right _ _)).trans hD
  obtain ⟨g, hg, g0, dens⟩ := f2 C hC D e2 hc out
  have hZ : p.weighted k univ ≠ ⊤ := (Lib.N13_4Fin.weight_fin hk hp hw).ne
  have main := one_out hA.1 C out hZ m1 m2 (f1 C hC D e1 hc out) hg g0 dens le_rfl M0
  exact ⟨main.1, fun w hwT => main.2 w hwT (f3 C hC D e3 hc out w hwT)⟩

end IGBlueprint.Root11_4Compare

#print axioms IGBlueprint.Root11_4Compare.compare_stmt
