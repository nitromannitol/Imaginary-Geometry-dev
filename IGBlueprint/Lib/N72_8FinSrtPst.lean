import IGBlueprint.Lib.N72_0FinLtr
import IGBlueprint.Lib.N35_2FinLast

/-!
# Node 72.8, `StartStep`: the past at the full fusion

`rcd a x`: the time of the full fusion and the code of the path stopped there. `fld K p a x`: the field in the domain at this time. `exists_fus`: given `rcd` the later path
(one mark) and `fld` have the kernel of the word with one mark at its driver (35.2). `rand_std`: `rand_on` of 72.0 for variables which are measurable up to null sets.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_8Fin.Srt

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N24_2Fin IGBlueprint.Lib.N21_2Fin
open IGBlueprint.Lib.N21_1Pair (RadialCode decodeRadial measurable_decodeRadial recordCode measurable_recordCode)
open IGBlueprint.Lib.N72_0Fin.Loc
open IGBlueprint.Lib.N72_0Fin.Ltc (rg_ae)
open IGBlueprint.Lib.N27_3K8 (Ob)

variable {K C : ℝ} {p : Seed} {a : CircleWord}

/-- The past at the full fusion: its time and the code of the stopped path. -/
def rcd (a : CircleWord) (x : DiskPair) : ℝ≥0 × RadialCode := (x.1.fuseTime a, cod (x.1.fuseTime a) x.1)

/-- The driver at the time of the record. -/
def wat (z : ℝ≥0 × RadialCode) : ℝ := (radC (decodeRadial z.2)).W z.1

/-- The field in the domain at the full fusion. -/
def fld (K : ℝ) (p : Seed) (a : CircleWord) (x : DiskPair) : DiskField := x.1.rechart (a.strength K) (chi K) p.b (x.1.fuseTime a) x.2

theorem wat_meas : Measurable wat :=
  measurable_radC_W.comp (measurable_fst.prodMk (measurable_decodeRadial.comp measurable_snd))

theorem wat_rcd {x : DiskPair} (h : x.1 ∈ N21_3.Cset) (hl : x.1.life = ⊤) : wat (rcd a x) = x.1.W (x.1.fuseTime a) := by
  show (radC (decodeRadial (cod _ x.1))).W _ = _
  rw [decode_cod h hl, radC_of_mem (stp_cset _ h)]
  exact stp_W le_rfl _

/-- A kernel which sees only a real function of the record. -/
theorem given_rc {Ω X Y α : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace α] {P : Measure Ω} {F : Ω → X} {G : Ω → Y}
    {J : ℝ → Measure Y} (hJ : Measurable J) (hJp : ∀ w, IsProbabilityMeasure (J w)) {w : X → ℝ} {e : X → α} (he : Measurable e) {w' : α → ℝ} (hw' : Measurable w')
    (hG : Given P F G fun z => J (w z)) {Z : Ω → α} (hZ : ∀ᵐ x ∂P, Z x = e (F x)) (hw : ∀ᵐ x ∂P, w (F x) = w' (Z x)) : Given P Z G fun z => J (w' z) := by
  refine ⟨(he.comp_aemeasurable hG.1).congr (hZ.mono fun _ h => h.symm), hG.2.1, (hJ.comp hw').aemeasurable, ae_of_all _ fun _ => hJp _, fun A B hA hB => ?_⟩
  have e1 : P {ω | Z ω ∈ A ∧ G ω ∈ B} = P {ω | F ω ∈ e ⁻¹' A ∧ G ω ∈ B} := measure_congr (hZ.mono fun x hx => propext (by
    show Z x ∈ A ∧ _ ↔ e (F x) ∈ A ∧ _
    rw [hx]))
  have e2 : (F ⁻¹' (e ⁻¹' A) : Set Ω) =ᵐ[P] Z ⁻¹' A := hZ.mono fun x hx => propext (by
    show e (F x) ∈ A ↔ Z x ∈ A
    rw [hx])
  rw [e1, hG.2.2.2.2 _ _ (he hA) hB, Measure.restrict_congr_set e2]
  refine lintegral_congr_ae (ae_restrict_of_ae (hw.mono fun x hx => ?_))
  show J (w (F x)) B = J (w' (Z x)) B
  rw [hx]

theorem one_ord {ρ : ℝ} (hρ : -2 < ρ) (w : ℝ) : (CircleWord.one w w ρ).legal := by
  have := N35_2Fin.one_legal (w := w) (x := 0) (ρ := ρ) ⟨le_rfl, Real.two_pi_pos.le⟩ hρ
  rwa [add_zero] at this

theorem jn_meas {ρ : ℝ} (hK : 0 < K) (hρ : -2 < ρ) (b κ : ℝ) : Measurable fun w : ℝ => diskK K b κ (.one w w ρ) := by
  obtain ⟨L₀, hL₀, heq⟩ := (N35_2Fin.diskK_spec K b κ hK).1.1
  have : (fun w : ℝ => diskK K b κ (.one w w ρ)) = fun w => L₀ (.one w w ρ) := funext fun w => (heq (one_ord hρ w).1).symm
  rw [this]
  exact hL₀.comp (N35_2Fin.measurable_oneWord ρ)

/-- **The kernel at the full fusion**, on the codes. -/
theorem exists_fus (hp : p.sector K) (ha : a.legal) (hρ : -2 < a.total) (hρ' : a.total < avoid K) :
    ∃ F : Radial → Radial, (∀ᵐ x ∂diskK K p.b C a, (F x.1).W = (x.1.rest (x.1.fuseTime a)).W) ∧
      Given (diskK K p.b C a) (rcd a) (fun x => (F x.1, fld K p a x)) fun z => diskK K p.b (a.fusedConstant K C) (.one (wat z) (wat z) a.total) := by
  have hK : 0 < K := by linarith [hp.1]
  obtain ⟨-, F, -, hF, hG⟩ := N35_2Fin.last_fusion (C := C) (b := p.b) hK ha hρ hρ'
  refine ⟨F, hF.mono fun x hx => hx.2.1.symm, ?_⟩
  have hR := rg_ae (C := C) hp ha
  refine given_rc (J := fun w => diskK K p.b (a.fusedConstant K C) (.one w w a.total)) (jn_meas hK hρ _ _)
    (fun w => (N35_2Fin.diskK_spec K p.b _ hK).1.2 _ (one_ord hρ w).1) (w := fun z => z.2.2.w) (e := recordCode) measurable_recordCode wat_meas hG ?_ ?_
  · filter_upwards [hR] with x hx
    exact Prod.ext rfl (code_record hx.1 a _).symm
  · filter_upwards [hR] with x hx
    rw [wat_rcd hx.1 hx.2.1]; rfl

/-- **`rand_on` of 72.0** for variables which are measurable up to null sets. -/
theorem rand_std {Ω α : Type} [MeasurableSpace Ω] [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α] {P : Measure Ω} [IsProbabilityMeasure P] (hP : StdAe P)
    (hp : p.good) (hq : flowing p.q) {θ : ℝ} {B₁ O₁ B₂ O₂ : Window} {Z : Ω → α} {Φ : Ω → DiskField} {G : Ω → Fld O₂} (hGm : AEMeasurable G P) {D : α → Dat}
    (hK : Given P Z Φ fun z => gffLaw dWin (D z).m) (hD : ∀ᵐ x ∂P, (D (Z x)).Good dWin)
    (hr : ∀ᵐ x ∂P, O₂ ≤ (D (Z x)).V → G x = restrictField O₂ ((D (Z x)).image p (Φ x)))
    (h1 : Ob (.proper dWin 0) 0 B₁ O₁) (hB : closure (points B₁) ⊆ Metric.ball 0 1) {c₁ : Fld O₁ → RayPath} {c₂ : Fld O₂ → RayPath}
    (hc₁ : Reads p θ B₁ O₁ c₁) (hl₁ : ∀ φ, Ln p B₁ (rayDecode (c₁ φ))) (hc₂ : Reads p θ B₂ O₂ c₂) (hl₂ : ∀ φ, Ln p B₂ (rayDecode (c₂ φ)))
    (hE : ∀ v : ℂ, v.re < 0 → Measurable fun z => (D z).E v) :
    ∀ᵐ x ∂P, Ob (.proper (D (Z x)).V ((D (Z x)).mean p)) 0 B₂ O₂ →
      On (D (Z x)).E (rayDecode (c₁ (restrictField O₁ (Φ x)))).tipLog (rayDecode (c₂ (G x))).tipLog
        ((rayDecode (c₁ (restrictField O₁ (Φ x)))).exitTime B₁) ((rayDecode (c₂ (G x))).exitTime B₂) := by
  have i1 : StandardBorelSpace DiskField := LQGMetric.standardBorelSpace_distOn dWin
  have i2 : StandardBorelSpace (Fld O₂) := LQGMetric.standardBorelSpace_distOn O₂
  have i3 : Nonempty (α × (DiskField × Fld O₂)) := ⟨(Classical.arbitrary α, 0, 0)⟩
  let Θ : Ω → α × (DiskField × Fld O₂) := fun x => (Z x, Φ x, G x)
  have hΘ : AEMeasurable Θ P := hK.1.prodMk (hK.2.1.prodMk hGm)
  have e : P.map Θ = P.map (hΘ.mk Θ) := Measure.map_congr hΘ.ae_eq_mk
  have hQ : IsProbabilityMeasure (P.map Θ) := (Measure.isProbabilityMeasure_map_iff hΘ).2 inferInstance
  have tr : ∀ {A : α × (DiskField × Fld O₂) → Prop}, (∀ᵐ x ∂P, A (Θ x)) → ∀ᵐ y ∂P.map Θ, A y := fun {A} h => by
    rw [e]
    refine ae_map_of_ae' (p := A) hΘ.measurable_mk hP (stdAe_std _) ?_
    filter_upwards [h, hΘ.ae_eq_mk] with x x1 x2
    rwa [← x2]
  have g2 : Given (P.map Θ) Prod.fst (fun y => y.2.1) fun z => gffLaw dWin (D z).m := by
    rw [e]
    refine N21_1Pair.given_map_of_comp_ae hΘ.measurable_mk measurable_fst.aemeasurable (measurable_fst.comp measurable_snd).aemeasurable ?_
    refine N37_3K0.given_congrK0 (hΘ.ae_eq_mk.mono fun x hx => ?_) (hΘ.ae_eq_mk.mono fun x hx => ?_) hK
    · show (hΘ.mk Θ x).1 = Z x; rw [← hx]
    · show (hΘ.mk Θ x).2.1 = Φ x; rw [← hx]
  have key := rand_on (P := P.map Θ) hp hq (θ := θ) (U := dWin) (B₁ := B₁) (O₁ := O₁) (B₂ := B₂) (O₂ := O₂) (by rw [N72_0Fin.Vis.pD]; exact subset_rfl) measurable_fst
    (measurable_fst.comp measurable_snd) (G := fun y => y.2.2) (measurable_snd.comp measurable_snd) (D := D) g2
    (ae_map_of_ae' (p := fun z => (D z).Good dWin) measurable_fst (stdAe_std _) (stdAe_std _) (tr (A := fun y => (D y.1).Good dWin) hD))
    (tr (A := fun y => O₂ ≤ (D y.1).V → y.2.2 = restrictField O₂ ((D y.1).image p y.2.1)) hr) h1 hB hc₁ hl₁ hc₂ hl₂
    fun v hv => ((hE v hv).comp measurable_fst).aemeasurable
  exact ae_of_ae_map hΘ key

end IGBlueprint.Lib.N72_8Fin.Srt
