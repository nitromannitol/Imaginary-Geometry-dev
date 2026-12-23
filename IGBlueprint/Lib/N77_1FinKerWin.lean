import IGBlueprint.Lib.N77_1FinKerPath

/-!
# Node 77.1: the window laws are measurable in the coefficient

The field on a window is read from the ray and from the disk field at the time `-n`. The reading is measurable on the set of
fine rays, which need not be Borel; a measurable function on any set of points extends to a Borel function (`exists_ext`).
Hence the law of the coded ray and of the window field is measurable in the coefficient (`exists_win`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N77_1Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N20_0 IGBlueprint.Lib.N21_2Fin

/-- **A measurable function on any set of points extends to a Borel function.** -/
theorem exists_ext {X Z : Type} [MeasurableSpace X] [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z] (G : Set X)
    (f : X → Z) (hf : Measurable fun x : G => f x) : ∃ F : X → Z, Measurable F ∧ ∀ x ∈ G, F x = f x := by
  obtain ⟨F,hF,hFe⟩ := Measurable.exists_eq_measurable_comp (f := (Subtype.val : G → X)) hf
  exact ⟨F,hF,fun x hx => (congrFun hFe ⟨x,hx⟩).symm⟩

variable {q ρ : ℝ}

/-- The ray read from the record and the inward path at the time `s`. -/
def rayAt (s : ℝ) (y : PlaneRecord × DiskPair) : PlaneRay :=
  let t := rayGlue s (y.1,y.2.1)
  ⟨t.1,t.2.1,t.2.2⟩

theorem rayAt_base {e : PlaneRay} (he : FineRay e) (ρ s : ℝ) (k : DiskField) :
    rayAt s (e.record ρ s,(e.inward s,k)) = e := by
  unfold rayAt
  simp only [rayGlue_eq he ρ s]

/-- The fine points. -/
def fineSet (s : ℝ) : Set (ℝ × (PlaneRecord × DiskPair)) := {ω | FineRay (rayAt s ω.2)}

theorem meas_rayAt (s : ℝ) : Measurable fun ω : fineSet s => rayAt s ω.1.2 := by
  have h : Measurable fun ω : fineSet s => rayGlue s (ω.1.2.1,ω.1.2.2.1) :=
    (measurable_rayGlue s).comp ((measurable_fst.comp (measurable_snd.comp measurable_subtype_coe)).prodMk
      (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_subtype_coe))))
  refine measurable_comap_iff.2 (h.fst.prodMk (h.snd.fst.prodMk (h.snd.snd.prodMk (Measurable.prodMk ?_ ?_))))
  · rw [show (fun ω : fineSet s => decide (Continuous (rayAt s ω.1.2).U ∧ Continuous (rayAt s ω.1.2).η)) = fun _ => true from
      funext fun ω => decide_eq_true ⟨FineRay.contU ω.2,FineRay.contη ω.2⟩]
    exact measurable_const
  · rw [show (fun ω : fineSet s => decide (Continuous (rayAt s ω.1.2).X)) = fun _ => true from
      funext fun ω => decide_eq_true ω.2.2.1]
    exact measurable_const

theorem chartTerm_affine (q ρ β : ℝ) (e : PlaneRay) (s : ℝ) (z : ℂ) : e.chartTerm (sd q ρ β) s z =
    e.chartTerm (sd q ρ 0) s z + β*(e.chartTerm (sd q ρ 1) s z - e.chartTerm (sd q ρ 0) s z) := by
  simp only [PlaneRay.chartTerm]
  show (sd q ρ 0).a*_ - (sd q ρ 0).σ*_ + β*_ + β*s - π*(sd q ρ 0).σ = _
  show _ = (sd q ρ 0).a*_ - (sd q ρ 0).σ*_ + 0*_ + 0*s - π*(sd q ρ 0).σ +
    β*((sd q ρ 0).a*_ - (sd q ρ 0).σ*_ + 1*_ + 1*s - π*(sd q ρ 0).σ - ((sd q ρ 0).a*_ - (sd q ρ 0).σ*_ + 0*_ + 0*s - π*(sd q ρ 0).σ))
  ring

/-- The window field at one point. -/
def winAt (q ρ : ℝ) (n : ℕ) (ω : ℝ × (PlaneRecord × DiskPair)) : RayCode × Fld (farWin n) :=
  (encodeRay (rayAt (-(n:ℝ)) ω.2),winField (sd q ρ ω.1) n (rayAt (-(n:ℝ)) ω.2,ω.2.2.2))

theorem meas_chart (q ρ : ℝ) {Ω : Type} [MeasurableSpace Ω] {R : Ω → PlaneRay} (hR : Measurable R)
    (hg : ∀ ω, (R ω).generated) {b : Ω → ℝ} (hb : Measurable b) {s : ℝ} {z : ℂ} (hz : ∀ ω, z ∈ (R ω).exterior s) :
    Measurable fun ω => (R ω).chartTerm (sd q ρ (b ω)) s z := by
  have h0 := measurable_chartTerm_version hR hg (sd q ρ 0) hz
  have h1 := measurable_chartTerm_version hR hg (sd q ρ 1) hz
  exact (congrArg Measurable (funext fun ω => (chartTerm_affine q ρ (b ω) (R ω) s z).symm)).mp
    (h0.add (hb.mul (h1.sub h0)))

theorem meas_plane (q ρ : ℝ) {Ω : Type} [MeasurableSpace Ω] {R : Ω → PlaneRay} (hR : Measurable R)
    (hg : ∀ ω, (R ω).generated) {b : Ω → ℝ} (hb : Measurable b) {s : ℝ} {W : Window}
    (hW : ∀ ω, points W ⊆ (R ω).exterior s) :
    Measurable fun x : DiskField × Ω => planeField W (R x.2) (sd q ρ (b x.2)) s x.1 :=
  measurable_pullAdd_chartFamily (U := dWin) (V := W) (fun ω => (R ω).jCoord s)
    (fun ω => (R ω).chartTerm (sd q ρ (b ω)) s) (fun ω => jd (hg ω) (hW ω)) (fun ω => ji (hg ω) (hW ω))
    (fun ω => jm (hg ω) (hW ω)) (fun _ hz => measurable_jCoord_version hR hg fun ω => hW ω hz)
    (fun ω => contOn_chartTerm (hg ω) (sd q ρ (b ω)) (hW ω)) (fun _ hz => meas_chart q ρ hR hg hb fun ω => hW ω hz)

/-- The plane field with abstract readings. -/
theorem meas_read (q ρ : ℝ) {Ω : Type} [MeasurableSpace Ω] {R : Ω → PlaneRay} (hR : Measurable R)
    (hg : ∀ ω, (R ω).generated) {b : Ω → ℝ} (hb : Measurable b) {k : Ω → DiskField} (hk : Measurable k) {s : ℝ} {W : Window}
    (hW : ∀ ω, points W ⊆ (R ω).exterior s) (r : ℝ) :
    Measurable fun ω => canon r (planeField W (R ω) (sd q ρ (b ω)) s (k ω)) := by
  have h1 := meas_plane q ρ hR hg hb hW
  have h2 : Measurable fun ω => (k ω,ω) := hk.prodMk measurable_id
  have h3 := h1.comp h2
  exact (measurable_canon r).comp h3

theorem fine_gen {s : ℝ} (ω : fineSet s) : (rayAt s ω.1.2).generated := by
  have h : FineRay (rayAt s ω.1.2) := ω.2
  exact h.1

theorem meas_disk {s : ℝ} : Measurable fun ω : fineSet s => ω.1.2.2.2 :=
  measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_subtype_coe))

theorem meas_coef {s : ℝ} : Measurable fun ω : fineSet s => ω.1.1 := measurable_fst.comp measurable_subtype_coe

theorem meas_field (q ρ : ℝ) (n : ℕ) (r : ℝ) : Measurable fun ω : fineSet (-(n:ℝ)) =>
    canon r (planeField (farWin n) (rayAt (-(n:ℝ)) ω.1.2) (sd q ρ ω.1.1) (-(n:ℝ)) ω.1.2.2.2) :=
  meas_read q ρ (meas_rayAt (-(n:ℝ))) fine_gen meas_coef meas_disk (fun ω => farWin_subset n _ (fine_gen ω)) r

theorem winAt_eq (q ρ : ℝ) (n : ℕ) (ω : ℝ × (PlaneRecord × DiskPair)) :
    winAt q ρ n ω = (encodeRay (rayAt (-(n:ℝ)) ω.2),canon ((ρ+2)*lam q)
      (planeField (farWin n) (rayAt (-(n:ℝ)) ω.2) (sd q ρ ω.1) (-(n:ℝ)) ω.2.2.2)) := rfl

theorem meas_winAt (q ρ : ℝ) (n : ℕ) : Measurable fun ω : fineSet (-(n:ℝ)) => winAt q ρ n ω := by
  simp only [winAt_eq]
  exact Measurable.prodMk (measurable_encodeRay.comp (meas_rayAt _)) (meas_field q ρ n _)

/-! ### The base law -/

/-- The record at the time `s`, from the two paths. -/
def recUX (ρ s : ℝ) (x : (ℝ → ℝ) × (ℝ → ℝ)) : PlaneRecord := (⟨x.1,x.2,exteriorTipM x.1⟩ : PlaneRay).record ρ s

theorem meas_recUX (ρ s : ℝ) : Measurable (recUX ρ s) := by
  have hc : Measurable cis := by unfold cis; fun_prop
  have hU : ∀ t, Measurable fun x : (ℝ → ℝ) × (ℝ → ℝ) => x.1 t := fun t => (measurable_pi_apply t).comp measurable_fst
  have hX : ∀ t, Measurable fun x : (ℝ → ℝ) × (ℝ → ℝ) => x.2 t := fun t => (measurable_pi_apply t).comp measurable_snd
  have hw : Measurable fun x : (ℝ → ℝ) × (ℝ → ℝ) => -fracTurn (x.1 s) := (Complex.measurable_arg.comp (hc.comp (hU s))).neg
  exact measurable_const.prodMk ((Measurable.of_eval fun t => (hc.comp (hU _)).prodMk ((hX _).prodMk
    ((measurable_exteriorTipM _).comp measurable_fst))).prodMk ((N21_3.measurable_reciprocal ρ).comp (hw.prodMk (hw.sub (hX s)))))

/-- The base laws as one kernel. -/
def baseKer (F : DiskFam q ρ) (hq : 0 < q) (hρ : -2 < ρ) (s : ℝ) : Kernel ℝ (PlaneRecord × DiskPair) :=
  ((⟨rayUX q ρ,meas_rayUX hq hρ⟩ : Kernel ℝ ((ℝ → ℝ) × (ℝ → ℝ))).map (recUX ρ s)) ⊗ₖ
    F.K.comap (fun x : ℝ × PlaneRecord => (x.1,word x.2)) (measurable_fst.prodMk (measurable_word.comp measurable_snd))

theorem baseKer_eq (F : DiskFam q ρ) (hq : 0 < q) (hρ : -2 < ρ) (s β : ℝ) :
    baseKer F hq hρ s β = baseLaw (at' F.K β) (sd q ρ β) s := by
  have : Fact (sd q ρ β).good := ⟨sd_good hq hρ β⟩
  have hp : IsMarkovKernel (⟨rayUX q ρ,meas_rayUX hq hρ⟩ : Kernel ℝ ((ℝ → ℝ) × (ℝ → ℝ))) := ⟨prob_rayUX hq hρ⟩
  have hm := Kernel.IsMarkovKernel.map (⟨rayUX q ρ,meas_rayUX hq hρ⟩ : Kernel ℝ ((ℝ → ℝ) × (ℝ → ℝ))) (meas_recUX ρ s)
  have h1 : ((⟨rayUX q ρ,meas_rayUX hq hρ⟩ : Kernel ℝ ((ℝ → ℝ) × (ℝ → ℝ))).map (recUX ρ s)) β =
      (sd q ρ β).rayLaw.map fun e => e.record ρ s := by
    rw [Kernel.map_apply _ (meas_recUX ρ s)]
    show ((sd q ρ β).rayLaw.map fun e => (e.U,e.X)).map (recUX ρ s) = _
    rw [Measure.map_map (meas_recUX ρ s) (measurable_planeU.prodMk measurable_planeX)]
    refine Measure.map_congr ?_
    filter_upwards [ae_fine (sd_good hq hρ β)] with e he
    show (⟨e.U,e.X,exteriorTipM e.U⟩ : PlaneRay).record ρ s = _
    rw [exteriorTipM_eq_generated he.1]
  unfold baseKer
  rw [Kernel.compProd_apply_eq_compProd_sectR,h1]
  rfl

end IGBlueprint.Lib.N77_1Fin
