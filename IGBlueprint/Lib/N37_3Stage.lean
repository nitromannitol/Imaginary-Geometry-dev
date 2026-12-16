import IGBlueprint.Lib.N37_3G1
import IGBlueprint.Lib.StageLaw
import IGBlueprint.Lib.PathMeasurable
import InteractingSLE.Spec.Exist.StagedDet
import InteractingSLE.Spec.Exist.DetField
import InteractingSLE.Spec.Seal.Final

/-!
# Node 37.3, Core part 1: the measurable stage graph of the IG I coupling

* **The driver from the trace** (`driverOf`, `driverOf_eq`). The lifetime and the trace of a
  Loewner chain determine its driver before the lifetime by one Borel map: the hulls are the
  fillings of the trace, and the hulls determine the continuous driver. Leo's Lusin–Souslin left
  inverse `Exist.Staged.dInv` of the dyadic trace code does this on the Borel set `DSet` of
  driver codes; here it is stated for every driver continuous before the lifetime, started at `0`,
  with a generating trace. On stages: `stageDriver`, `stageDriver_eq`.
* **The stage graph** (`recovers_stage`): under the IG I coupling `coupled k w`, the stage is a
  measurable function of the field. Leo's Theorem 1.2 (`Seal.Final`) gives the lifetime and the
  trace; Leo's `Exist.exists_fieldDetermination` (Theorems 1.2 and 1.3 with the Lusin–Souslin
  inverse of the trace code on history codes) gives the driving and force paths before the
  lifetime. Freezing them at the lifetime (`StageLaw.mkDrive`) and regularizing the trace
  (`StageLaw.creg`) gives a stage that is continuous for every field (`stageOf`), equal to the
  coupled stage almost surely (`stageOf_eq`). The almost sure equality moves to the law through
  the measurable set `Agree` of pairs that agree at dyadic times, where both stages are continuous.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N37_3Stage

open IGBlueprint InteractingSLE.Sec2.Assembly

/-! ### Codes of a path killed at a time -/

theorem isOpen_lt_life (ζ : ℝ≥0∞) : IsOpen {s : ℝ≥0 | (s : ℝ≥0∞) < ζ} :=
  isOpen_lt ENNReal.continuous_coe continuous_const

/-- A code that agrees with `W` at the dyadic times before `ζ` decodes to `W` before `ζ`. -/
theorem dec_eq_of_agree {c : PCode} {W : ℝ≥0 → ℝ} {ζ : ℝ≥0∞}
    (hW : ContinuousOn W {t | (t : ℝ≥0∞) < ζ})
    (hc : ∀ n k, (dyad n k : ℝ≥0∞) < ζ → c n k = W (dyad n k)) {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < ζ) : dec c t = W t := by
  have hcw : ContinuousWithinAt W (Iic t) t :=
    ((hW t ht).continuousAt ((isOpen_lt_life ζ).mem_nhds ht)).continuousWithinAt
  rw [← dec_enc hcw]
  have e : (fun n => c n (flr n t)) = fun n => enc W n (flr n t) := funext fun n =>
    hc n _ (lt_of_le_of_lt (ENNReal.coe_le_coe.2 (dyad_flr_le n t)) ht)
  unfold dec
  rw [e]

/-- The dyadic code of `W` killed at `ζ`. -/
def killCode (ζ : ℝ≥0∞) (W : ℝ≥0 → ℝ) : PCode :=
  fun n k => if (dyad n k : ℝ≥0∞) < ζ then W (dyad n k) else 0

theorem killCode_of_lt {ζ : ℝ≥0∞} {W : ℝ≥0 → ℝ} {n k : ℕ} (h : (dyad n k : ℝ≥0∞) < ζ) :
    killCode ζ W n k = W (dyad n k) :=
  if_pos h

theorem uc_killCode {ζ : ℝ≥0∞} {W : ℝ≥0 → ℝ} (hW : ContinuousOn W {t | (t : ℝ≥0∞) < ζ})
    {T : ℝ≥0} (hT : (T : ℝ≥0∞) < ζ) : UC (killCode ζ W) T := by
  have hU : UC (enc W) T :=
    uc_enc (hW.mono fun s hs => lt_of_le_of_lt (ENNReal.coe_le_coe.2 hs) hT)
  intro m
  obtain ⟨N, hN⟩ := hU m
  refine ⟨N, fun n k n' k' h1 h2 h3 => ?_⟩
  rw [killCode_of_lt (lt_of_le_of_lt (ENNReal.coe_le_coe.2 h1) hT),
    killCode_of_lt (lt_of_le_of_lt (ENNReal.coe_le_coe.2 h2) hT)]
  exact hN n k n' k' h1 h2 h3

/-! ### The driver read off the trace -/

open InteractingSLE.Exist.Staged in
/-- **The driver read off the lifetime and the trace**: the decoded driving code of Leo's Borel
left inverse of the dyadic trace code. -/
def driverOf (o : ℝ≥0∞ × (ℝ≥0 → ℂ)) (t : ℝ≥0) : ℝ := dec (dInv (outCode o)).2 t

open InteractingSLE.Exist.Staged in
theorem measurable_driverOf : Measurable driverOf :=
  measurable_pi_iff.2 fun _ => measurable_dec.comp
    ((measurable_snd.comp (measurable_dInv.comp measurable_outCode)).prodMk measurable_const)

open InteractingSLE.Exist.Staged in
/-- **The driver from the trace.** A driver continuous before the lifetime `ζ`, started at `0`,
with a generating trace `η` on `[0, ζ]`, is read off `(ζ, η)` by the Borel map `driverOf` at every
time before `ζ`. -/
theorem driverOf_eq {W : ℝ≥0 → ℝ} {ζ : ℝ≥0∞} {η : ℝ≥0 → ℂ}
    (hW : ContinuousOn W {t | (t : ℝ≥0∞) < ζ}) (hW0 : W 0 = 0)
    (hη : InteractingSLE.IsGeneratingTrace W ζ η) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < ζ) :
    driverOf (ζ, η) t = W t := by
  set z : DCode := (ζ, killCode ζ W) with hz
  have hdec : ∀ s : ℝ≥0, (s : ℝ≥0∞) < ζ → dec z.2 s = W s := fun s hs =>
    dec_eq_of_agree hW (fun n k h => killCode_of_lt h) hs
  have hdc : ContinuousOn (dec z.2) {s : ℝ≥0 | (s : ℝ≥0∞) < ζ} :=
    hW.congr fun s hs => hdec s hs
  have hpos : (0 : ℝ≥0∞) < ζ := lt_of_le_of_lt zero_le ht
  have hd0 : dec z.2 0 = 0 := by
    rw [hdec 0 (by simpa using hpos)]
    exact hW0
  have hηz : InteractingSLE.IsGeneratingTrace (dec z.2) ζ η :=
    InteractingSLE.Sec7.IsGeneratingTrace.congr_lt hη hdec
  have hmem : z ∈ DSet := by
    refine ⟨fun n k h => uc_killCode hW h, fun n k h => ?_, fun n k h => if_neg h,
      fun n k h => ?_⟩
    · show killCode ζ W n k = 0
      unfold killCode
      split_ifs
      · rw [h]
        exact hW0
      · rfl
    · have hc : ContinuousOn (dec z.2)
          {s : ℝ≥0 | (s : ℝ≥0∞) < ((dyad n k : ℝ≥0) : ℝ≥0∞)} :=
        hdc.mono fun s hs => lt_trans hs h
      have hlim : 0 < ((dyad n k : ℝ≥0) : ℝ≥0∞) → ((dyad n k : ℝ≥0) : ℝ≥0∞) < ⊤ →
          ∃ w₀ : ℝ, Tendsto (dec z.2) (𝓝[<] ((dyad n k : ℝ≥0) : ℝ≥0∞).toNNReal) (𝓝 w₀) :=
        fun _ _ => by
          refine ⟨dec z.2 (dyad n k), ?_⟩
          rw [ENNReal.toNNReal_coe]
          exact ((hdc _ h).continuousAt ((isOpen_lt_life ζ).mem_nhds h)).tendsto.mono_left
            nhdsWithin_le_nhds
      exact (InteractingSLE.Sec7.RandRestart.mem_traceSet_iff hc hd0 hlim).2
        ⟨η, ⟨hηz.1, hηz.2.1.mono fun _ hs => le_trans hs h.le,
          fun s hs => hηz.2.2 s (lt_of_lt_of_le hs h.le)⟩,
          fun h' => absurd h' ENNReal.coe_ne_top⟩
  have htr : dTrace z = outCode (ζ, η) := by
    refine Prod.ext rfl (funext fun n => funext fun k => ?_)
    simp only [dTrace, outCode]
    split_ifs with h
    · exact InteractingSLE.LP.traceAt_eq_of_isGeneratingTrace hηz hdc hd0 h
    · rfl
  have hinv : dInv (outCode (ζ, η)) = z := by
    rw [← htr]
    exact dInv_dTrace hmem
  unfold driverOf
  rw [hinv]
  exact hdec t ht

/-! ### Frozen paths -/

/-- A continuous path frozen at `T` is the frozen path of any path that agrees with it before
`T`. -/
theorem frzPath_of_frozen {x₀ : ℝ} {T : ℝ≥0∞} {f g : ℝ≥0 → ℝ} (hg : Continuous g)
    (hfr : ∀ t : ℝ≥0, T ≤ t → g t = g T.toNNReal) (h0 : T = 0 → g 0 = x₀)
    (hfg : ∀ t : ℝ≥0, (t : ℝ≥0∞) < T → f t = g t) : StageLaw.frzPath x₀ T f = g := by
  have hv : StageLaw.frzVal x₀ T f = g := by
    funext t
    by_cases hT0 : T = 0
    · subst hT0
      rw [StageLaw.frzVal, if_pos rfl, hfr t zero_le, ENNReal.toNNReal_zero]
      exact (h0 rfl).symm
    by_cases ht : (t : ℝ≥0∞) < T
    · rw [StageLaw.frzVal, if_neg hT0, if_pos ht]
      exact hfg t ht
    · have hle : T ≤ t := not_lt.1 ht
      have htop : T ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hle
      have hx : 0 < T.toNNReal := ENNReal.toNNReal_pos hT0 htop
      rw [StageLaw.frzVal, if_neg hT0, if_neg ht, hfr t hle]
      unfold StageLaw.endVal
      have e : (fun n => f (StageLaw.dB n T.toNNReal)) = fun n => g (StageLaw.dB n T.toNNReal) :=
        funext fun n => hfg _ (StageLaw.dB_lt_of_ne hT0 n)
      rw [e]
      exact ((hg.tendsto _).comp ((StageLaw.tendsto_dB hx).mono_right
        nhdsWithin_le_nhds)).limUnder_eq
  rw [StageLaw.frzPath, hv]
  exact StageLaw.reg_eq hg

theorem measurable_frzPath' {α : Type*} [MeasurableSpace α] (x₀ : ℝ) {T : α → ℝ≥0∞}
    {f : α → ℝ≥0 → ℝ} (hT : Measurable T) (hf : Measurable f) :
    Measurable fun a => StageLaw.frzPath x₀ (T a) (f a) :=
  StageLaw.measurable_reg (X := fun u a => StageLaw.frzVal x₀ (T a) (f a) u) fun s =>
    (StageLaw.measurable_frzVal x₀ s).comp (hT.prodMk hf)

/-! ### Measurable readings of a stage -/

/-- The continuity recorded by the drive. -/
def DriveCont (a : Stage) : Prop := Continuous a.W ∧ ∀ s i, Continuous (a.V s i)

theorem measurable_dobs : Measurable fun a : Stage =>
    (a.W, a.V, a.life, decide (Continuous a.W ∧ ∀ s i, Continuous (a.V s i))) := by
  have hS : Measurable (fun a : Stage => (a.toDrive, a.η, decide (Continuous a.η))) :=
    comap_measurable _
  have hDr : Measurable (fun d : Drive =>
      (d.W, d.V, d.life, decide (Continuous d.W ∧ ∀ s i, Continuous (d.V s i)))) :=
    comap_measurable _
  exact hDr.comp (measurable_fst.comp hS)

theorem measurable_W_at (t : ℝ≥0) : Measurable fun a : Stage => a.W t :=
  (measurable_pi_apply t).comp (measurable_fst.comp measurable_dobs)

theorem measurable_V_at (s : Side) (i : ℕ) (t : ℝ≥0) : Measurable fun a : Stage => a.V s i t :=
  have hV : Measurable fun a : Stage => a.V := measurable_fst.comp (measurable_snd.comp measurable_dobs)
  measurable_pi_iff.1 (measurable_pi_iff.1 (measurable_pi_iff.1 hV s) i) t

theorem measurableSet_driveCont : MeasurableSet {a : Stage | DriveCont a} := by
  have hf : Measurable fun a : Stage => decide (Continuous a.W ∧ ∀ s i, Continuous (a.V s i)) :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_dobs))
  have e : {a : Stage | DriveCont a} =
      (fun a : Stage => decide (Continuous a.W ∧ ∀ s i, Continuous (a.V s i))) ⁻¹' {true} := by
    ext a
    simp [DriveCont]
  rw [e]
  exact hf (measurableSet_singleton true)

/-! ### Agreement at dyadic times -/

/-- Two continuous paths that agree at the dyadic times are equal. -/
theorem eq_of_dyad {f g : ℝ≥0 → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ n k, f (dyad n k) = g (dyad n k)) : f = g :=
  calc f = dec (enc f) := (InteractingSLE.Sec2.Assembly2.dec_enc_of_continuous hf).symm
    _ = dec (enc g) := by
      congr 1
      funext n k
      exact h n k
    _ = g := InteractingSLE.Sec2.Assembly2.dec_enc_of_continuous hg

theorem eq_of_dyad_complex {f g : ℝ≥0 → ℂ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ n k, f (dyad n k) = g (dyad n k)) : f = g := by
  have h1 := eq_of_dyad (Complex.continuous_re.comp hf) (Complex.continuous_re.comp hg)
    fun n k => congrArg Complex.re (h n k)
  have h2 := eq_of_dyad (Complex.continuous_im.comp hf) (Complex.continuous_im.comp hg)
    fun n k => congrArg Complex.im (h n k)
  funext t
  exact Complex.ext (congrFun h1 t) (congrFun h2 t)

theorem stage_ext {a b : Stage} (hW : a.W = b.W) (hV : a.V = b.V) (hl : a.life = b.life)
    (hη : a.η = b.η) : a = b := by
  obtain ⟨⟨W, V, l⟩, η⟩ := a
  obtain ⟨⟨W', V', l'⟩, η'⟩ := b
  dsimp only at hW hV hl hη
  subst hW hV hl hη
  rfl

/-- Pairs whose stage is continuous and agrees with `G` of the field at the dyadic times. -/
def Agree (G : HField → Stage) : Set (Stage × HField) :=
  {a | DriveCont a.1} ∩ {a | Continuous a.1.η} ∩ {a | a.1.life = (G a.2).life} ∩
    (⋂ n, ⋂ k, {a | a.1.W (dyad n k) = (G a.2).W (dyad n k)}) ∩
    (⋂ i, ⋂ n, ⋂ k, {a | a.1.V .left i (dyad n k) = (G a.2).V .left i (dyad n k)}) ∩
    (⋂ i, ⋂ n, ⋂ k, {a | a.1.V .right i (dyad n k) = (G a.2).V .right i (dyad n k)}) ∩
    (⋂ n, ⋂ k, {a | a.1.η (dyad n k) = (G a.2).η (dyad n k)})

theorem measurableSet_agree {G : HField → Stage} (hG : Measurable G) :
    MeasurableSet (Agree G) := by
  have h1 : Measurable fun a : Stage × HField => a.1 := measurable_fst
  have h2 : Measurable fun a : Stage × HField => G a.2 := hG.comp measurable_snd
  refine ((((((measurableSet_driveCont.preimage h1).inter
    (PathMeasurable.measurableSet_cont.preimage h1)).inter
    (measurableSet_eq_fun (PathMeasurable.measurable_life.comp h1)
      (PathMeasurable.measurable_life.comp h2))).inter ?_).inter ?_).inter ?_).inter ?_
  · exact MeasurableSet.iInter fun n => MeasurableSet.iInter fun k =>
      measurableSet_eq_fun ((measurable_W_at _).comp h1) ((measurable_W_at _).comp h2)
  · exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun n => MeasurableSet.iInter fun k =>
      measurableSet_eq_fun ((measurable_V_at _ _ _).comp h1) ((measurable_V_at _ _ _).comp h2)
  · exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun n => MeasurableSet.iInter fun k =>
      measurableSet_eq_fun ((measurable_V_at _ _ _).comp h1) ((measurable_V_at _ _ _).comp h2)
  · exact MeasurableSet.iInter fun n => MeasurableSet.iInter fun k =>
      measurableSet_eq_fun ((PathMeasurable.measurable_eta_at _).comp h1)
        ((PathMeasurable.measurable_eta_at _).comp h2)

theorem mem_agree_self {G : HField → Stage} (hc : ∀ g, DriveCont (G g) ∧ Continuous (G g).η)
    (g : HField) : (G g, g) ∈ Agree G := by
  refine ⟨⟨⟨⟨⟨⟨(hc g).1, (hc g).2⟩, rfl⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> simp

theorem eq_of_mem_agree {G : HField → Stage} (hc : ∀ g, DriveCont (G g) ∧ Continuous (G g).η)
    {a : Stage × HField} (ha : a ∈ Agree G) : G a.2 = a.1 := by
  obtain ⟨⟨⟨⟨⟨⟨hD, hη⟩, hl⟩, hW⟩, hL⟩, hR⟩, hE⟩ := ha
  simp only [mem_iInter, mem_setOf_eq] at hW hL hR hE
  obtain ⟨hDG, hηG⟩ := hc a.2
  refine stage_ext (eq_of_dyad hDG.1 hD.1 fun n k => (hW n k).symm) ?_ hl.symm
    (eq_of_dyad_complex hηG hη fun n k => (hE n k).symm)
  funext s i
  cases s
  · exact eq_of_dyad (hDG.2 _ i) (hD.2 _ i) fun n k => (hL i n k).symm
  · exact eq_of_dyad (hDG.2 _ i) (hD.2 _ i) fun n k => (hR i n k).symm

/-! ### The stage read off the field -/

variable {w : Word}

/-- **The stage read off the field**: the driving and force paths of the history code `Ψ`
frozen at its lifetime, and the regularized trace of `Φ`. Continuous for every field. -/
def stageOf (w : Word) (Ψ : HField → XCode w.left.length w.right.length)
    (Φ : HField → ℝ≥0∞ × (ℝ≥0 → ℂ)) (g : HField) : Stage :=
  { toDrive := StageLaw.driveOf w (fun t g => cw (Ψ g) t) (fun i t g => cvL (Ψ g) i t)
      (fun j t g => cvR (Ψ g) j t) (fun g => cζ (Ψ g)) g
    η := StageLaw.creg (Φ g).2 }

theorem stageOf_cont (Ψ : HField → XCode w.left.length w.right.length)
    (Φ : HField → ℝ≥0∞ × (ℝ≥0 → ℂ)) (g : HField) :
    DriveCont (stageOf w Ψ Φ g) ∧ Continuous (stageOf w Ψ Φ g).η :=
  ⟨StageLaw.continuous_driveOf g, StageLaw.continuous_creg _⟩

theorem measurable_stageOf {Ψ : HField → XCode w.left.length w.right.length}
    {Φ : HField → ℝ≥0∞ × (ℝ≥0 → ℂ)} (hΨ : Measurable Ψ) (hΦ : Measurable Φ) :
    Measurable (stageOf w Ψ Φ) := by
  have hζ : Measurable fun g => cζ (Ψ g) := measurable_cζ.comp hΨ
  have hw : Measurable fun g => cw (Ψ g) := measurable_pi_iff.2 fun t =>
    measurable_dec.comp ((measurable_code_w.comp hΨ).prodMk measurable_const)
  have hL : ∀ i, Measurable fun g => cvL (Ψ g) i := fun i => measurable_pi_iff.2 fun t =>
    measurable_dec.comp (((measurable_code_vL i).comp hΨ).prodMk measurable_const)
  have hR : ∀ j, Measurable fun g => cvR (Ψ g) j := fun j => measurable_pi_iff.2 fun t =>
    measurable_dec.comp (((measurable_code_vR j).comp hΨ).prodMk measurable_const)
  have hW : Measurable fun g => (stageOf w Ψ Φ g).W := measurable_frzPath' 0 hζ hw
  have hV : Measurable fun g => (stageOf w Ψ Φ g).V := by
    refine measurable_pi_iff.2 fun s => measurable_pi_iff.2 fun i => ?_
    cases s
    · by_cases hi : i < w.left.length
      · simp only [stageOf, StageLaw.driveOf, StageLaw.mkDrive, StageLaw.mkV, dif_pos hi]
        exact measurable_frzPath' _ hζ (hL ⟨i, hi⟩)
      · simp only [stageOf, StageLaw.driveOf, StageLaw.mkDrive, StageLaw.mkV, dif_neg hi]
        exact measurable_const
    · by_cases hi : i < w.right.length
      · simp only [stageOf, StageLaw.driveOf, StageLaw.mkDrive, StageLaw.mkV, dif_pos hi]
        exact measurable_frzPath' _ hζ (hR ⟨i, hi⟩)
      · simp only [stageOf, StageLaw.driveOf, StageLaw.mkDrive, StageLaw.mkV, dif_neg hi]
        exact measurable_const
  have hη : Measurable fun g => (stageOf w Ψ Φ g).η :=
    StageLaw.measurable_creg (X := fun u g => (Φ g).2 u) fun s =>
      (measurable_pi_apply s).comp (measurable_snd.comp hΦ)
  have hD : Measurable fun g => (stageOf w Ψ Φ g).toDrive := by
    have hdec : Measurable fun g => decide (Continuous (stageOf w Ψ Φ g).W ∧
        ∀ s i, Continuous ((stageOf w Ψ Φ g).V s i)) := by
      have e : (fun g => decide (Continuous (stageOf w Ψ Φ g).W ∧
          ∀ s i, Continuous ((stageOf w Ψ Φ g).V s i))) = fun _ => true :=
        funext fun g => decide_eq_true (stageOf_cont Ψ Φ g).1
      rw [e]
      exact measurable_const
    exact StageLaw.measurable_of_comap (hW.prodMk (hV.prodMk (hζ.prodMk hdec)))
  have hfl : Measurable fun g => decide (Continuous (stageOf w Ψ Φ g).η) := by
    have e : (fun g => decide (Continuous (stageOf w Ψ Φ g).η)) = fun _ => true :=
      funext fun g => decide_eq_true (stageOf_cont Ψ Φ g).2
    rw [e]
    exact measurable_const
  exact StageLaw.measurable_of_comap (hD.prodMk (hη.prodMk hfl))

/-- A trace frozen at the lifetime is its own stopped trace. -/
theorem eta_min {a : Stage} (hg : a.generated) (t : ℝ≥0) :
    a.η (min (t : ℝ≥0∞) a.life).toNNReal = a.η t := by
  rcases le_total (t : ℝ≥0∞) a.life with h | h
  · rw [min_eq_left h, ENNReal.toNNReal_coe]
  · rw [min_eq_right h, hg.2.2.1 t h]

/-- **The stage read off the field is the stage**, for a frozen generated stage whose paths
start at the marks, when `Φ` reads its trace and `Ψ` its paths before the lifetime. -/
theorem stageOf_eq {Ψ : HField → XCode w.left.length w.right.length}
    {Φ : HField → ℝ≥0∞ × (ℝ≥0 → ℂ)} {a : Stage} {g : HField} (hfr : a.toDrive.frozen w)
    (hgen : a.generated) (h0W : a.W 0 = 0) (h0L : ∀ i, a.toDrive.left w i 0 = w.xL i)
    (h0R : ∀ j, a.toDrive.right w j 0 = w.xR j)
    (hΦ : ∀ t, (Φ g).2 t = a.η (min (t : ℝ≥0∞) a.life).toNNReal)
    (hΨ : cζ (Ψ g) = a.life ∧ ∀ t : ℝ≥0, (t : ℝ≥0∞) < a.life →
      cw (Ψ g) t = a.W t ∧ (∀ i, cvL (Ψ g) i t = a.toDrive.left w i t) ∧
        ∀ j, cvR (Ψ g) j t = a.toDrive.right w j t) :
    stageOf w Ψ Φ g = a := by
  obtain ⟨hl, hΨt⟩ := hΨ
  refine stage_ext ?_ ?_ hl ?_
  · show StageLaw.frzPath 0 (cζ (Ψ g)) (fun t => cw (Ψ g) t) = a.W
    rw [hl]
    exact frzPath_of_frozen hfr.1 (fun t ht => (hfr.2.2.2 t ht).1) (fun _ => h0W)
      fun t ht => (hΨt t ht).1
  · funext s i
    cases s
    · show StageLaw.mkV w (cζ (Ψ g)) (fun i t => cvL (Ψ g) i t) (fun j t => cvR (Ψ g) j t)
        .left i = a.V .left i
      by_cases hi : i < w.left.length
      · simp only [StageLaw.mkV, dif_pos hi]
        rw [hl]
        exact frzPath_of_frozen (hfr.2.1 _ i) (fun t ht => (hfr.2.2.2 t ht).2 _ i)
          (fun _ => h0L ⟨i, hi⟩) fun t ht => (hΨt t ht).2.1 ⟨i, hi⟩
      · simp only [StageLaw.mkV, dif_neg hi]
        have hlen : (w.atSide .left).length ≤ i := by
          simp only [Word.atSide, Side.select, if_true]
          omega
        rw [hfr.2.2.1 _ i hlen]
        rfl
    · show StageLaw.mkV w (cζ (Ψ g)) (fun i t => cvL (Ψ g) i t) (fun j t => cvR (Ψ g) j t)
        .right i = a.V .right i
      by_cases hi : i < w.right.length
      · simp only [StageLaw.mkV, dif_pos hi]
        rw [hl]
        exact frzPath_of_frozen (hfr.2.1 _ i) (fun t ht => (hfr.2.2.2 t ht).2 _ i)
          (fun _ => h0R ⟨i, hi⟩) fun t ht => (hΨt t ht).2.2 ⟨i, hi⟩
      · simp only [StageLaw.mkV, dif_neg hi]
        have hlen : (w.atSide .right).length ≤ i := by
          simp only [Word.atSide, Side.select, reduceCtorEq, if_false]
          omega
        rw [hfr.2.2.1 _ i hlen]
        rfl
  · show StageLaw.creg (Φ g).2 = a.η
    have e : (Φ g).2 = fun t : ℝ≥0 => a.η (min (t : ℝ≥0∞) a.life).toNNReal := funext hΦ
    rw [e, StageLaw.creg_eq (InteractingSLE.Exist.continuous_trace_min hgen.1.2.1)]
    funext t
    exact eta_min hgen t

/-! ### The stage graph of the IG I coupling -/

/-- Leo's Theorem 1.2 as the named input of `Exist.exists_fieldDetermination`. -/
theorem theorem12 : InteractingSLE.Exist.Theorem12Statement.{0} := by
  intro κ hκ nL nR xL xR ρL ρR hF Ω mΩ P _ 𝓕 W VL VR B ζ hh hC
  exact InteractingSLE.Seal.Final.exists_measurable_lifetime_trace_eq_comp_field hκ hF hC

/-- Leo's Theorem 1.3 as the named input of `Exist.exists_fieldDetermination`. -/
theorem theorem13 : InteractingSLE.Exist.Theorem13Statement.{0} := by
  intro a ha nL nR xL xR ρL ρR hF Ω mΩ P _ 𝓕 W VL VR B ζ hE
  exact InteractingSLE.Seal.Final.IsIntegratedSLEEvolution_ae_exists_isGeneratingTrace ha hF hE

/-- **The measurable stage graph of a coupled law.** Under a law of the IG I coupling the stage is
a measurable function of the field. -/
theorem exists_stageGraph_of {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered)
    {μ : Measure (Stage × HField)} (hμ : IsCoupledLaw k w μ) :
    ∃ G : HField → Stage, Measurable G ∧ ∀ᵐ a ∂μ, G a.2 = a.1 := by
  obtain ⟨e, X, h, ⟨-, ⟨F, B, hP, hC, -⟩, hae⟩, hXh, hlaw⟩ := hμ
  have := hP
  obtain ⟨Φ, hΦm, hΦ⟩ :=
    InteractingSLE.Seal.Final.exists_measurable_lifetime_trace_eq_comp_field hk hw hC
  obtain ⟨Ψ, S, ηf, hΨm, hS, hΨ, hSg⟩ :=
    InteractingSLE.Exist.exists_fieldDetermination theorem12 theorem13 hk hw hC
  have hpath := hC.1.2.2.2.2
  have hω : ∀ᵐ ω ∂e.law, stageOf w Ψ Φ (h ω) = X ω := by
    filter_upwards [hae, hΦ, hΨ, hpath] with ω hA hB hD hE
    exact stageOf_eq hA.1 hA.2 hE.1 hE.2.1 hE.2.2.1 (fun t => hB.2 (X ω).η hA.2.1 t)
      ⟨hD.2.1, hD.2.2⟩
  have hG : Measurable (stageOf w Ψ Φ) := measurable_stageOf hΨm hΦm
  refine ⟨stageOf w Ψ Φ, hG, ?_⟩
  rw [← hlaw]
  have hT : ∀ᵐ a ∂e.law.map fun ω => (X ω, h ω), a ∈ Agree (stageOf w Ψ Φ) := by
    refine (ae_map_iff hXh (measurableSet_agree hG)).2 ?_
    filter_upwards [hω] with ω hω
    rw [← hω]
    exact mem_agree_self (stageOf_cont Ψ Φ) (h ω)
  exact hT.mono fun a ha => eq_of_mem_agree (stageOf_cont Ψ Φ) ha

/-- A law of the IG I coupling recovers the stage from the field. -/
theorem recovers_stage_of {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered)
    {μ : Measure (Stage × HField)} (hμ : IsCoupledLaw k w μ) : Recovers μ Prod.snd Prod.fst := by
  obtain ⟨G, hG, hae⟩ := exists_stageGraph_of hk hw hμ
  exact ⟨measurable_snd.aemeasurable, G, hG, hae⟩

/-- **The measurable stage graph** of `coupled k w` (its existence is node 2.3). -/
theorem exists_stageGraph {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) :
    ∃ G : HField → Stage, Measurable G ∧ ∀ᵐ a ∂coupled k w, G a.2 = a.1 :=
  exists_stageGraph_of hk hw (N37_3.coupled_spec hk hw)

/-- **Core, part 1: the coupled law recovers the stage from the field.** -/
theorem recovers_stage {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) :
    Recovers (coupled k w) Prod.snd Prod.fst :=
  recovers_stage_of hk hw (N37_3.coupled_spec hk hw)

/-! ### The driver read off a stage -/

/-- The driver read off the lifetime and the trace of a stage, frozen at the lifetime. -/
def stageDriver (a : Stage) : ℝ≥0 → ℝ := StageLaw.frzPath 0 a.life (driverOf (a.life, a.η))

theorem measurable_stageDriver : Measurable stageDriver :=
  measurable_frzPath' 0 PathMeasurable.measurable_life
    (measurable_driverOf.comp (PathMeasurable.measurable_life.prodMk PathMeasurable.measurable_eta))

/-- **The driver of a frozen generated stage started at `0` is read off its trace.** -/
theorem stageDriver_eq {a : Stage} (hfr : a.toDrive.frozen w) (hgen : a.generated)
    (h0W : a.W 0 = 0) : stageDriver a = a.W :=
  frzPath_of_frozen hfr.1 (fun t ht => (hfr.2.2.2 t ht).1) (fun _ => h0W) fun _ ht =>
    driverOf_eq hfr.1.continuousOn h0W hgen.1 ht

end IGBlueprint.Lib.N37_3Stage
