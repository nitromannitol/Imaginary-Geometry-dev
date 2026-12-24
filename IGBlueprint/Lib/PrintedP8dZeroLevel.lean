import IGBlueprint.Lib.PrintedP8dStopState
import IGBlueprint.Lib.N22_1Factor
import IGBlueprint.Lib.N22_1FinCore
import IGBlueprint.Lib.N25_6FinLate
import IGBlueprint.Lib.N30_1ClockConsistency

/-!
# IG IV, Theorem 1.7: one level of the exhaustion for the stopped line from `0`

In a proper domain the line from `0` of the field `h`, with mean `m`, is the maximal ray. A stopping time `τ` of
the whole line, cut off at the exit of the `n`-th window of the exhaustion, is a stopping time of the exit ray
of that window, so the exit prescription splits the field there.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV.P8d

open IGBlueprint IGBlueprint.Lib

/-- What is known of the maximal ray at the time `s`. -/
def pastAt (V : Window) (γ : Ray) (s : ℝ) : Curve × ℂ :=
  ((Ray.atClock V γ s).prefixTo s, Ray.logPath V γ s)

/-- A proper domain, a line from `0` and a stopping time of it. -/
structure LineData (p : Seed) (V : Window) (m : ℂ → ℝ) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (γ : Ω → Ray) (h : Ω → Fld V) (τ : Ω → ℝ) : Prop where
  good : p.good
  lt_four : p.q < 4
  proper : properData V m
  law : HasLawOn P (fun x => (γ x, h x)) (maximal p V m)
  stop : RecordStop P (fun x s => pastAt V (γ x) s) τ
  live : ∀ᵐ x ∂P, Ray.live V (γ x) (τ x)

/-- The state of a ray at a chosen time. -/
def stateOf {V : Window} (t : PlaneRay → ℝ) (y : ExitPair V) : ℝ × PlaneRay := (t y.1, y.1.absolute (t y.1))

/-- The splitting at the `n`-th level. -/
structure LevelSplit (p : Seed) (V : Window) (m : ℂ → ℝ) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (γ : Ω → Ray) (h : Ω → Fld V) (τ : Ω → ℝ) (n : ℕ) where
  time : PlaneRay → ℝ
  mean : ExitPair V → Fld V
  recover : Curve → ℝ × PlaneRay
  factor : ℝ × PlaneRay → Fld V
  measurable_time : Measurable time
  measurable_recover : Measurable recover
  measurable_factor : Measurable factor
  law : HasLawOn P (fun x => (γ x n, h x)) (exitJoint p m (exhauster V n) V)
  reg : ∀ᵐ y ∂exitJoint p m (exhauster V n) V, ExitReg p (exhauster V n) y.1
  grounded : ∀ᵐ y ∂exitJoint p m (exhauster V n) V, y.1.grounded p m (time y.1) (mean y)
  green : GreenGiven (exitJoint p m (exhauster V n) V)
    (readSigma (exitJoint p m (exhauster V n) V) (stateOf time)) Prod.snd mean
    (fun y => points V \ y.1.trace (time y.1))
  state_aem : AEMeasurable (stateOf (V := V) time) (exitJoint p m (exhauster V n) V)
  mean_eq : ∀ᵐ y ∂exitJoint p m (exhauster V n) V, mean y = factor (stateOf time y)
  cexp : ∀ φ : Test V, ∃ r : ℝ × PlaneRay → ℂ, Measurable r ∧
    condExp (readSigma (exitJoint p m (exhauster V n) V) (stateOf time)) (exitJoint p m (exhauster V n) V)
      (fun y => cis (y.2 φ)) =ᵐ[exitJoint p m (exhauster V n) V] fun y => r (stateOf time y)
  time_eq : ∀ᵐ x ∂P, time (γ x n) = min (τ x) (Ray.endTime V (γ x) n)
  recover_eq : ∀ᵐ x ∂P, recover ((γ x n).prefixTo (time (γ x n))) = (time (γ x n), (γ x n).noLift (time (γ x n)))

section
variable {p : Seed} {V : Window} {m : ℂ → ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {γ : Ω → Ray} {h : Ω → Fld V} {τ : Ω → ℝ}

theorem frozen22 : Lib.N25_6Fin.Frozen22_1 := @IGBlueprint.n22_1

theorem LineData.walks (d : LineData p V m P γ h τ) : ∀ᵐ x ∂P, Lib.N25_6Fin.Walks V (γ x) := by
  have h1 := Lib.N25_6Fin.ae_walks frozen22 d.good d.proper
  rw [← d.law.2] at h1
  exact ae_of_ae_map d.law.1 h1

theorem LineData.level_law (d : LineData p V m P γ h τ) (n : ℕ) :
    HasLawOn P (fun x => (γ x n, h x)) (exitJoint p m (exhauster V n) V) := by
  have hM := (Lib.N25_6Fin.maximal_spec frozen22 d.good d.proper).2.2 n
  have hf : AEMeasurable (fun y : MaxPair V => (y.1 n, y.2)) (P.map fun x => (γ x, h x)) := by
    rw [d.law.2]; exact hM.1
  refine ⟨hf.comp_aemeasurable d.law.1, ?_⟩
  have := AEMeasurable.map_map_of_aemeasurable hf d.law.1
  rw [d.law.2] at this
  rw [show (fun x => (γ x n, h x)) = (fun y : MaxPair V => (y.1 n, y.2)) ∘ fun x => (γ x, h x) from rfl, ← this]
  exact hM.2

theorem LineData.prescription (d : LineData p V m P γ h τ) (n : ℕ) :
    exitWindow (exhauster V n) V ∧
      ExitPrescription p m (exhauster V n) (exitJoint p m (exhauster V n) V) := by
  have hE := Lib.N25_6Fin.exhausts_spec frozen22 d.good d.proper
  have hW := (hE.1 n).1
  exact ⟨hW, Classical.epsilon_spec ((frozen22 p V m d.good d.proper).1 _ hW).1.exists⟩

theorem LineData.level_reg (d : LineData p V m P γ h τ) (n : ℕ) :
    ∀ᵐ y ∂exitJoint p m (exhauster V n) V, ExitReg p (exhauster V n) y.1 := by
  obtain ⟨hW, hJ⟩ := d.prescription n
  have h23 := (Lib.N23_1Strict.n23_1_strict p d.good d.lt_four).2.1 V (exhauster V n) m d.proper hW
  filter_upwards [hJ.2.1, h23] with y h1 h2
  exact ⟨h1, fun t ht => (h2.2.2 t ht).1⟩

/-- At times before the exit of the `n`-th window the past of the line is read from the `n`-th exit ray. -/
theorem past_read {γ : Ray} {n : ℕ} (hw : Lib.N25_6Fin.Walks V γ) (hr : ExitReg p (exhauster V n) (γ n))
    {t : ℝ} (ht : t ≤ Ray.endTime V γ n) :
    pastAt V γ t = seenAt t (γ n) ∧ pastAt V γ t = ((γ n).prefixTo t, (γ n).tipLog t) := by
  have h1 : pastAt V γ t = ((γ n).prefixTo t, (γ n).tipLog t) := by
    refine Prod.ext ?_ (hw.read ht).1
    set i := sInf {k | t ≤ Ray.endTime V γ k} with hi
    have hti : t ≤ Ray.endTime V γ i := Lib.N30_1SelectedCut.selected_level_live ⟨n, ht⟩
    have hin : i ≤ n := Nat.sInf_le ht
    show ((γ i).absolute t).prefixTo t = (γ n).prefixTo t
    unfold PlaneRay.prefixTo Curve.ofFun
    congr 2
    funext c
    refine propext (forall_congr' fun u => ?_)
    have he : (if (u : ℝ) ≤ 0 then pt 0 else pt (((γ i).absolute t).η (t + Real.log (u : ℝ))))
        = if (u : ℝ) ≤ 0 then pt 0 else pt ((γ n).η (t + Real.log (u : ℝ))) := by
      split_ifs with h0
      · rfl
      · have hlog : t + Real.log (u : ℝ) ≤ t := by
          have := Real.log_nonpos u.2.1 u.2.2
          linarith
        show pt ((γ i).η (min t (t + Real.log (u : ℝ)))) = _
        rw [min_eq_right hlog, (hw.past hin).2 (hlog.trans hti)]
    dsimp only
    rw [he]
  refine ⟨?_, h1⟩
  rw [h1]
  exact Prod.ext hr.prefix_read.symm (hr.tip_fixed ht).symm

theorem levelSplit [IsProbabilityMeasure P] (d : LineData p V m P γ h τ) (n : ℕ) :
    Nonempty (LevelSplit p V m P γ h τ n) := by
  obtain ⟨hW, hJ⟩ := d.prescription n
  set W := exhauster V n with hWdef
  set J := exitJoint p m W V with hJdef
  have hL : HasLawOn P (fun x => (γ x n, h x)) J := d.level_law n
  have hR : HasLawOn P (fun x => γ x n) (J.map Prod.fst) := by
    refine ⟨hL.1.fst, ?_⟩
    rw [← hL.2, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hL.1]
    rfl
  have hreg : ∀ᵐ y ∂J, ExitReg p W y.1 := d.level_reg n
  have hJp : IsProbabilityMeasure J := hJ.1.1
  have hregP : ∀ᵐ x ∂P, ExitReg p W (γ x n) := by
    have h1 := hreg
    rw [← hL.2] at h1
    exact ae_of_ae_map hL.1 h1
  have hw := d.walks
  have haX : AEMeasurable (fun e : PlaneRay => e.exitTime W) (J.map Prod.fst) :=
    Lib.N22_1Fin.aemeasurable_exitTime (Lib.N26_1Fin.ae_ray hJ) W
  obtain ⟨X, hXm, hXae⟩ : ∃ X : PlaneRay → ℝ, Measurable X ∧ ∀ᵐ e ∂J.map Prod.fst, e.exitTime W = X e :=
    ⟨haX.mk _, haX.measurable_mk, haX.ae_eq_mk⟩
  have hXP : ∀ᵐ x ∂P, X (γ x n) = Ray.endTime V (γ x) n := by
    have h1 := hXae
    rw [← hR.2] at h1
    exact (ae_of_ae_map hR.1 h1).mono fun x hx => hx.symm
  -- the sets describing the stopping time
  have hC : ∀ t : ℝ, ∃ C : Set (Curve × ℂ), MeasurableSet C ∧
      ∀ᵐ x ∂P, (τ x ≤ t ↔ pastAt V (γ x) t ∈ C) := by
    intro t
    obtain ⟨B, hB, hBae⟩ := d.stop.2 t
    obtain ⟨C, hC, rfl⟩ := MeasurableSpace.measurableSet_comap.1 hB
    exact ⟨C, hC, hBae⟩
  choose C hCm hCae using hC
  set T : PlaneRay → ℝ := stopAt X C with hTdef
  have hTm : Measurable T := measurable_stopAt hXm hCm
  have htime : ∀ᵐ x ∂P, T (γ x n) = min (τ x) (Ray.endTime V (γ x) n) := by
    have hQ : ∀ᵐ x ∂P, ∀ r : ℚ, (τ x ≤ (r : ℝ) ↔ pastAt V (γ x) r ∈ C r) := ae_all_iff.2 fun r => hCae r
    filter_upwards [hQ, hXP, hregP, hw] with x hx hX hr hwx
    rw [hTdef, stopAt_eq (T := τ x) (fun r hrX => ?_), hX]
    rw [hX] at hrX
    rw [← (past_read hwx hr hrX).1]
    exact (hx r).symm
  have hstop : exitStop W J T := by
    refine ⟨⟨hTm.aemeasurable, fun t => ?_⟩, ?_⟩
    · obtain ⟨B1, hB1, hB1ae⟩ := (Lib.N26_1Fin.exitStop_exit hW hJ).1.2 t
      obtain ⟨S1, hS1, rfl⟩ := MeasurableSpace.measurableSet_comap.1 hB1
      set S : Set PlaneRay := S1 ∪ (S1ᶜ ∩ seenAt t ⁻¹' C t) with hS
      have hSm : MeasurableSet S := hS1.union (hS1.compl.inter (measurable_seenAt t (hCm t)))
      refine ⟨(fun e : PlaneRay => e.absolute t) ⁻¹' S, MeasurableSpace.measurableSet_comap.2 ⟨S, hSm, rfl⟩, ?_⟩
      set Ab : PlaneRay → PlaneRay := fun e =>
        if he : e ∈ Lib.N22_1Fin.Good then e.absolute t else e with hAb
      have hAbm : Measurable Ab :=
        Measurable.dite (s := Lib.N22_1Fin.Good) (Lib.N22_1Fin.measurable_absolute t) measurable_subtype_coe
          Lib.N22_1Fin.measurableSet_good
      have hkey : ∀ᵐ e ∂J.map Prod.fst, (T e ≤ t ↔ X e ≤ t ∨ seenAt t (Ab e) ∈ C t) := by
        rw [← hR.2]
        have hmeas : MeasurableSet {e : PlaneRay | T e ≤ t ↔ X e ≤ t ∨ seenAt t (Ab e) ∈ C t} := by
          have h1 : MeasurableSet {e : PlaneRay | T e ≤ t} := measurableSet_le hTm measurable_const
          have h2 : MeasurableSet {e : PlaneRay | X e ≤ t ∨ seenAt t (Ab e) ∈ C t} :=
            (measurableSet_le hXm measurable_const).union (((measurable_seenAt t).comp hAbm) (hCm t))
          have h3 : {e : PlaneRay | T e ≤ t ↔ X e ≤ t ∨ seenAt t (Ab e) ∈ C t}
              = ({e : PlaneRay | T e ≤ t} ∩ {e | X e ≤ t ∨ seenAt t (Ab e) ∈ C t})
                ∪ ({e : PlaneRay | T e ≤ t}ᶜ ∩ {e | X e ≤ t ∨ seenAt t (Ab e) ∈ C t}ᶜ) := by
            ext e
            by_cases ha : T e ≤ t <;> simp [ha]
          rw [h3]
          exact (h1.inter h2).union (h1.compl.inter h2.compl)
        refine (ae_map_iff hR.1 hmeas).2 ?_
        filter_upwards [htime, hXP, hCae t, hregP, hw] with x h1 h2 h3 hr hwx
        rw [h1, h2, min_le_iff]
        rcases le_or_gt (Ray.endTime V (γ x) n) t with hE | hE
        · exact iff_of_true (Or.inr hE) (Or.inl hE)
        · have hg : γ x n ∈ Lib.N22_1Fin.Good := hr.adm.good
          have hs : seenAt t (Ab (γ x n)) = seenAt t (γ x n) := by
            have he : Ab (γ x n) = (γ x n).absolute t := by simp only [hAb, dif_pos hg]
            have ht : t ≤ (γ x n).exitTime W := hE.le
            rw [he]
            refine Prod.ext ?_ ?_
            · change Lib.N22_1.prefixRead (t, (γ x n).absolute t) = Lib.N22_1.prefixRead (t, γ x n)
              rw [hr.prefix_absolute, hr.prefix_read]
            · change tipAtFixed t ((γ x n).absolute t) = tipAtFixed t (γ x n)
              rw [hr.tip_fixed_absolute ht le_rfl, hr.tip_fixed ht]
          rw [hs, ← (past_read hwx hr hE.le).1, ← h3]
          constructor
          · rintro (h | h)
            exacts [Or.inr h, Or.inl h]
          · rintro (h | h)
            exacts [Or.inr h, Or.inl h]
      filter_upwards [hkey, hXae, Lib.N26_1Fin.ae_ray hJ, hB1ae] with e h1 h2 hg h3
      have h4 : e.absolute t ∈ S1 ↔ X e ≤ t := by
          rw [← h2]; exact h3.symm
      have he : Ab e = e.absolute t := by simp only [hAb, dif_pos hg]
      change T e ≤ t ↔ e.absolute t ∈ S
      rw [h1, he, hS, mem_union, mem_inter_iff, mem_compl_iff, mem_preimage, h4]
      tauto
    · have h1 : ∀ᵐ y ∂J, y.1.exitTime W = X y.1 := by
        exact ae_of_ae_map measurable_fst.aemeasurable hXae
      filter_upwards [h1] with y hy
      rw [hy]
      exact stopAt_le X C y.1
  obtain ⟨M, hMg, hMG⟩ := hJ.2.2 T hstop
  have hPass : ∀ᵐ y ∂J, y.1.passiveTo (y.1.exitTime W) :=
    Lib.N30_2FinB1.passive d.good d.proper hW
  have hrec := Lib.N26_1.recovers_noLift_of_prefix hJ hPass hstop
  obtain ⟨-, G, hGm, hGae⟩ := hrec
  have hGP : ∀ᵐ x ∂P, G ((γ x n).prefixTo (T (γ x n))) = (T (γ x n), (γ x n).noLift (T (γ x n))) := by
    have h1 := hGae
    rw [← hL.2] at h1
    exact ae_of_ae_map hL.1 h1
  have hS : AEMeasurable (stateOf (V := V) T) J := by
    have h1 : AEMeasurable (fun y : ExitPair V => (T y.1, y.1.noLift (T y.1))) J := by
      obtain ⟨hpre, -⟩ := Lib.N26_1.recovers_noLift_of_prefix hJ hPass hstop
      exact (hGm.comp_aemeasurable hpre).congr hGae
    have h2 : AEMeasurable (fun y : ExitPair V => y.1.index (T y.1)) J :=
      (Lib.N26_1Fin.aemeasurable_index hJ hTm.aemeasurable).comp_measurable measurable_fst
    have h3 : AEMeasurable (fun y : ExitPair V => (y.1.noLift (T y.1)).addIndex (y.1.index (T y.1))) J :=
      Lib.N26_1.measurable_addIndex.comp_aemeasurable (h1.snd.prodMk h2)
    refine h1.fst.prodMk (h3.congr (Eventually.of_forall fun y => ?_))
    exact Lib.N26_1.noLift_addIndex_eq_absolute _ _
  obtain ⟨F, hFm, hFae⟩ := Lib.N22_1.factor_known (P := J) (F := stateOf T) (M := M) hS hMG.1 hMG.2.1
  have hcexp : ∀ φ : Test V, ∃ r : ℝ × PlaneRay → ℂ, Measurable r ∧
      condExp (readSigma J (stateOf T)) J (fun y => cis (y.2 φ)) =ᵐ[J] fun y => r (stateOf T y) := by
    intro φ
    have hle : readSigma J (stateOf (V := V) T) ≤ (inferInstance : MeasurableSpace (ExitPair V)) :=
      MeasurableSpace.generateFrom_le fun A hA => hA.1
    set g := condExp (readSigma J (stateOf T)) J (fun y => cis (y.2 φ)) with hg
    have hgm : @Measurable _ _ (readSigma J (stateOf (V := V) T)) _ g :=
      (stronglyMeasurable_condExp).measurable
    obtain ⟨r, hr, hrae⟩ := Lib.N22_1.factor_known (P := J) (F := stateOf T) (M := g) hS
      (hgm.mono hle le_rfl).aemeasurable (fun B hB => ⟨g ⁻¹' B, hgm hB, ae_of_all _ fun _ => Iff.rfl⟩)
    exact ⟨r, hr, hrae⟩
  exact ⟨{ time := T, mean := M, recover := G, factor := F, measurable_time := hTm, measurable_recover := hGm,
           measurable_factor := hFm, law := hL, reg := hreg, grounded := hMg, green := hMG,
           state_aem := hS, mean_eq := hFae, cexp := hcexp, time_eq := htime, recover_eq := hGP }⟩

end

end IGBlueprint.PrintedIV.P8d
