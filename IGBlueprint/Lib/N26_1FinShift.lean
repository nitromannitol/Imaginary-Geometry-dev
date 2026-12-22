import IGBlueprint.Lib.N22_1FinCore
import IGBlueprint.Lib.N26_1FinField
import IGBlueprint.Lib.N26_1FinIndex
import IGBlueprint.Lib.PlaneIndex

/-!
# Node 26.1: the exit law is invariant under a turn

Let `J` have the exit prescription for `V` in `U`. Tilt `J` by `exp (-n r Y - n² r² E / 2)`, add `n`
turns to the driver and `n r g` to the field, where `g` is a plateau near the closure of `V` and
`Y = (h - m, -Δg/2π)`. The image law has the exit prescription again (`prescription_turn`). When
the prescription determines the law, `J` is this image (`turn_identity`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N26_1Fin

open IGBlueprint IGBlueprint.Lib.N22_1Fin LQGMetric LQGMetric.MarkovHarm LQGMetric.MarkovZB
  IGBlueprint.Lib.N21_3

variable {U V : Window} {p : Seed} {m : ℂ → ℝ} {J : Measure (ExitPair U)}

theorem measurable_addIndex (n : ℤ) : Measurable fun e : PlaneRay => e.addIndex n :=
  PlaneTurn.measurable_planeRay_addIndex n

theorem good_addIndex {e : PlaneRay} (h : e ∈ Good) (n : ℤ) : e.addIndex n ∈ Good :=
  ⟨h.1.add continuous_const, h.2.1, h.2.2⟩

/-- `n` turns of the driver and `n r g` for the field -/
def turnPair (p : Seed) (g : ℂ → ℝ) (n : ℤ) (x : ExitPair U) : ExitPair U :=
  (x.1.addIndex n, x.2 + (n * p.r) • regular U g)

theorem measurable_turnPair (g : ℂ → ℝ) (n : ℤ) : Measurable (turnPair (U := U) p g n) :=
  ((measurable_addIndex n).comp measurable_fst).prodMk
    ((N25_2.measurable_add_fld _).comp measurable_snd)

theorem adm_addIndex {e : PlaneRay} (h : Adm p V e) (n : ℤ) : Adm p V (e.addIndex n) := by
  obtain ⟨⟨h1, h2, h3⟩, ⟨h4, h5⟩, h6⟩ := h
  refine ⟨⟨h1, h2, ?_⟩, ⟨geometricTo_addIndex e n h4, coherentTo_addIndex e n h5⟩,
    fun h => passiveTo_addIndex e n (h6 h)⟩
  show (e.absolute (e.exitTime V)).addIndex n = e.addIndex n
  exact congrArg (fun e : PlaneRay => e.addIndex n) h3

/-- the tilted exit law -/
def tilted (J : Measure (ExitPair U)) (p : Seed) (m : ℂ → ℝ) (f : zsSub (U : Set ℂ)) (n : ℤ) :
    Measure (ExitPair U) :=
  J.withDensity fun x => ENNReal.ofReal (dens m f (-(n * p.r)) x.2)

theorem measurable_dens (f : zsSub (U : Set ℂ)) (t : ℝ) : Measurable (dens m f t) :=
  Real.measurable_exp.comp (((measurable_distOn_apply _).const_mul t).add_const _)

theorem tilted_ac (f : zsSub (U : Set ℂ)) (n : ℤ) : tilted J p m f n ≪ J :=
  withDensity_absolutelyContinuous _ _

theorem ac_tilted (f : zsSub (U : Set ℂ)) (n : ℤ) : J ≪ tilted J p m f n := by
  refine withDensity_absolutelyContinuous' ?_ (ae_of_all _ fun x => ?_)
  · exact ((measurable_dens f _).comp measurable_snd).ennreal_ofReal.aemeasurable
  · exact (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'

/-! ## Transport of a stop and of its conditional law -/

section Transport

/-- Null-equivalent laws read the same σ-algebra. -/
theorem readSigma_equiv {Ω H : Type} [MeasurableSpace Ω] [MeasurableSpace H] {P Q : Measure Ω}
    (h1 : Q ≪ P) (h2 : P ≪ Q) (F : Ω → H) : readSigma Q F = readSigma P F := by
  refine MeasurableSpace.ext fun A => ?_
  rw [mem_readSigma, mem_readSigma]
  exact ⟨fun ⟨a, C, hC, h⟩ => ⟨a, C, hC, h2.ae_le h⟩, fun ⟨a, C, hC, h⟩ => ⟨a, C, hC, h1.ae_le h⟩⟩

theorem readSigma_mono {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] {P : Measure Ω} {F : Ω → X} {G : Ω → Y} {f : Y → X} (hf : Measurable f)
    (hFG : ∀ᵐ x ∂P, f (G x) = F x) : readSigma P F ≤ readSigma P G := fun A hA => by
  obtain ⟨h1, C, hC, h⟩ := mem_readSigma.1 hA
  refine mem_readSigma.2 ⟨h1, f ⁻¹' C, hf hC, ?_⟩
  filter_upwards [h, hFG] with x h2 h3
  rw [h2, mem_preimage, h3]

theorem greenGiven_add_const {Ω : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {h M : Ω → Fld U} {A : Ω → Set ℂ} (c : Fld U) (hM : GreenGiven P G h M A) :
    GreenGiven P G (fun ω => h ω + c) (fun ω => M ω + c) A := by
  have hm := N25_2.measurable_add_fld c
  refine ⟨hm.comp_aemeasurable hM.1, fun B hB => hM.2.1 _ (hm hB), fun φ => ?_⟩
  have h1 : ∀ T : Fld U, cis ((T + c) φ) = cis (c φ) • cis (T φ) := fun T => by
    show cis (T φ + c φ) = _
    rw [smul_eq_mul, cis_eq_exp, cis_eq_exp, cis_eq_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  have e : (fun ω => cis ((h ω + c) φ)) = cis (c φ) • fun ω => cis (h ω φ) := funext fun ω => h1 _
  rw [e]
  refine (condExp_smul (cis (c φ)) (fun ω => cis (h ω φ)) G).trans ?_
  filter_upwards [hM.2.2 φ] with ω h2
  rw [Pi.smul_apply, h2]
  show _ = charGaussian (M ω φ + c φ) _
  unfold charGaussian
  rw [smul_eq_mul, cis_eq_exp, ← Complex.exp_add]
  congr 1; push_cast; ring

/-- the open sets off the trace -/
theorem holes_trace (hJ : ∀ᵐ x ∂J, Adm p V x.1) (σ : PlaneRay → ℝ) :
    Holes J U fun x => points U \ x.1.trace (σ x.1) := by
  filter_upwards [hJ] with x hx
  exact ⟨_, isClosed_trace _ _ hx.tendsto hx.continuous_η.continuousOn, rfl⟩

/-- **Transport of a conditional law by a turn.** -/
theorem green_turn (hU : properData U m) (hJ : ExitPrescription p m V J)
    (f : zsSub (U : Set ℂ)) (n : ℤ) {σ τ : PlaneRay → ℝ}
    (hστ : ∀ᵐ x ∂J, σ x.1 = τ (x.1.addIndex n))
    (hτ : AEMeasurable τ (((tilted J p m f n).map (turnPair p f.1 n)).map Prod.fst))
    {M : ExitPair U → Fld U}
    (hM : GreenGiven J (readSigma J fun x => (σ x.1, x.1.absolute (σ x.1))) Prod.snd M
      fun x => points U \ x.1.trace (σ x.1)) :
    ∃ g₀ : ℝ × PlaneRay → Fld U, Measurable g₀ ∧
      (∀ᵐ x ∂J, M x + (n * p.r) • plateU U (x.1.trace (σ x.1)) f.1 =
        g₀ (τ (x.1.addIndex n), (x.1.addIndex n).absolute (τ (x.1.addIndex n)))) ∧
      GreenGiven ((tilted J p m f n).map (turnPair p f.1 n))
        (readSigma ((tilted J p m f n).map (turnPair p f.1 n))
          fun y => (τ y.1, y.1.absolute (τ y.1))) Prod.snd
        (fun y => g₀ (τ y.1, y.1.absolute (τ y.1))) fun y => points U \ y.1.trace (τ y.1) := by
  have hadm := ae_adm hJ
  have hgood := ae_good hJ
  have hG := hJ.1
  have hP := hG.1
  have hloc := locallyIntegrableOn_of_proper hU
  have hUz : ZBAdmissible U := hU.1.2
  have hUne : (U : Set ℂ).Nonempty := hU.1.1
  set Q := tilted J p m f n with hQ
  set T := turnPair (U := U) p f.1 n with hT
  have hQp : IsProbabilityMeasure Q := isProb_dens hUz hloc hG f _
  have hQJ : Q ≪ J := tilted_ac f n
  have hJQ : J ≪ Q := ac_tilted f n
  have hTm : Measurable T := measurable_turnPair f.1 n
  set H : ExitPair U → ℝ × PlaneRay := fun x => (σ x.1, x.1.absolute (σ x.1)) with hH
  have hle : readSigma J H ≤ (inferInstance : MeasurableSpace (ExitPair U)) := readSigma_le J H
  -- the tilt
  have h1 : GreenGiven Q (readSigma J H) Prod.snd
      (fun x => M x + (-(n * p.r)) • plateProj U (x.1.trace (σ x.1)) f.1)
      fun x => points U \ x.1.trace (σ x.1) := by
    refine greenGiven_tilt (N := fun x => M x + (-(n * p.r)) •
      plateProj U (x.1.trace (σ x.1)) f.1) hle measurable_snd hUz (holes_trace hadm σ) hM
      (cmTestOn f) (gff_exp hG _) (-(n * p.r)) _ hQp ?_
    filter_upwards [hadm] with x hx φ
    have hK := isClosed_trace x.1 (σ x.1) hx.tendsto hx.continuous_η.continuousOn
    show M x φ + (-(n * p.r)) * plateProj U (x.1.trace (σ x.1)) f.1 φ = _
    rw [N30_2PlateProjection.plateProj_apply hUne hUz hK, coe_cmTestOn]
  -- the shift
  have h2 := greenGiven_add_const ((n * p.r) • regular U f.1) h1
  have hsig : readSigma J H = readSigma Q fun x : ExitPair U =>
      (τ (T x).1, (T x).1.absolute (τ (T x).1)) := by
    have e1 : ∀ᵐ x ∂J, (τ (T x).1, (T x).1.absolute (τ (T x).1)) =
        ((σ x.1, (x.1.absolute (σ x.1)).addIndex n) : ℝ × PlaneRay) := by
      filter_upwards [hστ] with x hx
      show (τ (x.1.addIndex n), (x.1.addIndex n).absolute (τ (x.1.addIndex n))) = _
      rw [← hx]; rfl
    rw [readSigma_equiv hQJ hJQ, readSigma_congr e1]
    refine le_antisymm
      (readSigma_mono (f := fun z : ℝ × PlaneRay => (z.1, z.2.addIndex (-n)))
        (measurable_fst.prodMk ((measurable_addIndex (-n)).comp measurable_snd))
        (ae_of_all _ fun x => ?_))
      (readSigma_mono (f := fun z : ℝ × PlaneRay => (z.1, z.2.addIndex n))
        (measurable_fst.prodMk ((measurable_addIndex n).comp measurable_snd))
        (ae_of_all _ fun x => rfl))
    show (σ x.1, ((x.1.absolute (σ x.1)).addIndex n).addIndex (-n)) = _
    rw [addIndex_neg_cancel]
  rw [hsig] at h2
  have hgQ : ∀ᵐ x ∂Q, x.1 ∈ Good := hQJ.ae_le hgood
  have hg' : ∀ᵐ y ∂Q.map T, y.1 ∈ Good :=
    (ae_map_iff hTm.aemeasurable (measurable_fst measurableSet_good)).2
      (hgQ.mono fun x hx => good_addIndex hx n)
  obtain ⟨g₀, hg₀, hgM, hgG⟩ := greenGiven_map (P := Q) (f := T) hTm (stdAe_pair hgQ)
    (stdAe_pair hg') (F' := fun y : ExitPair U => (τ y.1, y.1.absolute (τ y.1)))
    (aemeasurable_record hg' hτ) (ae_of_all _ fun x => rfl) (h' := Prod.snd) measurable_snd
    (fun x => rfl) (A' := fun y => points U \ y.1.trace (τ y.1))
    (hQJ.ae_le (hστ.mono fun x hx => by
      show _ = points U \ (x.1.addIndex n).trace (τ (x.1.addIndex n))
      rw [← hx]; rfl)) h2
  refine ⟨g₀, hg₀, hJQ.ae_le (hgM.mono fun x hx => ?_), hgG⟩
  refine Eq.trans ?_ hx
  show _ = M x + (-(n * p.r)) • plateProj U (x.1.trace (σ x.1)) f.1 + (n * p.r) • regular U f.1
  unfold plateU
  rw [smul_sub, neg_smul]
  abel

end Transport

/-! ## The turned law has the exit prescription -/

theorem plateau_trace {e : PlaneRay} (he : Adm p V e) (h0 : (0 : ℂ) ∈ points V) {g : ℂ → ℝ}
    (hg : plateau (closure (points V)) U g 1) {s : ℝ} (hs : s ≤ e.exitTime V) :
    plateau (e.trace s) U g 1 := by
  obtain ⟨h1, h2, h3, W, hW, hKW, hgW⟩ := hg
  exact ⟨h1, h2, h3, W, hW, (he.trace_subset h0 hs).trans hKW, hgW⟩

theorem map_turn_fst (f : zsSub (U : Set ℂ)) (n : ℤ) :
    ((tilted J p m f n).map (turnPair p f.1 n)).map Prod.fst =
      ((tilted J p m f n).map Prod.fst).map fun e => e.addIndex n := by
  rw [Measure.map_map measurable_fst (measurable_turnPair _ _),
    Measure.map_map (measurable_addIndex n) measurable_fst]
  rfl

/-- **The turned law has the exit prescription.** -/
theorem prescription_turn (hU : properData U m) (hV : exitWindow V U) (hq : 0 < p.q)
    (hJ : ExitPrescription p m V J) {g : ℂ → ℝ} (hg : plateau (closure (points V)) U g 1)
    (n : ℤ) : ExitPrescription p m V
      ((tilted J p m (⟨g, zs_plateau hg⟩ : zsSub (U : Set ℂ)) n).map (turnPair p g n)) := by
  set f : zsSub (U : Set ℂ) := ⟨g, zs_plateau hg⟩ with hf
  have hadm := ae_adm hJ
  have hgood := ae_good hJ
  have hG := hJ.1
  have hP := hG.1
  have hloc := locallyIntegrableOn_of_proper hU
  have hUz : ZBAdmissible U := hU.1.2
  have hUne : (U : Set ℂ).Nonempty := hU.1.1
  set Q := tilted J p m f n with hQ
  set T := turnPair (U := U) p g n with hT
  have hQp : IsProbabilityMeasure Q := isProb_dens hUz hloc hG f _
  have hQJ : Q ≪ J := tilted_ac f n
  have hJQ : J ≪ Q := ac_tilted f n
  have hTm : Measurable T := measurable_turnPair g n
  have hJ'p : IsProbabilityMeasure (Q.map T) :=
    ⟨by rw [Measure.map_apply hTm MeasurableSet.univ, preimage_univ]; exact measure_univ⟩
  have hgQ : ∀ᵐ x ∂Q, x.1 ∈ Good := hQJ.ae_le hgood
  have hg' : ∀ᵐ y ∂Q.map T, y.1 ∈ Good :=
    (ae_map_iff hTm.aemeasurable (measurable_fst measurableSet_good)).2
      (hgQ.mono fun x hx => good_addIndex hx n)
  have hback : ∀ {q : ExitPair U → Prop}, (∀ᵐ x ∂J, q (T x)) → ∀ᵐ y ∂Q.map T, q y :=
    fun h => ae_map_of_ae' hTm (stdAe_pair hgQ) (stdAe_pair hg') (hQJ.ae_le h)
  refine ⟨?_, ?_, fun τ hτ => ?_⟩
  · -- the field
    have h1 := gff_tilt hUz hloc hG f (-(n * p.r))
    refine gff_map hloc h1 hJ'p measurable_snd ?_
    rw [Measure.map_map measurable_snd hTm]
    refine Measure.map_congr (ae_of_all _ fun x => ?_)
    show x.2 + (n * p.r) • regular U g = x.2 + (- -(n * p.r)) • regular U g
    rw [neg_neg]
  · exact hback (q := fun y => Adm p V y.1) (hadm.mono fun x hx => adm_addIndex hx n)
  · obtain ⟨⟨hm, hk⟩, hle⟩ := hτ
    set σ : PlaneRay → ℝ := fun e => τ (e.addIndex n) with hσ
    have hfst : (Q.map T).map Prod.fst = (Q.map Prod.fst).map fun e => e.addIndex n :=
      map_turn_fst f n
    have hJQ1 : J.map Prod.fst ≪ Q.map Prod.fst := hJQ.map measurable_fst
    have hle' : ∀ᵐ x ∂J, σ x.1 ≤ x.1.exitTime V :=
      hJQ.ae_le (ae_of_ae_map hTm.aemeasurable hle)
    have hstop : exitStop V J σ := by
      refine ⟨⟨?_, fun t => ?_⟩, hle'⟩
      · have h1 := hm
        rw [hfst] at h1
        exact (h1.comp_measurable (measurable_addIndex n)).mono_ac hJQ1
      · obtain ⟨C, hC, h⟩ := known_iff.1 (hk t)
        rw [hfst] at h
        refine known_iff.2 ⟨(fun e : PlaneRay => e.addIndex n) ⁻¹' C, measurable_addIndex n hC, ?_⟩
        exact hJQ1.ae_le (ae_of_ae_map (measurable_addIndex n).aemeasurable h)
    obtain ⟨M, hMg, hMG⟩ := hJ.2.2 σ hstop
    obtain ⟨g₀, hg₀, hgM, hgG⟩ := green_turn hU hJ f n (σ := σ) (τ := τ)
      (ae_of_all _ fun _ => rfl) hm hMG
    refine ⟨fun y => g₀ (τ y.1, y.1.absolute (τ y.1)), ?_, hgG⟩
    refine hback (q := fun y => y.1.grounded p m (τ y.1)
      (g₀ (τ y.1, y.1.absolute (τ y.1)))) ?_
    filter_upwards [hMg, hgM, hle', hadm] with x h1 h2 h3 h4
    show (x.1.addIndex n).grounded p m (τ (x.1.addIndex n))
      (g₀ (τ (x.1.addIndex n), (x.1.addIndex n).absolute (τ (x.1.addIndex n))))
    rw [← h2]
    exact grounded_addIndex (isClosed_trace _ _ h4.tendsto h4.continuous_η.continuousOn)
      hU.2.2.2.2 h1.1.1 hq hUz hUne (plateau_trace h4 hV.1 hg h3) h1 n

/-- **The turn identity.** When the exit prescription determines the law, the tilted and turned
law is the law itself. -/
theorem turn_identity (hU : properData U m) (hV : exitWindow V U) (hq : 0 < p.q)
    (hJ : ExitPrescription p m V J) (hQ : UniqueExit p U m V) {g : ℂ → ℝ}
    (hg : plateau (closure (points V)) U g 1) (n : ℤ) :
    (tilted J p m (⟨g, zs_plateau hg⟩ : zsSub (U : Set ℂ)) n).map (turnPair p g n) = J :=
  hQ _ _ (prescription_turn hU hV hq hJ hg n) hJ

end IGBlueprint.Lib.N26_1Fin
