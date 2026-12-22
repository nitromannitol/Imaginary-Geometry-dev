import IGBlueprint.Lib.N29_8PlaneGreen
import IGBlueprint.Lib.N29_8PlaneStd
import IGBlueprint.Lib.N29_8FinGoal
import IGBlueprint.Lib.N29_8GeoSamp

/-!
# Node 29.8, from the plane to the fibres: the data in a fibre

`exists_fibres`: for a sample of two rays on a standard space, almost every fibre over the first canonical ray has
the data `FibreData`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N29_8Plane
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N28_4Fin
  IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N29_8Fin

/-- The points of a fibre: the code of the second ray, the field, the residuals. -/
abbrev Fib := RayPath × PlaneField × (ℚ → PlaneField)

instance : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn ⊤

/-- The record in a fibre at the time `t`. -/
def recd (t : ℚ) (y : Fib) : RayPath × PlaneField := (rayCode ((rayDecode y.1).absolute t), y.2.1 - y.2.2 t)

theorem measurable_stop (t : ℝ) : Measurable fun c : RayPath => rayCode ((rayDecode c).absolute t) :=
  measurable_rayCode.comp ((measurable_absolute t).comp
    (measurable_rayDecode.subtype_mk (h := rayDecode_good)))

theorem measurable_recd (t : ℚ) : Measurable (recd t) :=
  ((measurable_stop t).comp measurable_fst).prodMk (N27_3K1.measurable_sub_fld2
    (measurable_fst.comp measurable_snd) ((measurable_pi_apply t).comp (measurable_snd.comp measurable_snd)))

variable {Ω : Type} [MeasurableSpace Ω] {p : Seed} {P : Measure Ω} {θ : Fin 2 → ℝ} {h : Ω → PlaneField}
  {γ : Ω → Fin 2 → Ray} {e : Ω → Fin 2 → PlaneRay} {j : Ω → Fin 2 → ℤ}

theorem hol_off (S : Smp P p θ h γ e j) (t : ℝ) : ∀ᵐ x ∂P, Hol (off (e x 0) (nu e j x) t) := by
  have : Fact p.good := ⟨S.good⟩
  have h1 : ∀ᵐ x ∂P, (e x 1).admissible := by
    have h2 := (N21_2Fin.ae_canonical (p := p)).mono fun _ h => h.2
    have h3 : P.map (fun x => e x 1) = p.rayLaw := by
      rw [← N24_5.Closed.map_fst_entrance S.good, ← (S.law 1).2,
        AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable (S.law 1).1]
      rfl
    rw [← h3] at h2
    exact ae_of_ae_map (S.meas_e 1) h2
  filter_upwards [S.nice, h1] with x h2 h3
  have e1 : (off (e x 0) (nu e j x) t)ᶜ = insert 0 (range (e x 0).η) ∪ (e x 1).trace t := by
    show (((insert 0 (range (e x 0).η))ᶜ) \ (e x 1).trace t)ᶜ = _
    rw [sdiff_eq, compl_inter, compl_compl, compl_compl]
  have h4 : (0 : ℂ) ∈ (e x 1).trace t := mem_insert _ _
  refine ⟨?_, ?_, ?_, ⟨(e x 0).η 0, ?_, (h2 0).2.ne 0⟩⟩ <;> rw [e1]
  · exact (slit_compl_closed (h2 0).1 (h2 0).2).union (N21_3.isClosed_trace_of_admissible h3 t)
  · refine (slit_compl_connected (h2 0).1 (h2 0).2).union ⟨0, mem_insert _ _, h4⟩ ?_
    exact trace_isConnected (eta_atBot (h2 1).1) (eta_cont (h2 1).2).continuousOn
  · exact Or.inr h4
  · exact Or.inl (Or.inr (mem_range_self 0))

theorem green_field_congr {Ω : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {h h' M : Ω → PlaneField}
    {A : Ω → Set ℂ} (hh : ∀ᵐ x ∂P, h x = h' x) (hG : GreenGiven P G h M A) : GreenGiven P G h' M A :=
  ⟨hG.1, hG.2.1, fun φ => (condExp_congr_ae (hh.mono fun x hx => by rw [hx])).symm.trans (hG.2.2 φ)⟩

theorem readSigma_equiv {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {F : Ω → X} {u : X → Y} {v : Y → X}
    (hu : Measurable u) (hv : Measurable v) (huv : ∀ x, v (u x) = x) :
    readSigma P (fun x => u (F x)) = readSigma P F := by
  refine MeasurableSpace.ext fun A => ?_
  rw [mem_readSigma, mem_readSigma]
  refine and_congr_right fun _ => ⟨fun ⟨C, hC, h⟩ => ⟨u ⁻¹' C, hu hC, h⟩, fun ⟨C, hC, h⟩ => ⟨v ⁻¹' C, hv hC, ?_⟩⟩
  filter_upwards [h] with x hx
  rw [hx, mem_preimage, huv]

theorem measurable_shift_int (c : ℝ) : Measurable fun z : ℤ × PlaneField => shift z.2 (-(z.1 : ℝ) * c) :=
  measurable_from_prod_countable_right fun n => N29_7Fin.measurable_shift (-(n : ℝ) * c)

theorem exists_disint {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    (Q : Measure (X × Y)) [IsProbabilityMeasure Q] :
    ∃ (ν : Measure X) (κ : Kernel X Y), IsProbabilityMeasure ν ∧ IsMarkovKernel κ ∧ Q = ν ⊗ₘ κ :=
  ⟨Q.fst, Q.condKernel, inferInstance, inferInstance, (Q.disintegrate _).symm⟩

theorem given_of_disint {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {Z : Ω → X × Y} (hZ : Measurable Z)
    {ν : Measure X} [IsProbabilityMeasure ν] {κ : Kernel X Y} [IsMarkovKernel κ] (h : P.map Z = ν ⊗ₘ κ) :
    Given P (fun x => (Z x).1) (fun x => (Z x).2) κ := by
  have h1 : P.map (fun x => (Z x).1) = ν := by
    have h2 : (P.map Z).map Prod.fst = P.map fun x => (Z x).1 := Measure.map_map measurable_fst hZ
    rw [← h2, h]; exact Measure.fst_compProd ν κ
  have hF : Measurable fun x => (Z x).1 := measurable_fst.comp hZ
  refine ⟨hF.aemeasurable, (measurable_snd.comp hZ).aemeasurable, κ.measurable.aemeasurable,
    ae_of_all _ fun _ => inferInstance, fun A B hA hB => ?_⟩
  have h3 : P {x | (Z x).1 ∈ A ∧ (Z x).2 ∈ B} = (P.map Z) (A ×ˢ B) := (Measure.map_apply hZ (hA.prod hB)).symm
  rw [h3, h, Measure.compProd_apply_prod hA hB, ← h1, setLIntegral_map hA (κ.measurable_coe hB) hF]

instance : StandardBorelSpace Fib := inferInstance
instance : Nonempty Fib := ⟨(default, 0, fun _ => 0)⟩

/-- **The data in almost every fibre.** -/
theorem exists_fibres
    (h29_1 : ∀ {Ω : Type} [MeasurableSpace Ω] (p : Seed) (P : Measure Ω)
      (θ : Fin 2 → ℝ) (h : Ω → PlaneField) (γ : Ω → Fin 2 → Ray),
      p.good → p.q < 4 → conicPair p P θ h γ → 0 ≤ θ 0 → θ 0 < θ 1 → θ 1 < p.r/p.σ →
      ∀ᵐ x ∂P,
        let a := sheets p (θ 0) (γ x 0)
        let b := sheets p (θ 1) (γ x 1)
        let A := (a 0).project 0
        let B := (b 0).project 0
        A.crossPairs B = ∅ ∧ ¬A.sharedAny B ∧
        (∀ i j, (a i).line ∧ (b j).line ∧ (a i).crossPairs (b j) = ∅) ∧
        ∀ j, ∃ i, (a i).between (b j) (a (i+1)))
    (h29_2 : ∀ {Ω : Type} [MeasurableSpace Ω] (p : Seed) (P : Measure Ω)
      (θ : Fin 2 → ℝ) (h : Ω → PlaneField) (γ : Ω → Fin 2 → Ray),
      p.good → p.q < 4 → conicPair p P θ h γ → θ 1 - θ 0 ∈ Ioo 0 (p.r/p.σ) →
      ∀ᵐ x ∂P,
        let a := sheets p (θ 0) (γ x 0)
        let b := sheets p (θ 1) (γ x 1)
        (a 0).between (b 0) (a 1))
    (h29_5 : ∀ {Ω : Type} [MeasurableSpace Ω] (p : Seed) (P : Measure Ω)
      (θ : Fin 2 → ℝ) (h : Ω → PlaneField) (γ : Ω → Fin 2 → Ray),
      p.good → p.q < 4 → conicPair p P θ h γ → θ 1 - θ 0 ∈ Ioo 0 (p.r/p.σ) →
      ∀ᵐ x ∂P,
        let a := sheets p (θ 0) (γ x 0)
        let b := sheets p (θ 1) (γ x 1)
        logPartition (a 0) (b 0) (a 1))
    (hB : Banks) (S : Smp P p θ h γ e j) (hP : StdAe P) (hd : θ 1 - θ 0 ∈ Ioo 0 (p.r / p.σ)) :
    ∃ (ν : Measure RayPath) (κ : Kernel RayPath Fib) (Z : Ω → RayPath × Fib), IsProbabilityMeasure ν ∧
      IsMarkovKernel κ ∧ Measurable Z ∧ P.map Z = ν ⊗ₘ κ ∧
      (∀ᵐ x ∂P, rayDecode (Z x).1 = e x 0 ∧ rayDecode (Z x).2.1 = nu e j x ∧ (Z x).2.2.1 = gr p h j x) ∧
      ∀ᵐ a ∂ν, FibreData (κ a) p (θ 0) (θ 1) (rayDecode a) (fun y => rayDecode y.1) (fun y => y.2.1)
        fun t y => y.2.2 t := by
  have hp := S.good
  have hk := S.lt
  have hPp := S.prob
  choose D hD using fun t : ℚ => hB S t
  -- the coded sample
  have hgm : AEMeasurable (gr p h j) P := (measurable_shift_int p.r).comp_aemeasurable ((S.int 0).prodMk S.meas_h)
  have hnm : AEMeasurable (nu e j) P :=
    measurable_addIndexP.comp_aemeasurable (((S.int 1).sub (S.int 0)).prodMk (S.meas_e 1))
  have hZm : AEMeasurable (fun x => (rayCode (e x 0), rayCode (nu e j x), gr p h j x, fun t => D t x)) P :=
    (measurable_rayCode.comp_aemeasurable (S.meas_e 0)).prodMk ((measurable_rayCode.comp_aemeasurable hnm).prodMk
      (hgm.prodMk (AEMeasurable.of_eval fun t => (hD t).meas)))
  obtain ⟨Z, hZM, hZe⟩ : ∃ Z : Ω → RayPath × Fib, Measurable Z ∧
      ∀ᵐ x ∂P, Z x = (rayCode (e x 0), rayCode (nu e j x), gr p h j x, fun t => D t x) :=
    ⟨hZm.mk _, hZm.measurable_mk, hZm.ae_eq_mk.mono fun _ h => h.symm⟩
  have hread : ∀ᵐ x ∂P, rayDecode (Z x).1 = e x 0 ∧ rayDecode (Z x).2.1 = nu e j x ∧ (Z x).2.2.1 = gr p h j x ∧
      ∀ t, (Z x).2.2.2 t = D t x := by
    filter_upwards [hZe, S.nice] with x h1 h2
    rw [h1]
    exact ⟨rayDecode_rayCode (h2 0).1.full.st.1,
      rayDecode_rayCode (N26_1Fin.good_addIndex (h2 1).1.full.st.1 _), rfl, fun t => rfl⟩
  have hQp : IsProbabilityMeasure (P.map Z) := (Measure.isProbabilityMeasure_map_iff hZM.aemeasurable).2 hPp
  obtain ⟨ν, κ, hνp, hκp, hdis⟩ := exists_disint (P.map Z)
  -- almost sure properties go to the fibres
  have htr : ∀ {q : RayPath × Fib → Prop}, (∀ᵐ x ∂P, q (Z x)) → ∀ᵐ a ∂ν, ∀ᵐ y ∂κ a, q (a, y) := fun {q} hq => by
    have h1 := ae_map_of_ae' hZM hP (N24_2Fin.stdAe_std _) hq
    rw [hdis] at h1
    exact Measure.ae_ae_of_ae_compProd h1
  have htr1 : ∀ {q : RayPath → Prop}, (∀ᵐ x ∂P, q (Z x).1) → ∀ᵐ a ∂ν, q a := fun {q} hq => by
    filter_upwards [htr (q := fun z => q z.1) hq] with a ha
    exact (ha.exists).choose_spec
  refine ⟨ν, κ, Z, hνp, hκp, hZM, hdis, hread.mono fun x hx => ⟨hx.1, hx.2.1, hx.2.2.1⟩, ?_⟩
  have h3 : P.map (fun x => e x 0) = p.rayLaw := by
    rw [← N24_5.Closed.map_fst_entrance hp, ← (S.law 0).2,
      AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable (S.law 0).1]
    rfl
  have hclean : ∀ᵐ a ∂ν, Clean (rayDecode a) := by
    refine htr1 ?_
    have h2 := ae_clean h29_5 hp hk S.fam hd
    rw [← h3] at h2
    filter_upwards [hread, ae_of_ae_map (S.meas_e 0) h2] with x h4 h5
    rw [h4.1]; exact h5
  have hpair : ∀ᵐ a ∂ν, ∀ᵐ y ∂κ a, N29_8Geo.Pair p (θ 0) (θ 1) (rayDecode a) (rayDecode y.1) := by
    refine htr (q := fun z => N29_8Geo.Pair p (θ 0) (θ 1) (rayDecode z.1) (rayDecode z.2.1)) ?_
    filter_upwards [hread, N29_8Geo.ae_pair h29_1 h29_2 hp hk S.fam hd, S.frozen, S.nice, S.nu_fine]
      with x h1 h2 h3 h4 h5
    rw [h1.1, h1.2.1]
    exact h2 _ _ (h4 0).2 h5 h3.1 h3.2.1
  have hharm : ∀ᵐ a ∂ν, ∀ t : ℚ, ∀ᵐ y ∂κ a, HarmonicDist (y.2.1 - y.2.2 t) (off (rayDecode a) (rayDecode y.1) t) := by
    refine ae_all_iff.2 fun t => htr
      (q := fun z => HarmonicDist (z.2.2.1 - z.2.2.2 t) (off (rayDecode z.1) (rayDecode z.2.1) t)) ?_
    filter_upwards [hread, (hD t).harm] with x h1 h2
    rw [h1.1, h1.2.1, h1.2.2.1, h1.2.2.2 t]; exact h2
  have hbank : ∀ᵐ a ∂ν, ∀ t : ℚ, ∀ᵐ y ∂κ a,
      BankLim p (θ 1) (rayDecode a) (rayDecode y.1) t (hvalue (y.2.1 - y.2.2 t)) := by
    refine ae_all_iff.2 fun t => htr
      (q := fun z => BankLim p (θ 1) (rayDecode z.1) (rayDecode z.2.1) t (hvalue (z.2.2.1 - z.2.2.2 t))) ?_
    filter_upwards [hread, (hD t).bank] with x h1 h2
    rw [h1.1, h1.2.1, h1.2.2.1, h1.2.2.2 t]; exact h2
  have hgreen : ∀ᵐ a ∂ν, ∀ t : ℚ, GreenGiven (κ a) (readSigma (κ a) (recd t)) (fun y => y.2.2 t) (fun _ => 0)
      fun y => off (rayDecode a) (rayDecode y.1) t := by
    refine ae_all_iff.2 fun t => ?_
    refine green_fibre (measurable_recd t) ((measurable_pi_apply t).comp (measurable_snd.comp measurable_snd))
      (A := fun a y => off (rayDecode a) (rayDecode y.1) t) (htr (q := fun z => Hol (off (rayDecode z.1)
        (rayDecode z.2.1) t)) ?_) ?_
    · filter_upwards [hread, hol_off S t] with x h1 h2
      rw [h1.1, h1.2.1]; exact h2
    · rw [← hdis]
      have h1 : GreenGiven P (readSigma P fun x => ((Z x).1, recd t (Z x).2)) (fun x => (Z x).2.2.2 t) (fun _ => 0)
          (fun x => off (rayDecode (Z x).1) (rayDecode (Z x).2.1) t) := by
        have h2 := N26_1Fin.greenGiven_congr (hD t).green (ae_of_all _ fun _ => rfl) (A' := fun x =>
          off (rayDecode (Z x).1) (rayDecode (Z x).2.1) t) (hread.mono fun x hx => by rw [hx.1, hx.2.1])
        have h3 := green_field_congr (hread.mono fun x hx => (hx.2.2.2 t).symm) h2
        have h4 : (readSigma P fun x => ((Z x).1, recd t (Z x).2)) = readSigma P fun x =>
            ((rayCode (e x 0), rayCode ((nu e j x).absolute t)), gr p h j x - D t x) := by
          refine Eq.trans (readSigma_congr (G := fun x =>
            (rayCode (e x 0), rayCode ((nu e j x).absolute t), gr p h j x - D t x)) ?_) ?_
          · filter_upwards [hread, hZe] with x h5 h6
            refine Prod.ext (by rw [h6]) (Prod.ext ?_ ?_)
            · show rayCode ((rayDecode (Z x).2.1).absolute t) = _
              rw [h5.2.1]
            · show (Z x).2.2.1 - (Z x).2.2.2 t = _
              rw [h5.2.2.1, h5.2.2.2 t]
          · exact readSigma_equiv (F := fun x => ((rayCode (e x 0), rayCode ((nu e j x).absolute t)),
              gr p h j x - D t x)) (u := fun z => (z.1.1, z.1.2, z.2)) (v := fun z => ((z.1, z.2.1), z.2.2))
              (by fun_prop) (by fun_prop) fun _ => rfl
        rw [h4]; exact h3
      obtain ⟨g, -, hg0, hg⟩ := greenGiven_map hZM hP (N24_2Fin.stdAe_std _)
        (F' := fun z : RayPath × Fib => (z.1, recd t z.2)) (measurable_fst.prodMk
          ((measurable_recd t).comp measurable_snd)).aemeasurable (ae_of_all _ fun _ => rfl)
        (h' := fun z => z.2.2.2 t) ((measurable_pi_apply t).comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
        (fun _ => rfl) (A' := fun z => off (rayDecode z.1) (rayDecode z.2.1) t) (ae_of_all _ fun _ => rfl) h1
      exact N26_1Fin.greenGiven_congr hg (ae_map_of_ae' hZM hP (N24_2Fin.stdAe_std _)
        (hg0.mono fun x hx => hx.symm)) (ae_of_all _ fun _ => rfl)
  have hlaw : ∀ᵐ a ∂ν, LensFields p (θ 0) (θ 1) (rayDecode a).sequence ((κ a).map fun y => y.2.1) := by
    obtain ⟨K, hK, hKf⟩ := conditional_fields h29_5 hp hk S.fam hd
    have hg : Measurable fun y : Fib => y.2.1 := measurable_fst.comp measurable_snd
    have h1 := N73_1Fin.given_map_right (given_of_disint hZM hdis) hg
    obtain ⟨dec, hdm, hdec⟩ := exists_dec hp hk
    set T : PlaneRay → Ray := (aem_sequence hp).mk _ with hT
    have hTm : Measurable T := (aem_sequence hp).measurable_mk
    have hTe : ∀ᵐ e ∂p.rayLaw, T e = e.sequence := (aem_sequence hp).ae_eq_mk.mono fun _ h => h.symm
    have h2 : ∀ᵐ x ∂P, T (e x 0) = (e x 0).sequence := ae_of_ae_map (S.meas_e 0) (h3.symm ▸ hTe)
    have h4 : ∀ᵐ x ∂P, dec (e x 0).sequence = e x 0 := ae_of_ae_map (S.meas_e 0) (h3.symm ▸ hdec)
    have hκm : Measurable fun a => (κ a).map fun y : Fib => y.2.1 := (Measure.measurable_map _ hg).comp κ.measurable
    have h5 : Given P (fun x => (γ x 0).ground) ((fun y : Fib => y.2.1) ∘ fun x => (Z x).2)
        fun s => (κ (rayCode (dec s))).map fun y => y.2.1 := by
      refine N73_1Fin.given_push h1 (hTm.comp measurable_rayDecode) ?_
        (hκm.comp (measurable_rayCode.comp hdm)) (fun s => (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).2 inferInstance) ?_
      · filter_upwards [S.frozen, hread, h2] with x h6 h7 h8
        show (γ x 0).ground = T (rayDecode (Z x).1)
        rw [h7.1, h8, h6.1]
      · filter_upwards [hread, hZe, h2, h4] with x h6 h7 h8 h9
        show (κ (rayCode (dec (T (rayDecode (Z x).1))))).map _ = (κ (Z x).1).map _
        rw [h6.1, h8, h9, h7]
    have h6 : Given P (fun x => (γ x 0).ground) ((fun y : Fib => y.2.1) ∘ fun x => (Z x).2) K := by
      refine RMk.given_congr hK (EventuallyEq.refl _ _) ?_
      filter_upwards [S.frozen, hread] with x h7 h8
      show (γ x 0).groundField p (h x) = (Z x).2.2.1
      rw [h8.2.2.1, h7.2.2]
    refine htr1 (q := fun a => LensFields p (θ 0) (θ 1) (rayDecode a).sequence ((κ a).map fun y => y.2.1)) ?_
    filter_upwards [N27_1Fin.given_unique h6 h5 (N24_2Fin.stdAe_std _), ae_of_ae_map hK.1 hKf, S.frozen, hread, hZe, h4]
      with x h7 h8 h9 h10 h11 h12
    rw [h9.1] at h7 h8
    rw [h7, h12] at h8
    rw [h10.1]
    rw [h11]
    exact h8
  filter_upwards [hclean, hpair, hharm, hbank, hgreen, hlaw] with a h1 h2 h3 h4 h5 h6
  refine ⟨inferInstance, N24_2Fin.stdAe_std _, h1, measurable_rayDecode.comp_aemeasurable measurable_fst.aemeasurable,
    (measurable_fst.comp measurable_snd).aemeasurable,
    fun t => ((measurable_pi_apply t).comp (measurable_snd.comp measurable_snd)).aemeasurable, h2, fun l hl => ?_, h5, h3, h4⟩
  have h7 := h6.1 l hl
  have hg : Measurable fun y : Fib => y.2.1 := measurable_fst.comp measurable_snd
  exact ⟨h7.1.comp_measurable hg, (AEMeasurable.map_map_of_aemeasurable h7.1 hg.aemeasurable).symm.trans h7.2⟩

end IGBlueprint.Lib.N29_8Plane
