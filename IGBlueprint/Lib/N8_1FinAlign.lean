import IGBlueprint.Lib.N8_1FinJoin
import IGBlueprint.Lib.N4_5CapacityRead

/-!
# Node 8.1, first clause

* `scaled_of_path`: a regular stage whose path is the dilated path of another regular stage is the
  Brownian rescaling of it, for all times;
* `clause_one`: the first clause of node 8.1.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N8_1Fin

open IGBlueprint IGBlueprint.Lib.N7_3Fin

/-- `b` is the stage `a` dilated by `d`, apart from the marks. -/
structure Scaled (d : ℝ≥0) (a b : Stage) : Prop where
  life : b.life = (d : ℝ≥0∞) ^ 2 * a.life
  eta : ∀ t : ℝ≥0, b.η (d ^ 2 * t) = (d : ℂ) * a.η t
  W : ∀ t : ℝ≥0, b.W (d ^ 2 * t) = d * a.W t

theorem eq_all {X : Type*} [TopologicalSpace X] [T2Space X] {f g : ℝ≥0 → X} (hf : Continuous f)
    (hg : Continuous g) (h0 : f 0 = g 0) {L : ℝ≥0∞} (h : ∀ t : ℝ≥0, (t : ℝ≥0∞) < L → f t = g t)
    (hf' : ∀ t : ℝ≥0, L ≤ (t : ℝ≥0∞) → f t = f L.toNNReal)
    (hg' : ∀ t : ℝ≥0, L ≤ (t : ℝ≥0∞) → g t = g L.toNNReal) (t : ℝ≥0) : f t = g t := by
  rcases lt_or_ge (t : ℝ≥0∞) L with ht | ht
  · exact h t ht
  rw [hf' t ht, hg' t ht]
  have hfin : L ≠ ⊤ := (ht.trans_lt ENNReal.coe_lt_top).ne
  set T := L.toNNReal with hT
  have hTL : (T : ℝ≥0∞) = L := ENNReal.coe_toNNReal hfin
  rcases (zero_le : (0 : ℝ≥0) ≤ T).eq_or_lt with h1 | h1
  · rw [← h1]; exact h0
  have : (𝓝[<] T).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, h1⟩
  refine tendsto_nhds_unique ((hf.tendsto T).mono_left nhdsWithin_le_nhds)
    (((hg.tendsto T).mono_left (nhdsWithin_le_nhds (s := Iio T))).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (h s (by rw [← hTL]; exact ENNReal.coe_lt_coe.2 hs)).symm

theorem scaled_of_path {w v' : Word} {a b : Stage} (ha : Facts w a) (hb : Facts v' b) {d : ℝ≥0}
    (hd : 0 < d) (h : b.path = a.path.map (dilation d)) : Scaled d a b := by
  set c : ℝ≥0 := (d ^ 2)⁻¹ with hc
  have hd2 : d ^ 2 ≠ 0 := pow_ne_zero 2 hd.ne'
  have hc0 : c ≠ 0 := inv_ne_zero hd2
  have hsq : (√(c : ℝ))⁻¹ = d := by
    rw [hc, NNReal.coe_inv, NNReal.coe_pow, Real.sqrt_inv, Real.sqrt_sq d.coe_nonneg, inv_inv]
  have hcd : ∀ t : ℝ≥0, c * (d ^ 2 * t) = t := fun t => by
    rw [← mul_assoc, hc, inv_mul_cancel₀ hd2, one_mul]
  set a' := N61_1.sdil c a with ha'
  have hη : ∀ t, a'.η (d ^ 2 * t) = (d : ℂ) * a.η t := fun t => by
    show ((((√(c : ℝ))⁻¹ : ℝ) : ℂ)) * a.η (c * (d ^ 2 * t)) = _
    rw [hcd, hsq]
  have hW : ∀ t, a'.W (d ^ 2 * t) = d * a.W t := fun t => by
    show (√(c : ℝ))⁻¹ * a.W (c * (d ^ 2 * t)) = _
    rw [hcd, hsq]
  have hlife : a'.life = (d : ℝ≥0∞) ^ 2 * a.life := by
    show a.life / c = _
    rw [hc, ENNReal.coe_inv hd2, ENNReal.div_eq_inv_mul, inv_inv, ENNReal.coe_pow]
  have hgen := N61_1.generated_sdil hc0 ha.gen
  have hfr := N61_1.frozen_sdil hc0 ha.frozen
  have hinv : ∀ s : ℝ≥0, d ^ 2 * (c * s) = s := fun s => by
    rw [← mul_assoc, hc, mul_inv_cancel₀ hd2, one_mul]
  have hinj : InjOn a'.η {t : ℝ≥0 | (t : ℝ≥0∞) < a'.life} := by
    intro s hs t ht he
    rw [← hinv s, ← hinv t, hη, hη] at he
    have h1 := mul_left_cancel₀ (by exact_mod_cast hd.ne') he
    have hm : ∀ r : ℝ≥0, (r : ℝ≥0∞) < a'.life → ((c * r : ℝ≥0) : ℝ≥0∞) < a.life := fun r hr => by
      rw [hlife] at hr
      rw [← hinv r, ENNReal.coe_mul, ENNReal.coe_pow] at hr
      exact (ENNReal.mul_lt_mul_iff_right (pow_ne_zero 2 (ENNReal.coe_ne_zero.2 hd.ne'))
        (ENNReal.pow_ne_top ENNReal.coe_ne_top)).1 hr
    have h2 := ha.simple.1 (hm s hs) (hm t ht) h1
    exact mul_left_cancel₀ hc0 h2
  have hW0 : a'.W 0 = 0 := by
    have := hW 0
    rw [mul_zero, ha.zero, mul_zero] at this
    exact this
  have hpath : a'.path = b.path := by rw [ha', N61_1.path_sdil hc0 ha.gen, hsq, h]
  obtain ⟨hl, he⟩ := N4_5CapacityRead.life_eta_eq_of_path_eq hgen hb.gen hinj hb.simple.1 hfr.1
    hb.frozen.1 hW0 hb.zero hpath
  have hWe := N4_5CapacityRead.driver_eq_before_end hgen hb.gen hfr.1 hb.frozen.1 hW0 hb.zero hl he
  have e1 : ∀ t, a'.η t = b.η t := eq_all (N2_5.continuous_eta_of_generated hgen)
    (N2_5.continuous_eta_of_generated hb.gen) (hgen.1.1.trans hb.gen.1.1.symm) (fun t ht => he ht)
    hgen.2.2.1 (by rw [hl]; exact hb.gen.2.2.1)
  have e2 : ∀ t, a'.W t = b.W t := eq_all hfr.1 hb.frozen.1 (hW0.trans hb.zero.symm)
    (fun t ht => hWe ht) (fun t ht => (hfr.2.2.2 t ht).1)
    (by rw [hl]; exact fun t ht => (hb.frozen.2.2.2 t ht).1)
  exact ⟨by rw [← hl, hlife], fun t => by rw [← e1, hη], fun t => by rw [← e2, hW]⟩

theorem Scaled.align {d : ℝ≥0} (hd : 0 < d) {ε : ℝ} (hε : |(d : ℝ) - 1| ≤ ε) {a b : Stage}
    (h : Scaled d a b) : Align ε a b :=
  ⟨d, hd, hε, h.life, fun t _ => ⟨h.eta t, h.W t⟩⟩

variable {w : Word} {v : ℕ → Word}

/-- A uniform bound for the factors. -/
theorem fac_bound (hM : Moving w v) : ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
    ∀ n p, |fac w (v n) p - 1| ≤ ε n := by
  refine ⟨fun n => ∑ x ∈ mk w, |fac w (v n) (realPt x) - 1|, ?_, fun n p => ?_⟩
  · rw [show (0 : ℝ) = ∑ x ∈ mk w, |(1 : ℝ) - 1| by simp]
    exact tendsto_finsetSum _ fun x _ => ((fac_tendsto hM.2.2.2.2 _).sub_const 1).abs
  · by_cases h : atSite w p
    · obtain ⟨x, hx, rfl⟩ := atSite_real h
      exact Finset.single_le_sum (f := fun x => |fac w (v n) (realPt x) - 1|)
        (fun _ _ => abs_nonneg _) hx
    · rw [fac_of_not h, sub_self, abs_zero]
      exact Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem range_fac_finite (w' v' : Word) : (range fun p : Sph => fac w' v' p).Finite := by
  refine ((((mk w').finite_toSet.image realPt).image (fac w' v')).insert 1).subset ?_
  rintro _ ⟨p, rfl⟩
  by_cases h : atSite w' p
  · obtain ⟨x, hx, rfl⟩ := atSite_real h
    exact .inr ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  · exact .inl (fac_of_not h)

/-- The rescaling tested at rational times. -/
def ScaledQ (d : ℝ≥0) : Set (Stage × Stage) :=
  {x | x.2.life = (d : ℝ≥0∞) ^ 2 * x.1.life} ∩
  ({x | decide (Continuous x.1.η) = true} ∩ {x | decide (Continuous x.2.η) = true}) ∩
  ({x | decide (Continuous x.1.W ∧ ∀ s i, Continuous (x.1.V s i)) = true} ∩
    {x | decide (Continuous x.2.W ∧ ∀ s i, Continuous (x.2.V s i)) = true}) ∩
  ⋂ q : ℚ, ({x | x.2.η (d ^ 2 * (q : ℝ).toNNReal) = (d : ℂ) * x.1.η (q : ℝ).toNNReal} ∩
    {x | x.2.W (d ^ 2 * (q : ℝ).toNNReal) = d * x.1.W (q : ℝ).toNNReal})

theorem measurableSet_scaledQ (d : ℝ≥0) : MeasurableSet (ScaledQ d) := by
  obtain ⟨mη, mηb, ml⟩ := N2_5.measurable_stage_obs
  have hD : Measurable fun a : Stage => a.toDrive := measurable_fst.comp N2_6.measurable_stageObs
  have mD := N2_6.measurable_driveObs.comp hD
  have mW : Measurable fun a : Stage => a.W := measurable_fst.comp mD
  have mc : Measurable fun a : Stage =>
      decide (Continuous a.W ∧ ∀ s i, Continuous (a.V s i)) :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp mD))
  refine (((measurableSet_eq_fun (ml.comp measurable_snd)
    ((ml.comp measurable_fst).const_mul _)).inter
    (((mηb.comp measurable_fst) (measurableSet_singleton true)).inter
      ((mηb.comp measurable_snd) (measurableSet_singleton true)))).inter
    (((mc.comp measurable_fst) (measurableSet_singleton true)).inter
      ((mc.comp measurable_snd) (measurableSet_singleton true)))).inter
    (MeasurableSet.iInter fun q => ?_)
  exact (measurableSet_eq_fun ((measurable_pi_apply _).comp (mη.comp measurable_snd))
    (((measurable_pi_apply _).comp (mη.comp measurable_fst)).const_mul _)).inter
    (measurableSet_eq_fun ((measurable_pi_apply _).comp (mW.comp measurable_snd))
    (((measurable_pi_apply _).comp (mW.comp measurable_fst)).const_mul _))

theorem eq_of_rat {X : Type*} [TopologicalSpace X] [T2Space X] {f g : ℝ≥0 → X} (hf : Continuous f)
    (hg : Continuous g) (h : ∀ q : ℚ, f (q : ℝ).toNNReal = g (q : ℝ).toNNReal) (t : ℝ≥0) :
    f t = g t := by
  have h1 := Continuous.ext_on Rat.isDenseEmbedding_coe_real.dense
    (hf.comp continuous_real_toNNReal) (hg.comp continuous_real_toNNReal) (by
      rintro _ ⟨q, rfl⟩; exact h q)
  have := congrFun h1 (t : ℝ)
  simpa using this

theorem scaled_of_scaledQ {d : ℝ≥0} {x : Stage × Stage} (h : x ∈ ScaledQ d) :
    Scaled d x.1 x.2 := by
  obtain ⟨⟨⟨h1, h2, h3⟩, h4, h5⟩, h6⟩ := h
  have h2' : Continuous x.1.η := of_decide_eq_true h2
  have h3' : Continuous x.2.η := of_decide_eq_true h3
  have h4' : Continuous x.1.W := (of_decide_eq_true h4).1
  have h5' : Continuous x.2.W := (of_decide_eq_true h5).1
  have hm : Continuous fun t : ℝ≥0 => d ^ 2 * t := continuous_const.mul continuous_id
  exact ⟨h1, eq_of_rat (h3'.comp hm) (continuous_const.mul h2') fun q => (mem_iInter.1 h6 q).1,
    eq_of_rat (h5'.comp hm) (continuous_const.mul h4') fun q => (mem_iInter.1 h6 q).2⟩

theorem scaledQ_of {w v' : Word} {d : ℝ≥0} {a b : Stage} (ha : Facts w a) (hb : Facts v' b)
    (h : Scaled d a b) : (a, b) ∈ ScaledQ d :=
  ⟨⟨⟨h.life, decide_eq_true (N2_5.continuous_eta_of_generated ha.gen),
    decide_eq_true (N2_5.continuous_eta_of_generated hb.gen)⟩,
    decide_eq_true ⟨ha.frozen.1, ha.frozen.2.1⟩, decide_eq_true ⟨hb.frozen.1, hb.frozen.2.1⟩⟩,
    mem_iInter.2 fun q => ⟨h.eta _, h.W _⟩⟩

/-- **The first clause of node 8.1.** -/
theorem clause_one {k : ℝ} (hk : ordinary k) (hM : Moving w v) (hA : AllowedSplits k w v) :
    ∃ (J : ℕ → Measure (Stage × Stage)) (ε : ℕ → ℝ),
      JoinedStages k w v J ∧ Tendsto ε atTop (𝓝 0) ∧
      HighProb J (fun n p => Align (ε n) p.1 p.2) := by
  obtain ⟨J, hJ, hlim⟩ := shift_coupling hk hM hA
  obtain ⟨ε, hε, hεb⟩ := fac_bound hM
  obtain ⟨G, hG, hG1, hG2⟩ := reader hk hM.1
  choose Gn hGn hGn1 hGn2 using fun n => reader hk (hM.2.1 n)
  have hΨ : ∀ n, Measurable fun p : Curve × Curve => (G p.1, Gn n p.2) := fun n =>
    (hG.comp measurable_fst).prodMk ((hGn n).comp measurable_snd)
  refine ⟨fun n => (J n).map fun p => (G p.1, Gn n p.2), ε, fun n => ⟨?_, ?_⟩, hε, ?_⟩
  · rw [Measure.map_map measurable_fst (hΨ n), ← hG1, ← (hJ n).1,
      Measure.map_map hG measurable_fst]
    rfl
  · rw [Measure.map_map measurable_snd (hΨ n), ← hGn1 n, ← (hJ n).2,
      Measure.map_map (hGn n) measurable_snd]
    rfl
  · have hle : ∀ n, ((J n).map fun p => (G p.1, Gn n p.2)) {x | ¬ Align (ε n) x.1 x.2} ≤
        J n (Bad w (v n)) := fun n => by
      have h1 : ∀ᵐ p ∂J n, (G p.1).path = p.1 ∧ Facts w (G p.1) := by
        have := hG2
        rw [← (hJ n).1] at this
        exact ae_of_ae_map measurable_fst.aemeasurable this
      have h2 : ∀ᵐ p ∂J n, (Gn n p.2).path = p.2 ∧ Facts (v n) (Gn n p.2) := by
        have := hGn2 n
        rw [← (hJ n).2] at this
        exact ae_of_ae_map measurable_snd.aemeasurable this
      have hpos : ∀ p, 0 < fac w (v n) p := fac_pos hM.1.1 (hM.2.1 n).1 (hM.2.2.2.1 n)
      let D : Sph → ℝ≥0 := fun p => ⟨fac w (v n) p, (hpos p).le⟩
      set T : Set (Stage × Stage) := ⋃ d ∈ range D, ScaledQ d with hT
      have hTm : MeasurableSet T := MeasurableSet.biUnion
        ((range_fac_finite w (v n)).preimage NNReal.coe_injective.injOn |>.subset (by
          rintro _ ⟨p, rfl⟩; exact ⟨p, rfl⟩)).countable fun d _ => measurableSet_scaledQ d
      have hTA : T ⊆ {x | Align (ε n) x.1 x.2} := by
        intro x hx
        obtain ⟨_, ⟨p, rfl⟩, h⟩ := mem_iUnion₂.1 hx
        exact (scaled_of_scaledQ h).align (hpos p) (hεb n p)
      refine (measure_mono (compl_subset_compl.2 hTA)).trans ?_
      rw [Measure.map_apply (hΨ n) hTm.compl]
      refine measure_mono_ae ?_
      filter_upwards [h1, h2] with p hp1 hp2 hp hbad
      refine hp (mem_iUnion₂.2 ⟨_, ⟨p.1.finish, rfl⟩, ?_⟩)
      have hbad' : p.2 = shiftC w (v n) p.1 := hbad
      exact scaledQ_of hp1.2 hp2.2 (scaled_of_path hp1.2 hp2.2 (hpos p.1.finish)
        (by rw [hp1.1, hp2.1, hbad']; rfl))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le) hle

end IGBlueprint.Lib.N8_1Fin
