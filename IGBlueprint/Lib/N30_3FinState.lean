import IGBlueprint.Lib.N30_3FinNorm

/-!
# Node 30.3: the state of a geometric schedule under a translation of the field

`state_shift`: on the event that all observed sets lie where `v` is locally a constant integer, the
state of the schedule for the normalized rays, the integers at time zero and the field have, under
the density of the translation, the law of the translated data; the state itself does not change.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N30_3Fin

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N30_2Rec
  IGBlueprint.Lib.N30_2Meas IGBlueprint.Lib.N30_2FinG LQGMetric LQGMetric.MarkovHarm
  LQGMetric.MarkovZB

/-! ### The flat set -/

theorem isOpen_flat (v : ℂ → ℝ) : IsOpen (Flat v) := by
  have : Flat v = ⋃ j : ℤ, {x | ∀ᶠ y in 𝓝 x, v y = j} := by ext x; simp [Flat]
  rw [this]
  exact isOpen_iUnion fun j => isOpen_setOfPred_eventually_nhds

/-- The flat set inside `U`. -/
def flatW (v : ℂ → ℝ) (U : Window) : Window := ⟨Flat v ∩ points U, (isOpen_flat v).inter U.isOpen⟩

theorem flat_value {v : ℂ → ℝ} {x : ℂ} (h : x ∈ Flat v) : ∀ᶠ y in 𝓝 x, v y = (⌊v x⌋ : ℤ) := by
  obtain ⟨j, hj⟩ := h
  have : v x = j := hj.self_of_nhds
  rwa [this, Int.floor_intCast]

/-- On a connected set inside the flat set the value is constant. -/
theorem flat_const {v : ℂ → ℝ} (hv : Continuous v) {S : Set ℂ} (hS : IsPreconnected S)
    (hSF : S ⊆ Flat v) {x y : ℂ} (hx : x ∈ S) (hy : y ∈ S) : v x = v y := by
  have h1 : IsPreconnected (v '' S) := hS.image v hv.continuousOn
  have h2 : v '' S ⊆ range (Int.cast : ℤ → ℝ) := by
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨j, hj⟩ := hSF hw
    exact ⟨j, hj.self_of_nhds.symm⟩
  have h3 : (range (Int.cast : ℤ → ℝ)).Countable := countable_range _
  exact h3.isTotallyDisconnected _ h2 h1 (mem_image_of_mem v hx) (mem_image_of_mem v hy)

theorem constOn_wins {v : ℂ → ℝ} (hv : Continuous v) {U : Window} {z : ℂ} {W : ℕ → Window}
    (hW : Wins (flatW v U) z W) (k : ℕ) : ConstOn v (W k) z ⌊v z⌋ := by
  refine ⟨{x | ∀ᶠ y in 𝓝 x, v y = (⌊v z⌋ : ℤ)}, isOpen_setOfPred_eventually_nhds, fun w hw => ?_,
    fun y hy => hy.self_of_nhds⟩
  have hS : IsPreconnected ((fun w => w + z) '' closure (points (W k))) :=
    (hW.conn k).closure.isPreconnected.image _ (by fun_prop)
  have hSF : (fun w => w + z) '' closure (points (W k)) ⊆ Flat v := by
    rintro _ ⟨w, hw, rfl⟩; exact (hW.sub k w hw).1
  have h1 : v (w + z) = v z := flat_const hv hS hSF (mem_image_of_mem _ hw)
    ⟨0, subset_closure (hW.zero k), zero_add z⟩
  have := flat_value (hSF (mem_image_of_mem _ hw))
  rwa [h1] at this

/-! ### The state -/

variable {n m : ℕ} {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {b : Background} {p : Seed}
  {z : Fin n → ℂ} {θ : Fin n → ℝ} {h : Ω → Fld b.U} {γ : Ω → Fin n → Ray} {s : Ω → Schedule n m}
  {O : Window} {W : Fin n → ℕ → Window}

/-- The state of the schedule for the normalized rays. -/
def sta (U : Window) (z : Fin n → ℂ) (W : Fin n → ℕ → Window) (g : Fin n → Ray)
    (s : Schedule n m) : St n := state U z (nrm U z W g) (List.ofFn s)

theorem rg_nrm {U : Window} {g : Fin n → Ray} (h : ∀ i, Rg p (around U (z i)) (g i)) (i : Fin n) :
    Rg p (around U (z i)) (nrm U z W g i) := (h i).addIndex _

section

variable (hγ : ∀ l, AEMeasurable (fun x => γ x l) P)
  (hrg : ∀ᵐ x ∂P, ∀ i, Rg p (around b.U (z i)) (γ x i))
  (hW : ∀ l, Wins O (z l) (W l)) (hin : ∀ l k, insideCompactly (W l k) (around b.U (z l)))
  (ha : Schedule.adapted b.U z P γ s .geometric)
include hγ hrg hW hin

theorem aemeasurable_nrm : AEMeasurable (fun x => nrm b.U z W (γ x)) P := by
  have h1 := aemeasurable_stops hγ hrg hW hin
  refine aemeasurable_pi_iff.2 fun l => ?_
  have h2 : AEMeasurable (fun x => (γ x l, -lab (stops b.U z W (γ x)) l)) P :=
    (hγ l).prodMk (((measurable_pi_apply l).comp measurable_lab).comp_aemeasurable h1).neg
  exact measurable_rayAddIndex.comp_aemeasurable h2

include ha

theorem aemeasurable_sta : AEMeasurable (fun x => sta b.U z W (γ x) (s x)) P := by
  obtain ⟨F, hF, hFe⟩ := exists_state b.U z m
  refine (hF.comp_aemeasurable ((aemeasurable_nrm hγ hrg hW hin).prodMk ha.1)).congr ?_
  filter_upwards [hrg] with x hx
  exact hFe _ (gfam_of_rg (rg_nrm hx)) _

theorem exists_reading {B : Set (St n)} (hB : MeasurableSet B) :
    ∃ D : Set (ℕ → Fin n → PlaneRay), MeasurableSet D ∧ ∀ᵐ x ∂P,
      ((∀ i, (s x i).seen b.U z (γ x) ⊆ points O) ∧ sta b.U z W (γ x) (s x) ∈ B ↔
        nor (stops b.U z W (γ x)) ∈ D) := by
  have h1 := all_of_geo (aemeasurable_nrm hγ hrg hW hin) (hrg.mono fun x hx => rg_nrm hx)
    (adapted_spin ha fun x l => -lab (stops b.U z W (γ x)) l)
  have hm : ∀ i k, Measurable[Com (observed fun x => nor (stops b.U z W (γ x))) P]
      fun x => stp b.U (z i) (W i k) (nrm b.U z W (γ x) i) := fun i k => by
    have h2 : Measurable[observed fun x => nor (stops b.U z W (γ x))]
        fun x => nor (stops b.U z W (γ x)) k i := by
      have h3 : Measurable fun R : ℕ → Fin n → PlaneRay => R k i :=
        (measurable_pi_apply i).comp (measurable_pi_apply k)
      exact h3.comp (comap_measurable _)
    exact h2.mono le_com le_rfl
  obtain ⟨_, ⟨D, hD, rfl⟩, hDe⟩ := known_state (hrg.mono fun x hx => rg_nrm hx) hW hin hm h1 hB
  refine ⟨D, hD, hDe.mono fun x hx => ?_⟩
  refine Iff.trans ?_ hx
  show _ ↔ (∀ i, (s x i).seen b.U z (spin (γ x) _) ⊆ points O) ∧ _
  simp only [seen_spin]
  exact Iff.rfl

theorem nullMeasurableSet_seen :
    NullMeasurableSet {x | ∀ i, (s x i).seen b.U z (γ x) ⊆ points O} P := by
  obtain ⟨D, hD, hDe⟩ := exists_reading hγ hrg hW hin ha MeasurableSet.univ
  have h1 : AEMeasurable (fun x => nor (stops b.U z W (γ x))) P :=
    measurable_nor.comp_aemeasurable (aemeasurable_stops hγ hrg hW hin)
  refine (h1.nullMeasurableSet_preimage hD).congr ?_
  filter_upwards [hDe] with x hx
  exact propext ⟨fun h => (hx.2 h).1, fun h => hx.1 ⟨h, mem_univ _⟩⟩

end

/-- **The state under the translation.** -/
theorem state_shift (H : OneShift) (hp : p.good) (hf : RayFamily b p P z θ h γ) (hh : Measurable h)
    (hn : Nonempty (Fin n)) (hrg : ∀ᵐ x ∂P, ∀ i, Rg p (around b.U (z i)) (γ x i))
    (v : zsSub (b.U : Set ℂ)) (c : Fin n → ℤ)
    (hW : ∀ l, Wins O (z l) (W l)) (hin : ∀ l k, insideCompactly (W l k) (around b.U (z l)))
    (hc : ∀ l k, ConstOn v.1 (W l k) (z l) (c l)) (ha : Schedule.adapted b.U z P γ s .geometric)
    {F : St n × (Fin n → ℤ) × Fld b.U → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x in {x | ∀ i, (s x i).seen b.U z (γ x) ⊆ points O},
        F (sta b.U z W (γ x) (s x), lab (stops b.U z W (γ x)), h x) ∂P =
      ∫⁻ x in {x | ∀ i, (s x i).seen b.U z (γ x) ⊆ points O}, wgt b p.r v (h x) *
        F (sta b.U z W (γ x) (s x), fun l => lab (stops b.U z W (γ x)) l +
          (c l + turnN b p.r v (h x)), turnF b p.r v (h x)) ∂P := by
  have hP : IsProbabilityMeasure P := hf.2.1
  have hγ : ∀ l, AEMeasurable (fun x => γ x l) P := fun l => (hf.2.2.2.1 l).2.1
  set E : Set Ω := {x | ∀ i, (s x i).seen b.U z (γ x) ⊆ points O} with hE
  have hEm : NullMeasurableSet E P := nullMeasurableSet_seen hγ hrg hW hin ha
  have hR := aemeasurable_stops hγ hrg hW hin
  have hσ := aemeasurable_sta hγ hrg hW hin ha
  have hν := measurable_lab.comp_aemeasurable hR
  have hN : Measurable fun x => turnN b p.r v (h x) := (measurable_turnN hp hf.1 v).comp hh
  have hT : Measurable fun x => turnF b p.r v (h x) := (measurable_turnF hp hf.1 v).comp hh
  have hw : Measurable fun x => wgt b p.r v (h x) := (measurable_wgt b p.r v).comp hh
  let X : Ω → St n × (Fin n → ℤ) × Fld b.U := fun x =>
    (sta b.U z W (γ x) (s x), lab (stops b.U z W (γ x)), h x)
  let X' : Ω → St n × (Fin n → ℤ) × Fld b.U := fun x =>
    (sta b.U z W (γ x) (s x), fun l => lab (stops b.U z W (γ x)) l + (c l + turnN b p.r v (h x)),
      turnF b p.r v (h x))
  have hX : AEMeasurable X P := hσ.prodMk (hν.prodMk hh.aemeasurable)
  have hν' : AEMeasurable (fun x => fun l => lab (stops b.U z W (γ x)) l +
      (c l + turnN b p.r v (h x))) P := aemeasurable_pi_iff.2 fun l =>
    ((measurable_pi_apply l).comp_aemeasurable hν).add (hN.const_add _).aemeasurable
  have hX' : AEMeasurable X' P := hσ.prodMk (hν'.prodMk hT.aemeasurable)
  let μ := P.restrict E
  have hac : μ.withDensity (fun x => wgt b p.r v (h x)) ≪ P :=
    (withDensity_absolutelyContinuous _ _).trans Measure.restrict_le_self.absolutelyContinuous
  have hXμ : AEMeasurable X μ := hX.mono_measure Measure.restrict_le_self
  have hXν : AEMeasurable X' (μ.withDensity fun x => wgt b p.r v (h x)) := hX'.mono_ac hac
  have hX'μ : AEMeasurable X' μ := hX'.mono_measure Measure.restrict_le_self
  have key : μ.map X = (μ.withDensity fun x => wgt b p.r v (h x)).map X' := by
    have hrect : ∀ (B : Set (St n)) (S : Set ((Fin n → ℤ) × Fld b.U)), MeasurableSet B →
        MeasurableSet S → (μ.map X) (B ×ˢ S) =
          ((μ.withDensity fun x => wgt b p.r v (h x)).map X') (B ×ˢ S) := by
      intro B S hB hS
      obtain ⟨D, hD, hDe⟩ := exists_reading hγ hrg hW hin ha hB
      have hBS := hB.prod hS
      have h1 : Measurable ((B ×ˢ S).indicator (1 : St n × (Fin n → ℤ) × Fld b.U → ℝ≥0∞)) := measurable_one.indicator hBS
      have hG : Measurable fun q : Fld b.U × (ℕ → Fin n → PlaneRay) =>
          D.indicator (1 : (ℕ → Fin n → PlaneRay) → ℝ≥0∞) (nor q.2) * S.indicator 1 (lab q.2, q.1) :=
        ((measurable_one.indicator hD).comp (measurable_nor.comp measurable_snd)).mul
          ((measurable_one.indicator hS).comp ((measurable_lab.comp measurable_snd).prodMk
            measurable_fst))
      have hind : ∀ᵐ x ∂P, ∀ q, E.indicator (fun x => (B ×ˢ S).indicator (1 : St n × (Fin n → ℤ) × Fld b.U → ℝ≥0∞)
          (sta b.U z W (γ x) (s x), q)) x =
            D.indicator 1 (nor (stops b.U z W (γ x))) * S.indicator 1 q := by
        filter_upwards [hDe] with x hx q
        by_cases h2 : nor (stops b.U z W (γ x)) ∈ D
        · obtain ⟨h3, h4⟩ := hx.2 h2
          rw [indicator_of_mem (show x ∈ E from h3), indicator_of_mem h2]
          by_cases h5 : q ∈ S
          · rw [indicator_of_mem h5, indicator_of_mem (show _ ∈ B ×ˢ S from ⟨h4, h5⟩)]; simp
          · rw [indicator_of_notMem h5, indicator_of_notMem (fun h6 => h5 h6.2)]; simp
        · rw [indicator_of_notMem h2, zero_mul]
          by_cases h3 : x ∈ E
          · rw [indicator_of_mem h3, indicator_of_notMem fun h6 => h2 (hx.1 ⟨h3, h6.1⟩)]
          · rw [indicator_of_notMem h3]
      have e1 : (μ.map X) (B ×ˢ S) = ∫⁻ x, D.indicator 1 (nor (stops b.U z W (γ x))) *
          S.indicator 1 (lab (stops b.U z W (γ x)), h x) ∂P := by
        rw [← lintegral_indicator_one hBS, lintegral_map' h1.aemeasurable hXμ,
          ← lintegral_indicator₀ hEm]
        exact lintegral_congr_ae (hind.mono fun x hx => hx _)
      have e2 : ((μ.withDensity fun x => wgt b p.r v (h x)).map X') (B ×ˢ S) =
          ∫⁻ x, wgt b p.r v (h x) * (D.indicator 1 (nor (stops b.U z W (γ x))) *
            S.indicator 1 (fun l => lab (stops b.U z W (γ x)) l + (c l + turnN b p.r v (h x)),
              turnF b p.r v (h x))) ∂P := by
        rw [← lintegral_indicator_one hBS, lintegral_map' h1.aemeasurable hXν]
        refine (lintegral_withDensity_eq_lintegral_mul₀ hw.aemeasurable
          (h1.comp_aemeasurable hX'μ)).trans ?_
        rw [← lintegral_indicator₀ hEm]
        refine lintegral_congr_ae (hind.mono fun x hx => ?_)
        have h2 := hx (fun l => lab (stops b.U z W (γ x)) l + (c l + turnN b p.r v (h x)),
          turnF b p.r v (h x))
        by_cases h3 : x ∈ E
        · rw [indicator_of_mem h3] at h2 ⊢
          exact congrArg (wgt b p.r v (h x) * ·) h2
        · rw [indicator_of_notMem h3] at h2 ⊢
          show 0 = wgt b p.r v (h x) * _
          rw [← h2, mul_zero]
      rw [e1, e2]
      have h3 := rays_seq H hp hf hh hn hrg v c hW hin hc hG
      refine h3.trans (lintegral_congr fun x => ?_)
      show _ * (D.indicator 1 (nor fun k l => (stops b.U z W (γ x) k l).addIndex
          (c l + turnN b p.r v (h x))) * S.indicator 1 (lab fun k l =>
            (stops b.U z W (γ x) k l).addIndex (c l + turnN b p.r v (h x)), _)) = _
      rw [nor_turn, lab_turn]
      rfl
    refine ext_of_generate_finite _ generateFrom_prod.symm isPiSystem_prod ?_ ?_
    · rintro _ ⟨B, hB, S, hS, rfl⟩
      exact hrect B S hB hS
    · rw [← univ_prod_univ]; exact hrect _ _ MeasurableSet.univ MeasurableSet.univ
  have e1 : ∫⁻ x in E, F (X x) ∂P = ∫⁻ q, F q ∂(μ.map X) := (lintegral_map' hF.aemeasurable hXμ).symm
  show ∫⁻ x in E, F (X x) ∂P = _
  rw [e1, key, lintegral_map' hF.aemeasurable hXν]
  exact lintegral_withDensity_eq_lintegral_mul₀ hw.aemeasurable (hF.comp_aemeasurable hX'μ)

end IGBlueprint.Lib.N30_3Fin
