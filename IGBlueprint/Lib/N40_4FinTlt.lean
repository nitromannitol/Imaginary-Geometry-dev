import IGBlueprint.Lib.N40_4FinSlw
import IGBlueprint.Lib.N40_4FinEqu
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/-!
# Node 40.4: the Cameron and Martin rule for the field given the walls

`trans_ae`: almost sure properties of the walls and the field hold for the field given the walls. `Off f`: the walls avoid the
support of `f`. `tilt_ker`: for almost all walls which avoid the support of `f`, the law of the field given the walls is moved
by `f` as a Gaussian field with the Dirichlet energy.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N40_2Rep LQGMetric LQGMetric.MarkovZB
open IGBlueprint.Lib.N22_1Fin (SamePast Leaves slide StdAe Good lapT mass_lapT tiltW dirFld map_slide measurable_slide dirCoord slide_slide slide_zero)

variable {p : Seed} {K : ℝ}

section Trans
variable {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace Y] {P : Measure Ω}
  [IsFiniteMeasure P] {F : Ω → X} {G : Ω → Y} {k : X → Measure Y}

theorem stdAe_prod {μ : Measure (X × Y)} (h : StdAe (μ.map Prod.fst)) : StdAe μ := by
  obtain ⟨S, _, _, c, d, hc, hd, h1⟩ := h
  exact ⟨S × Y, inferInstance, inferInstance, fun z => (c z.1, z.2), fun z => (d z.1, z.2),
    (hc.comp measurable_fst).prodMk measurable_snd, (hd.comp measurable_fst).prodMk measurable_snd,
    (ae_of_ae_map measurable_fst.aemeasurable h1).mono fun z hz => Prod.ext hz rfl⟩

omit [StandardBorelSpace Y] in
/-- A kernel for the conditional law. -/
theorem exists_cl [Nonempty Y] (h : Given P F G k) : ∃ L : Kernel X Y, IsMarkovKernel L ∧ (∀ᵐ x ∂P.map F, k x = L x) ∧
    P.map (fun ω => (F ω, G ω)) = (P.map F) ⊗ₘ L := by
  obtain ⟨L, hL, he⟩ := N7_3Fin.exists_kernel_of_given h
  have h1 := N7_3Fin.cl_of_given h (ae_of_ae_map h.1 he)
  refine ⟨L, hL, he, Measure.ext_of_lintegral _ fun f hf => ?_⟩
  rw [lintegral_map' hf.aemeasurable (h.1.prodMk h.2.1), h1.test f hf, Measure.lintegral_compProd hf,
    lintegral_map' hf.lintegral_kernel_prod_right'.aemeasurable h.1]

/-- **Almost sure properties given the data.** -/
theorem trans_ae [Nonempty Y] (h : Given P F G k) (hP : StdAe P) (hF : StdAe (P.map F)) {q : X → Y → Prop}
    (hq : ∀ᵐ ω ∂P, q (F ω) (G ω)) : ∀ᵐ x ∂P.map F, ∀ᵐ y ∂k x, q x y := by
  obtain ⟨L, hL, he, hm⟩ := exists_cl h
  have hs : StdAe (P.map fun ω => (F ω, G ω)) := by
    refine stdAe_prod ?_
    rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable (h.1.prodMk h.2.1)]
    exact hF
  have h1 : ∀ᵐ z ∂P.map (fun ω => (F ω, G ω)), q z.1 z.2 := by
    have hf := h.1.prodMk h.2.1
    rw [Measure.map_congr hf.ae_eq_mk] at hs ⊢
    refine N22_1Fin.ae_map_of_ae' hf.measurable_mk hP hs ?_
    filter_upwards [hq, hf.ae_eq_mk] with ω a1 a2
    rwa [← a2]
  rw [hm] at h1
  filter_upwards [Measure.ae_ae_of_ae_compProd h1, he] with x a1 a2
  rw [a2]; exact a1
end Trans

theorem good_walls (hp : p.sector K) : ∀ᵐ h ∂wpField p.r, (∀ n, (walls p h).1 n ∈ Good) ∧ ∀ n, (walls p h).2 n ∈ Good := by
  filter_upwards [ae_nice_origin hp (π/2), ae_nice_origin hp (3*π/2), ray_turned hp (π/2), ray_turned hp (3*π/2)]
    with x ⟨e, i, he, hi⟩ ⟨e', i', he', hi'⟩ a1 a2
  obtain ⟨m, hm⟩ := sector_shift p x
  constructor
  · intro n
    show (originRay p (π/2) (sectorField p x)).sequence n ∈ Good
    rw [hm, a1, hi, PlaneTurn.addIndex_addIndex]; exact N32_3Fin.good_seq he _ n
  · intro n
    show (originRay p (3*π/2) (sectorField p x)).sequence n ∈ Good
    rw [hm, a2, hi', PlaneTurn.addIndex_addIndex]; exact N32_3Fin.good_seq he' _ n

theorem prob_wp (hp : p.sector K) : IsProbabilityMeasure (wpField p.r) :=
  (N22_1Fin.isWPField_wpField (N21_3Fin.r_pos hp.2.2.1)).1

theorem std_walls (hp : p.sector K) (hW : AEMeasurable (walls p) (wpField p.r)) : StdAe ((wpField p.r).map (walls p)) :=
  N29_9Fin.stdAe_rays ((ae_map_iff hW meas_good).2 (good_walls hp))

/-! ### The rule -/

/-- A slide of the plane. -/
abbrev Sl := zsSub ((⊤ : Opens ℂ) : Set ℂ)

/-- The density of the slide. -/
def dens (f : Sl) (h : PlaneField) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (h (lapT f) - gradEnergy f.1 / 2))

/-- The walls keep a distance from the support. -/
def Off (f : Sl) : Set Walls := {d | ∃ m : ℕ, ∀ (n : ℕ) (q : ℚ), (1 / (m + 1) : ℝ≥0∞) ≤ infEDist ((d.1 n).η q) (tsupport f.1) ∧
  (1 / (m + 1) : ℝ≥0∞) ≤ infEDist ((d.2 n).η q) (tsupport f.1)}

theorem measurableSet_off (f : Sl) : MeasurableSet (Off f) := by
  have h (n : ℕ) (q : ℚ) : Measurable fun w : Ray => infEDist ((w n).η q) (tsupport f.1) :=
    measurable_infEDist.comp ((N22_1Fin.measurable_rayη q).comp (measurable_pi_apply n))
  have e : Off f = ⋃ m : ℕ, ⋂ (n : ℕ) (q : ℚ), {d : Walls | (1 / (m + 1) : ℝ≥0∞) ≤ infEDist ((d.1 n).η q) (tsupport f.1)} ∩
      {d : Walls | (1 / (m + 1) : ℝ≥0∞) ≤ infEDist ((d.2 n).η q) (tsupport f.1)} := by
    ext d; simp only [Off, mem_ofPred_eq, mem_iUnion, mem_iInter, mem_inter_iff]
  rw [e]
  exact MeasurableSet.iUnion fun m => MeasurableSet.iInter fun n => MeasurableSet.iInter fun q =>
    (measurableSet_le measurable_const ((h n q).comp measurable_fst)).inter
      (measurableSet_le measurable_const ((h n q).comp measurable_snd))

theorem avoid_of {e : PlaneRay} (he : N28_4Fin.Nice e) (j : ℤ) {A : Set ℂ} {ε : ℝ≥0∞} (hε : 0 < ε)
    (h : ∀ (n : ℕ) (q : ℚ), ε ≤ infEDist (((e.addIndex j).sequence n).η q) A) (T : ℝ) : Disjoint A (e.trace T) := by
  have hg := he.full.st.1
  have key : ∀ t, ε ≤ infEDist (e.η t) A := fun t => by
    obtain ⟨n, hn⟩ := he.exit_unbounded t
    have hc : IsClosed {s : ℝ | ε ≤ infEDist (e.η (min (e.exitTime (exhauster ⊤ n)) s)) A} :=
      isClosed_le continuous_const (continuous_infEDist.comp (hg.2.1.comp (continuous_const.min continuous_id)))
    have h1 : (univ : Set ℝ) ⊆ {s : ℝ | ε ≤ infEDist (e.η (min (e.exitTime (exhauster ⊤ n)) s)) A} := by
      rw [← Rat.denseRange_cast.closure_eq]
      exact closure_minimal (range_subset_iff.2 fun q => h n q) hc
    have h2 : ε ≤ infEDist (e.η (min (e.exitTime (exhauster ⊤ n)) t)) A := h1 (mem_univ t)
    rwa [min_eq_right (hn n le_rfl).le] at h2
  have h0 : ε ≤ infEDist 0 A := by
    have h3 : Tendsto e.η atBot (𝓝 0) := (he.full.can.2 0).1.1
    exact ge_of_tendsto (((continuous_infEDist (s := A)).tendsto 0).comp h3) (Eventually.of_forall key)
  refine disjoint_left.2 fun z hz hzT => ?_
  have h4 : ε ≤ infEDist z A := by
    rcases hzT with rfl | ⟨t, -, rfl⟩
    · exact h0
    · exact key t
  rw [infEDist_zero_of_mem hz] at h4
  exact absurd h4 (not_le.2 hε)

theorem off_avoid (hp : p.sector K) (f : Sl) : ∀ᵐ x ∂wpField p.r, walls p x ∈ Off f →
    (∀ T, Disjoint (tsupport f.1) ((originRay p (π/2) x.rep).trace T)) ∧
      ∀ T, Disjoint (tsupport f.1) ((originRay p (3*π/2) x.rep).trace T) := by
  filter_upwards [ae_nice_origin hp (π/2), ae_nice_origin hp (3*π/2), ray_turned hp (π/2), ray_turned hp (3*π/2)]
    with x ⟨e, i, he, hi⟩ ⟨e', i', he', hi'⟩ a1 a2 ⟨m, hm⟩
  obtain ⟨n, hn⟩ := sector_shift p x
  have hε : (0:ℝ≥0∞) < 1 / (m + 1) := ENNReal.div_pos one_ne_zero (by finiteness)
  have e1 : (walls p x).1 = (e.addIndex (i + n)).sequence := by
    show (originRay p (π/2) (sectorField p x)).sequence = _
    rw [hn, a1, hi, PlaneTurn.addIndex_addIndex]
  have e2 : (walls p x).2 = (e'.addIndex (i' + n)).sequence := by
    show (originRay p (3*π/2) (sectorField p x)).sequence = _
    rw [hn, a2, hi', PlaneTurn.addIndex_addIndex]
  rw [e1, e2] at hm
  exact ⟨fun T => by rw [hi]; exact avoid_of he _ hε (fun n q => (hm n q).1) T,
    fun T => by rw [hi']; exact avoid_of he' _ hε (fun n q => (hm n q).2) T⟩

/-- The slide off the walls. -/
theorem slid (hp : p.sector K) (f : Sl) : ∀ᵐ x ∂wpField p.r, (walls p (slide (regular ⊤ f.1) x) ∈ Off f ↔ walls p x ∈ Off f) ∧
    (walls p x ∈ Off f → sectorField p (slide (regular ⊤ f.1) x) = sectorField p x + regular ⊤ f.1 ∧
      walls p (slide (regular ⊤ f.1) x) = walls p x) := by
  have hr : 0 < p.r := N21_3Fin.r_pos hp.2.2.1
  have h (f : Sl) : ∀ᵐ x ∂wpField p.r, walls p x ∈ Off f → sectorField p (slide (regular ⊤ f.1) x) = sectorField p x + regular ⊤ f.1 ∧
      walls p (slide (regular ⊤ f.1) x) = walls p x := by
    filter_upwards [sector_slid hp f, off_avoid hp f] with x a1 a2 a3
    obtain ⟨-, -, -, -, -, h1, h2⟩ := a1 (a2 a3).1 (a2 a3).2
    exact ⟨h1, h2⟩
  have hn : Off (-f) = Off f := by
    have : tsupport (-f : Sl).1 = tsupport f.1 := by
      show closure (Function.support (-f.1)) = _
      rw [Function.support_neg]; rfl
    unfold Off; rw [this]
  filter_upwards [h f, slide_ae hr f (h (-f))] with x a1 a2
  refine ⟨⟨fun h1 => ?_, fun h1 => (a1 h1).2 ▸ h1⟩, a1⟩
  have h2 := (a2 (hn ▸ h1)).2
  have h3 : regular ⊤ f.1 + regular ⊤ (-f : Sl).1 = 0 := by
    have e1 := dirFld_eq f 1
    have e2 := dirFld_eq f (-1)
    have e3 : ((-1 : ℝ) • f : Sl) = -f := neg_one_smul ℝ f
    rw [one_smul] at e1
    rw [e3] at e2
    rw [← e1, ← e2]
    show (1 : ℝ) • regular ⊤ f.1 + (-1 : ℝ) • regular ⊤ f.1 = 0
    rw [← add_smul, add_neg_cancel, zero_smul]
  rw [slide_slide hr, h3, slide_zero hr] at h2
  rw [h2]; exact h1

theorem dens_sector (f : Sl) (x : WPField p.r) :
    dens f (sectorField p x) = ENNReal.ofReal (Real.exp (1 * dirCoord f x - 1 ^ 2 * gradEnergy f.1 / 2)) := by
  obtain ⟨n, hn⟩ := sector_shift p x
  unfold dens dirCoord
  rw [hn, N25_2Pin.shift_apply, mass_lapT, mul_zero, add_zero, one_mul, one_pow, one_mul]

theorem measurable_dens (f : Sl) : Measurable (dens f) :=
  ((((measurable_distOn_apply _).sub_const _).exp)).ennreal_ofReal

/-- **The rule for the walls and the field.** -/
theorem tilt_event (hp : p.sector K) (hW : AEMeasurable (walls p) (wpField p.r)) (hX : AEMeasurable (sectorField p) (wpField p.r))
    (f : Sl) {D : Set Walls} (hD : MeasurableSet D) {B : Set PlaneField} (hB : MeasurableSet B) :
    wpField p.r {x | walls p x ∈ D ∩ Off f ∧ sectorField p x + regular ⊤ f.1 ∈ B} =
      ∫⁻ x in {x | walls p x ∈ D ∩ Off f ∧ sectorField p x ∈ B}, dens f (sectorField p x) ∂wpField p.r := by
  have hr : 0 < p.r := N21_3Fin.r_pos hp.2.2.1
  set A : Set (WPField p.r) := {x | walls p x ∈ D ∩ Off f ∧ sectorField p x ∈ B} with hA
  have hAm : NullMeasurableSet A (wpField p.r) :=
    (hW.nullMeasurableSet_preimage (hD.inter (measurableSet_off f))).inter (hX.nullMeasurableSet_preimage hB)
  have hS := measurable_slide (V := ⊤) hr (dirFld ⊤ f 1)
  have e : regular ⊤ f.1 = dirFld ⊤ f 1 := by rw [dirFld_eq, one_smul]
  have h1 : tiltW (r := p.r) f 1 A = ∫⁻ x in A, dens f (sectorField p x) ∂wpField p.r := by
    unfold tiltW
    rw [withDensity_apply₀ _ hAm]
    simp only [dens_sector]
  have hAm' : NullMeasurableSet A ((wpField p.r).map (slide (dirFld ⊤ f 1))) := by
    rw [map_slide hr]; exact hAm.mono_ac (withDensity_absolutelyContinuous _ _)
  rw [← h1, ← map_slide hr, Measure.map_apply₀ hS.aemeasurable hAm']
  refine measure_congr ?_
  filter_upwards [slid hp f] with x ⟨a1, a2⟩
  rw [e] at a1 a2
  refine propext ?_
  show (walls p x ∈ D ∩ Off f ∧ sectorField p x + regular ⊤ f.1 ∈ B) ↔
    walls p (slide (dirFld ⊤ f 1) x) ∈ D ∩ Off f ∧ sectorField p (slide (dirFld ⊤ f 1) x) ∈ B
  rw [e]
  constructor
  · rintro ⟨⟨b1, b2⟩, b3⟩
    rw [(a2 b2).1, (a2 b2).2]; exact ⟨⟨b1, b2⟩, b3⟩
  · rintro ⟨⟨b1, b2⟩, b3⟩
    have b2' := a1.1 b2
    rw [(a2 b2').1] at b3; rw [(a2 b2').2] at b1
    exact ⟨⟨b1, b2'⟩, b3⟩

/-- **The rule for the field given the walls.** -/
theorem tilt_ker (hp : p.sector K) {J : Walls → Measure PlaneField} (hJ : Given (wpField p.r) (walls p) (sectorField p) J) (f : Sl) :
    ∀ᵐ d ∂(wpField p.r).map (walls p), d ∈ Off f →
      (J d).map (fun h => h + regular ⊤ f.1) = (J d).withDensity (dens f) := by
  have := prob_wp hp
  have hadd : Measurable fun h : PlaneField => h + regular ⊤ f.1 := N25_2.measurable_add_fld _
  obtain ⟨L, hL, he, hm⟩ := exists_cl hJ
  set ν := (wpField p.r).map (walls p) with hν
  have hoff := measurableSet_off f
  have hpr := hJ.1.prodMk hJ.2.1
  have h1 : ∀ B : Set PlaneField, MeasurableSet B → ∀ᵐ d ∂ν.restrict (Off f), L d ((fun h => h + regular ⊤ f.1) ⁻¹' B) =
      ∫⁻ h in B, dens f h ∂L d := fun B hB => by
    have m2 : Measurable fun z : Walls × PlaneField => B.indicator (dens f) z.2 :=
      ((measurable_dens f).indicator hB).comp measurable_snd
    have k2 : ∀ d, ∫⁻ h in B, dens f h ∂L d = ∫⁻ h, B.indicator (dens f) h ∂L d := fun d => (lintegral_indicator hB _).symm
    simp only [k2]
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (L.measurable_coe (hadd hB)) m2.lintegral_kernel_prod_right' fun D hD _ => ?_
    rw [Measure.restrict_restrict hD]
    have hE := hD.inter hoff
    have m3 : Measurable (((D ∩ Off f) ×ˢ B).indicator fun z : Walls × PlaneField => dens f z.2) :=
      ((measurable_dens f).comp measurable_snd).indicator (hE.prod hB)
    have a1 : ∫⁻ d in D ∩ Off f, L d ((fun h => h + regular ⊤ f.1) ⁻¹' B) ∂ν =
        wpField p.r {x | walls p x ∈ D ∩ Off f ∧ sectorField p x + regular ⊤ f.1 ∈ B} := by
      have b1 : wpField p.r {x | walls p x ∈ D ∩ Off f ∧ sectorField p x + regular ⊤ f.1 ∈ B} =
          (ν ⊗ₘ L) ((D ∩ Off f) ×ˢ ((fun h => h + regular ⊤ f.1) ⁻¹' B)) := by
        rw [← hm, Measure.map_apply_of_aemeasurable hpr (hE.prod (hadd hB))]; rfl
      rw [b1, Measure.compProd_apply_prod hE (hadd hB)]
    have a2 : ∫⁻ d in D ∩ Off f, ∫⁻ h, B.indicator (dens f) h ∂L d ∂ν =
        ∫⁻ x in {x | walls p x ∈ D ∩ Off f ∧ sectorField p x ∈ B}, dens f (sectorField p x) ∂wpField p.r := by
      have hAm : NullMeasurableSet {x | walls p x ∈ D ∩ Off f ∧ sectorField p x ∈ B} (wpField p.r) :=
        (hJ.1.nullMeasurableSet_preimage hE).inter (hJ.2.1.nullMeasurableSet_preimage hB)
      rw [← lintegral_indicator₀ hAm]
      have b1 : ∫⁻ x, {x | walls p x ∈ D ∩ Off f ∧ sectorField p x ∈ B}.indicator (fun x => dens f (sectorField p x)) x ∂wpField p.r =
          ∫⁻ z, ((D ∩ Off f) ×ˢ B).indicator (fun z => dens f z.2) z ∂(ν ⊗ₘ L) := by
        rw [← hm, lintegral_map' m3.aemeasurable hpr]
        rfl
      rw [b1, Measure.lintegral_compProd m3, ← lintegral_indicator hE]
      refine lintegral_congr fun d => ?_
      by_cases hd : d ∈ D ∩ Off f
      · rw [indicator_of_mem hd]
        refine lintegral_congr fun h => ?_
        by_cases hh : h ∈ B
        · rw [indicator_of_mem hh, indicator_of_mem (show (d, h) ∈ (D ∩ Off f) ×ˢ B from ⟨hd, hh⟩)]
        · rw [indicator_of_notMem hh, indicator_of_notMem fun h' : (d, h) ∈ (D ∩ Off f) ×ˢ B => hh h'.2]
      · rw [indicator_of_notMem hd]
        refine (lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun h => ?_)).symm
        exact indicator_of_notMem (fun h' : (d, h) ∈ (D ∩ Off f) ×ˢ B => hd h'.1) _
    rw [a1, a2]; exact tilt_event hp hJ.1 hJ.2.1 f hD hB
  have h2 := ae_all_iff.2 fun s => h1 _ (AeFactor.measurableSet_piGen (Y := PlaneField) s)
  rw [ae_restrict_iff' hoff] at h2
  filter_upwards [h2, he] with d a1 a2 hd
  rw [a2]
  have : IsFiniteMeasure ((L d).map fun h => h + regular ⊤ f.1) := inferInstance
  refine AeFactor.ext_piGen fun s => ?_
  have hs := AeFactor.measurableSet_piGen (Y := PlaneField) s
  rw [Measure.map_apply hadd hs, withDensity_apply _ hs]
  exact a1 hd s

end IGBlueprint.Lib.N40_4Fin
