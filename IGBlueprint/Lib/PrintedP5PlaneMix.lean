import IGBlueprint.Lib.N21_2Unique
import IGBlueprint.S29PhaseData

/-!
# IG IV 1.7, the whole plane: the field modulo the period

The whole-plane field modulo `r`, raised by an independent height whose law is the invariant law
of the phases, is a whole-plane field modulo the period `p`. The conditional character of the
original field given this field is zero unless the test is resonant for `p`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real ENNReal

namespace IGBlueprint.PrintedP5

open scoped Classical

open IGBlueprint IGBlueprint.Lib.N21_2

lemma cis_add (a b : ℝ) : cis (a + b) = cis a * cis b := by
  unfold cis
  rw [Complex.ofReal_add, add_mul, Complex.exp_add]

lemma cis_eq_one_iff (u : ℝ) : cis u = 1 ↔ ∃ n : ℤ, u = 2 * π * n := by
  unfold cis
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have h := congrArg Complex.im hn
    simp at h
    rw [h]
    ring
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rw [hn]
    push_cast
    ring

lemma cis_resonant_int {r : ℝ} {φ : Test ⊤} (h : resonant r φ) (j : ℤ) :
    cis ((j * r) * mass φ) = 1 := by
  obtain ⟨n, hn⟩ := h
  refine (cis_eq_one_iff _).2 ⟨j * n, ?_⟩
  rw [mul_assoc, hn]
  push_cast
  ring

lemma shift_shift_plane (g : Fld ⊤) (a b : ℝ) : shift (shift g a) b = shift g (a + b) := by
  refine DFunLike.ext _ _ fun φ => ?_
  rw [shift_apply, shift_apply, shift_apply]
  ring

lemma reduceField_shift_int (r : ℝ) (g : Fld ⊤) (k : ℤ) :
    reduceField r (shift g (k * r)) = reduceField r g :=
  (Quot.sound (r := fieldCongr r) ⟨k, rfl⟩).symm

lemma measurable_shift_pair :
    Measurable fun x : Fld ⊤ × ℝ => shift x.1 x.2 := by
  refine LQGMetric.GFFInv.measurable_distC_iff.2 fun φ => ?_
  have h : (fun x : Fld ⊤ × ℝ => (shift x.1 x.2 : Fld ⊤) φ)
      = fun x => x.1 φ + x.2 * mass φ := funext fun x => shift_apply _ _ _
  rw [h]
  exact ((LQGMetric.GFFInv.measurable_pair φ).comp measurable_fst).add
    (measurable_snd.mul_const _)

lemma integrable_cis {α : Type} [MeasurableSpace α] {ν : Measure α} [IsFiniteMeasure ν]
    {f : α → ℝ} (hf : Measurable f) : Integrable (fun x => cis (f x)) ν := by
  refine Integrable.of_bound (C := 1) ?_ (ae_of_all _ fun x => ?_)
  · unfold cis
    fun_prop
  · unfold cis
    exact (Complex.norm_exp_ofReal_mul_I _).le

lemma modHeight_add_modHeight {P : ℝ} (hP : P ≠ 0) (x y : ℝ) :
    modHeight P (x + modHeight P y) = modHeight P (x + y) := by
  have h : (x + modHeight P y) / P = (x + y) / P - ((⌊y / P⌋ : ℤ) : ℝ) := by
    unfold modHeight
    field_simp
    ring
  unfold modHeight at h ⊢
  rw [h, Int.floor_sub_intCast]
  push_cast
  ring

lemma modHeight_mem_phases {P r : ℝ} (hP : 0 < P) (n : ℤ) :
    modHeight P (n * r) ∈ generatedPhases P r := by
  refine ⟨?_, subset_closure ⟨n, rfl⟩⟩
  have h : modHeight P (n * r) = Int.fract ((n * r) / P) * P := by
    unfold modHeight Int.fract
    field_simp
  rw [h]
  exact ⟨mul_nonneg (Int.fract_nonneg _) hP.le, by
    calc Int.fract (n * r / P) * P < 1 * P :=
          mul_lt_mul_of_pos_right (Int.fract_lt_one _) hP
      _ = P := one_mul _⟩

/-- A phase has trivial character on tests which are resonant for both periods. -/
lemma cis_phase {P r : ℝ} {φ : Test ⊤} (hr : resonant r φ) (hP : resonant P φ) {v : ℝ}
    (hv : v ∈ generatedPhases P r) : cis (v * mass φ) = 1 := by
  have hclosed : IsClosed {v : ℝ | cis (v * mass φ) = 1} := by
    refine isClosed_eq ?_ continuous_const
    unfold cis
    fun_prop
  refine closure_minimal ?_ hclosed hv.2
  rintro _ ⟨n, rfl⟩
  have h : modHeight P (n * r) * mass φ
      = (n * r) * mass φ + ((-⌊n * r / P⌋ : ℤ) * P) * mass φ := by
    unfold modHeight
    push_cast
    ring
  show cis (modHeight P (n * r) * mass φ) = 1
  rw [h, cis_add, cis_resonant_int hr, cis_resonant_int hP, one_mul]

/-- The invariant law of the phases kills the characters which are not resonant for `r`. -/
lemma integral_cis_phase_eq_zero {P r : ℝ} (hP0 : 0 < P) {φ : Test ⊤} (hP : resonant P φ)
    (hr : ¬resonant r φ) {μ : Measure ℝ} (hμ : HaarPhases P r μ) :
    ∫ v, cis (v * mass φ) ∂μ = 0 := by
  have hm : Measurable fun v : ℝ => modHeight P (v + modHeight P r) := by
    unfold modHeight
    fun_prop
  have ha : modHeight P r ∈ generatedPhases P r := by
    have h := modHeight_mem_phases (r := r) hP0 1
    rwa [Int.cast_one, one_mul] at h
  set I := ∫ v, cis (v * mass φ) ∂μ with hI
  have h1 : I = cis (r * mass φ) * I := by
    have hc : Continuous fun v : ℝ => cis (v * mass φ) := by
      unfold cis
      fun_prop
    calc I = ∫ v, cis (v * mass φ) ∂(μ.map fun v => modHeight P (v + modHeight P r)) := by
          rw [hμ.2.2 _ ha]
      _ = ∫ v, cis (modHeight P (v + modHeight P r) * mass φ) ∂μ :=
          integral_map hm.aemeasurable hc.aestronglyMeasurable
      _ = ∫ v, cis (r * mass φ) * cis (v * mass φ) ∂μ := by
          refine integral_congr_ae (ae_of_all _ fun v => ?_)
          dsimp only
          rw [modHeight_add_modHeight hP0.ne']
          have h : modHeight P (v + r) * mass φ = r * mass φ + v * mass φ
              + ((-⌊(v + r) / P⌋ : ℤ) * P) * mass φ := by
            unfold modHeight
            push_cast
            ring
          rw [h, cis_add, cis_add, cis_resonant_int hP, mul_one]
      _ = cis (r * mass φ) * I := by rw [integral_const_mul]
  have h2 : cis (r * mass φ) ≠ 1 := fun h => hr ((cis_eq_one_iff _).1 h)
  have h3 : (1 - cis (r * mass φ)) * I = 0 := by
    rw [sub_mul, one_mul, ← h1, sub_self]
  exact (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 (Ne.symm h2))

/-- **The field modulo the period.** -/
theorem mix {P0 r : ℝ} (hP0 : 0 < P0) (hr : 0 < r) {μ : Measure ℝ} (hμ : HaarPhases P0 r μ)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → Fld ⊤) (ζ : Ω → ℝ)
    (hh : AEMeasurable h P) (hhl : P.map h = (wpField r).map fun y => y.rep)
    (hζ : AEMeasurable ζ P) (hζl : P.map ζ = μ) (hi : IndepFun h ζ P) :
    AEMeasurable (fun x => reduceField P0 (shift (h x) (ζ x))) P ∧
    P.map (fun x => reduceField P0 (shift (h x) (ζ x))) = wpField P0 ∧
    ∀ φ : Test ⊤, resonant r φ → ∀ B : Set (WPField P0), MeasurableSet B →
      ∫ x in (fun x => reduceField P0 (shift (h x) (ζ x))) ⁻¹' B, cis (h x φ) ∂P
        = if resonant P0 φ then ∫ y in B, y.character φ ∂(wpField P0) else 0 := by
  have hwr : IsWPField (wpField r) := Classical.epsilon_spec (exists_isWPField hr)
  have hwP : IsWPField (wpField P0) := Classical.epsilon_spec (exists_isWPField hP0)
  have := hwr.1
  have := hμ.1
  set ν : Measure (Fld ⊤) := (wpField r).map fun y => y.rep with hν
  have hrep : Measurable fun y : WPField r => y.rep := measurable_rep hr
  have hνp : IsProbabilityMeasure ν := by rw [hν]; infer_instance
  set X : Fld ⊤ × ℝ → WPField P0 := fun q => reduceField P0 (shift q.1 q.2) with hX
  have hXm : Measurable X := (measurable_reduce P0).comp measurable_shift_pair
  have hpair : AEMeasurable (fun x => (h x, ζ x)) P := hh.prodMk hζ
  have hjoint : P.map (fun x => (h x, ζ x)) = ν.prod μ := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hh hζ).1 hi, hhl, hζl]
  have hXae : AEMeasurable (fun x => reduceField P0 (shift (h x) (ζ x))) P :=
    hXm.comp_aemeasurable hpair
  have hmapX : P.map (fun x => reduceField P0 (shift (h x) (ζ x))) = (ν.prod μ).map X := by
    rw [← hjoint, AEMeasurable.map_map_of_aemeasurable hXm.aemeasurable hpair]
    rfl
  -- the character of the sum
  have hsplit : ∀ (φ : Test ⊤) (g : Fld ⊤) (z : ℝ),
      cis ((shift g z : Fld ⊤) φ) = cis (g φ) * cis (z * mass φ) := by
    intro φ g z
    rw [shift_apply, cis_add]
  have hgm : ∀ φ : Test ⊤, Measurable fun g : Fld ⊤ => g φ := fun φ =>
    LQGMetric.GFFInv.measurable_pair φ
  have hνchar : ∀ φ : Test ⊤, ∫ g, cis (g φ) ∂ν = ∫ y, y.character φ ∂(wpField r) := by
    intro φ
    have hc : Measurable fun g : Fld ⊤ => cis (g φ) := by
      unfold cis
      exact Complex.measurable_exp.comp
        ((Complex.measurable_ofReal.comp (hgm φ)).mul_const _)
    rw [hν, integral_map hrep.aemeasurable hc.aestronglyMeasurable]
    rfl
  -- the law of the sum
  have hXwp : IsWPField ((ν.prod μ).map X) := by
    refine ⟨by infer_instance, fun φ hφ => ?_⟩
    rw [integral_map hXm.aemeasurable (measurable_character hP0 hφ).aestronglyMeasurable]
    have h1 : (fun q => (X q).character φ) = fun q => cis (q.1 φ) * cis (q.2 * mass φ) := by
      funext q
      rw [hX]
      dsimp only
      rw [character_reduce hP0 hφ, hsplit]
    rw [h1, integral_prod_mul (fun g : Fld ⊤ => cis (g φ)) (fun z : ℝ => cis (z * mass φ)),
      hνchar]
    by_cases hφr : resonant r φ
    · have h2 : ∫ z, cis (z * mass φ) ∂μ = 1 := by
        have h3 : (fun z => cis (z * mass φ)) =ᵐ[μ] fun _ => (1 : ℂ) := by
          filter_upwards [hμ.2.1] with z hz
          exact cis_phase hφr hφ hz
        rw [integral_congr_ae h3, integral_const, probReal_univ, one_smul]
      rw [h2, mul_one, hwr.2 φ hφr]
    · rw [integral_cis_phase_eq_zero hP0 hφ hφr hμ, mul_zero]
      have h2 : mass φ ≠ 0 := fun h0 => hφr ⟨0, by rw [h0]; simp⟩
      rw [ite_eq_right h2]
  have hlaw : (ν.prod μ).map X = wpField P0 := isWPField_unique hP0 hXwp hwP
  refine ⟨hXae, hmapX.trans hlaw, fun φ hφ B hB => ?_⟩
  -- pass to the joint law
  have hF : Measurable fun q : Fld ⊤ × ℝ => cis (q.1 φ) := by
    unfold cis
    exact Complex.measurable_exp.comp
      ((Complex.measurable_ofReal.comp ((hgm φ).comp measurable_fst)).mul_const _)
  have h0 : ∫ x in (fun x => reduceField P0 (shift (h x) (ζ x))) ⁻¹' B, cis (h x φ) ∂P
      = ∫ q in X ⁻¹' B, cis (q.1 φ) ∂(ν.prod μ) := by
    rw [← hjoint, setIntegral_map (hXm hB) hF.aestronglyMeasurable hpair]
    rfl
  rw [h0]
  split_ifs with hφP
  · have h1 : ∫ q in X ⁻¹' B, cis (q.1 φ) ∂(ν.prod μ)
        = ∫ q in X ⁻¹' B, (X q).character φ ∂(ν.prod μ) := by
      refine setIntegral_congr_ae (hXm hB) ?_
      have h2 : ∀ᵐ q ∂(ν.prod μ), q.2 ∈ generatedPhases P0 r :=
        Measure.quasiMeasurePreserving_snd.ae hμ.2.1
      filter_upwards [h2] with q hq _
      rw [hX]
      dsimp only
      rw [character_reduce hP0 hφP, hsplit, cis_phase hφ hφP hq, mul_one]
    rw [h1, ← hlaw, setIntegral_map hB (measurable_character hP0 hφP).aestronglyMeasurable
      hXm.aemeasurable]
  · -- a measure preserving change which keeps the sum and turns the character
    set j : Fld ⊤ → ℤ := fun g => ⌊(shift g P0 : Fld ⊤) (unitTest ⊤) / r⌋ with hj
    set T : Fld ⊤ → Fld ⊤ := fun g => (reduceField r (shift g P0)).rep with hT
    have hTg : ∀ g, T g = shift g (P0 - j g * r) := by
      intro g
      rw [hT]
      dsimp only
      rw [rep_reduce hr]
      unfold canon
      rw [shift_shift_plane]
      congr 1
      push_cast
      rw [hj]
      ring
    have hsm : Measurable fun g : Fld ⊤ => shift g P0 :=
      measurable_shift_pair.comp (measurable_id.prodMk measurable_const)
    have hTm : Measurable T := hrep.comp ((measurable_reduce r).comp hsm)
    have hjm : Measurable j := ((hgm (unitTest ⊤)).comp hsm).div_const r |>.floor
    have hTν : ν.map T = ν := by
      set S : WPField r → WPField r := fun y => reduceField r (shift y.rep P0) with hS
      have hSm : Measurable S := (measurable_reduce r).comp (hsm.comp hrep)
      have hSlaw : (wpField r).map S = wpField r := by
        refine isWPField_unique hr ⟨(Measure.isProbabilityMeasure_map_iff hSm.aemeasurable).2 inferInstance,
          fun ψ hψ => ?_⟩ hwr
        rw [integral_map hSm.aemeasurable (measurable_character hr hψ).aestronglyMeasurable]
        have h1 : (fun y => (S y).character ψ)
            = fun y => cis (P0 * mass ψ) * y.character ψ := by
          funext y
          rw [hS]
          dsimp only
          rw [character_reduce hr hψ, hsplit, mul_comm]
          rfl
        rw [h1, integral_const_mul, hwr.2 ψ hψ]
        split_ifs with h2
        · rw [h2, mul_zero]
          unfold cis
          simp
        · rw [mul_zero]
      have h1 : ν.map T = ((wpField r).map S).map fun y => y.rep := by
        rw [hν, Measure.map_map hTm hrep, Measure.map_map hrep hSm]
        rfl
      rw [h1, hSlaw]
    set G : Fld ⊤ → ℝ → ℝ := fun g z => modHeight P0 (z + j g * r) with hG
    have hGm : Measurable (Function.uncurry G) := by
      have h1 : Measurable fun q : Fld ⊤ × ℝ => q.2 + (j q.1 : ℝ) * r :=
        measurable_snd.add
          (((measurable_from_top (f := fun n : ℤ => (n : ℝ))).comp
            (hjm.comp measurable_fst)).mul_const r)
      have h2 : Measurable fun x : ℝ => modHeight P0 x := by
        unfold modHeight
        fun_prop
      exact h2.comp h1
    have hGμ : ∀ g, μ.map (G g) = μ := by
      intro g
      have h1 : G g = fun z => modHeight P0 (z + modHeight P0 (j g * r)) :=
        funext fun z => (modHeight_add_modHeight hP0.ne' _ _).symm
      rw [h1]
      exact hμ.2.2 _ (modHeight_mem_phases hP0 _)
    have hΦ : MeasurePreserving (fun q : Fld ⊤ × ℝ => (T q.1, G q.1 q.2))
        (ν.prod μ) (ν.prod μ) :=
      MeasurePreserving.skew_product (g := G) ⟨hTm, hTν⟩ hGm (ae_of_all _ hGμ)
    have hXΦ : ∀ q : Fld ⊤ × ℝ, X (T q.1, G q.1 q.2) = X q := by
      intro q
      have h1 : (shift (T q.1) (G q.1 q.2) : Fld ⊤)
          = shift (shift q.1 q.2) ((1 - ⌊(q.2 + j q.1 * r) / P0⌋ : ℤ) * P0) := by
        rw [hTg, shift_shift_plane, shift_shift_plane]
        congr 1
        rw [hG]
        unfold modHeight
        push_cast
        ring
      rw [hX]
      dsimp only
      rw [h1, reduceField_shift_int]
    have hturn : ∀ g : Fld ⊤, cis ((T g : Fld ⊤) φ) = cis (P0 * mass φ) * cis (g φ) := by
      intro g
      have h1 : (P0 - j g * r) * mass φ = P0 * mass φ + ((-j g : ℤ) * r) * mass φ := by
        push_cast
        ring
      rw [hTg, hsplit, h1, cis_add, cis_resonant_int hφ, mul_one, mul_comm]
    set I := ∫ q in X ⁻¹' B, cis (q.1 φ) ∂(ν.prod μ) with hI
    have h1 : I = cis (P0 * mass φ) * I := by
      have hpre : (fun q : Fld ⊤ × ℝ => (T q.1, G q.1 q.2)) ⁻¹' (X ⁻¹' B) = X ⁻¹' B := by
        ext q
        simp only [mem_preimage, hXΦ]
      calc I = ∫ q in X ⁻¹' B, cis (q.1 φ) ∂((ν.prod μ).map fun q => (T q.1, G q.1 q.2)) := by
            rw [hΦ.map_eq]
        _ = ∫ q in X ⁻¹' B, cis ((T q.1 : Fld ⊤) φ) ∂(ν.prod μ) := by
            rw [setIntegral_map (hXm hB) hF.aestronglyMeasurable hΦ.measurable.aemeasurable,
              hpre]
        _ = ∫ q in X ⁻¹' B, cis (P0 * mass φ) * cis (q.1 φ) ∂(ν.prod μ) := by
            simp only [hturn]
        _ = cis (P0 * mass φ) * I := by rw [integral_const_mul]
    have h2 : cis (P0 * mass φ) ≠ 1 := fun h => hφP ((cis_eq_one_iff _).1 h)
    have h3 : (1 - cis (P0 * mass φ)) * I = 0 := by
      rw [sub_mul, one_mul, ← h1, sub_self]
    exact (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 (Ne.symm h2))

end IGBlueprint.PrintedP5
