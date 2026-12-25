import MoT.S06O4M

/-!
# 6.O4, part N: the fresh field is a mixed field, independent of the observations
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S06O4

open Anc6 (Frame.ker Frame.win Frame.model Frame.mean FreeEnd FreeGiven FreeGivenOn rightStrip mixKer mixField GoodModes fresh exterior seenPatch seen seenMod)
open S03F1 (pair)
open S05M6 (KnownBy cis_add cis_mul_charGaussian)

variable {Ω : Type} {𝒟 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {D : Anc6.Frame} {F : Ω → ℂ → ℂ}
  {h : Ω → Fld D.win} {U V : Ω → ℂ} {γ w : ℝ}

/-- Limits of characters on an event. -/
theorem dct [IsProbabilityMeasure P] (A : Set Ω) {R : Ω → ℝ} (hR : AEMeasurable R P) {f : ℕ → Ω → ℝ} {g : Ω → ℝ}
    (hf : ∀ n, AEMeasurable (f n) P) (hl : ∀ᵐ ω ∂P, Tendsto (fun n => f n ω) atTop (𝓝 (g ω))) :
    AEMeasurable g P ∧ Tendsto (fun n => ∫ ω in A, cis (f n ω + R ω) ∂P) atTop (𝓝 (∫ ω in A, cis (g ω + R ω) ∂P)) := by
  refine ⟨aemeasurable_of_tendsto_metrizable_ae atTop hf hl, ?_⟩
  refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun n => ?_) (integrable_const _)
    (fun n => Eventually.of_forall fun ω => (S03F1.norm_cis _).le) (ae_restrict_of_ae ?_)
  · exact (S03F1.continuous_cis.measurable.comp_aemeasurable ((hf n).add hR)).aestronglyMeasurable.restrict
  · filter_upwards [hl] with ω hω
    exact (S03F1.continuous_cis.tendsto _).comp (hω.add_const _)

section
variable (hh : FreeGiven 𝒟 P D.win D.ker (fun ω => D.mean γ (w + 2) (U ω) (V ω)) h)
  (hF : ∀ z ∈ points quantumStrip, KnownBy 𝒟 P fun ω => F ω z)
  (hE : ∀ᵐ ω ∂P, FreeEnd D (F ω) (U ω) (V ω))
  (hH : ∀ᵐ ω ∂P, GoodModes (chg γ quantumStrip (F ω) (h ω)))

/-- The fresh field. -/
def fr (γ w : ℝ) (D : Anc6.Frame) (F : Ω → ℂ → ℂ) (h : Ω → Fld D.win) (ω : Ω) : Fld rightStrip :=
  fresh (wedgeDrift γ w) (chg γ quantumStrip (F ω) (h ω))

include hh hF hE hH in
/-- **The characters on an event of `𝒟`**: the fresh field is centered normal and independent of the readings. -/
theorem free_char (hγ : γ ≠ 0) {A : Set Ω} (hA : MeasurableSet[𝒟] A) (s : Finset Neu) (t : Neu → ℝ) (φ : Test rightStrip) :
    AEMeasurable (fun ω => fr γ w D F h ω φ) P ∧
    ∫ ω in A, cis (fr γ w D F h ω φ + rd D F h s t ω) ∂P =
      charGaussian 0 (pair mixKer φ φ) * ∫ ω in A, cis (rd D F h s t ω) ∂P := by
  have hP := hh.prob
  set d := wedgeDrift γ w
  set m := d * ∫ z : ℂ, z.re * φ z
  have hex : ∀ ω, ∃ (a : ℕ → ℕ → ℝ) (b : ℕ → ℝ), GoodModes (chg γ quantumStrip (F ω) (h ω)) →
      (∀ N k, Tendsto (fun l => chg γ quantumStrip (F ω) (h ω) (diffT φ N k l)) atTop (𝓝 (a N k))) ∧
      (∀ N, Tendsto (a N) atTop (𝓝 (b N))) ∧
      Tendsto b atTop (𝓝 (fresh d (chg γ quantumStrip (F ω) (h ω)) φ + d * ∫ z : ℂ, z.re * φ z)) := fun ω => by
    by_cases hg : GoodModes (chg γ quantumStrip (F ω) (h ω))
    · obtain ⟨a, b, h1⟩ := fresh_lim φ hg d
      exact ⟨a, b, fun _ => h1⟩
    · exact ⟨fun _ _ => 0, fun _ => 0, fun h => absurd h hg⟩
  choose a b hab using hex
  have hR := aem_rd hh hF hE s t
  have h1 := fun N k => dct A hR (fun l => aem_H hh hF hE (diffT φ N k l)) (hH.mono fun ω hω => (hab ω hω).1 N k)
  have h2 := fun N => dct A hR (fun k => (h1 N k).1) (hH.mono fun ω hω => (hab ω hω).2.1 N)
  have h3 := dct A hR (fun N => (h2 N).1) (hH.mono fun ω hω => (hab ω hω).2.2)
  have h4 := iter_lim (joint_lim hh hF hE hγ hA s t φ) (fun N k => (h1 N k).2) (fun N => (h2 N).2) h3.2
  refine ⟨(h3.1.sub_const m).congr (Eventually.of_forall fun ω => by simp only [m, fr]; ring), ?_⟩
  have e1 : ∀ ω, cis (fresh d (chg γ quantumStrip (F ω) (h ω)) φ + d * (∫ z : ℂ, z.re * φ z) + rd D F h s t ω) =
      cis m * cis (fr γ w D F h ω φ + rd D F h s t ω) := fun ω => by
    rw [← cis_add]; congr 1; simp only [m, fr]; ring
  have e2 : charGaussian m (pair mixKer φ φ) = cis m * charGaussian 0 (pair mixKer φ φ) := by
    rw [cis_mul_charGaussian, add_zero]
  simp only [e1] at h4
  rw [integral_const_mul, e2, mul_assoc] at h4
  exact mul_left_cancel₀ (fun h => by have := S03F1.norm_cis m; rw [h, norm_zero] at this; exact zero_ne_one this) h4

/-! ## From characters to independence -/

/-- The readings with number in `s`, as a vector. -/
def rv (D : Anc6.Frame) (F : Ω → ℂ → ℂ) (h : Ω → Fld D.win) (s : Finset Neu) (ω : Ω) : EuclideanSpace ℝ s :=
  WithLp.toLp 2 fun i => (seenPatch D F h ω).read i.1.1

omit mΩ in
theorem rv_inner (s : Finset Neu) (t : EuclideanSpace ℝ s) (ω : Ω) :
    inner ℝ (rv D F h s ω) t = rd D F h s (fun i => if hi : i ∈ s then t ⟨i, hi⟩ else 0) ω := by
  rw [PiLp.inner_apply]
  unfold rd
  rw [← Finset.sum_coe_sort s]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Finset.coe_mem, dite_true, Subtype.coe_eta]
  rfl

omit mΩ in
theorem rd_single (i : Neu) (ω : Ω) : rd D F h {i} (fun _ => 1) ω = (seenPatch D F h ω).read i.1 := by
  unfold rd; simp

include hh hF hE in
theorem aem_read (i : Neu) : AEMeasurable (fun ω => (seenPatch D F h ω).read i.1) P := by
  have := aem_rd hh hF hE {i} fun _ => 1
  exact this.congr (Eventually.of_forall fun ω => rd_single i ω)

include hh hF hE in
theorem aem_rv (s : Finset Neu) : AEMeasurable (rv D F h s) P :=
  (WithLp.measurable_toLp 2 _).comp_aemeasurable (aemeasurable_pi_iff.2 fun i => aem_read hh hF hE i.1)

theorem cond_int [IsProbabilityMeasure P] {A : Set Ω} (g : Ω → ℂ) :
    ∫ ω, g ω ∂(P[|A]) = ((P A)⁻¹).toReal • ∫ ω in A, g ω ∂P := by
  rw [ProbabilityTheory.cond, integral_smul_measure]

include hh hF hE hH in
theorem basic_char (hγ : γ ≠ 0) {A : Set Ω} (hA : MeasurableSet[𝒟] A) (s : Finset Neu) {B : Set (EuclideanSpace ℝ s)}
    (hB : MeasurableSet B) (φ : Test rightStrip) :
    ∫ ω in A ∩ rv D F h s ⁻¹' B, cis (fr γ w D F h ω φ) ∂P =
      charGaussian 0 (pair mixKer φ φ) * (P.real (A ∩ rv D F h s ⁻¹' B) : ℂ) := by
  have hP := hh.prob
  have hAm := hh.le _ hA
  by_cases h0 : P A = 0
  · have h1 : P (A ∩ rv D F h s ⁻¹' B) = 0 := measure_mono_null inter_subset_left h0
    rw [Measure.restrict_eq_zero.2 h1, integral_zero_measure, measureReal_def, h1]; simp
  have hQ : IsProbabilityMeasure (P[|A]) := cond_isProbabilityMeasure h0
  have hac : P[|A] ≪ P := (Measure.smul_absolutelyContinuous).trans Measure.absolutelyContinuous_restrict
  set X := rv D F h s
  set Y := fun ω => fr γ w D F h ω φ
  have hX : AEMeasurable X P := aem_rv hh hF hE s
  have hY : AEMeasurable Y P := (free_char hh hF hE hH hγ hA s 0 φ).1
  have hc := S03F1.continuous_cis
  have k1 : ∀ t : EuclideanSpace ℝ s, ∀ x : ℝ, ∫ ω, cis (x * Y ω + inner ℝ (X ω) t) ∂(P[|A]) =
      charGaussian 0 (pair mixKer (x • φ) (x • φ)) * ∫ ω, cis (inner ℝ (X ω) t) ∂(P[|A]) := fun t x => by
    rw [cond_int, cond_int, mul_smul_comm]
    congr 1
    have := (free_char hh hF hE hH hγ hA s (fun i => if hi : i ∈ s then t ⟨i, hi⟩ else 0) (x • φ)).2
    have e : ∀ ω, fr γ w D F h ω (x • φ) = x * Y ω := fun ω => by rw [map_smul]; rfl
    simp only [e, ← rv_inner] at this
    exact this
  have k2 : ∀ x : ℝ, ∫ ω, cis (x * Y ω) ∂(P[|A]) = charGaussian 0 (pair mixKer (x • φ) (x • φ)) := fun x => by
    have := k1 0 x
    simp only [inner_zero_right, add_zero] at this
    rw [this]
    simp [cis]
  have hind : IndepFun X Y (P[|A]) := by
    refine (indepFun_iff_charFun_prod (hX.mono_ac hac) (hY.mono_ac hac)).2 fun p => ?_
    have hXY : AEMeasurable (fun ω => WithLp.toLp 2 (X ω, Y ω)) (P[|A]) :=
      (WithLp.measurable_toLp 2 _).comp_aemeasurable ((hX.mono_ac hac).prodMk (hY.mono_ac hac))
    rw [charFun_apply, charFun_apply, charFun_apply, integral_map hXY (by fun_prop),
      integral_map (hX.mono_ac hac) (by fun_prop), integral_map (hY.mono_ac hac) (by fun_prop)]
    have e1 : ∀ ω, Complex.exp ((inner ℝ (WithLp.toLp 2 (X ω, Y ω)) p : ℝ) * Complex.I) =
        cis (p.ofLp.2 * Y ω + inner ℝ (X ω) p.ofLp.1) := fun ω => by
      rw [WithLp.prod_inner_apply, S03F1.cis_eq]; congr 3
      simp only [RCLike.inner_apply, conj_trivial]; ring
    have e2 : ∀ ω, Complex.exp ((inner ℝ (X ω) p.ofLp.1 : ℝ) * Complex.I) = cis (inner ℝ (X ω) p.ofLp.1) := fun ω =>
      (S03F1.cis_eq _).symm
    have e3 : ∀ ω, Complex.exp ((inner ℝ (Y ω) p.ofLp.2 : ℝ) * Complex.I) = cis (p.ofLp.2 * Y ω) := fun ω => by
      rw [S03F1.cis_eq]; congr 3
    simp only [e1, e2, e3]
    rw [k1, k2, mul_comm]
  have h2 := hind.integral_comp_mul_comp (𝕜 := ℂ) (f := B.indicator fun _ => (1 : ℂ)) (g := cis) (hX.mono_ac hac) (hY.mono_ac hac)
    (measurable_const.indicator hB).aestronglyMeasurable hc.aestronglyMeasurable
  have hXB : NullMeasurableSet (X ⁻¹' B) P := hX.nullMeasurableSet_preimage hB
  have hr : ∀ g : Ω → ℂ, ∫ ω in A, (X ⁻¹' B).indicator g ω ∂P = ∫ ω in A ∩ X ⁻¹' B, g ω ∂P := fun g => by
    rw [integral_indicator₀ (hXB.mono_ac Measure.absolutelyContinuous_restrict),
      Measure.restrict_restrict₀ (hXB.mono_ac Measure.absolutelyContinuous_restrict), inter_comm]
  have e4 : ((B.indicator fun _ => (1 : ℂ)) ∘ X) * (cis ∘ Y) = (X ⁻¹' B).indicator (cis ∘ Y) := by
    funext ω
    by_cases hω : ω ∈ X ⁻¹' B
    · rw [indicator_of_mem hω, Pi.mul_apply, Function.comp_apply, indicator_of_mem (show X ω ∈ B from hω), one_mul]
    · rw [indicator_of_notMem hω, Pi.mul_apply, Function.comp_apply, indicator_of_notMem (show X ω ∉ B from hω), zero_mul]
  have e5 : ((B.indicator fun _ => (1 : ℂ)) ∘ X) = (X ⁻¹' B).indicator fun _ => (1 : ℂ) := by
    funext ω
    by_cases hω : ω ∈ X ⁻¹' B
    · rw [indicator_of_mem hω, Function.comp_apply, indicator_of_mem (show X ω ∈ B from hω)]
    · rw [indicator_of_notMem hω, Function.comp_apply, indicator_of_notMem (show X ω ∉ B from hω)]
  have k3 := k2 1
  simp only [one_mul, one_smul] at k3
  rw [e4, e5, show ∫ ω, (cis ∘ Y) ω ∂(P[|A]) = charGaussian 0 (pair mixKer φ φ) from k3, cond_int, cond_int, hr, hr,
    smul_mul_assoc] at h2
  have h3 : ((P A)⁻¹).toReal ≠ 0 := ENNReal.toReal_ne_zero.2 ⟨ENNReal.inv_ne_zero.2 (measure_ne_top _ _), ENNReal.inv_ne_top.2 h0⟩
  have h4 := smul_right_injective ℂ h3 h2
  rw [show ∫ ω in A ∩ X ⁻¹' B, cis (fr γ w D F h ω φ) ∂P = ∫ ω in A ∩ X ⁻¹' B, (cis ∘ Y) ω ∂P from rfl, h4]
  simp [mul_comm]

include hh hF hE hH in
/-- **The characters on an event which is known from `𝒟` and the readings of mass zero.** -/
theorem mod_char (hγ : γ ≠ 0) (φ : Test rightStrip) (A : Set Ω) (hA : MeasurableSet[seenMod 𝒟 D F h] A) :
    NullMeasurableSet A P ∧ ∫ ω in A, cis (fr γ w D F h ω φ) ∂P = charGaussian 0 (pair mixKer φ φ) * (P.real A : ℂ) := by
  have hP := hh.prob
  have hY : AEMeasurable (fun ω => fr γ w D F h ω φ) P := (free_char hh hF hE hH hγ (@MeasurableSet.univ _ 𝒟) ∅ 0 φ).1
  have hi : Integrable (fun ω => cis (fr γ w D F h ω φ)) P := Integrable.of_bound
    (S03F1.continuous_cis.measurable.comp_aemeasurable hY).aestronglyMeasurable 1 (Eventually.of_forall fun ω => (S03F1.norm_cis _).le)
  set m : Option Neu → MeasurableSpace Ω := fun o => o.elim 𝒟 fun i =>
    MeasurableSpace.comap (fun ω => (seenPatch D F h ω).read i.1) inferInstance with hm
  have e : seenMod 𝒟 D F h = MeasurableSpace.generateFrom (piiUnionInter (fun o => {s | MeasurableSet[m o] s}) univ) := by
    refine Eq.trans ?_ (generateFrom_piiUnionInter_measurableSet m univ).symm
    rw [iSup_univ, iSup_option]; rfl
  have hpi : IsPiSystem (piiUnionInter (fun o => {s | MeasurableSet[m o] s}) univ) :=
    isPiSystem_piiUnionInter _ (fun o => @MeasurableSpace.isPiSystem_measurableSet Ω (m o)) _
  have hall : ∀ ω, ω ∈ (univ : Set Ω) := mem_univ
  refine MeasurableSpace.induction_on_inter (C := fun A _ => NullMeasurableSet A P ∧
    ∫ ω in A, cis (fr γ w D F h ω φ) ∂P = charGaussian 0 (pair mixKer φ φ) * (P.real A : ℂ)) e hpi ?_ ?_ ?_ ?_ A hA
  · exact ⟨nullMeasurableSet_empty, by simp⟩
  · rintro _ ⟨p, -, f, hf, rfl⟩
    set A₀ : Set Ω := if none ∈ p then f none else univ with hA₀
    have hA₀m : MeasurableSet[𝒟] A₀ := by
      rw [hA₀]; split_ifs with h1
      · exact hf none h1
      · exact @MeasurableSet.univ _ 𝒟
    have hC : ∀ i : Neu, ∃ C : Set ℝ, MeasurableSet C ∧ (some i ∈ p → (fun ω => (seenPatch D F h ω).read i.1) ⁻¹' C = f (some i)) := fun i => by
      by_cases h1 : some i ∈ p
      · obtain ⟨C, hC, hC'⟩ := hf (some i) h1
        exact ⟨C, hC, fun _ => hC'⟩
      · exact ⟨univ, .univ, fun h => absurd h h1⟩
    choose C hC hC' using hC
    let s : Finset Neu := Finset.eraseNone p
    let B : Set (EuclideanSpace ℝ s) := {v | ∀ i : s, v i ∈ C i.1}
    have hB : MeasurableSet B := by
      have : B = ⋂ i : s, (fun v : EuclideanSpace ℝ s => v i) ⁻¹' C i.1 := by ext v; simp [B]
      rw [this]
      exact MeasurableSet.iInter fun i => (by fun_prop : Measurable fun v : EuclideanSpace ℝ s => v i) (hC i.1)
    have hset : ⋂ o ∈ p, f o = A₀ ∩ rv D F h s ⁻¹' B := by
      ext ω
      simp only [mem_iInter, mem_inter_iff, mem_preimage]
      constructor
      · intro h1
        refine ⟨?_, fun i => ?_⟩
        · rw [hA₀]; split_ifs with h2
          · exact h1 none h2
          · trivial
        · have h2 : some i.1 ∈ p := Finset.mem_eraseNone.1 i.2
          have h3 := h1 _ h2
          rw [← hC' i.1 h2] at h3
          exact h3
      · rintro ⟨h1, h2⟩ (_ | i) h3
        · rw [hA₀, ite_eq_left h3] at h1; exact h1
        · rw [← hC' i h3]
          exact h2 ⟨i, Finset.mem_eraseNone.2 h3⟩
    rw [hset]
    exact ⟨(hh.le _ hA₀m).nullMeasurableSet.inter ((aem_rv hh hF hE s).nullMeasurableSet_preimage hB),
      basic_char hh hF hE hH hγ hA₀m s hB φ⟩
  · rintro t - ⟨h1, h2⟩
    refine ⟨h1.compl, ?_⟩
    have h3 := (free_char hh hF hE hH hγ (@MeasurableSet.univ _ 𝒟) ∅ 0 φ).2
    have h4 : ∫ ω, cis (fr γ w D F h ω φ) ∂P = charGaussian 0 (pair mixKer φ φ) := by
      simpa [rd, cis] using h3
    rw [setIntegral_compl₀ h1 hi, h2, h4, probReal_compl_eq_one_sub₀ h1]
    push_cast; ring
  · rintro f hd - hf
    have hn : ∀ i, NullMeasurableSet (f i) P := fun i => (hf i).1
    refine ⟨NullMeasurableSet.iUnion hn, ?_⟩
    have hd' : Pairwise (Function.onFun (AEDisjoint P) f) := fun i j hij => (hd hij).aedisjoint
    have h1 := hasSum_integral_iUnion_ae hn hd' hi.integrableOn
    have h2 := hasSum_integral_iUnion_ae (f := fun _ => (1 : ℂ)) hn hd' (integrable_const _).integrableOn
    simp only [fun i => (hf i).2] at h1
    have h3 : ∀ S : Set Ω, ∫ _ in S, (1 : ℂ) ∂P = (P.real S : ℂ) := fun S => by simp
    simp only [h3] at h2
    exact h1.unique (h2.mul_left _)

end

end MoT.S06O4
