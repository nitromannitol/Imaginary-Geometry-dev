import IGBlueprint.Lib.PrintedP5LocalRecord
import IGBlueprint.Lib.PrintedP5Carry
import IGBlueprint.Lib.N30_4FinBanBk
import IGBlueprint.Lib.N25_1Replay
import IGBlueprint.Lib.N25_1Positive
import IGBlueprint.Lib.N25_2Pin
import IGBlueprint.Lib.N26_2Hvalue
import IGBlueprint.Lib.N27_1_CutHelpers
import IGBlueprint.Lib.N25_1Grid
import IGBlueprint.Lib.N25_3FinFwdA
import IGBlueprint.Lib.N27_3K1
import IGBlueprint.Lib.N27_4SingleSlitSplit
import IGBlueprint.Lib.N28_2FinJoint
import IGBlueprint.Lib.N2_3Restrict
import IGBlueprint.Lib.N30_2FinComp
import IGBlueprint.Lib.N42_1FinInit

/-!
# IG IV, Theorem 1.7: step S2 of piece A4, two local sets together

Two local records `(R₁, A₁, M₁)` and `(R₂, A₂, M₂)` of the field are given.

* `joint_mean`: the union of the two sets has a mean `M`, given a σ-field `G` which contains both records
  `(Rᵢ, pin Mᵢ)`. `G` is the germ of the field at the union, with `(R₁, R₂)`.
* `common_bank`: at the banks which the two sets share the means `M₁` and `M₂` agree, since each agrees with `M`.

The pair `(R₁, R₂)` is local: each record, seen from a window `W` which contains its set, is independent of the field
given the field in `W`; being itself a function of the field, it is then a function of the field in `W`
(`known_of_indep`), and so is the pair. The germ of the field at `Aᵢ`, with `Rᵢ`, is contained in the germ at the union,
with both records (`germ_le`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedP5

open IGBlueprint IGBlueprint.Lib

section Known

variable {Ω H Z X : Type} [MeasurableSpace Ω] [MeasurableSpace H] [MeasurableSpace Z] [MeasurableSpace X]
  {P : Measure Ω}

/-- The events which are known from `m`, as a σ-field. -/
def knownSigma {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) (m : MeasurableSpace Ω) : MeasurableSpace Ω where
  MeasurableSet' A := @Known Ω mΩ P m A
  measurableSet_empty := ⟨∅, @MeasurableSet.empty Ω m, ae_of_all _ fun _ => Iff.rfl⟩
  measurableSet_compl A := fun ⟨B, hB, h⟩ => ⟨Bᶜ, @MeasurableSet.compl Ω B m hB, h.mono fun _ hx => not_congr hx⟩
  measurableSet_iUnion f hf := by
    choose B hB h using hf
    refine ⟨⋃ i, B i, @MeasurableSet.iUnion Ω ℕ m _ B hB, ?_⟩
    filter_upwards [ae_all_iff.2 h] with x hx
    simp only [mem_iUnion]
    exact exists_congr hx

/-- A function of the sample which is independent of the field given a coarser observation is known from it. -/
theorem known_of_indep {F : Ω → Z} (hF : Measurable F) {h' : Ω → H} {K : Kernel Z H} [IsMarkovKernel K] {V : Ω → X}
    (hV : AEMeasurable V P) {φ : H → X} (hφ : Measurable φ) (hVφ : ∀ᵐ x ∂P, V x = φ (h' x))
    (hCI : ∀ (f : X → ℝ≥0∞) (g : H → ℝ≥0∞), Measurable f → Measurable g →
      ∫⁻ x, f (V x) * g (h' x) ∂P = ∫⁻ x, f (V x) * ∫⁻ T, g T ∂K (F x) ∂P)
    {S : Set X} (hS : MeasurableSet S) : Known P (observed F) (V ⁻¹' S) := by
  have key : ∀ S : Set X, MeasurableSet S → ∀ᵐ x ∂P, V x ∈ S → K (F x) (φ ⁻¹' Sᶜ) = 0 := by
    intro S hS
    have hφS : MeasurableSet (φ ⁻¹' Sᶜ) := hφ hS.compl
    have h0 : ∫⁻ x, S.indicator 1 (V x) * (φ ⁻¹' Sᶜ).indicator 1 (h' x) ∂P = 0 := by
      refine (lintegral_congr_ae ?_).trans lintegral_zero
      filter_upwards [hVφ] with x hx
      by_cases h : V x ∈ S
      · have : h' x ∉ φ ⁻¹' Sᶜ := by
          rw [mem_preimage, ← hx]
          exact not_not.2 h
        rw [indicator_of_notMem this, mul_zero]
      · rw [indicator_of_notMem h, zero_mul]
    rw [hCI _ _ (measurable_one.indicator hS) (measurable_one.indicator hφS)] at h0
    simp only [lintegral_indicator_one hφS] at h0
    rw [lintegral_eq_zero_iff'] at h0
    · filter_upwards [h0] with x hx hxS
      simpa [indicator_of_mem hxS] using hx
    · exact ((measurable_one.indicator hS).comp_aemeasurable hV).mul
        ((K.measurable_coe hφS).comp hF).aemeasurable
  refine ⟨F ⁻¹' {z | K z (φ ⁻¹' Sᶜ) = 0},
    ⟨_, K.measurable_coe (hφ hS.compl) (measurableSet_singleton 0), rfl⟩, ?_⟩
  filter_upwards [key S hS, key Sᶜ hS.compl] with x h1 h2
  refine ⟨h1, fun h => ?_⟩
  by_contra hx
  have h3 := h2 hx
  rw [compl_compl] at h3
  have h4 : K (F x) (φ ⁻¹' S) + K (F x) (φ ⁻¹' Sᶜ) = 1 := by
    rw [preimage_compl, measure_add_measure_compl (hφ hS), measure_univ]
  have h5 : K (F x) (φ ⁻¹' Sᶜ) = 0 := h
  rw [h3, h5, add_zero] at h4
  exact zero_ne_one h4

/-- The disintegration over `F` may be applied to a function of which every event is known from `F`. -/
theorem lintegral_of_known {F : Ω → Z} (hF : Measurable F) {h' : Ω → H} (hh : Measurable h') {K : Kernel Z H}
    [IsMarkovKernel K] (hG : Given P F h' K) {V : Ω → X} (hV : AEMeasurable V P)
    (hk : ∀ S, MeasurableSet S → Known P (observed F) (V ⁻¹' S)) {f : X → ℝ≥0∞} {g : H → ℝ≥0∞} (hf : Measurable f)
    (hg : Measurable g) :
    ∫⁻ x, f (V x) * g (h' x) ∂P = ∫⁻ x, f (V x) * ∫⁻ T, g T ∂K (F x) ∂P := by
  have hκ : Measurable fun x => ∫⁻ T, g T ∂K (F x) := hg.lintegral_kernel.comp hF
  have hgh : Measurable fun x => g (h' x) := hg.comp hh
  have hB : ∀ B : Set Z, MeasurableSet B →
      ∫⁻ x in F ⁻¹' B, g (h' x) ∂P = ∫⁻ x in F ⁻¹' B, ∫⁻ T, g T ∂K (F x) ∂P := by
    intro B hB
    have hKF : Measurable fun x => K (F x) := K.measurable.comp hF
    have e : (P.restrict (F ⁻¹' B)).map h' = (P.restrict (F ⁻¹' B)).bind fun x => K (F x) := by
      refine Measure.ext fun C hC => ?_
      rw [Measure.map_apply hh hC, Measure.restrict_apply (hh hC), Measure.bind_apply hC hKF.aemeasurable,
        inter_comm]
      exact hG.2.2.2.2 B C hB hC
    have := congrArg (fun μ => ∫⁻ y, g y ∂μ) e
    try simp only at this
    rwa [lintegral_map hg hh, Measure.lintegral_bind hKF.aemeasurable hg.aemeasurable] at this
  set V' := hV.mk V with hV'
  have hV'm : Measurable V' := hV.measurable_mk
  have e : (P.withDensity fun x => g (h' x)).map V' =
      (P.withDensity fun x => ∫⁻ T, g T ∂K (F x)).map V' := by
    refine Measure.ext fun S hS => ?_
    rw [Measure.map_apply hV'm hS, Measure.map_apply hV'm hS, withDensity_apply _ (hV'm hS),
      withDensity_apply _ (hV'm hS)]
    obtain ⟨C, ⟨B, hBm, hBC⟩, hC⟩ := hk S hS
    have hs : V' ⁻¹' S =ᵐ[P] F ⁻¹' B := by
      refine eventuallyEq_set.2 ?_
      filter_upwards [hC, hV.ae_eq_mk] with x hx he
      rw [hBC]
      show V' x ∈ S ↔ x ∈ C
      rw [show V' x = V x from he.symm]
      exact hx
    rw [setLIntegral_congr hs, setLIntegral_congr hs]
    exact hB B hBm
  have := congrArg (fun μ => ∫⁻ y, f y ∂μ) e
  try simp only at this
  rw [lintegral_map hf hV'm, lintegral_map hf hV'm,
    lintegral_withDensity_eq_lintegral_mul _ hgh (g := fun x => f (V' x)) (hf.comp hV'm),
    lintegral_withDensity_eq_lintegral_mul _ hκ (g := fun x => f (V' x)) (hf.comp hV'm)] at this
  have l : ∀ u : Ω → ℝ≥0∞, ∫⁻ x, f (V x) * u x ∂P = ∫⁻ x, u x * f (V' x) ∂P := by
    intro u
    refine lintegral_congr_ae (hV.ae_eq_mk.mono fun x hx => ?_)
    show f (V x) * u x = u x * f (V' x)
    rw [mul_comm, hx]
  rw [l, l]
  exact this

end Known

/-! ## The pair of two local records is local -/

theorem wall_inf (b : Background) (A B : Window) : b.wall (A ⊓ B) = b.wall A ∪ b.wall B :=
  diff_inter

theorem measurable_optionPair {X₁ X₂ : Type} [MeasurableSpace X₁] [MeasurableSpace X₂] :
    Measurable fun q : Option X₁ × Option X₂ => q.1.bind fun a => q.2.map fun c => (a, c) := by
  have e1 : MeasurableEmbedding (some : X₁ → Option X₁) :=
    ⟨Option.some_injective _, N25_1.measurable_option_some, fun _ h => N25_1.measurableSet_option_some_image h⟩
  have e2 : MeasurableEmbedding (some : X₂ → Option X₂) :=
    ⟨Option.some_injective _, N25_1.measurable_option_some, fun _ h => N25_1.measurableSet_option_some_image h⟩
  have key : ∀ S : Set (X₁ × X₂), MeasurableSet S →
      MeasurableSet ((fun q : Option X₁ × Option X₂ => q.1.bind fun a => q.2.map fun c => (a, c)) ⁻¹'
        (some '' S)) := by
    intro S hS
    have h : (fun q : Option X₁ × Option X₂ => q.1.bind fun a => q.2.map fun c => (a, c)) ⁻¹' (some '' S) =
        Prod.map some some '' S := by
      ext ⟨u, v⟩
      cases u <;> cases v <;> simp [Prod.map]
    rw [h]
    exact (e1.prodMap e2).measurableSet_image.2 hS
  refine measurable_generateFrom fun B hB => ?_
  rcases hB with rfl | ⟨S, hS, rfl⟩
  · have h : (fun q : Option X₁ × Option X₂ => q.1.bind fun a => q.2.map fun c => (a, c)) ⁻¹' {none} =
        ((fun q : Option X₁ × Option X₂ => q.1.bind fun a => q.2.map fun c => (a, c)) ⁻¹' (some '' univ))ᶜ := by
      ext q
      simp only [mem_preimage, mem_singleton_iff, mem_compl_iff, image_univ, mem_range]
      cases q.1.bind fun a => q.2.map fun c => (a, c) <;> simp
    rw [h]
    exact (key univ MeasurableSet.univ).compl
  · exact key S hS

section Pair

variable {b : Background} {X₁ X₂ : Type} [MeasurableSpace X₁] [MeasurableSpace X₂] {R₁ : Fld b.U → X₁}
  {R₂ : Fld b.U → X₂} {A₁ A₂ : Fld b.U → Window} {M₁ M₂ : Fld b.U → Fld b.U}

/-- The record of one set, seen from `W`: its events are known from the field in `W`. -/
theorem known_record {X : Type} [MeasurableSpace X] {R : Fld b.U → X} {A : Fld b.U → Window}
    {M : Fld b.U → Fld b.U} (m : LocalRecord b R A M) {h0 : Fld b.U → Fld b.U} (h0m : Measurable h0)
    (h0e : id =ᵐ[b.law] h0) {W : Window} (hW : W ≤ b.U) (hne : (points W).Nonempty)
    (hloc : Measurable fun T : Fld b.U => b.gauge.localize W T) :
    AEMeasurable (fun x => if b.wall (A x) ⊆ points W then some (R x) else none) b.law ∧
      (∀ S : Set (Option X), MeasurableSet S →
        Known b.law (observed fun x => b.gauge.localize W (h0 x))
          ((fun x => if b.wall (A x) ⊆ points W then some (R x) else none) ⁻¹' S)) := by
  obtain ⟨hR, f, hf, hfR⟩ := m.reads
  have hζ : Measurable fun r : X => if b.wall (f r) ⊆ points W then some r else none :=
    Measurable.ite (hf (N25_1.measurableSet_wall_subset b.U W)) N25_1.measurable_option_some measurable_const
  have hV : AEMeasurable (fun x => if b.wall (A x) ⊆ points W then some (R x) else none) b.law := by
    refine (hζ.comp_aemeasurable hR).congr (hfR.mono fun x hx => ?_)
    show (if b.wall (f (R x)) ⊆ points W then some (R x) else none) =
      if b.wall (A x) ⊆ points W then some (R x) else none
    rw [hx]
  refine ⟨hV, fun S hS => ?_⟩
  obtain ⟨K, hK, -, hCI⟩ := m.isLocal h0 h0m h0e W hW hne
  refine known_of_indep (h' := h0) (K := K) (hloc.comp h0m) hV (φ := hV.mk _) hV.measurable_mk ?_
    (fun u g hu hg => hCI u g hu hg) hS
  filter_upwards [hV.ae_eq_mk, h0e] with x hx he
  rw [← show x = h0 x from he]
  exact hx

/-- The pair of the records of two local sets is local, with their union. -/
theorem localOn_pair_record (m₁ : LocalRecord b R₁ A₁ M₁) (m₂ : LocalRecord b R₂ A₂ M₂)
    {h0 : Fld b.U → Fld b.U} (h0m : Measurable h0) (h0e : id =ᵐ[b.law] h0) {W : Window} (hW : W ≤ b.U)
    (hne : (points W).Nonempty) (hloc : Measurable fun T : Fld b.U => b.gauge.localize W T) :
    N25_1.LocalOn b b.law h0 (fun h => (R₁ h, R₂ h)) (fun h => A₁ h ⊓ A₂ h) W := by
  obtain ⟨hV₁, k₁⟩ := known_record m₁ h0m h0e hW hne hloc
  obtain ⟨hV₂, k₂⟩ := known_record m₂ h0m h0e hW hne hloc
  obtain ⟨K, hK, hG, -⟩ := m₁.isLocal h0 h0m h0e W hW hne
  refine ⟨K, hK, hG, fun f g hf hg => ?_⟩
  intro Z_W
  have e : Z_W = fun x => (if b.wall (A₁ x) ⊆ points W then some (R₁ x) else none).bind fun a =>
      (if b.wall (A₂ x) ⊆ points W then some (R₂ x) else none).map fun c => (a, c) := by
    funext x
    have hw : b.wall (A₁ x ⊓ A₂ x) ⊆ points W ↔ b.wall (A₁ x) ⊆ points W ∧ b.wall (A₂ x) ⊆ points W := by
      rw [wall_inf, union_subset_iff]
    show (if b.wall (A₁ x ⊓ A₂ x) ⊆ points W then some (R₁ x, R₂ x) else none) = _
    by_cases h1 : b.wall (A₁ x) ⊆ points W <;> by_cases h2 : b.wall (A₂ x) ⊆ points W <;>
      simp [hw, h1, h2]
  rw [e]
  have hV := measurable_optionPair.comp_aemeasurable (hV₁.prodMk hV₂)
  refine lintegral_of_known (hloc.comp h0m) h0m hG hV (fun S hS => ?_) hf hg
  have h1 : @Measurable _ _ (knownSigma b.law (observed fun x => b.gauge.localize W (h0 x))) _
      fun x => if b.wall (A₁ x) ⊆ points W then some (R₁ x) else none := fun S hS => k₁ S hS
  have h2 : @Measurable _ _ (knownSigma b.law (observed fun x => b.gauge.localize W (h0 x))) _
      fun x => if b.wall (A₂ x) ⊆ points W then some (R₂ x) else none := fun S hS => k₂ S hS
  exact measurable_optionPair.comp (h1.prodMk h2) hS

end Pair

/-! ## The germ at a smaller set is contained in the germ at a larger one -/

theorem gridWin_le (U : Window) (K : Set ℂ) (n : ℕ) : N25_1.gridWin U K n ≤ U :=
  fun _ hw => (N25_1.points_gridWin_subset U K n hw).1

theorem gridWin_mono_set (U : Window) {K K' : Set ℂ} (hK : K ⊆ K') (n : ℕ) :
    N25_1.gridWin U K n ≤ N25_1.gridWin U K' n := by
  have h : N25_1.gridSet K n ⊆ N25_1.gridSet K' n := by
    rintro w ⟨i, j, hw, h | ⟨hb, h⟩⟩
    · obtain ⟨v, hv, u, hu, huv⟩ := h
      exact ⟨i, j, hw, Or.inl ⟨v, hv, u, hK hu, huv⟩⟩
    · exact ⟨i, j, hw, Or.inr ⟨fun hb' => hb (hb'.subset hK), h⟩⟩
  exact interior_mono (inter_subset_inter_right _ h)

/-- Localizing to a window and then to a smaller one is localizing to the smaller one. -/
theorem localize_twice {b : Background} (hb : b.valid) (hplane : b.U = ⊤ → ∃ r > 0, b.gauge = .turns r)
    {V W : Window} (hVW : V ≤ W) (hW : W ≤ b.U) (T : Fld b.U) :
    b.gauge.localize V (b.gauge.localize W T) = b.gauge.localize V T := by
  by_cases hne : (points V).Nonempty
  swap
  · have h0 : ∀ φ : Test V, φ = 0 := fun φ => by
      refine DFunLike.ext _ _ fun z => ?_
      exact image_eq_zero_of_notMem_tsupport fun hz => hne ⟨z, φ.tsupport_subset hz⟩
    refine N25_2Pin.fld_ext fun φ => ?_
    rw [h0 φ, map_zero, map_zero]
  have hrr : restrictField V (restrictField W T) = restrictField V T := N28_2Fin.restrict_restrict hVW hW T
  by_cases htop : b.U = ⊤
  · obtain ⟨r, hr, hg⟩ := hplane htop
    have hneW : (points W).Nonempty := hne.mono hVW
    have hs : ∀ (g : Fld W) (c : ℝ), restrictField V (shift g c) = shift (restrictField V g) c := by
      intro g c
      refine N25_2Pin.fld_ext fun φ => ?_
      have hm : mass (asTest W φ : Test W) = mass φ := by
        have h : ((asTest W φ : Test W) : ℂ → ℝ) = φ := by
          have hex : ∃ ψ : Test W, ∀ z, ψ z = φ z :=
            ⟨⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hVW⟩, fun _ => rfl⟩
          exact funext (Classical.epsilon_spec (p := fun ψ : Test W => ∀ z, ψ z = φ z) hex)
        unfold mass
        rw [h]
      rw [N2_3R.restrictField_apply hVW, N25_2Pin.shift_apply, N25_2Pin.shift_apply,
        N2_3R.restrictField_apply hVW, hm]
    unfold Gauge.localize
    rw [hg, N25_2Pin.pin_turns hneW hr]
    unfold N25_2Pin.canon
    rw [hs, N25_2Pin.pin_turns_shift hne hr, hrr]
  · have hg := (hb.resolve_right fun h => htop h.1).2.2.2
    unfold Gauge.localize
    rw [hg]
    exact hrr

/-- The germ patch of level `n` at the wall of the window `a`. -/
def germPatch (b : Background) (a : Window) (n : ℕ) (h : Fld b.U) : Patch :=
  ⟨N25_1.gridWin b.U (b.wall a) n, b.gauge.localize (N25_1.gridWin b.U (b.wall a) n) h⟩

theorem measurable_dom : Measurable Patch.dom :=
  measurable_fst.comp (comap_measurable fun p : Patch => (p.dom, p.read))

theorem measurable_read (ψ : PlaneTest) : Measurable fun q : Patch => q.read ψ :=
  (measurable_pi_apply ψ).comp (measurable_snd.comp (comap_measurable fun p : Patch => (p.dom, p.read)))

/-- The field of a patch, localized to a window inside its domain, is a measurable function of the patch. -/
theorem measurable_patch_localize {b : Background} (hb : b.valid)
    (hplane : b.U = ⊤ → ∃ r > 0, b.gauge = .turns r) (V : Window) :
    ∃ res : Patch → Fld V, Measurable res ∧ ∀ q : Patch, V ≤ q.dom → res q = b.gauge.localize V q.h := by
  set rr : Patch → Fld V := fun q => if V ≤ q.dom then restrictField V q.h else 0 with hrr
  have hdom : MeasurableSet {q : Patch | V ≤ q.dom} := by
    have h : {q : Patch | V ≤ q.dom} = Patch.dom ⁻¹' {A : Window | points V \ points A ⊆ points (⊥ : Window)} := by
      ext q
      show points V ⊆ points q.dom ↔ points V \ points q.dom ⊆ points (⊥ : Window)
      rw [show points (⊥ : Window) = ∅ from rfl, subset_empty_iff, diff_eq_empty]
    rw [h]
    exact measurable_dom (N25_1.measurableSet_wall_subset V ⊥)
  have hm : Measurable rr := by
    refine N2_3R.measurable_fld_iff.2 fun φ => ?_
    have e : (fun q => rr q φ) = fun q => if V ≤ q.dom then q.read (InteractingSLE.GFF.testIncl V ⊤ φ) else 0 := by
      funext q
      show (if V ≤ q.dom then restrictField V q.h else 0) φ = _
      split_ifs with h
      · have hc : ((InteractingSLE.GFF.testIncl V ⊤ φ : PlaneTest) : ℂ → ℝ) = φ := InteractingSLE.GFF.coe_testIncl le_top φ
        have hs : tsupport ((InteractingSLE.GFF.testIncl V ⊤ φ : PlaneTest) : ℂ → ℝ) ⊆ points q.dom := by
          rw [hc]
          exact φ.tsupport_subset.trans h
        rw [N2_3R.restrictField_apply h]
        show _ = if tsupport ((InteractingSLE.GFF.testIncl V ⊤ φ : PlaneTest) : ℂ → ℝ) ⊆ points q.dom then
          q.h (asTest q.dom (InteractingSLE.GFF.testIncl V ⊤ φ)) else 0
        rw [if_pos hs, hc]
      · rfl
    rw [e]
    exact Measurable.ite hdom (measurable_read _) measurable_const
  have hpin : Measurable (b.gauge.pin : Fld V → Fld V) := by
    by_cases hne : (points V).Nonempty
    · by_cases htop : b.U = ⊤
      · obtain ⟨r, hr, hg⟩ := hplane htop
        rw [hg]
        exact N25_2Pin.measurable_pin_turns hne hr
      · rw [(hb.resolve_right fun h => htop h.1).2.2.2]
        exact measurable_id
    · have : Subsingleton (Fld V) := by
        refine ⟨fun x y => N25_2Pin.fld_ext fun φ => ?_⟩
        have h0 : φ = 0 := by
          refine DFunLike.ext _ _ fun z => ?_
          exact image_eq_zero_of_notMem_tsupport fun hz => hne ⟨z, φ.tsupport_subset hz⟩
        rw [h0, map_zero, map_zero]
      intro s _
      exact (Set.Subsingleton.measurableSet fun x _ y _ => Subsingleton.elim x y)
  refine ⟨fun q => b.gauge.pin (rr q), hpin.comp hm, fun q h => ?_⟩
  show b.gauge.pin (if V ≤ q.dom then restrictField V q.h else 0) = b.gauge.pin (restrictField V q.h)
  rw [if_pos h]

/-- The germ of the field at a set whose wall is smaller, with a record read from a larger one, is contained in the
germ at the larger set with the larger record. -/
theorem germ_le {b : Background} (hb : b.valid) (hplane : b.U = ⊤ → ∃ r > 0, b.gauge = .turns r)
    {Y X : Type} [MeasurableSpace Y] [MeasurableSpace X] {Z : Fld b.U → Y} {prj : Y → X} (hπ : Measurable prj)
    {A A' : Fld b.U → Window} {f : X → Window} (hf : Measurable f) (hA' : ∀ᵐ h ∂b.law, A' h = f (prj (Z h)))
    (hsub : ∀ h, b.wall (A' h) ⊆ b.wall (A h)) (n : ℕ) :
    readSigma b.law (fun h => (prj (Z h), germPatch b (A' h) n h)) ≤
      readSigma b.law (fun h => (Z h, germPatch b (A h) n h)) := by
  set V : Window → Window := fun a => N25_1.gridWin b.U (b.wall a) n with hV
  have hcount : (range V).Countable := by
    refine (N25_1.countable_range_rawGrid_win b.U n).mono ?_
    rintro _ ⟨a, rfl⟩
    exact ⟨b.wall a, rfl⟩
  choose res hres hres' using fun v : Window => measurable_patch_localize hb hplane v
  set Φ : Y × Patch → X × Patch := fun z => (prj z.1, ⟨V (f (prj z.1)), res (V (f (prj z.1))) z.2⟩) with hΦ
  have hΦm : Measurable Φ := by
    refine (hπ.comp measurable_fst).prodMk fun s hs => ?_
    have h : (fun z : Y × Patch => (⟨V (f (prj z.1)), res (V (f (prj z.1))) z.2⟩ : Patch)) ⁻¹' s =
        ⋃ v ∈ range V, ((fun z : Y × Patch => f (prj z.1)) ⁻¹' {a | V a = v}) ∩
          (fun z : Y × Patch => (⟨v, res v z.2⟩ : Patch)) ⁻¹' s := by
      ext z
      simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_setOf_eq, exists_prop]
      constructor
      · exact fun hz => ⟨_, mem_range_self _, rfl, hz⟩
      · rintro ⟨v, -, rfl, hz⟩
        exact hz
    rw [h]
    refine MeasurableSet.biUnion hcount fun v _ => MeasurableSet.inter ?_ ?_
    · exact (hf.comp (hπ.comp measurable_fst)) (N25_1.measurableSet_rawGrid_fiber b.U n v)
    · exact ((N25_1.measurable_patch_mk v).comp ((hres v).comp measurable_snd)) hs
  refine N27_1.Q025.Items.readSigma_mono_of_ae_comp hΦm (hA'.mono fun h hh => ?_)
  have hle : V (A' h) ≤ V (A h) := gridWin_mono_set b.U (hsub h) n
  have e : res (V (A' h)) (germPatch b (A h) n h) = b.gauge.localize (V (A' h)) h := by
    rw [hres' _ _ hle]
    exact localize_twice hb hplane hle (gridWin_le _ _ _) h
  refine Prod.ext rfl ?_
  show (⟨V (A' h), b.gauge.localize (V (A' h)) h⟩ : Patch) =
    ⟨V (f (prj (Z h))), res (V (f (prj (Z h)))) (germPatch b (A h) n h)⟩
  rw [← hh, e]

/-- The germ of the field at the sets `A`, with the record `Z`. -/
def germSigma {Y : Type} [MeasurableSpace Y] (b : Background) (Z : Fld b.U → Y) (A : Fld b.U → Window) :
    MeasurableSpace (Fld b.U) :=
  ⨅ n : ℕ, readSigma b.law fun h => (Z h, germPatch b (A h) n h)

theorem germSigma_le {Y : Type} [MeasurableSpace Y] (b : Background) (Z : Fld b.U → Y) (A : Fld b.U → Window) :
    germSigma b Z A ≤ (inferInstance : MeasurableSpace (Fld b.U)) :=
  (iInf_le _ 0).trans (MeasurableSpace.generateFrom_le fun _ h => h.1)

/-! ## S2 -/

section Two

variable {p : Seed} {b : Background} {X₁ X₂ : Type} [MeasurableSpace X₁] [MeasurableSpace X₂]
  {R₁ : Fld b.U → X₁} {R₂ : Fld b.U → X₂} {A₁ A₂ : Fld b.U → Window} {M₁ M₂ : Fld b.U → Fld b.U}

theorem valid_core (hb : offCoreFits b p) (hk : flowing p.q) : b.valid := by
  rcases hb with hb | rfl
  · exact hb.1.1
  · exact Or.inr ⟨rfl, rfl, Lib.N26_1.period_pos hk⟩

theorem plane_core (hb : offCoreFits b p) (hk : flowing p.q) (hU : b.U = ⊤) : ∃ r > 0, b.gauge = .turns r := by
  rcases hb with hb | rfl
  · exact absurd hU hb.2
  · exact ⟨_, Lib.N26_1.period_pos hk, rfl⟩

theorem prob_core (hb : offCoreFits b p) (hp : p.good) (hk : flowing p.q) : IsProbabilityMeasure b.law :=
  Bgd.isProb (hb.imp_left fun h => h.1) hp hk

/-- **S2, the mean.** Two local sets, each given by the field, have together a mean given some `G` which contains
both records. -/
theorem joint_mean (hb : offCoreFits b p) (hp : p.good) (hk : flowing p.q)
    (m₁ : LocalRecord b R₁ A₁ M₁) (m₂ : LocalRecord b R₂ A₂ M₂)
    (h₁ : ∀ᵐ h ∂b.law, b.allowed (A₁ h) ∧ (b.wall (A₁ h)).Nonempty)
    (h₂ : ∀ᵐ h ∂b.law, b.allowed (A₂ h) ∧ (b.wall (A₂ h)).Nonempty)
    (c₁ : Containment b b.law id A₁) (c₂ : Containment b b.law id A₂) :
    ∃ (G : Iic (inferInstance : MeasurableSpace (Fld b.U))) (M : Fld b.U → Fld b.U),
      (readSigma b.law fun h => (R₁ h, b.gauge.pin (M₁ h))) ≤ G.1 ∧
      (readSigma b.law fun h => (R₂ h, b.gauge.pin (M₂ h))) ≤ G.1 ∧
      SplitMean b b.law G.1 id (fun h => A₁ h ⊓ A₂ h) M := by
  have hbv := valid_core hb hk
  have hplane := plane_core hb hk
  have : IsProbabilityMeasure b.law := prob_core hb hp hk
  obtain ⟨hR₁, f₁, hf₁, e₁⟩ := m₁.reads
  obtain ⟨hR₂, f₂, hf₂, e₂⟩ := m₂.reads
  set Z : Fld b.U → X₁ × X₂ := fun h => (R₁ h, R₂ h) with hZ
  set A : Fld b.U → Window := fun h => (A₁ h ⊓ A₂ h) ⊓ b.U with hA
  have hwall : ∀ h, b.wall (A h) = b.wall (A₁ h ⊓ A₂ h) := by
    intro h
    show points b.U \ (points (A₁ h ⊓ A₂ h) ∩ points b.U) = points b.U \ points (A₁ h ⊓ A₂ h)
    rw [diff_inter, diff_self, union_empty]
  have hZm : AEMeasurable Z b.law := hR₁.prodMk hR₂
  have hAe : ∀ᵐ h ∂b.law, A h = A₁ h ⊓ A₂ h := by
    filter_upwards [h₁] with h hh
    exact inf_eq_left.2 (inf_le_left.trans hh.1.1)
  have hrec : Recovers b.law Z A := by
    refine ⟨hZm, fun z => (f₁ z.1 ⊓ f₂ z.2) ⊓ b.U, ?_, ?_⟩
    · exact (N30_2Fin.measurable_inf_window.comp
        (((N30_2Fin.measurable_inf_window.comp
          ((hf₁.comp measurable_fst).prodMk (hf₂.comp measurable_snd))).prodMk measurable_const)))
    · filter_upwards [e₁, e₂] with h a c
      show (f₁ (R₁ h) ⊓ f₂ (R₂ h)) ⊓ b.U = (A₁ h ⊓ A₂ h) ⊓ b.U
      rw [a, c]
  have hadm : ∀ᵐ h ∂b.law, LQGMetric.ZBAdmissible (A h) := by
    filter_upwards [h₁, hAe] with h hh he
    refine N25_3Fin.adm_allowed hbv ⟨inf_le_right, fun hU => ?_⟩
    exact InteractingSLE.GFF.zbAdmissible_mono (he ▸ inf_le_left) (hh.1.2 hU)
  have hne : ∀ᵐ h ∂b.law, (b.wall (A h)).Nonempty := by
    filter_upwards [h₁] with h hh
    rw [hwall, wall_inf]
    exact hh.2.mono subset_union_left
  have hlaw : HasLawOn b.law id b.law := ⟨aemeasurable_id, Measure.map_id⟩
  have hloc : ∀ W : Window, W ≤ b.U → (points W).Nonempty →
      N25_1.LocalOn b b.law (hlaw.1.mk id) Z A W := by
    intro W hW hWne
    have h := localOn_pair_record m₁ m₂ hlaw.1.measurable_mk hlaw.1.ae_eq_mk hW hWne
      (N25_1.measurable_localize hbv hplane hW hWne)
    obtain ⟨K, hK, hG, hCI⟩ := h
    refine ⟨K, hK, hG, fun f g hf hg => ?_⟩
    have := hCI f g hf hg
    simp only [hwall] at this ⊢
    exact this
  obtain ⟨M, hgerm, -⟩ := N25_1.germMean_of_local hbv hplane hlaw hZm hrec (fun _ => inf_le_right) hadm hne hloc
  have hM : SplitMean b b.law (germSigma b Z A) id (fun h => A₁ h ⊓ A₂ h) M :=
    N27_4.splitMean_congr (germSigma b Z A) (hAe : A =ᵐ[b.law] fun h => A₁ h ⊓ A₂ h) EventuallyEq.rfl hgerm
  have hrecd : ∀ {X : Type} [MeasurableSpace X] (R : Fld b.U → X) (M' : Fld b.U → Fld b.U) (A' : Fld b.U → Window)
      (prj : X₁ × X₂ → X) (f : X → Window), Measurable prj → Measurable f → (∀ h, prj (Z h) = R h) →
      (∀ᵐ h ∂b.law, A' h = f (R h)) → (∀ h, b.wall (A' h) ⊆ b.wall (A h)) →
      SplitMean b b.law (⨅ n : ℕ, readSigma b.law fun h => (R h, germPatch b (A' h) n h)) id A' M' →
      (readSigma b.law fun h => (R h, b.gauge.pin (M' h))) ≤ germSigma b Z A := by
    intro X _ R M' A' prj f hπ hf hπR hA'f hsub hs
    unfold germSigma
    refine le_iInf fun n => ?_
    have hle : readSigma b.law (fun h => (R h, germPatch b (A' h) n h)) ≤
        readSigma b.law (fun h => (Z h, germPatch b (A h) n h)) := by
      have := germ_le hbv hplane (Z := Z) (prj := prj) hπ (A := A) (A' := A') hf
        (hA'f.mono fun h hh => by rw [hπR]; exact hh) hsub n
      simpa only [hπR] using this
    have hpinM := hs.2.2.1
    have hG' : (⨅ n : ℕ, readSigma b.law fun h => (R h, germPatch b (A' h) n h)) ≤
        readSigma b.law (fun h => (Z h, germPatch b (A h) n h)) := (iInf_le _ n).trans hle
    refine MeasurableSpace.generateFrom_le fun S hS => ?_
    obtain ⟨hSm, C, ⟨D, hD, rfl⟩, hSC⟩ := hS
    refine MeasurableSpace.measurableSet_generateFrom ⟨hSm, ?_⟩
    have h1 : @Measurable _ _ (knownSigma b.law (observed fun h => (Z h, germPatch b (A h) n h))) _ R := by
      intro B hB
      refine ⟨(fun h => (Z h, germPatch b (A h) n h)) ⁻¹' ((fun z => prj z.1) ⁻¹' B),
        ⟨_, (hπ.comp measurable_fst) hB, rfl⟩, ae_of_all _ fun h => ?_⟩
      show R h ∈ B ↔ prj (Z h) ∈ B
      rw [hπR]
    have h2 : @Measurable _ _ (knownSigma b.law (observed fun h => (Z h, germPatch b (A h) n h))) _
        fun h => b.gauge.pin (M' h) := by
      intro B hB
      obtain ⟨E, hE, hEe⟩ := hpinM.2 B hB
      have hk' : readSigma b.law (fun h => (Z h, germPatch b (A h) n h)) ≤
          knownSigma b.law (observed fun h => (Z h, germPatch b (A h) n h)) :=
        MeasurableSpace.generateFrom_le fun _ h => h.2
      obtain ⟨W, hW, hEW⟩ := hk' E (hG' E hE)
      refine ⟨W, hW, ?_⟩
      filter_upwards [hEe, hEW] with x a c
      exact a.trans c
    have h3 := (h1.prodMk h2) hD
    obtain ⟨F, hF, hFe⟩ := h3
    exact ⟨F, hF, by filter_upwards [hSC, hFe] with x a c using a.trans c⟩
  refine ⟨⟨germSigma b Z A, germSigma_le b Z A⟩, M, ?_, ?_, hM⟩
  · refine hrecd R₁ M₁ A₁ Prod.fst f₁ measurable_fst hf₁ (fun _ => rfl) (e₁.mono fun _ h => h.symm)
      (fun h => ?_) m₁.germ
    rw [hwall, wall_inf]
    exact subset_union_left
  · refine hrecd R₂ M₂ A₂ Prod.snd f₂ measurable_snd hf₂ (fun _ => rfl) (e₂.mono fun _ h => h.symm)
      (fun h => ?_) m₂.germ
    rw [hwall, wall_inf]
    exact subset_union_right

/-- **S2, the banks.** At a common bank of the two sets the two means agree. -/
theorem common_bank (hb : offCoreFits b p) (hp : p.good) (hk : flowing p.q)
    (m₁ : LocalRecord b R₁ A₁ M₁) (m₂ : LocalRecord b R₂ A₂ M₂)
    (h₁ : ∀ᵐ h ∂b.law, b.allowed (A₁ h) ∧ IsCompact (b.wall (A₁ h)) ∧ IsConnected (b.wall (A₁ h)))
    (h₂ : ∀ᵐ h ∂b.law, b.allowed (A₂ h) ∧ IsCompact (b.wall (A₂ h)) ∧ IsConnected (b.wall (A₂ h)))
    (c₁ : Containment b b.law id A₁) (c₂ : Containment b b.law id A₂) :
    ∀ᵐ h ∂b.law, ∀ (f : ℂ → ℂ) (R : ℝ), N30_4Fin.Chart f R →
      (∀ y ∈ Ioo (-R) R, f (y : ℂ) ∈ b.wall (A₁ h) ∩ b.wall (A₂ h)) →
      MapsTo f (halfDisk R) (points (A₁ h) ∩ points (A₂ h)) → ∀ y ∈ Ioo (-R) R,
        Tendsto (fun x => hvalue (M₁ h) (f x) - hvalue (M₂ h) (f x)) (𝓝[IGBlueprint.H] (y : ℂ)) (𝓝 0) := by
  have hbv := valid_core hb hk
  have : IsProbabilityMeasure b.law := prob_core hb hp hk
  obtain ⟨G, M, g₁, g₂, hM⟩ := joint_mean hb hp hk m₁ m₂ (h₁.mono fun _ h => ⟨h.1, h.2.2.nonempty⟩)
    (h₂.mono fun _ h => ⟨h.1, h.2.2.nonempty⟩) c₁ c₂
  have one : ∀ {X : Type} [MeasurableSpace X] (R : Fld b.U → X) (A' : Fld b.U → Window) (M' : Fld b.U → Fld b.U),
      LocalRecord b R A' M' →
      (∀ᵐ h ∂b.law, b.allowed (A' h) ∧ IsCompact (b.wall (A' h)) ∧ IsConnected (b.wall (A' h))) →
      (readSigma b.law fun h => (R h, b.gauge.pin (M' h))) ≤ G.1 →
      (∀ h, A' h ⊓ (A₁ h ⊓ A₂ h) = A₁ h ⊓ A₂ h) →
      ∀ᵐ h ∂b.law, ∀ (f : ℂ → ℂ) (r : ℝ), N30_4Fin.Chart f r →
        (∀ y ∈ Ioo (-r) r, f (y : ℂ) ∈ b.wall (A' h)) →
        MapsTo f (halfDisk r) (points (A₁ h ⊓ A₂ h)) → ∀ y ∈ Ioo (-r) r,
          Tendsto (fun w => hvalue (M h - M' h) (f w)) (𝓝[IGBlueprint.H] (y : ℂ)) (𝓝 0) := by
    intro X _ R A' M' m ha hle hinf
    obtain ⟨hR, f, hf, hfR⟩ := m.reads
    have hpin : AEMeasurable (fun h => b.gauge.pin (M' h)) b.law := m.mean.2.2.1.1
    have hm' : SplitMean b b.law G.1 id (fun h => A' h ⊓ (A₁ h ⊓ A₂ h)) M := by
      rw [show (fun h => A' h ⊓ (A₁ h ⊓ A₂ h)) = fun h => A₁ h ⊓ A₂ h from funext hinf]
      exact hM
    have h := N30_4Fin.core_conf (P := b.law) (b := b) (h := id) (M₁ := M') (M' := M) (M := M) (A₁ := A')
      (A := fun h => A₁ h ⊓ A₂ h) (R₁ := fun h => (R h, b.gauge.pin (M' h))) (G := G.1) G.2 hle aemeasurable_id
      m.mean hm' (ae_of_all _ fun _ _ => rfl) (hR.prodMk hpin) (a := fun r => f r.1) (hf.comp measurable_fst)
      hfR (ha.mono fun _ h => h.1.1) (ha.mono fun _ h => ⟨h.2.1.isClosed, h.2.2.isPreconnected⟩)
    filter_upwards [h] with x hx
    refine fun f r hc hw hmaps => hx ?_ f r hc hw hmaps
    show points (A₁ x ⊓ A₂ x) ⊆ points (A' x)
    exact fun z hz => by
      rw [← hinf x] at hz
      exact hz.1
  have k₁ := one R₁ A₁ M₁ m₁ h₁ g₁ (fun h => inf_eq_right.2 inf_le_left)
  have k₂ := one R₂ A₂ M₂ m₂ h₂ g₂ (fun h => inf_eq_right.2 inf_le_right)
  filter_upwards [k₁, k₂, hM.2.2.2.1, m₁.mean.2.2.2.1, m₂.mean.2.2.2.1, h₁] with h a c hMh hM₁ hM₂ hh
  intro f r hc hw hmaps y hy
  have hmaps' : MapsTo f (halfDisk r) (points (A₁ h ⊓ A₂ h)) := hmaps
  have t₁ := a f r hc (fun y hy => (hw y hy).1) hmaps' y hy
  have t₂ := c f r hc (fun y hy => (hw y hy).2) hmaps' y hy
  have t := t₂.sub t₁
  rw [sub_zero] at t
  refine t.congr' ?_
  have hO : IsOpen (points (A₁ h ⊓ A₂ h)) := (A₁ h ⊓ A₂ h).isOpen
  obtain ⟨g, hg, hr⟩ := hMh
  have hOU : points (A₁ h ⊓ A₂ h) ⊆ points b.U := fun z hz => hh.1.1 hz.1
  have sub : ∀ (M' : Fld b.U) (A' : Window), points (A₁ h ⊓ A₂ h) ⊆ points A' → HarmonicDist M' (points A') →
      ∀ w ∈ points (A₁ h ⊓ A₂ h), hvalue (M h - M') w = g w - hvalue M' w := by
    intro M' A' hs ⟨g', hg', hr'⟩ w hw'
    have hg'' := hg'.mono hs
    have hr'' : Represents M' (points (A₁ h ⊓ A₂ h)) g' := fun φ hφ => hr' φ (hφ.trans hs)
    rw [N27_3K1.hvalue_sub hO hOU hg hg'' hr hr'' hw', N26_2.hvalue_eq hO hOU hg'' hr'' hw']
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (y : ℂ) (ε := r - |y|)
    (by have := abs_lt.2 ⟨hy.1, hy.2⟩; linarith))] with w hwH hwb
  have hwr : w ∈ halfDisk r := by
    refine ⟨hwH, mem_ball_zero_iff.2 ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hwb
    have h2 := norm_le_norm_add_norm_sub' w (y : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs] at h2
    linarith
  have hfw := hmaps' hwr
  show hvalue (M h - M₂ h) (f w) - hvalue (M h - M₁ h) (f w) = hvalue (M₁ h) (f w) - hvalue (M₂ h) (f w)
  rw [sub _ (A₂ h) (fun z hz => hz.2) hM₂ _ hfw, sub _ (A₁ h) (fun z hz => hz.1) hM₁ _ hfw]
  ring

end Two

end IGBlueprint.PrintedP5

#print axioms IGBlueprint.PrintedP5.joint_mean
#print axioms IGBlueprint.PrintedP5.common_bank
