import IGBlueprint.Lib.N79_1HitCutRoot
import IGBlueprint.Lib.N1_1Prefix
import IGBlueprint.Lib.N10_8FinSep
import IGBlueprint.Lib.N27_3_LineFlow
import IGBlueprint.Lib.N5_2F
import IGBlueprint.Lib.N5_2FlowCompletion
import IGBlueprint.Lib.CurvePartClock

/-!
`OneCut`: a line of one cut that approaches a point of the force arc is, near that point, part of the lines
from nearby boundary points in smaller half discs.
-/

namespace IGBlueprint.Root79Line2

open IGBlueprint AnnularCut IGBlueprint.Root79Transport IGBlueprint.Lib.N79_1Nest MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint.Lib IGBlueprint.Lib.N62_7Fin IGBlueprint.Lib.N62_4 InteractingSLE IGBlueprint.Lib.N79_1 IGBlueprint.StartFree
open IGBlueprint.Lib.N79_1Edge (halfD)
open scoped NNReal ENNReal Real Classical

set_option maxHeartbeats 1000000

/-! ### A sub-arc from a monotone clock -/

theorem subarc_of_mono {A F : Curve} (hA : A.Simple) (hF : F.Simple) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ 1) {σ : ℝ → ℝ} (hσ : StrictMonoOn σ (Icc a b)) (hm : MapsTo σ (Icc a b) unitInterval)
    (he : ∀ t ∈ Icc a b, F.run (σ t) = A.run t) : (A.part a b).subarc F := by
  have haa : a ∈ Icc a b := left_mem_Icc.2 hab.le
  have hbb : b ∈ Icc a b := right_mem_Icc.2 hab.le
  have hab' : σ a < σ b := hσ haa hbb hab
  have h0a : 0 ≤ σ a := (hm haa).1
  have h1b : σ b ≤ 1 := (hm hbb).2
  -- the values of the clock are an interval
  have hsur : Icc (σ a) (σ b) ⊆ σ '' Icc a b := by
    set G : unitInterval → Sph := fun u => F.run u with hG
    have hGc : Continuous G := (IGBlueprint.Lib.N17_2Window.continuous_run F).comp continuous_subtype_val
    have hGi : Function.Injective G := fun u v h => Subtype.ext (hF u.2 v.2 h)
    have hGe : IsEmbedding G := (hGc.isClosedEmbedding hGi).isEmbedding
    have hS : IsPreconnected (G ⁻¹' (A.run '' Icc a b)) := by
      refine hGe.isInducing.isPreconnected_image.1 ?_
      rw [image_preimage_eq_of_subset]
      · exact isPreconnected_Icc.image _ (IGBlueprint.Lib.N17_2Window.continuous_run A).continuousOn
      rintro _ ⟨t, ht, rfl⟩
      exact ⟨⟨σ t, hm ht⟩, he t ht⟩
    have hS' := hS.image (Subtype.val : unitInterval → ℝ) continuous_subtype_val.continuousOn
    have hmem : ∀ t ∈ Icc a b, σ t ∈ Subtype.val '' (G ⁻¹' (A.run '' Icc a b)) := fun t ht =>
      ⟨⟨σ t, hm ht⟩, ⟨t, ht, (he t ht).symm⟩, rfl⟩
    intro x hx
    obtain ⟨u, ⟨t, ht, hu⟩, rfl⟩ := hS'.Icc_subset (hmem a haa) (hmem b hbb) hx
    refine ⟨t, ht, ?_⟩
    exact hF (hm ht) u.2 ((he t ht).trans hu)
  have himg : σ '' Icc a b = Icc (σ a) (σ b) := by
    refine Subset.antisymm ?_ hsur
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨hσ.monotoneOn haa ht ht.1, hσ.monotoneOn ht hbb ht.2⟩
  have htr : (A.part a b).run '' Icc 0 1 = (F.part (σ a) (σ b)).run '' Icc 0 1 := by
    change (A.part a b).trace = (F.part (σ a) (σ b)).trace
    rw [IGBlueprint.Lib.N15_1.trace_part A ha hab.le hb, IGBlueprint.Lib.N15_1.trace_part F h0a hab'.le h1b,
      ← himg, image_image]
    exact (image_congr he).symm
  have hC : (A.part a b).Simple := IGBlueprint.Lib.N4_5B.simple_part hA ha hab hb
  have hD : (F.part (σ a) (σ b)).Simple := IGBlueprint.Lib.N4_5B.simple_part hF h0a hab' h1b
  have h0 : (A.part a b).run 0 = (F.part (σ a) (σ b)).run 0 := by
    change (A.part a b).start = (F.part (σ a) (σ b)).start
    rw [IGBlueprint.Lib.N1_1J.part_start, IGBlueprint.Lib.N1_1J.part_start]
    exact (he a haa).symm
  have h := part_eq_part hC hD (s := 1) (t := 1) ⟨one_pos, le_rfl⟩ ⟨one_pos, le_rfl⟩ htr h0
  rw [IGBlueprint.Lib.N1_1.part_zero_one, IGBlueprint.Lib.N1_1.part_zero_one] at h
  exact ⟨σ a, hm haa, σ b, ⟨hab'.le, h1b⟩, h.symm⟩

/-! ### A flow line as a curve -/

theorem im_of_pt_mem {z : ℂ} (h : pt z ∈ closure half) : 0 ≤ z.im := by
  have h1 : z ∈ closure QuantumZipper.H := by
    rw [OnePoint.isOpenEmbedding_coe.isEmbedding.closure_eq_preimage_closure_image]
    exact h
  rwa [show closure QuantumZipper.H = {z : ℂ | 0 ≤ z.im} from Complex.closure_setOfPred_lt_im 0] at h1

theorem flow_facts {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {k x θ : ℝ}
    (hk : flowing k) (b : Steps) {h : Ω → HField} {η : Ω → ℝ≥0 → ℂ} {ζ : Ω → ℝ≥0∞}
    (hF : InteractingSLE.IsFlowLine k b.value b.changes x θ P h η ζ) :
    ∀ᵐ ω ∂P, IGBlueprint.Lib.N5_2.Regular (η ω) (ζ ω) ∧ InjOn (η ω) {t | (t:ℝ≥0∞) ≤ ζ ω} ∧ η ω 0 = x ∧
      ∀ σ : ℝ≥0, (σ:ℝ≥0∞) ≤ ζ ω → 0 ≤ (η ω σ).im := by
  have hco := IGBlueprint.Lib.N5_2.ae_continuousOn hF
  have htr := IGBlueprint.Lib.N5_2.ae_transient hk.1 (IGBlueprint.Lib.N5_2.word_ordered b k x θ) hF
  have hi := Theorem15.ae_injOn_of_isFlowLine Theorem15.aux25Statement hk.1 hk.2 hF
  obtain ⟨h',F,W,VL,VR,B,-,hC,hgen⟩ := hF
  filter_upwards [hco,htr,hi,hC.1.2.2.2.2,hgen] with ω hco htr hi hpath hgen
  refine ⟨⟨hco,htr⟩, hi, sub_eq_zero.1 hgen.1, fun σ hσ => ?_⟩
  have h1 := Sec7.IsGeneratingTrace.mem_Hbar hgen hpath.2.2.2.1 hpath.1 hσ
  change 0 ≤ (η ω σ - (x:ℂ)).im at h1
  simpa using h1

structure FlowCurve (X : Curve) (η : ℝ≥0 → ℂ) (ζ : ℝ≥0∞) (φ : ℝ≥0 → ℝ) : Prop where
  simple : X.Simple
  mem : ∀ σ, φ σ ∈ unitInterval
  cont : Continuous φ
  strict : StrictMonoOn φ {σ | (σ:ℝ≥0∞) ≤ ζ}
  run : ∀ σ : ℝ≥0, (σ:ℝ≥0∞) ≤ ζ → X.run (φ σ) = pt (η σ)
  pre : ∀ w, pt w ∈ X.trace → ∃ σ : ℝ≥0, (σ:ℝ≥0∞) ≤ ζ ∧ η σ = w
  last : ∀ σ : ℝ≥0, (σ:ℝ≥0∞) = ζ → X.run 1 = pt (η σ)
  top : ζ = ⊤ → X.run 1 = pole
  half : ∀ t ∈ unitInterval, X.run t ∈ closure IGBlueprint.half

theorem flowCurve {η : ℝ≥0 → ℂ} {ζ : ℝ≥0∞} (hr : IGBlueprint.Lib.N5_2.Regular η ζ)
    (hinj : InjOn η {t | (t:ℝ≥0∞) ≤ ζ}) (him : ∀ σ : ℝ≥0, (σ:ℝ≥0∞) ≤ ζ → 0 ≤ (η σ).im) (hpos : 0 < ζ) :
    ∃ φ, FlowCurve (IGBlueprint.completedTrace η ζ) η ζ φ := by
  set F := IGBlueprint.Lib.N5_2.ctFun η ζ with hFd
  have hF : ContinuousOn F unitInterval := IGBlueprint.Lib.N5_2.continuousOn_ctFun hr
  have hL : 0 < Curve.clock (IGBlueprint.Lib.N5_2.rawOf F) 1 := IGBlueprint.Lib.N5_2.ct_capacity_positive hr hinj hpos
  have hX : IGBlueprint.completedTrace η ζ = Curve.ofFun F := rfl
  have hsimp : (Curve.ofFun F).Simple := IGBlueprint.Lib.N5_2.ct_simple hr hinj hL
  set φ : ℝ≥0 → ℝ := fun σ => (IGBlueprint.Lib.N4_3Rep.Phi (IGBlueprint.Lib.N5_2.rawOf F)
    (projIcc 0 1 zero_le_one (IGBlueprint.Lib.N1_2.psi σ)) : ℝ) with hφ
  have hmem : ∀ σ, φ σ ∈ unitInterval := fun σ => Subtype.coe_prop _
  have hpsi : ∀ σ : ℝ≥0, projIcc (0:ℝ) 1 zero_le_one (IGBlueprint.Lib.N1_2.psi σ) =
      ⟨IGBlueprint.Lib.N1_2.psi σ, IGBlueprint.Lib.N1_2.psi_mem σ.2⟩ := fun σ => projIcc_of_mem _ _
  have hrun : ∀ σ : ℝ≥0, (σ:ℝ≥0∞) ≤ ζ → (Curve.ofFun F).run (φ σ) = pt (η σ) := by
    intro σ hσ
    have h := IGBlueprint.Lib.N5_2.run_Phi hF hL ⟨IGBlueprint.Lib.N1_2.psi σ, IGBlueprint.Lib.N1_2.psi_mem σ.2⟩
    simp only [hφ, hpsi]
    rw [h]
    exact IGBlueprint.Lib.N5_2.ctFun_psi_le η hσ
  have hone : (Curve.ofFun F).run 1 = F 1 := by
    have h := IGBlueprint.Lib.N5_2.run_Phi hF hL 1
    rwa [IGBlueprint.Lib.N4_3Rep.Phi_one _ hL] at h
  have htr : (Curve.ofFun F).trace = F '' unitInterval := IGBlueprint.Lib.N4_1.trace_ofFun_closed hF
  refine ⟨φ, hsimp, hmem, ?_, ?_, hrun, ?_, ?_, ?_, ?_⟩
  · have hc : Continuous fun σ : ℝ≥0 => IGBlueprint.Lib.N1_2.psi σ := by
      unfold IGBlueprint.Lib.N1_2.psi
      exact NNReal.continuous_coe.div (continuous_const.add NNReal.continuous_coe)
        fun σ => (by have := σ.2; positivity)
    exact continuous_subtype_val.comp ((IGBlueprint.Lib.N4_3Rep.Phi_continuous _).comp (continuous_projIcc.comp hc))
  · intro σ hσ σ' hσ' hlt
    have hle : φ σ ≤ φ σ' := by
      refine IGBlueprint.Lib.N4_3Rep.Phi_mono _ (monotone_projIcc zero_le_one ?_)
      exact (IGBlueprint.Lib.N1_2.psi_lt σ.2 (NNReal.coe_lt_coe.2 hlt)).le
    refine lt_of_le_of_ne hle fun e => hlt.ne (hinj hσ hσ' ?_)
    have h1 := hrun σ hσ
    rw [e, hrun σ' hσ'] at h1
    exact (OnePoint.coe_injective h1).symm
  · intro w hw
    rw [hX, htr] at hw
    obtain ⟨t, -, ht⟩ := hw
    rw [hFd] at ht
    unfold IGBlueprint.Lib.N5_2.ctFun at ht
    split_ifs at ht with h1 h2
    · exact ⟨_, (ENNReal.coe_toNNReal_le_self).trans (min_le_left _ _), OnePoint.coe_injective ht⟩
    · exact absurd ht.symm (OnePoint.coe_ne_infty w)
    · exact ⟨_, ENNReal.coe_toNNReal_le_self, OnePoint.coe_injective ht⟩
  · intro σ hσ
    have hne : ζ ≠ ⊤ := hσ ▸ ENNReal.coe_ne_top
    rw [hX, hone, hFd]
    unfold IGBlueprint.Lib.N5_2.ctFun
    rw [if_neg (lt_irrefl _), if_neg hne, ← hσ, ENNReal.toNNReal_coe]
  · intro h
    rw [hX, hone, hFd]
    unfold IGBlueprint.Lib.N5_2.ctFun
    rw [if_neg (lt_irrefl _), if_pos h]
  · intro t ht
    have h1 : (Curve.ofFun F).run t ∈ F '' unitInterval := htr ▸ ⟨t, ht, rfl⟩
    obtain ⟨u, -, hu⟩ := h1
    rw [hX, ← hu, hFd]
    unfold IGBlueprint.Lib.N5_2.ctFun
    split_ifs with h1 h2
    · exact IGBlueprint.Lib.N4_5.pt_mem_closure_half (him _ ((ENNReal.coe_toNNReal_le_self).trans (min_le_left _ _)))
    · exact IGBlueprint.Lib.N4_5.pole_mem_closure_half
    · exact IGBlueprint.Lib.N4_5.pt_mem_closure_half (him _ ENNReal.coe_toNNReal_le_self)

/-! ### After a meeting point the line of the smaller disc follows the other -/

def Follows2 (E0 E : Curve) (S : Set Sph) : Prop :=
  E0.Simple → E.Simple → E.run 1 ∉ S → ∀ s0 ∈ unitInterval, ∀ u0 ∈ unitInterval, E0.run s0 = E.run u0 →
    ∀ s1 ∈ Icc s0 1, (∀ s ∈ Icc s0 s1, E0.run s ∈ S) → ∃ g : ℝ → ℝ, StrictMonoOn g (Icc s0 s1) ∧
      MapsTo g (Icc s0 s1) unitInterval ∧ g s0 = u0 ∧ ∀ s ∈ Icc s0 s1, E.run (g s) = E0.run s

theorem pos_of_part_simple {X : Curve} {T : ℝ} (hT : T ∈ unitInterval) (h : (X.part 0 T).Simple) : 0 < T := by
  refine lt_of_le_of_ne hT.1 fun e => ?_
  subst e
  have h01 : (X.part 0 0).run 0 = (X.part 0 0).run 1 := by
    rw [IGBlueprint.Lib.N17_1Fin.part_run X hT ⟨le_rfl, zero_le_one⟩,
      IGBlueprint.Lib.N17_1Fin.part_run X hT ⟨zero_le_one, le_rfl⟩, zero_mul, zero_mul]
  exact zero_ne_one (h ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ h01)

theorem merge_curves {X0 X : Curve} {η0 η : ℝ≥0 → ℂ} {ζ0 ζ : ℝ≥0∞} {φ0 φ : ℝ≥0 → ℝ}
    (h0 : FlowCurve X0 η0 ζ0 φ0) (h : FlowCurve X η ζ φ)
    (hag : ∀ s t : ℝ≥0, (s:ℝ≥0∞) ≤ ζ0 → (t:ℝ≥0∞) ≤ ζ → η0 s = η t → InteractingSLE.AgreeAsCurvesAfter η0 ζ0 s η ζ t)
    {T0 T : ℝ} (hT0 : T0 ∈ unitInterval) (hT : T ∈ unitInterval) {S : Set Sph} (hS : ∀ z ∈ S, z ≠ pole) :
    Follows2 (X0.part 0 T0) (X.part 0 T) S := by
  intro hE0 hE hex s0 hs0 u0 hu0 hm s1 hs1 hin
  have hT0p := pos_of_part_simple hT0 hE0
  have hTp := pos_of_part_simple hT hE
  have r0 : ∀ s ∈ unitInterval, (X0.part 0 T0).run s = X0.run (T0*s) := fun s hs =>
    IGBlueprint.Lib.N17_1Fin.part_run X0 hT0 hs
  have r1 : ∀ s ∈ unitInterval, (X.part 0 T).run s = X.run (T*s) := fun s hs =>
    IGBlueprint.Lib.N17_1Fin.part_run X hT hs
  have m0 : ∀ s ∈ unitInterval, T0*s ∈ unitInterval := fun s hs =>
    ⟨mul_nonneg hT0.1 hs.1, mul_le_one₀ hT0.2 hs.1 hs.2⟩
  have m1 : ∀ s ∈ unitInterval, T*s ∈ unitInterval := fun s hs =>
    ⟨mul_nonneg hT.1 hs.1, mul_le_one₀ hT.2 hs.1 hs.2⟩
  have hI1 : ∀ s ∈ Icc s0 s1, s ∈ unitInterval := fun s hs => ⟨hs0.1.trans hs.1, hs.2.trans hs1.2⟩
  have hex' : X.run T ∉ S := by
    rw [r1 1 ⟨zero_le_one, le_rfl⟩, mul_one] at hex
    exact hex
  -- flow times of the first line
  have hflow : ∀ s ∈ Icc s0 s1, ∃ σ : ℝ≥0, (σ:ℝ≥0∞) ≤ ζ0 ∧ pt (η0 σ) = (X0.part 0 T0).run s ∧ φ0 σ = T0*s := by
    intro s hs
    obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 (hS _ (hin s hs))
    have hmem : pt w ∈ X0.trace := by
      refine ⟨T0*s, m0 s (hI1 s hs), ?_⟩
      rw [← r0 s (hI1 s hs)]
      exact hw.symm
    obtain ⟨σ, hσ, hσw⟩ := h0.pre w hmem
    refine ⟨σ, hσ, (congrArg pt hσw).trans hw, h0.simple (h0.mem σ) (m0 s (hI1 s hs)) ?_⟩
    rw [h0.run σ hσ, ← r0 s (hI1 s hs), hσw]
    exact hw
  choose! σf hσf hσv hσφ using hflow
  have hs00 : s0 ∈ Icc s0 s1 := left_mem_Icc.2 hs1.1
  have hs11 : s1 ∈ Icc s0 s1 := right_mem_Icc.2 hs1.1
  have hσm : StrictMonoOn σf (Icc s0 s1) := by
    intro s hs s' hs' hlt
    refine (h0.strict.lt_iff_lt (hσf s hs) (hσf s' hs')).1 ?_
    rw [hσφ s hs, hσφ s' hs']
    exact mul_lt_mul_of_pos_left hlt hT0p
  set σ0 := σf s0 with hσ0d
  set σ1 := σf s1 with hσ1d
  have hσ1z : (σ1:ℝ≥0∞) ≤ ζ0 := hσf s1 hs11
  -- between the two times the first line is in `S`
  have hval : ∀ σ ∈ Icc σ0 σ1, pt (η0 σ) ∈ S := by
    intro σ hσ
    have hz : (σ:ℝ≥0∞) ≤ ζ0 := le_trans (by exact_mod_cast hσ.2) hσ1z
    have hlo : T0*s0 ≤ φ0 σ := by
      rw [← hσφ s0 hs00]
      exact h0.strict.monotoneOn (hσf s0 hs00) hz hσ.1
    have hhi : φ0 σ ≤ T0*s1 := by
      rw [← hσφ s1 hs11]
      exact h0.strict.monotoneOn hz hσ1z hσ.2
    set v := φ0 σ / T0 with hv
    have hTv : T0*v = φ0 σ := by rw [hv]; field_simp
    have hvI : v ∈ Icc s0 s1 := by
      constructor
      · rw [hv, le_div_iff₀ hT0p, mul_comm]; exact hlo
      · rw [hv, div_le_iff₀ hT0p, mul_comm s1]; exact hhi
    have h2 := hin v hvI
    rw [r0 v (hI1 v hvI), hTv, h0.run σ hz] at h2
    exact h2
  -- the meeting point on the second line
  obtain ⟨w0, hw0⟩ := OnePoint.ne_infty_iff_exists.1 (hS _ (hin s0 hs00))
  have hu : X.run (T*u0) = pt w0 := by
    rw [← r1 u0 hu0, ← hm]
    exact hw0.symm
  obtain ⟨τ0, hτ0, hτw⟩ := h.pre w0 ⟨T*u0, m1 u0 hu0, hu⟩
  have hτφ : φ τ0 = T*u0 := by
    refine h.simple (h.mem τ0) (m1 u0 hu0) ?_
    rw [h.run τ0 hτ0, hτw, hu]
  have hη0 : η0 σ0 = w0 := OnePoint.coe_injective ((hσv s0 hs00).trans hw0.symm)
  obtain ⟨a, c, ha1, ha2, hc1, hc2, hend, e, he⟩ :=
    hag σ0 τ0 (hσf s0 hs00) hτ0 (hη0.trans hτw.symm)
  set x0 : {s : ℝ≥0 // σ0 ≤ s ∧ (s:ℝ≥0∞) ≤ a} := ⟨σ0, le_rfl, ha1⟩ with hx0
  have he0 : (e x0 : ℝ≥0) = τ0 := by
    set y0 : {t : ℝ≥0 // τ0 ≤ t ∧ (t:ℝ≥0∞) ≤ c} := ⟨τ0, le_rfl, hc1⟩ with hy0
    have h1 : x0 ≤ e.symm y0 := (e.symm y0).2.1
    have h2 : e x0 ≤ y0 := by
      have := e.monotone h1
      rwa [e.apply_symm_apply] at this
    exact le_antisymm h2 (e x0).2.1
  -- a stretch of the second line inside `S` is before its exit
  have hbefore : ∀ t : ℝ≥0, τ0 ≤ t → (t:ℝ≥0∞) ≤ ζ → (∀ t' ∈ Icc τ0 t, pt (η t') ∈ S) → φ t ≤ T := by
    intro t ht htz hinS
    by_contra hlt
    have h1 : φ τ0 ≤ T := by
      rw [hτφ]
      exact mul_le_of_le_one_right hT.1 hu0.2
    obtain ⟨t', ht', e'⟩ := intermediate_value_Icc ht h.cont.continuousOn ⟨h1, (not_le.1 hlt).le⟩
    have htz' : (t':ℝ≥0∞) ≤ ζ := le_trans (by exact_mod_cast ht'.2) htz
    apply hex'
    rw [← e', h.run t' htz']
    exact hinS t' ht'
  -- values along the order isomorphism
  have hback : ∀ (x : {s : ℝ≥0 // σ0 ≤ s ∧ (s:ℝ≥0∞) ≤ a}), (x:ℝ≥0) ≤ σ1 →
      ∀ t' ∈ Icc τ0 (e x : ℝ≥0), pt (η t') ∈ S := by
    intro x hx t' ht'
    set y : {t : ℝ≥0 // τ0 ≤ t ∧ (t:ℝ≥0∞) ≤ c} :=
      ⟨t', ht'.1, le_trans (by exact_mod_cast ht'.2) (e x).2.2⟩ with hy
    have h1 : e.symm y ≤ x := by
      have h2 : y ≤ e x := ht'.2
      have := e.symm.monotone h2
      rwa [e.symm_apply_apply] at this
    have h3 := he (e.symm y)
    rw [e.apply_symm_apply] at h3
    change pt (η (y:ℝ≥0)) ∈ S
    rw [h3]
    exact hval _ ⟨(e.symm y).2.1, le_trans h1 hx⟩
  have ha : (σ1:ℝ≥0∞) ≤ a := by
    by_contra hlt
    rw [not_le] at hlt
    have hat : a ≠ ⊤ := ne_top_of_lt hlt
    have hcz : c = ζ := hend.resolve_left (hlt.trans_le hσ1z).ne
    set a' := a.toNNReal with ha'
    have haa : (a':ℝ≥0∞) = a := ENNReal.coe_toNNReal hat
    have h0a : σ0 ≤ a' := ENNReal.coe_le_coe.1 (ha1.trans haa.ge)
    have ha1' : a' ≤ σ1 := ENNReal.coe_le_coe.1 (haa.le.trans hlt.le)
    set xa : {s : ℝ≥0 // σ0 ≤ s ∧ (s:ℝ≥0∞) ≤ a} := ⟨a', h0a, haa.le⟩ with hxa
    set t1 : ℝ≥0 := (e xa : ℝ≥0) with ht1
    have hmax : ∀ t : ℝ≥0, τ0 ≤ t → (t:ℝ≥0∞) ≤ c → t ≤ t1 := by
      intro t ht htc
      set y : {t : ℝ≥0 // τ0 ≤ t ∧ (t:ℝ≥0∞) ≤ c} := ⟨t, ht, htc⟩ with hy
      have h1 : e.symm y ≤ xa :=
        show ((e.symm y : ℝ≥0)) ≤ a' from ENNReal.coe_le_coe.1 ((e.symm y).2.2.trans haa.ge)
      have h3 := e.monotone h1
      rw [e.apply_symm_apply] at h3
      exact h3
    have hζt : ζ ≠ ⊤ := by
      intro htop
      have h1 : t1 + 1 ≤ t1 := hmax (t1+1) (le_trans (e xa).2.1 (le_add_right le_rfl))
        (by rw [hcz, htop]; exact le_top)
      exact absurd h1 (not_le.2 (lt_add_of_pos_right _ one_pos))
    have htz : (t1:ℝ≥0∞) = ζ := by
      refine le_antisymm (hcz ▸ (e xa).2.2) ?_
      have h1 : ζ.toNNReal ≤ t1 := by
        exact hmax _ (ENNReal.coe_le_coe.1 (hτ0.trans (ENNReal.coe_toNNReal hζt).ge))
          (by rw [hcz, ENNReal.coe_toNNReal hζt])
      calc ζ = (ζ.toNNReal : ℝ≥0∞) := (ENNReal.coe_toNNReal hζt).symm
        _ ≤ t1 := by exact_mod_cast h1
    have hinS := hback xa ha1'
    have h1 := hbefore t1 (e xa).2.1 htz.le hinS
    have h2 : φ t1 = 1 := by
      refine h.simple (h.mem t1) ⟨zero_le_one, le_rfl⟩ ?_
      rw [h.run t1 htz.le, h.last t1 htz]
    have h3 : T = 1 := le_antisymm hT.2 (h2 ▸ h1)
    apply hex'
    rw [h3, h.last t1 htz]
    exact hinS t1 ⟨(e xa).2.1, le_rfl⟩
  -- the clock
  set G : ℝ≥0 → ℝ≥0 := fun σ => if hσ : σ0 ≤ σ ∧ (σ:ℝ≥0∞) ≤ a then (e ⟨σ, hσ⟩ : ℝ≥0) else 0 with hG
  have hσr : ∀ s ∈ Icc s0 s1, σ0 ≤ σf s ∧ σf s ≤ σ1 ∧ ((σf s : ℝ≥0) : ℝ≥0∞) ≤ a := by
    intro s hs
    have h1 := hσm.monotoneOn hs00 hs hs.1
    have h2 := hσm.monotoneOn hs hs11 hs.2
    exact ⟨h1, h2, le_trans (by exact_mod_cast h2) ha⟩
  have hGe : ∀ s (hs : s ∈ Icc s0 s1), G (σf s) = (e ⟨σf s, (hσr s hs).1, (hσr s hs).2.2⟩ : ℝ≥0) := by
    intro s hs
    simp only [hG]
    rw [dif_pos ⟨(hσr s hs).1, (hσr s hs).2.2⟩]
  have hGz : ∀ s ∈ Icc s0 s1, ((G (σf s) : ℝ≥0) : ℝ≥0∞) ≤ ζ := by
    intro s hs
    rw [hGe s hs]
    exact (e _).2.2.trans hc2
  have hGT : ∀ s ∈ Icc s0 s1, φ (G (σf s)) ≤ T := by
    intro s hs
    refine hbefore _ (by rw [hGe s hs]; exact (e _).2.1) (hGz s hs) ?_
    rw [hGe s hs]
    exact hback ⟨σf s, _⟩ (hσr s hs).2.1
  have hGm : StrictMonoOn (fun s => G (σf s)) (Icc s0 s1) := by
    intro s hs s' hs' hlt
    change G (σf s) < G (σf s')
    rw [hGe s hs, hGe s' hs']
    have h1 : (⟨σf s, (hσr s hs).1, (hσr s hs).2.2⟩ : {s : ℝ≥0 // σ0 ≤ s ∧ (s:ℝ≥0∞) ≤ a}) <
        ⟨σf s', (hσr s' hs').1, (hσr s' hs').2.2⟩ := hσm hs hs' hlt
    exact e.strictMono h1
  set g : ℝ → ℝ := fun s => φ (G (σf s)) / T with hg
  have hTg : ∀ s, T * g s = φ (G (σf s)) := fun s => by rw [hg]; field_simp
  have hgI : MapsTo g (Icc s0 s1) unitInterval := by
    intro s hs
    exact ⟨div_nonneg (h.mem _).1 hT.1, (div_le_one hTp).2 (hGT s hs)⟩
  refine ⟨g, ?_, hgI, ?_, ?_⟩
  · intro s hs s' hs' hlt
    exact div_lt_div_of_pos_right (h.strict (hGz s hs) (hGz s' hs') (hGm hs hs' hlt)) hTp
  · have h1 : G (σf s0) = τ0 := by
      rw [hGe s0 hs00]
      exact he0
    simp only [hg, h1, hτφ]
    field_simp
  · intro s hs
    rw [r1 (g s) (hgI hs), hTg, h.run _ (hGz s hs), hGe s hs, he]
    exact hσv s hs

/-! ### From a half disc to the field of the cut -/

theorem halfDisc_nest {d δ m R : ℝ} (h : |d - m| + δ ≤ R) : AnnularCut.halfDisc d δ ≤ AnnularCut.halfDisc m R := by
  intro z hz
  rw [halfDisc_eq] at hz ⊢
  refine ⟨?_, hz.2⟩
  have h1 := hz.1
  rw [Metric.mem_ball, dist_eq_norm, Complex.ofReal_neg, sub_neg_eq_add] at h1 ⊢
  have h3 : ‖z + (m : ℂ)‖ ≤ ‖z + (d : ℂ)‖ + |d - m| := by
    have h4 := norm_sub_le (z + (d : ℂ)) ((d : ℂ) - m)
    rwa [show z + (d : ℂ) - ((d : ℂ) - m) = z + m by ring, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs] at h4
  linarith

theorem restrict_nest {d δ m R : ℝ} (hle : AnnularCut.halfDisc d δ ≤ AnnularCut.halfDisc m R) (g : Fld hWin) :
    restrictField (AnnularCut.halfDisc d δ) (restrictField (AnnularCut.halfDisc m R) g) = restrictField (AnnularCut.halfDisc d δ) g := by
  have hR' : AnnularCut.halfDisc m R ≤ hWin := fun z hz => by
    rw [halfDisc_eq] at hz
    exact hz.2
  refine DFunLike.ext _ _ fun φ => ?_
  rw [IGBlueprint.Lib.N2_3R.restrictField_apply hle, IGBlueprint.Lib.N2_3R.restrictField_apply hR',
    IGBlueprint.Lib.N2_3R.restrictField_apply (hle.trans hR')]
  have e : (asTest (AnnularCut.halfDisc m R) φ : ℂ → ℝ) = φ := funext (IGBlueprint.Lib.N4_7.asTest_apply hle φ)
  rw [e]

theorem edge_restrict (p : PairParameters) (I : AnnularCut) (hI : I.EdgeFacts p) {d δ m R : ℝ}
    (hR : R < min π I.modulus) (hle : AnnularCut.halfDisc d δ ≤ AnnularCut.halfDisc m R) (h : Fld I.window) :
    restrictField (AnnularCut.halfDisc d δ) (I.edgeField p h m R) = I.edgeField p h d δ := by
  obtain ⟨-, hfd, hfi, hfU, ha⟩ := edge_chart p I hI (m := m) (ρ := R) hR.le
  rw [← halfDisc_eq] at hfd hfi hfU ha
  refine IGBlueprint.Lib.N21_2.restrictField_pullAdd hle hfd hfi hfU ?_ h
  refine (ContinuousOn.neg fun z hz => (ha z hz).1.continuousAt.continuousWithinAt).congr fun z _ => ?_
  exact (neg_neg _).symm

theorem edge_transfer (p : PairParameters) (I : AnnularCut) (hI : I.EdgeFacts p) (c : ℝ) {ε : ℝ} (hε : 0 < ε)
    (h2 : 2*ε < min π I.modulus) (Q : Fld (AnnularCut.halfDisc c ε) → Prop)
    (hQ : ∀ᵐ g ∂(I.edgeSteps p c ε).law, Q (restrictField (AnnularCut.halfDisc c ε) g)) :
    ∀ᵐ h ∂I.gaussian p, Q (I.edgeField p h c ε) := by
  have hb := edgeSteps_spec p I c hε
  refine edge_ae p I hI (m := c) (R := ε) (ρ := 2*ε) hε (by linarith) h2.le _ hb.1
    (G := ((I.edgeSteps p c ε).changes : Set ℝ)) (Finset.finite_toSet _) (fun t ht htG => ?_) (Q := Q) hQ
  have h3 := abs_lt.1 ht
  rw [hb.2 t htG, min_eq_right (by linarith [h3.1]), max_eq_right (by linarith [h3.2])]

theorem steps_field {b : Steps} (hb : b.valid) :
    IsProbabilityMeasure b.law ∧ InteractingSLE.IsGFFWithBoundaryData b.law id b.value b.changes := by
  have hm := IGBlueprint.Lib.N42_1WordField.steps_mean_spec hb
  have hB := IGBlueprint.Lib.N42_1WordField.gffLaw_boundary b.changes.finite_toSet hm
  have hmi : LocallyIntegrableOn b.mean (points hWin) :=
    ContinuousOn.locallyIntegrableOn
      (fun z hz => (hm.1 z hz).1.continuousAt.continuousWithinAt) QuantumZipper.isOpen_H.measurableSet
  have : IsProbabilityMeasure b.law :=
    IGBlueprint.Lib.N25_2.isProbabilityMeasure_gffLaw
      (LQGMetric.zbAdmissible_of_subset_H (U := hWin) subset_rfl) hmi
  exact ⟨this, hB⟩

/-! ### The three statements on almost every field -/

/-- When the word is legal the line reaches the boundary of its half disc. -/
theorem exit_ae (p : PairParameters) (hp : p.good) (I : AnnularCut) (hI : I.EdgeFacts p) (s : Bool)
    (w : I.EdgeWords p s) (c ε x : ℚ) (hok : I.refOk p s (.inr (c,ε,(x:ℝ))))
    (hleg : ((I.edgeSteps p c ε).word p.q (-(x:ℝ)) (pathAngle p s)).legal) :
    ∀ᵐ h ∂I.gaussian p, (I.rawLine p s c ε x h).run 1 ∉ halfD c ε ∧
      ∀ t ∈ unitInterval, (I.rawLine p s c ε x h).run t ∈ closure half := by
  have hk : flowing p.q := ⟨hp.1.1, hp.1.2⟩
  obtain ⟨hε, h2, -, -, -⟩ := id hok
  have hε' : (0 : ℝ) < ε := by exact_mod_cast hε
  have hF := Classical.epsilon_spec (w.member c ε x hok)
  set F := Classical.epsilon (I.EdgeVersion p s c ε x) with hFd
  have hb := (edgeSteps_spec p I c hε').1
  set b := I.edgeSteps p c ε with hbd
  have hpf := steps_field hb
  have := hpf.1
  obtain ⟨η, ζ, hfl, hline⟩ := IGBlueprint.Lib.N27_3.ae_line_flow hk hb (-(x:ℝ)) (pathAngle p s)
  refine edge_transfer p I hI c hε' h2
    (fun y => (F y).run 1 ∉ halfD c ε ∧ ∀ t ∈ unitInterval, (F y).run t ∈ closure half) ?_
  filter_upwards [hF.2, hline, IGBlueprint.Lib.N5_2.ae_life_top hk.1 hleg hfl, flow_facts hk b hfl]
    with g h1 h2 h3 h4
  obtain ⟨φ, hX⟩ := flowCurve h4.1 h4.2.1 h4.2.2.2 (h3 ▸ ENNReal.zero_lt_top)
  set X := IGBlueprint.completedTrace (η g) (ζ g) with hXd
  have hFX : F (restrictField (AnnularCut.halfDisc c ε) g) = X.through (halfD c ε)ᶜ := by
    rw [← h2]
    exact h1
  rw [hFX]
  set T := X.firstTime (halfD c ε)ᶜ with hTd
  have hT : T ∈ unitInterval := IGBlueprint.Lib.N15_3G1Cut.firstTime_mem X _
  have hrun : ∀ t ∈ unitInterval, (X.through (halfD c ε)ᶜ).run t = X.run (T*t) := fun t ht =>
    IGBlueprint.Lib.N17_1Fin.part_run X hT ht
  refine ⟨?_, fun t ht => ?_⟩
  swap
  · rw [hrun t ht]
    exact hX.half _ ⟨mul_nonneg hT.1 ht.1, mul_le_one₀ hT.2 ht.1 ht.2⟩
  rw [hrun 1 ⟨zero_le_one, le_rfl⟩, mul_one]
  have h1S : X.run 1 ∈ (halfD c ε)ᶜ := by
    rw [hX.top h3]
    rintro ⟨z, -, hz⟩
    exact OnePoint.coe_ne_infty z hz
  set B : Set Sph := pt '' Metric.ball (-((c:ℝ):ℂ)) ε with hB
  have hBo : IsOpen B := OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball
  have hSB : ∀ t ∈ unitInterval, X.run t ∈ (halfD c ε)ᶜ ↔ X.run t ∉ B := by
    intro t ht
    refine not_congr ⟨?_, ?_⟩
    · rintro ⟨z, hz, e⟩
      refine ⟨z, ?_, e⟩
      rw [Metric.mem_ball, dist_eq_norm, sub_neg_eq_add]
      exact hz.2
    · rintro ⟨z, hz, e⟩
      refine ⟨z, ⟨im_of_pt_mem (e ▸ hX.half t ht), ?_⟩, e⟩
      rw [Metric.mem_ball, dist_eq_norm, sub_neg_eq_add] at hz
      exact hz
  have hset : insert 1 {t ∈ unitInterval | X.run t ∈ (halfD c ε)ᶜ} = unitInterval ∩ X.run ⁻¹' Bᶜ := by
    ext t
    constructor
    · rintro (rfl | ⟨ht, h⟩)
      · exact ⟨⟨zero_le_one, le_rfl⟩, (hSB 1 ⟨zero_le_one, le_rfl⟩).1 h1S⟩
      · exact ⟨ht, (hSB t ht).1 h⟩
    · rintro ⟨ht, h⟩
      exact Or.inr ⟨ht, (hSB t ht).2 h⟩
  have hcl : IsClosed (unitInterval ∩ X.run ⁻¹' Bᶜ) :=
    isClosed_Icc.inter (hBo.isClosed_compl.preimage (IGBlueprint.Lib.N17_2Window.continuous_run X))
  have hTm : T ∈ unitInterval ∩ X.run ⁻¹' Bᶜ := by
    have h5 : T = sInf (unitInterval ∩ X.run ⁻¹' Bᶜ) := by
      rw [← hset]
      rfl
    rw [h5]
    exact hcl.csInf_mem ⟨1, ⟨zero_le_one, le_rfl⟩, (hSB 1 ⟨zero_le_one, le_rfl⟩).1 h1S⟩
      ⟨0, fun t ht => ht.1.1⟩
  exact (hSB T hT).2 hTm.2

/-- The line of the smaller disc follows the line of the larger one after they meet. -/
theorem merge_ae (p : PairParameters) (hp : p.good) (I : AnnularCut) (hI : I.EdgeFacts p) (s : Bool)
    (w : I.EdgeWords p s) (c0 ε0 x0 c ε x : ℚ) (hok0 : I.refOk p s (.inr (c0,ε0,(x0:ℝ))))
    (hok : I.refOk p s (.inr (c,ε,(x:ℝ)))) (hnest : |(c:ℝ) - c0| + 2*ε ≤ 2*ε0) (hnest1 : |(c:ℝ) - c0| + ε ≤ ε0) :
    ∀ᵐ h ∂I.gaussian p,
      Follows2 (I.rawLine p s c0 ε0 x0 h) (I.rawLine p s c ε x h) (halfD c ε) ∧
      ((I.rawLine p s c0 ε0 x0 h).Simple → ∀ v ∈ Ico (0:ℝ) 1, (I.rawLine p s c0 ε0 x0 h).run v ∈ halfD c0 ε0) := by
  have hk : flowing p.q := ⟨hp.1.1, hp.1.2⟩
  obtain ⟨hε0, h20, -, -, -⟩ := id hok0
  obtain ⟨hε, h2, hxc, -, hready⟩ := id hok
  have hε0' : (0 : ℝ) < ε0 := by exact_mod_cast hε0
  have hε' : (0 : ℝ) < ε := by exact_mod_cast hε
  have hF0 := Classical.epsilon_spec (w.member c0 ε0 x0 hok0)
  have hF := Classical.epsilon_spec (w.member c ε x hok)
  set F0 := Classical.epsilon (I.EdgeVersion p s c0 ε0 x0) with hF0d
  set F := Classical.epsilon (I.EdgeVersion p s c ε x) with hFd
  have hb0 := edgeSteps_spec p I c0 hε0'
  have hb1 := edgeSteps_spec p I c hε'
  have hπ : 2*(ε:ℝ) < π := h2.trans_le (min_le_left _ _)
  have hag : ∀ t ∈ Icc (-(c : ℝ) - 2*ε) (-(c : ℝ) + 2*ε), t ∉ (I.edgeSteps p c ε).changes →
      t ∉ (I.edgeSteps p c0 ε0).changes → (I.edgeSteps p c ε).value t = (I.edgeSteps p c0 ε0).value t := by
    intro t ht ht1 ht2
    have h3 := abs_le.1 (show |(c : ℝ) - c0| ≤ 2*ε0 - 2*ε by linarith)
    rw [hb1.2 t ht1, hb0.2 t ht2,
      min_eq_right (show -t ≤ (c:ℝ)+2*ε by linarith [ht.1]),
      max_eq_right (show (c:ℝ)-2*ε ≤ -t by linarith [ht.2]),
      min_eq_right (show -t ≤ (c0:ℝ)+2*ε0 by linarith [ht.1, h3.2]),
      max_eq_right (show (c0:ℝ)-2*ε0 ≤ -t by linarith [ht.2, h3.1])]
  have hxc' : |-(x:ℝ) + c| < ε := by
    rw [show -(x:ℝ) + c = -((x:ℝ) - c) by ring, abs_neg]
    exact hxc
  have hv := w.trans _ _ hb1.1 hb0.1 c ε (-(x:ℝ)) (pathAngle p s) hε' hπ hready hxc' hag F hF.1 hF.2
  set b := I.edgeSteps p c0 ε0 with hbd
  have hpf := steps_field hb0.1
  have := hpf.1
  obtain ⟨η0, ζ0, hfl0, hline0⟩ := IGBlueprint.Lib.N27_3.ae_line_flow hk hb0.1 (-(x0:ℝ)) (pathAngle p s)
  obtain ⟨η, ζ, hfl, hline⟩ := IGBlueprint.Lib.N27_3.ae_line_flow hk hb0.1 (-(x:ℝ)) (pathAngle p s)
  have hle : AnnularCut.halfDisc (c:ℝ) ε ≤ AnnularCut.halfDisc (c0:ℝ) ε0 := halfDisc_nest hnest1
  have hQ := edge_transfer p I hI c0 hε0' h20
    (fun y => Follows2 (F0 y) (F (restrictField (AnnularCut.halfDisc c ε) y)) (halfD c ε) ∧
      ((F0 y).Simple → ∀ v ∈ Ico (0:ℝ) 1, (F0 y).run v ∈ halfD c0 ε0)) ?_
  swap
  · filter_upwards [hF0.2, hv, hline0, hline, flow_facts hk b hfl0, flow_facts hk b hfl,
      IGBlueprint.Lib.N5_2.ae_agree hk hb0.1 hpf.2 hfl0 hfl] with g h1 h2 h3 h4 h5 h6 h7
    rw [restrict_nest hle]
    set X0 := IGBlueprint.completedTrace (η0 g) (ζ0 g) with hX0d
    set X := IGBlueprint.completedTrace (η g) (ζ g) with hXd
    have e0 : F0 (restrictField (AnnularCut.halfDisc c0 ε0) g) = X0.through (halfD c0 ε0)ᶜ := by
      rw [← h3]
      exact h1
    have e1 : F (restrictField (AnnularCut.halfDisc c ε) g) = X.through (halfD c ε)ᶜ := by
      rw [← h4]
      exact h2
    rw [e0, e1]
    have hT0 := IGBlueprint.Lib.N15_3G1Cut.firstTime_mem X0 (halfD c0 ε0)ᶜ
    have hT := IGBlueprint.Lib.N15_3G1Cut.firstTime_mem X (halfD c ε)ᶜ
    refine ⟨?_, fun hsimp v hv => ?_⟩
    · intro hE0 hE
      have hpos : ∀ (η1 : ℝ≥0 → ℂ) (ζ1 : ℝ≥0∞) (T : ℝ), T ∈ unitInterval →
          ((IGBlueprint.completedTrace η1 ζ1).part 0 T).Simple → 0 < ζ1 := by
        intro η1 ζ1 T hT hs
        refine pos_iff_ne_zero.2 fun hz => ?_
        have hTp := pos_of_part_simple hT hs
        have hconst : IGBlueprint.Lib.N5_2.ctFun η1 ζ1 = fun _ => pt (η1 0) := by
          funext t
          subst hz
          unfold IGBlueprint.Lib.N5_2.ctFun
          simp
        have hrun : ∀ t, (IGBlueprint.completedTrace η1 ζ1).run t = pt (η1 0) := by
          intro t
          have h8 : (Curve.ofFun (IGBlueprint.Lib.N5_2.ctFun η1 ζ1)).trace = {pt (η1 0)} := by
            rw [hconst, IGBlueprint.Lib.N4_1.trace_ofFun_closed continuousOn_const]
            exact (nonempty_of_mem (show (0:ℝ) ∈ unitInterval from ⟨le_rfl, zero_le_one⟩)).image_const _
          have h9 : (Curve.ofFun (IGBlueprint.Lib.N5_2.ctFun η1 ζ1)).run (projIcc 0 1 zero_le_one t) ∈
              (Curve.ofFun (IGBlueprint.Lib.N5_2.ctFun η1 ζ1)).trace := ⟨_, Subtype.coe_prop _, rfl⟩
          rw [h8] at h9
          have h10 : ∀ (C : Curve) (t : ℝ), C.run t = C.run (projIcc (0:ℝ) 1 zero_le_one t) := fun C t => by
            rw [IGBlueprint.Lib.N17_2Window.run_eq, IGBlueprint.Lib.N17_2Window.run_eq, projIcc_val]
          rw [IGBlueprint.Lib.N5_2.completedTrace_eq, h10]
          exact h9
        have h01 : ((IGBlueprint.completedTrace η1 ζ1).part 0 T).run 0 =
            ((IGBlueprint.completedTrace η1 ζ1).part 0 T).run 1 := by
          rw [IGBlueprint.Lib.N17_1Fin.part_run _ hT ⟨le_rfl, zero_le_one⟩,
            IGBlueprint.Lib.N17_1Fin.part_run _ hT ⟨zero_le_one, le_rfl⟩, hrun, hrun]
        exact zero_ne_one (hs ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ h01)
      obtain ⟨φ0, hc0⟩ := flowCurve h5.1 h5.2.1 h5.2.2.2 (hpos _ _ _ hT0 hE0)
      obtain ⟨φ, hc1⟩ := flowCurve h6.1 h6.2.1 h6.2.2.2 (hpos _ _ _ hT hE)
      refine merge_curves hc0 hc1 h7 hT0 hT (fun z hz => ?_) hE0 hE
      obtain ⟨u, -, rfl⟩ := hz
      exact OnePoint.coe_ne_infty u
    · have hTp := pos_of_part_simple hT0 hsimp
      have hv1 : v ∈ unitInterval := ⟨hv.1, hv.2.le⟩
      have hrun : (X0.through (halfD c0 ε0)ᶜ).run v = X0.run (X0.firstTime (halfD c0 ε0)ᶜ * v) :=
        IGBlueprint.Lib.N17_1Fin.part_run X0 hT0 hv1
      rw [hrun]
      by_contra hout
      have h8 := IGBlueprint.Lib.N15_3G1Cut.firstTime_le (c := X0) (A := (halfD c0 ε0)ᶜ)
        (t := X0.firstTime (halfD c0 ε0)ᶜ * v) ⟨mul_nonneg hT0.1 hv.1, mul_le_one₀ hT0.2 hv.1 hv.2.le⟩ hout
      exact absurd h8 (not_le.2 (mul_lt_of_lt_one_right hTp hv.2))
  have hm : (ε0 : ℝ) < min π I.modulus := by linarith
  filter_upwards [hQ] with h h1
  rw [edge_restrict p I hI hm hle] at h1
  exact h1

/-! ### The lemma -/

theorem oneCut (p : PairParameters) (hp : p.good) : OneCut p := by
  intro I hI
  have hm : I.marked := hI.1
  have hf : I.EdgeFacts p := edgeFacts_marked p I hm
  have w : ∀ s, I.EdgeWords p s := fun s => edgeWords p I hp s
  have A1 : ∀ᵐ h ∂I.gaussian p, ∀ (s : Bool) (c ε x : ℚ), I.refOk p s (.inr (c,ε,(x:ℝ))) →
      (I.rawLine p s c ε x h).Simple ∧ (I.rawLine p s c ε x h).run 0 = pt ((-(x:ℝ) : ℝ) : ℂ) ∧
      ∀ t ∈ unitInterval, (I.rawLine p s c ε x h).run t ∈ pt '' Metric.closedBall (-((c : ℝ) : ℂ)) ε := by
    refine ae_all_iff.2 fun s => ae_all_iff.2 fun c => ae_all_iff.2 fun ε => ae_all_iff.2 fun x => ?_
    by_cases hok : I.refOk p s (.inr (c,ε,(x:ℝ)))
    · filter_upwards [line_ae p I hf s (w s) c ε x hok] with h h1 _ using h1
    · exact ae_of_all _ fun h h1 => (hok h1).elim
  have A2 : ∀ᵐ h ∂I.gaussian p, ∀ (s : Bool) (c ε x : ℚ), I.refOk p s (.inr (c,ε,(x:ℝ))) →
      ((I.edgeSteps p c ε).word p.q (-(x:ℝ)) (pathAngle p s)).legal →
      (I.rawLine p s c ε x h).run 1 ∉ halfD c ε ∧
        ∀ t ∈ unitInterval, (I.rawLine p s c ε x h).run t ∈ closure half := by
    refine ae_all_iff.2 fun s => ae_all_iff.2 fun c => ae_all_iff.2 fun ε => ae_all_iff.2 fun x => ?_
    by_cases hok : I.refOk p s (.inr (c,ε,(x:ℝ)))
    · by_cases hl : ((I.edgeSteps p c ε).word p.q (-(x:ℝ)) (pathAngle p s)).legal
      · filter_upwards [exit_ae p hp I hf s (w s) c ε x hok hl] with h h1 _ _ using h1
      · exact ae_of_all _ fun h _ h1 => (hl h1).elim
    · exact ae_of_all _ fun h h1 => (hok h1).elim
  have A3 : ∀ᵐ h ∂I.gaussian p, ∀ (s : Bool) (c0 ε0 x0 c ε x : ℚ), I.refOk p s (.inr (c0,ε0,(x0:ℝ))) →
      I.refOk p s (.inr (c,ε,(x:ℝ))) → |(c:ℝ) - c0| + 2*ε ≤ 2*ε0 → |(c:ℝ) - c0| + ε ≤ ε0 →
      Follows2 (I.rawLine p s c0 ε0 x0 h) (I.rawLine p s c ε x h) (halfD c ε) ∧
      ((I.rawLine p s c0 ε0 x0 h).Simple → ∀ v ∈ Ico (0:ℝ) 1, (I.rawLine p s c0 ε0 x0 h).run v ∈ halfD c0 ε0) := by
    refine ae_all_iff.2 fun s => ae_all_iff.2 fun c0 => ae_all_iff.2 fun ε0 => ae_all_iff.2 fun x0 =>
      ae_all_iff.2 fun c => ae_all_iff.2 fun ε => ae_all_iff.2 fun x => ?_
    by_cases hok : I.refOk p s (.inr (c0,ε0,(x0:ℝ))) ∧ I.refOk p s (.inr (c,ε,(x:ℝ))) ∧
        |(c:ℝ) - c0| + 2*ε ≤ 2*ε0 ∧ |(c:ℝ) - c0| + ε ≤ ε0
    · filter_upwards [merge_ae p hp I hf s (w s) c0 ε0 x0 c ε x hok.1 hok.2.1 hok.2.2.1 hok.2.2.2]
        with h h1 _ _ _ _ using h1
    · exact ae_of_all _ fun h h1 h2 h3 h4 => (hok ⟨h1, h2, h3, h4⟩).elim
  filter_upwards [A1, A2, A3] with h a1 a2 a3
  intro hr2 s A hA t ht tp htp hAt hcont
  obtain ⟨hAs, -, -, hAtr, hfol⟩ := hA
  -- the line that the path follows at time `t`
  have hbase : A.run t ∈ I.base := by
    rw [hAt]
    exact ⟨_, by simp, rfl⟩
  obtain ⟨c0, ε0, y0, a0, b0, hε0, h20, hy0, hcase, hready0, htb0, hb01, hsub⟩ :=
    hfol.2 t ⟨ht.1.le, ht.2⟩ hbase
  rcases hcase with ⟨h, -, -⟩ | ⟨ha0, ha0t, x0, rfl⟩
  · exact absurd h ht.1.ne'
  have hε0' : (0:ℝ) < ε0 := by exact_mod_cast hε0
  have hok0 : I.refOk p s (.inr (c0,ε0,(x0:ℝ))) := ⟨hε0, h20, hy0, Or.inr ⟨x0, rfl⟩, hready0⟩
  obtain ⟨hE0s, -, hE0b⟩ := a1 s c0 ε0 x0 hok0
  set E0 := I.rawLine p s c0 ε0 x0 h with hE0d
  have hL0 : I.edgeLine p s c0 ε0 x0 h = E0.map IGBlueprint.Lib.N79_1Edge.rot :=
    IGBlueprint.Lib.N79_1Edge.map_eq_rot fun t ht => IGBlueprint.Lib.N79_1Edge.ne_infty_of_mem (hE0b t ht)
  have hL0s : (E0.map IGBlueprint.Lib.N79_1Edge.rot).Simple := IGBlueprint.Lib.N79_1Edge.rot_simple hE0s
  rw [hL0] at hsub
  have hab0 : a0 < b0 := ha0t.trans htb0
  obtain ⟨κ, hκc, hκm, hκI, hκ⟩ := clock_of_subarc hAs hL0s ha0.le hab0 hb01.le hsub
  obtain ⟨φ, hφm, hφs, -, -, hφr⟩ := IGBlueprint.Lib.N79_1Edge.exists_rot_clock hE0s
  have hrun0 : ∀ v (hv : v ∈ unitInterval),
      (E0.map IGBlueprint.Lib.N79_1Edge.rot).run (φ ⟨v, hv⟩ : ℝ) = IGBlueprint.Lib.N79_1Edge.rot (E0.run v) :=
    fun v hv => hφr ⟨v, hv⟩
  have hrot : ∀ z w : ℂ, IGBlueprint.Lib.N79_1Edge.rot (pt w) = pt z → w = Complex.I*z := by
    intro z w e
    rw [IGBlueprint.Lib.N79_1Edge.rot_pt] at e
    have e' : -Complex.I*w = z := OnePoint.coe_injective e
    rw [← e', ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
  -- the parameter of `E0` at a time of the path
  have hpre : ∀ u ∈ Icc a0 b0, ∃ v ∈ unitInterval, ∃ hv : v ∈ unitInterval, (φ ⟨v, hv⟩ : ℝ) = κ u := by
    intro u hu
    obtain ⟨v, hv⟩ := hφs ⟨κ u, hκI hu⟩
    exact ⟨v, v.2, v.2, congrArg Subtype.val hv⟩
  have hfin : ∀ v ∈ unitInterval, ∃ w : ℂ, E0.run v = pt w := by
    intro v hv
    obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 (IGBlueprint.Lib.N79_1Edge.ne_infty_of_mem (hE0b v hv))
    exact ⟨w, hw.symm⟩
  -- the disc of `E0` holds the contact strictly inside
  have hinside := (a3 s c0 ε0 x0 c0 ε0 x0 hok0 hok0 (by rw [sub_self, abs_zero, zero_add])
    (by rw [sub_self, abs_zero, zero_add])).2 hE0s
  have htp0 : |tp - (c0:ℝ)| < ε0 := by
    have htm : t ∈ Icc a0 b0 := ⟨ha0t.le, htb0.le⟩
    obtain ⟨v, hv, hv', hvφ⟩ := hpre t htm
    have hv1 : v < 1 := by
      refine lt_of_le_of_ne hv.2 fun e => ?_
      have h1 : κ t < κ b0 := hκm htm (right_mem_Icc.2 hab0.le) htb0
      have h2 : (φ ⟨v, hv'⟩ : ℝ) = 1 := by
        obtain ⟨u1, hu1⟩ := hφs 1
        have h3 : (⟨v, hv'⟩ : unitInterval) = 1 := Subtype.ext e
        have h4 : u1 ≤ (⟨v, hv'⟩ : unitInterval) := h3 ▸ u1.2.2
        have h5 := hφm.monotone h4
        rw [hu1] at h5
        exact le_antisymm (φ _).2.2 h5
      have h6 := (hκI (right_mem_Icc.2 hab0.le)).2
      rw [hvφ] at h2
      linarith
    obtain ⟨z, hz, e⟩ := hinside v ⟨hv.1, hv1⟩
    have h1 : IGBlueprint.Lib.N79_1Edge.rot (E0.run v) = pt ((tp:ℂ)*Complex.I) := by
      rw [← hrun0 v hv', hvφ, hκ t htm, hAt]
    rw [← e] at h1
    have h2 := hrot _ _ h1
    have h3 : z + ((c0:ℝ):ℂ) = (((c0:ℝ) - tp : ℝ) : ℂ) := by
      rw [h2, mul_comm (tp:ℂ), ← mul_assoc, Complex.I_mul_I]
      push_cast
      ring
    have h4 := hz.2
    rw [h3, Complex.norm_real, Real.norm_eq_abs] at h4
    rwa [abs_sub_comm]
  -- the size of the small discs
  set ρ0 := (ε0:ℝ) - |tp - c0| with hρ0
  have hρ0p : 0 < ρ0 := by rw [hρ0]; linarith
  refine ⟨min (ρ0/4) (min ((tp - I.force)/4) ((I.driver+fullTurn - tp)/4)),
    lt_min (by linarith) (lt_min (by linarith [htp.1]) (by linarith [htp.2])), fun c ε hε hεη htpc => ?_⟩
  have hε' : (0:ℝ) < ε := by exact_mod_cast hε
  have hη1 := hεη.trans_le (min_le_left _ _)
  have hη2 := hεη.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hη3 := hεη.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have htpc' := abs_lt.1 htpc
  have hcc : |(c:ℝ) - c0| ≤ |tp - c| + |tp - c0| := by
    have h1 := abs_sub_le (c:ℝ) tp c0
    rwa [abs_sub_comm (c:ℝ) tp] at h1
  have hnest : |(c:ℝ) - c0| + 2*ε ≤ 2*ε0 := by linarith [abs_nonneg (tp - (c0:ℝ))]
  have hnest1 : |(c:ℝ) - c0| + ε ≤ ε0 := by linarith
  have hforce : I.force < (c:ℝ) - 2*ε := by linarith
  have hdriver : (c:ℝ) + 2*ε < I.driver+fullTurn := by linarith
  have h2ε : 2*(ε:ℝ) < min π I.modulus := by
    have h1 : (ε:ℝ) < ε0 := by linarith [abs_nonneg (tp - (c0:ℝ))]
    linarith
  set σ := (ε:ℝ) - |tp - c| with hσ
  have hσp : 0 < σ := by rw [hσ]; linarith
  -- a short stretch of the path near the contact
  set N : Set Sph := pt '' Metric.ball ((tp:ℂ)*Complex.I) (σ/4) with hN
  have hNo : IsOpen N := OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball
  have htN : A.run t ∈ N := by
    rw [hAt]
    exact ⟨_, Metric.mem_ball_self (by linarith), rfl⟩
  obtain ⟨δ, hδ, hδs⟩ := Metric.isOpen_iff.1 (hNo.preimage (IGBlueprint.Lib.N17_2Window.continuous_run A)) t htN
  set t1 := max a0 (t - δ/2) with ht1
  set b := min b0 (t + δ/2) with hb
  have ht1t : t1 < t := max_lt ha0t (by linarith)
  have htb : t < b := lt_min htb0 (by linarith)
  have ha0t1 : a0 ≤ t1 := le_max_left _ _
  have hbb0 : b ≤ b0 := min_le_left _ _
  have hnear : ∀ u ∈ Icc t1 b, ∃ z : ℂ, A.run u = pt z ∧ ‖z - (tp:ℂ)*Complex.I‖ < σ/4 := by
    intro u hu
    have h1 : u ∈ Metric.ball t δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have h2 : t - δ/2 ≤ u := (le_max_right _ _).trans hu.1
      have h3 : u ≤ t + δ/2 := hu.2.trans (min_le_right _ _)
      constructor <;> linarith
    obtain ⟨z, hz, e⟩ := hδs h1
    exact ⟨z, e.symm, by rwa [Metric.mem_ball, dist_eq_norm] at hz⟩
  obtain ⟨t', ht', y', hy', hAt'⟩ := hcont (min (t - t1) (σ/4)) (lt_min (by linarith) (by linarith))
  have ht't1 : t1 < t' := by linarith [ht'.1, min_le_left (t - t1) (σ/4)]
  have hy'σ : tp - σ/4 < y' := by linarith [hy'.1, min_le_right (t - t1) (σ/4)]
  refine ⟨Ioo y' tp, isOpen_Ioo, ⟨tp - y', by linarith [hy'.2], ?_⟩, fun x hx => ?_⟩
  · rw [show tp - (tp - y') = y' by ring]
    exact subset_closure
  have hx1 := hx.1
  have hx2 := hx.2
  have hxtp : |(x:ℝ) - tp| < σ/4 := by
    rw [abs_lt]
    constructor <;> linarith
  have hxc : |(x:ℝ) - c| < ε - 3*σ/4 := by
    have h1 := abs_sub_le (x:ℝ) tp c
    have h2 : |tp - (c:ℝ)| = ε - σ := by rw [hσ]; ring
    linarith
  have hxc' : |(x:ℝ) - c| < ε := by linarith
  have hleg : ((I.edgeSteps p c ε).word p.q (-(x:ℝ)) (pathAngle p s)).legal :=
    xword_legal p hp hr2 I hm c ε x hε hforce hdriver s
  have hok : I.refOk p s (.inr (c,ε,(x:ℝ))) :=
    ⟨hε, h2ε, hxc', Or.inr ⟨x, rfl⟩, IGBlueprint.Lib.N5_2.ready_of_legal hleg⟩
  obtain ⟨hEs, hE0, hEb⟩ := a1 s c ε x hok
  obtain ⟨hex, hEh⟩ := a2 s c ε x hok hleg
  have hfol2 := (a3 s c0 ε0 x0 c ε x hok0 hok hnest hnest1).1
  set E := I.rawLine p s c ε x h with hEd
  have hL : lineOf p I h s (.inr (c,ε,(x:ℝ))) = E.map IGBlueprint.Lib.N79_1Edge.rot :=
    IGBlueprint.Lib.N79_1Edge.map_eq_rot fun t ht => IGBlueprint.Lib.N79_1Edge.ne_infty_of_mem (hEb t ht)
  have hLs : (E.map IGBlueprint.Lib.N79_1Edge.rot).Simple := IGBlueprint.Lib.N79_1Edge.rot_simple hEs
  rw [hL]
  refine ⟨hLs, ?_⟩
  obtain ⟨t'', ht'', y'', hy'', hAt''⟩ := hcont (min (t - t') (tp - x)) (lt_min (by linarith [ht'.2]) (by linarith))
  have ht't'' : t' < t'' := by linarith [ht''.1, min_le_left (t - t') (tp - (x:ℝ))]
  have hxy'' : (x:ℝ) < y'' := by linarith [hy''.1, min_le_right (t - t') (tp - (x:ℝ))]
  have hsub'' : Icc t' t'' ⊆ Icc t1 b := Icc_subset_Icc ht't1.le (ht''.2.trans htb).le
  -- the line from `x` meets the path between the two contacts
  set J : Set ℂ := (fun u => Complex.I * value (A.run u) + ((x:ℝ):ℂ)) '' Icc t' t'' with hJ
  set K : Set ℂ := (fun u => value (E.run u) + ((x:ℝ):ℂ)) '' unitInterval with hK
  have hJv : ∀ u ∈ Icc t' t'', ContinuousAt value (A.run u) := by
    intro u hu
    obtain ⟨z, e, -⟩ := hnear u (hsub'' hu)
    rw [e]
    exact IGBlueprint.Lib.N1_1.continuousAt_value z
  have hJc : ContinuousOn (fun u => Complex.I * value (A.run u) + ((x:ℝ):ℂ)) (Icc t' t'') := by
    intro u hu
    exact ((continuousAt_const.mul ((hJv u hu).comp
      (IGBlueprint.Lib.N17_2Window.continuous_run A).continuousAt)).add continuousAt_const).continuousWithinAt
  have hEfin : ∀ u ∈ unitInterval, ∃ w : ℂ, E.run u = pt w := by
    intro u hu
    obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 (IGBlueprint.Lib.N79_1Edge.ne_infty_of_mem (hEb u hu))
    exact ⟨w, hw.symm⟩
  have hKc : ContinuousOn (fun u => value (E.run u) + ((x:ℝ):ℂ)) unitInterval := by
    intro u hu
    obtain ⟨w, e⟩ := hEfin u hu
    have h1 : ContinuousAt value (E.run u) := by
      rw [e]
      exact IGBlueprint.Lib.N1_1.continuousAt_value w
    exact ((h1.comp (IGBlueprint.Lib.N17_2Window.continuous_run E).continuousAt).add
      continuousAt_const).continuousWithinAt
  have hJim : ∀ z ∈ J, 0 ≤ z.im := by
    rintro _ ⟨u, hu, rfl⟩
    have huI : u ∈ unitInterval := ⟨le_trans ha0.le (ha0t1.trans (hsub'' hu).1),
      (hsub'' hu).2.trans (hbb0.trans hb01.le)⟩
    obtain ⟨z, e, -⟩ := hnear u (hsub'' hu)
    have h1 : 0 ≤ z.re := by
      have h2 : A.run u ∈ I.strip ∪ I.base := hAtr ⟨u, huI, rfl⟩
      rw [e] at h2
      rcases h2 with ⟨v, hv, e'⟩ | ⟨v, hv, e'⟩
      · rw [← OnePoint.coe_injective e']
        exact hv.1.le
      · rw [← OnePoint.coe_injective e']
        exact le_of_eq (Eq.symm hv)
    simp only [e]
    change 0 ≤ (Complex.I*z + ((x:ℝ):ℂ)).im
    simpa using h1
  have hKim : ∀ z ∈ K, 0 ≤ z.im := by
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨w, e⟩ := hEfin u hu
    have h1 := im_of_pt_mem (e ▸ hEh u hu)
    simp only [e]
    change 0 ≤ (w + ((x:ℝ):ℂ)).im
    simpa using h1
  have hKz : (0:ℂ) ∈ K := by
    refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    simp only [hE0]
    change ((-(x:ℝ) : ℝ):ℂ) + ((x:ℝ):ℂ) = 0
    push_cast
    ring
  have hRpt : ∀ (u y : ℝ), A.run u = pt ((y:ℂ)*Complex.I) →
      Complex.I * value (A.run u) + ((x:ℝ):ℂ) = (((x:ℝ) - y : ℝ) : ℂ) := by
    intro u y e
    rw [e]
    change Complex.I * ((y:ℂ)*Complex.I) + ((x:ℝ):ℂ) = _
    rw [mul_comm (y:ℂ), ← mul_assoc, Complex.I_mul_I]
    push_cast
    ring
  obtain ⟨w1, e1⟩ := hEfin 1 ⟨zero_le_one, le_rfl⟩
  have hw1 : (ε:ℝ) ≤ ‖w1 + ((c:ℝ):ℂ)‖ := by
    by_contra hlt
    rw [not_le] at hlt
    exact hex ⟨w1, ⟨im_of_pt_mem (e1 ▸ hEh 1 ⟨zero_le_one, le_rfl⟩), hlt⟩, e1.symm⟩
  have hfar : ∀ z ∈ J, ‖z‖ < ‖w1 + ((x:ℝ):ℂ)‖ := by
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨z, e, hz⟩ := hnear u (hsub'' hu)
    have h1 : ‖Complex.I * value (A.run u) + ((x:ℝ):ℂ)‖ ≤ ‖z - (tp:ℂ)*Complex.I‖ + |(x:ℝ) - tp| := by
      rw [e]
      change ‖Complex.I * z + ((x:ℝ):ℂ)‖ ≤ _
      have h2 : Complex.I * z + ((x:ℝ):ℂ) = Complex.I * (z - (tp:ℂ)*Complex.I) + (((x:ℝ) - tp : ℝ):ℂ) := by
        rw [mul_sub, mul_comm (tp:ℂ), ← mul_assoc, Complex.I_mul_I]
        push_cast
        ring
      rw [h2]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have h3 : (ε:ℝ) - |(x:ℝ) - c| ≤ ‖w1 + ((x:ℝ):ℂ)‖ := by
      have h4 := norm_sub_le (w1 + ((x:ℝ):ℂ)) (((x:ℝ) - c : ℝ):ℂ)
      rw [show w1 + ((x:ℝ):ℂ) - (((x:ℝ) - c : ℝ):ℂ) = w1 + ((c:ℝ):ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs] at h4
      linarith
    change ‖Complex.I * value (A.run u) + ((x:ℝ):ℂ)‖ < _
    linarith
  have hmeet : (K ∩ J).Nonempty := by
    refine IGBlueprint.Lib.N10_8Fin.cross_far (isCompact_Icc.image_of_continuousOn hJc)
      (isPreconnected_Icc.image _ hJc) hJim (xL := (x:ℝ) - y'') (xR := (x:ℝ) - y') (by linarith) (by linarith)
      ⟨t'', right_mem_Icc.2 ht't''.le, hRpt _ _ hAt''⟩ ⟨t', left_mem_Icc.2 ht't''.le, hRpt _ _ hAt'⟩
      (isPreconnected_Icc.image _ hKc) hKim hKz (b := w1 + ((x:ℝ):ℂ)) ?_ hfar
    refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
    simp only [e1]
    rfl
  obtain ⟨_, ⟨u, hu, rfl⟩, τ, hτ, hτe⟩ := hmeet
  obtain ⟨w, ew⟩ := hEfin u hu
  obtain ⟨z, ez, -⟩ := hnear τ (hsub'' hτ)
  have hwz : IGBlueprint.Lib.N79_1Edge.rot (E.run u) = A.run τ := by
    have h1 : Complex.I * z = w := by
      have h2 := add_right_cancel hτe
      rw [ez, ew] at h2
      exact h2
    rw [ew, ez, IGBlueprint.Lib.N79_1Edge.rot_pt, ← h1, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
  have hτ1 : t1 ≤ τ := (hsub'' hτ).1
  have hτt : τ < t := hτ.2.trans_lt ht''.2
  have hτb : τ < b := hτt.trans htb
  have hτm : τ ∈ Icc a0 b0 := ⟨ha0t1.trans hτ1, hτb.le.trans hbb0⟩
  have hbm : b ∈ Icc a0 b0 := ⟨(ha0t.trans htb).le, hbb0⟩
  have hsubm : Icc τ b ⊆ Icc a0 b0 := Icc_subset_Icc hτm.1 hbm.2
  -- parameters of `E0` along the stretch
  have hvf : ∀ q ∈ Icc τ b, ∃ v : unitInterval, (φ v : ℝ) = κ q := by
    intro q hq
    obtain ⟨v, hv⟩ := hφs ⟨κ q, hκI (hsubm hq)⟩
    exact ⟨v, congrArg Subtype.val hv⟩
  choose! vf hvf using hvf
  have hAE0 : ∀ q ∈ Icc τ b, IGBlueprint.Lib.N79_1Edge.rot (E0.run (vf q)) = A.run q := by
    intro q hq
    rw [← hrun0 _ (vf q).2, show (⟨(vf q : ℝ), (vf q).2⟩ : unitInterval) = vf q from rfl,
      hvf q hq, hκ q (hsubm hq)]
  have hτmm : τ ∈ Icc τ b := left_mem_Icc.2 hτb.le
  have hbmm : b ∈ Icc τ b := right_mem_Icc.2 hτb.le
  have hvfm : StrictMonoOn (fun q => (vf q : ℝ)) (Icc τ b) := by
    intro q hq q' hq' hlt
    have h1 : φ (vf q) < φ (vf q') := by
      change (φ (vf q) : ℝ) < φ (vf q')
      rw [hvf q hq, hvf q' hq']
      exact hκm (hsubm hq) (hsubm hq') hlt
    exact hφm.lt_iff_lt.1 h1
  have hE0in : ∀ v ∈ Icc (vf τ : ℝ) (vf b), E0.run v ∈ halfD c ε := by
    intro v hv
    have hvI : v ∈ unitInterval := ⟨(vf τ).2.1.trans hv.1, hv.2.trans (vf b).2.2⟩
    have h1 : (φ ⟨v, hvI⟩ : ℝ) ∈ Icc (κ τ) (κ b) := by
      rw [← hvf τ hτmm, ← hvf b hbmm]
      exact ⟨hφm.monotone (show vf τ ≤ ⟨v, hvI⟩ from hv.1), hφm.monotone (show ⟨v, hvI⟩ ≤ vf b from hv.2)⟩
    obtain ⟨q, hq, e⟩ := intermediate_value_Icc hτb.le (hκc.mono hsubm) h1
    obtain ⟨z', ez', hz'⟩ := hnear q ⟨hτ1.trans hq.1, hq.2⟩
    have h2 : IGBlueprint.Lib.N79_1Edge.rot (E0.run v) = pt z' := by
      rw [← hrun0 v hvI, ← e, hκ q (hsubm hq), ez']
    obtain ⟨w', ew'⟩ := hfin v hvI
    rw [ew'] at h2 ⊢
    have h3 := hrot _ _ h2
    have h4 : w' + ((c:ℝ):ℂ) = Complex.I * (z' - (tp:ℂ)*Complex.I) + (((c:ℝ) - tp : ℝ):ℂ) := by
      rw [h3, mul_sub, mul_comm (tp:ℂ), ← mul_assoc, Complex.I_mul_I]
      push_cast
      ring
    refine ⟨w', ⟨?_, ?_⟩, rfl⟩
    · have h5 : 0 ≤ z'.re := by
        have huI : q ∈ unitInterval := ⟨le_trans ha0.le (hsubm hq).1, (hsubm hq).2.trans hb01.le⟩
        have h6 : A.run q ∈ I.strip ∪ I.base := hAtr ⟨q, huI, rfl⟩
        rw [ez'] at h6
        rcases h6 with ⟨v', hv', e'⟩ | ⟨v', hv', e'⟩
        · rw [← OnePoint.coe_injective e']
          exact hv'.1.le
        · rw [← OnePoint.coe_injective e']
          exact le_of_eq (Eq.symm hv')
      rw [h3]
      simpa using h5
    · rw [h4]
      refine (norm_add_le _ _).trans_lt ?_
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
      have h7 : |tp - (c:ℝ)| = ε - σ := by rw [hσ]; ring
      linarith
  have hstart : E0.run (vf τ) = E.run u := by
    apply IGBlueprint.Lib.N79_1Edge.injective_rot
    rw [hAE0 τ hτmm, hwz]
  obtain ⟨g, hgm, hgI, -, hge⟩ := hfol2 hE0s hEs hex (vf τ) (vf τ).2 u hu hstart (vf b)
    ⟨hvfm.monotoneOn hτmm hbmm hτb.le, (vf b).2.2⟩ hE0in
  obtain ⟨ψ, hψm, -, -, -, hψr⟩ := IGBlueprint.Lib.N79_1Edge.exists_rot_clock hEs
  have hvI : ∀ q ∈ Icc τ b, (vf q : ℝ) ∈ Icc (vf τ : ℝ) (vf b) := fun q hq =>
    ⟨hvfm.monotoneOn hτmm hq hq.1, hvfm.monotoneOn hq hbmm hq.2⟩
  set Sg : ℝ → ℝ := fun q => (ψ (projIcc 0 1 zero_le_one (g (vf q))) : ℝ) with hSg
  have hproj : ∀ q (hq : q ∈ Icc τ b), projIcc (0:ℝ) 1 zero_le_one (g (vf q)) = ⟨g (vf q), hgI (hvI q hq)⟩ :=
    fun q hq => projIcc_of_mem _ _
  have hτ0 : 0 ≤ τ := le_trans ha0.le hτm.1
  have hb1 : b ≤ 1 := hbb0.trans hb01.le
  refine ⟨τ, b, hτ0, hτt, htb, hb1, subarc_of_mono hAs hLs hτ0 hτb hb1 (σ := Sg) ?_ ?_ ?_⟩
  · intro q hq q' hq' hlt
    have h1 : g (vf q) < g (vf q') := hgm (hvI q hq) (hvI q' hq') (hvfm hq hq' hlt)
    simp only [hSg, hproj q hq, hproj q' hq']
    exact hψm (show (⟨g (vf q), _⟩ : unitInterval) < ⟨g (vf q'), _⟩ from h1)
  · intro q _
    exact (ψ _).2
  · intro q hq
    simp only [hSg, hproj q hq]
    rw [hψr ⟨g (vf q), hgI (hvI q hq)⟩, ← hAE0 q hq]
    exact congrArg _ (hge _ (hvI q hq))

theorem lemmaO (p : PairParameters) (hp : p.good) (h2 : ContactGeom p) : LemmaO p :=
  lemmaO_of p hp (oneCut p hp) h2


end IGBlueprint.Root79Line2
