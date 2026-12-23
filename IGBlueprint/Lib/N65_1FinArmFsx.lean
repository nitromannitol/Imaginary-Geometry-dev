import IGBlueprint.Lib.N65_1FinArmAvo
import IGBlueprint.Lib.N65_1FinArmFus
import IGBlueprint.Lib.N64_4FinShr

/-!
# Node 65.1, `ArmStep`: the avoided points at the fusion

`fus_mis`: the images of the chords do not go through a point which is read from the outer chart. `fus_fst`, `fus_tip`: the image of the first point on a far part of
the line, and the landing point, do not go to the real line in the outer chart. The past is independent of the field of the banks.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N65_1Fin.ArmS

open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.Lib.N64_4Fin (arr slit_ae)
open IGBlueprint.Lib.N49_2Fin (JR)
open IGBlueprint.Lib.N63_3Fin (nmap nrun nwrd)
open IGBlueprint.Lib.N65_3Fin (yr yr_half yr_meas to_signed read_meas nmap_aem)
open IGBlueprint.Lib.N64_3Fin (fibreStep Same)

variable {K : ℝ} {w : Word} {u : ℂ}

/-- The points of the line which go to the line in the outer chart. -/
def Shr (d : Fusion) : Set ℝ := {y | outChart d (realPt y) ∈ range realPt}

/-- The arrival of the bank `t` at a fusion. -/
abbrev farr (d : Fusion) (t : Side) : Arrival := arr d.K (Fusion.side d) t (rootSigned d.K 0 (Fusion.unsigned d))

theorem side_null (h35 : Open35_3) (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) (s : Side) : NullMeasurableSet {g | Fusion.side (fusedAt K w g u) = s} (w.field K) :=
  (N51_1Fin.side_meas h35 N51_1Fin.codeStep hK hw hu).nullMeasurableSet_preimage (MeasurableSet.of_discrete (s := {s}))

/-- **A property of the arrival which holds in the root half-plane, for the values of the past, holds at the fusion.** -/
theorem fus_gen (h35 : Open35_3) (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) (t : Side) {P : Side → SphereMap → Arrival → Prop} (E : HField → Prop)
    (hE : ∀ᵐ g ∂w.field K, E g)
    (hN : ∀ s : Side, NullMeasurableSet {g | P s (outChart (fusedAt K w g u)) (arr K (Fusion.side (fusedAt K w g u)) t (rootSigned K 0 (Fusion.unsigned (fusedAt K w g u))))} (w.field K))
    (hJ : ∀ g₀, E g₀ → ∀ s, ∀ᵐ g ∂JR K s, P s (outChart (fusedAt K w g₀ u)) (arr K s t g)) :
    ∀ᵐ g ∂w.field K, P (Fusion.side (fusedAt K w g u)) (outChart (fusedAt K w g u)) (farr (fusedAt K w g u) t) := by
  refine fibreStep h35 K w hK hw u hu E _ hE ?_ ?_
  · have := ((side_null h35 hK hw hu .left).inter (hN .left)).union ((side_null h35 hK hw hu .right).inter (hN .right))
    convert this using 1
    ext g
    simp only [mem_union, mem_inter_iff, mem_ofPred_eq, farr]
    cases Fusion.side (fusedAt K w g u) <;> simp [show (fusedAt K w g u).K = K from rfl]
  · intro g₀ hC₀
    filter_upwards [to_signed hK _ (hJ g₀ hC₀ (Fusion.side (fusedAt K w g₀ u)))] with V hV g hC hs hV'
    obtain ⟨-, s2, s3, s4, s5, s6⟩ := hs
    have e2 : outChart (fusedAt K w g u) = outChart (fusedAt K w g₀ u) := by unfold outChart; rw [s5]
    show P _ _ (arr K (Fusion.side (fusedAt K w g u)) t (rootSigned K 0 (Fusion.unsigned (fusedAt K w g u))))
    rw [e2, hV', ← s4]; exact hV

/-! ### Points which are read from the outer chart -/

/-- The first or the last point of the line in `[α, β]` which goes to `[-M, M]`. -/
def ge (f : SphereMap) (σ : Side) (M : ℕ) (α β : ℚ) : ℝ :=
  σ.select (sInf {y | y ∈ Icc (α:ℝ) β ∧ f (realPt y) ∈ realPt '' Icc (-(M:ℝ)) M}) (sSup {y | y ∈ Icc (α:ℝ) β ∧ f (realPt y) ∈ realPt '' Icc (-(M:ℝ)) M})

theorem seg_closed (M : ℝ) : IsClosed (realPt '' Icc (-M) M) := (isCompact_Icc.image (OnePoint.continuous_coe.comp Complex.continuous_ofReal)).isClosed

theorem ge_aem (h35 : Open35_3) (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) (σ : Side) (M : ℕ) (α β : ℚ) :
    AEMeasurable (fun g => ge (outChart (fusedAt K w g u)) σ M α β) (w.field K) := by
  have hP : IsProbabilityMeasure (w.field K) := N7_1F.isProb_word K w
  have hsb : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  obtain ⟨G, g1, g2, g3⟩ := exists_line h35 hK hw hu
  set T : Set (HField × ℝ) := {z | z.2 ∈ Icc (α:ℝ) β ∧ G z.1 z.2 ∈ realPt '' Icc (-(M:ℝ)) M}
  have hT : MeasurableSet T := (measurable_snd measurableSet_Icc).inter (g2 (seg_closed M).measurableSet)
  have hc : ∀ g, IsCompact {y | (g, y) ∈ T} := fun g => isCompact_Icc.inter_right ((seg_closed M).preimage (g1 g))
  have h7 : AEMeasurable (fun g => σ.select (sInf {y | (g, y) ∈ T}) (sSup {y | (g, y) ∈ T})) (w.field K) := by
    cases σ
    · exact inf_aem hT hc
    · exact sup_aem hT hc
  refine h7.congr (g3.mono fun g hg => ?_)
  have e : {y | (g, y) ∈ T} = {y | y ∈ Icc (α:ℝ) β ∧ outChart (fusedAt K w g u) (realPt y) ∈ realPt '' Icc (-(M:ℝ)) M} := by
    ext y; show _ ∧ _ ↔ _ ∧ _; rw [← hg y]
  show σ.select (sInf {y | (g, y) ∈ T}) (sSup {y | (g, y) ∈ T}) = _
  rw [e]; rfl

/-- **The images of the chords do not go through a point of the past.** -/
theorem fus_mis (h35 : Open35_3) (h63 : N63_7Fin.Goal) (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) (t : Side) (j : ℕ) {ξ : SphereMap → ℝ}
    (hξ : AEMeasurable (fun g => ξ (outChart (fusedAt K w g u))) (w.field K)) (x₁ : ℝ) {r : ℝ} (hr : 0 < r) (M : ℝ) {a b : ℝ} (h0 : 0 < a) (h1 : a ≤ b) (h2 : b < 1) :
    ∀ᵐ g ∂w.field K, let d := fusedAt K w g u
      Mis (nmap (farr d t) j) (yr (farr d t) j) (ξ (outChart d)) x₁ r M a b := by
  have hP : IsProbabilityMeasure (w.field K) := N7_1F.isProb_word K w
  have hsb : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hm := fun {X : Type} [MeasurableSpace X] {F : Side → HField → X} => read_meas (F := F) h35 hK hw hu
  exact fus_gen h35 hK hw hu t (P := fun _ f a' => Mis (nmap a' j) (yr a' j) (ξ f) x₁ r M a b) (fun _ => True) (Eventually.of_forall fun _ => trivial)
    (fun _ => mis_null (fun z hz => hm (F := fun s g => nmap (arr K s t g) j z) fun s => nmap_aem h63 hK s t j hz)
      (hm (F := fun s g => yr (arr K s t g) j) fun s => yr_meas h63 hK s t j)
      (hm (F := fun s g => ((yr (arr K s t g) j).part a b).map (nmap (arr K s t g) j)) fun s => yr_piece h63 hK s t j h0.le h1 h2.le) hξ)
    fun _ _ s => mis_JR h63 hK s t j _ x₁ hr M h0 h1 h2

/-! ### The null set of the past -/

theorem shr_ae (h35 : Open35_3) (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) : ∀ᵐ g ∂w.field K, volume (Shr (fusedAt K w g u)) = 0 := by
  filter_upwards [N64_4Fin.shoreStep h35 K w u hK hw hu] with g hg
  refine measure_mono_null ?_ hg
  rintro y ⟨y', hy'⟩ h
  have h1 : outChart (fusedAt K w g u) (realPt y) ∈ half := N17_2Raw.mapsTo_exchange_half h
  rw [← hy'] at h1
  exact N62_7Fin.Slit.real_notMem_half _ h1

section
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

/-- A point which does not go to the line is a measurable condition. -/
theorem shr_null (h35 : Open35_3) (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) {X : HField → Sph} (hX : AEMeasurable X (w.field K)) :
    NullMeasurableSet {g | ∀ y ∈ Shr (fusedAt K w g u), X g ≠ realPt y} (w.field K) := by
  have hP : IsProbabilityMeasure (w.field K) := N7_1F.isProb_word K w
  have hsb : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  obtain ⟨G, g1, g2, g3⟩ := exists_line h35 hK hw hu
  have hr : Measurable realPt := (OnePoint.continuous_coe.comp Complex.continuous_ofReal : Continuous realPt).measurable
  have hsp : StandardBorelSpace Sph := by
    have h4 : PolishSpace Sph := inferInstance
    infer_instance
  have hR : MeasurableSet (range realPt) := by
    rw [← image_univ]
    exact ((OnePoint.continuous_coe.comp Complex.continuous_ofReal : Continuous realPt).measurableEmbedding N43_3Fin.realPt_injective).measurableSet_image.2 MeasurableSet.univ
  have h1 := pre_null (P := w.field K) (F := fun g => (X g, g)) (hX.prodMk aemeasurable_id) (R := {z : (Sph × HField) × ℝ | z.1.1 = realPt z.2 ∧ G z.1.2 z.2 ∈ range realPt})
    ((measurableSet_eq_fun measurable_fst.fst (hr.comp measurable_snd)).inter ((g2.comp (measurable_fst.snd.prodMk measurable_snd)) hR))
  refine h1.compl.congr ?_
  filter_upwards [g3] with g hg
  apply propext
  show (¬ ∃ y, X g = realPt y ∧ G g y ∈ range realPt) ↔ _
  constructor
  · intro h y hy e; exact h ⟨y, e, by rw [hg y]; exact hy⟩
  · rintro h ⟨y, e, hy⟩; rw [hg y] at hy; exact h y hy e

end

/-- **The image of the first point on a far part of the line does not go to the line.** -/
theorem fus_fst (h35 : Open35_3) (h63 : N63_7Fin.Goal) (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) (t : Side) (j : ℕ) (q : Side) {y : ℝ} (hy : 0 < y) :
    ∀ᵐ g ∂w.field K, let d := fusedAt K w g u
      ∀ y' ∈ Shr d, Fst (nmap (farr d t) j) (yr (farr d t) j) q y ≠ realPt y' :=
  fus_gen h35 hK hw hu t (P := fun _ f a => ∀ y' ∈ {y | f (realPt y) ∈ range realPt}, Fst (nmap a j) (yr a j) q y ≠ realPt y') _ (shr_ae h35 hK hw hu)
    (fun _ => shr_null h35 hK hw hu (read_meas (F := fun s g => Fst (nmap (arr K s t g) j) (yr (arr K s t g) j) q y) h35 hK hw hu fun s => fst_aem h63 hK s t j q y))
    fun _ h s => fst_JR h63 hK s t j q hy h

/-- **The landing point does not go to the line.** -/
theorem fus_tip (h35 : Open35_3) (h63 : N63_7Fin.Goal) (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) (t : Side) :
    ∀ᵐ g ∂w.field K, let d := fusedAt K w g u
      ∀ y' ∈ Shr d, (farr d t).stem.finish ≠ realPt y' :=
  fus_gen h35 hK hw hu t (P := fun _ f a => ∀ y' ∈ {y | f (realPt y) ∈ range realPt}, a.stem.finish ≠ realPt y') _ (shr_ae h35 hK hw hu)
    (fun _ => shr_null h35 hK hw hu (read_meas (F := fun s g => (arr K s t g).stem.finish) h35 hK hw hu fun s =>
      ((N1_1.measurable_run 1).comp measurable_fst).comp_aemeasurable (N65_3Fin.arr_meas h63 hK s t).1))
    fun _ h s => by
      filter_upwards [slit_ae h63 hK s t, N64_4Fin.tip_ae h63 hK s t h] with g S hx y' hy' e
      rw [S.finish] at e; exact hx (N43_3Fin.realPt_injective e ▸ hy')

end IGBlueprint.Lib.N65_1Fin.ArmS
