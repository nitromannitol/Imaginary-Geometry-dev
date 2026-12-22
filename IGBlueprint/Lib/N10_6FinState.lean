import IGBlueprint.Lib.N10_6FinSeg
import IGBlueprint.Lib.N10_6FinPath
import IGBlueprint.Lib.N2_3Code

/-!
# Node 10.6, part B: the force state at a cut is a Borel function of the cut

`sI w b t a` collects, for a stage `a` at time `t`, the images of the marks of `w` relative to the
driver and the two gaps of the images of `±b`. It is jointly measurable (`measurable_sI`), it only
depends on the driver up to `t` (`sI_congr`), and at the alive hit of a valid prefix stop it is a
Borel function of the cut (`exists_state_factor`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N10_6Fin

open IGBlueprint InteractingSLE.MartChar.RealFlow IGBlueprint.Lib.StrongMarkov
  IGBlueprint.Lib.StageMarkov IGBlueprint.Lib.N4_6PrefixStop

/-- The driver on the real line, normalized on stages that are not continuous. -/
def Wr (a : Stage) (s : ℝ) : ℝ := cW a s.toNNReal

theorem continuous_Wr (a : Stage) : Continuous (Wr a) :=
  (continuous_cW a).comp continuous_real_toNNReal

theorem Wr_eq {a : Stage} (ha : a ∈ ContStage) : Wr a = a.toDrive.realDriver := by
  funext s; exact ite_eq_left ha

theorem measurable_imR (x : ℝ) :
    Measurable (Function.uncurry fun (t : ℝ≥0) (a : Stage) => rightImg (Wr a) x t) := by
  refine measurable_uncurry_of_continuous_of_measurable (fun a => ?_) fun t => ?_
  · exact (continuousOn_rightImg (continuous_Wr a) x).comp_continuous NNReal.continuous_coe
      fun t => t.coe_nonneg
  · exact InteractingSLE.MartChar.measurable_rightImg_realPath (𝓕 := Filtration.const ℝ≥0 _ le_rfl)
      (W := fun t a => cW a t)
      (fun t => measurable_cW_uncurry.comp (measurable_const.prodMk measurable_id))
      continuous_cW x t

theorem measurable_imL (x : ℝ) :
    Measurable (Function.uncurry fun (t : ℝ≥0) (a : Stage) =>
      rightImg (fun s => -Wr a s) x t) := by
  refine measurable_uncurry_of_continuous_of_measurable (fun a => ?_) fun t => ?_
  · exact (continuousOn_rightImg (continuous_Wr a).neg x).comp_continuous NNReal.continuous_coe
      fun t => t.coe_nonneg
  · exact InteractingSLE.MartChar.measurable_rightImg_realPath (𝓕 := Filtration.const ℝ≥0 _ le_rfl)
      (W := fun t a => -cW a t)
      (fun t => (measurable_cW_uncurry.comp (measurable_const.prodMk measurable_id)).neg)
      (fun a => (continuous_cW a).neg) x t

/-- The mark images relative to the driver and the two extreme gaps. -/
def sI (w : Word) (b : ℝ) (t : ℝ≥0) (a : Stage) : St w.left.length w.right.length × (ℝ × ℝ) :=
  ((fun i => -rightImg (fun s => -Wr a s) (-w.xL i) t - Wr a t,
    fun j => rightImg (Wr a) (w.xR j) t - Wr a t),
   (rightImg (fun s => -Wr a s) b t + Wr a t, rightImg (Wr a) b t - Wr a t))

theorem measurable_Wr : Measurable (Function.uncurry fun (t : ℝ≥0) (a : Stage) => Wr a t) := by
  have e : (Function.uncurry fun (t : ℝ≥0) (a : Stage) => Wr a t) =
      Function.uncurry fun (t : ℝ≥0) (a : Stage) => cW a t := by
    funext p; simp [Function.uncurry, Wr]
  rw [e]; exact measurable_cW_uncurry

theorem measurable_sI (w : Word) (b : ℝ) : Measurable (Function.uncurry (sI w b)) := by
  refine Measurable.prodMk (Measurable.prodMk ?_ ?_) (Measurable.prodMk ?_ ?_)
  · exact measurable_pi_iff.2 fun i => (measurable_imL _).neg.sub measurable_Wr
  · exact measurable_pi_iff.2 fun j => (measurable_imR _).sub measurable_Wr
  · exact (measurable_imL _).add measurable_Wr
  · exact (measurable_imR _).sub measurable_Wr

theorem measurable_sI_at (w : Word) (b : ℝ) {T : Stage → ℝ≥0} (hT : Measurable T) :
    Measurable fun a => sI w b (T a) a := by
  have h : Measurable fun a : Stage => (T a, a) := hT.prodMk measurable_id
  have e : (fun a => sI w b (T a) a) = Function.uncurry (sI w b) ∘ fun a => (T a, a) := rfl
  rw [e]
  exact (measurable_sI w b).comp h

theorem sI_congr (w : Word) (b : ℝ) {a a' : Stage} {t : ℝ≥0} (h : EqOn (Wr a) (Wr a') (Icc 0 t)) :
    sI w b t a = sI w b t a' := by
  have h1 : ∀ x, rightImg (Wr a) x t = rightImg (Wr a') x t := fun x =>
    InteractingSLE.Sec7.Lemma71B.rightImg_congr (continuous_Wr a') t.coe_nonneg h x
  have h2 : ∀ x, rightImg (fun s => -Wr a s) x t = rightImg (fun s => -Wr a' s) x t := fun x =>
    InteractingSLE.Sec7.Lemma71B.rightImg_congr (w' := fun s => -Wr a' s) (continuous_Wr a').neg
      t.coe_nonneg (fun s hs => congrArg Neg.neg (h hs)) x
  have h3 : Wr a t = Wr a' t := h ⟨t.coe_nonneg, le_rfl⟩
  unfold sI
  simp only [h1, h2, h3]

/-- The stages used in part B: generated, and recovered from their code. -/
def Gd : Set Stage := N4_6Gen.Gen ∩ {a | N2_3.Good a}

theorem measurableSet_Gd : MeasurableSet Gd :=
  N4_6Gen.measurableSet_gen.inter N2_3.measurableSet_good

theorem Gd.cont {a : Stage} (ha : a ∈ Gd) : a ∈ ContStage := ha.2.1

theorem Gd.gst {a : Stage} (ha : a ∈ Gd) : a ∈ GSt :=
  ⟨N4_6Gen.generated_of_mem ha.1, ha.2.1.1, ha.1.1.2.1⟩

theorem Gd.path {a : Stage} (ha : a ∈ Gd) : a.path = Curve.ofRaw (PathMeasurable.raw a) :=
  PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated (Gd.gst ha).1)

/-- Almost every stage of a stage law is one of them. -/
theorem ae_Gd {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) :
    ∀ᵐ a ∂stageLaw k w, a ∈ Gd := by
  obtain ⟨e, X, ⟨hXm, ⟨F, B, hE⟩, hfrz⟩, -, hlaw⟩ : IsStageLaw k w (stageLaw k w) :=
    Classical.epsilon_spec (StageLaw.exists_isStageLaw hk hw)
  rw [← hlaw]
  refine (ae_map_iff (p := fun a => a ∈ Gd) hXm.aemeasurable measurableSet_Gd).2 ?_
  filter_upwards [hfrz, hE.2.2.2.2.2] with ω hf hi
  have hr : N2_3.Regular w (X ω) := ⟨hf.1, hf.2, hi.1, hi.2.1, hi.2.2.1⟩
  exact ⟨N4_6Gen.mem_gen_of_regular hr, N2_3.good_of_regular hr⟩

/-- **The state at an alive cut is a Borel function of the cut.** -/
theorem exists_state_factor {S : PrefixStop} (hS : S.Valid) (w : Word) (b : ℝ) :
    ∃ Λ : Curve → St w.left.length w.right.length × (ℝ × ℝ), Measurable Λ ∧
      ∀ a ∈ Gd, aliveHitE S a < a.life →
        sI w b (aliveHitE S a).toNNReal a = Λ (S.cut a.path) := by
  have := N2_3.standardBorelSpace_stageCode
  set E : Set Stage := Gd ∩ {a | aliveHitE S a < a.life} with hE
  have hEm : MeasurableSet E := measurableSet_Gd.inter
    (measurableSet_lt (measurable_aliveHitE hS) PathMeasurable.measurable_life)
  set φ : Stage → St w.left.length w.right.length × (ℝ × ℝ) :=
    fun a => sI w b (aliveHitE S a).toNNReal a with hφ
  have hφm : Measurable φ := measurable_sI_at w b (measurable_aliveHitE hS).ennreal_toNNReal
  have hdet : ∀ a ∈ E, ∀ a' ∈ E, cutM S a = cutM S a' → φ a = φ a' := by
    intro a ha a' ha' h
    have e1 : cutM S a = S.cut a.path := by rw [Gd.path ha.1]; rfl
    have e2 : cutM S a' = S.cut a'.path := by rw [Gd.path ha'.1]; rfl
    obtain ⟨t, ht, -, hs, hT⟩ := attained hS (Gd.gst ha.1) ha.2
    obtain ⟨t', ht', -, hs', hT'⟩ := attained hS (Gd.gst ha'.1) ha'.2
    obtain ⟨rfl, hW⟩ := seg_det (Gd.gst ha.1) (Gd.gst ha'.1) ht ht'
      (by rw [hs, hs', ← e1, ← e2, h])
    show sI w b (aliveHitE S a).toNNReal a = sI w b (aliveHitE S a').toNNReal a'
    rw [hT, hT', ENNReal.toNNReal_coe]
    exact sI_congr w b (by rw [Wr_eq (Gd.cont ha.1), Wr_eq (Gd.cont ha'.1)]; exact hW)
  obtain ⟨g, hg, hfac⟩ := AeFactor.exists_factor (π := cutM S ∘ N2_3.decode)
    ((measurable_cutM hS).comp N2_3.measurable_decode) (hφm.comp N2_3.measurable_decode)
    (hEm.preimage N2_3.measurable_decode)
    (ψ := fun c => if h : ∃ a ∈ E, cutM S a = c then φ h.choose else default)
    (fun ω hω => by
      have h : ∃ a ∈ E, cutM S a = (cutM S ∘ N2_3.decode) ω := ⟨N2_3.decode ω, hω, rfl⟩
      rw [dite_eq_left h]
      exact hdet _ hω _ h.choose_spec.1 h.choose_spec.2.symm)
  refine ⟨g, hg, fun a ha hl => ?_⟩
  have hd : N2_3.decode (N2_3.code a) = a := N2_3.decode_code ha.2
  have h := hfac (N2_3.code a) (by rw [mem_preimage, hd]; exact ⟨ha, hl⟩)
  simp only [Function.comp_apply, hd] at h
  show φ a = _
  rw [h, Gd.path ha]
  rfl

end IGBlueprint.Lib.N10_6Fin
