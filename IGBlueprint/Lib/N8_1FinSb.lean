import IGBlueprint.Lib.N2_3KK
import IGBlueprint.Lib.N21_3Char
import IGBlueprint.Lib.N3_2ChartData
import IGBlueprint.Walk

/-!
# Node 8.1: the states of a pass form a standard Borel space

Words are standard Borel. `bk g` is the chart `g` restricted to the closed half-plane, a Borel
function of `g` for the evaluations.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N8_1Fin

open IGBlueprint
open IGBlueprint.Lib.N3_2 (BankDomain BankMap fillChart fill_at fill_cont)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

/-- The arrays behind a word. -/
abbrev WCode := (ℕ × ℕ) × (ℕ → ℝ × ℝ) × (ℕ → ℝ × ℝ)

def wcode (w : Word) : WCode :=
  ((w.left.length, w.right.length), fun i => w.left.getD i (0, 0), fun i => w.right.getD i (0, 0))

def wdec (c : WCode) : Word :=
  ⟨List.ofFn fun i : Fin c.1.1 => c.2.1 i, List.ofFn fun i : Fin c.1.2 => c.2.2 i⟩

theorem wdec_wcode (w : Word) : wdec (wcode w) = w := by
  obtain ⟨l, r⟩ := w
  simp only [wdec, wcode, Word.mk.injEq]
  constructor <;> exact List.ext_getElem (by simp) fun n h1 h2 => by simp

theorem measurable_wcode : Measurable wcode := by
  refine (((N2_3KK.measurable_length N2_3KK.measurable_left_get).prodMk
    (N2_3KK.measurable_length N2_3KK.measurable_right_get))).prodMk
    ((Measurable.of_eval fun i => ?_).prodMk (Measurable.of_eval fun i => ?_))
  · simp_rw [List.getD_eq_getElem?_getD]
    exact (N2_3KK.measurable_option_getD _).comp (N2_3KK.measurable_left_get i)
  · simp_rw [List.getD_eq_getElem?_getD]
    exact (N2_3KK.measurable_option_getD _).comp (N2_3KK.measurable_right_get i)

theorem measurable_wdec : Measurable wdec := by
  refine measurable_from_prod_countable_right fun n => ?_
  have key : ∀ m : ℕ, Measurable fun f : ℕ → ℝ × ℝ => List.ofFn fun i : Fin m => f i := by
    intro m
    refine measurable_comap_iff.2 (Measurable.of_eval fun i => ?_)
    show Measurable fun f : ℕ → ℝ × ℝ => (List.ofFn fun i : Fin m => f i)[i]?
    by_cases h : i < m
    · have e : (fun f : ℕ → ℝ × ℝ => (List.ofFn fun i : Fin m => f i)[i]?) =
          fun f => some (f i) := by
        funext f; simp [h]
      rw [e]
      exact N21_3.measurable_some_comp (measurable_pi_apply i)
    · have e : (fun f : ℕ → ℝ × ℝ => (List.ofFn fun i : Fin m => f i)[i]?) = fun _ => none := by
        funext f; simp [h]
      rw [e]
      exact measurable_const
  exact measurable_comap_iff.2 (((key n.1).comp measurable_fst).prodMk
    ((key n.2).comp measurable_snd))

theorem standardBorel_equiv {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace Y] (e : X ≃ᵐ Y) : StandardBorelSpace X := by
  let _ := upgradeStandardBorel Y
  let tX : TopologicalSpace X := TopologicalSpace.induced e inferInstance
  have h1 : PolishSpace X := e.toEquiv.polishSpace_induced
  have h2 : BorelSpace X := ⟨by
    have h3 : borel X = MeasurableSpace.comap e (borel Y) := borel_comap
    rw [h3, ← (inferInstance : BorelSpace Y).measurable_eq]
    exact (MeasurableEquiv.measurableEmbedding e).comap_eq.symm⟩
  infer_instance

instance : StandardBorelSpace WCode := by
  have h1 : StandardBorelSpace (ℕ → ℝ × ℝ) := inferInstance
  have h2 : StandardBorelSpace ((ℕ → ℝ × ℝ) × (ℕ → ℝ × ℝ)) := StandardBorelSpace.prod
  exact StandardBorelSpace.prod

/-- The codes of words. -/
def WCodes : Set WCode := {c | wcode (wdec c) = c}

theorem wcode_mem (w : Word) : wcode w ∈ WCodes := congrArg wcode (wdec_wcode w)

theorem measurable_wcode' : Measurable fun w : Word => (⟨wcode w, wcode_mem w⟩ : WCodes) :=
  measurable_wcode.subtype_mk

instance : StandardBorelSpace Word := by
  have h1 : MeasurableSet WCodes :=
    measurableSet_eq_fun (measurable_wcode.comp measurable_wdec) measurable_id
  have : StandardBorelSpace WCodes := h1.standardBorel
  exact standardBorel_equiv
    { toFun := fun w => (⟨wcode w, wcode_mem w⟩ : WCodes)
      invFun := fun c => wdec c
      left_inv := wdec_wcode
      right_inv := fun c => Subtype.ext c.2
      measurable_toFun := measurable_wcode'
      measurable_invFun := measurable_wdec.comp measurable_subtype_coe }

/-! ### Charts -/

local instance : CompactSpace BankDomain :=
  isCompact_iff_compactSpace.mp isClosed_closure.isCompact

instance : StandardBorelSpace Curve := inferInstance

local instance : Nonempty BankDomain := ⟨⟨pole, N17_2Chart.pole_mem⟩⟩

def evals (F : BankMap) (n : ℕ) : Sph := F (TopologicalSpace.denseSeq BankDomain n)

theorem evals_embedding : MeasurableEmbedding evals := by
  have h1 : Continuous evals := continuous_pi fun n => continuous_eval_const _
  refine h1.measurable.measurableEmbedding fun F G h => ?_
  refine ContinuousMap.coe_injective (Continuous.ext_on (TopologicalSpace.denseRange_denseSeq _)
    F.continuous G.continuous ?_)
  rintro _ ⟨n, rfl⟩
  exact congrFun h n

/-- The chart `g` on the closed half-plane, read off the evaluations on a dense sequence. -/
def bk (g : SphereMap) : BankMap :=
  evals_embedding.invFun (fun n => g (TopologicalSpace.denseSeq BankDomain n))

theorem measurable_bk : Measurable bk :=
  evals_embedding.measurable_invFun.comp (Measurable.of_eval fun _ => measurable_pi_apply _)

theorem bk_eq {g : SphereMap} (h : ContinuousOn g (closure half)) :
    bk g = ⟨(closure half).domRestrict g, continuousOn_iff_continuous_domRestrict.1 h⟩ :=
  evals_embedding.leftInverse_invFun ⟨(closure half).domRestrict g, _⟩

theorem fill_bk {g : SphereMap} (h : ContinuousOn g (closure half)) :
    EqOn (fillChart (bk g)) g (closure half) := by
  intro z hz
  rw [fill_at _ hz, bk_eq h]
  rfl

theorem bk_congr {g g' : SphereMap} (h : EqOn g g' (closure half)) : bk g = bk g' := by
  unfold bk
  congr 1
  exact funext fun n => h (Subtype.coe_prop _)

theorem bk_fill (F : BankMap) : bk (fillChart F) = F := by
  rw [bk_eq (fill_cont F)]
  exact ContinuousMap.ext fun z => fill_at F z.2

/-- Traversed part, word and chart. -/
abbrev St := Curve × Word × BankMap

instance : StandardBorelSpace St := inferInstance

end IGBlueprint.Lib.N8_1Fin
