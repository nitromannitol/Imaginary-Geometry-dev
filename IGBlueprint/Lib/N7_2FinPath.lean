import IGBlueprint.Lib.N7_2FinGir
import IGBlueprint.Lib.N7_2FinLevy
import InteractingSLE.Spec.Ito.Gm2Local

/-!
# Node 7.2: the path space of the states, its observation fields and the density as a functional
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open InteractingSLE.Ito.Gm2 (distCompl continuous_distCompl pos_distCompl mem_of_pos_distCompl)
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N7_2Fin

variable {ι : Type} [Fintype ι]

/-- Continuous paths of states. -/
def PS (ι : Type) := {f : ℝ≥0 → ℝ × (ι → ℝ) // Continuous f}

instance : MeasurableSpace (PS ι) := Subtype.instMeasurableSpace

namespace PS

/-- A continuous function as a path. -/
def mk (f : ℝ≥0 → ℝ × (ι → ℝ)) (h : Continuous f) : PS ι := ⟨f, h⟩

def W (f : PS ι) (t : ℝ≥0) : ℝ := (f.1 t).1
def V (f : PS ι) (i : ι) (t : ℝ≥0) : ℝ := (f.1 t).2 i

/-- The observation horizons. -/
abbrev hz (n : ℕ) : ℝ≥0 := n + 1

theorem hz_mono {n m : ℕ} (h : n ≤ m) : hz n ≤ hz m := by unfold hz; gcongr

/-- The observation up to time `hz n`. -/
def rest (n : ℕ) (f : PS ι) (t : Iic (hz n)) : ℝ × (ι → ℝ) := f.1 t

omit [Fintype ι] in
theorem measurable_rest (n : ℕ) : Measurable (rest (ι := ι) n) :=
  Measurable.of_eval fun t => (measurable_pi_apply (t : ℝ≥0)).comp measurable_subtype_coe

/-- The observation fields. -/
def filt (ι : Type) : Filtration ℕ (inferInstance : MeasurableSpace (PS ι)) where
  seq n := MeasurableSpace.comap (rest n) inferInstance
  mono' n m hnm := by
    have e : rest (ι := ι) n = (fun (g : Iic (hz m) → ℝ × (ι → ℝ)) (t : Iic (hz n)) =>
        g ⟨t.1, (mem_Iic.1 t.2).trans (hz_mono hnm)⟩) ∘ rest m := rfl
    show MeasurableSpace.comap (rest n) _ ≤ MeasurableSpace.comap (rest m) _
    rw [e, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (Measurable.comap_le
      (Measurable.of_eval fun t => measurable_pi_apply _))
  le' n := (measurable_rest n).comap_le

omit [Fintype ι] in
theorem measurable_ev {n : ℕ} {t : ℝ≥0} (ht : t ≤ hz n) :
    Measurable[filt ι n] fun f : PS ι => f.1 t :=
  (measurable_pi_apply (⟨t, ht⟩ : Iic (hz n))).comp (comap_measurable (rest n))

omit [Fintype ι] in
theorem iSup_filt : ⨆ n, filt ι n = (inferInstance : MeasurableSpace (PS ι)) := by
  refine le_antisymm (iSup_le fun n => (filt ι).le n) ?_
  have e : (inferInstance : MeasurableSpace (PS ι)) = MeasurableSpace.comap Subtype.val
      (⨆ t : ℝ≥0, MeasurableSpace.comap (fun g : ℝ≥0 → ℝ × (ι → ℝ) => g t) inferInstance) := rfl
  refine e.le.trans ?_
  rw [MeasurableSpace.comap_iSup]
  refine iSup_le fun t => ?_
  obtain ⟨n, hn⟩ := exists_nat_ge t
  refine le_trans ?_ (le_iSup _ n)
  rw [MeasurableSpace.comap_comp]
  exact (measurable_ev (hn.trans le_self_add)).comap_le

/-- The logarithm of the density as a functional of the path. -/
def lg (k : ℝ) (ρ ρ' : ι → ℝ) (t : ℝ≥0) (f : PS ι) : ℝ := lgM k ρ ρ' f.W f.V t

theorem measurable_joint (n : ℕ) :
    @Measurable (ℝ × PS ι) _ (@Prod.instMeasurableSpace _ _ _ (filt ι n)) _
      fun p => p.2.1 (min p.1.toNNReal (hz n)) := by
  let _ : MeasurableSpace (PS ι) := filt ι n
  exact measurable_uncurry_of_continuous_of_measurable (u := fun (s : ℝ) (f : PS ι) =>
    f.1 (min s.toNNReal (hz n))) (fun f => f.2.comp (continuous_real_toNNReal.min continuous_const))
    fun s => measurable_ev (min_le_right _ _)

omit [Fintype ι] in
theorem measurable_rate (ρ ρ' : ι → ℝ) (i : ι) :
    Measurable fun s : ℝ × (ι → ℝ) => (vel ρ ρ' s).2 i := by
  unfold vel
  by_cases h : ρ i = ρ' i
  · simp only [h, ite_true]; exact measurable_const
  · simp only [h, ite_false]; fun_prop

theorem measurable_pot (k : ℝ) (ρ ρ' : ι → ℝ) :
    Measurable fun p : (ι → ℝ) × (ℝ × (ι → ℝ)) => pot k ρ ρ' p.1 p.2 := by
  unfold pot
  fun_prop

theorem measurable_lg (k : ℝ) (ρ ρ' : ι → ℝ) {n : ℕ} {t : ℝ≥0} (ht : t ≤ hz n) :
    Measurable[filt ι n] (lg k ρ ρ' t) := by
  have hj := measurable_joint (ι := ι) n
  let _ : MeasurableSpace (PS ι) := filt ι n
  refine (measurable_pot k ρ ρ').comp (Measurable.prodMk (Measurable.of_eval fun i => ?_)
    (measurable_ev ht))
  have e : (fun f : PS ι => acc ρ ρ' f.W f.V t i) = fun f => ∫ s in Ioc (0 : ℝ) t,
      (vel ρ ρ' (f.1 (min s.toNNReal (hz n)))).2 i := funext fun f => by
    unfold acc
    rw [intervalIntegral.integral_of_le t.coe_nonneg]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    have : s.toNNReal ≤ hz n := (Real.toNNReal_le_iff_le_coe.2 hs.2).trans ht
    simp only [min_eq_left this]
    rfl
  show Measurable fun f : PS ι => acc ρ ρ' f.W f.V t i
  rw [e]
  exact (((measurable_rate ρ ρ' i).comp hj).stronglyMeasurable.integral_prod_left').measurable

end PS

/-! ### Exhaustion of the regular states -/

/-- A continuous function, nonnegative on a compact set of regular states. -/
def Ff (ρ ρ' : ι → ℝ) (j : ℕ) (s : ℝ × (ι → ℝ)) : ℝ :=
  min (distCompl (Reg ρ ρ') s - 1 / (j + 1)) ((j + 1) - ‖s‖)

theorem continuous_Ff (ρ ρ' : ι → ℝ) (j : ℕ) : Continuous (Ff ρ ρ' j) :=
  ((continuous_distCompl _).sub continuous_const).min (continuous_const.sub continuous_norm)

theorem Ff_sub (ρ ρ' : ι → ℝ) (j : ℕ) : {s | 0 ≤ Ff ρ ρ' j s} ⊆ Reg ρ ρ' := fun s hs => by
  have h1 : 0 ≤ distCompl (Reg ρ ρ') s - 1 / (j + 1) := (le_min_iff.1 hs).1
  exact mem_of_pos_distCompl (lt_of_lt_of_le (by positivity) (sub_nonneg.1 h1))

theorem isCompact_Ff (ρ ρ' : ι → ℝ) (j : ℕ) : IsCompact {s | 0 ≤ Ff ρ ρ' j s} := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_le continuous_const (continuous_Ff _ _ _))
    ((Metric.isBounded_closedBall (x := (0 : ℝ × (ι → ℝ))) (r := j + 1)).subset fun s hs => ?_)
  rw [Metric.mem_closedBall, dist_zero_right]
  exact sub_nonneg.1 (le_min_iff.1 hs).2

theorem Ff_lt (ρ ρ' : ι → ℝ) (j : ℕ) (s : ℝ × (ι → ℝ)) : Ff ρ ρ' j s < Ff ρ ρ' (j + 1) s := by
  have h : (1 : ℝ) / ((j + 1 : ℕ) + 1) < 1 / (j + 1) := by
    apply one_div_lt_one_div_of_lt (by positivity)
    push_cast; linarith
  refine lt_min ((min_le_left _ _).trans_lt ?_) ((min_le_right _ _).trans_lt ?_)
  · linarith
  · push_cast; linarith

theorem Ff_mono (ρ ρ' : ι → ℝ) (s : ℝ × (ι → ℝ)) : StrictMono fun j => Ff ρ ρ' j s :=
  strictMono_nat_of_lt_succ fun j => Ff_lt ρ ρ' j s

/-- A regular state is reached by the exhaustion. -/
theorem exists_Ff {ρ ρ' : ι → ℝ} {s : ℝ × (ι → ℝ)} (hs : s ∈ Reg ρ ρ') : ∃ j, 0 < Ff ρ ρ' j s := by
  have h1 := pos_distCompl (isOpen_Reg ρ ρ') hs
  obtain ⟨a, ha⟩ := exists_nat_one_div_lt h1
  obtain ⟨b, hb⟩ := exists_nat_ge ‖s‖
  refine ⟨max a b, lt_min (sub_pos.2 (lt_of_le_of_lt ?_ ha)) (sub_pos.2 ?_)⟩
  · apply one_div_le_one_div_of_le (by positivity)
    have : (a : ℝ) ≤ (max a b : ℕ) := by exact_mod_cast le_max_left a b
    linarith
  · have : (b : ℝ) ≤ (max a b : ℕ) := by exact_mod_cast le_max_right a b
    linarith

namespace PS

/-- The paths that stay in the `j`-th compact set up to time `hz n`. -/
def inF (ρ ρ' : ι → ℝ) (j n : ℕ) : Set (PS ι) := {f | ∀ t : ℝ≥0, t ≤ hz n → 0 ≤ Ff ρ ρ' j (f.1 t)}

/-- The paths with regular states up to time `hz n`. -/
def inR (ρ ρ' : ι → ℝ) (n : ℕ) : Set (PS ι) := {f | ∀ t : ℝ≥0, t ≤ hz n → f.1 t ∈ Reg ρ ρ'}

theorem inF_mono (ρ ρ' : ι → ℝ) (n : ℕ) : Monotone fun j => inF ρ ρ' j n := fun _ _ hij f hf t ht =>
  (hf t ht).trans ((Ff_mono ρ ρ' (f.1 t)).monotone hij)

theorem iUnion_inF (ρ ρ' : ι → ℝ) (n : ℕ) : ⋃ j, inF ρ ρ' j n = inR ρ ρ' n := by
  refine Subset.antisymm (iUnion_subset fun j f hf t ht => Ff_sub ρ ρ' j (hf t ht)) fun f hf => ?_
  have hc : IsCompact (Icc (0 : ℝ≥0) (hz n)) := isCompact_Icc
  obtain ⟨j, hj⟩ := hc.elim_directed_cover (fun j => {t | 0 < Ff ρ ρ' j (f.1 t)})
    (fun j => isOpen_lt continuous_const ((continuous_Ff ρ ρ' j).comp f.2))
    (fun t ht => mem_iUnion.2 (exists_Ff (hf t ht.2)))
    (directed_of_isDirected_le fun i j hij t ht =>
      lt_of_lt_of_le ht ((Ff_mono ρ ρ' (f.1 t)).monotone hij))
  exact mem_iUnion.2 ⟨j, fun t ht => (hj ⟨zero_le, ht⟩).le⟩

theorem measurableSet_inF (ρ ρ' : ι → ℝ) (j n : ℕ) :
    MeasurableSet[filt ι n] (inF ρ ρ' j n) := by
  have e : inF ρ ρ' j n = ⋂ q : ℚ, {f | 0 ≤ Ff ρ ρ' j (f.1 (min (q : ℝ).toNNReal (hz n)))} := by
    refine Subset.antisymm (fun f hf => mem_iInter.2 fun q => hf _ (min_le_right _ _))
      fun f hf t ht => ?_
    have hcl : IsClosed {x : ℝ | 0 ≤ Ff ρ ρ' j (f.1 (min x.toNNReal (hz n)))} :=
      isClosed_le continuous_const ((continuous_Ff ρ ρ' j).comp
        (f.2.comp (continuous_real_toNNReal.min continuous_const)))
    have h : closure (range ((↑) : ℚ → ℝ)) ⊆ {x : ℝ | 0 ≤ Ff ρ ρ' j (f.1 (min x.toNNReal (hz n)))} :=
      closure_minimal (range_subset_iff.2 fun q => mem_iInter.1 hf q) hcl
    rw [Rat.isDenseEmbedding_coe_real.dense.closure_eq] at h
    have := h (mem_univ (t : ℝ))
    simpa only [mem_ofPred_eq, Real.toNNReal_coe, min_eq_left ht] using this
  rw [e]
  exact MeasurableSet.iInter fun q => measurableSet_le measurable_const
    ((continuous_Ff ρ ρ' j).measurable.comp (measurable_ev (min_le_right _ _)))

theorem measurableSet_inR (ρ ρ' : ι → ℝ) (n : ℕ) : MeasurableSet[filt ι n] (inR ρ ρ' n) := by
  rw [← iUnion_inF]
  exact MeasurableSet.iUnion fun j => measurableSet_inF ρ ρ' j n

end PS

end IGBlueprint.Lib.N7_2Fin
