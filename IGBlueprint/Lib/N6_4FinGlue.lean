import IGBlueprint.Lib.N6_4FinCleft
import IGBlueprint.Lib.N6_4FinHold
import IGBlueprint.Lib.StrongMarkovPrefix

/-!
# Node 6.4: replacing the law in one disk

* `join_pi`: a product measure is the image of the product of one factor and the product of the rest.
* `glue_same`: two holders with the same pieces give the same pasted curve.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace IGBlueprint.Lib.N6_4Fin
open IGBlueprint N6_6Region N5_3Fin

/-! ### One factor of a product -/

section product

variable {ι S Y : Type}

/-- Insert the coordinate `i₀`. The other coordinates are labelled by `S`. -/
def joinE (i₀ : ι) (e : S ≃ {i : ι // i ≠ i₀}) (x : Y × (S → Y)) (i : ι) : Y :=
  if h : i = i₀ then x.1 else x.2 (e.symm ⟨i, h⟩)

variable {i₀ : ι} {e : S ≃ {i : ι // i ≠ i₀}}

theorem joinE_self (x : Y × (S → Y)) : joinE i₀ e x i₀ = x.1 := dite_eq_left rfl

theorem joinE_other (x : Y × (S → Y)) (s : S) : joinE i₀ e x (e s).1 = x.2 s := by
  unfold joinE
  rw [dite_eq_right (e s).2]
  exact congrArg x.2 (e.symm_apply_apply s)

theorem measurable_joinE [MeasurableSpace Y] : Measurable (joinE (Y := Y) i₀ e) := by
  refine measurable_pi_iff.2 fun i => ?_
  by_cases h : i = i₀
  · subst h
    have : (fun x : Y × (S → Y) => joinE i e x i) = Prod.fst := funext fun x => joinE_self x
    rw [this]
    exact measurable_fst
  · have : (fun x : Y × (S → Y) => joinE i₀ e x i) = fun x => x.2 (e.symm ⟨i, h⟩) :=
      funext fun x => dite_eq_right h
    rw [this]
    exact (measurable_pi_apply _).comp measurable_snd

theorem join_pi [MeasurableSpace Y] (μ : ι → Measure Y) [∀ i, IsProbabilityMeasure (μ i)] :
    ((μ i₀).prod (Measure.infinitePi fun s : S => μ (e s).1)).map (joinE i₀ e) =
      Measure.infinitePi μ := by
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  have hs : MeasurableSet (Set.pi (s : Set ι) t) :=
    MeasurableSet.pi s.countable_toSet fun i _ => ht i
  rw [Measure.map_apply measurable_joinE hs]
  set s' : Finset S := (s.subtype (· ≠ i₀)).map e.symm.toEmbedding with hs'
  have hmem : ∀ x : S, x ∈ s' ↔ (e x).1 ∈ s := fun x => by
    rw [hs', Finset.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
    · intro h
      exact ⟨e x, Finset.mem_subtype.2 h, e.symm_apply_apply x⟩
  set A : Set Y := if i₀ ∈ s then t i₀ else univ with hA
  have hAm : MeasurableSet A := by rw [hA]; split_ifs; exacts [ht _, MeasurableSet.univ]
  have hpre : joinE i₀ e ⁻¹' Set.pi (s : Set ι) t = A ×ˢ Set.pi (s' : Set S) fun x => t (e x).1 := by
    ext x
    constructor
    · intro h
      refine ⟨?_, fun y hy => ?_⟩
      · rw [hA]
        split_ifs with h0
        · have := h i₀ h0
          rwa [joinE_self] at this
        · trivial
      · have := h (e y).1 ((hmem y).1 hy)
        rwa [joinE_other] at this
    · rintro ⟨h1, h2⟩ i hi
      by_cases h : i = i₀
      · subst h
        rw [hA, ite_eq_left (show i ∈ s from hi)] at h1
        rwa [joinE_self]
      · have h3 : ((e (e.symm ⟨i, h⟩)).1 : ι) = i := by rw [e.apply_symm_apply]
        have h4 := h2 (e.symm ⟨i, h⟩) ((hmem _).2 (by rw [h3]; exact hi))
        rw [← joinE_other (i₀ := i₀) (e := e) x, h3] at h4
        change _ ∈ t (e (e.symm ⟨i, h⟩)).1 at h4
        rwa [h3] at h4
  rw [hpre, Measure.prod_prod, Measure.infinitePi_pi _ fun x _ => ht _, hs', Finset.prod_map]
  have h1 : ∏ x ∈ s.subtype (· ≠ i₀), μ (e (e.symm.toEmbedding x)).1 (t (e (e.symm.toEmbedding x)).1) =
      ∏ i ∈ s with i ≠ i₀, μ i (t i) := by
    rw [← Finset.prod_subtype_eq_prod_filter]
    refine Finset.prod_congr rfl fun x _ => ?_
    show μ (e (e.symm x)).1 (t (e (e.symm x)).1) = _
    rw [e.apply_symm_apply]
  rw [h1]
  by_cases h0 : i₀ ∈ s
  · rw [hA, ite_eq_left h0, Finset.filter_ne', Finset.mul_prod_erase s (fun i => μ i (t i)) h0]
  · rw [hA, ite_eq_right h0, measure_univ, one_mul, Finset.filter_ne',
      Finset.erase_eq_of_notMem h0]

end product

/-! ### The same pieces give the same curve -/

variable {σ : Side} {c d : Curve}

theorem piece_trace (hc : Good c) {Y : Disks σ c → Curve} (hY : ∀ i, Piece c i (Y i))
    (i : Disks σ c) : (Y i).trace ⊆ (pastedPath hc hY).trace := by
  obtain ⟨hp, hs, hd⟩ := rep_info i
  have h := in_pasted hc hY hp hs
  rw [show diskOf hp hs = i from Subtype.ext hd] at h
  rw [h, pasted_trace]
  exact image_mono (Icc_subset_Icc hp.1 hp.2.2.1)

theorem between_self {y : Curve} (hy : Good y) : y.between y.start y.finish = y := by
  have h0 : y.firstTime {y.start} = 0 := clk_run hy ⟨le_rfl, zero_le_one⟩
  have h1 : y.firstTime {y.finish} = 1 := clk_run hy ⟨zero_le_one, le_rfl⟩
  show y.part (y.firstTime {y.start}) (y.firstTime {y.finish}) = y
  rw [h0, h1]
  exact StrongMarkov.part_zero_one' y

theorem glue_same (hc : Good c) (hd : Good d) (hn : noRealInterval c σ)
    {Y : Disks σ c → Curve} {Y' : Disks σ d → Curve} (hY : ∀ i, Piece c i (Y i))
    (hY' : ∀ j, Piece d j (Y' j)) (hr : ∀ i, ∃ j, Y i = Y' j) :
    glue hc Y = glue hd Y' := by
  rw [glue_eq hc hY, glue_eq hd hY']
  have h1 := pasted' hc hn hY
  have g1 : Good (pastedPath hc hY) := ⟨pasted_simple hc hY, pasted_chord hc hY⟩
  have g2 : Good (pastedPath hd hY') := ⟨pasted_simple hd hY', pasted_chord hd hY'⟩
  have hsub : (pastedPath hc hY).trace ⊆ (pastedPath hd hY').trace := by
    refine h1.2.2.2.2.2.trans (closure_minimal ?_ (N9_8.isClosed_trace _))
    refine iUnion₂_subset fun p hp => ?_
    rw [between_pasted hc hY hp.1 hp.2]
    obtain ⟨j, hj⟩ := hr (diskOf hp.1 hp.2)
    rw [hj]
    exact piece_trace hd hY' j
  have e0 : (pastedPath hc hY).start = (pastedPath hd hY').start := g1.2.1.trans g2.2.1.symm
  have e1 : (pastedPath hc hY).finish = (pastedPath hd hY').finish := g1.2.2.1.trans g2.2.2.1.symm
  have h2 := N3_2.between_simple g2.1 g1.1 hsub (by
    rw [e0, e1]
    refine ⟨N9_8.run_mem_trace _ 0, N9_8.run_mem_trace _ 1, ?_⟩
    have a0 : (pastedPath hd hY').firstTime {(pastedPath hd hY').start} = 0 :=
      clk_run g2 ⟨le_rfl, zero_le_one⟩
    have a1 : (pastedPath hd hY').firstTime {(pastedPath hd hY').finish} = 1 :=
      clk_run g2 ⟨zero_le_one, le_rfl⟩
    rw [a0, a1]
    exact zero_le_one)
  rw [← h2, e0, e1]
  exact between_self g2

end IGBlueprint.Lib.N6_4Fin
