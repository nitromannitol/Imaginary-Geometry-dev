import MoTWeld.LabelReading
import IGBlueprint.Lib.N9_3_StripInterior
import IGBlueprint.Lib.N8_2ArcCharts

/-!
# The choice of enumeration, medians and labels is measurable

`pick r n` is the `n`-th occupied entry of the chain `r`. `choice γ W d h` is the sequence of labelled beads which belongs to a list `d` of components
of the slit plane with the field `h`. `measurable_choice`: it is measurable in the data, on a measurable set where the charts are continuous.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.Weld.Labelled

open MoT.Anc

/-- The `n`-th occupied entry. -/
def pick (r : RawChain HField) (n : ℕ) : ℕ := Nat.nth (fun m => (r m).isSome) n

/-- The translation which centers the entry `m`. -/
def cent (γ : ℝ) (r : RawChain HField) (m : ℕ) : ℝ := Disk.med (areaLimit γ (st γ (fieldAt r m)))

/-- **The labelled beads of a list.** -/
def choice (γ W : ℝ) (d : CutData) (h : PlaneField) : BeadSequence := fun n =>
  (fac γ W * reads γ W d.out (pick d.out n), slitBead γ (d.piece (pick d.out n)) h (cent γ d.out (pick d.out n)))

/-- A bead without meaning. -/
def noBead : QuantumBead := ⟨∅, fun _ => pole, 0, fun _ _ => 0⟩

/-- The field of the bead of an entry is the centered strip field. -/
theorem slitBead_field {γ : ℝ} {d : CutData} {h : PlaneField} {m : ℕ} (hf : fieldAt d.out m = chg γ hWin (localCoord (d.piece m).F) h) (τ : ℝ) :
    (slitBead γ (d.piece m) h τ).field = tr τ (st γ (fieldAt d.out m)) := by
  rw [hf, tr_eq γ]; rfl

theorem slitBead_center {γ : ℝ} {d : CutData} {h : PlaneField} {m : ℕ} (hf : fieldAt d.out m = chg γ hWin (localCoord (d.piece m).F) h) :
    (slitBead γ (d.piece m) h (cent γ d.out m)).field = centerDiskAtMedian γ (st γ (fieldAt d.out m)) := by
  rw [slitBead_field hf, center_tr]; rfl

/-! ## Measurability of a choice -/

section general

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

theorem measurable_at {p : X → ℕ} (hp : Measurable p) {f : ℕ → X → Y} (hf : ∀ m, Measurable (f m)) : Measurable fun x => f (p x) x := by
  intro A hA
  have e : (fun x => f (p x) x) ⁻¹' A = ⋃ m, p ⁻¹' {m} ∩ f m ⁻¹' A := by
    ext x; simp
  rw [e]
  exact MeasurableSet.iUnion fun m => (hp (measurableSet_singleton m)).inter (hf m hA)

open Classical in
theorem measurable_on {G : Set X} (hG : MeasurableSet G) {f g : X → Y} (hg : Measurable g) (y : Y) (e : ∀ x ∈ G, f x = g x) :
    Measurable fun x => if x ∈ G then f x else y := by
  have h : (fun x => if x ∈ G then f x else y) = fun x => if x ∈ G then g x else y := by
    funext x
    by_cases hx : x ∈ G
    · rw [ite_eq_left hx, ite_eq_left hx, e x hx]
    · rw [ite_eq_right hx, ite_eq_right hx]
  rw [h]
  exact Measurable.ite hG hg measurable_const

end general

theorem measurable_cnt (k : ℕ) : Measurable fun r : RawChain HField => Nat.count (fun m => (r m).isSome) k := by
  induction k with
  | zero => simp only [Nat.count_zero]; exact measurable_const
  | succ k ih =>
    simp only [Nat.count_succ]
    exact ih.add (Measurable.ite (measurableSet_occ k) measurable_const measurable_const)

theorem pick_iff {r : RawChain HField} (hr : {m | (r m).isSome}.Infinite) (n k : ℕ) :
    pick r n = k ↔ (r k).isSome ∧ Nat.count (fun m => (r m).isSome) k = n := by
  constructor
  · rintro rfl
    exact ⟨Nat.nth_mem_of_infinite hr n, Nat.count_nth_of_infinite hr n⟩
  · rintro ⟨h1, h2⟩
    rw [← h2]
    exact Nat.nth_count (p := fun m => (r m).isSome = true) h1

open Classical in
theorem measurable_pick {X : Type} [MeasurableSpace X] {G : Set X} (hG : MeasurableSet G) {out : X → RawChain HField} (ho : Measurable out)
    (hi : ∀ x ∈ G, {m | (out x m).isSome}.Infinite) (n : ℕ) : Measurable fun x => if x ∈ G then pick (out x) n else 0 := by
  refine measurable_to_countable' fun k => ?_
  have e : (fun x => if x ∈ G then pick (out x) n else 0) ⁻¹' {k} =
      (G ∩ (out ⁻¹' ({r | (r k).isSome} ∩ (fun r => Nat.count (fun m => (r m).isSome) k) ⁻¹' {n}))) ∪ (Gᶜ ∩ {_x | 0 = k}) := by
    ext x
    by_cases hx : x ∈ G
    · simp only [mem_preimage, hx, ite_true, mem_singleton_iff, mem_union, mem_inter_iff, mem_compl_iff, not_true, false_and, or_false, true_and]
      exact pick_iff (hi x hx) n k
    · simp only [mem_preimage, hx, ite_false, mem_singleton_iff, mem_union, mem_inter_iff, mem_compl_iff, not_false_eq_true, false_and, false_or, true_and]
      rfl
  rw [e]
  exact (hG.inter (ho ((measurableSet_occ k).inter (measurable_cnt k (measurableSet_singleton n))))).union (hG.compl.inter (MeasurableSet.const _))

/-- The point `e^{v+t}` is in the closed half-plane for all `t` or for none. -/
theorem exp_mem (v : ℂ) : (∀ t : ℝ, pt (Complex.exp (v + t)) ∈ closure half) ∨ ∀ t : ℝ, pt (Complex.exp (v + t)) ∉ closure half := by
  have him : ∀ t : ℝ, (Complex.exp (v + t)).im = Real.exp (v.re + t) * Real.sin v.im := fun t => by simp [Complex.exp_im]
  by_cases h : 0 ≤ Real.sin v.im
  · left; intro t
    exact Lib.N9_3.pt_mem_closure_half (by rw [him]; exact mul_nonneg (Real.exp_pos _).le h)
  · right; intro t ht
    rcases Lib.N8_2Arc.closure_half_cases ht with h1 | ⟨z, h1, h2⟩
    · exact OnePoint.coe_ne_infty _ h1
    · rw [← OnePoint.coe_injective h1, him] at h2
      exact absurd h2 (not_le.2 (mul_neg_of_pos_of_neg (Real.exp_pos _) (not_le.1 h)))

theorem cont_pt : Continuous (pt : ℂ → Sph) := OnePoint.continuous_coe

open Classical in
/-- **The choice is measurable**, on a measurable set `G` of samples with continuous charts and banks. -/
theorem measurable_choice {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (W : ℝ) {X : Type} [MeasurableSpace X] {G : Set X} (hG : MeasurableSet G)
    {d : X → CutData} {h : X → PlaneField} (hout : Measurable fun x => (d x).out) (hF : ∀ m y, Measurable fun x => ((d x).piece m).F y)
    (hu : ∀ m s y, 0 < y → Measurable fun x => ((d x).piece m).u s y) (hi : ∀ x ∈ G, {m | ((d x).out m).isSome}.Infinite)
    (cF : ∀ x ∈ G, ∀ m, ((d x).out m).isSome → ContinuousOn ((d x).piece m).F (closure half))
    (cp : ∀ x ∈ G, ∀ m, ((d x).out m).isSome → ∀ y ∉ closure half, ((d x).piece m).F y = pole)
    (cu : ∀ x ∈ G, ∀ m, ((d x).out m).isSome → ∀ s, ContinuousOn (((d x).piece m).u s) (Ioi 0))
    (hf : ∀ x ∈ G, ∀ m, ((d x).out m).isSome → fieldAt (d x).out m = chg γ hWin (localCoord ((d x).piece m).F) (h x)) :
    Measurable fun x => if x ∈ G then choice γ W (d x) (h x) else fun _ => (0, noBead) := by
  have : BorelSpace Sph := ⟨rfl⟩
  have ha : Measurable (areaLimit (U := quantumStrip) γ) := ((n76_1 γ hγ).1.2.1 quantumStrip).2.2.2.1
  refine measurable_pi_iff.2 fun n => ?_
  let p : X → ℕ := fun x => if x ∈ G then pick (d x).out n else 0
  have hp : Measurable p := measurable_pick hG hout hi n
  have pG : ∀ x ∈ G, p x = pick (d x).out n := fun x hx => ite_eq_left hx
  have po : ∀ x ∈ G, ((d x).out (p x)).isSome := fun x hx => by
    rw [pG x hx]; exact Nat.nth_mem_of_infinite (hi x hx) n
  let T : X → ℝ := fun x => cent γ (d x).out (p x)
  have hT : Measurable T := measurable_at hp fun m =>
    Disk.measurable_med.comp (ha.comp ((measurable_st γ).comp ((measurable_fieldAt m).comp hout)))
  have occ : ∀ m, MeasurableSet {x | x ∈ G ∧ ((d x).out m).isSome} := fun m => hG.inter (hout (measurableSet_occ m))
  have e : (fun x => (if x ∈ G then choice γ W (d x) (h x) else fun _ => (0, noBead)) n) = fun x =>
      (if x ∈ G then (choice γ W (d x) (h x) n).1 else 0, if x ∈ G then (choice γ W (d x) (h x) n).2 else noBead) := by
    funext x; split_ifs <;> rfl
  rw [e]
  refine Measurable.prodMk ?_ (measurable_comap_iff.2 ?_)
  · refine measurable_on hG (g := fun x => fac γ W * reads γ W (d x).out (p x)) ?_ 0 fun x hx => by rw [pG x hx]; rfl
    exact (measurable_at hp fun m => (measurable_reads hγ W m).comp hout).const_mul _
  have e2 : ((fun b : QuantumBead => (b.strip, b.field, b.bank)) ∘ fun x => if x ∈ G then (choice γ W (d x) (h x) n).2 else noBead) = fun x =>
      (if x ∈ G then (choice γ W (d x) (h x) n).2.strip else fun _ => pole, if x ∈ G then (choice γ W (d x) (h x) n).2.field else 0,
        if x ∈ G then (choice γ W (d x) (h x) n).2.bank else fun _ _ => 0) := by
    funext x
    by_cases hx : x ∈ G
    · simp only [Function.comp_apply, hx, ite_true]
    · simp only [Function.comp_apply, hx, ite_false]; rfl
  rw [e2]
  refine Measurable.prodMk (measurable_pi_iff.2 fun y => ?_) (Measurable.prodMk ?_ (measurable_pi_iff.2 fun s => measurable_pi_iff.2 fun y => ?_))
  · -- the strip chart
    let Φ : ℕ → ℝ → X → Sph := fun m t x => if x ∈ G ∧ ((d x).out m).isSome then ((d x).piece m).F (pt (Complex.exp (value y + t))) else pole
    have hΦ : ∀ m, Measurable (Function.uncurry (Φ m)) := fun m => by
      refine measurable_uncurry_of_continuous_of_measurable (fun x => ?_) fun t => ?_
      · by_cases hx : x ∈ G ∧ ((d x).out m).isSome
        · have e3 : (fun t => Φ m t x) = fun t : ℝ => ((d x).piece m).F (pt (Complex.exp (value y + t))) := funext fun t => ite_eq_left hx
          rw [e3]
          rcases exp_mem (value y) with h1 | h1
          · exact (cF x hx.1 m hx.2).comp_continuous (cont_pt.comp (by fun_prop)) h1
          · simp only [cp x hx.1 m hx.2 _ (h1 _)]; exact continuous_const
        · have e3 : (fun t => Φ m t x) = fun _ => pole := funext fun t => ite_eq_right hx
          rw [e3]; exact continuous_const
      · exact Measurable.ite (occ m) (hF m _) measurable_const
    have e3 : (fun x => (if x ∈ G then (choice γ W (d x) (h x) n).2.strip else fun _ => pole) y) = fun x =>
        if x ∈ G then (choice γ W (d x) (h x) n).2.strip y else pole := by funext x; split_ifs <;> rfl
    rw [e3]
    refine measurable_on hG (g := fun x => Φ (p x) (T x) x) (measurable_at hp fun m => (hΦ m).comp (hT.prodMk measurable_id)) pole fun x hx => ?_
    have e4 : Φ (p x) (T x) x = ((d x).piece (p x)).F (pt (Complex.exp (value y + T x))) := ite_eq_left ⟨hx, po x hx⟩
    rw [e4]
    simp only [T, pG x hx]; rfl
  · -- the field
    refine measurable_on hG (g := fun x => centerDiskAtMedian γ (st γ (fieldAt (d x).out (p x))))
      (measurable_at hp fun m => (Disk.measurable_center hγ).comp ((measurable_st γ).comp ((measurable_fieldAt m).comp hout))) 0 fun x hx => ?_
    have := hf x hx _ (po x hx)
    rw [pG x hx] at this ⊢
    exact slitBead_center this
  · -- the banks
    let Φ : ℕ → ℝ → X → ℝ := fun m t x => if x ∈ G ∧ ((d x).out m).isSome then ((d x).piece m).u s (Real.exp (t + s.sign * y)) else 0
    have hΦ : ∀ m, Measurable (Function.uncurry (Φ m)) := fun m => by
      refine measurable_uncurry_of_continuous_of_measurable (fun x => ?_) fun t => ?_
      · by_cases hx : x ∈ G ∧ ((d x).out m).isSome
        · have e3 : (fun t => Φ m t x) = fun t : ℝ => ((d x).piece m).u s (Real.exp (t + s.sign * y)) := funext fun t => ite_eq_left hx
          rw [e3]
          exact (cu x hx.1 m hx.2 s).comp_continuous (by fun_prop) fun t => Real.exp_pos _
        · have e3 : (fun t => Φ m t x) = fun _ => 0 := funext fun t => ite_eq_right hx
          rw [e3]; exact continuous_const
      · exact Measurable.ite (occ m) (hu m s _ (Real.exp_pos _)) measurable_const
    have e3 : (fun x => (if x ∈ G then (choice γ W (d x) (h x) n).2.bank else fun _ _ => 0) s y) = fun x =>
        if x ∈ G then (choice γ W (d x) (h x) n).2.bank s y else 0 := by funext x; split_ifs <;> rfl
    rw [e3]
    refine measurable_on hG (g := fun x => Φ (p x) (T x) x) (measurable_at hp fun m => (hΦ m).comp (hT.prodMk measurable_id)) 0 fun x hx => ?_
    have e4 : Φ (p x) (T x) x = ((d x).piece (p x)).u s (Real.exp (T x + s.sign * y)) := ite_eq_left ⟨hx, po x hx⟩
    rw [e4]
    simp only [T, pG x hx]; rfl

end MoT.Weld.Labelled
