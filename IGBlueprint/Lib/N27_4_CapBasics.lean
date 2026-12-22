import IGBlueprint.Lib.N26_2Base
import IGBlueprint.Lib.N17_2Moves
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.PathMeasurable
import IGBlueprint.S27OrderData
import IGBlueprint.Lib.N1_1Aut
import IGBlueprint.Lib.N17_2Window
import IGBlueprint.Lib.N74_1Circle
import InteractingSLE.Foundations.Loewner.HullKernel

/-!
# Node 27.4: elementary facts for the local caps

The frontier of the exterior of a filled compact set lies on the compact set, a selector with countable
range is measurable, and the position of a boundary passage is continuous and injective before the pole.
Infima of random sets of rational times and values at the first index with a property are measurable.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

/-- Inside the half-plane the frontier of the exterior of the filling of a compact set `K` lies on `K`. -/
theorem frontier_compl_fillH_inter_H_subset_compact {K : Set ℂ} (hKc : IsCompact K) :
    frontier (H \ InteractingSLE.fillH K) ∩ H ⊆ K := by
  rintro z ⟨⟨hcl, hnot⟩, hzH⟩
  by_contra hzK
  have hopen : IsOpen (H \ K) := N1_1.isOpen_H.sdiff hKc.isClosed
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hopen z ⟨hzH, hzK⟩
  obtain ⟨w, hwU, hwd⟩ := Metric.mem_closure_iff.1 hcl r hr
  have hwb : w ∈ Metric.ball z r := by
    rw [Metric.mem_ball, dist_comm]
    exact hwd
  have hK : closure K = K := hKc.isClosed.closure_eq
  have hoff : Metric.ball z r ⊆ QuantumZipper.H \ closure K := by
    rw [hK]
    exact hball
  refine hnot (mem_interior.2 ⟨Metric.ball z r, fun u hu => ⟨(hball hu).1, fun huF => ?_⟩,
    Metric.isOpen_ball, Metric.mem_ball_self hr⟩)
  refine hwU.2 ⟨hwU.1, Or.inr ?_⟩
  have he : connectedComponentIn (QuantumZipper.H \ closure K) u =
      connectedComponentIn (QuantumZipper.H \ closure K) w :=
    connectedComponentIn_eq
      ((convex_ball z r).isPreconnected.subset_connectedComponentIn hu hoff hwb)
  rw [← he]
  exact huF.2.resolve_left (hoff hu).2

/-- A family of measurable maps selected by a measurable index with countable range is measurable. -/
theorem measurable_of_countable_range_comp {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α] {f : Ω → α} {g : α → Ω → β}
    (hf : Measurable f) (hct : (Set.range f).Countable) (hg : ∀ a ∈ Set.range f, Measurable (g a)) :
    Measurable fun ω => g (f ω) ω := by
  intro S hS
  have heq : (fun ω => g (f ω) ω) ⁻¹' S = ⋃ a ∈ Set.range f, (f ⁻¹' {a}) ∩ (g a ⁻¹' S) := by
    ext ω
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff]
    exact ⟨fun h => ⟨f ω, mem_range_self ω, rfl, h⟩, fun ⟨a, _, ha, h⟩ => ha ▸ h⟩
  rw [heq]
  exact MeasurableSet.biUnion hct fun a ha => (hf (measurableSet_singleton a)).inter (hg a ha hS)

/-- Before the pole the position of a boundary passage is continuous. -/
theorem continuousOn_boundaryPassage_pos {k θ : ℝ} {c : Curve}
    (hfin : ∀ t ∈ Ico (0 : ℝ) 1, c.run t ≠ pole) :
    ContinuousOn (boundaryPassage k θ c).pos (Ico 0 1) := fun t ht => by
  have hcv : ContinuousAt value (c.run t) := by
    rw [← N74_1Full.pt_value (hfin t ht)]
    exact N74_1Full.continuousAt_value' _
  exact hcv.comp_continuousWithinAt (N17_2Window.continuous_run c).continuousWithinAt

/-- The position of the boundary passage of a simple curve is injective before the pole. -/
theorem injOn_boundaryPassage_pos {k θ : ℝ} {c : Curve}
    (hsimp : c.Simple) (hfin : ∀ t ∈ Ico (0 : ℝ) 1, c.run t ≠ pole) :
    InjOn (boundaryPassage k θ c).pos (Ico 0 1) := fun s hs t ht he => by
  have he' : c.run s = c.run t :=
    (N74_1Full.pt_value (hfin s hs)).symm.trans ((congrArg pt he).trans (N74_1Full.pt_value (hfin t ht)))
  exact hsimp ⟨hs.1, hs.2.le⟩ ⟨ht.1, ht.2.le⟩ he'

/-! ### Measurability of hitting times and of first-index selections -/

theorem mset_and {Ω : Type*} [MeasurableSpace Ω] {P Q : Ω → Prop} (hP : MeasurableSet {w | P w})
    (hQ : MeasurableSet {w | Q w}) : MeasurableSet {w | P w ∧ Q w} :=
  hP.inter hQ

theorem mset_exists {Ω : Type*} [MeasurableSpace Ω] {ι : Sort*} [Countable ι] {P : ι → Ω → Prop}
    (h : ∀ i, MeasurableSet {w | P i w}) : MeasurableSet {w | ∃ i, P i w} := by
  have he : {w | ∃ i, P i w} = ⋃ i, {w | P i w} := by
    ext w
    simp only [mem_iUnion, mem_setOf_eq]
  rw [he]
  exact MeasurableSet.iUnion h

theorem mset_forall {Ω : Type*} [MeasurableSpace Ω] {ι : Sort*} [Countable ι] {P : ι → Ω → Prop}
    (h : ∀ i, MeasurableSet {w | P i w}) : MeasurableSet {w | ∀ i, P i w} := by
  have he : {w | ∀ i, P i w} = ⋂ i, {w | P i w} := by
    ext w
    simp only [mem_iInter, mem_setOf_eq]
  rw [he]
  exact MeasurableSet.iInter h

theorem mset_imp {Ω : Type*} [MeasurableSpace Ω] {P Q : Ω → Prop} (hP : MeasurableSet {w | P w})
    (hQ : MeasurableSet {w | Q w}) : MeasurableSet {w | P w → Q w} := by
  have he : {w | P w → Q w} = {w | P w}ᶜ ∪ {w | Q w} := by
    ext w
    simp only [mem_union, mem_compl_iff, mem_setOf_eq]
    exact imp_iff_not_or
  rw [he]
  exact hP.compl.union hQ

/-- The value at the first index with a property, with a default if there is none. -/
theorem measurable_dite_find {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β] {P : ℕ → Ω → Prop}
    {f : ℕ → Ω → β} {d : β} {i₁ : ∀ w, DecidablePred fun n => P n w} {i₂ : ∀ w, Decidable (∃ n, P n w)}
    (hP : ∀ n, MeasurableSet {w | P n w}) (hf : ∀ n, Measurable (f n)) :
    Measurable fun w => if hx : ∃ n, P n w then f (Nat.find hx) w else d := by
  intro S hS
  have he : (fun w => if hx : ∃ n, P n w then f (Nat.find hx) w else d) ⁻¹' S =
      (⋃ l : ℕ, ({w | P l w} ∩ ⋂ i : ℕ, {w | i < l → ¬ P i w}) ∩ f l ⁻¹' S) ∪
        ({w | ∃ n, P n w}ᶜ ∩ {_w | d ∈ S}) := by
    ext w
    simp only [mem_preimage, mem_union, mem_iUnion, mem_inter_iff, mem_iInter, mem_compl_iff, mem_setOf_eq]
    by_cases hx : ∃ n, P n w
    · rw [dif_pos hx]
      constructor
      · intro h
        exact Or.inl ⟨Nat.find hx, ⟨Nat.find_spec hx, fun i hi => Nat.find_min hx hi⟩, h⟩
      · rintro (⟨l, ⟨hl, hmin⟩, h⟩ | ⟨h, _⟩)
        · have hle : Nat.find hx = l :=
            le_antisymm (Nat.find_min' hx hl) (not_lt.1 fun hlt => hmin _ hlt (Nat.find_spec hx))
          rw [hle]
          exact h
        · exact (h hx).elim
    · rw [dif_neg hx]
      constructor
      · intro h
        exact Or.inr ⟨hx, h⟩
      · rintro (⟨l, ⟨hl, _⟩, _⟩ | ⟨_, h⟩)
        · exact (hx ⟨l, hl⟩).elim
        · exact h
  rw [he]
  refine (MeasurableSet.iUnion fun l => ((hP l).inter ?_).inter (hf l hS)).union
    ((mset_exists hP).compl.inter (MeasurableSet.const _))
  exact MeasurableSet.iInter fun i => mset_imp (MeasurableSet.const _) (hP i).compl

theorem le_sInf_insert_one {lo : ℝ} {S : Set ℝ} (h1 : lo ≤ 1) (h : ∀ b ∈ S, lo ≤ b) :
    lo ≤ sInf (insert (1 : ℝ) S) := by
  refine le_csInf (insert_nonempty _ _) ?_
  rintro b (rfl | hb)
  · exact h1
  · exact h b hb

theorem bddBelow_insert_one {lo : ℝ} {S : Set ℝ} (h1 : lo ≤ 1) (h : ∀ b ∈ S, lo ≤ b) :
    BddBelow (insert (1 : ℝ) S) := by
  refine ⟨lo, ?_⟩
  rintro b (rfl | hb)
  · exact h1
  · exact h b hb

theorem sInf_insert_one_le {lo : ℝ} {S : Set ℝ} (h1 : lo ≤ 1) (h : ∀ b ∈ S, lo ≤ b) :
    sInf (insert (1 : ℝ) S) ≤ 1 :=
  csInf_le (bddBelow_insert_one h1 h) (mem_insert _ _)

/-- The infimum of a random set of rational times, with the value `1` if the set is empty. -/
theorem measurable_sInf_insert_one {Ω : Type*} [MeasurableSpace Ω] {B : Ω → ℝ → Prop} {lo : Ω → ℝ}
    (h1 : ∀ w, lo w ≤ 1) (hlo : ∀ w b, B w b → lo w ≤ b) (hq : ∀ w b, B w b → ∃ q : ℚ, (q : ℝ) = b)
    (hm : ∀ q : ℚ, MeasurableSet {w | B w (q : ℝ)}) :
    Measurable fun w => sInf (insert (1 : ℝ) {b : ℝ | B w b}) := by
  have hbd : ∀ w, BddBelow (insert (1 : ℝ) {b : ℝ | B w b}) := fun w =>
    bddBelow_insert_one (h1 w) fun b hb => hlo w b hb
  refine measurable_of_Iio fun a => ?_
  have he : (fun w => sInf (insert (1 : ℝ) {b : ℝ | B w b})) ⁻¹' Iio a =
      {_w | (1 : ℝ) < a} ∪ ⋃ q : ℚ, {_w | (q : ℝ) < a} ∩ {w | B w (q : ℝ)} := by
    ext w
    simp only [mem_preimage, mem_Iio, mem_union, mem_iUnion, mem_inter_iff, mem_setOf_eq]
    constructor
    · intro h
      obtain ⟨b, hb, hba⟩ := exists_lt_of_csInf_lt (insert_nonempty _ _) h
      rcases hb with hb1 | hb
      · exact Or.inl (hb1 ▸ hba)
      · obtain ⟨q, rfl⟩ := hq w b hb
        exact Or.inr ⟨q, hba, hb⟩
    · rintro (h | ⟨q, h2, h3⟩)
      · exact (csInf_le (hbd w) (mem_insert _ _)).trans_lt h
      · exact (csInf_le (hbd w) (mem_insert_of_mem _ h3)).trans_lt h2
  rw [he]
  exact (MeasurableSet.const _).union
    (MeasurableSet.iUnion fun q => (MeasurableSet.const _).inter (hm q))

/-- The spherical distance is jointly measurable. -/
theorem measurable_sdist_prod : Measurable fun p : Sph × Sph => IGBlueprint.sdist p.1 p.2 := by
  haveI : SecondCountableTopology Sph := CurveBorel.sph_secondCountable
  haveI : BorelSpace Sph := PathMeasurable.sph_borel
  exact N17_2Moves.continuous_sdist.measurable

/-- The spherical distance of two continuous points is continuous. -/
theorem continuous_sdist_comp {X : Type*} [TopologicalSpace X] {f g : X → Sph} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun x => IGBlueprint.sdist (f x) (g x) := by
  have h := N17_2Moves.continuous_sdist.comp (hf.prodMk hg)
  exact h

/-- The spherical distance of two measurable points is measurable. -/
theorem measurable_sdist_comp {Ω : Type*} [MeasurableSpace Ω] {f g : Ω → Sph} (hf : Measurable f)
    (hg : Measurable g) : Measurable fun w => IGBlueprint.sdist (f w) (g w) := by
  have h := measurable_sdist_prod.comp (hf.prodMk hg)
  exact h

/-! ### Arguments and elementary points -/

theorem argOf_inv_neg {x : ℝ} {z : ℂ} (h : ArgOf x z) : ArgOf (-x) z⁻¹ := by
  have hc : cis (-x) * cis x = 1 := by
    unfold cis
    rw [← Complex.exp_add]
    push_cast
    ring_nf
    exact Complex.exp_zero
  have hc' : cis (-x) = (cis x)⁻¹ := eq_inv_of_mul_eq_one_left hc
  refine ⟨inv_ne_zero h.1, ?_⟩
  rw [norm_inv, Complex.ofReal_inv, hc', ← mul_inv, ← h.2]

theorem argOf_ofReal_pos {r : ℝ} (hr : 0 < r) : ArgOf 0 (r : ℂ) := by
  refine ⟨Complex.ofReal_ne_zero.2 hr.ne', ?_⟩
  rw [Complex.norm_real, Real.norm_of_nonneg hr.le]
  simp [cis]

theorem argOf_arg {z : ℂ} (hz : z ≠ 0) : ArgOf z.arg z :=
  ⟨hz, (Complex.norm_mul_exp_arg_mul_I z).symm⟩

theorem ne_neg_I_of_mem_H {z : ℂ} (hz : z ∈ H) : z ≠ -Complex.I := by
  rintro rfl
  have h : (0 : ℝ) < (-Complex.I).im := hz
  rw [Complex.neg_im, Complex.I_im] at h
  linarith

theorem scale_unscale {q a x : ℂ} (hq : q ≠ 0) : q * ((a - x) / q) + x = a := by
  rw [mul_div_assoc', mul_div_cancel_left₀ _ hq, sub_add_cancel]

theorem mem_points_hCap {ρ : ℝ} {z : ℂ} : z ∈ points (hCap ρ) ↔ z ∈ halfDisk ρ := by
  change z ∈ interior (halfDisk ρ) ↔ z ∈ halfDisk ρ
  rw [(N26_2.isOpen_halfDisk ρ).interior_eq]

theorem closure_H_inter_ball_subset {ρ : ℝ} : closure H ∩ Metric.ball 0 ρ ⊆ closure (halfDisk ρ) := by
  intro z hz
  have h : z ∈ closure (Metric.ball (0 : ℂ) ρ ∩ H) := Metric.isOpen_ball.inter_closure ⟨hz.2, hz.1⟩
  rw [inter_comm] at h
  exact h

end IGBlueprint.Lib.N27_4
