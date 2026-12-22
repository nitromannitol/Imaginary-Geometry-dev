import IGBlueprint.Lib.N19_1RepComp
import IGBlueprint.Lib.N19_2Ker
import IGBlueprint.Lib.N4_5ZV

/-!
# Node 19.1, repaired: the split as a measurable function of the arc

`split S A`: the image under `S` of the arc `A` and of the components of its complement, listed by a dense sequence of
the half-plane. `measurable_split`: it is a measurable function of the arc.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal Classical

namespace IGBlueprint.Lib.N19_1Rep

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N19_2 (dfn dfn_le)

attribute [-instance] curveTopology

theorem pt_inj : Function.Injective pt := OnePoint.coe_injective

/-- A dense sequence of the half-plane. -/
def zs (n : ℕ) : ℂ :=
  haveI : Nonempty H := ⟨⟨Complex.I, by show 0 < Complex.I.im; simp⟩⟩
  (TopologicalSpace.denseSeq H n : ℂ)

theorem zs_mem (n : ℕ) : zs n ∈ H := Subtype.property _

theorem exists_zs {V : Set ℂ} (hV : IsOpen V) (hne : V.Nonempty) (hs : V ⊆ H) : ∃ n, zs n ∈ V := by
  have : Nonempty H := ⟨⟨Complex.I, by show 0 < Complex.I.im; simp⟩⟩
  obtain ⟨v, hv⟩ := hne
  obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq H).exists_mem_open (hV.preimage continuous_subtype_val)
    ⟨⟨v, hs hv⟩, hv⟩
  exact ⟨n, hn⟩

/-- The component of the point `zs n`. -/
def cmp (A : Curve) (n : ℕ) : Region := pt '' connectedComponentIn (H \ A.finiteTrace) (zs n)

theorem cmp_eq (A : Curve) (n : ℕ) : cmp A n = connectedComponentIn (half \ A.trace) (pt (zs n)) := by
  rw [cmp, half_diff, HydroTrack.pt_image_connectedComponentIn]

/-- A point of the ray, with infinity at the end. -/
def emb (t : ℝ≥0∞) : Sph := if t = ⊤ then pole else realPt t.toReal

/-- The component of `zs n` reaches the domain of the future. -/
def Ft (A : Curve) (n : ℕ) : Prop := At A (pt (zs n)) (-1/2)

/-- `zs n` is the first point of the sequence in its component. -/
def Act (A : Curve) (n : ℕ) : Prop := pt (zs n) ∉ A.trace ∧ ∀ m < n, pt (zs m) ∉ cmp A n

def hi (A : Curve) (n : ℕ) : ℝ≥0∞ := ⨆ q : ℚ, if 0 < q ∧ At A (pt (zs n)) q then ENNReal.ofReal q else 0
def lo (A : Curve) (n : ℕ) : ℝ≥0∞ := ⨅ q : ℚ, if 0 < q ∧ At A (pt (zs n)) q then ENNReal.ofReal q else ⊤

/-- The chamber of the component of `zs n`. -/
def cel (A : Curve) (n : ℕ) : Chamber :=
  if Ft A n then ⟨cmp A n, pt 0, realPt (-1)⟩ else ⟨cmp A n, emb (hi A n), emb (lo A n)⟩

/-- The order of the traversals. -/
def Ear (A : Curve) (i j : ℕ) : Prop := (¬ Ft A i ∧ Ft A j) ∨ (¬ Ft A i ∧ ¬ Ft A j ∧ hi A j ≤ lo A i)

/-- **The split of the arc.** -/
def split (S : SphereMap) (A : Curve) : WideSplit :=
  ⟨A.map S, ⟨fun n => decide (Act A n), fun n => (cel A n).image S, fun i j => decide (Ear A i j)⟩,
    fun n => decide (¬ Ft A n)⟩

/-! ### Measurability -/

theorem meas_miss {K : Set Sph} (hK : IsClosed K) : MeasurableSet {A : Curve | Disjoint A.trace K} :=
  N6_3Fin.measurableSet_miss hK

theorem meas_comp {K : Set ℂ} (hK : IsCompact K) (x : ℂ) :
    MeasurableSet {A : Curve | K ⊆ connectedComponentIn (H \ A.finiteTrace) x} :=
  N4_5ZV.measurableSet_compact_subset_component hK x

theorem meas_mem (n : ℕ) (z : ℂ) : MeasurableSet {A : Curve | pt z ∈ cmp A n} := by
  have e : {A : Curve | pt z ∈ cmp A n} = {A | {z} ⊆ connectedComponentIn (H \ A.finiteTrace) (zs n)} := by
    ext A
    show pt z ∈ pt '' _ ↔ {z} ⊆ connectedComponentIn (H \ A.finiteTrace) (zs n)
    rw [singleton_subset_iff]
    exact (pt_inj).mem_set_image
  rw [e]; exact meas_comp isCompact_singleton _

theorem meas_at (n : ℕ) (q : ℝ) : MeasurableSet {A : Curve | At A (pt (zs n)) q} := by
  have e : {A : Curve | At A (pt (zs n)) q} = ⋃ m : ℕ,
      {A | Disjoint A.trace (above q '' Icc (0 : ℝ) (1 / ((m : ℝ) + 1)))} ∩
        {A | above q (1 / ((m : ℝ) + 1)) ∈ cmp A n} := by
    ext A
    simp only [mem_iUnion]
    refine exists_congr fun m => and_congr ?_ ?_
    · show _ ↔ Disjoint _ _
      rw [disjoint_comm, disjoint_left]
      exact ⟨fun h => by rintro _ ⟨t, ht, rfl⟩; exact h t ht, fun h t ht => h ⟨t, ht, rfl⟩⟩
    · show _ ↔ above q _ ∈ cmp A n
      rw [cmp_eq]
  rw [e]
  exact MeasurableSet.iUnion fun m => (meas_miss (isCompact_Icc.image (cont_above q)).isClosed).inter (meas_mem n _)

theorem meas_act (n : ℕ) : MeasurableSet {A : Curve | Act A n} := by
  have e : {A : Curve | Act A n} = {A | Disjoint A.trace {pt (zs n)}} ∩ ⋂ m : ℕ, ⋂ _ : m < n, {A | pt (zs m) ∈ cmp A n}ᶜ := by
    ext A
    simp only [mem_inter_iff, mem_iInter, mem_compl_iff]
    refine and_congr ?_ Iff.rfl
    show _ ↔ Disjoint _ _
    rw [disjoint_singleton_right]
  rw [e]
  exact (meas_miss isClosed_singleton).inter (MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ => (meas_mem n _).compl)

theorem meas_hi (n : ℕ) : Measurable fun A => hi A n :=
  Measurable.iSup fun q => Measurable.ite ((MeasurableSet.const _).inter (meas_at n q)) measurable_const measurable_const

theorem meas_lo (n : ℕ) : Measurable fun A => lo A n :=
  Measurable.iInf fun q => Measurable.ite ((MeasurableSet.const _).inter (meas_at n q)) measurable_const measurable_const

theorem meas_emb : Measurable emb :=
  haveI := PathMeasurable.sph_borel
  Measurable.ite (measurableSet_singleton _) measurable_const
    (N8_1Fin.continuous_realPt.measurable.comp ENNReal.measurable_toReal)

theorem image_ne {S : Sph ≃ₜ Sph} (A : Curve) (n : ℕ) : S pole ∉ S '' cmp A n := by
  rintro ⟨_, ⟨z, -, rfl⟩, h⟩
  exact OnePoint.coe_ne_infty _ (S.injective h)

theorem meas_dfn (S : Sph ≃ₜ Sph) (n : ℕ) (z : Sph) : Measurable fun A : Curve => dfn (S '' cmp A n) z := by
  refine measurable_of_Ioi fun r => ?_
  set B : ℝ → Set Sph := fun q => {u | sdist z u ≤ q} with hB
  have hBc : ∀ q, IsClosed (B q) := fun q => isClosed_le (N19_2.continuous_sdist_right z) continuous_const
  have e : (fun A : Curve => dfn (S '' cmp A n) z) ⁻¹' Ioi r =
      ⋃ q : ℚ, ⋃ _ : r < q, {A | S ⁻¹' B q ⊆ cmp A n} := by
    ext A
    simp only [mem_preimage, mem_Ioi, mem_iUnion, exists_prop]
    constructor
    · intro h
      obtain ⟨q, h1, h2⟩ := exists_rat_btwn h
      refine ⟨q, h1, fun u hu => ?_⟩
      by_contra hn
      have h3 : S u ∈ (S '' cmp A n)ᶜ := fun hm => hn ((S.injective.mem_set_image).1 hm)
      have h4 : sdist z (S u) ≤ q := hu
      exact absurd (h2.trans_le (dfn_le h3)) (not_lt.2 h4)
    · rintro ⟨q, h1, h2⟩
      refine h1.trans_le (le_csInf ⟨_, S pole, image_ne A n, rfl⟩ ?_)
      rintro _ ⟨u, hu, rfl⟩
      by_contra hn
      have h3 : S.symm u ∈ S ⁻¹' B q := by
        show sdist z (S (S.symm u)) ≤ q
        rw [S.apply_symm_apply]; exact (not_le.1 hn).le
      exact hu ⟨_, h2 h3, S.apply_symm_apply u⟩
  rw [e]
  refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun _ => ?_
  by_cases hp : pole ∈ S ⁻¹' B q
  · have : {A : Curve | S ⁻¹' B q ⊆ cmp A n} = ∅ := eq_empty_iff_forall_notMem.2 fun A hA => by
      obtain ⟨w, -, hw⟩ := hA hp
      exact OnePoint.coe_ne_infty _ hw
    rw [this]; exact MeasurableSet.empty
  · have hc : pt '' (pt ⁻¹' (S ⁻¹' B q)) = S ⁻¹' B q := image_preimage_eq_of_subset fun u hu => by
      induction u using OnePoint.rec with
      | infty => exact absurd hu hp
      | coe u => exact ⟨u, rfl⟩
    have hk : IsCompact (pt ⁻¹' (S ⁻¹' B q)) := by
      refine OnePoint.isOpenEmbedding_coe.isInducing.isCompact_iff.2 ?_
      have h1 : IsCompact (pt '' (pt ⁻¹' (S ⁻¹' B q))) := by
        rw [hc]; exact ((hBc q).preimage S.continuous).isCompact
      exact h1
    have : {A : Curve | S ⁻¹' B q ⊆ cmp A n} =
        {A | pt ⁻¹' (S ⁻¹' B q) ⊆ connectedComponentIn (H \ A.finiteTrace) (zs n)} := by
      ext A
      show S ⁻¹' B q ⊆ pt '' _ ↔ pt ⁻¹' (S ⁻¹' B q) ⊆ _
      conv_lhs => rw [← hc]
      exact image_subset_image_iff pt_inj
    rw [this]; exact meas_comp hk _

theorem meas_chamber {Ω : Type} [MeasurableSpace Ω] {F : Ω → Chamber} (h1 : ∀ z, Measurable fun ω => dfn (F ω).U z)
    (h2 : Measurable fun ω => (F ω).enter) (h3 : Measurable fun ω => (F ω).leave) (h4 : ∀ ω, IsOpen (F ω).U)
    (h5 : ∀ ω, (F ω).U ≠ univ) : Measurable F := by
  refine measurable_comap_iff.2 ?_
  refine Measurable.prodMk (measurable_pi_iff.2 h1) (h2.prodMk (h3.prodMk (Measurable.prodMk ?_ ?_)))
  · have : (fun ω => decide (IsOpen (F ω).U)) = fun _ => true := funext fun ω => decide_eq_true (h4 ω)
    show Measurable fun ω => decide (IsOpen (F ω).U)
    rw [this]; exact measurable_const
  · have : (fun ω => decide ((F ω).U = univ)) = fun _ => false := funext fun ω => decide_eq_false (h5 ω)
    show Measurable fun ω => decide ((F ω).U = univ)
    rw [this]; exact measurable_const

theorem cmp_open (A : Curve) (n : ℕ) : IsOpen (cmp A n) := by
  rw [cmp_eq]; exact (open_off A).connectedComponentIn

theorem cel_U (A : Curve) (n : ℕ) : (cel A n).U = cmp A n := by unfold cel; split_ifs <;> rfl

theorem meas_cel (S : Sph ≃ₜ Sph) (n : ℕ) : Measurable fun A => (cel A n).image S := by
  have := PathMeasurable.sph_borel
  have hS := S.continuous.measurable
  have e1 : (fun A => ((cel A n).image S).enter) = fun A => if Ft A n then S (pt 0) else S (emb (hi A n)) := by
    funext A; show S (cel A n).enter = _; unfold cel; split_ifs <;> rfl
  have e2 : (fun A => ((cel A n).image S).leave) = fun A => if Ft A n then S (realPt (-1)) else S (emb (lo A n)) := by
    funext A; show S (cel A n).leave = _; unfold cel; split_ifs <;> rfl
  have e3 : ∀ A, ((cel A n).image S).U = S '' cmp A n := fun A => by show S '' (cel A n).U = _; rw [cel_U]
  refine meas_chamber (fun z => ?_) ?_ ?_ (fun A => ?_) fun A => ?_
  · simp_rw [e3]; exact meas_dfn S n z
  · rw [e1]; exact Measurable.ite (meas_at n _) measurable_const (hS.comp (meas_emb.comp (meas_hi n)))
  · rw [e2]; exact Measurable.ite (meas_at n _) measurable_const (hS.comp (meas_emb.comp (meas_lo n)))
  · rw [e3]; exact S.isOpenMap _ (cmp_open A n)
  · rw [e3]; exact fun h => image_ne (S := S) A n (h ▸ mem_univ _)

theorem meas_dec {Ω : Type} [MeasurableSpace Ω] {p : Ω → Prop} [∀ ω, Decidable (p ω)] (h : MeasurableSet {ω | p ω}) :
    Measurable fun ω => decide (p ω) := by
  have : (fun ω => decide (p ω)) = fun ω => if p ω then true else false := by
    funext ω; by_cases hp : p ω <;> simp [hp]
  rw [this]; exact Measurable.ite h measurable_const measurable_const

/-- **The split is a measurable function of the arc.** -/
theorem measurable_split (S : Sph ≃ₜ Sph) : Measurable (split S) := by
  have hf : ∀ n, MeasurableSet {A : Curve | Ft A n} := fun n => meas_at n _
  refine measurable_comap_iff.2 (Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_))
  · exact N61_1.measurable_cmap S.continuous
  · refine measurable_comap_iff.2 (Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_))
    · exact measurable_pi_iff.2 fun n => meas_dec (meas_act n)
    · exact measurable_pi_iff.2 fun n => meas_cel S n
    · refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => meas_dec ?_
      exact ((hf i).compl.inter (hf j)).union ((hf i).compl.inter ((hf j).compl.inter
        (measurableSet_le (meas_hi j) (meas_lo i))))
  · refine measurable_pi_iff.2 fun n => ?_
    exact meas_dec (hf n).compl

end IGBlueprint.Lib.N19_1Rep
