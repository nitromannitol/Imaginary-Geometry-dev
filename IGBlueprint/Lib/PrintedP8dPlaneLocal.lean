import IGBlueprint.Lib.PrintedP5Local
import IGBlueprint.Lib.PrintedP5PlaneMix
import IGBlueprint.Lib.N29_16FinMap
import IGBlueprint.Lib.N46_1ReadoutArms
import IGBlueprint.Lib.N22_1MarkovCore

/-! The stopped line in the whole plane, as a set read from the field modulo `r` and the phase. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical unitInterval

namespace IGBlueprint.PrintedIV

open IGBlueprint IGBlueprint.PrintedP5
open IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_12Fin
open IGBlueprint.Lib.N46_2Fin IGBlueprint.Lib.N4_3Rep

namespace PlaneLocal

/-! ### Representatives of fields modulo a period -/

section Rep

variable {O : Window}

lemma shift_shift (g : Fld O) (a b : ℝ) : shift (shift g a) b = shift g (a + b) := by
  refine DFunLike.ext _ _ fun φ => ?_
  rw [N25_2Pin.shift_apply, N25_2Pin.shift_apply, N25_2Pin.shift_apply]
  ring

lemma reduce_shift (r : ℝ) (g : Fld O) (k : ℤ) : reduceField r (shift g (k * r)) = reduceField r g :=
  (Quot.sound (r := fieldCongr r) ⟨k, rfl⟩).symm

lemma reduce_restrict {O : Window} (r : ℝ) (k : Fld (⊤ : Window)) (c : ℝ) (m : ℤ) (w : Fld (⊤ : Window))
    (hw : w = shift (shift k c) (m * r)) :
    reduceField r (restrictField O w) = reduceField r (shift (restrictField O k) c) := by
  subst hw
  rw [N25_2.restrictField_shift, N25_2.restrictField_shift]
  exact reduce_shift _ _ _

lemma aemeas_of_pair {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β] {P : Measure Ω}
    (F : α → ℝ → β) (hF : Measurable fun y : α × ℝ => F y.1 y.2) (a : Ω → α) (b : Ω → ℝ)
    (h : AEMeasurable (fun x => (a x, b x)) P) : AEMeasurable (fun x => F (a x) (b x)) P :=
  hF.comp_aemeasurable h

/-- The representative is a shift by an integer multiple of the period. -/
lemma rep_shift {r : ℝ} (hr : 0 < r) (g : Fld O) : ∃ m : ℤ, (reduceField r g).rep = shift g (m * r) := by
  by_cases hO : (points O).Nonempty
  · exact ⟨_, N25_2Pin.rep_reduce hO hr g⟩
  · refine ⟨0, DFunLike.ext _ _ fun ψ => ?_⟩
    have h0 : ψ = 0 := by
      ext x
      by_contra hx
      exact hO ⟨x, ψ.tsupport_subset (subset_tsupport _ hx)⟩
    rw [h0, map_zero, map_zero]

lemma measurable_pin {r : ℝ} (hr : 0 < r) : Measurable fun k : Fld O => (reduceField r k).rep := by
  by_cases hO : (points O).Nonempty
  · haveI : Fact (points O).Nonempty := ⟨hO⟩
    exact (N21_2Fin.measurable_rep hr).comp (N22_1Fin.measurable_reduceField _)
  · haveI : Subsingleton (Fld O) := ⟨fun f g => DFunLike.ext _ _ fun ψ => by
      have h0 : ψ = 0 := by
        ext x
        by_contra hx
        exact hO ⟨x, ψ.tsupport_subset (subset_tsupport _ hx)⟩
      rw [h0, map_zero, map_zero]⟩
    exact measurable_of_subsingleton_codomain _

lemma measurable_shift' : Measurable fun y : Fld O × ℝ => shift y.1 y.2 := by
  refine LQGMetric.measurable_distOn_iff.2 fun φ => ?_
  have h : (fun y : Fld O × ℝ => (shift y.1 y.2 : Fld O) φ) = fun y => y.1 φ + y.2 * mass φ :=
    funext fun y => N25_2Pin.shift_apply _ _ _
  rw [h]
  exact ((LQGMetric.measurable_distOn_apply φ).comp measurable_fst).add (measurable_snd.mul_const _)

end Rep

/-! ### The same line in one field -/

/-- A continuation at a shifted angle is a continuation in the shifted field. -/
lemma continuation_shift {p : Seed} {a : OffRay} {u : ℂ} {v c : ℝ} {h : Fld (⊤ : Window)} (n : ℤ)
    (ha : a.continuation p u (v + c) h) : a.continuation p u v (shift h (c + n * (sd p.q).r)) := by
  have key : ∀ (d : TravelDisk), d.allowed (⊤ : Window) → ∀ (w : ℂ) (l : Sheet),
      d.read p w v l (shift h (c + n * (sd p.q).r)) = d.read p w (v + c) l h := by
    intro d hd w l
    rw [N29_16Fin.read_shift hd, ← add_assoc, N29_16Fin.read_period]
  refine ⟨ha.1, fun d hd hw l h1 h2 h3 => ?_, fun t ht => ?_⟩
  · rw [key d hd]
    exact ha.2.1 d hd hw l h1 h2 h3
  · obtain ⟨d, l, z, hd, h1, h2, h3, h4, s, r, i, j, h5, h6, h7, h8, h9, h10, h11, h12⟩ := ha.2.2 t ht
    refine ⟨d, l, z, hd, h1, h2, h3, h4, s, r, i, j, h5, h6, h7, h8, h9, h10, h11, ?_⟩
    rw [key d hd]
    exact h12

/-- Two continuations in one good field are one line. -/
lemma same_line {p : Seed} {F : WPField (sd p.q).r → PlaneRay} {φ v : ℝ} {w u : ℂ} {hk : flowing p.q}
    {hG : PlaneGraph (sd p.q)} (hv : φ * (sd p.q).σ = v) {g : Fld (⊤ : Window)}
    (hg : Gh hk hG F φ w g) {a a' : OffRay} (ha : a.continuation p u v g) (ha' : a'.continuation p u v g) :
    (∀ q : ℚ, a.sample q = a'.sample q) ∧ ∀ t : ℝ, 0 ≤ t →
      (∃ t' : ℝ, 0 ≤ t' ∧ a'.size t' = a.size t) ∧ offStopped a' (a.size t) = offStopped a (a.size t) := by
  have H : Alike p (⊤ : Window) g g := by
    refine ⟨0, DFunLike.ext _ _ fun ψ => ?_⟩
    rw [N25_2Pin.shift_apply]
    simp
  have Aa := arcy_of_cont ha
  have Aa' := arcy_of_cont ha'
  have fol : ∀ (b b' : OffRay), b.continuation p u v g → b'.continuation p u v g → ∀ B : ℝ, 0 < B →
      ∃ τ : ℝ → ℝ, τ 0 = 0 ∧ Fol b.u b'.u 0 B τ := fun b b' hb hb' B hB =>
    follow_alike hv H le_rfl hg hg hb hb' hB (fun t _ => by
      exact Set.mem_univ _)
  have some_of : ∀ (b b' : OffRay), b.continuation p u v g → b'.continuation p u v g → ∀ (q : ℚ),
      (∃ t : ℝ, 0 ≤ t ∧ b.size t = q) → b'.sample q = b.sample q := by
    rintro b b' hb hb' q ⟨t, ht, htq⟩
    have Ab := arcy_of_cont hb
    have Ab' := arcy_of_cont hb'
    obtain ⟨τ, h0, hτ⟩ := fol b b' hb hb' (t + 1) (by linarith)
    refine sample_fol Ab Ab' (by linarith) h0 hτ ?_
    rw [← htq]
    exact (size_lt Ab ht (lt_add_one t)).le
  refine ⟨fun q => ?_, fun t ht => ?_⟩
  · by_cases h1 : ∃ t : ℝ, 0 ≤ t ∧ a.size t = q
    · exact (some_of a a' ha ha' q h1).symm
    by_cases h2 : ∃ t : ℝ, 0 ≤ t ∧ a'.size t = q
    · exact some_of a' a ha' ha q h2
    unfold OffRay.sample
    rw [ite_eq_right h1, ite_eq_right h2]
  · obtain ⟨τ, h0, hτ⟩ := fol a a' ha ha' (t + 1) (by linarith)
    have htm : t ∈ Icc 0 (t + 1) := ⟨ht, (lt_add_one t).le⟩
    exact ⟨⟨τ t, fol_nonneg h0 hτ htm, size_fol Aa.1 Aa'.1 h0 hτ htm⟩, stopped_fol Aa Aa' h0 hτ htm⟩

/-! ### Sizes -/

lemma size_zero' (a : OffRay) (ha : Continuous a.u) : a.size 0 = 0 := by
  have h := N46_1.size_scale a ha one_pos (0 : I)
  rw [show ((0 : I) : ℝ) = 0 from rfl, mul_zero, clock_zero] at h
  exact h

/-- The sizes reached by a line are those below some size at a whole time. -/
lemma reach_iff (a : OffRay) (ha : Arcy a) {T : ℝ} (hT : 0 ≤ T) :
    (∃ t : ℝ, 0 ≤ t ∧ a.size t = T) ↔ ∃ n : ℕ, T ≤ a.size n := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨n, hn⟩ := exists_nat_gt t
    exact ⟨n, (size_lt ha ht hn).le⟩
  · rintro ⟨n, hn⟩
    rcases Nat.eq_zero_or_pos n with rfl | h0
    · refine ⟨0, le_rfl, le_antisymm ?_ ?_⟩
      · rw [size_zero' a ha.1]; exact hT
      · simpa using hn
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 h0
    have hc : ContinuousOn a.size (Icc 0 (n : ℝ)) := by
      refine ContinuousOn.congr (f := fun t => Curve.clock (N46_1.armRaw a ha.1 n)
        (projIcc 0 1 zero_le_one (t / n))) ?_ fun t ht => ?_
      · exact ((continuous_clock _).comp
          (continuous_projIcc.comp (continuous_id.div_const (n : ℝ)))).continuousOn
      · have h1 : t / n ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg ht.1 hn0.le, (div_le_one hn0).2 ht.2⟩
        change a.size t = Curve.clock (N46_1.armRaw a ha.1 n) (projIcc 0 1 zero_le_one (t / n))
        rw [← N46_1.size_scale a ha.1 hn0, projIcc_of_mem zero_le_one h1]
        show a.size t = a.size (n * (t / n))
        rw [mul_div_cancel₀ t hn0.ne']
    obtain ⟨t, ht, h⟩ := intermediate_value_Icc hn0.le hc
      (show T ∈ Icc (a.size 0) (a.size n) from ⟨by rwa [size_zero' a ha.1], hn⟩)
    exact ⟨t, ht.1, h⟩

/-! ### Measurable readings of a line -/

def smp (a : OffRay) (q : ℚ) : Option Curve :=
  if h : pathOf a ∈ {y : Pt | Arcy (rayOf y)} then (rayOf (⟨pathOf a, h⟩ : Good).1).sample q else none

lemma measurable_smp (q : ℚ) : Measurable fun a : OffRay => smp a q := by
  unfold smp
  refine Measurable.dite (s := pathOf ⁻¹' {y : Pt | Arcy (rayOf y)})
    (f := fun y => (rayOf (⟨pathOf y.1, y.2⟩ : Good).1).sample q) (g := fun _ => none) ?_
    measurable_const (measurable_pathOf measurable_arcy)
  exact (measurable_sample q).comp
    ((measurable_pathOf.comp measurable_subtype_coe).subtype_mk (h := fun y => y.2))

lemma smp_eq {a : OffRay} (ha : Arcy a) (q : ℚ) : smp a q = a.sample q := by
  have h : pathOf a ∈ {y : Pt | Arcy (rayOf y)} := by
    show Arcy (rayOf (pathOf a))
    rw [pathOf_ray ha.1]; exact ha
  unfold smp
  rw [dite_eq_left h]
  show (rayOf (pathOf a)).sample q = _
  rw [pathOf_ray ha.1]

def sz (a : OffRay) (t : ℝ) : ℝ := (rayOf (pathOf a)).size t

lemma sz_eq {a : OffRay} (ha : Continuous a.u) (t : ℝ) : sz a t = a.size t := by
  unfold sz
  rw [pathOf_ray ha]

lemma measurable_sz {X : Type} [MeasurableSpace X] {a : X → OffRay} (ha : Measurable a) {T : X → ℝ}
    (hT : Measurable T) : Measurable fun x => sz (a x) (T x) := by
  unfold sz
  exact (measurable_size.comp ((measurable_pathOf.comp ha).prodMk hT) :)

lemma measurableSet_arcy : MeasurableSet {a : OffRay | Arcy a} := by
  have h0 : Measurable fun a : OffRay => (a.u, decide (Continuous a.u)) := Measurable.of_comap_le le_rfl
  have h1 : MeasurableSet {a : OffRay | Continuous a.u} := by
    have e : {a : OffRay | Continuous a.u} =
        (fun a : OffRay => (a.u, decide (Continuous a.u)).2) ⁻¹' {true} := by
      ext a; simp
    rw [e]
    exact (measurable_snd.comp h0) (measurableSet_singleton true)
  have e : {a : OffRay | Arcy a} = {a | Continuous a.u} ∩ pathOf ⁻¹' {y : Pt | Arcy (rayOf y)} := by
    ext a
    constructor
    · intro h
      refine ⟨h.1, ?_⟩
      show Arcy (rayOf (pathOf a))
      rw [pathOf_ray h.1]; exact h
    · rintro ⟨h, h'⟩
      change Arcy (rayOf (pathOf a)) at h'
      rwa [pathOf_ray h] at h'
  rw [e]
  exact h1.inter (measurable_pathOf measurable_arcy)

lemma measurableSet_optEq {X : Type} [MeasurableSpace X] {f g : X → Option Curve} (hf : Measurable f)
    (hg : Measurable g) : MeasurableSet {x | f x = g x} := by
  have hn : MeasurableSet ({none} : Set (Option Curve)) :=
    MeasurableSpace.measurableSet_generateFrom (Or.inl rfl)
  have hget : Measurable fun o : Option Curve => o.getD default := by
    intro B hB
    have hs : MeasurableSet ((some : Curve → Option Curve) '' B) :=
      MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨B, hB, rfl⟩)
    by_cases h0 : (default : Curve) ∈ B
    · have e : (fun o : Option Curve => o.getD default) ⁻¹' B = some '' B ∪ {none} := by
        ext o; cases o <;> simp [h0]
      rw [e]; exact hs.union hn
    · have e : (fun o : Option Curve => o.getD default) ⁻¹' B = some '' B := by
        ext o; cases o <;> simp [h0]
      rw [e]; exact hs
  have e : {x | f x = g x} =
      {x | (f x).getD default = (g x).getD default} ∩ {x | f x ∈ ({none} : Set (Option Curve)) ↔
        g x ∈ ({none} : Set (Option Curve))} := by
    ext x
    show f x = g x ↔ (f x).getD default = (g x).getD default ∧ (f x = none ↔ g x = none)
    cases f x <;> cases g x <;> simp
  rw [e]
  exact (measurableSet_eq_fun (hget.comp hf) (hget.comp hg)).inter
    (measurableSet_setOf.2 ((measurableSet_setOf.1 (hf hn)).iff (measurableSet_setOf.1 (hg hn))))

/-- The stopped line, for a measurable family of lines which almost surely reach the size. -/
lemma aemeas_stopped {X : Type} [MeasurableSpace X] {P : Measure X} {F : X → OffRay} (hF : Measurable F)
    {T : X → ℝ} (hT : AEMeasurable T P)
    (hn : ∀ᵐ f ∂P, Arcy (F f) ∧ ∃ t : ℝ, 0 ≤ t ∧ (F f).size t = T f) :
    AEMeasurable (fun f => offStopped (F f) (T f)) P := by
  have hpath : Measurable fun f => pathOf (F f) := measurable_pathOf.comp hF
  have h1 : AEMeasurable (fun f => offTime (F f) (T f)) P := by
    have key : ∀ s : ℝ, NullMeasurableSet {f | offTime (F f) (T f) ≤ s} P := by
      intro s
      have h2 : NullMeasurableSet ({_f : X | 0 ≤ s} ∩ {f | T f ≤ (rayOf (pathOf (F f))).size s}) P :=
        (MeasurableSet.const _).nullMeasurableSet.inter (nullMeasurableSet_le hT
          (measurable_size.comp (hpath.prodMk measurable_const)).aemeasurable)
      refine h2.congr ?_
      filter_upwards [hn] with f hf
      obtain ⟨ha, t, ht, hts⟩ := hf
      refine propext ?_
      show (0 ≤ s ∧ T f ≤ (rayOf (pathOf (F f))).size s) ↔ offTime (F f) (T f) ≤ s
      rw [pathOf_ray ha.1, ← hts, offTime_size ha ht]
      constructor
      · rintro ⟨h0, h1⟩
        by_contra h2
        exact absurd (size_lt ha h0 (not_le.1 h2)) (not_lt.2 h1)
      · intro h1
        refine ⟨ht.trans h1, ?_⟩
        rcases h1.lt_or_eq with h2 | h2
        · exact (size_lt ha ht h2).le
        · rw [h2]
    have h2 : NullMeasurable (fun f => offTime (F f) (T f)) P := by
      intro B hB
      have h3 : Measurable[NullMeasurableSpace.instMeasurableSpace (μ := P)]
          (fun f : NullMeasurableSpace X P => offTime (F f) (T f)) :=
        measurable_of_Iic fun s => key s
      exact h3 hB
    exact h2.aemeasurable
  have h3 : AEMeasurable (fun f => (rayOf (pathOf (F f))).liftedPart (offTime (F f) (T f))) P :=
    N46_2Fin.measurable_lifted.comp_aemeasurable (hpath.aemeasurable.prodMk h1)
  refine h3.congr ?_
  filter_upwards [hn] with f hf
  show (rayOf (pathOf (F f))).liftedPart _ = _
  rw [pathOf_ray hf.1.1]
  rfl

/-! ### The product of the field and the phase -/

lemma ae_prod_sections {X : Type} [MeasurableSpace X] {l : Measure X} {m : Measure ℝ} [SFinite l]
    [SFinite m] {R K S : X × ℝ → Prop} (hS : MeasurableSet {y | S y}) (hR : ∀ᵐ y ∂l.prod m, R y)
    (hK : ∀ z, ∀ᵐ h ∂l, K (h, z)) (himp : ∀ y, R y → K y → S y) : ∀ᵐ y ∂l.prod m, S y := by
  have hsw : ∀ᵐ y ∂m.prod l, R y.swap :=
    (Measure.measurePreserving_swap (μ := m) (ν := l)).quasiMeasurePreserving.ae hR
  have h1 : ∀ᵐ z ∂m, ∀ᵐ h ∂l, S (h, z) := by
    filter_upwards [Measure.ae_ae_of_ae_prod hsw] with z hz
    filter_upwards [hz, hK z] with h h1 h2 using himp _ h1 h2
  have h2 : ∀ᵐ y ∂m.prod l, S y.swap :=
    (Measure.ae_prod_iff_ae_ae (p := fun y : ℝ × X => S y.swap) (hS.preimage measurable_swap)).2 h1
  have h3 := (Measure.measurePreserving_swap (μ := l) (ν := m)).quasiMeasurePreserving.ae h2
  simpa using h3

/-! ### The size read from the record -/

lemma iInf_rat (τ : ℝ) : (⨅ q : ℚ, if τ ≤ q then ((q : ℝ) : EReal) else ⊤).toReal = τ := by
  have e : (⨅ q : ℚ, if τ ≤ q then ((q : ℝ) : EReal) else ⊤) = (τ : EReal) := by
    refine le_antisymm ?_ (le_iInf fun q => ?_)
    · refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
      obtain ⟨q, h1, h2⟩ := EReal.exists_rat_btwn_of_lt hc
      refine iInf_le_of_le q ?_
      rw [ite_eq_left (EReal.coe_lt_coe_iff.1 h1).le]
      exact h2.le
    · split_ifs with h
      · exact EReal.coe_le_coe_iff.2 h
      · exact le_top
  rw [e, EReal.toReal_coe]

/-! ### Containment, from the statement modulo the period -/

set_option maxHeartbeats 1000000 in
lemma contain {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : Seed}
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {P0 r : ℝ} (hP0 : 0 < P0) (hr : 0 < r)
    (hμ : HaarPhases P0 r μ) {l : Measure (Fld (⊤ : Window))} [IsProbabilityMeasure l]
    {h : Ω → Fld (⊤ : Window)} {ζ : Ω → ℝ} (hh : AEMeasurable h P)
    (hQ : P.map (fun x => (h x, ζ x)) = l.prod μ) (hζ : AEMeasurable ζ P)
    (O : Window) {S : Set (Fld O)} (hS : MeasurableSet S) {E : Set Ω} (hE : NullMeasurableSet E P)
    (hES : ∀ᵐ x ∂P, x ∈ E ↔ (reduceField P0 (shift (restrictField O (h x)) (ζ x))).rep ∈ S)
    (hrm : Measurable fun k : Fld O => (reduceField P0 k).rep)
    (hrm' : Measurable fun k : Fld O => (reduceField r k).rep)
    (hres : Measurable fun k : Fld (⊤ : Window) => restrictField O k)
    (hsh : Measurable fun y : Fld O × ℝ => shift y.1 y.2) :
    condExp (readSigma P h) P (E.indicator fun _ => (1 : ℝ)) =ᵐ[P]
      condExp (readSigma P fun x => (reduceField r (restrictField O (h x))).rep) P
        (E.indicator fun _ => (1 : ℝ)) := by
  set loc : Fld (⊤ : Window) → Fld O := fun k => (reduceField r (restrictField O k)).rep with hloc
  have hlocm : Measurable loc := hrm'.comp hres
  set Ψ : Fld O × ℝ → ℝ := fun y => S.indicator (fun _ => (1 : ℝ)) (reduceField P0 (shift y.1 y.2)).rep
    with hΨ
  have hΨm : Measurable Ψ := (measurable_const.indicator hS).comp (hrm.comp hsh)
  have hΨ1 : ∀ y, ‖Ψ y‖ ≤ 1 := fun y => by
    simp only [hΨ, Set.indicator_apply]
    split_ifs <;> simp
  have hΨp : ∀ (k : Fld O) (w : ℝ) (j : ℤ), Ψ (k, w + j * P0) = Ψ (k, w) := fun k w j => by
    simp only [hΨ]
    rw [← shift_shift, reduce_shift]
  set Φ : Fld O → ℝ := fun k => ∫ z, Ψ (k, z) ∂μ with hΦ
  have hΦm : Measurable Φ := (hΨm.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable
  have hmod : ∀ w : ℝ, ∃ j : ℤ, modHeight P0 w = w + j * P0 := fun w => by
    refine ⟨-⌊w / P0⌋, ?_⟩
    unfold modHeight
    push_cast
    ring
  have hmm : ∀ a : ℝ, Measurable fun z : ℝ => modHeight P0 (z + a) := fun a => by
    unfold modHeight; fun_prop
  -- the phase absorbs the period of the window law
  have hinv : ∀ (k : Fld O) (m : ℤ), Φ (shift k (m * r)) = Φ k := by
    intro k m
    have hav : ∀ (a : ℝ), a ∈ generatedPhases P0 r → ∀ (g : ℝ → ℝ), Measurable g →
        ∫ z, g (modHeight P0 (z + a)) ∂μ = ∫ z, g z ∂μ := fun a ha g hg => by
      conv_rhs => rw [← hμ.2.2 a ha]
      exact (integral_map (hmm a).aemeasurable hg.aestronglyMeasurable).symm
    have hper : ∀ (k : Fld O) (a w : ℝ), Ψ (k, modHeight P0 (w + a)) = Ψ (k, w + a) := fun k a w => by
      obtain ⟨j, hj⟩ := hmod (w + a)
      rw [hj, hΨp]
    have h0 : modHeight P0 (((m : ℤ) : ℝ) * r) ∈ generatedPhases P0 r := PrintedP5.modHeight_mem_phases hP0 m
    have h1 := hav _ h0 (fun w => Ψ (k, w)) (hΨm.comp measurable_prodMk_left)
    show (∫ z, Ψ (shift k (m * r), z) ∂μ) = ∫ z, Ψ (k, z) ∂μ
    rw [← h1]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    show Ψ (shift k (m * r), z) = Ψ (k, modHeight P0 (z + modHeight P0 (m * r)))
    obtain ⟨j, hj⟩ := hmod (m * r)
    rw [hper, hj, ← add_assoc, hΨp, add_comm z]
    simp only [hΨ]
    rw [shift_shift]
  have hΦloc : ∀ k, Φ (loc k) = Φ (restrictField O k) := fun k => by
    obtain ⟨m, hm⟩ := rep_shift hr (restrictField O k)
    simp only [hloc]
    rw [hm, hinv]
  set h' := hh.mk h with hh'
  have hh'm : Measurable h' := hh.measurable_mk
  have hae : h =ᵐ[P] h' := hh.ae_eq_mk
  set G : Ω → ℝ := fun x => Φ (loc (h' x)) with hG
  have hGm : Measurable G := hΦm.comp (hlocm.comp hh'm)
  have hGsm : ∀ (pr : Ω → Fld O), (∀ᵐ x ∂P, pr x = loc (h' x)) → StronglyMeasurable[readSigma P pr] G := by
    intro pr hpr
    refine Measurable.stronglyMeasurable fun J hJ => ?_
    refine Lib.N22_1Fin.mem_readSigma.2 ⟨hGm hJ, Φ ⁻¹' J, hΦm hJ, ?_⟩
    filter_upwards [hpr] with x hx
    show Φ (loc (h' x)) ∈ J ↔ Φ (pr x) ∈ J
    rw [hx]
  have hQ' : P.map (fun x => (h' x, ζ x)) = l.prod μ := by
    rw [← hQ]
    exact Measure.map_congr (hae.mono fun x hx => by simp only [← hx])
  have hpair : AEMeasurable (fun x => (h' x, ζ x)) P := hh'm.aemeasurable.prodMk hζ
  have hint : Integrable G P := Integrable.of_bound hGm.aestronglyMeasurable 1 (ae_of_all _ fun x => by
    refine (norm_integral_le_of_norm_le_const (C := 1) (ae_of_all _ fun z => hΨ1 _)).trans ?_
    simp)
  have key : ∀ (pr : Ω → Fld O), (∀ᵐ x ∂P, pr x = loc (h' x)) → readSigma P pr ≤ readSigma P h →
      condExp (readSigma P pr) P (E.indicator fun _ => (1 : ℝ)) =ᵐ[P] G := by
    intro pr hpr hle
    refine (ae_eq_condExp_of_forall_setIntegral_eq (Lib.N21_3.readSigma_le P pr)
      ((integrable_const (1 : ℝ)).indicator₀ hE) (fun s _ _ => hint.integrableOn) (fun s hs _ => ?_)
      (hGsm pr hpr).aestronglyMeasurable).symm
    obtain ⟨hsm, D, hD, hsD⟩ := Lib.N22_1Fin.mem_readSigma.1 (hle s hs)
    have hsD' : s =ᵐ[P] (fun x => (h' x, ζ x)) ⁻¹' (Prod.fst ⁻¹' D) := by
      refine eventuallyEq_set.2 ?_
      filter_upwards [hsD, hae] with x h1 h2
      show x ∈ s ↔ h' x ∈ D
      rw [← h2]; exact h1
    have hDm : MeasurableSet (Prod.fst ⁻¹' D : Set (Fld (⊤ : Window) × ℝ)) := measurable_fst hD
    have hΨ' : Measurable fun y : Fld (⊤ : Window) × ℝ => Ψ (restrictField O y.1, y.2) :=
      hΨm.comp ((hres.comp measurable_fst).prodMk measurable_snd)
    have hΦ' : Measurable fun y : Fld (⊤ : Window) × ℝ => Φ (restrictField O y.1) :=
      hΦm.comp (hres.comp measurable_fst)
    have push : ∀ f : Fld (⊤ : Window) × ℝ → ℝ, Measurable f →
        ∫ x in s, f (h' x, ζ x) ∂P = ∫ y in Prod.fst ⁻¹' D, f y ∂(l.prod μ) := fun f hf => by
      rw [setIntegral_congr_set hsD', ← hQ']
      exact (setIntegral_map hDm hf.aestronglyMeasurable hpair).symm
    have e1 : ∫ x in s, G x ∂P = ∫ y in Prod.fst ⁻¹' D, Φ (restrictField O y.1) ∂(l.prod μ) := by
      rw [← push _ hΦ']
      exact integral_congr_ae (ae_of_all _ fun x => hΦloc _)
    have e2 : ∫ x in s, E.indicator (fun _ => (1 : ℝ)) x ∂P =
        ∫ y in Prod.fst ⁻¹' D, Ψ (restrictField O y.1, y.2) ∂(l.prod μ) := by
      rw [← push _ hΨ']
      refine integral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [hES, hae] with x h1 h2
      simp only [hΨ, ← h2, Set.indicator_apply, h1]
    rw [e1, e2]
    have hprod : (l.prod μ).restrict (Prod.fst ⁻¹' D) = (l.restrict D).prod μ := by
      rw [show (Prod.fst ⁻¹' D : Set (Fld (⊤ : Window) × ℝ)) = D ×ˢ univ from (prod_univ).symm,
        ← Measure.prod_restrict, Measure.restrict_univ]
    have i1 : Integrable (fun y : Fld (⊤ : Window) × ℝ => Φ (restrictField O y.1)) ((l.restrict D).prod μ) :=
      Integrable.of_bound hΦ'.aestronglyMeasurable 1 (ae_of_all _ fun y => by
        refine (norm_integral_le_of_norm_le_const (C := 1) (ae_of_all _ fun z => hΨ1 _)).trans ?_
        simp)
    have i2 : Integrable (fun y : Fld (⊤ : Window) × ℝ => Ψ (restrictField O y.1, y.2))
        ((l.restrict D).prod μ) :=
      Integrable.of_bound hΨ'.aestronglyMeasurable 1 (ae_of_all _ fun y => hΨ1 _)
    rw [hprod, integral_prod _ i1, integral_prod _ i2]
    refine integral_congr_ae (ae_of_all _ fun k => ?_)
    simp [hΦ]
  have hle : readSigma P (fun x => loc (h x)) ≤ readSigma P h := by
    intro s hs
    obtain ⟨hsm, D, hD, hsD⟩ := Lib.N22_1Fin.mem_readSigma.1 hs
    exact Lib.N22_1Fin.mem_readSigma.2 ⟨hsm, loc ⁻¹' D, hlocm hD, hsD⟩
  have k1 : condExp (readSigma P h) P (E.indicator fun _ => (1 : ℝ)) =ᵐ[P] G := by
    have hG1 : StronglyMeasurable[readSigma P h] G := (hGsm (fun x => loc (h x))
      (hae.mono fun x hx => by simp only [hx])).mono hle
    refine (ae_eq_condExp_of_forall_setIntegral_eq (Lib.N21_3.readSigma_le P h)
      ((integrable_const (1 : ℝ)).indicator₀ hE) (fun s _ _ => hint.integrableOn) (fun s hs hsf => ?_)
      hG1.aestronglyMeasurable).symm
    have h2 := key (fun x => loc (h' x)) (ae_of_all _ fun _ => rfl) (by
      intro t ht
      obtain ⟨htm, D, hD, htD⟩ := Lib.N22_1Fin.mem_readSigma.1 ht
      refine Lib.N22_1Fin.mem_readSigma.2 ⟨htm, loc ⁻¹' D, hlocm hD, ?_⟩
      filter_upwards [htD, hae] with x h1 h2
      show x ∈ t ↔ loc (h x) ∈ D
      rw [h2]; exact h1)
    have h3 : ∫ x in s, G x ∂P = ∫ x in s, E.indicator (fun _ => (1 : ℝ)) x ∂P := by
      obtain ⟨hsm, D, hD, hsD⟩ := Lib.N22_1Fin.mem_readSigma.1 hs
      have hsD' : s =ᵐ[P] (fun x => (h' x, ζ x)) ⁻¹' (Prod.fst ⁻¹' D) := by
        refine eventuallyEq_set.2 ?_
        filter_upwards [hsD, hae] with x h1 h2
        show x ∈ s ↔ h' x ∈ D
        rw [← h2]; exact h1
      have hDm : MeasurableSet (Prod.fst ⁻¹' D : Set (Fld (⊤ : Window) × ℝ)) := measurable_fst hD
      have hΨ' : Measurable fun y : Fld (⊤ : Window) × ℝ => Ψ (restrictField O y.1, y.2) :=
        hΨm.comp ((hres.comp measurable_fst).prodMk measurable_snd)
      have hΦ' : Measurable fun y : Fld (⊤ : Window) × ℝ => Φ (restrictField O y.1) :=
        hΦm.comp (hres.comp measurable_fst)
      have push : ∀ f : Fld (⊤ : Window) × ℝ → ℝ, Measurable f →
          ∫ x in s, f (h' x, ζ x) ∂P = ∫ y in Prod.fst ⁻¹' D, f y ∂(l.prod μ) := fun f hf => by
        rw [setIntegral_congr_set hsD', ← hQ']
        exact (setIntegral_map hDm hf.aestronglyMeasurable hpair).symm
      have e1 : ∫ x in s, G x ∂P = ∫ y in Prod.fst ⁻¹' D, Φ (restrictField O y.1) ∂(l.prod μ) := by
        rw [← push _ hΦ']
        exact integral_congr_ae (ae_of_all _ fun x => hΦloc _)
      have e2 : ∫ x in s, E.indicator (fun _ => (1 : ℝ)) x ∂P =
          ∫ y in Prod.fst ⁻¹' D, Ψ (restrictField O y.1, y.2) ∂(l.prod μ) := by
        rw [← push _ hΨ']
        refine integral_congr_ae (ae_restrict_of_ae ?_)
        filter_upwards [hES, hae] with x h1 h2
        simp only [hΨ, ← h2, Set.indicator_apply, h1]
      rw [e1, e2]
      have hprod : (l.prod μ).restrict (Prod.fst ⁻¹' D) = (l.restrict D).prod μ := by
        rw [show (Prod.fst ⁻¹' D : Set (Fld (⊤ : Window) × ℝ)) = D ×ˢ univ from (prod_univ).symm,
          ← Measure.prod_restrict, Measure.restrict_univ]
      have i1 : Integrable (fun y : Fld (⊤ : Window) × ℝ => Φ (restrictField O y.1)) ((l.restrict D).prod μ) :=
        Integrable.of_bound hΦ'.aestronglyMeasurable 1 (ae_of_all _ fun y => by
          refine (norm_integral_le_of_norm_le_const (C := 1) (ae_of_all _ fun z => hΨ1 _)).trans ?_
          simp)
      have i2 : Integrable (fun y : Fld (⊤ : Window) × ℝ => Ψ (restrictField O y.1, y.2))
          ((l.restrict D).prod μ) :=
        Integrable.of_bound hΨ'.aestronglyMeasurable 1 (ae_of_all _ fun y => hΨ1 _)
      rw [hprod, integral_prod _ i1, integral_prod _ i2]
      refine integral_congr_ae (ae_of_all _ fun k => ?_)
      simp [hΦ]
    exact h3
  have k2 := key (fun x => loc (h x)) (hae.mono fun x hx => by simp only [hx]) hle
  exact k1.trans k2.symm

end PlaneLocal

open PlaneLocal

set_option maxHeartbeats 2000000 in
/-- The stopped line is a local set of the field modulo `r`. -/
theorem offStop_plane_local (p : Seed) (u : ℂ) (v : ℝ) (hp : p.good) (hk : p.q < 4)
    (hb : (Background.plane p.r).fits p)
    (μ : Measure ℝ) (hμ : HaarPhases (period p.q) p.r μ) :
    let b := Background.plane p.r
    ∀ F : Fld b.U × ℝ → OffRay, Measurable F →
    (∀ v' : ℝ, OffGraph b p u v' (fun h => F (h, v'))) →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → Fld b.U) (ζ : Ω → ℝ),
      IsProbabilityMeasure P → HasLawOn P h b.law → HasLawOn P ζ μ → IndepFun h ζ P →
      let a := fun x => F (h x, v + ζ x)
      ∀ τ : Ω → ℝ, RecordStop P (fun x => offPast (a x)) τ →
        (∀ᵐ x ∂P, 0 < τ x ∧ ∃ t : ℝ, 0 ≤ t ∧ (a x).size t = τ x) →
        let H := fun x => offStopped (a x) (τ x)
        let A := fun x => win (points b.U \ offSet (H x))
        AEMeasurable H P ∧ AEMeasurable A P ∧ (∀ᵐ x ∂P, b.allowed (A x)) ∧
          Containment b P h A := by
  intro b F hF hFg Ω _ P h ζ hP hh hζ hi a τ hτ hpos H A
  have hf : flowing p.q := flowing_of hp hk
  have hr0 : (sd p.q).r = period p.q := N34_4.flow_r_period hf.1
  have hP0 : 0 < period p.q := hr0 ▸ N21_2.seed_r_pos (good hf)
  have hr : 0 < p.r := N21_2.seed_r_pos hp
  set b0 := Background.plane (period p.q) with hb0
  have hlaw : b.law = (wpField p.r).map ModField.rep := N28_3.plane_background_law hp
  have hlaw0 : b0.law = (wpField (period p.q)).map ModField.rep := by
    have h0 := planeP_law (k := p.q) hf
    rwa [hr0] at h0
  have hμp : IsProbabilityMeasure μ := hμ.1
  set l : Measure (Fld (⊤ : Window)) := b.law with hl
  have hlp : IsProbabilityMeasure l := by
    show IsProbabilityMeasure l
    rw [← hh.2]
    exact (Measure.isProbabilityMeasure_map_iff hh.1).2 inferInstance
  set Q := l.prod μ with hQdef
  have hpair : AEMeasurable (fun x => (h x, ζ x)) P := AEMeasurable.prodMk (f := h) hh.1 hζ.1
  have hQ : P.map (fun x => (h x, ζ x)) = Q := by
    have h1 := (indepFun_iff_map_prod_eq_prod_map_map (f := h) (g := ζ) hh.1 hζ.1).1 hi
    refine h1.trans ?_
    rw [hQdef]
    congr 1
    · exact hh.2
    · exact hζ.2
  -- the field modulo the period and the phase
  set G : Fld (⊤ : Window) × ℝ → Fld (⊤ : Window) := fun y =>
    (reduceField (period p.q) (shift y.1 y.2)).rep with hGdef
  have hGm : Measurable G :=
    (N21_2.measurable_rep hP0).comp ((N22_1Fin.measurable_reduceField _).comp
      PrintedP5.measurable_shift_pair)
  have hGl : Q.map G = b0.law := by
    have h1 : Q.map Prod.fst = (wpField p.r).map fun y => y.rep := by
      rw [hQdef, Measure.map_fst_prod, measure_univ, one_smul]
      exact hlaw
    have h2 : Q.map Prod.snd = μ := by
      rw [hQdef, Measure.map_snd_prod, measure_univ, one_smul]
    have h3 : IndepFun (Prod.fst : Fld (⊤ : Window) × ℝ → _) Prod.snd Q := by
      rw [hQdef]
      exact indepFun_prod (X := fun x => x) (Y := fun x => x) measurable_id measurable_id
    have h4 := (PrintedP5.mix hP0 hr hμ Q Prod.fst Prod.snd measurable_fst.aemeasurable h1
      measurable_snd.aemeasurable h2 h3).2.1
    rw [hlaw0, ← h4, Measure.map_map (N21_2.measurable_rep hP0)
      (show Measurable (fun x : Fld (⊤ : Window) × ℝ => reduceField (period p.q) (shift x.1 x.2)) from
        (N22_1Fin.measurable_reduceField _).comp PrintedP5.measurable_shift_pair)]
    rfl
  set Z : Ω → Fld (⊤ : Window) := fun x => G (h x, ζ x) with hZ
  have hZm : AEMeasurable Z P := hGm.comp_aemeasurable hpair
  have hZl : P.map Z = b0.law := by
    rw [← hGl, ← hQ]
    exact (AEMeasurable.map_map_of_aemeasurable hGm.aemeasurable hpair).symm
  have hb0p : IsProbabilityMeasure b0.law := by
    rw [← hZl]
    exact (Measure.isProbabilityMeasure_map_iff hZm).2 inferInstance
  -- good fields modulo the period
  have hbg : Bgd b0 p := Or.inr rfl
  obtain ⟨hGr, ⟨Φ, hΦ⟩, -⟩ := graph28_3 frozen27_5 N28_2Proof.n28_2 hf
  have hv : v / (sd p.q).σ * (sd p.q).σ = v :=
    div_mul_cancel₀ _ (N28_2Fin.σ_ne (good hf) hf.2)
  have hu : Complex.exp u ∈ points b0.U := by
    exact Set.mem_univ _
  set F0 := offGraph b0 p u v with hF0def
  have hF0 : OffGraph b0 p u v F0 := hbg.offGraph hp hf v hu
  have hF0m : Measurable F0 := hF0.1
  have good0 : ∀ᵐ g ∂b0.law, (F0 g).continuation p u v g ∧
      Gh hf hGr Φ (v / (sd p.q).σ) (Complex.exp u) (U := ⊤) g := by
    filter_upwards [hF0.2, hbg.lift hp hf
      (ae_gst hf hGr hΦ (v / (sd p.q).σ) (Complex.exp u))] with g h1 h2
    exact ⟨h1.1, fun L hL => (h2 L hL).imp fun g' hg => ⟨hg.1.1, hg.2⟩⟩
  have goodG : ∀ᵐ y ∂Q, (F0 (G y)).continuation p u v (G y) ∧
      Gh hf hGr Φ (v / (sd p.q).σ) (Complex.exp u) (U := ⊤) (G y) :=
    ae_of_ae_map hGm.aemeasurable (hGl.symm ▸ good0)
  set a1 : Fld (⊤ : Window) × ℝ → OffRay := fun y => F (y.1, v + y.2) with ha1
  set a2 : Fld (⊤ : Window) × ℝ → OffRay := fun y => F0 (G y) with ha2
  have ha1m : Measurable a1 :=
    hF.comp (measurable_fst.prodMk (measurable_const.add measurable_snd))
  have ha2m : Measurable a2 := hF0m.comp hGm
  have hcont : ∀ z : ℝ, ∀ᵐ k ∂l, (a1 (k, z)).continuation p u (v + z) k := fun z =>
    (hFg (v + z)).2.mono fun _ hk => hk.1
  -- pointwise: the two lines are one
  have one : ∀ y : Fld (⊤ : Window) × ℝ, ((a2 y).continuation p u v (G y) ∧
        Gh hf hGr Φ (v / (sd p.q).σ) (Complex.exp u) (U := ⊤) (G y)) →
      (a1 y).continuation p u (v + y.2) y.1 → Arcy (a1 y) ∧ Arcy (a2 y) ∧
        (∀ q : ℚ, (a1 y).sample q = (a2 y).sample q) ∧ ∀ t : ℝ, 0 ≤ t →
          (∃ t' : ℝ, 0 ≤ t' ∧ (a2 y).size t' = (a1 y).size t) ∧
            offStopped (a2 y) ((a1 y).size t) = offStopped (a1 y) ((a1 y).size t) := by
    intro y hg hc
    obtain ⟨m, hm⟩ := rep_shift hP0 (shift y.1 y.2)
    have hGy : G y = shift y.1 (y.2 + m * (sd p.q).r) := by
      rw [hr0, ← shift_shift]
      exact hm
    have hc' : (a1 y).continuation p u v (G y) := by
      rw [hGy]
      exact continuation_shift m hc
    have h1 := same_line hv hg.2 hc' hg.1
    exact ⟨arcy_of_cont hc', arcy_of_cont hg.1, h1.1, h1.2⟩
  -- the stopping rule, read from rational sizes
  have hC : ∀ t : ℝ, ∃ D : Set (ℚ → Option Curve), MeasurableSet D ∧
      ∀ᵐ x ∂P, τ x ≤ t ↔ offPast (a x) t ∈ D := by
    intro t
    obtain ⟨B, hB, hBe⟩ := hτ.2 t
    obtain ⟨D, hD, rfl⟩ := hB
    exact ⟨D, hD, hBe⟩
  choose C hCm hCe using hC
  set past : Fld (⊤ : Window) → ℝ → (ℚ → Option Curve) := fun g s q =>
    if (q : ℝ) ≤ s then smp (F0 g) q else none with hpast
  have hpastm : ∀ s : ℝ, Measurable fun g => past g s := fun s => by
    refine measurable_pi_iff.2 fun q => ?_
    by_cases hq : (q : ℝ) ≤ s
    · simp only [hpast, ite_eq_left hq]
      exact (measurable_smp q).comp hF0m
    · simp only [hpast, ite_eq_right hq]
      exact measurable_const
  set T0 : Fld (⊤ : Window) → ℝ := fun g =>
    (⨅ q : ℚ, if past g (q : ℝ) ∈ C (q : ℝ) then ((q : ℝ) : EReal) else ⊤).toReal with hT0def
  have hT0m : Measurable T0 := by
    refine Measurable.ereal_toReal (Measurable.iInf fun q => ?_)
    exact Measurable.ite (hpastm q (hCm q)) measurable_const measurable_const
  -- the two lines
  have S1 : ∀ᵐ y ∂Q, Arcy (a1 y) ∧ Arcy (a2 y) ∧ (∀ q : ℚ, smp (a1 y) q = smp (a2 y) q) ∧
      (∀ n : ℕ, 0 ≤ T0 (G y) → T0 (G y) ≤ sz (a1 y) n → ∃ m : ℕ, T0 (G y) ≤ sz (a2 y) m) := by
    have hTm : Measurable fun y => T0 (G y) := hT0m.comp hGm
    refine ae_prod_sections (K := fun y => (a1 y).continuation p u (v + y.2) y.1) ?_ goodG hcont
      (fun y hg hc => ?_)
    · have m1 : MeasurableSet {y | Arcy (a1 y)} := ha1m measurableSet_arcy
      have m2 : MeasurableSet {y | Arcy (a2 y)} := ha2m measurableSet_arcy
      have m3 : MeasurableSet {y | ∀ q : ℚ, smp (a1 y) q = smp (a2 y) q} := by
        rw [setOf_forall]
        exact MeasurableSet.iInter fun q =>
          measurableSet_optEq ((measurable_smp q).comp ha1m) ((measurable_smp q).comp ha2m)
      have m4 : MeasurableSet {y | ∀ n : ℕ, 0 ≤ T0 (G y) → T0 (G y) ≤ sz (a1 y) n →
          ∃ m : ℕ, T0 (G y) ≤ sz (a2 y) m} := by
        rw [setOf_forall]
        refine MeasurableSet.iInter fun n => ?_
        refine measurableSet_setOf.2 (Measurable.imp ?_ (Measurable.imp ?_ (Measurable.exists fun m => ?_)))
        · exact measurableSet_setOf.1 (measurableSet_le measurable_const hTm)
        · exact measurableSet_setOf.1 (measurableSet_le hTm (measurable_sz ha1m measurable_const))
        · exact measurableSet_setOf.1 (measurableSet_le hTm (measurable_sz ha2m measurable_const))
      exact m1.inter (m2.inter (m3.inter m4))
    · obtain ⟨A1, A2, hs, hrch⟩ := one y hg hc
      refine ⟨A1, A2, fun q => by rw [smp_eq A1, smp_eq A2]; exact hs q, fun n h0 hn => ?_⟩
      rw [sz_eq A1.1] at hn
      obtain ⟨t, ht, hts⟩ := (reach_iff _ A1 h0).2 ⟨n, hn⟩
      obtain ⟨t', ht', hts'⟩ := (hrch t ht).1
      obtain ⟨m, hm⟩ := (reach_iff _ A2 h0).1 ⟨t', ht', hts'.trans hts⟩
      exact ⟨m, by rwa [sz_eq A2.1]⟩
  -- the stopped lines
  set R : Set (Fld (⊤ : Window) × ℝ) := {y | Arcy (a1 y) ∧ Arcy (a2 y) ∧ 0 ≤ T0 (G y) ∧
    (∃ n : ℕ, T0 (G y) ≤ sz (a1 y) n) ∧ ∃ m : ℕ, T0 (G y) ≤ sz (a2 y) m} with hR
  have hRm : MeasurableSet R := by
    have hTm : Measurable fun y => T0 (G y) := hT0m.comp hGm
    have m1 : MeasurableSet {y | Arcy (a1 y)} := ha1m measurableSet_arcy
    have m2 : MeasurableSet {y | Arcy (a2 y)} := ha2m measurableSet_arcy
    have m3 : MeasurableSet {y | 0 ≤ T0 (G y)} := measurableSet_le measurable_const hTm
    have m4 : ∀ c : Fld (⊤ : Window) × ℝ → OffRay, Measurable c →
        MeasurableSet {y | ∃ n : ℕ, T0 (G y) ≤ sz (c y) n} := fun c hc => by
      rw [setOf_exists]
      exact MeasurableSet.iUnion fun n => measurableSet_le hTm (measurable_sz hc measurable_const)
    exact m1.inter (m2.inter (m3.inter ((m4 a1 ha1m).inter (m4 a2 ha2m))))
  have S2 : ∀ᵐ y ∂Q, y ∈ R → offStopped (a1 y) (T0 (G y)) = offStopped (a2 y) (T0 (G y)) := by
    have hTm : Measurable fun y => T0 (G y) := hT0m.comp hGm
    have meas : ∀ c : Fld (⊤ : Window) × ℝ → OffRay, Measurable c →
        (∀ y ∈ R, Arcy (c y) ∧ ∃ t : ℝ, 0 ≤ t ∧ (c y).size t = T0 (G y)) →
        AEMeasurable (fun y => offStopped (c y) (T0 (G y))) (Q.restrict R) := fun c hc h1 =>
      aemeas_stopped hc hTm.aemeasurable ((ae_restrict_mem hRm).mono h1)
    have e1 := meas a1 ha1m fun y hy => by
      obtain ⟨A1, -, h0, ⟨n, hn⟩, -⟩ := hy
      rw [sz_eq A1.1] at hn
      exact ⟨A1, (reach_iff _ A1 h0).2 ⟨n, hn⟩⟩
    have e2 := meas a2 ha2m fun y hy => by
      obtain ⟨-, A2, h0, -, ⟨m, hm⟩⟩ := hy
      rw [sz_eq A2.1] at hm
      exact ⟨A2, (reach_iff _ A2 h0).2 ⟨m, hm⟩⟩
    have eq : ∀ᵐ y ∂Q, y ∈ R → offStopped (a1 y) (T0 (G y)) = e1.mk _ y ∧
        offStopped (a2 y) (T0 (G y)) = e2.mk _ y :=
      (ae_restrict_iff' hRm).1 (e1.ae_eq_mk.and e2.ae_eq_mk)
    have S2' : ∀ᵐ y ∂Q, y ∈ R → e1.mk _ y = e2.mk _ y := by
      refine ae_prod_sections (R := fun y => ((a2 y).continuation p u v (G y) ∧
          Gh hf hGr Φ (v / (sd p.q).σ) (Complex.exp u) (U := ⊤) (G y)) ∧
          (y ∈ R → offStopped (a1 y) (T0 (G y)) = e1.mk _ y ∧
            offStopped (a2 y) (T0 (G y)) = e2.mk _ y)) ?_ (goodG.and eq) hcont
        (K := fun y => (a1 y).continuation p u (v + y.2) y.1) (fun y hg hc hy => ?_)
      · exact measurableSet_setOf.2 ((measurableSet_setOf.1 hRm).imp
          (measurableSet_setOf.1 (measurableSet_eq_fun e1.measurable_mk e2.measurable_mk)))
      · obtain ⟨A1, -, -, hrch⟩ := one y hg.1 hc
        obtain ⟨g1, g2⟩ := hg.2 hy
        obtain ⟨-, -, h0, ⟨n, hn⟩, -⟩ := hy
        rw [sz_eq A1.1] at hn
        obtain ⟨t, ht, hts⟩ := (reach_iff _ A1 h0).2 ⟨n, hn⟩
        rw [← g1, ← g2, ← hts]
        exact ((hrch t ht).2).symm
    filter_upwards [S2', eq] with y h1 h2 hy
    rw [(h2 hy).1, (h2 hy).2]
    exact h1 hy
  -- back to the given space
  have S1P := ae_of_ae_map hpair (hQ.symm ▸ S1)
  have S2P := ae_of_ae_map hpair (hQ.symm ▸ S2)
  have at_x : ∀ᵐ x ∂P, τ x = T0 (Z x) ∧ (∀ t : ℝ, past (Z x) t = offPast (a x) t) ∧
      (0 < T0 (Z x) ∧ ∃ m : ℕ, T0 (Z x) ≤ sz (F0 (Z x)) m) ∧
      offStopped (a x) (τ x) = offStopped (F0 (Z x)) (T0 (Z x)) := by
    filter_upwards [S1P, S2P, hpos, ae_all_iff.2 fun q : ℚ => hCe (q : ℝ)] with x h1 h2 h3 h4
    obtain ⟨A1, A2, hs, hrch⟩ := h1
    have hpa : ∀ t : ℝ, past (Z x) t = offPast (a x) t := fun t => by
      funext q
      simp only [hpast]
      unfold offPast
      by_cases hq : (q : ℝ) ≤ t
      · rw [ite_eq_left hq, ite_eq_left hq]
        exact (hs q).symm.trans (smp_eq A1 q)
      · rw [ite_eq_right hq, ite_eq_right hq]
    have hτ0 : τ x = T0 (Z x) := by
      have e : (fun q : ℚ => if past (Z x) (q : ℝ) ∈ C (q : ℝ) then ((q : ℝ) : EReal) else ⊤)
          = fun q : ℚ => if τ x ≤ q then ((q : ℝ) : EReal) else ⊤ := by
        funext q
        rw [hpa]
        exact if_congr (h4 q).symm rfl rfl
      simp only [hT0def]
      rw [e, iInf_rat]
    obtain ⟨h0, t, ht, hts⟩ := h3
    have hZx : T0 (G (h x, ζ x)) = τ x := hτ0.symm
    have hn : ∃ n : ℕ, τ x ≤ sz (a1 (h x, ζ x)) n := by
      obtain ⟨n, hn⟩ := (reach_iff _ A1 h0.le).1 ⟨t, ht, hts⟩
      exact ⟨n, by rwa [sz_eq A1.1]⟩
    obtain ⟨n, hn'⟩ := hn
    have hm := hrch n (hZx.symm ▸ h0.le) (hZx.symm ▸ hn')
    have hR' : (h x, ζ x) ∈ R :=
      ⟨A1, A2, hZx.symm ▸ h0.le, ⟨n, hZx.symm ▸ hn'⟩, hm⟩
    have h5 := h2 hR'
    rw [hZx] at h5 hm
    refine ⟨hτ0, hpa, ⟨hτ0 ▸ h0, hτ0 ▸ hm⟩, ?_⟩
    rw [← hτ0]
    exact h5
  -- the stopping time modulo the period
  have F0arc : ∀ᵐ g ∂b0.law, Arcy (F0 g) := good0.mono fun g hg => arcy_of_cont hg.1
  have hZto : ∀ (W : Fld (⊤ : Window) → Prop), MeasurableSet {g | W g} → (∀ᵐ x ∂P, W (Z x)) →
      ∀ᵐ g ∂b0.law, W g := fun W hW h1 => by
    rw [← hZl]
    exact (ae_map_iff hZm hW).2 h1
  have hT0 : RecordStop b0.law (fun f => offPast (F0 f)) T0 := by
    refine ⟨hT0m.aemeasurable, fun t => ?_⟩
    refine ⟨(fun f => offPast (F0 f) t) ⁻¹' C t, ⟨C t, hCm t, rfl⟩, ?_⟩
    have h1 : ∀ᵐ g ∂b0.law, T0 g ≤ t ↔ past g t ∈ C t := by
      refine hZto _ ?_ ?_
      · exact measurableSet_setOf.2 ((measurableSet_setOf.1 (measurableSet_le hT0m measurable_const)).iff
          (measurableSet_setOf.1 (hpastm t (hCm t))))
      · filter_upwards [at_x, hCe t] with x h1 h2
        rw [← h1.1, h1.2.1]
        exact h2
    filter_upwards [h1, F0arc] with g h1 h2
    have e : past g t = offPast (F0 g) t := by
      funext q
      simp only [hpast]
      unfold offPast
      rw [smp_eq h2]
    show T0 g ≤ t ↔ offPast (F0 g) t ∈ C t
    rw [← e]
    exact h1
  have hpos0 : ∀ᵐ f ∂b0.law, 0 < T0 f ∧ ∃ t : ℝ, 0 ≤ t ∧ (F0 f).size t = T0 f := by
    have h1 : ∀ᵐ g ∂b0.law, 0 < T0 g ∧ ∃ m : ℕ, T0 g ≤ sz (F0 g) m := by
      refine hZto _ ?_ (at_x.mono fun x hx => hx.2.2.1)
      have m1 : MeasurableSet {g | ∃ m : ℕ, T0 g ≤ sz (F0 g) m} := by
        rw [setOf_exists]
        exact MeasurableSet.iUnion fun m => measurableSet_le hT0m (measurable_sz hF0m measurable_const)
      exact (measurableSet_lt measurable_const hT0m).inter m1
    filter_upwards [h1, F0arc] with g h1 h2
    obtain ⟨h0, m, hm⟩ := h1
    rw [sz_eq h2.1] at hm
    exact ⟨h0, (reach_iff _ h2 h0.le).2 ⟨m, hm⟩⟩
  have h00 : (0 : ℂ) ∈ points b0.U := by
    exact Set.mem_univ _
  have loc := offStopped_local (b := b0) (p := p) (Or.inr rfl) hp hk h00 hu hF0 hT0 hpos0
  dsimp only at loc
  obtain ⟨hH0, hae0, hC0, -⟩ := loc
  set H0 := fun g => offStopped (F0 g) (T0 g) with hH0def
  set A0 := fun g => win (points b0.U \ offSet (H0 g)) with hA0def
  have eH : H =ᵐ[P] fun x => H0 (Z x) := at_x.mono fun x hx => hx.2.2.2
  have hHm : AEMeasurable H P := by
    have h1 : AEMeasurable H0 (P.map Z) :=
      Eq.subst (motive := fun m => AEMeasurable H0 m) hZl.symm hH0
    exact (h1.comp_aemeasurable hZm).congr eH.symm
  have eA : A =ᵐ[P] fun x => A0 (Z x) := eH.mono fun x hx => by
    show win (points b.U \ offSet (H x)) = win (points b0.U \ offSet (H0 (Z x)))
    rw [hx]
    rfl
  have hAm : AEMeasurable A P := (measurable_awayWin b.U).comp_aemeasurable hHm
  have h0e : ∀ᵐ x ∂P, IsCompact (offSet (H0 (Z x))) ∧ (offSet (H0 (Z x))).Nonempty ∧
      offSet (H0 (Z x)) ⊆ points b0.U ∧ b0.allowed (A0 (Z x)) :=
    ae_of_ae_map hZm (hZl.symm ▸ hae0)
  have hall : ∀ᵐ x ∂P, b.allowed (A x) := by
    filter_upwards [h0e, eA] with x h1 h2
    rw [h2]
    exact h1.2.2.2
  refine ⟨hHm, hAm, hall, ?_⟩
  intro O hO B hB E Y
  set E0 : Set (Fld (⊤ : Window)) := {g | b0.wall (A0 g) ⊆ points O ∧ A0 g ∈ B} with hE0
  have hE0n : NullMeasurableSet E0 b0.law := by
    have h1 : NullMeasurableSet {g | Disjoint (offSet (H0 g)) (points b0.U \ points O) ∧ A0 g ∈ B} b0.law := by
      refine NullMeasurableSet.inter ?_ ?_
      · exact hH0.nullMeasurable (measurableSet_away b0.U.isOpen O.isOpen)
      · exact ((measurable_awayWin b0.U).comp_aemeasurable hH0).nullMeasurable hB
    refine h1.congr (eventuallyEq_set.2 ?_)
    filter_upwards [hae0] with g hg
    have hw : b0.wall (A0 g) = offSet (H0 g) := wall_win hg.1.isClosed hg.2.2.1
    show (_ ∧ _) ↔ (b0.wall (A0 g) ⊆ points O ∧ A0 g ∈ B)
    rw [hw]
    refine and_congr_left' ?_
    constructor
    · exact fun h z hz => by_contra fun hz' => Set.disjoint_left.1 h hz ⟨hg.2.2.1 hz, hz'⟩
    · exact fun h => Set.disjoint_left.2 fun z hz hz' => hz'.2 (h hz)
  have hOb : O ≤ b0.U := hO
  obtain ⟨S, hS, hSe⟩ : ∃ S : Set (Fld O), MeasurableSet S ∧
      ∀ᵐ g ∂b0.law, g ∈ E0 ↔ b0.gauge.localize O g ∈ S := by
    have h1 := hC0 O hOb B hB
    have h2 : condExp (readSigma b0.law id) b0.law (E0.indicator fun _ => (1 : ℝ)) =ᵐ[b0.law]
        E0.indicator fun _ => (1 : ℝ) := by
      refine condExp_read hE0n ?_
      obtain ⟨D, -, hD, hDe⟩ := hE0n.exists_measurable_superset_ae_eq
      exact ⟨D, hD, (eventuallyEq_set.1 hDe).mono fun g hg => hg.symm⟩
    set f := condExp (readSigma b0.law (b0.gauge.localize O ∘ id)) b0.law (E0.indicator fun _ => (1 : ℝ))
      with hfdef
    have h3 : f =ᵐ[b0.law] E0.indicator fun _ => (1 : ℝ) := (h1.symm.trans h2)
    have hfm : Measurable[readSigma b0.law (b0.gauge.localize O ∘ id)] f :=
      stronglyMeasurable_condExp.measurable
    obtain ⟨-, D, hD, hDe⟩ := Lib.N22_1Fin.mem_readSigma.1 (hfm (measurableSet_singleton (1 : ℝ)))
    refine ⟨D, hD, ?_⟩
    filter_upwards [h3, hDe] with g h4 h5
    have h6 : g ∈ E0 ↔ f g = 1 := by
      rw [h4]
      by_cases hg : g ∈ E0 <;> simp [hg]
    exact h6.trans h5
  have hrm := measurable_pin (O := O) hP0
  have hsh := measurable_shift' (O := O)
  have hres : Measurable fun k : Fld (⊤ : Window) => restrictField O k :=
    N25_2.measurable_restrictField (U := ⊤) (W := O) le_top
  have hES : ∀ᵐ x ∂P, x ∈ E ↔ (reduceField (period p.q) (shift (restrictField O (h x)) (ζ x))).rep ∈ S := by
    filter_upwards [eA, ae_of_ae_map hZm (hZl.symm ▸ hSe)] with x h1 h2
    have e1 : x ∈ E ↔ Z x ∈ E0 := by
      show (b.wall (A x) ⊆ points O ∧ A x ∈ B) ↔ (b0.wall (A0 (Z x)) ⊆ points O ∧ A0 (Z x) ∈ B)
      rw [h1]
      rfl
    have e2 : b0.gauge.localize O (Z x) =
        (reduceField (period p.q) (shift (restrictField O (h x)) (ζ x))).rep := by
      obtain ⟨m, hm⟩ := rep_shift hP0 (shift (h x) (ζ x))
      have e3 : Z x = shift (shift (h x) (ζ x)) (m * period p.q) := hm
      show (reduceField (period p.q) (restrictField O (Z x))).rep = _
      refine congrArg ModField.rep ?_
      exact PlaneLocal.reduce_restrict (O := O) (period p.q) (h x) (ζ x) m (Z x) e3
    exact e1.trans (h2.trans (by rw [e2]))
  have hEn : NullMeasurableSet E P := by
    have h1 : AEMeasurable (fun x => (reduceField (period p.q) (shift (restrictField O (h x)) (ζ x))).rep) P := by
      have hpair' : AEMeasurable (fun x => ((h x : Fld (⊤ : Window)), ζ x)) P := hpair
      have hg : Measurable fun y : Fld (⊤ : Window) × ℝ =>
          (reduceField (period p.q) (shift (restrictField O y.1) y.2)).rep :=
        hrm.comp (hsh.comp ((hres.comp measurable_fst).prodMk measurable_snd))
      have h2 := PlaneLocal.aemeas_of_pair (P := P)
        (fun (k : Fld (⊤ : Window)) (z : ℝ) => (reduceField (period p.q) (shift (restrictField O k) z)).rep) hg
        (fun x => (h x : Fld (⊤ : Window))) ζ hpair'
      exact h2
    exact (h1.nullMeasurable hS).congr (eventuallyEq_set.2 (hES.mono fun x hx => hx.symm))
  exact contain (p := p) hP0 hr hμ hh.1 hQ hζ.1 O hS hEn hES hrm (measurable_pin hr) hres hsh

end IGBlueprint.PrintedIV
