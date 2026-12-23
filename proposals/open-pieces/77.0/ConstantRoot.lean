import IGBlueprint.S77Ordered
import IGBlueprint.S81Ends
/-
Root of `Constant` (node 77.0) over the whole of block Q (BlockQ.lean 7f6dd1ec8e95), igc-c1.
Check file: `bash mk-const.sh OUT` (BlockQ, the text of n77_5 over it, then this file).

Node texts used: 81.2 (domination), 81.3 (only its last clause, `Q ≪ R`), 77.5 (cor:commontail).
Not used: 78.x, 79.1, 80.x, 81.1.
The one hypothesis which is not a node text is `Pieces`: an observation `O` with the two stubs of
`retainedPair` (but an integer of its own), with `Nest`, `Selection` and `Measurability`.
81.2 speaks of `retainedPair`; it passes to `O` because `integerReference` charges every integer
(`transfer`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.QConst

abbrev Obs := Curve × Curve × ℤ

/-! ### Node texts, word for word (checked at the end against the statements) -/

def T81_2 : Prop :=
  ∀ (p : PairParameters) (_ : p.good) (j : ℝ × ℝ) (P : Measure DirectedPair)
    (_ : fixedEnds p j P),
    ∃ N : ℕ, ∃ E : ℕ → Set DirectedPair,
      Monotone E ∧ (∀ n, MeasurableSet (E n)) ∧ P (⋃ n, E n)ᶜ = 0 ∧
      ∀ n ≥ N, ∀ m ≥ n,
        ((P.restrict (E n)).map (tailStubObservation m ∘ Prod.fst)) ≪
          stubReference p j (-(m : ℝ)) (-(m : ℝ))

/-- The last clause of 81.3. -/
def T81_3 : Prop :=
  ∀ (p : PairParameters) (_ : p.good) (j : ℝ × ℝ),
    let R := twoCanonicalEnds p j
    ∀ Q : Measure ((PlaneRay × PlaneRay) × ℤ), Q ≪ R → IsProbabilityMeasure Q →
      ∀ V, commonTailValue Q (stubWithInteger p) V → ∃ c, ∀ᵐ x ∂Q, V x = c

def T77_5 : Prop :=
  ∀ (p : PairParameters) (_ : p.good) (P : Measure DirectedPair)
    (_ : OrderedResampling p P) (F : DirectedPair → ℝ) (_ : commonVariable P F),
    ∃ N : ℕ, ∀ s t : ℚ, s ≤ -(N : ℚ) → t ≤ -(N : ℚ) →
      let R := P.restrict {x | singleEnds x.1 s t}
      Recovers R (fun x => retainedPair x.1 s t) F

/-- `Constant` of Lib/N77_0Root.lean. -/
def Constant : Prop := ∀ (p : PairParameters), p.good → ∀ (j : ℝ × ℝ) (P : Measure DirectedPair),
  fixedEnds p j P → ∀ F, commonVariable P F → ∃ c, ∀ᵐ x ∂P, F x = c

/-! ### Named pieces -/

/-- The observation at the integer level `m`. -/
abbrev level (O : ℝ → ℝ → Curve → Obs) (m : ℕ) (A : Curve) : Obs := O (-(m : ℝ)) (-(m : ℝ)) A

/-- The observation carries the two stubs of `retainedPair`. -/
def Stubs (O : ℝ → ℝ → Curve → Obs) : Prop :=
  ∀ s t A, (O s t A).1 = orderedPrefix A s ∧ (O s t A).2.1 = orderedPrefix (invertedReverse A) t

/-- `O` gives `retainedPair` where both tips are single, and the observation at an early level
determines it at every earlier level by a measurable map `Φ`, which serves the canonical rays too. -/
def Nest (p : PairParameters) (j : ℝ × ℝ) (O : ℝ → ℝ → Curve → Obs)
    (Φ : ℕ → ℝ → ℝ → Obs → Obs) (T : ℝ → ℝ → Obs → Obs) : Prop :=
  (∀ m s t, Measurable (Φ m s t)) ∧ (∀ s t, Measurable (T s t)) ∧
  (∀ P, fixedEnds p j P → ∀ᵐ x ∂P,
    (∀ s t : ℚ, singleEnds x.1 s t → retainedPair x.1 s t = T s t (O s t x.1)) ∧
    ∀ (m : ℕ) (s t : ℚ), (s : ℝ) ≤ -(m : ℝ) → (t : ℝ) ≤ -(m : ℝ) →
      O s t x.1 = Φ m s t (level O m x.1)) ∧
  ∀ᵐ x ∂twoCanonicalEnds p j, ∀ m m' : ℕ, m ≤ m' →
    stubWithInteger p m' x = Φ m (-(m' : ℝ)) (-(m' : ℝ)) (stubWithInteger p m x)

/-- The selection step of cor:commontail: rational levels read off the observation at one FIXED
level `m` at which, for all large `n`, both tips are singly visited. -/
def Selection (p : PairParameters) (j : ℝ × ℝ) (O : ℝ → ℝ → Curve → Obs) : Prop :=
  ∀ P, fixedEnds p j P → ∀ m : ℕ,
    ∃ σ τ : ℕ → Obs → ℚ, (∀ n, Measurable (σ n)) ∧ (∀ n, Measurable (τ n)) ∧
      (∀ n o, (σ n o : ℝ) ≤ -(n : ℝ) ∧ (τ n o : ℝ) ≤ -(n : ℝ)) ∧
      ∀ᵐ x ∂P, ∀ᶠ n in atTop,
        singleEnds x.1 (σ n (level O m x.1)) (τ n (level O m x.1))

/-- Measurability of the observations. Without the first clause 81.2 says nothing
(`Measure.map` of a map that is not a.e. measurable is zero). -/
def Measurability (p : PairParameters) (j : ℝ × ℝ) (O : ℝ → ℝ → Curve → Obs) : Prop :=
  ∀ m : ℕ,
    (∀ P, fixedEnds p j P → AEMeasurable (fun x => tailStubObservation m x.1) P ∧
      AEMeasurable (fun x => level O m x.1) P) ∧
    (∀ β : ℝ, AEMeasurable (fun a : PlaneRay => a.prefixTo (-(m : ℝ)))
      (wpLaw p.q p.ρ (-β/Real.sqrt p.q))) ∧
    AEMeasurable (stubWithInteger p m) (twoCanonicalEnds p j)

def Pieces : Prop := ∀ (p : PairParameters), p.good → ∀ j : ℝ × ℝ,
  ∃ O Φ T, Stubs O ∧ Nest p j O Φ T ∧ Selection p j O ∧ Measurability p j O

/-! ### The integer reference has full support -/

theorem integer_total : weight Measure.count (fun j : ℤ => (1/2 : ℝ)^(j.natAbs+1)) univ ≠ ∞ := by
  have hs : Summable (fun j : ℤ => (1/2 : ℝ)^(j.natAbs+1)) := by
    have h := summable_geometric_two
    refine Summable.of_nat_of_neg_add_one ?_ ?_
    · refine (h.mul_left (1/2)).congr fun n => ?_
      rw [Int.natAbs_natCast, pow_succ']
    · refine (h.mul_left (1/4)).congr fun n => ?_
      have e : (-((n : ℤ) + 1)).natAbs = n+1 := by omega
      rw [e, pow_succ, pow_succ]; ring
  rw [weight, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_count,
    ← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs]
  exact ENNReal.ofReal_ne_top

theorem integer_atom (k : ℤ) : integerReference {k} ≠ 0 := by
  rw [integerReference, normalize, Measure.smul_apply, smul_eq_mul]
  refine mul_ne_zero (ENNReal.inv_ne_zero.2 integer_total) ?_
  rw [weight, withDensity_apply _ (MeasurableSet.singleton k), lintegral_singleton,
    Measure.count_singleton, mul_one]
  exact (ENNReal.ofReal_pos.2 (by positivity)).ne'

instance : IsProbabilityMeasure integerReference := by
  constructor
  rw [integerReference, normalize, Measure.smul_apply, smul_eq_mul]
  refine ENNReal.inv_mul_cancel (fun h => ?_) integer_total
  have h0 : weight Measure.count (fun j : ℤ => (1/2 : ℝ)^(j.natAbs+1)) {0} = 0 :=
    measure_mono_null (subset_univ _) h
  rw [weight, withDensity_apply _ (MeasurableSet.singleton _), lintegral_singleton,
    Measure.count_singleton, mul_one] at h0
  exact (ENNReal.ofReal_pos.2 (by positivity)).ne' h0

theorem integer_all {P : ℤ → Prop} (h : ∀ᵐ k ∂integerReference, P k) (k : ℤ) : P k :=
  (ae_iff_of_countable.1 h) k (integer_atom k)

/-! ### The canonical stubs and integer dominate the product reference -/

theorem wp_prob (p : PairParameters) (hp : p.good) (β : ℝ) :
    IsProbabilityMeasure (wpLaw p.q p.ρ (-β/Real.sqrt p.q)) := by
  have hρ : -2 < p.ρ := by
    have hl : 0 < lam p.q := by
      have : 0 < p.q := hp.1.1
      have : 0 < Real.sqrt p.q := Real.sqrt_pos.2 this
      unfold lam InteractingSLE.sleLambda
      exact div_pos Real.pi_pos this
    have e : p.ρ = p.r/lam p.q - 2 := by
      unfold PairParameters.ρ PairParameters.left PairParameters.right; ring
    have : 0 < p.r/lam p.q := div_pos (hp.2.1.trans hp.2.2) hl
    linarith
  exact (IGBlueprint.Lib.N38_6Fin.wp_law' _ hp.1.1 hρ).1

theorem swap_ρ (p : PairParameters) : p.swap.ρ = p.ρ := by
  unfold PairParameters.ρ PairParameters.left PairParameters.right PairParameters.swap
  ring

theorem stubWithInteger_shape (p : PairParameters) (m : ℕ) (a b : PlaneRay) :
    ∃ h : ℤ, ∀ k : ℤ, stubWithInteger p m ((a,b),k) =
      (a.prefixTo (-(m : ℝ)), b.prefixTo (-(m : ℝ)), k + h) := by
  set t := -(m : ℝ) with ht
  set y := (0 - circlePhase p a t - circlePhase p b t - angleCorrection p a t
    - angleCorrection p b t + (a.η t).arg + (b.η t).arg)/fullTurn with hy
  refine ⟨⌊y⌋, fun k => ?_⟩
  have hf : fullTurn ≠ 0 := by unfold fullTurn; positivity
  have e : (fullTurn*(k : ℝ) - circlePhase p a t - circlePhase p b t - angleCorrection p a t
      - angleCorrection p b t + (a.η t).arg + (b.η t).arg)/fullTurn = (k : ℝ) + y := by
    rw [hy]; field_simp; ring
  simp only [stubWithInteger, ← ht]
  rw [e, Int.floor_intCast_add]

theorem support (p : PairParameters) (hp : p.good) (j : ℝ × ℝ) (m : ℕ)
    (hpre : ∀ β : ℝ, AEMeasurable (fun a : PlaneRay => a.prefixTo (-(m : ℝ)))
      (wpLaw p.q p.ρ (-β/Real.sqrt p.q)))
    (hW : AEMeasurable (stubWithInteger p m) (twoCanonicalEnds p j)) :
    stubReference p j (-(m : ℝ)) (-(m : ℝ)) ≪
      (twoCanonicalEnds p j).map (stubWithInteger p m) := by
  have := wp_prob p hp j.1
  have := wp_prob p hp j.2
  set μ₁ := wpLaw p.q p.ρ (-j.1/Real.sqrt p.q) with h1
  set μ₂ := wpLaw p.q p.ρ (-j.2/Real.sqrt p.q) with h2
  set f := (hpre j.1).mk _ with hf
  set g := (hpre j.2).mk _ with hg
  have hfm : Measurable f := (hpre j.1).measurable_mk
  have hgm : Measurable g := (hpre j.2).measurable_mk
  have hfe : ∀ᵐ a ∂μ₁, a.prefixTo (-(m : ℝ)) = f a := (hpre j.1).ae_eq_mk
  have hge : ∀ᵐ b ∂μ₂, b.prefixTo (-(m : ℝ)) = g b := (hpre j.2).ae_eq_mk
  have href : stubReference p j (-(m : ℝ)) (-(m : ℝ)) =
      (μ₁.map f).prod ((μ₂.map g).prod integerReference) := by
    unfold stubReference canonicalStub
    have hq : p.swap.q = p.q := rfl
    rw [hq, swap_ρ, ← h1, ← h2, Measure.map_congr hfe, Measure.map_congr hge]
  refine Measure.AbsolutelyContinuous.mk fun S hS h0 => ?_
  rw [Measure.map_apply_of_aemeasurable hW hS] at h0
  have hae : ∀ᵐ z ∂twoCanonicalEnds p j, stubWithInteger p m z ∉ S :=
    measure_eq_zero_iff_ae_notMem.1 h0
  have h3 : ∀ᵐ ab ∂μ₁.prod μ₂, ∀ i : ℤ,
      (ab.1.prefixTo (-(m : ℝ)), ab.2.prefixTo (-(m : ℝ)), i) ∉ S := by
    unfold twoCanonicalEnds at hae
    rw [← h1, ← h2] at hae
    filter_upwards [Measure.ae_ae_of_ae_prod hae] with ab hab i
    obtain ⟨h, hh⟩ := stubWithInteger_shape p m ab.1 ab.2
    have := integer_all hab (i-h)
    rw [show (ab, i-h) = ((ab.1,ab.2), i-h) from rfl, hh, sub_add_cancel] at this
    exact this
  have h4 : ∀ᵐ a ∂μ₁, ∀ᵐ b ∂μ₂, ∀ i : ℤ, (f a, g b, i) ∉ S := by
    filter_upwards [Measure.ae_ae_of_ae_prod h3, hfe] with a ha hfa
    filter_upwards [ha, hge] with b hb hgb i
    rw [← hfa, ← hgb]; exact hb i
  rw [href, Measure.prod_apply hS, lintegral_eq_zero_iff (measurable_measure_prodMk_left hS),
    Filter.eventuallyEq_iff_exists_mem]
  have h5 : ∀ᵐ u ∂μ₁.map f, (μ₂.map g).prod integerReference (Prod.mk u ⁻¹' S) = 0 := by
    refine (ae_map_iff hfm.aemeasurable ?_).2 ?_
    · exact measurableSet_eq_fun (measurable_measure_prodMk_left hS) measurable_const
    filter_upwards [h4] with a ha
    have hS' : MeasurableSet (Prod.mk (f a) ⁻¹' S) := measurable_prodMk_left hS
    rw [Measure.prod_apply hS', lintegral_eq_zero_iff (measurable_measure_prodMk_left hS')]
    refine (ae_map_iff hgm.aemeasurable ?_).2 ?_
    · exact measurableSet_eq_fun (measurable_measure_prodMk_left hS') measurable_const
    filter_upwards [ha] with b hb
    have : (Prod.mk (g b) ⁻¹' (Prod.mk (f a) ⁻¹' S)) = ∅ :=
      eq_empty_of_forall_notMem fun i hi => hb i hi
    simp [this]
  exact h5.exists_mem

/-! ### 81.2 passes from the stubs to any integer -/

theorem transfer (ρ : Measure Obs) (l₁ l₂ : Measure Curve) [SFinite l₁] [SFinite l₂]
    (h : ρ.map (fun x => (x.1, x.2.1)) ≪ l₁.prod l₂) :
    ρ ≪ l₁.prod (l₂.prod integerReference) := by
  have hg : Measurable (fun x : Obs => (x.1, x.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  refine Measure.AbsolutelyContinuous.mk fun S hS h0 => ?_
  have hsec : ∀ k : ℤ, MeasurableSet {ab : Curve × Curve | (ab.1, ab.2, k) ∈ S} := fun k =>
    (measurable_fst.prodMk (measurable_snd.prodMk measurable_const)) hS
  have h1 : ∀ᵐ a ∂l₁, ∀ᵐ b ∂l₂, ∀ k : ℤ, (a, b, k) ∉ S := by
    rw [Measure.prod_apply hS, lintegral_eq_zero_iff (measurable_measure_prodMk_left hS)] at h0
    filter_upwards [h0] with a ha
    have ha' : ∀ᵐ bk ∂l₂.prod integerReference, bk ∉ Prod.mk a ⁻¹' S :=
      measure_eq_zero_iff_ae_notMem.1 ha
    filter_upwards [Measure.ae_ae_of_ae_prod ha'] with b hb k
    exact integer_all hb k
  have h2 : ∀ k : ℤ, ρ {x | (x.1, x.2.1, k) ∈ S} = 0 := by
    intro k
    have h3 : l₁.prod l₂ {ab : Curve × Curve | (ab.1, ab.2, k) ∈ S} = 0 := by
      rw [Measure.prod_apply (hsec k),
        lintegral_eq_zero_iff (measurable_measure_prodMk_left (hsec k))]
      filter_upwards [h1] with a ha
      exact measure_eq_zero_iff_ae_notMem.2 (ha.mono fun b hb => hb k)
    have h4 := h h3
    rwa [Measure.map_apply hg (hsec k)] at h4
  refine measure_mono_null (t := ⋃ k : ℤ, {x : Obs | (x.1, x.2.1, k) ∈ S}) (fun x hx => ?_)
    (measure_iUnion_null h2)
  exact mem_iUnion.2 ⟨x.2.2, hx⟩

/-! ### cor:commontail at integer levels -/

theorem commontail (h775 : T77_5) (p : PairParameters) (hp : p.good)
    (j : ℝ × ℝ) (O : ℝ → ℝ → Curve → Obs) (Φ : ℕ → ℝ → ℝ → Obs → Obs) (T : ℝ → ℝ → Obs → Obs)
    (hN : Nest p j O Φ T) (hS : Selection p j O)
    (P : Measure DirectedPair) (hP : fixedEnds p j P) (F : DirectedPair → ℝ)
    (hF : commonVariable P F) :
    ∃ f : ℕ → Obs → ℝ, (∀ m, Measurable (f m)) ∧
      ∀ m, ∀ᵐ x ∂P, f m (level O m x.1) = F x := by
  obtain ⟨N, hrec⟩ := h775 p hp P hP.1 F hF
  have key : ∀ s t : ℚ, ∃ g : Obs → ℝ, Measurable g ∧ (s ≤ -(N : ℚ) → t ≤ -(N : ℚ) →
      ∀ᵐ x ∂P, singleEnds x.1 s t → g (retainedPair x.1 s t) = F x) := by
    intro s t
    by_cases h : s ≤ -(N : ℚ) ∧ t ≤ -(N : ℚ)
    · obtain ⟨-, g, hg, he⟩ := hrec s t h.1 h.2
      exact ⟨g, hg, fun _ _ => ae_imp_of_ae_restrict he⟩
    · exact ⟨fun _ => 0, measurable_const, fun hs ht => absurd ⟨hs, ht⟩ h⟩
  choose g hg hge using key
  obtain ⟨hΦ, hT, hcurve, -⟩ := hN
  have hall : ∀ᵐ x ∂P, ∀ s t : ℚ, s ≤ -(N : ℚ) → t ≤ -(N : ℚ) → singleEnds x.1 s t →
      g s t (retainedPair x.1 s t) = F x := by
    refine ae_all_iff.2 fun s => ae_all_iff.2 fun t => ?_
    by_cases h : s ≤ -(N : ℚ) ∧ t ≤ -(N : ℚ)
    · filter_upwards [hge s t h.1 h.2] with x hx _ _ using hx
    · exact ae_of_all _ fun x hs ht => absurd ⟨hs, ht⟩ h
  have one : ∀ m : ℕ, ∃ f : Obs → ℝ, Measurable f ∧ ∀ᵐ x ∂P, f (level O m x.1) = F x := by
    intro m
    obtain ⟨σ, τ, hσ, hτ, hlev, hsel⟩ := hS P hP m
    set k : ℕ → Obs → ℝ := fun n o =>
      g (σ n o) (τ n o) (T (σ n o) (τ n o) (Φ m (σ n o) (τ n o) o)) with hk
    have hkm : ∀ n, Measurable (k n) := by
      intro n
      have G : Measurable (fun z : (ℚ × ℚ) × Obs =>
          g z.1.1 z.1.2 (T z.1.1 z.1.2 (Φ m z.1.1 z.1.2 z.2))) :=
        measurable_from_prod_countable_right fun q =>
          (hg q.1 q.2).comp ((hT (q.1 : ℝ) (q.2 : ℝ)).comp (hΦ m (q.1 : ℝ) (q.2 : ℝ)))
      exact G.comp (((hσ n).prodMk (hτ n)).prodMk measurable_id)
    refine ⟨fun o => limsup (fun n => k n o) atTop, Measurable.limsup hkm, ?_⟩
    filter_upwards [hall, hcurve P hP, hsel] with x hx hc hs
    have hev : ∀ᶠ n in atTop, k n (level O m x.1) = F x := by
      filter_upwards [hs, eventually_ge_atTop m, eventually_ge_atTop N] with n hn hmn hNn
      set s := σ n (level O m x.1) with hsdef
      set t := τ n (level O m x.1) with htdef
      have hsn : (s : ℝ) ≤ -(n : ℝ) := (hlev n _).1
      have htn : (t : ℝ) ≤ -(n : ℝ) := (hlev n _).2
      have hmn' : -(n : ℝ) ≤ -(m : ℝ) := neg_le_neg (by exact_mod_cast hmn)
      have hnN : -(n : ℝ) ≤ -(N : ℝ) := neg_le_neg (by exact_mod_cast hNn)
      simp only [hk, ← hsdef, ← htdef]
      rw [← hc.2 m s t (hsn.trans hmn') (htn.trans hmn'), ← hc.1 s t hn]
      refine hx s t ?_ ?_ hn
      · have : (s : ℝ) ≤ -(N : ℝ) := hsn.trans hnN
        exact_mod_cast this
      · have : (t : ℝ) ≤ -(N : ℝ) := htn.trans hnN
        exact_mod_cast this
    show limsup (fun n => k n (level O m x.1)) atTop = F x
    rw [limsup_congr hev, limsup_const]
  choose f hf hfe using one
  exact ⟨f, hf, hfe⟩

/-! ### The root -/

theorem constant_of (h812 : T81_2) (h813 : T81_3) (h775 : T77_5) (H : Pieces) : Constant := by
  intro p hp j P hP F hF
  have : IsProbabilityMeasure P := hP.1.1
  obtain ⟨O, Φ, T, hO, hN, hS, hM⟩ := H p hp j
  obtain ⟨f, hf, hrec⟩ := commontail h775 p hp j O Φ T hN hS P hP F hF
  obtain ⟨N₂, E, hE, hEm, hEc, hdom⟩ := h812 p hp j P hP
  obtain ⟨hΦ, -, hcurve, hray⟩ := hN
  have := wp_prob p hp j.1
  have := wp_prob p hp j.2
  have : IsProbabilityMeasure (twoCanonicalEnds p j) := by unfold twoCanonicalEnds; infer_instance
  have level : ∀ n ≥ N₂, ∃ c, ∀ᵐ x ∂P.restrict (E n), F x = c := by
    intro n hn
    set J := P.restrict (E n) with hJ
    by_cases hJ0 : J = 0
    · exact ⟨0, by rw [hJ0]; simp⟩
    set m₀ := n with hm₀
    have hJac : J ≪ P := Measure.absolutelyContinuous_of_le Measure.restrict_le_self
    have htail₀ : AEMeasurable (fun x => tailStubObservation m₀ x.1) J :=
      (((hM m₀).1 P hP).1).mono_ac hJac
    have hobs : AEMeasurable (fun x => level O m₀ x.1) J := (((hM m₀).1 P hP).2).mono_ac hJac
    set ν := J.map (fun x => level O m₀ x.1) with hν
    have hWa : AEMeasurable (stubWithInteger p m₀) (twoCanonicalEnds p j) := (hM m₀).2.2
    set W := hWa.mk _ with hWd
    have hWm : Measurable W := hWa.measurable_mk
    set μ := (twoCanonicalEnds p j).map W with hμ
    have hdomO : ν ≪ stubReference p j (-(m₀ : ℝ)) (-(m₀ : ℝ)) := by
      have h1 := hdom n hn m₀ le_rfl
      have hg : Measurable (fun x : Obs => (x.1, x.2.1)) :=
        measurable_fst.prodMk (measurable_fst.comp measurable_snd)
      have h2 := h1.map hg
      unfold stubReference at h2 ⊢
      have : IsFiniteMeasure (canonicalStub p j.1 (-(m₀ : ℝ))) := by
        unfold canonicalStub; infer_instance
      have : IsProbabilityMeasure (canonicalStub p.swap j.2 (-(m₀ : ℝ))) := by
        unfold canonicalStub
        rw [show p.swap.q = p.q from rfl, swap_ρ]
        exact ⟨by rw [Measure.map_apply_of_aemeasurable ((hM m₀).2.1 j.2) MeasurableSet.univ, preimage_univ,
          (wp_prob p hp j.2).measure_univ]⟩
      have := wp_prob p hp j.1
      refine transfer ν _ _ ?_
      have h3 : ((canonicalStub p j.1 (-(m₀ : ℝ))).prod
            ((canonicalStub p.swap j.2 (-(m₀ : ℝ))).prod integerReference)).map
          (fun x : Obs => (x.1, x.2.1)) =
          (canonicalStub p j.1 (-(m₀ : ℝ))).prod (canonicalStub p.swap j.2 (-(m₀ : ℝ))) := by
        have e : (fun x : Obs => (x.1, x.2.1)) = Prod.map id Prod.fst := rfl
        rw [e, ← Measure.map_prod_map _ _ measurable_id measurable_fst, Measure.map_id,
          Measure.map_fst_prod, measure_univ, one_smul]
      rw [h3] at h2
      have h4 : ν.map (fun x => (x.1, x.2.1)) =
          (J.map (tailStubObservation m₀ ∘ Prod.fst)).map (fun x => (x.1, x.2.1)) := by
        have htail₁ : AEMeasurable (tailStubObservation m₀ ∘ Prod.fst) J := htail₀
        rw [hν, AEMeasurable.map_map_of_aemeasurable hg.aemeasurable hobs,
          AEMeasurable.map_map_of_aemeasurable hg.aemeasurable htail₁]
        refine Measure.map_congr (ae_of_all _ fun x => ?_)
        exact Prod.ext (hO _ _ x.1).1 (hO _ _ x.1).2
      rw [h4]
      exact h2
    have hνμ : ν ≪ μ := by
      have h1 := hdomO.trans (support p hp j m₀ (hM m₀).2.1 hWa)
      rw [Measure.map_congr hWa.ae_eq_mk] at h1
      exact h1
    have hνuniv : ν univ = J univ := by
      rw [hν, Measure.map_apply_of_aemeasurable hobs MeasurableSet.univ, preimage_univ]
    have hν0 : ν univ ≠ 0 := by rw [hνuniv]; exact fun h => hJ0 (Measure.measure_univ_eq_zero.1 h)
    have : IsFiniteMeasure ν := ⟨by rw [hνuniv]; exact measure_lt_top _ _⟩
    set d := ν.rnDeriv μ with hd
    have hdm : Measurable d := Measure.measurable_rnDeriv _ _
    set Q₀ := (twoCanonicalEnds p j).withDensity (d ∘ W) with hQ₀
    have hQmap : Q₀.map W = ν := by
      have h1 : Q₀.map W = μ.withDensity d := by
        ext s hs
        rw [Measure.map_apply hWm hs, hQ₀, withDensity_apply _ (hWm hs), withDensity_apply _ hs,
          hμ, setLIntegral_map hs hdm hWm]
        rfl
      rw [h1]
      exact Measure.withDensity_rnDeriv_eq _ _ hνμ
    have hQ₀univ : Q₀ univ = ν univ := by
      rw [← hQmap, Measure.map_apply hWm MeasurableSet.univ, preimage_univ]
    set Q := (ν univ)⁻¹ • Q₀ with hQ
    have hQprob : IsProbabilityMeasure Q := by
      constructor
      rw [hQ, Measure.smul_apply, smul_eq_mul, hQ₀univ]
      exact ENNReal.inv_mul_cancel hν0 (measure_ne_top _ _)
    have hQR : Q ≪ twoCanonicalEnds p j :=
      Measure.smul_absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)
    set V : (PlaneRay × PlaneRay) × ℤ → ℝ := fun z =>
      limsup (fun m' => f m' (stubWithInteger p m' z)) atTop with hV
    set h : ℕ → Obs → ℝ := fun m o =>
      limsup (fun m' => f m' (Φ m (-(m' : ℝ)) (-(m' : ℝ)) o)) atTop with hh
    have hhm : ∀ m, Measurable (h m) := fun m =>
      Measurable.limsup fun m' => (hf m').comp (hΦ _ _ _)
    have hVh : ∀ m : ℕ, ∀ᵐ z ∂Q, h m (stubWithInteger p m z) = V z := by
      intro m
      refine hQR.ae_le ?_
      filter_upwards [hray] with z hz
      refine limsup_congr ?_
      filter_upwards [eventually_ge_atTop m] with m' hm'
      rw [hz m m' hm']
    have htail : commonTailValue Q (stubWithInteger p) V :=
      ⟨0, fun m _ => ⟨(hM m).2.2.mono_ac hQR, h m, hhm m, hVh m⟩⟩
    obtain ⟨c, hc⟩ := h813 p hp j Q hQR hQprob V htail
    refine ⟨c, ?_⟩
    have h2 : ∀ᵐ z ∂Q, h m₀ (W z) = c := by
      filter_upwards [hc, hVh m₀, hQR.ae_le hWa.ae_eq_mk] with z h1 h2 h3
      have h3' : stubWithInteger p m₀ z = W z := h3
      rw [← h3', h2, h1]
    have h3 : ∀ᵐ o ∂ν, h m₀ o = c := by
      have hms : MeasurableSet {o | h m₀ o = c} := measurableSet_eq_fun (hhm _) measurable_const
      have h4 : ∀ᵐ o ∂Q.map W, h m₀ o = c := (ae_map_iff hWm.aemeasurable hms).2 h2
      rw [hQ, Measure.map_smul, hQmap] at h4
      case hf => exact hWm.aemeasurable
      exact (Measure.ae_ennreal_smul_measure_iff
        (ENNReal.inv_ne_zero.2 (measure_ne_top _ _))).1 h4
    have h5 : ∀ᵐ x ∂J, h m₀ (level O m₀ x.1) = c := ae_of_ae_map hobs h3
    have h6 : ∀ᵐ x ∂J, ∀ m', f m' (level O m' x.1) = F x := hJac.ae_le (ae_all_iff.2 hrec)
    filter_upwards [h5, h6, hJac.ae_le (hcurve P hP)] with x h5 h6 h7
    rw [← h5]
    have hev : ∀ᶠ m' in atTop,
        f m' (Φ m₀ (-(m' : ℝ)) (-(m' : ℝ)) (level O m₀ x.1)) = F x := by
      filter_upwards [eventually_ge_atTop m₀] with m' hm'
      have hmm : ((-(m' : ℚ) : ℚ) : ℝ) ≤ -(m₀ : ℝ) := by
        push_cast; exact neg_le_neg (by exact_mod_cast hm')
      have ho : Φ m₀ (-(m' : ℝ)) (-(m' : ℝ)) (level O m₀ x.1) = level O m' x.1 := by
        have := h7.2 m₀ _ _ hmm hmm
        push_cast at this
        exact this.symm
      rw [ho]
      exact h6 m'
    show F x = limsup (fun m' => f m' (Φ m₀ (-(m' : ℝ)) (-(m' : ℝ)) (level O m₀ x.1))) atTop
    rw [limsup_congr hev, limsup_const]
  -- one constant along the increasing cover
  have hpos : ∃ n₀ ≥ N₂, P (E n₀) ≠ 0 := by
    by_contra hcon
    have h0 : ∀ n, P (E n) = 0 := fun n => by
      have h1 : P (E (max n N₂)) = 0 := by
        by_contra h2
        exact hcon ⟨_, le_max_right _ _, h2⟩
      exact measure_mono_null (hE (le_max_left _ _)) h1
    have hU : P (⋃ n, E n) = 0 := measure_iUnion_null h0
    have : P univ = 0 := by
      rw [← union_compl_self (⋃ n, E n)]
      exact measure_union_null hU hEc
    rw [measure_univ] at this
    exact one_ne_zero this
  obtain ⟨n₀, hn₀, hP₀⟩ := hpos
  obtain ⟨c, hc⟩ := level n₀ hn₀
  have hn : ∀ n, ∀ᵐ x ∂P, x ∈ E (max n n₀) → F x = c := by
    intro n
    obtain ⟨c', hc'⟩ := level (max n n₀) (hn₀.trans (le_max_right _ _))
    have : (ae (P.restrict (E n₀))).NeBot := by
      rw [ae_neBot]
      exact fun h => hP₀ (Measure.restrict_eq_zero.1 h)
    have h1 : ∀ᵐ x ∂P.restrict (E n₀), F x = c' :=
      ae_mono (Measure.restrict_mono (hE (le_max_right _ _)) le_rfl) hc'
    obtain ⟨x, hx, hx'⟩ := (hc.and h1).exists
    have e : c' = c := hx'.symm.trans hx
    exact e ▸ ae_imp_of_ae_restrict hc'
  refine ⟨c, ?_⟩
  have hmem : ∀ᵐ x ∂P, x ∈ ⋃ n, E n := measure_eq_zero_iff_ae_notMem.1 hEc |>.mono fun x hx => by
    simpa using hx
  filter_upwards [ae_all_iff.2 hn, hmem] with x hx hm
  obtain ⟨n, hn⟩ := mem_iUnion.1 hm
  exact hx n (hE (le_max_left _ _) hn)

/-! ### The hypotheses are the node texts -/

example : T81_2 := @n81_2
example : T81_3 := fun p hp j => (n81_3 p hp j).2.2
example : T77_5 := @n77_5

#print axioms constant_of

end IGBlueprint.QConst
