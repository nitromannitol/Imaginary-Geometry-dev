import MoT.Pf.S01_E2
import MoT.Pf.S01_E5b
import MoT.TopExc

/-!
# 1.E5: two independent excursions have no common one-sided minimum

The Brownian statement (`S01_E5b`) is carried to the excursions by absolute continuity (1.E2), one
coordinate at a time, using independence.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace MoT.Pf.S01_E5

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℝ} {X Y : ℝ → Ω → ℝ}

/-- Indices of the countably many times which are looked at. -/
abbrev Idx : Type := ℕ ⊕ (Bool × ℕ × ℕ)

/-- The largest increase from a point of a segment to its far end, read along the countable set of times. -/
noncomputable def gap (e : Bool) (v : Idx → ℝ) (k : ℕ) : ℝ := ⨆ n, (v (Sum.inl k) - v (Sum.inr (e, k, n)))

lemma measurable_gap (e : Bool) : Measurable fun v : Idx → ℝ => gap e v :=
  measurable_pi_iff.2 fun _ => Measurable.iSup fun _ => (measurable_pi_apply _).sub (measurable_pi_apply _)

lemma gap_add (e : Bool) (c : ℝ) (v : Idx → ℝ) : gap e (fun i => c + v i) = gap e v := by
  funext k
  simp only [gap, add_sub_add_left_eq_sub]

/-- The set of pairs of value sequences for which both gaps vanish together. -/
def bad (e₁ e₂ : Bool) : Set ((Idx → ℝ) × (Idx → ℝ)) := {p | Hit (gap e₁ p.1) (gap e₂ p.2)}

lemma measurableSet_bad (e₁ e₂ : Bool) : MeasurableSet (bad e₁ e₂) :=
  measurableSet_hit ((measurable_gap e₁).comp measurable_fst) ((measurable_gap e₂).comp measurable_snd)

/-- Brownian values at countably many times have one law. -/
lemma map_seq_eq {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {β₁ : ℝ≥0 → Ω₁ → ℝ} {β₂ : ℝ≥0 → Ω₂ → ℝ} (h₁ : IsPreBrownianReal β₁ P₁) (h₂ : IsPreBrownianReal β₂ P₂)
    (t : Idx → ℝ≥0) : P₁.map (fun ω i => β₁ (t i) ω) = P₂.map (fun ω i => β₂ (t i) ω) := by
  have := h₁.isGaussianProcess.isProbabilityMeasure
  have := h₂.isGaussianProcess.isProbabilityMeasure
  have m₁ : ∀ i, AEMeasurable (fun ω => β₁ (t i) ω) P₁ := fun i =>
    (h₁.isGaussianProcess.hasGaussianLaw_eval (t i)).aemeasurable
  have m₂ : ∀ i, AEMeasurable (fun ω => β₂ (t i) ω) P₂ := fun i =>
    (h₂.isGaussianProcess.hasGaussianLaw_eval (t i)).aemeasurable
  have fin : ∀ J : Finset Idx, P₁.map (fun ω => J.restrict fun i => β₁ (t i) ω) =
      P₂.map (fun ω => J.restrict fun i => β₂ (t i) ω) := by
    intro J
    set ρ : (J.image t → ℝ) → (J → ℝ) := fun v k => v ⟨t k.1, Finset.mem_image_of_mem t k.2⟩ with hρ
    have hρm : Measurable ρ := measurable_pi_iff.2 fun k => measurable_pi_apply _
    have a₁ := h₁.hasLaw (J.image t)
    have a₂ := h₂.hasLaw (J.image t)
    have e₁ := AEMeasurable.map_map_of_aemeasurable hρm.aemeasurable a₁.aemeasurable
    have e₂ := AEMeasurable.map_map_of_aemeasurable hρm.aemeasurable a₂.aemeasurable
    rw [a₁.map_eq] at e₁
    rw [a₂.map_eq] at e₂
    exact e₁.symm.trans e₂
  have l₁ := isProjectiveLimit_map (P := P₁) (X := fun i ω => β₁ (t i) ω) (aemeasurable_pi_iff.2 m₁)
  have l₂ := isProjectiveLimit_map (P := P₂) (X := fun i ω => β₂ (t i) ω) (aemeasurable_pi_iff.2 m₂)
  simp_rw [← fin] at l₂
  exact l₁.unique l₂

/-- **Transfer.** A shift-invariant event of the values at countably many times in `[a,b]` which independent
Brownian motions miss is missed by independent excursions. -/
lemma transfer {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < T) (hX : MoT.Top.IsBrownianExcursion T X P)
    (hY : MoT.Top.IsBrownianExcursion T Y P) (hXY : MoT.Top.IndepOn T X Y P) (τ : Idx → Icc a b)
    {A : Set ((Idx → ℝ) × (Idx → ℝ))} (hA : MeasurableSet A)
    (hshift : ∀ (v w : Idx → ℝ) (c₁ c₂ : ℝ), (fun i => c₁ + v i, fun i => c₂ + w i) ∈ A ↔ (v, w) ∈ A)
    (hBM : ∀ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (w₁ w₂ : ℝ≥0 → Ω' → ℝ), BMPair w₁ w₂ P' →
      ∀ᵐ ω ∂P', (fun i => w₁ ((τ i).1 - a).toNNReal ω, fun i => w₂ ((τ i).1 - a).toNNReal ω) ∉ A) :
    ∀ᵐ ω ∂P, (fun i => X (τ i).1 ω, fun i => Y (τ i).1 ω) ∉ A := by
  obtain ⟨Ω', _, P', B, hB, hi, hlaw⟩ := hX.law
  have := (hB 0).isGaussianProcess.isProbabilityMeasure
  have : IsProbabilityMeasure P := ⟨by
    have h := (hlaw ∅).measure_mem_eq MeasurableSet.univ
    simpa using h⟩
  obtain ⟨w₁, m1, c1, e1⟩ := QuantumZipper.CharFun.exists_good_version (hB 0)
  obtain ⟨w₂, m2, c2, e2⟩ := QuantumZipper.CharFun.exists_good_version (hB 1)
  have pre1 : IsPreBrownianReal w₁ P' :=
    (hB 0).toIsPreBrownianReal.congr fun t => e1.mono fun ω h => (h t).symm
  have pre2 : IsPreBrownianReal w₂ P' :=
    (hB 1).toIsPreBrownianReal.congr fun t => e2.mono fun ω h => (h t).symm
  have hpair : BMPair w₁ w₂ P' :=
    { pre₁ := pre1
      pre₂ := pre2
      meas₁ := m1
      meas₂ := m2
      cont₁ := c1
      cont₂ := c2
      indep := (hi.indepFun (show (0 : Fin 3) ≠ 1 by decide)).congr
        (e1.mono fun ω h => funext fun t => (h t).symm) (e2.mono fun ω h => funext fun t => (h t).symm) }
  set t : Idx → ℝ≥0 := fun i => ((τ i).1 - a).toNNReal with ht
  set ν : Measure (Idx → ℝ) := P'.map (fun ω i => w₁ (t i) ω) with hν
  have W1 : Measurable fun ω i => w₁ (t i) ω := measurable_pi_iff.2 fun i => m1 _
  have W2 : Measurable fun ω i => w₂ (t i) ω := measurable_pi_iff.2 fun i => m2 _
  -- the two excursions, seen at these times
  have mem : ∀ i, (τ i).1 ∈ Icc (0 : ℝ) T := fun i => ⟨ha.le.trans (τ i).2.1, (τ i).2.2.trans hb.le⟩
  have aem : ∀ {Z : ℝ → Ω → ℝ}, MoT.Top.IsBrownianExcursion T Z P →
      AEMeasurable (fun ω i => Z (τ i).1 ω) P := by
    intro Z hZ
    obtain ⟨Ω'', _, P'', B'', -, -, hl⟩ := hZ.law
    refine aemeasurable_pi_iff.2 fun i => ?_
    exact (measurable_pi_apply (⟨⟨(τ i).1, mem i⟩, Finset.mem_singleton_self _⟩ :
      ({⟨(τ i).1, mem i⟩} : Finset (Icc (0 : ℝ) T)))).comp_aemeasurable (hl _).aemeasurable_fst
  have aX := aem hX
  have aY := aem hY
  set μX : Measure (Idx → ℝ) := P.map (fun ω i => X (τ i).1 ω) with hμX
  set μY : Measure (Idx → ℝ) := P.map (fun ω i => Y (τ i).1 ω) with hμY
  have hind : P.map (fun ω => (fun i => X (τ i).1 ω, fun i => Y (τ i).1 ω)) = μX.prod μY := by
    have hρ : Measurable fun (g : Icc (0 : ℝ) T → ℝ) (i : Idx) => g ⟨(τ i).1, mem i⟩ :=
      measurable_pi_iff.2 fun i => measurable_pi_apply _
    have h : IndepFun (fun ω i => X (τ i).1 ω) (fun ω i => Y (τ i).1 ω) P := IndepFun.comp hXY hρ hρ
    exact (indepFun_iff_map_prod_eq_prod_map_map aX aY).1 h
  -- what the Brownian statement says about one coordinate
  have one : ∀ {Z : ℝ → Ω → ℝ}, MoT.Top.IsBrownianExcursion T Z P → ∀ {S : Set (Idx → ℝ)}, MeasurableSet S →
      (∀ (c : ℝ) (v : Idx → ℝ), (fun i => c + v i) ∈ S ↔ v ∈ S) → ν S = 0 →
      (P.map (fun ω i => Z (τ i).1 ω)) S = 0 := by
    intro Z hZ S hS hinv h0
    have hE : MeasurableSet {g : Icc a b → ℝ | (fun i => g (τ i)) ∈ S} :=
      (measurable_pi_iff.2 fun i => measurable_pi_apply (τ i)) hS
    have key := MoT.Pf.S01_E2.excursion_ac ha hab hb hZ hE (fun Ω'' _ P'' β hβ c => by
      have hlawβ : P''.map (fun ω i => β (t i) ω) = ν := map_seq_eq hβ.toIsPreBrownianReal pre1 t
      have mβ : AEMeasurable (fun ω i => β (t i) ω) P'' := aemeasurable_pi_iff.2 fun i =>
        (hβ.toIsPreBrownianReal.isGaussianProcess.hasGaussianLaw_eval (t i)).aemeasurable
      rw [← hlawβ, Measure.map_apply_of_aemeasurable mβ hS] at h0
      refine ae_iff.2 (measure_mono_null (fun ω hω => ?_) h0)
      exact (hinv c _).1 (not_not.1 hω))
    rw [Measure.map_apply_of_aemeasurable (aem hZ) hS]
    refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 key)
    exact fun hn => hn hω
  have hνν : (ν.prod ν) A = 0 := by
    have hlaw2 : P'.map (fun ω i => w₂ (t i) ω) = ν := map_seq_eq pre2 pre1 t
    have h : IndepFun (fun ω i => w₁ (t i) ω) (fun ω i => w₂ (t i) ω) P' :=
      hpair.indep.comp (measurable_pi_iff.2 fun i => measurable_pi_apply (t i))
        (measurable_pi_iff.2 fun i => measurable_pi_apply (t i))
    have h' := (indepFun_iff_map_prod_eq_prod_map_map W1.aemeasurable W2.aemeasurable).1 h
    rw [hlaw2] at h'
    rw [← h', Measure.map_apply (W1.prodMk W2) hA]
    refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 (hBM Ω' _ P' w₁ w₂ hpair))
    exact fun hn => hn hω
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff W1.aemeasurable).2 ‹_›
  have : IsProbabilityMeasure μX := (Measure.isProbabilityMeasure_map_iff aX).2 ‹_›
  have : IsProbabilityMeasure μY := (Measure.isProbabilityMeasure_map_iff aY).2 ‹_›
  -- replace the second coordinate
  have hνY : (ν.prod μY) A = 0 := by
    refine (Measure.measure_prod_null hA).2 ?_
    filter_upwards [(Measure.measure_prod_null hA).1 hνν] with v hv
    refine one hY (measurable_prodMk_left hA) (fun c w => ?_) hv
    have h := hshift v w 0 c
    simp only [zero_add] at h
    exact h
  -- and the first
  have hXY' : (μX.prod μY) A = 0 := by
    rw [Measure.prod_apply_symm hA] at hνY ⊢
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [(lintegral_eq_zero_iff (measurable_measure_prodMk_right hA)).1 hνY] with y hy
    refine one hX (measurable_prodMk_right hA) (fun c v => ?_) hy
    have h := hshift v y c 0
    simp only [zero_add] at h
    exact h
  rw [← hind, Measure.map_apply_of_aemeasurable (aX.prodMk aY) hA] at hXY'
  refine ae_iff.2 (measure_mono_null (fun ω hω => ?_) hXY')
  exact not_not.1 hω

/-! ## The times and the gaps of a continuous function -/

/-- The end `a` or `b`. -/
def en (a b : ℝ) (e : Bool) : ℝ := cond e b a

/-- A dense sequence of a closed interval. -/
noncomputable def dpt {c d : ℝ} (h : c ≤ d) (k : ℕ) : Icc c d :=
  haveI := (nonempty_Icc.2 h).to_subtype
  TopologicalSpace.denseSeq (Icc c d) k

lemma denseRange_dpt {c d : ℝ} (h : c ≤ d) : DenseRange (dpt h) := by
  have := (nonempty_Icc.2 h).to_subtype
  exact TopologicalSpace.denseRange_denseSeq (Icc c d)

lemma en_mem {a b : ℝ} (h : a ≤ b) (e : Bool) : en a b e ∈ Icc a b := by
  cases e
  · exact left_mem_Icc.2 h
  · exact right_mem_Icc.2 h

/-- The times: a dense set of `[c,d]` and, for each of its points, a dense set of the segment to either end. -/
noncomputable def times {a b c d : ℝ} (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) : Idx → Icc a b :=
  Sum.elim (fun k => ⟨(dpt hcd k).1, hac.trans (dpt hcd k).2.1, (dpt hcd k).2.2.trans hdb⟩)
    fun p => ⟨en a b p.1 + (dpt zero_le_one p.2.2).1 * ((dpt hcd p.2.1).1 - en a b p.1),
      (convex_Icc a b).add_smul_sub_mem (en_mem (hac.trans (hcd.trans hdb)) p.1)
        ⟨hac.trans (dpt hcd p.2.1).2.1, (dpt hcd p.2.1).2.2.trans hdb⟩ (dpt zero_le_one p.2.2).2⟩

/-- The function minus its minimum between an end and the present time. -/
noncomputable def F (a b : ℝ) (e : Bool) (f : ℝ → ℝ) (s : ℝ) : ℝ := f s - sInf (f '' uIcc (en a b e) s)

lemma image_uIcc_eq (f : ℝ → ℝ) (x s : ℝ) :
    f '' uIcc x s = (fun θ => f (x + θ * (s - x))) '' Icc (0 : ℝ) 1 := by
  rw [← segment_eq_uIcc, segment_eq_image', image_image]
  rfl

lemma continuous_F (a b : ℝ) (e : Bool) {f : ℝ → ℝ} (hf : Continuous f) : Continuous (F a b e f) := by
  refine hf.sub ?_
  simp only [image_uIcc_eq]
  exact isCompact_Icc.continuous_sInf (f := fun s θ : ℝ => f (en a b e + θ * (s - en a b e)))
    (hf.comp (continuous_const.add (continuous_snd.mul (continuous_fst.sub continuous_const))))

lemma gap_times {a b c d : ℝ} (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) (e : Bool) {f : ℝ → ℝ}
    (hf : Continuous f) (k : ℕ) :
    gap e (fun i => f (times hac hcd hdb i).1) k = F a b e f (dpt hcd k).1 := by
  set x := en a b e with hx
  set s := (dpt hcd k).1 with hs
  set g : Icc (0 : ℝ) 1 → ℝ := fun θ => f (x + θ.1 * (s - x)) with hg
  have gc : Continuous g := hf.comp (continuous_const.add (continuous_subtype_val.mul continuous_const))
  have : Nonempty (Icc (0 : ℝ) 1) := ⟨⟨0, le_rfl, zero_le_one⟩⟩
  obtain ⟨θ0, -, h0⟩ := isCompact_univ.exists_isMinOn univ_nonempty gc.continuousOn
  have hmin : ∀ θ, g θ0 ≤ g θ := fun θ => h0 (mem_univ θ)
  have hinf : sInf (f '' uIcc x s) = g θ0 := by
    rw [image_uIcc_eq]
    refine IsLeast.csInf_eq ⟨⟨θ0.1, θ0.2, rfl⟩, ?_⟩
    rintro _ ⟨θ, hθ, rfl⟩
    exact hmin ⟨θ, hθ⟩
  have hsup : ⨆ n, (f s - g (dpt zero_le_one n)) = f s - g θ0 := by
    have hle : ∀ n, f s - g (dpt zero_le_one n) ≤ f s - g θ0 := fun n => sub_le_sub_left (hmin _) _
    refine le_antisymm (ciSup_le hle) (le_of_forall_pos_lt_add fun ε hε => ?_)
    have ho : IsOpen {θ | g θ < g θ0 + ε} := isOpen_lt gc continuous_const
    obtain ⟨n, hn⟩ := (denseRange_dpt zero_le_one).exists_mem_open ho ⟨θ0, lt_add_of_pos_right _ hε⟩
    have hn' : g (dpt zero_le_one n) < g θ0 + ε := hn
    have := le_ciSup (f := fun n => f s - g (dpt zero_le_one n)) ⟨_, forall_mem_range.2 hle⟩ n
    linarith
  rw [F, ← hx, hinf, ← hsup]
  rfl

/-- Both gaps vanish somewhere on `[c,d]` exactly when the countably many values are in the bad set. -/
lemma mem_bad_iff {a b c d : ℝ} (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) (e₁ e₂ : Bool) {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    (fun i => f (times hac hcd hdb i).1, fun i => g (times hac hcd hdb i).1) ∈ bad e₁ e₂ ↔
      ∃ s ∈ Icc c d, F a b e₁ f s = 0 ∧ F a b e₂ g s = 0 := by
  have : Nonempty (Icc c d) := (nonempty_Icc.2 hcd).to_subtype
  have h₁ : gap e₁ (fun i => f (times hac hcd hdb i).1) = fun k => F a b e₁ f (dpt hcd k).1 :=
    funext fun k => gap_times hac hcd hdb e₁ hf k
  have h₂ : gap e₂ (fun i => g (times hac hcd hdb i).1) = fun k => F a b e₂ g (dpt hcd k).1 :=
    funext fun k => gap_times hac hcd hdb e₂ hg k
  show Hit _ _ ↔ _
  rw [h₁, h₂, hit_iff (α := Icc c d) (F := fun s => F a b e₁ f s.1) (G := fun s => F a b e₂ g s.1)
    ((continuous_F a b e₁ hf).comp continuous_subtype_val)
    ((continuous_F a b e₂ hg).comp continuous_subtype_val) (denseRange_dpt hcd)]
  exact ⟨fun ⟨x, h⟩ => ⟨x.1, x.2, h⟩, fun ⟨s, hs, h⟩ => ⟨⟨s, hs⟩, h⟩⟩

/-- The Brownian statement in the times of `[a,b]`. -/
lemma brownian_not_bad {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} {w₁ w₂ : ℝ≥0 → Ω' → ℝ}
    (h : BMPair w₁ w₂ P') {a b c d : ℝ} (hac : a < c) (hcd : c ≤ d) (hdb : d < b) (e₁ e₂ : Bool) :
    ∀ᵐ ω ∂P', (fun i => w₁ ((times hac.le hcd hdb.le i).1 - a).toNNReal ω,
      fun i => w₂ ((times hac.le hcd hdb.le i).1 - a).toNNReal ω) ∉ bad e₁ e₂ := by
  set φ : ℝ → ℝ≥0 := fun t => (t - a).toNNReal with hφ
  have φc : Continuous φ := continuous_real_toNNReal.comp (continuous_id.sub continuous_const)
  have φm : Monotone φ := fun x y hxy => Real.toNNReal_le_toNNReal (sub_le_sub_right hxy a)
  have hγ : φ c ≠ 0 := (Real.toNNReal_pos.2 (sub_pos.2 hac)).ne'
  have hδL : φ d < φ b :=
    (Real.toNNReal_lt_toNNReal_iff (sub_pos.2 (hac.trans_le (hcd.trans hdb.le)))).2 (sub_lt_sub_right hdb a)
  filter_upwards [ae_not_both_Q h hγ (φm hcd) hδL e₁ e₂] with ω hω hbad
  have img : ∀ (w : ℝ≥0 → ℝ) (e : Bool) (s : ℝ),
      F a b e (fun t => w (φ t)) s = Q (φ b) e w (φ s) := by
    intro w e s
    have hen : φ (en a b e) = cond e (φ b) 0 := by
      cases e
      · simp [en, hφ]
      · rfl
    have h1 : φ '' uIcc (en a b e) s = uIcc (φ (en a b e)) (φ s) :=
      Subset.antisymm φm.mapsTo_uIcc.image_subset (intermediate_value_uIcc φc.continuousOn)
    rw [F, Q, ← hen, ← h1, image_image]
  obtain ⟨s, hs, h1, h2⟩ := (mem_bad_iff hac.le hcd hdb.le e₁ e₂ (f := fun t => w₁ (φ t) ω)
    (g := fun t => w₂ (φ t) ω) ((h.cont₁ ω).comp φc) ((h.cont₂ ω).comp φc)).1 hbad
  rw [img (fun r => w₁ r ω)] at h1
  rw [img (fun r => w₂ r ω)] at h2
  exact hω (φ s) ⟨φm hs.1, φm hs.2⟩ ⟨h1, h2⟩

/-! ## The theorem -/

/-- **E5.** Two independent excursions have no common one-sided local minimum. -/
theorem no_common_oneSidedMin (hT : 0 < T) (hX : MoT.Top.IsBrownianExcursion T X P)
    (hY : MoT.Top.IsBrownianExcursion T Y P) (hXY : MoT.Top.IndepOn T X Y P) :
    ∀ᵐ ω ∂P, ∀ t ∈ Ioo 0 T, ¬ (MoT.Top.OneSidedMin T (X · ω) t ∧ MoT.Top.OneSidedMin T (Y · ω) t) := by
  have main : ∀ᵐ ω ∂P, ∀ q : ℚ × ℚ × ℚ × ℚ × Bool × Bool, ∀ (h0 : (0 : ℝ) < q.1) (hac : (q.1 : ℝ) < q.2.2.1)
      (hcd : (q.2.2.1 : ℝ) ≤ q.2.2.2.1) (hdb : (q.2.2.2.1 : ℝ) < q.2.1) (hbT : (q.2.1 : ℝ) < T),
      (fun i => X (times hac.le hcd hdb.le i).1 ω, fun i => Y (times hac.le hcd hdb.le i).1 ω) ∉
        bad q.2.2.2.2.1 q.2.2.2.2.2 := by
    refine ae_all_iff.2 fun ⟨a, b, c, d, e₁, e₂⟩ => ?_
    by_cases h : (0 : ℝ) < a ∧ (a : ℝ) < c ∧ (c : ℝ) ≤ d ∧ (d : ℝ) < b ∧ (b : ℝ) < T
    · obtain ⟨h0, hac, hcd, hdb, hbT⟩ := h
      have key := transfer h0 (hac.trans_le (hcd.trans hdb.le)) hbT hX hY hXY (times hac.le hcd hdb.le)
        (measurableSet_bad e₁ e₂) (fun v w c₁ c₂ => by
          show Hit _ _ ↔ Hit _ _
          rw [gap_add, gap_add])
        (fun Ω' _ P' w₁ w₂ hw => brownian_not_bad hw hac hcd hdb e₁ e₂)
      filter_upwards [key] with ω hω _ _ _ _ _
      exact hω
    · exact ae_of_all _ fun ω h0 hac hcd hdb hbT => absurd ⟨h0, hac, hcd, hdb, hbT⟩ h
  filter_upwards [main, hX.continuousOn, hY.continuousOn] with ω hω cX cY t ht hboth
  obtain ⟨⟨s₁, hs₁, ne₁, min₁⟩, s₂, hs₂, ne₂, min₂⟩ := hboth
  -- rational times around `t`, inside the two intervals of minimality
  set l : ℝ := max 0 (max (if s₁ < t then s₁ else 0) (if s₂ < t then s₂ else 0)) with hl
  set u : ℝ := min T (min (if t < s₁ then s₁ else T) (if t < s₂ then s₂ else T)) with hu
  have hlt : l < t := by
    refine max_lt ht.1 (max_lt ?_ ?_) <;> split_ifs with h
    exacts [h, ht.1, h, ht.1]
  have htu : t < u := by
    refine lt_min ht.2 (lt_min ?_ ?_) <;> split_ifs with h
    exacts [h, ht.2, h, ht.2]
  obtain ⟨a, hla, hat⟩ := exists_rat_btwn hlt
  obtain ⟨b, htb, hbu⟩ := exists_rat_btwn htu
  obtain ⟨c, hac, hct⟩ := exists_rat_btwn hat
  obtain ⟨d, htd, hdb⟩ := exists_rat_btwn htb
  have h0 : (0 : ℝ) < a := (le_max_left _ _).trans_lt hla
  have hbT : (b : ℝ) < T := hbu.trans_le (min_le_left _ _)
  have hcd : (c : ℝ) ≤ d := (hct.trans htd).le
  -- the end on the side of the witness
  have side : ∀ s : ℝ, s ≠ t → (if s < t then s else 0) ≤ l → u ≤ (if t < s then s else T) →
      en a b (decide (t < s)) ∈ uIcc s t := by
    intro s hne h1 h2
    rcases lt_or_gt_of_ne hne with h | h
    · rw [if_pos h] at h1
      rw [decide_eq_false h.le.not_gt]
      exact mem_uIcc.2 (Or.inl ⟨h1.trans hla.le, hat.le⟩)
    · rw [if_pos h] at h2
      rw [decide_eq_true h]
      exact mem_uIcc.2 (Or.inr ⟨htb.le, hbu.le.trans h2⟩)
  have m₁ := side s₁ ne₁ ((le_max_left _ _).trans (le_max_right _ _)) ((min_le_right _ _).trans (min_le_left _ _))
  have m₂ := side s₂ ne₂ ((le_max_right _ _).trans (le_max_right _ _)) ((min_le_right _ _).trans (min_le_right _ _))
  -- continuous extensions of the two paths
  have ext : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc 0 T) → ∃ g : ℝ → ℝ, Continuous g ∧ EqOn g f (Icc 0 T) := by
    intro f hf
    exact ⟨IccExtend hT.le ((Icc 0 T).restrict f), hf.restrict.Icc_extend', fun x hx => by
      rw [IccExtend_of_mem _ _ hx]
      rfl⟩
  obtain ⟨f, fc, fe⟩ := ext cX
  obtain ⟨g, gc, ge⟩ := ext cY
  have zero : ∀ {Z h : ℝ → ℝ}, EqOn h Z (Icc 0 T) → ∀ s ∈ Icc 0 T, (∀ v ∈ uIcc s t, Z t ≤ Z v) →
      ∀ e, en a b e ∈ uIcc s t → F a b e h t = 0 := by
    intro Z h he s hs hmin e hm
    have sub : uIcc (en a b e) t ⊆ uIcc s t := uIcc_subset_uIcc hm right_mem_uIcc
    have sub' : uIcc s t ⊆ Icc 0 T := uIcc_subset_Icc hs (Ioo_subset_Icc_self ht)
    have : IsLeast (h '' uIcc (en a b e) t) (h t) := by
      refine ⟨mem_image_of_mem h right_mem_uIcc, ?_⟩
      rintro _ ⟨v, hv, rfl⟩
      rw [he (Ioo_subset_Icc_self ht), he (sub' (sub hv))]
      exact hmin v (sub hv)
    rw [F, this.csInf_eq, sub_self]
  have z₁ := zero fe s₁ hs₁ min₁ _ m₁
  have z₂ := zero ge s₂ hs₂ min₂ _ m₂
  refine hω (a, b, c, d, decide (t < s₁), decide (t < s₂)) h0 hac hcd hdb hbT ?_
  have mem : ∀ i, (times hac.le hcd hdb.le i).1 ∈ Icc (0 : ℝ) T := fun i =>
    ⟨h0.le.trans (times hac.le hcd hdb.le i).2.1, (times hac.le hcd hdb.le i).2.2.trans hbT.le⟩
  have eX : (fun i => X (times hac.le hcd hdb.le i).1 ω) = fun i => f (times hac.le hcd hdb.le i).1 :=
    funext fun i => (fe (mem i)).symm
  have eY : (fun i => Y (times hac.le hcd hdb.le i).1 ω) = fun i => g (times hac.le hcd hdb.le i).1 :=
    funext fun i => (ge (mem i)).symm
  show (fun i => X (times hac.le hcd hdb.le i).1 ω, fun i => Y (times hac.le hcd hdb.le i).1 ω) ∈
    bad (decide (t < s₁)) (decide (t < s₂))
  rw [eX, eY]
  exact (mem_bad_iff hac.le hcd hdb.le _ _ fc gc).2 ⟨t, ⟨hct.le, htd.le⟩, z₁, z₂⟩

end MoT.Pf.S01_E5
