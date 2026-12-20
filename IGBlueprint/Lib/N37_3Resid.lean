import IGBlueprint.Lib.N37_3Split

/-!
# Node 37.3: record stops of the glued graph at the caps

The glued graph of a general mean agrees with the `j`-th cap graph before the `j`-th cap exit.
A record stop of the glued graph is therefore one of the cap graph on the event that it comes
before the exit.

* **`recordStop_cap`**: for a measurable version `G'` of the glued graph and a record stop `S` of
  its law, each cap graph has a record stop `S_j` with `S_j (capG h j) = S (G' h)` almost surely on
  `{S (G' h) < exit_j}`, and the two events `{S (G' h) < exit_j}`, `{S_j (capG h j) < exit_j}` agree.
* `map_capShift`: the shifted field of the `j`-th cap has the law of mean `u₀ + w_j`.
* `fwdHull_eq_local`, `fwdMapInv_eq_local`, `active_eq_local`, `active_glue`: the active field at
  `s` sees the driver only near `[0, s]`; the glued stage has the active field of the cap stage
  before the cap exit (the glued driver is continuous only before its lifetime).
* `capA`, `stopped_mem_capA_iff`, `lt_iff_stopped`, `lt_iff_stopped_glue`: the event that the stop
  comes before a cap exit is an event of the stopped stage.
* `given_of_cover`: `Given` on a countable cover by events of the conditioning variable.
* **`kernel_glue`**: the kernel clause of the glued graph for `v` from the kernels of the cap graphs
  at their record stops, with one mean `M` for all caps, and `M` carried.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N37_3Rs

open IGBlueprint IGBlueprint.RootData IGBlueprint.Lib.N37_3Ed IGBlueprint.Lib.N37_3Kl
open IGBlueprint.Lib.N37_3Sp

/-! ### The active field depends on the driver up to the stop -/

/-- **The hull at `t` depends only on the driver near `[0, t]`**: one of the drivers continuous,
the other arbitrary, agreeing on `[0, c]` with `t < c`. -/
theorem fwdHull_eq_local {V V' : ℝ → ℝ} (hV' : Continuous V') {t c : ℝ} (ht : 0 ≤ t) (htc : t < c)
    (h : ∀ r ∈ Icc (0 : ℝ) c, V r = V' r) :
    QuantumZipper.fwdHull V t = QuantumZipper.fwdHull V' t := by
  ext z
  by_cases hz : z ∈ QuantumZipper.H
  · have h' : ∀ r ∈ Icc (0 : ℝ) t, V r = V' r := fun r hr => h r ⟨hr.1, hr.2.trans htc.le⟩
    constructor
    · intro hK
      by_contra hK'
      obtain ⟨u, hu⟩ := QuantumZipper.exists_isForwardSol_of_not_mem_fwdHull ht hz hK'
      have hut : 0 < (u t).im := QuantumZipper.FwdClock.sol_im_pos hV' hz hu ⟨ht, le_rfl⟩
      obtain ⟨ε, hε, v, hv⟩ := QuantumZipper.exists_isForwardSol_small
        (W := fun r => V' (t + r) - V' t) (by fun_prop) hut
      set ε' := min ε (c - t) with hε'
      have hε'0 : 0 < ε' := lt_min hε (by linarith)
      have hv' : QuantumZipper.IsForwardSol (fun r => V' (t + r) - V' t) (u t) ε' v :=
        ⟨hv.1.mono (Icc_subset_Icc le_rfl (min_le_left _ _)),
          fun r hr => hv.2 r ⟨hr.1, hr.2.trans (min_le_left _ _)⟩⟩
      have hglue := QuantumZipper.isForwardSol_glue ht hε'0.le hu hv'
      have hglue' := QuantumZipper.isForwardSol_congr_drive (W' := V)
        (fun r hr => (h r ⟨hr.1, hr.2.trans (by linarith [min_le_right ε (c - t)])⟩).symm) hglue
      have h1 := QuantumZipper.ofReal_le_swallowTime (by linarith) ⟨_, hglue'⟩
      have h2 : ENNReal.ofReal t < ENNReal.ofReal (t + ε') :=
        (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
      exact absurd (hK.2.trans_lt (h2.trans_le h1)) (lt_irrefl _)
    · intro hK
      by_contra hK'
      obtain ⟨u, hu⟩ := QuantumZipper.exists_isForwardSol_of_not_mem_fwdHull ht hz hK'
      exact ((InteractingSLE.YuanCorollary13.not_mem_fwdHull_iff hV' ht hz).2
        ⟨u, QuantumZipper.isForwardSol_congr_drive h' hu⟩) hK
  · exact ⟨fun h' => absurd h'.1 hz, fun h' => absurd h'.1 hz⟩

open Classical in
theorem fwdMapInv_eq_local {V V' : ℝ → ℝ} (hV' : Continuous V') {t c : ℝ} (ht : 0 ≤ t)
    (htc : t < c) (h : ∀ r ∈ Icc (0 : ℝ) c, V r = V' r) :
    QuantumZipper.fwdMapInv V t = QuantumZipper.fwdMapInv V' t := by
  have hK := fwdHull_eq_local hV' ht htc h
  have hM : QuantumZipper.fwdMap V t = QuantumZipper.fwdMap V' t :=
    QuantumZipper.CharFunRhs.fwdMap_eq_of_eqOn fun r hr => h r ⟨hr.1, hr.2.trans htc.le⟩
  have key : ∀ P Q : ℂ → Prop, P = Q →
      (if h : ∃! z', P z' then h.choose else (0 : ℂ)) =
        (if h : ∃! z', Q z' then h.choose else (0 : ℂ)) := by
    rintro P Q rfl
    rfl
  funext w
  exact key _ _ (funext fun z' => by rw [hK, hM])

/-- **The active field at `s` depends only on the driver near `[0, s]`.** -/
theorem active_eq_local {a b : Stage} (hb : Continuous b.toDrive.realDriver) {s : ℝ≥0} {c : ℝ}
    (hsc : (s : ℝ) < c) (h : ∀ r ∈ Icc (0 : ℝ) c, a.toDrive.realDriver r = b.toDrive.realDriver r)
    (q : ℝ) (g : HField) : a.active q g s = b.active q g s := by
  have e1 : QuantumZipper.fwdMapInv a.toDrive.realDriver s =
      QuantumZipper.fwdMapInv b.toDrive.realDriver s := fwdMapInv_eq_local hb s.2 hsc h
  have e2 : QuantumZipper.logDerivFwd a.toDrive.realDriver s =
      QuantumZipper.logDerivFwd b.toDrive.realDriver s :=
    QuantumZipper.CharFunRhs.logDerivFwd_eq_of_eqOn s.2 fun r hr => h r ⟨hr.1, hr.2.trans hsc.le⟩
  simp only [Stage.active, Stage.unzip, e1, e2]

/-- **The glued stage has the active field of the `j`-th stage before the `j`-th time.** -/
theorem active_glue {b : ℕ → Stage} {τ : ℕ → ℝ≥0} (hb : Consistent b τ) {j : ℕ}
    (hc : Continuous (b j).W) {s : ℝ≥0} (hs : s < τ j) (q : ℝ) (g : HField) :
    (glueSt b τ).active q g s = (b j).active q g s := by
  refine active_eq_local (hc.comp continuous_real_toNNReal) (c := ((s + τ j) / 2 : ℝ≥0))
    ?_ (fun r hr => ?_) q g
  · have : (s : ℝ) < τ j := hs
    push_cast; linarith
  · have hr' : r.toNNReal < τ j := by
      have h2 : ((s + τ j) / 2 : ℝ≥0) < τ j := by
        rw [← NNReal.coe_lt_coe]; push_cast
        have : (s : ℝ) < τ j := hs
        linarith
      exact lt_of_le_of_lt (Real.toNNReal_le_iff_le_coe.2 hr.2) h2
    exact (glueSt_apply hb hr').2.1

/-! ### The event before a cap exit, read on the stopped stage -/

section Exit

open IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.PathMeasurable

attribute [local instance] sphMetric sph_secondCountable sph_borel

/-- Stopped stages whose trace has not met `T`. -/
def capA (T : Set Sph) : Set Stage := {z | ¬ (N37_3.eT T z ≤ z.life ∨ pt (z.η 0) ∈ T)}

theorem measurableSet_capA {T : Set Sph} (hT : IsClosed T) : MeasurableSet (capA T) :=
  ((measurableSet_le (N37_3.measurable_eT T) PathMeasurable.measurable_life).union
    ((measurable_pt.comp (measurable_eta_at 0)) hT.measurableSet)).compl

theorem eT_of_life_zero (T : Set Sph) {z : Stage} (hz : z.life = 0) : N37_3.eT T z = ⊤ := by
  refine top_le_iff.1 ((le_iSup (fun m => N37_3.eM T m z) 0).trans' ?_)
  refine le_iInf fun q => ?_
  rw [if_neg]
  rintro ⟨h, -⟩
  rw [hz] at h
  exact absurd h (not_lt.2 zero_le)

/-- **The stopped stage has not met `T`** iff the trace has not met `T` by the stop. -/
theorem stopped_mem_capA_iff {T : Set Sph} (hT : IsClosed T) (hTne : T.Nonempty) {a : Stage}
    (hc : Continuous a.η) (s : ℝ≥0) :
    stopped a s ∈ capA T ↔ ∀ u ≤ s, pt (a.η u) ∉ T := by
  have hl : (stopped a s).life = s := rfl
  have hη : ∀ u, (stopped a s).η u = a.η (min s u) := fun u => rfl
  have key : (N37_3.eT T (stopped a s) ≤ (stopped a s).life ∨ pt ((stopped a s).η 0) ∈ T) ↔
      ∃ u ≤ s, pt (a.η u) ∈ T := by
    rw [hl, hη, min_eq_right (zero_le : (0 : ℝ≥0) ≤ s)]
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ s) with h0 | h0
    · subst h0
      rw [eT_of_life_zero T (by rw [hl]; rfl)]
      constructor
      · rintro (h | h)
        · exact absurd h (not_le.2 ENNReal.coe_lt_top)
        · exact ⟨0, le_rfl, h⟩
      · rintro ⟨u, hu, h⟩
        rw [le_antisymm hu zero_le] at h
        exact Or.inr h
    · have hcz : Continuous (stopped a s).η := hc.comp (continuous_const.min continuous_id)
      rw [eT_le_iff hT hTne hcz (by rw [hl]; exact_mod_cast h0) s]
      constructor
      · rintro (⟨u, hus, -, hu⟩ | h)
        · rw [hη, min_eq_right hus] at hu; exact ⟨u, hus, hu⟩
        · exact ⟨0, zero_le, h⟩
      · rintro ⟨u, hus, hu⟩
        refine Or.inl ⟨u, hus, by rw [hl]; exact_mod_cast hus, ?_⟩
        rw [hη, min_eq_right hus]; exact hu
  show ¬ _ ↔ _
  rw [key]
  push Not
  rfl

/-- **The stop of a glued stage is before the `j`-th time** iff the stopped stage has not met the
set first met at that time. -/
theorem lt_iff_stopped_glue {b : ℕ → Stage} {τ : ℕ → ℝ≥0} (hb : Consistent b τ) {T : Set Sph}
    (hT : IsClosed T) (hTne : T.Nonempty) {j m : ℕ} (hcm : Continuous (b m).η) {s : ℝ≥0}
    (hsm : s < τ m) (hhit : pt ((b j).η (τ j)) ∈ T) (hno : ∀ r < τ j, pt ((b j).η r) ∉ T) :
    s < τ j ↔ stopped (glueSt b τ) s ∈ capA T := by
  rw [stopped_glue hb hsm, stopped_mem_capA_iff hT hTne hcm]
  have hagree : ∀ u, u ≤ τ j → u < τ m → (b m).η u = (b j).η u := fun u h1 h2 => by
    rcases le_total j m with hjm | hmj
    · exact (hb j m hjm u h1).1
    · exact ((hb m j hmj u h2.le).1).symm
  constructor
  · intro hs u hu
    rw [hagree u (hu.trans hs.le) (lt_of_le_of_lt hu hsm)]
    exact hno u (lt_of_le_of_lt hu hs)
  · intro h
    by_contra hge
    push Not at hge
    exact h _ hge (by rw [hagree _ le_rfl (lt_of_le_of_lt hge hsm)]; exact hhit)

/-- The single-stage form: a stop is before the first time `e` in `T` iff the stopped stage has
not met `T`. -/
theorem lt_iff_stopped {T : Set Sph} (hT : IsClosed T) (hTne : T.Nonempty) {a : Stage}
    (hc : Continuous a.η) {e : ℝ≥0} (hhit : pt (a.η e) ∈ T) (hno : ∀ r < e, pt (a.η r) ∉ T)
    (s : ℝ≥0) : s < e ↔ stopped a s ∈ capA T := by
  rw [stopped_mem_capA_iff hT hTne hc]
  constructor
  · intro hs u hu
    exact hno u (lt_of_le_of_lt hu hs)
  · intro h
    by_contra hge
    push Not at hge
    exact h _ hge hhit

end Exit

/-! ### `Given` from a countable cover by events of the conditioning variable -/

section Cover

variable {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]

theorem given_of_cover_indexed {Q : Measure Ω} {Z : Ω → X} {F : Ω → Y} {K : X → Measure Y}
    {Kj : ℕ → X → Measure Y} (hKp : ∀ x, IsProbabilityMeasure (K x)) {E : ℕ → Set Ω} {A : ℕ → Set X}
    (hA : ∀ j, MeasurableSet (A j)) (hE : ∀ j, NullMeasurableSet (E j) Q)
    (hEA : ∀ j, ∀ᵐ ω ∂Q, ω ∈ E j ↔ Z ω ∈ A j) (hcov : ∀ᵐ ω ∂Q, ∃ j, ω ∈ E j)
    (agree : ∀ j x, x ∈ disjointed A j → Kj j x = K x)
    (h : ∀ j, Given (Q.restrict (E j)) Z F (Kj j)) : Given Q Z F K := by
  have hQ : Q.restrict (⋃ j, E j) = Q :=
    Measure.restrict_eq_self_of_ae_mem (by filter_upwards [hcov] with ω hω using mem_iUnion.2 hω)
  have hZ : AEMeasurable Z Q := by rw [← hQ]; exact aemeasurable_iUnion_iff.2 fun j => (h j).1
  have hF : AEMeasurable F Q := by rw [← hQ]; exact aemeasurable_iUnion_iff.2 fun j => (h j).2.1
  set D : ℕ → Set X := disjointed A with hD
  have hDm : ∀ j, MeasurableSet (D j) := MeasurableSet.disjointed hA
  have hDA : ∀ j, D j ⊆ A j := disjointed_subset A
  have hDd : Pairwise (Function.onFun Disjoint D) := disjoint_disjointed A
  have hZcov : ∀ᵐ ω ∂Q, Z ω ∈ ⋃ j, D j := by
    rw [iUnion_disjointed]
    filter_upwards [hcov, ae_all_iff.2 hEA] with ω ⟨j, hj⟩ hω
    exact mem_iUnion.2 ⟨j, (hω j).1 hj⟩
  have hK : AEMeasurable K (Q.map Z) := by
    have hall : ∀ᵐ x ∂Q.map Z, x ∈ ⋃ j, D j :=
      (ae_map_iff hZ (MeasurableSet.iUnion hDm)).2 hZcov
    rw [← Measure.restrict_eq_self_of_ae_mem hall]
    refine aemeasurable_iUnion_iff.2 fun j => ?_
    have hle : (Q.map Z).restrict (D j) ≤ (Q.restrict (E j)).map Z := by
      have he : Z =ᵐ[Q.restrict (E j)] hZ.mk Z := ae_restrict_of_ae hZ.ae_eq_mk
      rw [Measure.map_congr hZ.ae_eq_mk, Measure.map_congr he,
        Measure.restrict_map hZ.measurable_mk (hDm j)]
      refine Measure.map_mono (Measure.restrict_mono_ae ?_) hZ.measurable_mk
      filter_upwards [hZ.ae_eq_mk, hEA j] with ω he' hω hx
      change hZ.mk Z ω ∈ D j at hx
      rw [← he'] at hx
      exact hω.2 (hDA j hx)
    refine ((h j).2.2.1.mono_ac (Measure.absolutelyContinuous_of_le hle)).congr ?_
    filter_upwards [ae_restrict_mem (hDm j)] with x hx
    exact agree j x hx
  refine ⟨hZ, hF, hK, Eventually.of_forall hKp, fun A' B hA' hB => ?_⟩
  -- the pieces
  have hZn : ∀ C : Set X, MeasurableSet C → NullMeasurableSet (Z ⁻¹' C) Q := fun C hC =>
    hZ.nullMeasurable hC
  have hRn : ∀ C : Set X, MeasurableSet C → NullMeasurableSet {ω | Z ω ∈ C ∧ F ω ∈ B} Q :=
    fun C hC => (hZ.nullMeasurable hC).inter (hF.nullMeasurable hB)
  have hin : ∀ j, ∀ᵐ ω ∂Q, Z ω ∈ D j → ω ∈ E j := fun j => by
    filter_upwards [hEA j] with ω hω hZD
    exact hω.2 (hDA j hZD)
  have piece1 : ∀ j, Q {ω | Z ω ∈ A' ∩ D j ∧ F ω ∈ B} =
      (Q.restrict (E j)) {ω | Z ω ∈ A' ∩ D j ∧ F ω ∈ B} := fun j => by
    rw [Measure.restrict_apply₀' (hE j)]
    refine measure_congr ?_
    filter_upwards [hin j] with ω hω
    simp only [eq_iff_iff]
    exact ⟨fun h1 => ⟨h1, hω h1.1.2⟩, fun h1 => h1.1⟩
  have piece2 : ∀ j, ∫⁻ ω in Z ⁻¹' (A' ∩ D j), K (Z ω) B ∂Q =
      ∫⁻ ω in Z ⁻¹' (A' ∩ D j), K (Z ω) B ∂Q.restrict (E j) := fun j => by
    rw [Measure.restrict_restrict₀ ((hZn _ (hA'.inter (hDm j))).mono_ac
      (Measure.absolutelyContinuous_of_le Measure.restrict_le_self))]
    refine setLIntegral_congr ?_
    filter_upwards [hin j] with ω hω
    simp only [eq_iff_iff]
    exact ⟨fun h1 => ⟨h1, hω h1.2⟩, fun h1 => h1.1⟩
  -- summing
  have e1 : ({ω | Z ω ∈ A' ∧ F ω ∈ B} : Set Ω) =ᵐ[Q] ⋃ j, {ω | Z ω ∈ A' ∩ D j ∧ F ω ∈ B} := by
    filter_upwards [hZcov] with ω hω
    simp only [eq_iff_iff, mem_setOf_eq, mem_iUnion, mem_inter_iff]
    obtain ⟨j, hj⟩ := mem_iUnion.1 hω
    exact ⟨fun h1 => ⟨j, ⟨h1.1, hj⟩, h1.2⟩, fun ⟨_, h1, h2⟩ => ⟨h1.1, h2⟩⟩
  have e2 : (Z ⁻¹' A' : Set Ω) =ᵐ[Q] ⋃ j, Z ⁻¹' (A' ∩ D j) := by
    filter_upwards [hZcov] with ω hω
    simp only [eq_iff_iff, mem_preimage, mem_iUnion, mem_inter_iff]
    obtain ⟨j, hj⟩ := mem_iUnion.1 hω
    exact ⟨fun h1 => ⟨j, h1, hj⟩, fun ⟨_, h1, _⟩ => h1⟩
  have hdis1 : Pairwise (Function.onFun (AEDisjoint Q)
      fun j => {ω | Z ω ∈ A' ∩ D j ∧ F ω ∈ B}) := fun i k hik =>
    Disjoint.aedisjoint (by
      rw [Set.disjoint_left]
      rintro ω ⟨⟨-, h1⟩, -⟩ ⟨⟨-, h2⟩, -⟩
      exact Set.disjoint_left.1 (hDd hik) h1 h2)
  have hdis2 : Pairwise (Function.onFun (AEDisjoint Q) fun j => Z ⁻¹' (A' ∩ D j)) :=
    fun i k hik => Disjoint.aedisjoint (by
      rw [Set.disjoint_left]
      rintro ω ⟨-, h1⟩ ⟨-, h2⟩
      exact Set.disjoint_left.1 (hDd hik) h1 h2)
  rw [measure_congr e1, measure_iUnion₀ hdis1 fun j => hRn _ (hA'.inter (hDm j)),
    Measure.restrict_congr_set e2, lintegral_iUnion₀ (fun j => hZn _ (hA'.inter (hDm j))) hdis2]
  refine tsum_congr fun j => ?_
  rw [piece1 j, piece2 j]
  rw [(h j).2.2.2.2 _ B (hA'.inter (hDm j)) hB]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem₀ ((hZn _ (hA'.inter (hDm j))).mono_ac
    (Measure.absolutelyContinuous_of_le Measure.restrict_le_self))] with ω hω
  rw [agree j _ hω.2]

theorem given_of_cover {Q : Measure Ω} {Z : Ω → X} {F : Ω → Y} {K : X → Measure Y}
    (hK : Measurable K) (hKp : ∀ x, IsProbabilityMeasure (K x)) {E : ℕ → Set Ω} {A : ℕ → Set X}
    (hA : ∀ j, MeasurableSet (A j)) (hE : ∀ j, NullMeasurableSet (E j) Q)
    (hEA : ∀ j, ∀ᵐ ω ∂Q, ω ∈ E j ↔ Z ω ∈ A j) (hcov : ∀ᵐ ω ∂Q, ∃ j, ω ∈ E j)
    (h : ∀ j, Given (Q.restrict (E j)) Z F K) : Given Q Z F K :=
  given_of_cover_indexed (Kj := fun _ => K) hKp hA hE hEA hcov (fun _ _ _ => rfl) h

end Cover

section

variable {d : RootData} {v : ℂ → ℝ} (hd : d.valid v) {G : HField → Stage} (hGm : Measurable G)
  (hc : ∀ g, AllCont (G g)) (htr : ∀ᵐ h ∂gffLaw hWin (d.word.mean d.k), d.trace (G h))
  (hloc : ∀ N : Nest, N.valid → N.outer.flat ⊆ d.I → ∃ f, atOpening N d.k d.word f ∧
    ∀ᵐ h ∂gffLaw hWin (d.word.mean d.k), d.edge (G h) N.inner = f (restrictField N.middle.inside h))
  (E : Exhaust d.I) {w : ℕ → ℂ → ℝ} (hw : ∀ j, Cutoff (w j))
  (hwK : ∀ j, ∀ z ∈ E.K j, 0 < z.im → w j z = v z - d.word.mean d.k z)
include hd hGm hc htr hloc hw hwK

/-- **A record stop of the glued graph gives one of each cap graph**, equal to it before the cap
exit. -/
theorem recordStop_cap {G' : HField → Stage} (hG'm : Measurable G')
    (hG'e : G' =ᵐ[gffLaw hWin v] glueG d v G w E) {S : Stage → ℝ≥0}
    (hS : RecordStop ((gffLaw hWin v).map G') history S) (j : ℕ) :
    ∃ Sj : Stage → ℝ≥0,
      RecordStop ((gffLaw hWin v).map fun h => capG (d := d) (v := v) G w h j) history Sj ∧
      ∀ᵐ h ∂gffLaw hWin v,
        ((S (G' h) : ℝ≥0∞) < exit (capG (d := d) (v := v) G w h j) (E.N j).inner ∨
          (Sj (capG (d := d) (v := v) G w h j) : ℝ≥0∞) <
            exit (capG (d := d) (v := v) G w h j) (E.N j).inner) →
        Sj (capG (d := d) (v := v) G w h j) = S (G' h) := by
  set P := gffLaw hWin v
  set G₂ : HField → Stage := fun h => capG (d := d) (v := v) G w h j with hG₂
  have hG₂m : Measurable G₂ := hGm.comp (N25_2.measurable_sub_fld _)
  set T : Set Sph := (E.N j).inner.edge.trace with hT
  have hTc : IsClosed T := (N37_3.isCompact_trace _).isClosed
  have hTne : T.Nonempty := by
    rw [hT]
    unfold Curve.trace
    exact ⟨_, Set.mem_image_of_mem _ unitInterval.zero_mem⟩
  have hgood := ae_goodEx hd hc htr hloc E hw hwK
  have hgoodG := ae_goodG hd hc htr hloc E hw hwK
  have hμ : ∀ᵐ a ∂P.map G₂, Continuous a.η ∧ 0 < a.life := by
    have hm : MeasurableSet {a : Stage | AllCont a ∧ 0 < a.life} :=
      N37_3Kl.measurableSet_allCont.inter (measurableSet_lt measurable_const
        PathMeasurable.measurable_life)
    have : ∀ᵐ a ∂P.map G₂, AllCont a ∧ 0 < a.life := by
      rw [ae_map_iff hG₂m.aemeasurable hm]
      filter_upwards [hgood] with h hh
      exact ⟨hc _, (hh.2.1 j).1⟩
    filter_upwards [this] with a ha
    exact ⟨ha.1.2, ha.2⟩
  have hagree : ∀ᵐ h ∂P, ∀ s : ℝ≥0, (s : ℝ≥0∞) < N37_3.eT T (G₂ h) →
      history (G' h) s = history (G₂ h) s := by
    filter_upwards [hG'e, hgood, hgoodG] with h h1 hh hg s hs
    rw [hg.2.2 j, ENNReal.coe_lt_coe] at hs
    rw [h1]
    exact history_glue hh.1 (hh.2.2 j) hs
  obtain ⟨Sj, hSj, hval⟩ := recordStop_transfer hG'm hG₂m hS (N37_3.measurable_eT T)
    (fun t => known_eT hTc hTne hμ t) hagree
  refine ⟨Sj, hSj, ?_⟩
  filter_upwards [hval, hgoodG] with h h1 hg hlt
  exact h1 (by rw [hg.2.2 j]; exact hlt)

omit hGm hc htr hloc hwK in
/-- **The shifted field of a cap has the law of mean `u₀ + w`.** -/
theorem map_capShift {w₀ : ℂ → ℝ} (hw₀ : Cutoff w₀) :
    (gffLaw hWin v).map (capShift d v w₀) = gffLaw hWin (d.word.mean d.k + w₀) := by
  have hv := locInt_of_harmonic hd.2.2.2.2.2.2.1
  have hf := locInt_corr hd hw₀
  have hneg : regular hWin (-(v - d.word.mean d.k - w₀)) = -regular hWin (v - d.word.mean d.k - w₀) :=
    N25_2.fld_ext fun φ => by
      rw [N25_2.regular_apply hf.neg, ContinuousLinearMap.neg_apply, N25_2.regular_apply hf,
        ← integral_neg]
      congr 1; funext z; simp only [Pi.neg_apply]; ring
  have e : capShift d v w₀ = fun h => h + regular hWin (-(v - d.word.mean d.k - w₀)) := by
    funext h
    rw [hneg, ← sub_eq_add_neg]
    rfl
  rw [e, N37_3Kr.gffLaw_map_add hv hf.neg]
  congr 1
  funext z
  simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply]
  ring

/-- **The kernel clause of the glued graph from the cap kernels.** If every cap graph, at every
record stop of its law under `gffLaw v`, has the active field given the stopped stage with the
kernel `gffLaw (M a)`, with one `M` for all caps, and `M` is carried on a measurable set holding
every stopped glued stage, then the glued graph has the kernel clause for `v`. -/
theorem kernel_glue_indexed {G' : HField → Stage} (hG'm : Measurable G')
    (hG'e : G' =ᵐ[gffLaw hWin v] glueG d v G w E) {M : Stage → ℂ → ℝ}
    {Mj : ℕ → Stage → ℂ → ℝ}
    (agree : ∀ j a, a ∈ disjointed (fun i => capA (E.N i).inner.edge.trace) j →
      Mj j a = M a)
    (hKp : ∀ a, IsProbabilityMeasure (gffLaw hWin (M a)))
    (hcap : ∀ (j : ℕ) (Sj : Stage → ℝ≥0),
      RecordStop ((gffLaw hWin v).map fun h => capG (d := d) (v := v) G w h j) history Sj →
      Given (((gffLaw hWin v).restrict
          {h | (Sj (capG (d := d) (v := v) G w h j) : ℝ≥0∞) < (capG (d := d) (v := v) G w h j).life}).restrict
          {h | stopped (capG (d := d) (v := v) G w h j) (Sj (capG (d := d) (v := v) G w h j)) ∈
            capA (E.N j).inner.edge.trace})
        (fun h => stopped (capG (d := d) (v := v) G w h j) (Sj (capG (d := d) (v := v) G w h j)))
        (fun h => (capG (d := d) (v := v) G w h j).active d.k h
          (Sj (capG (d := d) (v := v) G w h j)))
        (fun a => gffLaw hWin (Mj j a)))
    (hcar : ∀ s : HField → ℝ≥0, AEMeasurable s (gffLaw hWin v) →
      let Q := (gffLaw hWin v).restrict {h | (s h : ℝ≥0∞) < (G' h).life}
      let Z := fun h => stopped (G' h) (s h)
      AEMeasurable Z Q → ∀ᵐ a ∂Q.map Z, d.carried v a a.life.toNNReal (M a)) :
    d.kernel v G' := by
  set P := gffLaw hWin v with hP
  have htr' : ∀ᵐ h ∂P, d.trace (G' h) := by
    filter_upwards [hG'e, ae_trace_glueG hd hc htr hloc E hw hwK] with h h1 h2
    rw [h1]; exact h2
  have hgood := ae_goodEx hd hc htr hloc E hw hwK
  have hgoodG := ae_goodG hd hc htr hloc E hw hwK
  intro S hS
  set s : HField → ℝ≥0 := fun h => S (G' h) with hs
  set L : Set HField := {h | (s h : ℝ≥0∞) < (G' h).life} with hL
  have hsm : AEMeasurable s P := hS.1.comp_measurable hG'm
  have hLn : NullMeasurableSet L P :=
    nullMeasurableSet_lt (measurable_coe_nnreal_ennreal.comp_aemeasurable hsm)
      (PathMeasurable.measurable_life.comp hG'm).aemeasurable
  have hrec := N37_3Rec.recovers_stopped hG'm htr' hS.1
  have hZae : AEMeasurable (fun h => stopped (G' h) (s h)) (P.restrict L) := by
    obtain ⟨hin, f, hf, hfe⟩ := hrec
    exact (hf.comp_aemeasurable hin).congr hfe
  refine ⟨hrec, M, ?_, ?_⟩
  · -- the carried clause
    show ∀ᵐ a ∂(P.restrict L).map (fun h => stopped (G' h) (s h)), d.carried v a a.life.toNNReal (M a)
    exact hcar s hsm hZae
  · -- the kernel, from the cover by the cap events
    set T : ℕ → Set Sph := fun j => (E.N j).inner.edge.trace with hT
    have hTc : ∀ j, IsClosed (T j) := fun j => (N37_3.isCompact_trace _).isClosed
    have hTne : ∀ j, (T j).Nonempty := fun j => by
      show (Curve.trace _).Nonempty
      unfold Curve.trace
      exact ⟨_, Set.mem_image_of_mem _ unitInterval.zero_mem⟩
    set ex : ℕ → HField → ℝ≥0∞ := fun j h =>
      N37_3.eT (T j) (capG (d := d) (v := v) G w h j) with hex
    have hexm : ∀ j, Measurable (ex j) := fun j =>
      (N37_3.measurable_eT _).comp (hGm.comp (N25_2.measurable_sub_fld _))
    set Ej : ℕ → Set HField := fun j => {h | (s h : ℝ≥0∞) < ex j h} with hEj
    have hexe : ∀ᵐ h ∂P, ∀ j, ex j h =
        ((exit (capG (d := d) (v := v) G w h j) (E.N j).inner : ℝ≥0) : ℝ≥0∞) := by
      filter_upwards [hgoodG] with h hg j
      exact hg.2.2 j
    have hEn : ∀ j, NullMeasurableSet (Ej j) P := fun j =>
      nullMeasurableSet_lt (measurable_coe_nnreal_ennreal.comp_aemeasurable hsm)
        (hexm j).aemeasurable
    -- exits of the caps on the good set
    have hspec : ∀ᵐ h ∂P, ∀ j, pt ((capG (d := d) (v := v) G w h j).η
        (exit (capG (d := d) (v := v) G w h j) (E.N j).inner)) ∈ T j ∧
        ∀ r < exit (capG (d := d) (v := v) G w h j) (E.N j).inner,
          pt ((capG (d := d) (v := v) G w h j).η r) ∉ T j := by
      filter_upwards [hgood] with h hh j
      obtain ⟨-, h1, h2⟩ := N37_3Ed.exit_spec (hh.2.1 j) (hc _).2 (E.valid j).1
        (inner_flat_subset (E.valid j) (E.flat j))
      exact ⟨h1, h2⟩
    refine given_of_cover_indexed (Kj := fun j a => gffLaw hWin (Mj j a))
      hKp (A := fun j => capA (T j)) (fun j => measurableSet_capA (hTc j))
      (fun j => (hEn j).mono_ac (Measure.absolutelyContinuous_of_le Measure.restrict_le_self))
      (fun j => ?_) ?_ (fun j a ha => by rw [agree j a ha]) (fun j => ?_)
    · -- the cap events are events of the stopped stage
      filter_upwards [ae_restrict_mem₀ hLn, ae_restrict_of_ae hG'e, ae_restrict_of_ae hgood,
        ae_restrict_of_ae hexe, ae_restrict_of_ae hspec] with h hhL h1 hh hg hsp
      have hhL' : (s h : ℝ≥0∞) < (glueG d v G w E h).life := by rw [← h1]; exact hhL
      obtain ⟨m, hm⟩ := exists_lt_of_lt_life hhL'
      show (s h : ℝ≥0∞) < ex j h ↔ stopped (G' h) (s h) ∈ capA (T j)
      rw [hg j, ENNReal.coe_lt_coe, h1]
      exact lt_iff_stopped_glue hh.1 (hTc j) (hTne j) (hc _).2 hm (hsp j).1 (hsp j).2
    · filter_upwards [ae_restrict_mem₀ hLn, ae_restrict_of_ae hG'e,
        ae_restrict_of_ae hexe] with h hhL h1 hg
      have hhL' : (s h : ℝ≥0∞) < (glueG d v G w E h).life := by rw [← h1]; exact hhL
      obtain ⟨j, hj⟩ := exists_lt_of_lt_life hhL'
      refine ⟨j, ?_⟩
      show (s h : ℝ≥0∞) < ex j h
      rw [hg j]
      exact ENNReal.coe_lt_coe.2 hj
    · -- the kernel on one cap event
      obtain ⟨Sj, hSj, hval⟩ := recordStop_cap hd hGm hc htr hloc E hw hwK hG'm hG'e hS j
      have hgiv := hcap j Sj hSj
      set Lj : Set HField := {h | (Sj (capG (d := d) (v := v) G w h j) : ℝ≥0∞) <
        (capG (d := d) (v := v) G w h j).life} with hLj
      -- on the event, the cap stop is the stop
      have hon : ∀ᵐ h ∂P, h ∈ Ej j → Sj (capG (d := d) (v := v) G w h j) = s h ∧ h ∈ Lj ∧ h ∈ L := by
        filter_upwards [hval, hgood, hexe, hG'e] with h hv hh hg h1 hE
        have hE' : s h < exit (capG (d := d) (v := v) G w h j) (E.N j).inner := by
          have : (s h : ℝ≥0∞) < ex j h := hE
          rw [hg j, ENNReal.coe_lt_coe] at this
          exact this
        have heq := hv (Or.inl (ENNReal.coe_lt_coe.2 hE'))
        refine ⟨heq, ?_, ?_⟩
        · show (Sj (capG (d := d) (v := v) G w h j) : ℝ≥0∞) < (capG (d := d) (v := v) G w h j).life
          rw [heq]
          exact lt_trans (ENNReal.coe_lt_coe.2 hE') (hh.2.2 j)
        · show (s h : ℝ≥0∞) < (G' h).life
          rw [h1]
          show (s h : ℝ≥0∞) < ⨆ i, ((exit (capG (d := d) (v := v) G w h i) (E.N i).inner : ℝ≥0) : ℝ≥0∞)
          exact lt_of_lt_of_le (ENNReal.coe_lt_coe.2 hE')
            (le_iSup (fun i => ((exit (capG (d := d) (v := v) G w h i) (E.N i).inner : ℝ≥0) : ℝ≥0∞)) j)
      -- restrict the cap kernel to the event
      have hEA : ∀ᵐ h ∂P.restrict Lj, h ∈ Ej j ↔
          stopped (capG (d := d) (v := v) G w h j) (Sj (capG (d := d) (v := v) G w h j)) ∈
            capA (T j) := by
        refine ae_restrict_of_ae ?_
        filter_upwards [hval, hexe, hspec] with h hv hg hsp
        refine Iff.trans ?_ (lt_iff_stopped (a := capG (d := d) (v := v) G w h j) (hTc j) (hTne j)
          (hc _).2 (hsp j).1 (hsp j).2 _)
        show (s h : ℝ≥0∞) < ex j h ↔ _
        rw [hg j, ENNReal.coe_lt_coe]
        constructor
        · intro h'
          rw [hv (Or.inl (ENNReal.coe_lt_coe.2 h'))]
          exact h'
        · intro h'
          have e : s h = Sj (capG (d := d) (v := v) G w h j) :=
            (hv (Or.inr (ENNReal.coe_lt_coe.2 h'))).symm
          rw [e]
          exact h'
      have hgiv' : Given ((P.restrict Lj).restrict (Ej j))
          (fun h => stopped (capG (d := d) (v := v) G w h j) (Sj (capG (d := d) (v := v) G w h j)))
          (fun h => (capG (d := d) (v := v) G w h j).active d.k h
            (Sj (capG (d := d) (v := v) G w h j))) (fun a => gffLaw hWin (Mj j a)) := by
        have hse : Ej j =ᵐ[P.restrict Lj] {h | stopped (capG (d := d) (v := v) G w h j)
            (Sj (capG (d := d) (v := v) G w h j)) ∈ capA (T j)} := hEA.mono fun h hh => propext hh
        rw [Measure.restrict_congr_set hse]
        exact hgiv
      have hm1 : (P.restrict Lj).restrict (Ej j) = P.restrict (Ej j) := by
        rw [Measure.restrict_restrict₀
          ((hEn j).mono_ac (Measure.absolutelyContinuous_of_le Measure.restrict_le_self))]
        refine Measure.restrict_congr_set ?_
        filter_upwards [hon] with h hh
        simp only [eq_iff_iff, mem_inter_iff]
        exact ⟨fun h' => h'.1, fun h' => ⟨h', (hh h').2.1⟩⟩
      have hm2 : (P.restrict L).restrict (Ej j) = P.restrict (Ej j) := by
        rw [Measure.restrict_restrict₀
          ((hEn j).mono_ac (Measure.absolutelyContinuous_of_le Measure.restrict_le_self))]
        refine Measure.restrict_congr_set ?_
        filter_upwards [hon] with h hh
        simp only [eq_iff_iff, mem_inter_iff]
        exact ⟨fun h' => h'.1, fun h' => ⟨h', (hh h').2.2⟩⟩
      rw [hm1] at hgiv'
      rw [hm2]
      have hmem : ∀ᵐ h ∂P.restrict (Ej j), h ∈ Ej j := ae_restrict_mem₀ (hEn j)
      refine N37_3K0.given_congrK0 ?_ ?_ hgiv'
      · filter_upwards [hmem, ae_restrict_of_ae hon, ae_restrict_of_ae hG'e,
          ae_restrict_of_ae hgood, ae_restrict_of_ae hexe] with h hE hh h1 hgd hg
        have hlt : s h < exit (capG (d := d) (v := v) G w h j) (E.N j).inner := by
          have : (s h : ℝ≥0∞) < ex j h := hE
          rw [hg j, ENNReal.coe_lt_coe] at this
          exact this
        show stopped (G' h) (s h) = _
        rw [(hh hE).1, h1]
        exact stopped_glue hgd.1 hlt
      · filter_upwards [hmem, ae_restrict_of_ae hon, ae_restrict_of_ae hG'e,
          ae_restrict_of_ae hgood, ae_restrict_of_ae hexe] with h hE hh h1 hgd hg
        have hlt : s h < exit (capG (d := d) (v := v) G w h j) (E.N j).inner := by
          have : (s h : ℝ≥0∞) < ex j h := hE
          rw [hg j, ENNReal.coe_lt_coe] at this
          exact this
        show (G' h).active d.k h (s h) = _
        rw [(hh hE).1, h1]
        exact active_glue hgd.1 (hc _).1.1 hlt d.k h

theorem kernel_glue {G' : HField → Stage} (hG'm : Measurable G')
    (hG'e : G' =ᵐ[gffLaw hWin v] glueG d v G w E) {M : Stage → ℂ → ℝ}
    (hK : Measurable fun a => gffLaw hWin (M a))
    (hKp : ∀ a, IsProbabilityMeasure (gffLaw hWin (M a)))
    (hcap : ∀ (j : ℕ) (Sj : Stage → ℝ≥0),
      RecordStop ((gffLaw hWin v).map fun h => capG (d := d) (v := v) G w h j) history Sj →
      Given (((gffLaw hWin v).restrict
          {h | (Sj (capG (d := d) (v := v) G w h j) : ℝ≥0∞) < (capG (d := d) (v := v) G w h j).life}).restrict
          {h | stopped (capG (d := d) (v := v) G w h j) (Sj (capG (d := d) (v := v) G w h j)) ∈
            capA (E.N j).inner.edge.trace})
        (fun h => stopped (capG (d := d) (v := v) G w h j) (Sj (capG (d := d) (v := v) G w h j)))
        (fun h => (capG (d := d) (v := v) G w h j).active d.k h
          (Sj (capG (d := d) (v := v) G w h j)))
        (fun a => gffLaw hWin (M a)))
    {C : Set Stage} (hCm : MeasurableSet C) (hC : ∀ a ∈ C, d.carried v a a.life.toNNReal (M a))
    (hCae : ∀ᵐ h ∂gffLaw hWin v, ∀ s : ℝ≥0, (s : ℝ≥0∞) < (G' h).life → stopped (G' h) s ∈ C) :
    d.kernel v G' := by
  refine kernel_glue_indexed hd hGm hc htr hloc E hw hwK hG'm hG'e (Mj := fun _ => M)
    (fun _ _ _ => rfl) hKp hcap ?_
  intro s hsm Q Z hZae
  have hLn : NullMeasurableSet {h | (s h : ℝ≥0∞) < (G' h).life} (gffLaw hWin v) :=
    nullMeasurableSet_lt (measurable_coe_nnreal_ennreal.comp_aemeasurable hsm)
      (PathMeasurable.measurable_life.comp hG'm).aemeasurable
  have hmem : ∀ᵐ a ∂Q.map Z, a ∈ C := by
    refine (ae_map_iff hZae (p := fun a => a ∈ C) hCm).2 ?_
    filter_upwards [ae_restrict_mem₀ hLn, ae_restrict_of_ae hCae] with h hh hC'
    exact hC' _ hh
  filter_upwards [hmem] with a ha
  exact hC a ha

end

end IGBlueprint.Lib.N37_3Rs
