import IGBlueprint.Lib.N4_6Kernel
import IGBlueprint.Lib.N4_6Transfer
import IGBlueprint.Lib.N4_6Restart

/-! # Node 4.6: the restart law from the kernel restart (IG.tex 1834-1867)

* `paired_eq_map_raw`: the paired law is the image of the coupled law under a measurable map.
* **`ae_class_of_paired_law`** (M4, M6): if the conditional law of `Y` given `m` is the paired law
  of an `m`-measurable word, then `Y` lies almost surely in every measurable set of full paired
  measure for all words of a class. The class need not be measurable: the words whose paired law
  charges the set's complement form a measurable set, read through a Borel kernel.
* **`markovInt_of_restart`** (M6): `MarkovInt` from the restart on the canonical realization,
  with the prefix stop as a stopping time (M2), the identification of the restarted objects (M3)
  and the tip facts (M5) as hypotheses.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N4_6

open IGBlueprint InteractingSLE IGBlueprint.Lib.N2_3KK InteractingSLE.Exist.Staged
open IGBlueprint.Lib.PathMeasurable

/-- The measurable reading of a stage-and-field pair. -/
def rawPair (a : Stage × HField) : Curve × HField := (Curve.ofRaw (raw a.1), a.2)

theorem measurable_rawPair : Measurable rawPair :=
  (measurable_path'.comp measurable_fst).prodMk measurable_snd

theorem paired_eq_map_raw {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) :
    paired k w = (coupled k w).map rawPair := by
  unfold paired
  refine Measure.map_congr ?_
  filter_upwards [N4_1.ae_good2 hk hw] with a ha
  show (a.1.path, a.2) = (Curve.ofRaw (raw a.1), a.2)
  rw [path_eq_raw ha.1]

theorem wordOf_encN {nL nR : ℕ} {u : Word} (hL : u.left.length = nL) (hR : u.right.length = nR) :
    wordOf (encN nL nR u) = u := by
  subst hL hR
  rw [encN_self, wordOf_wdOf]

theorem ordered_iff_encN {nL nR : ℕ} {u : Word} (hL : u.left.length = nL)
    (hR : u.right.length = nR) :
    u.ordered ↔ IsOrderedForceWord (encN nL nR u).1.1 (encN nL nR u).1.2 := by
  subst hL hR
  rw [encN_self]
  rfl

/-- **The class lemma** (M4, M6). Let the conditional law of `Y` given `m`, on an `m`-event `F`
and at ordered words, be the paired law of the `m`-measurable word `u`, of fixed numbers of marks.
If `E` is measurable and of full paired measure for every word of a class of ordered words, then
almost surely on `F`, `Y ∈ E` whenever `u` lies in the class. -/
theorem ae_class_of_paired_law {k : ℝ} (hk : 0 < k) {nL nR : ℕ} {Ω : Type}
    {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (hm : m ≤ mΩ) {u : Ω → Word} (hu : Measurable[m] u)
    (hL : ∀ ω, (u ω).left.length = nL) (hR : ∀ ω, (u ω).right.length = nR)
    {F : Set Ω} (hF : MeasurableSet[m] F) {Y : Ω → Curve × HField} (hY : Measurable Y)
    (hlaw : ∀ᵐ ω₀ ∂P, ω₀ ∈ F → (u ω₀).ordered →
      (condExpKernel P m ω₀).map Y = paired k (u ω₀))
    {Cl : Word → Prop} {E : Set (Curve × HField)} (hE : MeasurableSet E)
    (hCl : ∀ u', Cl u' → u'.ordered ∧ ∀ᵐ x ∂paired k u', x ∈ E) :
    ∀ᵐ ω ∂P, ω ∈ F → Cl (u ω) → Y ω ∈ E := by
  obtain ⟨μ, hμ⟩ := exists_kernelN (nL := nL) (nR := nR)
  set d : Ω → WordData nL nR := fun ω => encN nL nR (u ω) with hd
  have hdm : Measurable[m] d := (measurable_encN nL nR).comp hu
  set O : Set (WordData nL nR) := {θ | IsOrderedForceWord θ.1.1 θ.1.2} with hO
  have hOm : MeasurableSet O := Exist.Param12.measurableSet_isOrderedForceWord nL nR
  set ν : WordData nL nR → Measure (Curve × HField) := fun θ => (μ (k, θ)).map rawPair with hν
  have hνm : Measurable ν :=
    (Measure.measurable_map _ measurable_rawPair).comp
      (μ.measurable.comp (measurable_const.prodMk measurable_id))
  set M : Set (WordData nL nR) := O ∩ {θ | ν θ Eᶜ = 0} with hM
  have hMm : MeasurableSet M :=
    hOm.inter ((Measure.measurable_coe hE.compl).comp hνm (measurableSet_singleton 0))
  have hF' : MeasurableSet[m] (F ∩ d ⁻¹' O) := hF.inter (hdm hOm)
  have hνu : ∀ ω, (u ω).ordered → ν (d ω) = paired k (u ω) := fun ω hω => by
    have hθ : IsOrderedForceWord (d ω).1.1 (d ω).1.2 := (ordered_iff_encN (hL ω) (hR ω)).1 hω
    simp only [hν]
    rw [hμ (k, d ω) hk hθ, paired_eq_map_raw hk hω]
    simp only [d, wordOf_encN (hL ω) (hR ω)]
  have h := ae_mem_of_kernel_law (P := P) hm hdm hF' hY (ν := ν) (M := M) (E := E) ?_ hMm hE ?_
  · filter_upwards [h] with ω hω hωF hCω
    obtain ⟨hord, hfull⟩ := hCl _ hCω
    refine hω ⟨hωF, (ordered_iff_encN (hL ω) (hR ω)).1 hord⟩ ⟨(ordered_iff_encN (hL ω) (hR ω)).1 hord, ?_⟩
    show ν (d ω) Eᶜ = 0
    rw [hνu ω hord]
    exact ae_iff.1 hfull
  · filter_upwards [hlaw] with ω₀ h₀ hω₀
    have hord : (u ω₀).ordered := (ordered_iff_encN (hL ω₀) (hR ω₀)).2 hω₀.2
    rw [h₀ hω₀.1 hord, hνu ω₀ hord]
  · intro θ hθ
    rw [ae_iff]
    exact hθ.2

/-! ### Restart data and the assembly -/

/-- **A restart on a standard Borel space**: an `m`-measurable restarted word of fixed numbers of
marks, an `m`-event, and a measurable read `Y` whose conditional law given `m` is the paired law of
the restarted word. Leo's kernel restart (`ae_paired_restart`) gives one at each driving stopping
time `T`, with `m` the stopped σ-algebra, `F = {T < ζ}`, the word with data `VL(T) − W(T)`,
`VR(T) − W(T)`, and `Y` the restarted path and field. -/
structure Restart (k : ℝ) (nL nR : ℕ) {Ω : Type} (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] where
  le : m ≤ mΩ
  u : Ω → Word
  mu : Measurable[m] u
  lenL : ∀ ω, (u ω).left.length = nL
  lenR : ∀ ω, (u ω).right.length = nR
  F : Set Ω
  mF : MeasurableSet[m] F
  Y : Ω → Curve × HField
  mY : Measurable Y
  law : ∀ᵐ ω₀ ∂P, ω₀ ∈ F → (u ω₀).ordered → (condExpKernel P m ω₀).map Y = paired k (u ω₀)

/-- The class lemma for countably many restarts at once. -/
theorem ae_class_of_restarts {k : ℝ} (hk : 0 < k) {nL nR : ℕ} {Ω : Type}
    [MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ι : Type} [Countable ι] {m : ι → MeasurableSpace Ω} (R : ∀ i, Restart k nL nR (m i) P)
    {Cl : Word → Prop} {E : Set (Curve × HField)} (hE : MeasurableSet E)
    (hCl : ∀ u', Cl u' → u'.ordered ∧ ∀ᵐ x ∂paired k u', x ∈ E) :
    ∀ᵐ ω ∂P, ∀ i, ω ∈ (R i).F → Cl ((R i).u ω) → (R i).Y ω ∈ E :=
  ae_all_iff.2 fun i => ae_class_of_paired_law hk (R i).le (R i).mu (R i).lenL (R i).lenR
    (R i).mF (R i).mY (R i).law hE hCl

/-- The canonical stage-and-field pair of a sample. -/
def canonPair (w : Word) (y : Sec2.Assembly.XCode w.left.length w.right.length ×
    LQGMetric.DistOn upperHalfPlaneOpens) : Stage × HField :=
  (stageN (wdOf w) y.1, (y.2 : HField))

/-- The lifted canonical space is standard Borel (M1). -/
theorem standardBorel_lift (nL nR : ℕ) :
    StandardBorelSpace (ULift.{0} (Sec2.Assembly.XCode nL nR) ×
      LQGMetric.DistOn upperHalfPlaneOpens) := by
  let _ : StandardBorelSpace (Sec2.Assembly.XCode nL nR × LQGMetric.DistOn upperHalfPlaneOpens) :=
    StandardBorelSpace.prod
  exact LQGMetric.standardBorelSpace_of_measurableEquiv
    ((MeasurableEquiv.ulift.{0, 0} (α := Sec2.Assembly.XCode nL nR)).prodCongr
      (MeasurableEquiv.refl _))

/-- **The restart hypothesis** of a word for a set of times `Ev` and a class of words `Cl`: a
canonical coupling law `π`, countably many restarts on its lift `liftμ π` (the space of the optional
hull coupling `N2_3KK.isOptionalHullCoupling_canon`), and, almost surely, at every time of `Ev`
a restart that reads the reworded word, the lifted future and the active field, where the
reworded word lies in `Cl`. -/
def RestartHyp (k : ℝ) (w : Word) (Ev : Stage → ℝ≥0 → Prop) (Cl : Word → Prop) : Prop :=
  ∃ π : Measure (Sec2.Assembly.XCode w.left.length w.right.length ×
      LQGMetric.DistOn upperHalfPlaneOpens),
    ∃ _ : IsProbabilityMeasure π, Exist.Param12.CanonCond k (wdOf w) π ∧
    ∃ _ : StandardBorelSpace (ULift.{0} (Sec2.Assembly.XCode w.left.length w.right.length) ×
      LQGMetric.DistOn upperHalfPlaneOpens),
    ∃ _ : IsProbabilityMeasure (Exist.Param12.liftμ.{0} π),
    ∃ (ι : Type) (_ : Countable ι) (m : ι → MeasurableSpace _)
      (R : ∀ i, Restart k w.left.length w.right.length (m i) (Exist.Param12.liftμ.{0} π)),
    ∀ᵐ y ∂Exist.Param12.liftμ.{0} π, ∀ t : ℝ≥0, Ev (canonPair w (y.1.down, y.2)).1 t →
      ∃ i, y ∈ (R i).F ∧ (R i).u y = (canonPair w (y.1.down, y.2)).1.reword w t ∧
        (R i).Y y = ((canonPair w (y.1.down, y.2)).1.liftedFuture t,
          (canonPair w (y.1.down, y.2)).1.active k (canonPair w (y.1.down, y.2)).2 t) ∧
        Cl ((canonPair w (y.1.down, y.2)).1.reword w t)

/-- **The restart law from the restart hypothesis** (M1, M4, M6). -/
theorem ae_restart_of_hyp {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered)
    {Ev : Stage → ℝ≥0 → Prop} {Cl : Word → Prop} (hR : RestartHyp k w Ev Cl)
    {E : Set (Curve × HField)} (hE : MeasurableSet E)
    (hCl : ∀ u, Cl u → u.ordered ∧ ∀ᵐ x ∂paired k u, x ∈ E) :
    ∀ᵐ p ∂coupled k w, ∀ t : ℝ≥0, Ev p.1 t →
      Cl (p.1.reword w t) ∧ (p.1.liftedFuture t, p.1.active k p.2 t) ∈ E := by
  obtain ⟨π, hπ, hC, hSB, hπ', ι, hι, m, R, hred⟩ := hR
  have h := ae_class_of_restarts hk R hE hCl
  refine ae_coupled_of_canon hk hw hC ?_
  have hlift : ∀ᵐ y ∂Exist.Param12.liftμ.{0} π, ∀ t : ℝ≥0,
      Ev (canonPair w (y.1.down, y.2)).1 t →
      Cl ((canonPair w (y.1.down, y.2)).1.reword w t) ∧
      ((canonPair w (y.1.down, y.2)).1.liftedFuture t,
        (canonPair w (y.1.down, y.2)).1.active k (canonPair w (y.1.down, y.2)).2 t) ∈ E := by
    filter_upwards [h, hred] with y hy hry t ht
    obtain ⟨i, hiF, hiu, hiY, hcl⟩ := hry t ht
    refine ⟨hcl, ?_⟩
    have hY := hy i hiF (by rw [hiu]; exact hcl)
    rw [hiY] at hY
    exact hY
  rw [Exist.Param12.liftμ, Exist.Param12.measurableEmbedding_liftUp.ae_map_iff] at hlift
  filter_upwards [hlift] with y hy t ht
  exact hy t ht

/-- The interior cut times of a prefix stop where the reworded word is unobstructed. -/
def IntEv (N : Nest) (w : Word) (S : PrefixStop) (a : Stage) (t : ℝ≥0) : Prop :=
  a.path ∈ S.hits ∧ (t : ℝ≥0∞) < a.life ∧ a.segment t = S.cut a.path ∧ a.η t ∈ H ∧
    unobstructed N (a.reword w t)

/-- The class of the interior restart: ready, unobstructed, zero weights at the opening. -/
def IntCl (N : Nest) (u : Word) : Prop := u.ready ∧ unobstructed N u ∧ ∀ s, u.cum s 0 = 0

/-- **`MarkovInt` from the restart hypothesis.** -/
theorem markovInt_of_restart {N : Nest} {k : ℝ} (hk : 0 < k)
    (hR : ∀ (w : Word) (S : PrefixStop), w.ready → S.Valid →
      RestartHyp k w (IntEv N w S) (IntCl N)) :
    MarkovInt N k := by
  intro w S hw hS E hE hfull
  have h := ae_restart_of_hyp hk hw.1 (hR w S hw hS) hE fun u hu =>
    ⟨hu.1.1, hfull u hu.1 hu.2.1 hu.2.2⟩
  filter_upwards [h] with p hp hhit t ht hcut hH hu
  exact (hp t ⟨hhit, ht, hcut, hH, hu⟩).2

/-- The landing ends where the reworded word is unobstructed. -/
def BdEv (N : Nest) (w : Word) (s : Side) (v : ℝ) (a : Stage) (t : ℝ≥0) : Prop :=
  a.landingEnd w s v t ∧ unobstructed N (a.reword w t)

/-- The class of the boundary restart: ready, unobstructed, weights `v` and `0` at the opening. -/
def BdCl (N : Nest) (s : Side) (v : ℝ) (u : Word) : Prop :=
  u.ready ∧ unobstructed N u ∧ u.cum s 0 = v ∧ u.cum s.opp 0 = 0

/-- **`MarkovBd` from the restart hypothesis.** -/
theorem markovBd_of_restart {N : Nest} {k : ℝ} (hk : 0 < k) {s : Side} {v : ℝ}
    (hR : ∀ w : Word, w.ready → RestartHyp k w (BdEv N w s v) (BdCl N s v)) :
    MarkovBd N k v s := by
  intro w hw E hE hfull
  have h := ae_restart_of_hyp hk hw.1 (hR w hw) hE fun u hu =>
    ⟨hu.1.1, hfull u hu.1 hu.2.1 hu.2.2.1 hu.2.2.2⟩
  filter_upwards [h] with p hp t hl hu
  obtain ⟨hcl, hE'⟩ := hp t ⟨hl, hu⟩
  exact ⟨hcl.2.2.1, hcl.2.2.2, hE'⟩

/-! ### The tip facts (M5), algebraic part -/

/-- **A word with no mark at the opening** is ready as soon as it is ordered, and its weights at
the opening are zero. At an interior tip this applies to the reworded word: the force points lie
strictly away from the driver. -/
theorem ready_of_away {u : Word} (hord : u.ordered)
    (hne : ∀ s, ∀ p ∈ u.atSide s, p.1 ≠ 0) : u.ready ∧ ∀ s, u.cum s 0 = 0 := by
  have hL : ∀ i, u.xL i ≠ 0 := fun i => hne .left _ (List.get_mem _ _)
  have hR : ∀ i, u.xR i ≠ 0 := fun i => hne .right _ (List.get_mem _ _)
  refine ⟨⟨hord, ?_⟩, fun s => ?_⟩
  · have eL : Finset.univ.filter (fun i => u.xL i = 0) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun i _ => hL i
    have eR : Finset.univ.filter (fun i => u.xR i = 0) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun i _ => hR i
    rintro (h | h)
    · rw [eL, Finset.sum_empty] at h
      norm_num at h
    · rw [eR, Finset.sum_empty] at h
      norm_num at h
  · refine Finset.sum_eq_zero fun i _ => ?_
    refine ite_eq_right_iff.2 fun h => absurd h ?_
    rw [not_le, abs_pos]
    exact hne s _ (List.get_mem _ _)

/-- The interior restart class holds for an unobstructed ordered word with no mark at the
opening. -/
theorem intCl_of_away {N : Nest} {u : Word} (hord : u.ordered)
    (hne : ∀ s, ∀ p ∈ u.atSide s, p.1 ≠ 0) (hu : unobstructed N u) : IntCl N u :=
  ⟨(ready_of_away hord hne).1, hu, (ready_of_away hord hne).2⟩

/-! ### The restarted path does not read the word -/

/-- The path of a frozen stage reads only the driving process and the lifetime: the restarted
path of `ae_paired_restart` is the same for every restarted word. -/
theorem stageOfC_path_eq {Ω : Type} (w w' : Word) (W : ℝ≥0 → Ω → ℝ)
    (VL : Fin w.left.length → ℝ≥0 → Ω → ℝ) (VR : Fin w.right.length → ℝ≥0 → Ω → ℝ)
    (VL' : Fin w'.left.length → ℝ≥0 → Ω → ℝ) (VR' : Fin w'.right.length → ℝ≥0 → Ω → ℝ)
    (ζ : Ω → ℝ≥0∞) (ω : Ω) :
    (stageOfC w W VL VR ζ ω).path = (stageOfC w' W VL' VR' ζ ω).path := rfl

/-! ### Clause one of node 4.6 from the restart hypotheses -/

/-- **Clause one of node 4.6** from node 4.1 and the interior and boundary restart hypotheses. -/
theorem clause_one_of_restart {k : ℝ} (hk : 0 < k) (h41 : Launch41 k) (s : Side) {v : ℝ}
    (hv : -2 < v)
    (hI : ∀ N : Nest, N.valid → ∀ (w : Word) (S : PrefixStop), w.ready → S.Valid →
      RestartHyp k w (IntEv N w S) (IntCl N))
    (hB : ∀ N : Nest, N.valid → ∀ w : Word, w.ready →
      RestartHyp k w (BdEv N w s v) (BdCl N s v)) :
    ∀ N : Nest, N.valid → InteriorRecordGraph N k ∧ BoundaryRecordGraph N k v s :=
  clause_one_of_markov hk h41 s hv (fun N hN => markovInt_of_restart hk (hI N hN))
    (fun N hN => markovBd_of_restart hk (hB N hN))

end IGBlueprint.Lib.N4_6
